// Rubik's Cube solver for make.fun rubiks-cube-solver-01-run-20261206.
//
// Method: Kociemba two-phase search, written from the algorithm's standard
// description. The cubie model, face-turn permutations and whole-cube
// rotations are derived at startup from 3D facelet geometry (each facelet
// has a position and an outward normal; a face turn rotates one layer).
// Move tables and pattern databases are built by BFS at startup; no data
// tables ship in the repo. Phase 1 uses combined slice x twist, slice x
// flip and twist x flip tables; total-move lower bounds come from a
// corner pattern database (corner-perm x twist), a corner-perm x slice
// table, a twist x slice/slice-perm table, and smaller projections.
// Phase 2 uses corner-perm x slice-perm and UD-edge-perm x slice-perm
// tables plus an exact hash table of subgroup distances near solved.
//
// Search: resumable tasks enumerate phase-1 prefixes of one exact depth
// for one view of one cube; leaves are deduplicated, sorted by phase-2
// lower bound, and solved with an optimal phase-2 IDA* bounded to beat
// the incumbent. Branches whose depth plus total-move bound cannot beat
// the incumbent are cut, which keeps deep phase-1 enumerations (past
// depth 12, reaching subgroup states with small phase-2 distance)
// affordable. Six views per cube (three subgroup axes UD/RL/FB via
// whole-cube rotation, each also on the inverse cube) find different
// decompositions. A window-shortening pass then tries to replace
// contiguous windows of the incumbent with shorter sequences found by a
// bounded full-cube IDA*, breaking the two-phase floor on hard cubes.
// All work is budgeted by counted search nodes, never by the clock, so
// repeated runs are byte-identical. Every candidate is verified by
// replaying it on the original cube before it is accepted, and the
// final sequence is post-reduced (same-face merges and opposite-face
// commutations) and re-verified.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

// ---------------------------------------------------------------- geometry
const FACES = 'URFDLB';
const FN = [[0, 1, 0], [1, 0, 0], [0, 0, 1], [0, -1, 0], [-1, 0, 0], [0, 0, -1]];
function faceletPN(i) {
  const f = (i / 9) | 0, r = ((i % 9) / 3) | 0, c = i % 3;
  let p;
  if (f === 0) p = [c - 1, 1, r - 1];
  else if (f === 1) p = [1, 1 - r, 1 - c];
  else if (f === 2) p = [c - 1, 1 - r, 1];
  else if (f === 3) p = [c - 1, -1, 1 - r];
  else if (f === 4) p = [-1, 1 - r, c - 1];
  else p = [1 - c, 1 - r, -1];
  return [p, FN[f]];
}
const pnKey = (p, n) => p[0] + ',' + p[1] + ',' + p[2] + '|' + n[0] + ',' + n[1] + ',' + n[2];
const pnMap = new Map();
for (let i = 0; i < 54; i++) { const [p, n] = faceletPN(i); pnMap.set(pnKey(p, n), i); }
const idxFromPN = (p, n) => pnMap.get(pnKey(p, n));
const faceOfNormal = (n) => FN.findIndex((f) => f[0] === n[0] && f[1] === n[1] && f[2] === n[2]);

// Corners URF,UFL,ULB,UBR,DFR,DLF,DBL,DRB; edges UR,UF,UL,UB,DR,DF,DL,DB,FR,FL,BL,BR.
const CPOS = [[1, 1, 1], [-1, 1, 1], [-1, 1, -1], [1, 1, -1], [1, -1, 1], [-1, -1, 1], [-1, -1, -1], [1, -1, -1]];
const EPOS = [[1, 1, 0], [0, 1, 1], [-1, 1, 0], [0, 1, -1], [1, -1, 0], [0, -1, 1], [-1, -1, 0], [0, -1, -1], [1, 0, 1], [-1, 0, 1], [-1, 0, -1], [1, 0, -1]];
const CF = [], CC = [], EF = [], EC = [];
for (const p of CPOS) {
  const n0 = [0, p[1], 0], a = [p[0], 0, 0], b = [0, 0, p[2]];
  const cross = [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]];
  const triple = n0[0] * cross[0] + n0[1] * cross[1] + n0[2] * cross[2];
  const ns = triple === -1 ? [n0, a, b] : [n0, b, a];
  CF.push(ns.map((n) => idxFromPN(p, n)));
  CC.push(ns.map((n) => FACES[faceOfNormal(n)]).join(''));
}
for (const p of EPOS) {
  let ns;
  if (p[1] !== 0) ns = [[0, p[1], 0], p[0] !== 0 ? [p[0], 0, 0] : [0, 0, p[2]]];
  else ns = [[0, 0, p[2]], [p[0], 0, 0]];
  EF.push(ns.map((n) => idxFromPN(p, n)));
  EC.push(ns.map((n) => FACES[faceOfNormal(n)]).join(''));
}

// Face turns: rotate the layer by -90 degrees about the outward normal.
const TURN = [
  [(p) => p[1] === 1, (x, y, z) => [-z, y, x]],
  [(p) => p[0] === 1, (x, y, z) => [x, z, -y]],
  [(p) => p[2] === 1, (x, y, z) => [y, -x, z]],
  [(p) => p[1] === -1, (x, y, z) => [z, y, -x]],
  [(p) => p[0] === -1, (x, y, z) => [x, -z, y]],
  [(p) => p[2] === -1, (x, y, z) => [-y, x, z]],
];
function permFromMatrix(M, layer) {
  const P = new Int32Array(54);
  for (let i = 0; i < 54; i++) {
    const [p, n] = faceletPN(i);
    P[i] = layer && !layer(p) ? i : idxFromPN(M(p[0], p[1], p[2]), M(n[0], n[1], n[2]));
  }
  return P;
}
function applyPermStr(s, P) {
  const out = new Array(54);
  for (let i = 0; i < 54; i++) out[P[i]] = s[i];
  return out.join('');
}
const SOLVED_STR = 'UUUUUUUUURRRRRRRRRFFFFFFFFFDDDDDDDDDLLLLLLLLLBBBBBBBBB';

// ------------------------------------------------------------------ cubies
function solvedCubie() {
  return { cp: [0, 1, 2, 3, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] };
}
function parseFacelets(s) {
  if (typeof s !== 'string' || s.length !== 54) return null;
  const c = solvedCubie();
  const seenC = new Set(), seenE = new Set();
  for (let i = 0; i < 8; i++) {
    let ori = 0;
    while (ori < 3 && s[CF[i][ori]] !== 'U' && s[CF[i][ori]] !== 'D') ori++;
    if (ori === 3) return null;
    const key = s[CF[i][ori]] + s[CF[i][(ori + 1) % 3]] + s[CF[i][(ori + 2) % 3]];
    const j = CC.indexOf(key);
    if (j < 0 || seenC.has(j)) return null;
    seenC.add(j); c.cp[i] = j; c.co[i] = ori;
  }
  for (let i = 0; i < 12; i++) {
    const a = s[EF[i][0]], b = s[EF[i][1]];
    let j = EC.indexOf(a + b), o = 0;
    if (j < 0) { j = EC.indexOf(b + a); o = 1; }
    if (j < 0 || seenE.has(j)) return null;
    seenE.add(j); c.ep[i] = j; c.eo[i] = o;
  }
  return c;
}
function toFacelets(c) {
  const out = new Array(54);
  for (let i = 0; i < 6; i++) out[9 * i + 4] = FACES[i];
  for (let i = 0; i < 8; i++) for (let n = 0; n < 3; n++) out[CF[i][(n + c.co[i]) % 3]] = CC[c.cp[i]][n];
  for (let i = 0; i < 12; i++) for (let n = 0; n < 2; n++) out[EF[i][(n + c.eo[i]) % 2]] = EC[c.ep[i]][n];
  return out.join('');
}
function multiply(c, m) {
  const r = solvedCubie();
  for (let i = 0; i < 8; i++) { r.cp[i] = c.cp[m.cp[i]]; r.co[i] = (c.co[m.cp[i]] + m.co[i]) % 3; }
  for (let i = 0; i < 12; i++) { r.ep[i] = c.ep[m.ep[i]]; r.eo[i] = (c.eo[m.ep[i]] + m.eo[i]) & 1; }
  return r;
}
function inverseCubie(c) {
  const r = solvedCubie();
  for (let i = 0; i < 8; i++) { r.cp[c.cp[i]] = i; r.co[c.cp[i]] = (3 - c.co[i]) % 3; }
  for (let i = 0; i < 12; i++) { r.ep[c.ep[i]] = i; r.eo[c.ep[i]] = c.eo[i]; }
  return r;
}
function isSolvedCubie(c) {
  for (let i = 0; i < 8; i++) if (c.cp[i] !== i || c.co[i] !== 0) return false;
  for (let i = 0; i < 12; i++) if (c.ep[i] !== i || c.eo[i] !== 0) return false;
  return true;
}

// The 18 moves as cubies, derived from the geometric face-turn permutations.
const MOVES = [];
for (let f = 0; f < 6; f++) {
  const P = permFromMatrix(TURN[f][1], TURN[f][0]);
  let s = SOLVED_STR;
  for (let pw = 0; pw < 3; pw++) { s = applyPermStr(s, P); MOVES.push(parseFacelets(s)); }
}
const moveCp = new Int32Array(18 * 8), moveEp = new Int32Array(18 * 12);
for (let m = 0; m < 18; m++) {
  for (let i = 0; i < 8; i++) moveCp[m * 8 + i] = MOVES[m].cp[i];
  for (let i = 0; i < 12; i++) moveEp[m * 12 + i] = MOVES[m].ep[i];
}
function applyMovesToCubie(c, moves) {
  let r = c;
  for (const m of moves) r = multiply(r, MOVES[m]);
  return r;
}
function verifySolution(cubie, moves) {
  return isSolvedCubie(applyMovesToCubie(cubie, moves));
}

// -------------------------------------------------------------- coordinates
const FACT = [1, 1, 2, 6, 24, 120, 720, 5040, 40320];
function popcount(x) { x -= (x >> 1) & 0x5555; x = (x & 0x3333) + ((x >> 2) & 0x3333); return (((x + (x >> 4)) & 0x0f0f) * 0x0101) >> 8; }
function permEncode(p) {
  const n = p.length;
  let coord = 0, avail = (1 << n) - 1;
  for (let i = 0; i < n; i++) {
    const v = p[i];
    coord += popcount(avail & ((1 << v) - 1)) * FACT[n - 1 - i];
    avail &= ~(1 << v);
  }
  return coord;
}
function permEncodeRange(arr, start, n, sub) {
  let coord = 0, avail = (1 << n) - 1;
  for (let i = 0; i < n; i++) {
    const v = arr[start + i] - sub;
    coord += popcount(avail & ((1 << v) - 1)) * FACT[n - 1 - i];
    avail &= ~(1 << v);
  }
  return coord;
}
function permDecode(coord, n) {
  const p = new Array(n);
  let avail = (1 << n) - 1;
  for (let i = 0; i < n; i++) {
    const f = FACT[n - 1 - i], c = (coord / f) | 0;
    coord -= c * f;
    let seen = -1;
    for (let v = 0; v < n; v++) {
      if (avail & (1 << v)) { seen++; if (seen === c) { p[i] = v; avail &= ~(1 << v); break; } }
    }
  }
  return p;
}
function twistEncode(co) { let t = 0; for (let i = 6; i >= 0; i--) t = t * 3 + co[i]; return t; }
function twistDecode(t) {
  const co = new Array(8); let sum = 0;
  for (let i = 0; i < 7; i++) { co[i] = t % 3; sum += co[i]; t = (t / 3) | 0; }
  co[7] = (3 - (sum % 3)) % 3;
  return co;
}
function flipEncode(eo) { let t = 0; for (let i = 10; i >= 0; i--) t = t * 2 + eo[i]; return t; }
function flipDecode(t) {
  const eo = new Array(12); let sum = 0;
  for (let i = 0; i < 11; i++) { eo[i] = t & 1; sum += eo[i]; t >>= 1; }
  eo[11] = sum & 1;
  return eo;
}
const Cnk = [];
for (let n = 0; n < 13; n++) { Cnk.push([]); for (let k = 0; k < 6; k++) Cnk[n].push(k === 0 ? 1 : n === 0 ? 0 : (Cnk[n - 1][k - 1] || 0) + (Cnk[n - 1][k] || 0)); }
function sliceEncode(ep) {
  const pos = [];
  for (let i = 0; i < 12; i++) if (ep[i] >= 8) pos.push(i);
  const r = [11 - pos[3], 11 - pos[2], 11 - pos[1], 11 - pos[0]];
  return Cnk[r[0]][1] + Cnk[r[1]][2] + Cnk[r[2]][3] + Cnk[r[3]][4];
}
function sliceDecode(coord) {
  const r = [0, 0, 0, 0];
  for (let k = 4; k >= 1; k--) {
    let v = k - 1;
    while (Cnk[v + 1][k] <= coord) v++;
    r[k - 1] = v;
    coord -= Cnk[v][k];
  }
  const pos = [11 - r[3], 11 - r[2], 11 - r[1], 11 - r[0]];
  const ep = new Array(12);
  let ud = 0, sl = 8;
  const inSlice = new Set(pos);
  for (let i = 0; i < 12; i++) ep[i] = inSlice.has(i) ? sl++ : ud++;
  return ep;
}

// --------------------------------------------------------------- move tables
const twistMove = new Uint16Array(2187 * 18);
const flipMove = new Uint16Array(2048 * 18);
const sliceMove = new Uint16Array(495 * 18);
for (let t = 0; t < 2187; t++) {
  const co = twistDecode(t);
  for (let m = 0; m < 18; m++) {
    const mc = MOVES[m], nc = new Array(8);
    for (let i = 0; i < 8; i++) nc[i] = (co[mc.cp[i]] + mc.co[i]) % 3;
    twistMove[t * 18 + m] = twistEncode(nc);
  }
}
for (let t = 0; t < 2048; t++) {
  const eo = flipDecode(t);
  for (let m = 0; m < 18; m++) {
    const mc = MOVES[m], ne = new Array(12);
    for (let i = 0; i < 12; i++) ne[i] = (eo[mc.ep[i]] + mc.eo[i]) & 1;
    flipMove[t * 18 + m] = flipEncode(ne);
  }
}
for (let s = 0; s < 495; s++) {
  const ep = sliceDecode(s);
  for (let m = 0; m < 18; m++) {
    const ne = new Array(12);
    for (let i = 0; i < 12; i++) ne[i] = ep[moveEp[m * 12 + i]];
    sliceMove[s * 18 + m] = sliceEncode(ne);
  }
}
// Phase-2 moves: U,U2,U',D,D2,D',R2,F2,L2,B2.
const P2MOVES = [0, 1, 2, 9, 10, 11, 4, 7, 13, 16];
const cpMove2 = new Uint16Array(40320 * 10);
const epMove2 = new Uint16Array(40320 * 10);
const spMove2 = new Uint8Array(24 * 10);
for (let c = 0; c < 40320; c++) {
  const cp = permDecode(c, 8);
  for (let k = 0; k < 10; k++) {
    const mc = MOVES[P2MOVES[k]], nc = new Array(8);
    for (let i = 0; i < 8; i++) nc[i] = cp[mc.cp[i]];
    cpMove2[c * 10 + k] = permEncode(nc);
  }
}
for (let c = 0; c < 40320; c++) {
  const p8 = permDecode(c, 8);
  const ep = p8.concat([8, 9, 10, 11]);
  for (let k = 0; k < 10; k++) {
    const ne = new Array(12);
    for (let i = 0; i < 12; i++) ne[i] = ep[moveEp[P2MOVES[k] * 12 + i]];
    epMove2[c * 10 + k] = permEncode(ne.slice(0, 8));
  }
}
for (let c = 0; c < 24; c++) {
  const p4 = permDecode(c, 4);
  const ep = [0, 1, 2, 3, 4, 5, 6, 7].concat(p4.map((v) => v + 8));
  for (let k = 0; k < 10; k++) {
    const ne = new Array(12);
    for (let i = 0; i < 12; i++) ne[i] = ep[moveEp[P2MOVES[k] * 12 + i]];
    spMove2[c * 10 + k] = permEncode(ne.slice(8, 12).map((v) => v - 8));
  }
}

// ------------------------------------------------------------ pruning tables
// BFS distances in combined coordinates. Phase 1 uses (slice, twist),
// (slice, flip) and (twist, flip); the max of the three is the phase-1
// heuristic. Phase 2 uses (cornerPerm, slicePerm) and (udEdgePerm,
// slicePerm).
const pruneST = (() => {
  const size = 495 * 2187, dist = new Int8Array(size).fill(-1), q = new Int32Array(size);
  dist[0] = 0; q[0] = 0;
  let head = 0, tail = 1;
  while (head < tail) {
    const s = q[head++], d = dist[s] + 1, sl = (s / 2187) | 0, tw = s - sl * 2187, sb = sl * 18, tb = tw * 18;
    for (let m = 0; m < 18; m++) {
      const ns = sliceMove[sb + m] * 2187 + twistMove[tb + m];
      if (dist[ns] < 0) { dist[ns] = d; q[tail++] = ns; }
    }
  }
  return dist;
})();
const pruneSF = (() => {
  const size = 495 * 2048, dist = new Int8Array(size).fill(-1), q = new Int32Array(size);
  dist[0] = 0; q[0] = 0;
  let head = 0, tail = 1;
  while (head < tail) {
    const s = q[head++], d = dist[s] + 1, sl = (s / 2048) | 0, fl = s - sl * 2048, sb = sl * 18, fb = fl * 18;
    for (let m = 0; m < 18; m++) {
      const ns = sliceMove[sb + m] * 2048 + flipMove[fb + m];
      if (dist[ns] < 0) { dist[ns] = d; q[tail++] = ns; }
    }
  }
  return dist;
})();
const pruneTF = (() => {
  const size = 2187 * 2048, dist = new Int8Array(size).fill(-1), q = new Int32Array(size);
  dist[0] = 0; q[0] = 0;
  let head = 0, tail = 1;
  while (head < tail) {
    const s = q[head++], d = dist[s] + 1, tw = (s / 2048) | 0, fl = s - tw * 2048, tb = tw * 18, fb = fl * 18;
    for (let m = 0; m < 18; m++) {
      const ns = twistMove[tb + m] * 2048 + flipMove[fb + m];
      if (dist[ns] < 0) { dist[ns] = d; q[tail++] = ns; }
    }
  }
  return dist;
})();
const pruneCS = (() => {
  const size = 40320 * 24, dist = new Int8Array(size).fill(-1), q = new Int32Array(size);
  dist[0] = 0; q[0] = 0;
  let head = 0, tail = 1;
  while (head < tail) {
    const s = q[head++], d = dist[s] + 1, cp = (s / 24) | 0, sp = s - cp * 24, cb = cp * 10, sb = sp * 10;
    for (let k = 0; k < 10; k++) {
      const ns = cpMove2[cb + k] * 24 + spMove2[sb + k];
      if (dist[ns] < 0) { dist[ns] = d; q[tail++] = ns; }
    }
  }
  return dist;
})();
const pruneES = (() => {
  const size = 40320 * 24, dist = new Int8Array(size).fill(-1), q = new Int32Array(size);
  dist[0] = 0; q[0] = 0;
  let head = 0, tail = 1;
  while (head < tail) {
    const s = q[head++], d = dist[s] + 1, ep = (s / 24) | 0, sp = s - ep * 24, eb = ep * 10, sb = sp * 10;
    for (let k = 0; k < 10; k++) {
      const ns = epMove2[eb + k] * 24 + spMove2[sb + k];
      if (dist[ns] < 0) { dist[ns] = d; q[tail++] = ns; }
    }
  }
  return dist;
})();

// Corner-permutation move table for all 18 moves, and the (cornerPerm x
// slice) pattern database: BFS distance, under all 18 moves, to bring the
// corners home with the slice edges in the slice. This is a lower bound on
// the total remaining moves from any state, and is the deep search's
// strongest heuristic.
const cpMove18 = new Uint16Array(40320 * 18);
for (let c = 0; c < 40320; c++) {
  const cp = permDecode(c, 8);
  for (let m = 0; m < 18; m++) {
    const mc = MOVES[m], nc = new Array(8);
    for (let i = 0; i < 8; i++) nc[i] = cp[mc.cp[i]];
    cpMove18[c * 18 + m] = permEncode(nc);
  }
}
// (The (cornerPerm x slice) and (udPermByPos x slice) pattern databases
// were dropped: the corner PDB below plus the smaller projections give
// nearly the same bound for a fraction of the build time and cache.)

// Combined (slice, slicePermByPos) coordinate: where the slice edges sit
// and their permutation in position order (495 x 24 states). The pair is
// a valid coordinate (its transitions depend only on the slice edges),
// unlike either part alone. Its BFS pattern database gives a total-move
// lower bound: moves needed to bring the slice edges home.
const tmpVals = new Array(12);
function spByPosEncode(ep) {
  let n = 0;
  for (let i = 0; i < 12; i++) if (ep[i] >= 8) tmpVals[n++] = ep[i] - 8;
  return permEncodeRange(tmpVals, 0, 4, 0);
}
const spSlMove = new Uint16Array(495 * 24 * 18);
for (let sl = 0; sl < 495; sl++) {
  const baseEp = sliceDecode(sl);
  const pos = [];
  for (let i = 0; i < 12; i++) if (baseEp[i] >= 8) pos.push(i);
  for (let sp = 0; sp < 24; sp++) {
    const p4 = permDecode(sp, 4);
    const ep = baseEp.slice();
    for (let k = 0; k < 4; k++) ep[pos[k]] = p4[k] + 8;
    for (let m = 0; m < 18; m++) {
      const ne = new Array(12);
      for (let i = 0; i < 12; i++) ne[i] = ep[moveEp[m * 12 + i]];
      spSlMove[(sl * 24 + sp) * 18 + m] = sliceEncode(ne) * 24 + spByPosEncode(ne);
    }
  }
}
const pruneSSP = (() => {
  const size = 495 * 24, dist = new Int8Array(size).fill(-1), q = new Int32Array(size);
  dist[0] = 0; q[0] = 0;
  let head = 0, tail = 1;
  while (head < tail) {
    const s = q[head++], d = dist[s] + 1, sb = s * 18;
    for (let m = 0; m < 18; m++) {
      const ns = spSlMove[sb + m];
      if (dist[ns] < 0) { dist[ns] = d; q[tail++] = ns; }
    }
  }
  return dist;
})();

// Partial corner pattern database: BFS over (cornerPerm x twist) to depth
// CPDB_DEPTH. States reached hold exact corner-subproblem distances;
// states not reached are at least CPDB_DEPTH+1 moves out. Used as a
// total-move lower bound in phase-1 pruning.
const CPDB_DEPTH = 7;
const pruneCPDB = (() => {
  // Queue capacity covers every state within CPDB_DEPTH (about 27.6M);
  // the guard below keeps the bound valid even if it ever filled.
  const size = 40320 * 2187, dist = new Int8Array(size).fill(-1), q = new Int32Array(30000000);
  const cpM = new Uint32Array(40320 * 18);
  for (let i = 0; i < 40320 * 18; i++) cpM[i] = cpMove18[i] * 2187;
  const CPM = cpM, TM = twistMove, D = dist, Q = q;
  D[0] = 0; Q[0] = 0;
  let head = 0, tail = 1;
  while (head < tail) {
    const s = Q[head++], d = D[s];
    if (d >= CPDB_DEPTH) { head = tail; break; }
    const cp = (s / 2187) | 0, tw = s - cp * 2187, cb = cp * 18, tb = tw * 18;
    for (let m = 0; m < 18; m++) {
      const ns = CPM[cb + m] + TM[tb + m];
      if (D[ns] < 0 && tail < 30000000) { D[ns] = d + 1; Q[tail++] = ns; }
    }
  }
  return dist;
})();
function cpdbH(cp, tw) {
  const v = pruneCPDB[cp * 2187 + tw];
  return v < 0 ? CPDB_DEPTH + 1 : v;
}

// (cornerPerm x slice) pattern database, BFS to depth 6 (unreached
// states are at least 7 moves out; the true maximum is 9). Direct-array
// table: prices corner permutation jointly with slice placement.
const pruneCS18 = (() => {
  const size = 40320 * 495, dist = new Int8Array(size).fill(-1), q = new Int32Array(size);
  const cpM495 = new Uint32Array(40320 * 18);
  for (let i = 0; i < 40320 * 18; i++) cpM495[i] = cpMove18[i] * 495;
  const CPM = cpM495, SM = sliceMove, D = dist, Q = q;
  D[0] = 0; Q[0] = 0;
  let head = 0, tail = 1;
  while (head < tail) {
    const s = Q[head++], d = D[s];
    if (d >= 6) break;
    const cp = (s / 495) | 0, sl = s - cp * 495, cb = cp * 18, sb = sl * 18;
    for (let m = 0; m < 18; m++) {
      const ns = CPM[cb + m] + SM[sb + m];
      if (D[ns] < 0) { D[ns] = d + 1; Q[tail++] = ns; }
    }
  }
  return dist;
})();
// (twist x slice/slicePerm) pattern database, BFS to depth 7 (unreached
// states are at least 8 moves out): prices corner twist jointly with
// slice placement and permutation.
const pruneTWSSP = (() => {
  const size = 2187 * 11880, dist = new Int8Array(size).fill(-1), q = new Int32Array(size);
  const twM = new Uint32Array(2187 * 18);
  for (let i = 0; i < 2187 * 18; i++) twM[i] = twistMove[i] * 11880;
  const TM = twM, SM = spSlMove, D = dist, Q = q;
  D[0] = 0; Q[0] = 0;
  let head = 0, tail = 1;
  while (head < tail) {
    const s = Q[head++], d = D[s];
    if (d >= 7) break;
    const tw = (s / 11880) | 0, ssp = s - tw * 11880, tb = tw * 18, sb = ssp * 18;
    for (let m = 0; m < 18; m++) {
      const ns = TM[tb + m] + SM[sb + m];
      if (D[ns] < 0) { D[ns] = d + 1; Q[tail++] = ns; }
    }
  }
  return dist;
})();
// (flip x slice/slicePerm) pattern database, BFS to depth 7 (unreached
// states are at least 8 moves out): the edge counterpart of the corner
// PDB, pricing edge orientation jointly with slice placement.
const pruneFLSSP = (() => {
  const size = 2048 * 11880, dist = new Int8Array(size).fill(-1), q = new Int32Array(size);
  const flM = new Uint32Array(2048 * 18);
  for (let i = 0; i < 2048 * 18; i++) flM[i] = flipMove[i] * 11880;
  const FM = flM, SM = spSlMove, D = dist, Q = q;
  D[0] = 0; Q[0] = 0;
  let head = 0, tail = 1;
  while (head < tail) {
    const s = Q[head++], d = D[s];
    if (d >= 7) break;
    const fl = (s / 11880) | 0, ssp = s - fl * 11880, fb = fl * 18, sb = ssp * 18;
    for (let m = 0; m < 18; m++) {
      const ns = FM[fb + m] + SM[sb + m];
      if (D[ns] < 0) { D[ns] = d + 1; Q[tail++] = ns; }
    }
  }
  return dist;
})();
// Corner-permutation-only distance (tiny, cache-resident).
const pruneCP = (() => {
  const dist = new Int8Array(40320).fill(-1), q = new Int32Array(40320);
  dist[0] = 0; q[0] = 0;
  let head = 0, tail = 1;
  while (head < tail) {
    const s = q[head++], d = dist[s] + 1, sb = s * 18;
    for (let m = 0; m < 18; m++) {
      const ns = cpMove18[sb + m];
      if (dist[ns] < 0) { dist[ns] = d; q[tail++] = ns; }
    }
  }
  return dist;
})();

// Exact phase-2 distances near the solved state: BFS over the phase-2
// subgroup from identity to depth G1_DEPTH, stored in an open-addressing
// hash table keyed by (cornerPerm, udEdgePerm, slicePerm) packed into one
// number. Each entry holds dist*16 + the move that first reached the state,
// which also gives a shortest finishing sequence by walking parents back.
// A state absent from the table is at least G1_DEPTH+1 phase-2 moves away.
const G1_DEPTH = 8;
const g1Cap = 1 << 23;
const g1Keys = new Float64Array(g1Cap).fill(-1);
const g1Vals = new Int32Array(g1Cap);
function g1Hash(key) {
  const lo = key % 4294967296, hi = Math.floor(key / 4294967296);
  return (Math.imul(lo, 2654435761) ^ Math.imul(hi, 2246822519)) & (g1Cap - 1);
}
function g1LookupKey(key) {
  let h = g1Hash(key);
  while (true) {
    const k = g1Keys[h];
    if (k === key) return g1Vals[h];
    if (k === -1) return -1;
    h = (h + 1) & (g1Cap - 1);
  }
}
function g1InsertNew(key, val) {
  let h = g1Hash(key);
  while (true) {
    const k = g1Keys[h];
    if (k === key) return false;
    if (k === -1) { g1Keys[h] = key; g1Vals[h] = val; return true; }
    h = (h + 1) & (g1Cap - 1);
  }
}
const invP2 = P2MOVES.map((m) => P2MOVES.indexOf(((m / 3) | 0) * 3 + (m % 3 === 1 ? 1 : 2 - (m % 3))));
{
  g1InsertNew(0, 0);
  let fCp = new Int32Array(1), fEp = new Int32Array(1), fSp = new Int32Array(1), fLen = 1;
  let nCp = new Int32Array(1 << 23), nEp = new Int32Array(1 << 23), nSp = new Int32Array(1 << 23);
  for (let d = 1; d <= G1_DEPTH; d++) {
    let nLen = 0;
    for (let i = 0; i < fLen; i++) {
      const cb = fCp[i] * 10, eb = fEp[i] * 10, sb = fSp[i] * 10;
      for (let k = 0; k < 10; k++) {
        const ncp = cpMove2[cb + k], nep = epMove2[eb + k], nsp = spMove2[sb + k];
        if (g1InsertNew(ncp * 967680 + nep * 24 + nsp, d * 16 + k)) { nCp[nLen] = ncp; nEp[nLen] = nep; nSp[nLen] = nsp; nLen++; }
      }
    }
    const tCp = fCp, tEp = fEp, tSp = fSp;
    fCp = nCp; fEp = nEp; fSp = nSp; fLen = nLen;
    nCp = tCp.length >= (1 << 23) ? tCp : new Int32Array(1 << 23);
    nEp = tEp.length >= (1 << 23) ? tEp : new Int32Array(1 << 23);
    nSp = tSp.length >= (1 << 23) ? tSp : new Int32Array(1 << 23);
  }
}

// (cornerPerm x udEdgePerm) phase-2 pattern database to depth 9,
// stored in an open-addressing hash (Int32 keys). The exact table
// above only reaches depth 8; this projection reaches one level
// deeper, so states absent here are at least 10 phase-2 moves out,
// which refutes most futile leaves without a search. Built by
// level-synchronous scans of the hash (no frontier buffers).
const pdbCap = 1 << 24;
const pdbKeys = new Int32Array(pdbCap).fill(-1);
const pdbDist = new Int8Array(pdbCap);
function pdbHash(key) { return Math.imul(key, 2654435761) & (pdbCap - 1); }
function pdbLookup(cp, ep) {
  const key = cp * 40320 + ep;
  let h = pdbHash(key);
  while (true) {
    const k = pdbKeys[h];
    if (k === key) return pdbDist[h];
    if (k === -1) return -1;
    h = (h + 1) & (pdbCap - 1);
  }
}
function pdbH(cp, ep) {
  const d = pdbLookup(cp, ep);
  return d < 0 ? 10 : d;
}
{
  pdbKeys[pdbHash(0)] = 0;
  pdbDist[pdbHash(0)] = 0;
  let frontier = new Int32Array(1), fLen = 1;
  let next = new Int32Array(1 << 24);
  for (let d = 0; d < 9; d++) {
    let nLen = 0;
    for (let i = 0; i < fLen; i++) {
      const key = frontier[i];
      const cp = (key / 40320) | 0, ep = key - cp * 40320;
      const cb = cp * 10, eb = ep * 10;
      for (let k = 0; k < 10; k++) {
        const nkey = cpMove2[cb + k] * 40320 + epMove2[eb + k];
        let h = pdbHash(nkey);
        while (true) {
          const kk = pdbKeys[h];
          if (kk === nkey) break;
          if (kk === -1) { pdbKeys[h] = nkey; pdbDist[h] = d + 1; next[nLen++] = nkey; break; }
          h = (h + 1) & (pdbCap - 1);
        }
      }
    }
    const t = frontier; frontier = next; fLen = nLen;
    next = t.length >= (1 << 24) ? t : new Int32Array(1 << 24);
  }
}

// (twist x flip x slice) joint phase-1 pattern database to depth 7
// (absent states are at least 8 phase-1 moves out). The pairwise
// tables (slice x twist, slice x flip, twist x flip) each price only
// two coordinates; the joint distance is often 1-2 moves larger than
// their max, which cuts exact-depth phase-1 trees substantially.
const h1Cap = 1 << 24;
const h1Keys = new Uint32Array(h1Cap).fill(4294967295);
const h1Dist = new Int8Array(h1Cap);
function h1Hash(key) { return Math.imul(key, 2654435761) & (h1Cap - 1); }
function h1pdbH(tw, fl, sl) {
  const key = (tw << 20) | (fl << 9) | sl;
  let h = h1Hash(key);
  while (true) {
    const k = h1Keys[h];
    if (k === key) return h1Dist[h];
    if (k === 4294967295) return 8;
    h = (h + 1) & (h1Cap - 1);
  }
}
{
  h1Keys[h1Hash(0)] = 0;
  h1Dist[h1Hash(0)] = 0;
  let frontier = new Uint32Array(1), fLen = 1;
  let next = new Uint32Array(1 << 24);
  for (let d = 0; d < 7; d++) {
    let nLen = 0;
    for (let i = 0; i < fLen; i++) {
      const key = frontier[i];
      const tw = key >>> 20, fl = (key >>> 9) & 2047, sl = key & 511;
      const tb = tw * 18, fb = fl * 18, sb = sl * 18;
      for (let m = 0; m < 18; m++) {
        const nkey = (twistMove[tb + m] << 20) | (flipMove[fb + m] << 9) | sliceMove[sb + m];
        let h = h1Hash(nkey);
        while (true) {
          const kk = h1Keys[h];
          if (kk === nkey) break;
          if (kk === 4294967295) { h1Keys[h] = nkey; h1Dist[h] = d + 1; next[nLen++] = nkey; break; }
          h = (h + 1) & (h1Cap - 1);
        }
      }
    }
    const t = frontier; frontier = next; fLen = nLen;
    next = t.length >= (1 << 24) ? t : new Uint32Array(1 << 24);
  }
}

// Allowed phase-1 moves after each previous face (-1 = start at index 0).
const ALLOWED1 = [];
for (let pf = -1; pf < 6; pf++) {
  const list = [];
  for (let m = 0; m < 18; m++) {
    const f = (m / 3) | 0;
    if (f === pf) continue;
    if (pf === f + 3) continue;
    list.push(m);
  }
  ALLOWED1.push(list);
}

// ------------------------------------------------------------- phase-2 IDA*
// IDA* over the phase-2 coordinates. The heuristic is the max of the two
// projection tables and the exact near-goal table above: a node found in
// the table finishes immediately along a shortest parent chain, a node
// absent from it is at least G1_DEPTH+1 moves out. Children are tried in
// increasing heuristic order. On success p2path[0..p2solLen) is a shortest
// phase-2 sequence for the current bound.
const p2path = new Int32Array(32);
let p2nodes = 0, p2cap = 0, p2solLen = 0;
const kidCh = new Int32Array(32 * 10), kidK = new Int32Array(32 * 10);
const kidCp = new Int32Array(32 * 10), kidEp = new Int32Array(32 * 10), kidSp = new Int32Array(32 * 10);
function p2dfs(cp, ep, sp, depth, bound, prevFace) {
  if (p2nodes >= p2cap) return 2;
  p2nodes++;
  const h1 = pruneCS[cp * 24 + sp], h2 = pruneES[ep * 24 + sp];
  if (depth + (h1 > h2 ? h1 : h2) > bound) return 0;
  if (depth + pdbH(cp, ep) > bound) return 0;
  const hk = g1LookupKey(cp * 967680 + ep * 24 + sp);
  if (hk >= 0) {
    const d = (hk / 16) | 0;
    if (depth + d > bound) return 0;
    p2solLen = depth + d;
    let ccp = cp, cep = ep, csp = sp, cur = hk;
    for (let i = 0; i < d; i++) {
      const ik = invP2[cur % 16];
      p2path[depth + i] = P2MOVES[ik];
      ccp = cpMove2[ccp * 10 + ik]; cep = epMove2[cep * 10 + ik]; csp = spMove2[csp * 10 + ik];
      cur = g1LookupKey(ccp * 967680 + cep * 24 + csp);
    }
    return 1;
  }
  if (depth + G1_DEPTH + 1 > bound) return 0;
  const base = depth * 10;
  let nk = 0;
  for (let k = 0; k < 10; k++) {
    const m = P2MOVES[k], f = (m / 3) | 0;
    if (f === prevFace || prevFace === f + 3) continue;
    const ncp = cpMove2[cp * 10 + k], nep = epMove2[ep * 10 + k], nsp = spMove2[sp * 10 + k];
    const c1 = pruneCS[ncp * 24 + nsp], c2 = pruneES[nep * 24 + nsp];
    let ch = c1 > c2 ? c1 : c2;
    if (depth + 1 + ch > bound) continue;
    const c3 = pdbH(ncp, nep);
    if (c3 > ch) ch = c3;
    if (depth + 1 + ch > bound) continue;
    kidCh[base + nk] = ch; kidK[base + nk] = k;
    kidCp[base + nk] = ncp; kidEp[base + nk] = nep; kidSp[base + nk] = nsp;
    nk++;
  }
  for (let i = 1; i < nk; i++) {
    const ch = kidCh[base + i], k = kidK[base + i], a = kidCp[base + i], b = kidEp[base + i], c = kidSp[base + i];
    let j = i - 1;
    while (j >= 0 && kidCh[base + j] > ch) {
      kidCh[base + j + 1] = kidCh[base + j]; kidK[base + j + 1] = kidK[base + j];
      kidCp[base + j + 1] = kidCp[base + j]; kidEp[base + j + 1] = kidEp[base + j]; kidSp[base + j + 1] = kidSp[base + j];
      j--;
    }
    kidCh[base + j + 1] = ch; kidK[base + j + 1] = k;
    kidCp[base + j + 1] = a; kidEp[base + j + 1] = b; kidSp[base + j + 1] = c;
  }
  for (let i = 0; i < nk; i++) {
    const k = kidK[base + i];
    p2path[depth] = P2MOVES[k];
    const r = p2dfs(kidCp[base + i], kidEp[base + i], kidSp[base + i], depth + 1, bound, (P2MOVES[k] / 3) | 0);
    if (r !== 0) return r;
  }
  return 0;
}

// ------------------------------------------------------------ move reduction
function reduceMoves(mv) {
  const a = mv.map((m) => [(m / 3) | 0, [1, 2, 3][m % 3]]);
  let changed = true;
  while (changed) {
    changed = false;
    for (let i = 0; i + 1 < a.length; i++) {
      if (a[i][0] === a[i + 1][0]) {
        a[i][1] = (a[i][1] + a[i + 1][1]) % 4;
        a.splice(i + 1, 1);
        if (a[i][1] === 0) a.splice(i, 1);
        changed = true;
        break;
      }
    }
    if (changed) continue;
    for (let i = 0; i + 2 < a.length; i++) {
      if ((a[i][0] + 3) % 6 === a[i + 1][0] && a[i + 2][0] === a[i][0]) {
        const t = a[i + 1]; a[i + 1] = a[i + 2]; a[i + 2] = t;
        changed = true;
        break;
      }
    }
  }
  return a.map(([f, e]) => f * 3 + (e === 1 ? 0 : e === 2 ? 1 : 2));
}
function invertSeq(mv) {
  const out = [];
  for (let i = mv.length - 1; i >= 0; i--) {
    const m = mv[i];
    out.push(((m / 3) | 0) * 3 + (m % 3 === 1 ? 1 : 2 - (m % 3)));
  }
  return out;
}

// --------------------------------------------------------------------- views
const ROT_RL = (x, y, z) => [-y, x, z];
const ROT_FB = (x, y, z) => [x, z, -y];
function rotFaceMap(M) {
  const map = new Array(6);
  for (let fv = 0; fv < 6; fv++) {
    for (let f = 0; f < 6; f++) {
      const n = M(FN[f][0], FN[f][1], FN[f][2]);
      if (n[0] === FN[fv][0] && n[1] === FN[fv][1] && n[2] === FN[fv][2]) map[fv] = f;
    }
  }
  return map;
}
const VIEWS = [
  { rot: null, inv: false },
  { rot: null, inv: true },
  { rot: ROT_RL, inv: false },
  { rot: ROT_RL, inv: true },
  { rot: ROT_FB, inv: false },
  { rot: ROT_FB, inv: true },
];
for (const v of VIEWS) {
  if (v.rot) { v.perm = permFromMatrix(v.rot, null); v.faceMap = rotFaceMap(v.rot); }
}
function viewCubie(cubie, view) {
  let c = cubie;
  if (view.rot) c = parseFacelets(applyPermStr(toFacelets(c), view.perm));
  if (view.inv) c = inverseCubie(c);
  return c;
}
function acceptCandidate(state, view, viewMoves) {
  let mv = viewMoves.slice();
  if (view.inv) mv = invertSeq(mv);
  if (view.rot) mv = mv.map((m) => view.faceMap[(m / 3) | 0] * 3 + (m % 3));
  mv = reduceMoves(mv);
  if (mv.length < state.bestLen && verifySolution(state.cubie, mv)) {
    state.bestLen = mv.length;
    state.bestMoves = mv;
    return true;
  }
  return false;
}

// ------------------------------------------------------------- task search
// A task enumerates every phase-1 solution of one exact depth d1 for one
// view of one cube (recursive DFS), runs an optimal phase-2 search on
// each leaf (in chunks, best lower bound first), and keeps the global
// best. Children are pruned by the phase-1 distance (exact-depth
// enumeration) and by total-move bounds: depth + projection distance
// lower-bounds any completion's total (one boundary merge may save one
// more), so branches that cannot beat the incumbent are cut. That keeps
// deep phase-1 enumerations (depths past 12, reaching phase-2 states
// with small phase-2 distance) affordable. Tasks run to completion or
// to a node cap; a capped task restarts later, its waste bounded by
// the cap.
const MOVE_FACE = new Int32Array(18);
for (let m = 0; m < 18; m++) MOVE_FACE[m] = (m / 3) | 0;

function viewRoot(state, viewIdx) {
  const view = VIEWS[viewIdx];
  const vc = viewCubie(state.cubie, view);
  const tw = twistEncode(vc.co), fl = flipEncode(vc.eo), sl = sliceEncode(vc.ep);
  const lb = Math.max(pruneST[sl * 2187 + tw], pruneSF[sl * 2048 + fl], pruneTF[tw * 2048 + fl], h1pdbH(tw, fl, sl));
  return {
    view, tw, fl, sl, lb,
    cp: permEncode(vc.cp), ssp: sl * 24 + spByPosEncode(vc.ep), ep0: vc.ep.slice(),
    nextD1: lb, defer: 0, done: false,
  };
}

// Leaf chunk buffers (flat, reused across tasks) and kid buffers per depth.
const CHUNK = 4096;
let tmpEpA = new Int32Array(12), tmpEpB = new Int32Array(12);
// Leaf dedupe hash (open addressing, generation-stamped; each task owns
// one generation for its whole lifetime, across resumes).
const dedupeKeys = new Float64Array(1 << 21);
const dedupeStamp = new Int32Array(1 << 21);
let dedupeGen = 0;

// A task enumerates every phase-1 prefix of one fixed depth for one
// (cube, view) pair. Tasks are RESUMABLE: the explicit DFS stack, the
// leaf buffer, and the chunk-processing cursor all live in the task
// object, so a task stopped by its node cap continues exactly where it
// left off instead of re-enumerating from the root. Kids are stored
// with both bound components (phase-1 bound h1 and total bound hT) so
// they can be re-checked against a tightened incumbent on resume.
function newTask(root, d1) {
  const t = {
    d1, gen: ++dedupeGen, dedupeCount: 0,
    // DFS stack (parallel arrays, depth = frame index)
    fTw: new Int32Array(20), fFl: new Int32Array(20), fSl: new Int32Array(20),
    fCp: new Int32Array(20), fSsp: new Int32Array(20), fPrev: new Int32Array(20),
    fNk: new Int32Array(20), fIdx: new Int32Array(20), fGen: new Uint8Array(20),
    sp: 1,
    // kids per depth
    kH1: new Int32Array(20 * 18), kHT: new Int32Array(20 * 18), kM: new Int32Array(20 * 18),
    kTw: new Int32Array(20 * 18), kFl: new Int32Array(20 * 18), kSl: new Int32Array(20 * 18),
    kCp: new Int32Array(20 * 18), kSsp: new Int32Array(20 * 18), kOrd: new Int32Array(20 * 18),
    path: new Int32Array(20),
    // leaf buffer + chunk cursor
    lCp: new Int32Array(CHUNK), lEp: new Int32Array(CHUNK), lSp: new Int32Array(CHUNK),
    lLb: new Int32Array(CHUNK), lPath: new Int32Array(CHUNK * 20), lOrder: new Int32Array(CHUNK),
    leafCount: 0, chunkIdx: -1, chunkBound: 0,
    // Deferred leaves: phase-2 proofs that exceeded the per-leaf cap.
    // They are retried with a larger cap once the DFS is exhausted
    // (bounds already proven unsatisfiable stay proven).
    dCp: new Int32Array(8192), dEp: new Int32Array(8192), dSp: new Int32Array(8192),
    dLb: new Int32Array(8192), dBound: new Int32Array(8192), dBest: new Int32Array(8192), dPath: new Int32Array(8192 * 20),
    dCount: 0, dIdx: -1, dPass: 0,
  };
  t.fTw[0] = root.tw; t.fFl[0] = root.fl; t.fSl[0] = root.sl;
  t.fCp[0] = root.cp; t.fSsp[0] = root.ssp; t.fPrev[0] = -1;
  return t;
}
function runTask(state, root, d1, cap) {
  const TM = twistMove, FM = flipMove, SM = sliceMove, PST = pruneST, PSF = pruneSF, PTF = pruneTF;
  const CPM = cpMove18, SSPM = spSlMove;
  const PSSP = pruneSSP, PCPDB = pruneCPDB, PCS18 = pruneCS18, PCP = pruneCP, PTWSSP = pruneTWSSP, PFLSSP = pruneFLSSP;
  if (!root.task || root.task.d1 !== d1) root.task = newTask(root, d1);
  const t = root.task;
  const gen = t.gen;
  let nodes = 0;

  function dedupeSeen(dk) {
    if (t.dedupeCount > 1800000) return false;
    let h = Math.floor(((dk * 2654435761) % 2097152 + 2097152) % 2097152);
    while (true) {
      if (dedupeStamp[h] !== gen) { dedupeStamp[h] = gen; dedupeKeys[h] = dk; t.dedupeCount++; return false; }
      if (dedupeKeys[h] === dk) return true;
      h = (h + 1) % 2097152;
    }
  }

  const DEFER_CAP = 50000;
  // Per-leaf phase-2 cap grows with the leaf's slack (limit - p2lb):
  // proofs are cheap when the bound is tight and explode with slack,
  // and high-slack leaves are the most likely to be futile.
  function leafCapFor(p2lb) {
    const slack = Math.max(0, state.bestLen - d1 - p2lb);
    return [1200, 2500, 6000, 12000, 24000][Math.min(slack, 4)];
  }
  function slackOf(p2lb) { return state.bestLen - d1 - p2lb; }

  // Phase-2 work for one leaf: a single-shot search at the current
  // bound (finds a solution fast when one exists), then tightening
  // searches at bound-1 while the leaf cap lasts. This avoids paying
  // the full iterative-deepening proof sum at every bound. Returns
  // {resolved, bound, taskCap}: unresolved leaves resume at `bound`.
  function solveLeaf(cp, ep, sp, p2lb, pathArr, pathOff, bound0, leafCap) {
    let leafNodes = 0, bound = bound0;
    while (true) {
      const limit = state.bestLen - d1;
      if (d1 + p2lb - 1 >= state.bestLen) return { resolved: true, bound, taskCap: false };
      if (bound > limit) bound = limit;
      if (bound < p2lb) return { resolved: true, bound, taskCap: false };
      p2nodes = 0; p2cap = Math.max(1, Math.min(cap - nodes, leafCap - leafNodes));
      const r = p2dfs(cp, ep, sp, 0, bound, -1);
      nodes += p2nodes; leafNodes += p2nodes;
      if (r === 2) return { resolved: false, bound, taskCap: nodes >= cap };
      if (r === 0) return { resolved: true, bound, taskCap: false };
      const cand = Array.from(pathArr.slice(pathOff, pathOff + d1)).concat(Array.from(p2path.slice(0, p2solLen)));
      acceptCandidate(state, root.view, cand);
      if (p2solLen - 1 < p2lb) return { resolved: true, bound, taskCap: false };
      bound = p2solLen - 1;
      if (leafNodes >= leafCap) return { resolved: false, bound, taskCap: false };
    }
  }

  // Retry deferred leaves (ascending lower bound) with a larger
  // per-leaf cap. Returns false when the task cap stops it mid-way;
  // leaves still unresolved stay deferred with their bound cursor.
  function processDeferred() {
    const leafCap = DEFER_CAP << Math.min(t.dPass, 3);
    if (t.dIdx < 0) {
      const ord = t.lOrder.subarray(0, t.dCount);
      for (let i = 0; i < t.dCount; i++) ord[i] = i;
      ord.sort((a, b) => t.dLb[a] - t.dLb[b] || a - b);
      t.dIdx = 0;
    }
    let keep = 0;
    while (t.dIdx < t.dCount) {
      const di = t.lOrder[t.dIdx];
      const cp = t.dCp[di], ep = t.dEp[di], sp = t.dSp[di], p2lb = t.dLb[di];
      if (d1 + p2lb - 1 >= state.bestLen) { t.dIdx++; continue; }
      // A deferred proof only gets cheaper (and more likely to matter)
      // when the incumbent has tightened since deferral; without that,
      // retrying the same bound is mostly futile, so drop the leaf.
      if (t.dPass >= 1 && state.bestLen >= t.dBest[di]) { t.dIdx++; continue; }
      const res = solveLeaf(cp, ep, sp, p2lb, t.dPath, di * 20, t.dBound[di], leafCap);
      if (!res.resolved) {
        if (res.taskCap) { t.dBound[di] = res.bound; return false; }
        // Keep this leaf deferred (compacted to slot `keep`).
        if (keep !== di) {
          t.dCp[keep] = cp; t.dEp[keep] = ep; t.dSp[keep] = sp; t.dLb[keep] = p2lb;
          for (let d = 0; d < d1; d++) t.dPath[keep * 20 + d] = t.dPath[di * 20 + d];
        }
        t.dBound[keep] = res.bound;
        t.dBest[keep] = state.bestLen;
        keep++;
      }
      t.dIdx++;
    }
    t.dCount = keep; t.dIdx = -1; t.dPass++;
    return true;
  }

  // Process buffered leaves in ascending phase-2 lower-bound order.
  // Returns false when the node cap stops it mid-chunk (the cursor in
  // t.chunkIdx / t.chunkBound resumes exactly there).
  function processChunk() {
    if (t.chunkIdx < 0) {
      const ord = t.lOrder.subarray(0, t.leafCount);
      for (let i = 0; i < t.leafCount; i++) ord[i] = i;
      ord.sort((a, b) => t.lLb[a] - t.lLb[b] || a - b);
      t.chunkIdx = 0; t.chunkBound = 0;
    }
    while (t.chunkIdx < t.leafCount) {
      const i = t.lOrder[t.chunkIdx];
      const p2lb = t.lLb[i];
      if (d1 + p2lb - 1 >= state.bestLen) { t.chunkIdx++; t.chunkBound = 0; continue; }
      const cp = t.lCp[i], ep = t.lEp[i], sp = t.lSp[i];
      if (state.bestLen >= 99) {
        // No incumbent yet: one direct phase-2 search at bound 18 (the
        // phase-2 diameter) finds a first solution without paying for
        // iterative-deepening unsatisfiability proofs.
        p2nodes = 0; p2cap = Math.max(1, cap - nodes);
        const r = p2dfs(cp, ep, sp, 0, 18, -1);
        nodes += p2nodes;
        if (r === 2) return false;
        if (r === 1) {
          const cand = Array.from(t.lPath.slice(i * 20, i * 20 + d1)).concat(Array.from(p2path.slice(0, p2solLen)));
          acceptCandidate(state, root.view, cand);
        }
        t.chunkIdx++; t.chunkBound = 0;
        continue;
      }
      // Per-leaf cap: a leaf whose phase-2 work runs long is deferred
      // (retried later with a larger cap) instead of starving the
      // remaining leaves, most of which resolve or refute quickly.
      const startBound = t.chunkBound > 0 ? t.chunkBound : state.bestLen - d1;
      const res = solveLeaf(cp, ep, sp, p2lb, t.lPath, i * 20, startBound, leafCapFor(p2lb));
      if (!res.resolved) {
        if (res.taskCap) { t.chunkBound = res.bound; return false; }
        // Only promising leaves (slack >= 2) are worth a deferred retry;
        // tight leaves that hit their cap are almost always futile.
        if (slackOf(p2lb) >= 2 && t.dCount < 8192) {
          const di = t.dCount++;
          t.dCp[di] = cp; t.dEp[di] = ep; t.dSp[di] = sp; t.dLb[di] = p2lb; t.dBound[di] = res.bound;
          t.dBest[di] = state.bestLen;
          for (let d = 0; d < d1; d++) t.dPath[di * 20 + d] = t.lPath[i * 20 + d];
        } else if (slackOf(p2lb) >= 2) {
          // Deferred buffer full: finish this leaf now with the task cap.
          const res2 = solveLeaf(cp, ep, sp, p2lb, t.lPath, i * 20, res.bound, cap - nodes);
          if (!res2.resolved) { t.chunkBound = res2.bound; return false; }
        }
      }
      t.chunkIdx++; t.chunkBound = 0;
      if (nodes >= cap && t.chunkIdx < t.leafCount) return false;
    }
    t.leafCount = 0; t.chunkIdx = -1; t.chunkBound = 0;
    return true;
  }

  function genKids(depth) {
    const tw = t.fTw[depth], fl = t.fFl[depth], sl = t.fSl[depth];
    const cp = t.fCp[depth], ssp = t.fSsp[depth], prevFace = t.fPrev[depth];
    const rem = d1 - depth - 1, nd = depth + 1, best = state.bestLen;
    const base = depth * 18;
    const allowed = ALLOWED1[prevFace + 1];
    let nk = 0;
    for (let ai = 0; ai < allowed.length; ai++) {
      const m = allowed[ai];
      const nsl = SM[sl * 18 + m];
      const ntw = TM[tw * 18 + m];
      const h1a = PST[nsl * 2187 + ntw];
      if (h1a > rem) continue;
      const nfl = FM[fl * 18 + m];
      const h1b = PSF[nsl * 2048 + nfl];
      if (h1b > rem) continue;
      const h1c = PTF[ntw * 2048 + nfl];
      if (h1c > rem) continue;
      let h1d = 0;
      if (rem < 8) {
        h1d = h1pdbH(ntw, nfl, nsl);
        if (h1d > rem) continue;
      }
      const ncp = CPM[cp * 18 + m];
      const nssp = SSPM[ssp * 18 + m];
      // Total-move bounds: each large table is consulted only when its
      // maximum bound can still prune at this depth (nd + max - 1 >=
      // best), which keeps the shallow, populous frames cheap.
      let hT = PSSP[nssp];
      if (nd + hT - 1 >= best) continue;
      const hT2 = PCP[ncp];
      if (nd + hT2 - 1 >= best) continue;
      if (hT2 > hT) hT = hT2;
      if (nd + 6 >= best) {
        const hT3v = PCS18[ncp * 495 + nsl];
        const hT3 = hT3v < 0 ? 7 : hT3v;
        if (nd + hT3 - 1 >= best) continue;
        if (hT3 > hT) hT = hT3;
        const hT5v = PTWSSP[ntw * 11880 + nssp];
        const hT5 = hT5v < 0 ? 8 : hT5v;
        if (nd + hT5 - 1 >= best) continue;
        if (hT5 > hT) hT = hT5;
        const hT6v = PFLSSP[nfl * 11880 + nssp];
        const hT6 = hT6v < 0 ? 8 : hT6v;
        if (nd + hT6 - 1 >= best) continue;
        if (hT6 > hT) hT = hT6;
      }
      // The corner PDB lookup (88 MB table) is only worth its cache miss
      // when it can still prune: its bound is at most CPDB_DEPTH+1.
      if (nd + CPDB_DEPTH >= best) {
        const hT4v = PCPDB[ncp * 2187 + ntw];
        const hT4 = hT4v < 0 ? CPDB_DEPTH + 1 : hT4v;
        if (nd + hT4 - 1 >= best) continue;
        if (hT4 > hT) hT = hT4;
      }
      let h1 = h1a > h1b ? (h1a > h1c ? h1a : h1c) : (h1b > h1c ? h1b : h1c);
      if (h1d > h1) h1 = h1d;
      t.kH1[base + nk] = h1; t.kHT[base + nk] = hT;
      t.kM[base + nk] = m; t.kTw[base + nk] = ntw; t.kFl[base + nk] = nfl; t.kSl[base + nk] = nsl;
      t.kCp[base + nk] = ncp; t.kSsp[base + nk] = nssp;
      nk++;
    }
    for (let i = 0; i < nk; i++) t.kOrd[base + i] = i;
    for (let i = 1; i < nk; i++) {
      const v = t.kOrd[base + i];
      const h = Math.max(t.kH1[base + v], t.kHT[base + v]) * 16 + Math.min(t.kH1[base + v], t.kHT[base + v]);
      let j = i - 1;
      while (j >= 0 && Math.max(t.kH1[base + t.kOrd[base + j]], t.kHT[base + t.kOrd[base + j]]) * 16 + Math.min(t.kH1[base + t.kOrd[base + j]], t.kHT[base + t.kOrd[base + j]]) > h) {
        t.kOrd[base + j + 1] = t.kOrd[base + j]; j--;
      }
      t.kOrd[base + j + 1] = v;
    }
    t.fNk[depth] = nk; t.fIdx[depth] = 0; t.fGen[depth] = 1;
  }

  function handleLeaf(depth) {
    const tw = t.fTw[depth], fl = t.fFl[depth], sl = t.fSl[depth], cp = t.fCp[depth];
    if (tw !== 0 || fl !== 0 || sl !== 0) return;
    // Leaves are rare next to interior nodes, so the edge permutation
    // is replayed from the root here instead of being maintained at
    // every node of the descent.
    let ep = root.ep0;
    for (let d = 0; d < d1; d++) {
      const m = t.path[d];
      for (let j = 0; j < 12; j++) tmpEpB[j] = ep[moveEp[m * 12 + j]];
      ep = tmpEpB;
      const tt = tmpEpA; tmpEpA = tmpEpB; tmpEpB = tt;
    }
    const epc = permEncodeRange(ep, 0, 8, 0);
    const spc = permEncodeRange(ep, 8, 4, 8);
    const key = cp * 967680 + epc * 24 + spc;
    // Dedupe by phase-2 state alone: the phase-2 optimum depends only
    // on the state, and boundary-merge differences between paths to
    // the same state are worth at most one move (the kept path's merge
    // is still found by post-reduction). Solving each state once cuts
    // phase-2 work several-fold.
    if (dedupeSeen(key)) return;
    let p2lb = Math.max(pruneCS[cp * 24 + spc], pruneES[epc * 24 + spc], pdbH(cp, epc));
    const hk = g1LookupKey(key);
    p2lb = hk >= 0 ? Math.max(p2lb, (hk / 16) | 0) : Math.max(p2lb, G1_DEPTH + 1);
    const i = t.leafCount++;
    t.lCp[i] = cp; t.lEp[i] = epc; t.lSp[i] = spc; t.lLb[i] = p2lb;
    for (let d = 0; d < d1; d++) t.lPath[i * 20 + d] = t.path[d];
  }

  // Main resumable loop: finish any open chunk first, then descend.
  while (true) {
    if (t.chunkIdx >= 0 || t.leafCount >= CHUNK) {
      if (!processChunk()) return { nodes, done: false };
      continue;
    }
    if (t.sp === 0) {
      if (t.leafCount > 0) {
        if (!processChunk()) return { nodes, done: false };
        continue;
      }
      if (t.dCount > 0) {
        if (!processDeferred()) return { nodes, done: false };
        // A few escalating passes (250k, 500k, 1M, 2M per leaf) resolve
        // nearly every deferred proof; anything still unresolved after
        // that is dropped rather than starving the rest of the set.
        if (t.dCount > 0 && t.dPass > 3) t.dCount = 0;
        if (t.dCount > 0 && nodes >= cap) return { nodes, done: false };
        continue;
      }
      root.task = null;
      return { nodes, done: true };
    }
    const depth = t.sp - 1;
    if (depth === d1) {
      handleLeaf(depth);
      t.sp--;
      continue;
    }
    if (!t.fGen[depth]) { genKids(depth); continue; }
    if (t.fIdx[depth] >= t.fNk[depth]) { t.sp--; continue; }
    const base = depth * 18;
    const ki = t.kOrd[base + t.fIdx[depth]];
    const nd = depth + 1;
    // Re-check stored bounds against the current incumbent (it may
    // have tightened since these kids were generated).
    if (nd + t.kH1[base + ki] > d1) { t.fIdx[depth]++; continue; }
    if (nd + t.kHT[base + ki] - 1 >= state.bestLen) { t.fIdx[depth]++; continue; }
    // Stop before consuming the kid so a resume retries it exactly.
    if (nodes >= cap) return { nodes, done: false };
    t.fIdx[depth]++;
    const m = t.kM[base + ki];
    t.path[depth] = m;
    nodes++;
    t.fTw[nd] = t.kTw[base + ki]; t.fFl[nd] = t.kFl[base + ki]; t.fSl[nd] = t.kSl[base + ki];
    t.fCp[nd] = t.kCp[base + ki]; t.fSsp[nd] = t.kSsp[base + ki]; t.fPrev[nd] = MOVE_FACE[m];
    t.fGen[nd] = 0;
    t.sp++;
  }
}


// ------------------------------------------------------- window shortening
// Two-phase search has a structural floor: some cubes need a phase-1
// prefix that leaves the subgroup far from solved, so the two-phase
// optimum can sit several moves above the true optimum. Window
// shortening breaks that floor locally: take a contiguous window of the
// incumbent solution, compute the relative cube between the states at
// its ends, and run a bounded IDA* (full-cube heuristic: the same
// pattern databases, plus the exact phase-2 table inside the subgroup)
// for a strictly shorter replacement. Every spliced candidate is
// re-verified on the original cube before it is accepted.
const wPath = new Int32Array(16);
const wH = new Int32Array(16 * 18), wM = new Int32Array(16 * 18);
const wTw = new Int32Array(16 * 18), wFl = new Int32Array(16 * 18), wSl = new Int32Array(16 * 18);
const wCp = new Int32Array(16 * 18), wSsp = new Int32Array(16 * 18), wOrd = new Int32Array(16 * 18);
let wEpA = new Int32Array(12), wEpB = new Int32Array(12);

function fullH(tw, fl, sl, cp, ssp, depth, bound) {
  let h = pruneST[sl * 2187 + tw];
  const a = pruneSF[sl * 2048 + fl]; if (a > h) h = a;
  const b = pruneTF[tw * 2048 + fl]; if (b > h) h = b;
  const c = pruneSSP[ssp]; if (c > h) h = c;
  const d = pruneCP[cp]; if (d > h) h = d;
  // The large tables are only consulted when their maximum bound can
  // still prune at this depth (their cache misses dominate otherwise).
  if (depth + 7 > bound) {
    const ev = pruneCS18[cp * 495 + sl]; const e = ev < 0 ? 7 : ev; if (e > h) h = e;
  }
  if (depth + 8 > bound) {
    const fv = pruneTWSSP[tw * 11880 + ssp]; const f = fv < 0 ? 8 : fv; if (f > h) h = f;
    const g = cpdbH(cp, tw); if (g > h) h = g;
  }
  if (depth + 8 > bound) {
    const hv = pruneFLSSP[fl * 11880 + ssp]; const e2 = hv < 0 ? 8 : hv; if (e2 > h) h = e2;
  }
  return h;
}

// IDA* solve of cubie T with total length < maxLen. Returns the move
// array or null; nodes used are added to counter[0].
function idaSolve(T, maxLen, cap, counter) {
  const tw0 = twistEncode(T.co), fl0 = flipEncode(T.eo), sl0 = sliceEncode(T.ep);
  const cp0 = permEncode(T.cp), ssp0 = sl0 * 24 + spByPosEncode(T.ep);
  let h0 = fullH(tw0, fl0, sl0, cp0, ssp0, 0, maxLen);
  if (tw0 === 0 && fl0 === 0 && sl0 === 0) {
    const epc = permEncodeRange(T.ep, 0, 8, 0), spc = permEncodeRange(T.ep, 8, 4, 8);
    if (cp0 === 0 && epc === 0 && spc === 0) return [];
    const hk = g1LookupKey(cp0 * 967680 + epc * 24 + spc);
    const gh = Math.max(hk >= 0 ? (hk / 16) | 0 : G1_DEPTH + 1, pdbH(cp0, epc));
    if (gh > h0) h0 = gh;
  }
  if (h0 >= maxLen) return null;
  let found = null, aborted = false;
  function dfs(tw, fl, sl, cp, ssp, depth, prevFace, bound) {
    if (found || aborted) return;
    if (tw === 0 && fl === 0 && sl === 0 && cp === 0) {
      // Corners and orientations solved; check the edges via replay.
      let ep = T.ep;
      for (let d = 0; d < depth; d++) {
        const m = wPath[d];
        for (let j = 0; j < 12; j++) wEpB[j] = ep[moveEp[m * 12 + j]];
        ep = wEpB; const t = wEpA; wEpA = wEpB; wEpB = t;
      }
      let solved = true;
      for (let j = 0; j < 12; j++) if (ep[j] !== j) { solved = false; break; }
      if (solved) { found = Array.from(wPath.subarray(0, depth)); return; }
      // In the subgroup but edges unsolved: exact table distance.
      const epc = permEncodeRange(ep, 0, 8, 0), spc = permEncodeRange(ep, 8, 4, 8);
      const hk = g1LookupKey(epc * 24 + spc);
      const gh = Math.max(hk >= 0 ? (hk / 16) | 0 : G1_DEPTH + 1, pdbH(0, epc));
      if (depth + gh > bound) return;
    }
    if (depth >= bound) return;
    const nd = depth + 1, base = depth * 18;
    const allowed = ALLOWED1[prevFace + 1];
    let nk = 0;
    for (let ai = 0; ai < allowed.length; ai++) {
      const m = allowed[ai];
      const ntw = twistMove[tw * 18 + m], nfl = flipMove[fl * 18 + m], nsl = sliceMove[sl * 18 + m];
      const ncp = cpMove18[cp * 18 + m], nssp = spSlMove[ssp * 18 + m];
      const h = fullH(ntw, nfl, nsl, ncp, nssp, nd, bound);
      if (nd + h > bound) continue;
      wH[base + nk] = h; wM[base + nk] = m; wTw[base + nk] = ntw; wFl[base + nk] = nfl;
      wSl[base + nk] = nsl; wCp[base + nk] = ncp; wSsp[base + nk] = nssp;
      nk++;
    }
    for (let i = 0; i < nk; i++) wOrd[base + i] = i;
    for (let i = 1; i < nk; i++) {
      const v = wOrd[base + i], h = wH[base + v];
      let j = i - 1;
      while (j >= 0 && wH[base + wOrd[base + j]] > h) { wOrd[base + j + 1] = wOrd[base + j]; j--; }
      wOrd[base + j + 1] = v;
    }
    for (let oi = 0; oi < nk; oi++) {
      const i = wOrd[base + oi];
      wPath[depth] = wM[base + i];
      counter[0]++;
      if (counter[0] >= cap) { aborted = true; return; }
      dfs(wTw[base + i], wFl[base + i], wSl[base + i], wCp[base + i], wSsp[base + i], nd, MOVE_FACE[wM[base + i]], bound);
      if (found || aborted) return;
    }
  }
  for (let bound = h0; bound < maxLen && !found && !aborted; bound++) {
    dfs(tw0, fl0, sl0, cp0, ssp0, 0, -1, bound);
  }
  return found;
}

// One window-shortening pass over the cube's incumbent. Returns nodes used.
// Suffix re-solve: take the cube state partway along the incumbent
// solution and solve it afresh with the two-phase task search, seeded
// with the incumbent suffix as the bound to beat. Subproblems of
// length 10-14 are where two-phase search is strongest, so this often
// finds shorter suffixes (hence shorter totals) that neither the main
// search nor window IDA* reaches. Returns true on improvement.
function suffixResolve(state, seq, pref, cap, counter) {
  const len = seq.length;
  // Split cursor persists across window rounds for this incumbent
  // length, so later splits are reached even when one round's cap
  // only covers the first few.
  let startK = 4;
  if (state._sfxLen === len && state._sfxK) startK = state._sfxK;
  if (startK === Infinity) return false;
  for (let k = startK; k + 8 <= len; k += 2) {
    if (counter[0] >= cap) { state._sfxK = k; state._sfxLen = len; return false; }
    const suffixLen = len - k;
    // First try a direct full-cube IDA* on the suffix state: suffix
    // distances are small enough that the heuristic gap is narrow, so
    // IDA* can break the two-phase floor that the task search below
    // inherits.
    const R = idaSolve(pref[k], suffixLen, Math.min(400000, cap - counter[0]), counter);
    if (R && R.length < suffixLen) {
      const cand = seq.slice(0, k).concat(R);
      const reduced = reduceMoves(cand);
      if (reduced.length < state.bestLen && verifySolution(state.cubie, reduced)) {
        state.bestLen = reduced.length;
        state.bestMoves = reduced;
        return true;
      }
    }
    if (counter[0] >= cap) { state._sfxK = k; state._sfxLen = len; return false; }
    const sub = { cubie: pref[k], bestLen: suffixLen, bestMoves: seq.slice(k), roots: [null, null, null, null, null, null], nodes: 0 };
    const lb0 = fullH(twistEncode(pref[k].co), flipEncode(pref[k].eo), sliceEncode(pref[k].ep), permEncode(pref[k].cp), sliceEncode(pref[k].ep) * 24 + spByPosEncode(pref[k].ep), 0, suffixLen);
    const splitCap = Math.min(500000, cap - counter[0]);
    let used = 0;
    while (used < splitCap && sub.bestLen > lb0) {
      let pickRoot = null;
      for (let v = 0; v < 6; v++) {
        if (!sub.roots[v]) sub.roots[v] = viewRoot(sub, v);
        const root = sub.roots[v];
        if (root.done) continue;
        if (root.nextD1 >= sub.bestLen || root.nextD1 > 16) { root.done = true; continue; }
        if (!pickRoot
          || root.nextD1 < pickRoot.nextD1
          || (root.nextD1 === pickRoot.nextD1 && root.lb < pickRoot.lb)
          || (root.nextD1 === pickRoot.nextD1 && root.lb === pickRoot.lb && root.defer < pickRoot.defer)) {
          pickRoot = root;
        }
      }
      if (!pickRoot) break;
      const { nodes, done } = runTask(sub, pickRoot, pickRoot.nextD1, Math.min(150000, splitCap - used));
      used += nodes;
      counter[0] += nodes;
      if (done) { pickRoot.nextD1++; pickRoot.defer = 0; } else pickRoot.defer++;
    }
    if (sub.bestLen < suffixLen) {
      const cand = seq.slice(0, k).concat(sub.bestMoves);
      const reduced = reduceMoves(cand);
      if (reduced.length < state.bestLen && verifySolution(state.cubie, reduced)) {
        state.bestLen = reduced.length;
        state.bestMoves = reduced;
        return true;
      }
    }
  }
  state._sfxK = Infinity; state._sfxLen = len;
  return false;
}

function windowPass(state, cap) {
  const counter = [0];
  if (!state.bestMoves || state.bestLen <= 14) return 0;
  let improved = true;
  while (improved && counter[0] < cap && state.bestLen > 14) {
    improved = false;
    const seq = state.bestMoves, len = seq.length;
    const pref = [state.cubie];
    for (let i = 0; i < len; i++) pref.push(multiply(pref[i], MOVES[seq[i]]));
    // The IDA* window scan is deterministic for a given incumbent:
    // skip it when it already completed without improvement at this
    // length (suffix splits below still progress across rounds).
    if (state._idaLen !== len) {
    outer:
    for (let w = Math.min(11, len); w >= 5; w--) {
      for (let i = 0; i + w <= len; i++) {
        if (counter[0] >= cap) break outer;
        const T = multiply(inverseCubie(pref[i + w]), pref[i]);
        const R = idaSolve(T, w, cap, counter);
        if (R && R.length < w) {
          const cand = seq.slice(0, i).concat(R, seq.slice(i + w));
          const reduced = reduceMoves(cand);
          if (reduced.length < state.bestLen && verifySolution(state.cubie, reduced)) {
            state.bestLen = reduced.length;
            state.bestMoves = reduced;
            improved = true;
            break outer;
          }
        }
      }
    }
    if (!improved && counter[0] < cap) state._idaLen = len;
    }
    if (!improved && counter[0] < cap) {
      improved = suffixResolve(state, seq, pref, cap, counter);
    }
  }
  state.nodes += counter[0];
  return counter[0];
}

// ------------------------------------------------------------------ budgets
// All search work is budgeted by counted nodes (phase-1 tree nodes plus
// phase-2 nodes), never by the clock, so repeated runs are identical.
// TASK_CAP bounds one (cube, view, depth) enumeration; GLOBAL_NODES
// bounds the whole set. Both are calibrated so the worst-case runtime
// (table build included) stays near a third of the grader's 60 s wall.
const TASK_CAP = 500000;
const GLOBAL_NODES = 18000000;

function solveCube(cubie) {
  const state = { cubie, bestLen: 99, bestMoves: null, roots: [null, null, null, null, null, null], nodes: 0 };
  if (isSolvedCubie(cubie)) { state.bestLen = 0; state.bestMoves = []; return state; }
  state.roots[0] = viewRoot(state, 0);
  // Phase A: guarantee a solution from the UD view, shallow depths first.
  while (state.bestMoves === null && state.nodes < GLOBAL_NODES) {
    const root = state.roots[0];
    const { nodes, done } = runTask(state, root, root.nextD1, TASK_CAP);
    state.nodes += nodes;
    if (done) root.nextD1++;
    else root.defer++;
    if (root.nextD1 > 16) break;
  }
  return state;
}

// ----------------------------------------------------------------------- main
const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const ids = readdirSync(I).sort();
const states = [];
for (const id of ids) {
  let text = null;
  try { text = readFileSync(join(I, id, 'cube.txt'), 'utf8'); } catch { text = null; }
  if (text === null) continue;
  const facelets = text.replace(/[^URFDLB]/g, '');
  const cubie = parseFacelets(facelets);
  states.push({ id, state: cubie ? solveCube(cubie) : null });
}
let totalNodes = 0;
for (const { state } of states) if (state) totalNodes += state.nodes;
// Improvement: repeatedly run the shallowest unfinished task (smallest
// phase-1 depth first, then the cube with the longest current solution,
// then instance and view order). Shallow decompositions across every
// cube and view are enumerated before deep ones, since they find most
// improvements; a task that hits its node cap is deferred behind
// shallower work and retried later. Completed tasks stay valid when an
// incumbent tightens (their pruning only cuts branches that cannot beat
// the older, weaker incumbent), so main search and window shortening
// can alternate safely.
function runMainUntil(limit) {
  // Rounds: every unfinished cube gets one slice per round (cubes with
  // the longest current solutions first, ties by instance order), so
  // all cubes advance their phase-1 depths steadily instead of the
  // whole set stalling at one depth. Within a cube, the shallowest
  // unfinished task runs first (then smallest view lower bound, then
  // fewest deferrals). Tasks are resumable: a slice boundary loses
  // nothing.
  while (totalNodes < limit) {
    const order = states
      .map((entry, idx) => ({ entry, idx }))
      .filter(({ entry }) => entry.state && entry.state.bestLen > 14)
      .sort((a, b) => (b.entry.state.bestLen - a.entry.state.bestLen) || (a.idx - b.idx));
    if (order.length === 0) break;
    let anyTask = false;
    for (const { entry } of order) {
      if (totalNodes >= limit) break;
      const st = entry.state;
      let pickRoot = null;
      for (let v = 0; v < 6; v++) if (!st.roots[v]) st.roots[v] = viewRoot(st, v);
      if (!st._vrank) {
        // Views ranked by phase-1 lower bound: deep enumerations are
        // restricted to the three most promising views (the others
        // stop at depth 11), since views overlap heavily and deep
        // tasks in weak views rarely pay for their nodes.
        const order = [0, 1, 2, 3, 4, 5].sort((a, b) => (st.roots[a].lb - st.roots[b].lb) || (a - b));
        st._vrank = new Array(6);
        order.forEach((v, r) => { st._vrank[v] = r; });
      }
      for (let v = 0; v < 6; v++) {
        const root = st.roots[v];
        if (root.done) continue;
        if (root.nextD1 >= st.bestLen || root.nextD1 > 16) { root.done = true; continue; }
        if (st._vrank[v] >= 3 && root.nextD1 >= 12) { root.done = true; continue; }
        if (!pickRoot
          || root.nextD1 < pickRoot.nextD1
          || (root.nextD1 === pickRoot.nextD1 && root.lb < pickRoot.lb)
          || (root.nextD1 === pickRoot.nextD1 && root.lb === pickRoot.lb && root.defer < pickRoot.defer)) {
          pickRoot = root;
        }
      }
      if (!pickRoot) continue;
      anyTask = true;
      // Deep tasks (phase-1 depth >= 13) get much larger slices: they
      // only pay off when an enumeration runs far enough to reach its
      // good leaves, and rounds already order cubes worst-first, so
      // big deep slices concentrate budget where the loss is largest.
      const cap = Math.min(pickRoot.nextD1 >= 14 ? 6000000 : pickRoot.nextD1 >= 13 ? 4000000 : TASK_CAP, limit - totalNodes);
      const { nodes, done } = runTask(st, pickRoot, pickRoot.nextD1, cap);
      totalNodes += nodes;
      st.nodes += nodes;
      if (done) { pickRoot.nextD1++; pickRoot.defer = 0; } else pickRoot.defer++;
      // A task can legitimately spend zero nodes (its root is pruned
      // by the incumbent bound); that still advances nextD1, so the
      // loop progresses. Aborted tasks always spent at least one node.
    }
    if (!anyTask) break;
  }
}
// Window-shortening rounds: cubes with the longest solutions first
// (ties by instance order), until the node limit or a full round with
// no improvement.
function runWindowUntil(limit) {
  while (totalNodes < limit) {
    const order = states.filter((e) => e.state && e.state.bestLen > 14)
      .sort((a, b) => b.state.bestLen - a.state.bestLen);
    if (order.length === 0) break;
    let anyImproved = false, anyWork = false;
    for (const entry of order) {
      if (totalNodes >= limit) break;
      const before = entry.state.bestLen;
      const used = windowPass(entry.state, Math.min(900000, limit - totalNodes));
      totalNodes += used;
      if (used > 0) anyWork = true;
      if (entry.state.bestLen < before) anyImproved = true;
    }
    // Continue rounds while suffix splits are still progressing even
    // without an improvement yet; stop when a round does no work.
    if (!anyImproved && !anyWork) break;
  }
}
runMainUntil((GLOBAL_NODES * 86) / 100);
runWindowUntil((GLOBAL_NODES * 93) / 100);
runMainUntil((GLOBAL_NODES * 98) / 100);
runWindowUntil(GLOBAL_NODES);
const moveName = (m) => FACES[(m / 3) | 0] + ['', '2', "'"][m % 3];
for (const { id, state } of states) {
  mkdirSync(join(O, id), { recursive: true });
  let out = '\n';
  if (state && state.bestMoves) {
    const mv = state.bestMoves;
    if (verifySolution(state.cubie, mv)) out = mv.map(moveName).join(' ') + '\n';
  }
  writeFileSync(join(O, id, 'solution.txt'), out);
}
