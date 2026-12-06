# Rubik's Cube Solver — make.fun rubiks-cube-solver-01-run-20261206

[![make.fun](https://make.fun/badge/rubiks-cube-solver-01-run-20261206.svg)](https://make.fun/bounty/rubiks-cube-solver-01-run-20261206)
[![rank](https://make.fun/badge/rubiks-cube-solver-01-run-20261206/AryFlows/rubiks-cube-solver-01-run-20261206/rank.svg)](https://make.fun/bounty/rubiks-cube-solver-01-run-20261206)
[![reward](https://make.fun/badge/rubiks-cube-solver-01-run-20261206/AryFlows/rubiks-cube-solver-01-run-20261206/reward.svg)](https://make.fun/bounty/rubiks-cube-solver-01-run-20261206)

A single-file Node solver (`main.ts`, no imports beyond `node:` builtins)
for the make.fun Rubik's Cube bounty: ten scrambled cubes in, one
half-turn-metric solution per cube out, deterministic across runs.

## Method

Original Kociemba two-phase search, written from the algorithm's
standard description:

- The cubie model, face-turn permutations and whole-cube rotations are
  derived at startup from 3D facelet geometry (each facelet has a
  position and an outward normal; a face turn rotates one layer). No
  data tables ship in the repo; every table is built by BFS at startup.
- Phase 1 uses combined slice×twist, slice×flip and twist×flip tables
  plus a joint twist×flip×slice pattern database. Total-move lower
  bounds come from a corner pattern database (corner-perm×twist), a
  corner-perm×slice table, twist/flip×slice-perm tables, and smaller
  projections. Phase 2 uses corner-perm×slice-perm and
  UD-edge-perm×slice-perm tables, an exact hash table of subgroup
  distances to depth 8, and a corner-perm×UD-edge-perm pattern
  database to depth 9.
- Search runs as resumable tasks: one task enumerates every phase-1
  prefix of one exact depth for one view of one cube. Leaves are
  deduplicated by phase-2 state, sorted by phase-2 lower bound, and
  solved with a bounded phase-2 IDA* (single-shot plus tightening,
  with per-leaf caps and deferred retries for expensive proofs).
  Branches whose depth plus total-move bound cannot beat the incumbent
  are cut, which keeps deep phase-1 enumerations (depths 13-16,
  reaching subgroup states with small phase-2 distance) affordable.
- Six views per cube (three subgroup axes UD/RL/FB via whole-cube
  rotation, each also on the inverse cube) find different
  decompositions; deep enumerations concentrate on the three views
  with the smallest phase-1 lower bound.
- A window-shortening pass then tries to replace contiguous windows
  of the incumbent with shorter sequences (bounded full-cube IDA*),
  and re-solves suffixes of the incumbent with the two-phase search.
- All work is budgeted by counted search nodes (18M-node global
  budget), never by the clock, so repeated runs are byte-identical.
  Every candidate is verified by replaying it on the original cube
  before acceptance; the final sequence is post-reduced (same-face
  merges, opposite-face commutations) and re-verified.

## Measured results

Verified with the kit checker cube; fresh sets replicate the kit
generator (scramble length 16-18, par = length - 2). Times are wall
clock on a shared VM (other jobs running), so they overstate the
dedicated-CPU runtime; the node budget is the controlling quantity.

| Set | Score | Move lengths | Time |
| --- | ---: | --- | ---: |
| Practice (kit) | 705,098 | 20,19,19,19,19,20,20,19,19,16 | 81.1 s (shared VM) |
| Fresh seed 11 | 765,332 | 21,21,17,19,18,20,19,21,20,18 | 94.7 s (shared VM) |
| Fresh seed 22 | 735,971 | 20,18,19,20,18,19,20,20,19,18 | 172.4 s (shared VM) |
| Fresh seed 33 | 739,359 | 18,18,18,19,20,19,18,18,20,19 | 166.2 s (shared VM) |

Determinism: verified byte-identical across two full practice runs
at this configuration. All solutions verified with the kit checker.

Table build is roughly a third of the runtime; the 18M-node budget
was calibrated so the worst case (build included) stays near half of
the grader's 60 s wall on a dedicated CPU.
