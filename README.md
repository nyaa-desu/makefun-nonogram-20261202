[![make.fun bounty](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)
[![make.fun rank](https://make.fun/badge/nonogram-solver-01-run-20261202/nyaa-desu/makefun-nonogram-20261202/rank.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)
[![make.fun reward](https://make.fun/badge/nonogram-solver-01-run-20261202/nyaa-desu/makefun-nonogram-20261202/reward.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)

# Nonogram solver

An original nonogram solver written for the make.fun bounty
`nonogram-solver-01-run-20261202`. One run of `node main.ts` answers all 10
instances of a set: it reads each `puzzle.txt` under the input directory
(`MAKEFUN_INPUT_DIR`, default `/input`) and writes `solution.txt` per
instance under the output directory (`MAKEFUN_OUTPUT_DIR`, default
`/output`).

How it works:

- **Exact line solving.** Each row and column is solved with two dynamic
  programming tables over the line padded with forced-empty cells, giving
  every cell the line forces (or proving the line impossible). Lines are
  iterated to a fixed point.
- **Backtracking search.** When propagation stalls, the solver branches on
  the most constrained line's placements — ordered by how much they agree
  with the line's per-cell placement counts and filtered by a one-step
  lookahead that discards placements a nearly-determined crossing line
  already rules out — with probing (trying both values of a cell) and
  cell branching as fallbacks.
- **Deterministic budgets.** No clock is read anywhere. Search is budgeted
  by deterministic work counts (line solves, with a node backstop), so two
  runs on the same set write byte-identical outputs, and the whole set
  finishes well inside the 60-second wall.

Practice set (kit's `practice/`): **500,000 / 1,000,000** — 5 of 10
instances solved (i001–i004, i006), all 10 answered in format, slowest
local execution ~13 s of the 60 s budget. The house baseline
(line-guess 1.0.0) scores 200,000 on the same set.

Run it locally on the practice set:

```sh
MAKEFUN_INPUT_DIR=nonogram-solver-01-run-20261202-kit/practice/input \
MAKEFUN_OUTPUT_DIR=out node main.ts
```

Requires Node 22 (erasable TypeScript only — no dependencies, no network).

