# Futoshiki Blitz — fastest inequality grid solver

[![make.fun competition](https://make.fun/badge/u-bryanphan-futoshiki-blitz-fastest-inequality-grid-e089a989.svg)](https://make.fun/bounty/u-bryanphan-futoshiki-blitz-fastest-inequality-grid-e089a989)
[![make.fun rank](https://make.fun/badge/u-bryanphan-futoshiki-blitz-fastest-inequality-grid-e089a989/mikeytenji/u-bryanphan-futoshiki-blitz-fastest-inequality-grid-e089a989/rank.svg)](https://make.fun/bounty/u-bryanphan-futoshiki-blitz-fastest-inequality-grid-e089a989)
[![make.fun reward](https://make.fun/badge/u-bryanphan-futoshiki-blitz-fastest-inequality-grid-e089a989/mikeytenji/u-bryanphan-futoshiki-blitz-fastest-inequality-grid-e089a989/reward.svg)](https://make.fun/bounty/u-bryanphan-futoshiki-blitz-fastest-inequality-grid-e089a989)

A single-file Python 3 solver for Futoshiki puzzles (Latin square plus
adjacent-cell `<` constraints), tuned for raw speed on grids from 4x4 to 8x8.

## Approach

- Each cell's domain is a small bitmask (bit `v-1` set means value `v` is
  still possible).
- Static bounds come from inequality chains: a cell with a chain of `L`
  cells below it is at least `L + 1`, and with `U` cells above it, at most
  `N - U`.
- Propagation is queue-driven: a singleton cell removes its value from its
  row/column peers, and an inequality `a < b` trims `a` to below `max(b)`
  and `b` to above `min(a)`. A changed cell is only re-queued when the
  change can actually affect its neighbours (it became a singleton, or its
  min/max moved).
- Hidden singles are detected with two bitmask accumulators (`once` /
  `twice`), scanning only rows/columns touched since the last scan, so a
  value that fits in exactly one cell of a unit is assigned immediately.
- Search branches on the minimum-remaining-values cell, copying the small
  domain list per node and propagating incrementally from the branched
  cell. Values are tried in descending order, which measured fastest on
  hard inequality-heavy puzzles.
- If a search explodes under one value ordering (node budget exceeded), it
  restarts with the opposite ordering, then with failed-literal probing
  (values whose assignment contradicts propagation are eliminated) before
  searching again. Budgets are far above normal node counts, so easy
  puzzles never restart; the final attempt is unbounded.
- Parsing is a single `map(int, data.split())` over the raw bytes and
  output is assembled into a precomputed byte template, keeping per-file
  overhead minimal.

## Running

Grading mode: the program reads the single file in `/input/` and writes the
solution to the same name with a `.out` extension in `/output/`.

```sh
python3 -P -s main.py
```

For local testing, when `/input` is empty or absent it falls back to
stdin/stdout:

```sh
python3 -P -s main.py < puzzle.in > puzzle.out
```

Input format: first line `T`, then per puzzle a line `N K`, `N` grid lines
(`0` for empty, `1..N` for givens), and `K` lines `r1 c1 r2 c2` meaning
`grid[r1][c1] < grid[r2][c2]` (0-indexed). Output is each solved grid as `N`
lines of space-separated values, in input order.

## License

MIT — see [LICENSE](LICENSE).
