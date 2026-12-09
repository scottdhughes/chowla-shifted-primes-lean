# Independent Second-Kernel Replay (`nanoda`)

All 32 headline audit declarations in `ChowlaShiftedPrimes` were exported from the built Lean 4.35.0 environment via `lean4export` and independently type-checked in a single run of the third-party Rust kernel [`nanoda_lib`](https://github.com/ammkrn/nanoda_lib) (`nanoda_bin`).

## Recorded run summary

| Field | Value |
|---|---|
| Lean source commit (`src/` & `vendor/`) | `28ea3aa5158a55520946b1fee0b41584eee14483` (unchanged in `v1.0.0`) |
| Lean toolchain | `leanprover/lean4:v4.35.0` |
| Mathlib commit | `56a005855ea17e0b0958f73ec801ae140b0a1679` (`v4.35.0`) |
| Exporter | [`leanprover/lean4export`](https://github.com/leanprover/lean4export) tag `v4.35.0`, commit `5a9a355dc6c5fd82b69058d433e2ae2e8dfbf8fe` |
| Independent kernel | [`ammkrn/nanoda_lib`](https://github.com/ammkrn/nanoda_lib) `nanoda_bin 0.4.24`, commit `f67473ba5f9397266f89c7852082c9c914b5d219` |
| Root module | `ChowlaShiftedPrimes` (`src/ChowlaShiftedPrimes.lean`) |
| Requested declarations | `32` (all 32 entries of `scripts/AuditAll.lean`; `missing_names: []`) |
| Exported NDJSON size | `1,093,498,084` bytes (`~1.02 GiB`; not committed to git due to size) |
| Exported NDJSON SHA-256 | `a63399476e52d6ff4da7e23560b6773443ec3e2b8add9b700a258361664b7591` |
| Permitted axioms | `propext`, `Classical.choice`, `Quot.sound` (`unpermitted_axiom_hard_error: true`) |
| Axioms present in export | `propext`, `Classical.choice`, `Quot.sound` (`offending_axioms: []`) |
| Declarations checked | `99,132` (`Checked 99132 declarations with no errors`) |
| Exit status / wall time / UTC | `0` (`PASS`), `64.17 s`, `2026-12-09T20:41:40Z` |

## Archived artifacts

- [`scripts/nanoda_record.json`](../scripts/nanoda_record.json) — machine-readable run metadata, exact 32-declaration selection, exporter/checker revisions, export SHA-256, and config flags.
- [`scripts/nanoda.log`](../scripts/nanoda.log) — verbatim stdout transcript from `nanoda_bin 0.4.24`, printing the type of all 32 requested audit declarations, all 3 axioms, and the final line `Checked 99132 declarations with no errors`.
- [`scripts/run_nanoda.sh`](../scripts/run_nanoda.sh) — standalone replay script invoking `lean4export` and `nanoda_bin` on the 32 headline audit declarations.

## Reproducing the replay

After `lake exe cache get && lake build`:

```sh
LEAN4EXPORT=/path/to/lean4export NANODA_BIN=/path/to/nanoda_bin ./scripts/run_nanoda.sh
```

The script exports `ChowlaShiftedPrimes` restricted to the transitive closure of the 32 headline audit terms, prints the SHA-256 of `export.ndjson`, generates a strict `nanoda.json` (`unpermitted_axiom_hard_error: true`, `unknown_pp_declar_hard_error: true`, `permitted_axioms: ["propext", "Classical.choice", "Quot.sound"]`), and runs `nanoda_bin`.
