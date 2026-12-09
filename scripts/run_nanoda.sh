#!/usr/bin/env bash
# Reproduce the independent second-kernel (nanoda) replay of all 32 headline audit terms.
#
# Prerequisites:
#   1. Project built with `lake build` (Lean v4.35.0, Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679).
#   2. `lean4export` built from https://github.com/leanprover/lean4export tag v4.35.0
#      (commit 5a9a355dc6c5fd82b69058d433e2ae2e8dfbf8fe) with leanprover/lean4:v4.35.0.
#   3. `nanoda_bin` built from https://github.com/ammkrn/nanoda_lib
#      (version 0.4.24, commit f67473ba5f9397266f89c7852082c9c914b5d219).
#
# Usage:
#   LEAN4EXPORT=/path/to/lean4export NANODA_BIN=/path/to/nanoda_bin ./scripts/run_nanoda.sh [OUT_DIR]
set -euo pipefail

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
OUT_DIR="${1:-$(mktemp -d "${TMPDIR:-/tmp}/nanoda-replay.XXXXXX")}"
LEAN4EXPORT="${LEAN4EXPORT:-lean4export}"
NANODA_BIN="${NANODA_BIN:-nanoda_bin}"

DECLS=(
  AuditNoShiuFinal.mobBody
  AuditNoShiuFinal.chowBody
  AuditNoShiuFinal.twoLam
  AuditNoShiuFinal.twoMu
  AuditNoShiuFinal.twoSignLam
  AuditNoShiuFinal.twoSignMu
  AuditNoShiuFinal.parMuPi
  AuditNoShiuFinal.parLamPi
  AuditNoShiuFinal.lww
  AuditOpenItems.thm_cofactor_joint
  AuditOpenItems.thm_low_joint
  AuditNoShiuFinal.body1
  AuditCramerFinal.cramerBody
  AuditSharp.body1
  AuditOpenItems.prop_sharp_log
  AuditOpenItems.prop_sharp_log_B0
  AuditOpenItems.cram_sharp_log
  AuditOpenItems.cramer_and_sharp_range
  AuditWMobFinal.wMobBody
  AuditWMobFinal.divMobBody
  AuditWCramFinal.wCramBody
  AuditWCramFinal.divCramBody
  FinalTitch.titchBody
  FinalSqEval.corSquares
  AuditPar2.body
  AuditParFinal.add
  AuditModuli.moduliBody
  AuditModuli2.body
  AuditModuliLow.body
  AuditOmFinal.finalBody
  AuditOmFinal.finalPiBody
  AuditOmFinal.romegaBody
)

mkdir -p "$OUT_DIR"
EXPORT_FILE="$OUT_DIR/export.ndjson"
CONFIG_FILE="$OUT_DIR/nanoda.json"
LOG_FILE="$OUT_DIR/nanoda.log"

cd "$ROOT"
echo "Exporting ${#DECLS[@]} headline audit declarations from ChowlaShiftedPrimes..."
lake env "$LEAN4EXPORT" ChowlaShiftedPrimes -- "${DECLS[@]}" > "$EXPORT_FILE"

if command -v sha256sum >/dev/null 2>&1; then
  sha256sum "$EXPORT_FILE"
else
  shasum -a 256 "$EXPORT_FILE"
fi

python3 - "$EXPORT_FILE" "$CONFIG_FILE" "${DECLS[@]}" <<'PY'
import json, sys
export_file, config_file, *decls = sys.argv[1:]
cfg = {
    "export_file_path": export_file,
    "use_stdin": False,
    "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
    "unpermitted_axiom_hard_error": True,
    "unsafe_permit_all_axioms": False,
    "nat_extension": True,
    "string_extension": True,
    "num_threads": 1,
    "pp_declars": decls,
    "unknown_pp_declar_hard_error": True,
    "pp_to_stdout": True,
    "print_success_message": True,
    "print_axioms": True,
}
with open(config_file, "w", encoding="utf-8") as f:
    json.dump(cfg, f, indent=2)
PY

echo "Replaying export with $NANODA_BIN..."
"$NANODA_BIN" "$CONFIG_FILE" | tee "$LOG_FILE"
echo "Done. Transcript written to $LOG_FILE"
