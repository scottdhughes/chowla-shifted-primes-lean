#!/usr/bin/env python3
"""Mechanical audit of the Lean 4 formalization for
*Two-point Chowla and multiplicative functions at shifted primes*.

Default mode (Python 3 stdlib only, no Lean invocation):
  1. Verifies lakefile.toml roots match src/*.lean (no dangling or unlisted modules).
  2. Strips Lean comments and verifies zero `sorry`, `admit`, `axiom` declarations,
     `native_decide`, or `unsafe`/`implemented_by` in Lean code across `src/` and
     `vendor/bv_goldbach/`.
  3. Parses `scripts/AuditAll.out` and verifies all 32 headline audit terms:
     - depend only on `propext`, `Classical.choice`, and `Quot.sound`;
     - take only the exact stated literature hypotheses (zero Shiu or BV hypotheses);
     - cover all 15 main paper results (Theorems 1, 2, 3, 5, 7, 12, 36; Proposition 4;
       Corollaries 6, 8, 9, 10, 11, 13, 37).

With `--lean`:
  Runs `lake build` and `lake env lean scripts/AuditAll.lean`, verifies live output
  against the same checks, and confirms it matches `scripts/AuditAll.out`.
"""
import argparse, pathlib, re, subprocess, sys

ROOT = pathlib.Path(__file__).resolve().parent.parent

FOUR = {"ArcsZS.FordZeta", "ArcsMS.KhaleZF", "ArcsMS.FordHurwitz", "ArcsMS.SWIK"}
INPUTS = FOUR | {"Trunc.Pollack11", "OmegaSD.MV717", "OmFinal.PNT", "SqEval.LandauShanks"}
STD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

EXPECTED_TERMS = {
    "AuditNoShiuFinal.mobBody": ("Theorem 1 (thm:mobius)", FOUR),
    "AuditNoShiuFinal.chowBody": ("Theorem 2 (thm:chowla)", FOUR),
    "AuditCramerFinal.cramerBody": ("Theorem 3 (thm:cramer)", FOUR),
    "AuditSharp.body1": ("Proposition 4, part 1 (prop:sharp)", set()),
    "AuditOpenItems.prop_sharp_log": ("Proposition 4, part 2 (prop:sharp)", set()),
    "AuditOpenItems.prop_sharp_log_B0": ("Proposition 4, part 2, B_0 form (prop:sharp)", set()),
    "AuditOpenItems.cram_sharp_log": ("Proposition 4, o(x log L / L) negation (prop:sharp)", set()),
    "AuditOpenItems.cramer_and_sharp_range": ("Theorem 3 + Proposition 4 shared B_0", FOUR),
    "AuditWMobFinal.divMobBody": ("Theorem 5, Mobius form (thm:divisor)", FOUR | {"Trunc.Pollack11"}),
    "AuditWCramFinal.divCramBody": ("Theorem 5, Cramer form (thm:divisor)", FOUR | {"Trunc.Pollack11"}),
    "FinalTitch.titchBody": ("Corollary 6 (cor:titchmarsh)", FOUR | {"Trunc.Pollack11"}),
    "AuditWMobFinal.wMobBody": ("Theorem 7, Mobius form (thm:weighted)", FOUR | {"Trunc.Pollack11"}),
    "AuditWCramFinal.wCramBody": ("Theorem 7, Cramer form (thm:weighted)", FOUR | {"Trunc.Pollack11"}),
    "FinalSqEval.corSquares": ("Corollary 8 (cor:squares)", FOUR | {"Trunc.Pollack11", "SqEval.LandauShanks"}),
    "AuditNoShiuFinal.twoLam": ("Corollary 9, lambda (cor:two)", FOUR),
    "AuditNoShiuFinal.twoMu": ("Corollary 9, mu (cor:two)", FOUR),
    "AuditNoShiuFinal.twoSignLam": ("Corollary 9, lambda signs (cor:two)", FOUR),
    "AuditNoShiuFinal.twoSignMu": ("Corollary 9, mu signs (cor:two)", FOUR),
    "AuditNoShiuFinal.parMuPi": ("Corollary 10, mu (cor:parity)", FOUR),
    "AuditNoShiuFinal.parLamPi": ("Corollary 10, lambda (cor:parity)", FOUR),
    "AuditNoShiuFinal.lww": ("Corollary 10, nu=2 o(pi(x)) (cor:parity)", FOUR),
    "AuditPar2.body": ("Corollary 10, rough primes (cor:parity)", FOUR),
    "AuditParFinal.add": ("Corollary 11, part 1 (cor:additive)", FOUR),
    "AuditOmFinal.finalPiBody": ("Corollary 11, part 2 (cor:additive)", FOUR | {"Trunc.Pollack11", "OmegaSD.MV717", "OmFinal.PNT"}),
    "AuditOmFinal.finalBody": ("Corollary 11, part 2, x/L^2 form (cor:additive)", FOUR | {"Trunc.Pollack11", "OmegaSD.MV717"}),
    "AuditOmFinal.romegaBody": ("Lemma 19 (lem:romega)", {"Trunc.Pollack11"}),
    "AuditOpenItems.thm_cofactor_joint": ("Theorem 12, joint single-K_0 (thm:cofactor)", FOUR),
    "AuditNoShiuFinal.body1": ("Theorem 12, general bands display 1 (thm:cofactor)", FOUR),
    "AuditModuli.moduliBody": ("Corollary 13, part 1 (cor:moduli)", FOUR),
    "AuditModuli2.body": ("Corollary 13, part 2 (cor:moduli)", FOUR),
    "AuditOpenItems.thm_low_joint": ("Theorem 36, joint single-K_0 (thm:low)", FOUR),
    "AuditModuliLow.body": ("Corollary 37 (cor:modulilow)", FOUR),
}


def strip_comments(text: str) -> str:
    out, i, n, depth, in_str = [], 0, len(text), 0, False
    while i < n:
        if depth == 0:
            if in_str:
                ch = text[i]
                out.append(ch)
                if ch == "\\" and i + 1 < n:
                    out.append(text[i + 1])
                    i += 2
                    continue
                if ch == '"':
                    in_str = False
                i += 1
            elif text[i] == '"':
                in_str = True
                out.append('"')
                i += 1
            elif text[i : i + 2] == "--":
                j = text.find("\n", i)
                if j == -1:
                    break
                out.append("\n")
                i = j + 1
            elif text[i : i + 2] == "/-":
                depth = 1
                i += 2
            else:
                out.append(text[i])
                i += 1
        else:
            if text[i : i + 2] == "/-":
                depth += 1
                i += 2
            elif text[i : i + 2] == "-/":
                depth -= 1
                i += 2
            else:
                i += 1
    return "".join(out)


def check_sources():
    lake_text = (ROOT / "lakefile.toml").read_text(encoding="utf-8")
    m = re.search(r"roots\s*=\s*\[(.*?)\]", lake_text, flags=re.S)
    assert m, "could not locate roots list in lakefile.toml"
    listed = set(re.findall(r'"([^"]+)"', m.group(1)))
    actual = {p.stem for p in (ROOT / "src").glob("*.lean")}
    assert listed == actual, f"lakefile roots mismatch: extra={listed - actual}, missing={actual - listed}"

    forbidden = [
        ("sorry", re.compile(r"\bsorry\b")),
        ("sorryAx", re.compile(r"\bsorryAx\b")),
        ("admit", re.compile(r"\badmit\b")),
        ("axiom_decl", re.compile(r"(?m)^\s*(?:private\s+|protected\s+)?axiom\s+")),
        ("native_decide", re.compile(r"\bnative_decide\b")),
        ("compiler_axiom", re.compile(r"\bLean\.(?:ofReduceBool|trustCompiler)\b")),
        ("unsafe", re.compile(r"(?m)^\s*(?:private\s+|protected\s+)?unsafe\b|@\[implemented_by")),
        ("diagnostic_cmd", re.compile(r"(?m)^\s*#(?:print|check|eval|reduce)\b")),
    ]
    lean_files = sorted((ROOT / "src").rglob("*.lean")) + sorted(
        fp for fp in (ROOT / "vendor" / "bv_goldbach").rglob("*.lean") if ".lake" not in fp.parts
    )
    for fp in lean_files:
        code = strip_comments(fp.read_text(encoding="utf-8"))
        for label, pat in forbidden:
            assert not pat.search(code), f"forbidden {label} in {fp.relative_to(ROOT)}"
    return len(actual), len(lean_files)


def check_audit_output(out_text: str):
    sig, axioms = {}, {}
    for blk in re.split(r"\n(?=[A-Z][A-Za-z0-9_]*\.[a-zA-Z0-9_]+ :|')", out_text):
        m = re.match(r"([A-Z][A-Za-z0-9_]*\.[A-Za-z0-9_]+) :(.*)", blk, flags=re.S)
        if m:
            prefix = re.split(r"[∀∃¬∧]", m.group(2), maxsplit=1)[0]
            sig[m.group(1)] = set(re.findall(r"([A-Z][A-Za-z0-9_]*\.[A-Z][A-Za-z0-9_]*)\s*→", prefix))
        m = re.match(r"'([^']+)' depends on axioms: \[(.*)\]", blk)
        if m:
            axioms[m.group(1)] = {x.strip() for x in m.group(2).split(",")}

    assert set(sig) == set(EXPECTED_TERMS) == set(axioms), (
        f"term mismatch: sig^exp={set(sig) ^ set(EXPECTED_TERMS)}, ax^exp={set(axioms) ^ set(EXPECTED_TERMS)}"
    )
    for term, (desc, exp_hyps) in EXPECTED_TERMS.items():
        assert axioms[term] == STD_AXIOMS, f"{term} axioms {axioms[term]} != {STD_AXIOMS}"
        assert sig[term] <= INPUTS, f"{term} has unexpected hypothesis {sig[term] - INPUTS}"
        assert sig[term] == exp_hyps, f"{term} ({desc}): got {sig[term]}, expected {exp_hyps}"
    return sig


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--lean", action="store_true", help="Run `lake build` and live `scripts/AuditAll.lean`")
    args = ap.parse_args()

    n_src, n_all = check_sources()
    recorded = (ROOT / "scripts" / "AuditAll.out").read_text(encoding="utf-8")
    check_audit_output(recorded)
    print(f"Static checks OK: {n_src} src modules ({n_all} total Lean modules), 0 forbidden keywords, 32 terms verified.")

    if args.lean:
        subprocess.run(["lake", "build"], cwd=ROOT, check=True)
        res = subprocess.run(
            ["lake", "env", "lean", "scripts/AuditAll.lean"],
            cwd=ROOT,
            check=True,
            text=True,
            stdout=subprocess.PIPE,
        )
        check_audit_output(res.stdout)
        assert res.stdout == recorded, "Live AuditAll.lean output differs from scripts/AuditAll.out"
        print("Live Lean audit OK: output matches scripts/AuditAll.out byte for byte.")


if __name__ == "__main__":
    main()
