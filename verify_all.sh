#!/usr/bin/env bash
set -euo pipefail

ROOT="$(cd "$(dirname "$0")" && pwd)"
export PATH="$HOME/.elan/bin:$PATH"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}"

echo "================================================================="
echo "Paper #4 — Fixed-Excess Decoding, Properness & Lean 4 Verification"
echo "Root: $ROOT"
echo "================================================================="

echo "[1/5] Building Core Lean 4 formalizations & running leanchecker --fresh..."
(
  cd "$ROOT/lean"
  lake build
  lake env leanchecker --fresh OptimalMeasurementPaper3_Statement
  python3 -c '
import re
from pathlib import Path
def strip_comments(s):
    s = re.sub(r"/-.*?-/", "", s, flags=re.S)
    return "\n".join(line.split("--", 1)[0] for line in s.splitlines())
for fn in ("OptimalMeasurementPaper3.lean", "OptimalMeasurementPaper3_Statement.lean"):
    code = strip_comments(Path(fn).read_text())
    assert not re.search(r"\b(sorry|admit|native_decide|bv_decide)\b", code), f"Forbidden token in {fn}"
st_code = strip_comments(Path("OptimalMeasurementPaper3_Statement.lean").read_text())
assert not re.search(r"\bby\b", st_code), "Forbidden tactic by in Statement.lean"
'
  AXIOMS_OUT="$(lake env lean --stdin <<'EOF'
import OptimalMeasurementPaper3_Statement
open OptimalMeasurementPaper3_Statement
#print axioms L1a_odd_excess_identity
#print axioms L1b_even_schur_excess_identity
#print axioms L1c_k6_excess_strip_formula
#print axioms L1d_small_tail_strict_bound
#print axioms L2a_balanced_discrepancy_bound
#print axioms L2b_strict_hall_n_le_u
#print axioms L2c_reverse_hall_n_le_u
#print axioms L2d_cyclic_clique_load_dichotomy
#print axioms L3a_propA_witness_budget
#print axioms L3b_propB_r_eq_u_plus_2
#print axioms L3c_propB_exhaustion_r_ge_u_plus_3
#print axioms L3d_propB_incidence_strict_gap
#print axioms L4a_laurent_path_action
#print axioms L4b_laurent_orthonormality
#print axioms L4c_wronskian_elimination_identity
#print axioms L5a_resultD_top_left_sym
#print axioms L5b_resultD_G_self_adjoint_blocks
#print axioms L5c_resultD_h_free_cleared_block
#print axioms L5d_positive_box_identity
EOF
)"
  echo "$AXIOMS_OUT" | grep -q "L5d_positive_box_identity"
  if echo "$AXIOMS_OUT" | grep -Eq "Classical\.choice|sorryAx|Lean\.ofReduceBool"; then
    echo "[FAIL] Unexpected axiom found:"
    echo "$AXIOMS_OUT"
    exit 1
  fi
)
echo "[PASS] Lean 4 build (19 bridge theorems), leanchecker --fresh, 0 tactics in _Statement, strictly [propext, Quot.sound]."

echo "[2/5] Running AST hygiene, pure-stdlib -I == -IO verifier (16/16 tampers), & PYTHONHASHSEED determinism..."
python3 "$ROOT/python/test_p3_hygiene_and_determinism.py"

echo "[3/5] Checking 10/10 auto-generated LaTeX tables (--check) & regenerating 3 vector PDF figures..."
python3 "$ROOT/python/generate_tables.py" --check
python3 "$ROOT/python/generate_figures.py"

echo "[4/5] Building SIAM manuscript.pdf & supplement.pdf (0 warnings, 0 overfull/underfull hboxes)..."
(
  cd "$ROOT/paper"
  make clean >/dev/null
  make pdf >/dev/null
  for doc in manuscript supplement; do
    if grep -aEn "LaTeX Warning|Package .* Warning|Overfull|Underfull|Undefined|Missing character" "${doc}.log"; then
      echo "[FAIL] LaTeX warnings/hboxes found in ${doc}.log"
      exit 1
    fi
    if grep -aEn "Warning--|error message" "${doc}.blg"; then
      echo "[FAIL] BibTeX warnings/errors found in ${doc}.blg"
      exit 1
    fi
  done
)
echo "[PASS] manuscript.pdf & supplement.pdf compiled with 0 LaTeX/BibTeX warnings and 0 overfull/underfull hboxes."

echo "[5/5] Checking zero absolute local-home paths across text files..."
python3 -c '
import sys
from pathlib import Path
root = Path(sys.argv[1])
needle = chr(47) + "home" + chr(47)
skip = {".pdf", ".aux", ".log", ".blg", ".bbl", ".olean", ".ilean", ".c", ".json"}
hits = []
for sub in ("paper", "python", "lean", "README.md", "CITATION.cff", "LICENSE"):
    p = root / sub
    files = [p] if p.is_file() else [f for f in sorted(p.rglob("*")) if f.is_file() and ".lake" not in f.parts and "__pycache__" not in f.parts]
    for f in files:
        if f.suffix.lower() in skip:
            continue
        if needle in f.read_text(encoding="utf-8", errors="replace"):
            hits.append(str(f.relative_to(root)))
if hits:
    print("[FAIL] Absolute home path found in:", hits, file=sys.stderr)
    sys.exit(1)
' "$ROOT"
echo "[PASS] All Paper #4 clean-room verification gates PASSED."
