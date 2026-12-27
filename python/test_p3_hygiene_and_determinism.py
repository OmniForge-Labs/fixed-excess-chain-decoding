#!/usr/bin/env python3
"""
Static AST hygiene + isolated (-I == -IO) exact-verifier check + PYTHONHASHSEED
determinism test for Paper #3.
"""

from __future__ import annotations

import ast
import json
import os
import subprocess
import sys
import tempfile
from pathlib import Path

ALLOWED_VERIFIER_IMPORTS = {
    "__future__",
    "fractions",
    "hashlib",
    "json",
    "math",
    "pathlib",
    "typing",
}


def check_verifier_ast(verifier_path: Path) -> None:
    tree = ast.parse(verifier_path.read_text(encoding="utf-8"), filename=str(verifier_path))
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for alias in node.names:
                root_mod = alias.name.split(".")[0]
                if root_mod not in ALLOWED_VERIFIER_IMPORTS:
                    raise SystemExit(f"Forbidden import in verifier: {alias.name}")
        elif isinstance(node, ast.ImportFrom):
            mod = (node.module or "").split(".")[0]
            if mod not in ALLOWED_VERIFIER_IMPORTS:
                raise SystemExit(f"Forbidden from-import in verifier: {node.module}")
        elif isinstance(node, ast.Assert):
            raise SystemExit(f"Forbidden assert at line {node.lineno} in verifier")
        elif isinstance(node, ast.Constant) and isinstance(node.value, float):
            raise SystemExit(f"Forbidden float literal at line {node.lineno} in verifier")
        elif isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            raise SystemExit(f"Forbidden true-division '/' at line {node.lineno} in verifier")
        elif isinstance(node, ast.Call) and isinstance(node.func, ast.Name):
            if node.func.id in {"float", "hash"}:
                raise SystemExit(f"Forbidden call {node.func.id}() at line {node.lineno} in verifier")


def check_zero_bare_hash(py_dir: Path) -> int:
    files = sorted(py_dir.glob("*.py"))
    for p in files:
        tree = ast.parse(p.read_text(encoding="utf-8"), filename=str(p))
        for node in ast.walk(tree):
            if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "hash":
                raise SystemExit(f"Forbidden bare hash() in {p.name}:{node.lineno}")
    return len(files)


def main() -> None:
    root = Path(__file__).resolve().parent.parent
    py_dir = root / "python"
    verifier = py_dir / "verify_p3_exact_certs.py"
    bench = py_dir / "propA_noise_separation_bench.py"

    check_verifier_ast(verifier)
    n_py = check_zero_bare_hash(py_dir)

    # Byte-identical python3 -I vs python3 -IO
    r_i = subprocess.run([sys.executable, "-I", str(verifier)], capture_output=True, text=True, check=True)
    r_io = subprocess.run([sys.executable, "-IO", str(verifier)], capture_output=True, text=True, check=True)
    if r_i.stdout != r_io.stdout:
        raise SystemExit("python3 -I vs -IO stdout mismatch!")
    summary = json.loads(r_i.stdout)
    if not summary.get("ok") or summary.get("tampers_rejected") != summary.get("tampers_total"):
        raise SystemExit(f"Verifier summary failed: {summary}")

    # PYTHONHASHSEED=1 vs 9999 exact determinism on smoke benchmark
    with tempfile.TemporaryDirectory() as td:
        out1 = Path(td) / "s1.json"
        out2 = Path(td) / "s2.json"
        for seed, outp in [("1", out1), ("9999", out2)]:
            env = dict(os.environ)
            env["PYTHONHASHSEED"] = seed
            subprocess.run(
                [sys.executable, str(bench), "--smoke", "--out", str(outp)],
                env=env,
                capture_output=True,
                text=True,
                check=True,
            )
        d1 = json.loads(out1.read_text(encoding="utf-8"))
        d2 = json.loads(out2.read_text(encoding="utf-8"))
        d1.pop("elapsed_sec", None)
        d2.pop("elapsed_sec", None)
        if d1 != d2:
            raise SystemExit("PYTHONHASHSEED=1 vs 9999 benchmark output differed!")

    print(
        f"[PASS] AST hygiene (0 float, 0 assert, 0 /, 0 bare hash across {n_py} py files), "
        f"-I == -IO ({summary['tampers_rejected']}/{summary['tampers_total']} tampers), "
        f"PYTHONHASHSEED=1 vs 9999 bit-exact determinism."
    )


if __name__ == "__main__":
    main()
