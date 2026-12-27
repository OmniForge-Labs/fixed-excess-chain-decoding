# Fixed-Excess $O_r(u^3)$ Algebraic Decoding, Unit-Path Properness, Noisy Experimental Design, and Core Lean 4 Formalization for Boundary-Probed Coupled Chains (Paper #4 — Preprint v1.1.1)

**Author:** Dustin Reed (Omniforge Labs, `research@omniforge.biz`, ORCID: `0009-0001-3463-3143`)
**Status:** Preprint v1.1.1 (Zenodo DOI: `10.5281/zenodo.25626057`; Concept DOI: `10.5281/zenodo.25614992`; superseding archived v1.1.0 `10.5281/zenodo.25619573` and v1.0.0 `10.5281/zenodo.25614993`; not yet externally peer reviewed)
**Series Context:** Fourth paper in the Coupled-Chains series, building directly on Paper #1 (*Balanced Coupled Chains*, v4.1.0, DOI `10.5281/zenodo.25582932`), Paper #2 (*Longer Coupled Chains*, v2.1.1, DOI `10.5281/zenodo.25614422`; Concept DOI `10.5281/zenodo.25590485`), and Paper #3 (*Complete Identifiability Classification and Sharp Measurement Bounds*, v2.0.0, DOI `10.5281/zenodo.25614562`; Concept DOI `10.5281/zenodo.25602014`).

---

## Four-Tier Epistemic Architecture

1. **Tier (i) — Zero-Mathlib Core Lean 4 (`lean/`):** `OptimalMeasurementPaper3.lean` (1,215 lines, 51 theorems, 16 defs) + zero-tactic `OptimalMeasurementPaper3_Statement.lean` (162 lines, 19 bridge theorems `L1a`–`L5d`, 0 `by` tokens) — 1,377 lines total under `leanprover/lean4:v4.36.0`, 0 `sorry`, 0 `native_decide`, `lake env leanchecker --fresh`, axioms strictly `[propext, Quot.sound]` with zero `Classical.choice` (`L4c` uses 0 axioms). Complementing the Core Lean 4 suites across the Coupled-Chains series (including Paper #3's companion formalizations), this suite certifies five finite algebraic, combinatorial, Laurent-basis, and ring-general matrix cores including the uniform small-tail bound (`L1d`).
2. **Tier (ii) — Conventional Proofs (`paper/manuscript.tex` & `paper/supplement.tex`):** Complete modulo the explicitly cited companion results of Papers #2–#3:
   - **Theorem 5 (Section 2, Lemmas 1–4, Algorithm 2.1):** Fixed-excess $O_r(u^3)$ rational inversion for every $r \ge 1$, $u > r(r+1)/4$ at depth $K = 6$ (modulo Paper #3, Theorem 1), sharpened by left denominator clearing $\operatorname{diag}(I_u, D)$ eliminating $h = (\det D)^{-1}$ and saturating by $\det D \neq 0$.
   - **Theorem 9 (Section 3, Lemmas 6–8):** Unconditional unit-path properness over $\mathbb{C}$ via reversed-tail Laurent/Wronskian elimination, exact scheme length $2^{K-3}$ on every complex fiber, and explicit positive real Morse folds (unit curvature $v^T W v = 18/5 = 3.6$).
   - **Theorem 12 (Section 4, Lemmas 10–11):** Sharp depth-6 mixed-entry boundary ($r = u + 2$), full-$R_7$ exhaustion ($r \ge u + 3$), and smooth non-linear compact $1$-manifold lower bound on $\mathbb{R}_{>0}^{u \times L}$ (modulo Paper #2, Theorem 1; splitting $e \ge 1$ vs.\ $e = 0$).
3. **Tier (iii) — Pure-Stdlib Zero-Float Exact Certificates (`python/verify_p3_exact_certs.py`, `data/p3_exact_certs.json`):** AST-audited zero-float, zero-`assert`, zero-`/`, zero-bare-`hash()` verifier (`-I == -IO`, `16/16` live tamper rejections) replaying:
   - Theorem 5 $8/8$ exact $\mathbb{Q}$ Krylov reconstructions ($r = 1..4$), unique blind $\mathbb{Q}$ recovery at $(1, 3)$, observed $(P_{\mathrm{clr}}, P_{\mathrm{clr}}^+)$ exact total degrees $(6,7)$, $(7,8)$, $(8,9)$ across tested $(r,u)$ pairs (below the proved uniform bound $d_{\mathrm{bd}}(r) = 6(2r+3)$) with `3.9x` ($r=1$), `63.5x` ($r=2$), and `2,798.4x` ($r=3$) monomial collapse, and `6/6` exact dual-number $\mathbb{F}_{1{,}000{,}003}$ blind full-rank Jacobians across $r = 1..4$ (`4/4`, `8/8`, `13/13`, `19/19`);
   - Unit-path Laurent colength `4..256` ($m = 2..8$) and exact $\mathbb{Q}$ Sturm `2/2` positive real roots ($m = 2..4$);
   - `43/43` depth-6 + `36/36` odd-depth witnesses, exact $\mathbb{Z}_{>0}$ twins at $(1,8)$ ($\Delta(R_7)_{11} = 74$), degree-16 squarefree simultaneous separation at $(2,6)$, exact $\mathbb{Q}$ Krylov moment parity, and `358` independent Trichotomy cross-validation witnesses + exact $\mathbb{Z}$ Bareiss Hessian det at $(6,2,8)$.
4. **Tier (iv) — Deterministic `float64` Experimental-Design & Conditioning Suite (`python/propA_noise_separation_bench.py`, `data/propA_noise_separation.json`):** Independent SHA-256-seeded benchmarks quantifying the $45.6\times$–$1{,}511.6\times$ median-gap compression ($43.3\times$–$1{,}167.6\times$ per-instance median ratios) on balanced $4^u$-root fibers, the complete $k = 1..6$ Pareto frontier at $(3, 7)$ (`90.6x` jump at $k=2$, canonical diagonals achieving a $1.8\times$ larger worst-case median gap $\Delta_{\min}$ than local D-optimal greedy at $k=3$ while D-optimal achieves lower CRLB and higher average branch accuracy across $k=2..5$ at $\sigma = 10^{-1}$), $9.3\times$–$33.5\times$ fold CRLB stabilization, topological $e=1$ twin limits on $(1,8)$ and $(7,16)$, and direct recovery on a 6-node non-tridiagonal cyclic chordal network (`1.42e-14` Krylov invariance).

*Artifact naming note:* Legacy `Paper3`/`p3`/`propA`/`propB`/`resultD` identifiers in `lean/`, `python/`, and `data/` preserve historical artifact continuity with Paper #3 and verified SHA-256 certificate schemas.

## One-Command Clean-Room Verification

```bash
chmod +x verify_all.sh
LEAN_NUM_THREADS=1 bash verify_all.sh
```
