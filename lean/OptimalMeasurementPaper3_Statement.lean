import OptimalMeasurementPaper3

/-!
# Paper #3 — Zero-Tactic Statement Bridge (`OptimalMeasurementPaper3_Statement`)

Human-auditable statement bridge for all five Core Lean 4 theorem groups (L1–L5)
exported to the Paper #3 manuscript:
  - ZERO `by` tactic blocks (direct proof-term delegation only)
  - ZERO `sorry`, ZERO `native_decide`, ZERO custom axioms (`[propext, Quot.sound]` only)
-/

namespace OptimalMeasurementPaper3_Statement

open OptimalMeasurementPaper3

/-- Theorem L1(a): Odd-depth exact signed excess identity (all `d, u, m`). -/
theorem L1a_odd_excess_identity (d u m : Nat) :
    (u : Int) * (m : Int) - (2 * (d : Int)) * (choose2 (u + 1) : Int) =
    signedExcessOdd d u m :=
  OptimalMeasurementPaper3.odd_excess_identity d u m

/-- Theorem L1(b): Even-depth Schur-complement excess identity (all `d, u, m > d*u`). -/
theorem L1b_even_schur_excess_identity (d u m : Nat) (hgt : m > d * u) :
    (u : Int) * (m : Int) - (2 * (d : Int) + 1) * (choose2 (u + 1) : Int) +
      (choose2 ((u - evenParamN d u m) + 1) : Int) =
    signedExcessEven d u m :=
  OptimalMeasurementPaper3.even_schur_excess_identity d u m hgt

/-- Theorem L1(c): Depth-6 specialization `2 * e = r*(r+1) - 4*u` (`r + 1 <= u`). -/
theorem L1c_k6_excess_strip_formula (u r : Nat) (hle : r + 1 ≤ u) :
    2 * signedExcessEven 1 u (u + r) = (r : Int) * ((r : Int) + 1) - 4 * (u : Int) :=
  OptimalMeasurementPaper3.k6_excess_strip_formula u r hle

/-- Theorem L1(d): Uniform small-tail bound (`n <= d`): `C(n,2) - C((n-u)_+,2) <= u*(d-1) < 2*d*u`. -/
theorem L1d_small_tail_strict_bound (d u n : Nat) (hd : d ≥ 1) (hu : u ≥ 1) (hn : n ≤ d) :
    (choose2 n : Int) - (choose2 (n - u) : Int) ≤ (u : Int) * ((d : Int) - 1) ∧
    (choose2 n : Int) - (choose2 (n - u) : Int) < 2 * (d : Int) * (u : Int) :=
  OptimalMeasurementPaper3.small_tail_strict_bound d u n hd hu hn

/-- Theorem L2(a): Maximally balanced bin discrepancy `|n*c - j*u| <= j*(n - j)`. -/
theorem L2a_balanced_discrepancy_bound (u n j a : Nat) (hn : n ≥ 1)
    (hj : j ≤ n) (ha_j : a ≤ j) (ha_r : a ≤ u % n) (hlight : j - a ≤ n - u % n) :
    let q := u / n;
    let c := j * q + a;
    -((j : Int) * ((n : Int) - (j : Int))) ≤ (n : Int) * (c : Int) - (j : Int) * (u : Int) ∧
    (n : Int) * (c : Int) - (j : Int) * (u : Int) ≤ (j : Int) * ((n : Int) - (j : Int)) :=
  OptimalMeasurementPaper3.balanced_discrepancy_bound u n j a hn hj ha_j ha_r hlight

/-- Theorem L2(b): Strict Hall inequality `C(j, 2) < k * c` for `n <= u`, `C(n, 2) < k * u`. -/
theorem L2b_strict_hall_n_le_u (u n k j c : Nat) (hn : n ≥ 1) (hle : n ≤ u) (hk : k ≥ 2)
    (hstrict : choose2 n < k * u) (hj1 : 1 ≤ j) (hjn : j ≤ n)
    (hc_lb : (j : Int) * (u : Int) - (j : Int) * ((n : Int) - (j : Int)) ≤ (n : Int) * (c : Int))
    (hc_ge_j : j ≤ c) :
    choose2 j < k * c :=
  OptimalMeasurementPaper3.strict_hall_n_le_u u n k j c hn hle hk hstrict hj1 hjn hc_lb hc_ge_j

/-- Theorem L2(c): Reverse Hall inequality `2*k*c <= j*(2n - j - 1)` for `n <= u`, `C(n, 2) >= k*u`. -/
theorem L2c_reverse_hall_n_le_u (u n k j c : Nat) (hn : n ≥ 1) (hle : n ≤ u) (hk : k ≥ 2)
    (hge : k * u ≤ choose2 n) (hjn : j ≤ n)
    (hc_ub : (n : Int) * (c : Int) ≤ (j : Int) * (u : Int) + (j : Int) * ((n : Int) - (j : Int))) :
    2 * (k : Int) * (c : Int) ≤ (j : Int) * (2 * (n : Int) - (j : Int) - 1) :=
  OptimalMeasurementPaper3.reverse_hall_n_le_u u n k j c hn hle hk hge hjn hc_ub

/-- Theorem L2(d): Cyclic-clique load dichotomy for `n > u`. -/
theorem L2d_cyclic_clique_load_dichotomy (u n k : Nat) (hu : u ≥ 1) (hgt : u < n) :
    let s := choose2 n - choose2 (n - u)
    2 * s = u * (2 * (n - u) + u - 1) ∧
    (s < k * u → (n - u) + u / 2 ≤ k) ∧
    (k * u ≤ s → k ≤ (n - u) + (u - 1) / 2) :=
  OptimalMeasurementPaper3.cyclic_clique_load_dichotomy u n k hu hgt

/-- Theorem L3(a): Proposition A witness-lemma budget `u*m <= l*C(u+1,2) -> m <= l + floor((l+1)/2)*(u-1)`. -/
theorem L3a_propA_witness_budget (l u m : Nat) (hu : u ≥ 1)
    (hfin : u * m ≤ l * choose2 (u + 1)) :
    m ≤ l + ((l + 1) / 2) * (u - 1) :=
  OptimalMeasurementPaper3.propA_witness_budget l u m hu hfin

/-- Theorem L3(b): Proposition B exact boundary `e(u, u + 2) = D`. -/
theorem L3b_propB_r_eq_u_plus_2 (u : Nat) :
    propBExcess u (u + 2) = (choose2 (u + 1) : Int) :=
  OptimalMeasurementPaper3.propB_r_eq_u_plus_2 u

/-- Theorem L3(c): Proposition B exhaustion `e(u, r) >= D + u` for all `r >= u + 3`. -/
theorem L3c_propB_exhaustion_r_ge_u_plus_3 (u r : Nat) (hr : r ≥ u + 3) :
    propBExcess u r ≥ (choose2 (u + 1) : Int) + (u : Int) :=
  OptimalMeasurementPaper3.propB_exhaustion_r_ge_u_plus_3 u r hr

/-- Theorem L3(d): Incidence-dimension strict gap `u*L + e + (e+1)*(u-1) + 1 = u*L + (e+1)*u` (`u >= 1`). -/
theorem L3d_propB_incidence_strict_gap (u L e : Nat) (hu : u ≥ 1) :
    u * L + e + (e + 1) * (u - 1) + 1 = u * L + (e + 1) * u :=
  OptimalMeasurementPaper3.propB_incidence_strict_gap u L e hu

/-- Theorem L4(a): Proposition C Laurent unit-path action `(z + z^{-1}) e_j = e_{j-1} + e_{j+1}`. -/
theorem L4a_laurent_path_action (j : Nat) (hj : j ≥ 1) (k : Int) :
    shiftPathAction (oddBasisCoeff j) k =
    oddBasisCoeff (j - 1) k + oddBasisCoeff (j + 1) k :=
  OptimalMeasurementPaper3.laurent_path_action j hj k

/-- Theorem L4(b): Proposition C Laurent orthonormality `[z^0](e_i e_j) = -2 * delta_{ij}`. -/
theorem L4b_laurent_orthonormality (i j : Nat) (hi : i ≥ 1) (hj : j ≥ 1) :
    oddBasisZeroTerm i j = if i = j then -2 else 0 :=
  OptimalMeasurementPaper3.laurent_orthonormality i j hi hj

/-- Theorem L4(c): Proposition C Wronskian zero-infinity elimination identity over any `CRing R`. -/
theorem L4c_wronskian_elimination_identity {R : Type u} [CRing R]
    (z A A' B B' C C' P P' threeD two : R)
    (h_eq : CRing.mul C C = CRing.add A (CRing.mul P B))
    (h_deriv : CRing.mul two (CRing.mul C C') =
      CRing.add A' (CRing.add (CRing.mul P' B) (CRing.mul P B')))
    (h_pow : CRing.mul z (CRing.add (CRing.mul P' B) (CRing.mul P B')) =
      CRing.mul (CRing.add (CRing.mul threeD B) (CRing.mul z B')) P) :
    CRing.sub (CRing.mul z (CRing.mul B A'))
      (CRing.mul (CRing.add (CRing.mul threeD B) (CRing.mul z B')) A) =
    CRing.mul C (CRing.sub (CRing.mul two (CRing.mul z (CRing.mul B C')))
      (CRing.mul (CRing.add (CRing.mul threeD B) (CRing.mul z B')) C)) :=
  OptimalMeasurementPaper3.wronskian_elimination_identity z A A' B B' C C' P P' threeD two h_eq h_deriv h_pow

/-- Theorem L5(a): Result D top-left symmetry `Q K_0 = (Q K_0)^T` over any `CRing R`. -/
theorem L5a_resultD_top_left_sym {R : Type u} [CRing R] {u : Nat}
    (Q B : Fin u → Fin u → R) (x b : Fin u → R)
    (hQ : ∀ i j, Q i j = Q j i) (hB : ∀ i j, B i j = B j i) :
    let Hsym : Fin u → Fin u → R :=
      fun i j => CRing.sub (CRing.sub (B i j) (outerProd x b i j)) (outerProd b x i j)
    let K0 := matMul Hsym Q
    ∀ i j, matMul Q K0 i j = matMul Q K0 j i :=
  OptimalMeasurementPaper3.resultD_top_left_sym Q B x b hQ hB

/-- Theorem L5(b): Result D off-diagonal & bottom-right `G`-self-adjointness (`G M = M^T G`) over any `CRing R`. -/
theorem L5b_resultD_G_self_adjoint_blocks {R : Type u} [CRing R] {u r : Nat}
    (Q : Fin u → Fin u → R) (D S : Fin r → Fin r → R) (E : Fin u → Fin r → R)
    (hQ : ∀ i j, Q i j = Q j i) (hD : ∀ a b, D a b = D b a) (hS : ∀ a b, S a b = S b a) :
    (∀ (i : Fin u) (k : Fin r),
      matMul Q (matMul E D) i k = matMul D (matMul (matTrans E) Q) k i) ∧
    (∀ (a b : Fin r),
      matMul D (matMul S D) a b = matMul D (matMul S D) b a) :=
  OptimalMeasurementPaper3.resultD_G_self_adjoint_blocks Q D S E hQ hD hS

/-- Theorem L5(c): Result D `h`-free cleared transfer block `D E^T Q = (E D)^T Q` over any `CRing R`. -/
theorem L5c_resultD_h_free_cleared_block {R : Type u} [CRing R] {u r : Nat}
    (Q : Fin u → Fin u → R) (D : Fin r → Fin r → R) (E : Fin u → Fin r → R)
    (hD : ∀ a b, D a b = D b a) :
    ∀ (k : Fin r) (i : Fin u),
      matMul D (matMul (matTrans E) Q) k i = matMul (matTrans (matMul E D)) Q k i :=
  OptimalMeasurementPaper3.resultD_h_free_cleared_block Q D E hD

/-- Theorem L5(d): Exact positive-orthant box identity over any `CRing R`. -/
theorem L5d_positive_box_identity {R : Type u} [CRing R] {m : Nat}
    (T W : Fin m → Fin m → R) (x z : Fin m → R) (tau b x0 z0 : R)
    (hW_def : ∀ i j, W i j = CRing.sub (if i = j then tau else CRing.zero) (T i j))
    (hW_sym : ∀ i j, W i j = W j i)
    (hWz_x : dotProd x (matVec W z) = x0)
    (hWz_z : dotProd z (matVec W z) = z0) :
    let diff : Fin m → R := fun i => CRing.sub (x i) (CRing.mul b (z i))
    let two_b_x0 := CRing.add (CRing.mul b x0) (CRing.mul b x0)
    dotProd diff (matVec W diff) =
    CRing.add
      (CRing.sub (CRing.mul tau (dotProd x x))
                 (CRing.add (dotProd x (matVec T x)) two_b_x0))
      (CRing.mul (CRing.mul b b) z0) :=
  OptimalMeasurementPaper3.positive_box_identity T W x z tau b x0 z0 hW_def hW_sym hWz_x hWz_z

end OptimalMeasurementPaper3_Statement
