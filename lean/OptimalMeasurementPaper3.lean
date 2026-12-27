/-!
# Optimal Measurement Complexity, Arbitrary-Depth Birationality Trichotomy,
# and Exact Algebraic Degrees for Boundary-Probed Coupled Chains (Paper #3)

Strictly standalone Core Lean 4 (`leanprover/lean4:v4.36.0`):
  - ZERO Mathlib
  - ZERO `sorry` / `admit`
  - ZERO `native_decide` / `bv_decide`
  - ZERO custom axioms (`#print axioms` strictly subset of `[propext, Quot.sound]`,
    zero `Classical.choice`)

Formalizes five universal all-parameter algebraic and combinatorial cores:
  1. Theorem L1 — Arbitrary-Depth Signed Excess & Schur-Rank Identity (all K >= 5, u >= 1)
  2. Theorem L2 — Even-Distribution Discrepancy, Strict Hall, Reverse Hall, and Cyclic-Load
     Inequalities (all u >= 1, n >= 1, k >= 2, j <= n)
  3. Theorem L3 — Proposition A & B Measurement-Budget Algebra (all K >= 5, u >= 1, e >= 0)
  4. Theorem L4 — Proposition C Laurent Path Action, Orthonormality, and Wronskian
     Zero-Infinity Elimination Identity over any `CRing R`
  5. Theorem L5 — Unconditional Result D G-Self-Adjointness, h-Free Cleared Matrix Identity,
     and Positive-Orthant Box Identity over any `CRing R`
-/

namespace OptimalMeasurementPaper3

-- ============================================================================
-- PART 0: Minimal Commutative Ring Class (`CRing R`) and Computable Finite Sums
-- ============================================================================

class CRing (R : Type u) where
  zero : R
  one : R
  add : R → R → R
  mul : R → R → R
  neg : R → R
  add_assoc : ∀ a b c : R, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : R, add a b = add b a
  zero_add : ∀ a : R, add zero a = a
  add_left_neg : ∀ a : R, add (neg a) a = zero
  mul_assoc : ∀ a b c : R, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : R, mul a b = mul b a
  one_mul : ∀ a : R, mul one a = a
  left_distrib : ∀ a b c : R, mul a (add b c) = add (mul a b) (mul a c)

namespace CRing

variable {R : Type u} [CRing R]

def sub (a b : R) : R := add a (neg b)

theorem add_zero (a : R) : add a zero = a := by
  rw [add_comm, zero_add]

theorem add_right_neg (a : R) : add a (neg a) = zero := by
  rw [add_comm, add_left_neg]

theorem mul_one (a : R) : mul a one = a := by
  rw [mul_comm, one_mul]

theorem mul_left_comm (a b c : R) : mul a (mul b c) = mul b (mul a c) := by
  rw [← mul_assoc, mul_comm a b, mul_assoc]

theorem mul_swap_outer (a b c : R) : mul a (mul b c) = mul c (mul b a) := by
  rw [mul_comm b c, mul_left_comm, mul_comm a b]

theorem right_distrib (a b c : R) : mul (add a b) c = add (mul a c) (mul b c) := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem add_left_cancel {a b c : R} (h : add a b = add a c) : b = c := by
  have h1 : add (neg a) (add a b) = add (neg a) (add a c) := congrArg (add (neg a)) h
  rw [← add_assoc, ← add_assoc, add_left_neg, zero_add, zero_add] at h1
  exact h1

theorem mul_zero (a : R) : mul a zero = zero := by
  have h : add (mul a zero) (mul a zero) = add (mul a zero) zero := by
    rw [← left_distrib, zero_add, add_zero]
  exact add_left_cancel h

theorem zero_mul (a : R) : mul zero a = zero := by
  rw [mul_comm, mul_zero]

theorem neg_eq_of_add_eq_zero {a b : R} (h : add a b = zero) : neg a = b := by
  have h1 : add (neg a) (add a b) = add (neg a) zero := congrArg (add (neg a)) h
  rw [← add_assoc, add_left_neg, zero_add, add_zero] at h1
  exact h1.symm

theorem neg_zero : neg (zero : R) = zero :=
  neg_eq_of_add_eq_zero (zero_add zero)

theorem neg_neg (a : R) : neg (neg a) = a :=
  neg_eq_of_add_eq_zero (add_left_neg a)

theorem neg_add (a b : R) : neg (add a b) = add (neg a) (neg b) := by
  apply neg_eq_of_add_eq_zero
  calc
    add (add a b) (add (neg a) (neg b))
        = add (add a (neg a)) (add b (neg b)) := by
            rw [add_assoc, ← add_assoc b (neg a) (neg b), add_comm b (neg a),
                add_assoc (neg a) b (neg b), ← add_assoc]
    _ = add zero zero := by rw [add_right_neg, add_right_neg]
    _ = zero := zero_add zero

theorem mul_neg (a b : R) : mul a (neg b) = neg (mul a b) := by
  symm
  apply neg_eq_of_add_eq_zero
  rw [← left_distrib, add_right_neg, mul_zero]

theorem neg_mul (a b : R) : mul (neg a) b = neg (mul a b) := by
  rw [mul_comm, mul_neg, mul_comm]

theorem sub_self (a : R) : sub a a = zero := add_right_neg a

theorem sub_zero (a : R) : sub a zero = a := by
  unfold sub; rw [neg_zero, add_zero]

theorem left_distrib_sub (a b c : R) : mul a (sub b c) = sub (mul a b) (mul a c) := by
  unfold sub; rw [left_distrib, mul_neg]

theorem right_distrib_sub (a b c : R) : mul (sub a b) c = sub (mul a c) (mul b c) := by
  unfold sub; rw [right_distrib, neg_mul]

/-- Computable finite sum over `Fin n` (zero `Classical.choice`). -/
def finSum : {n : Nat} → (Fin n → R) → R
  | 0, _ => zero
  | _ + 1, f => add (finSum (fun i => f i.castSucc)) (f ⟨_, Nat.lt_succ_self _⟩)

theorem finSum_zero {n : Nat} : finSum (fun _ : Fin n => (zero : R)) = zero := by
  induction n with
  | zero => rfl
  | succ k ih => simp [finSum, ih, zero_add]

theorem finSum_add {n : Nat} (f g : Fin n → R) :
    finSum (fun i => add (f i) (g i)) = add (finSum f) (finSum g) := by
  induction n with
  | zero => simp [finSum, zero_add]
  | succ k ih =>
      simp only [finSum, ih]
      rw [add_assoc, ← add_assoc (finSum fun i => g i.castSucc),
          add_comm (finSum fun i => g i.castSucc) (f ⟨k, Nat.lt_succ_self k⟩),
          add_assoc (f ⟨k, Nat.lt_succ_self k⟩), ← add_assoc]

theorem finSum_neg {n : Nat} (f : Fin n → R) :
    finSum (fun i => neg (f i)) = neg (finSum f) := by
  induction n with
  | zero => simp [finSum, neg_zero]
  | succ k ih => simp only [finSum, ih, neg_add]

theorem finSum_sub {n : Nat} (f g : Fin n → R) :
    finSum (fun i => sub (f i) (g i)) = sub (finSum f) (finSum g) := by
  unfold sub
  rw [finSum_add, finSum_neg]

theorem finSum_mul_left {n : Nat} (c : R) (f : Fin n → R) :
    finSum (fun i => mul c (f i)) = mul c (finSum f) := by
  induction n with
  | zero => simp [finSum, mul_zero]
  | succ k ih => simp only [finSum, ih, left_distrib]

theorem finSum_mul_right {n : Nat} (f : Fin n → R) (c : R) :
    finSum (fun i => mul (f i) c) = mul (finSum f) c := by
  induction n with
  | zero => simp [finSum, zero_mul]
  | succ k ih => simp only [finSum, ih, right_distrib]

theorem finSum_comm {m n : Nat} (f : Fin m → Fin n → R) :
    finSum (fun i => finSum (fun j => f i j)) =
    finSum (fun j => finSum (fun i => f i j)) := by
  induction m with
  | zero => simp [finSum, finSum_zero]
  | succ k ih =>
      simp only [finSum, ih]
      rw [← finSum_add]

theorem finSum_congr {n : Nat} {f g : Fin n → R} (h : ∀ i, f i = g i) :
    finSum f = finSum g := by
  have : f = g := funext h
  rw [this]

/-- Kronecker-delta sum `sum_j (if i = j then tau else 0) * x_j = tau * x_i`. -/
theorem finSum_kronecker {m : Nat} (tau : R) (x : Fin m → R) (i : Fin m) :
    finSum (fun j : Fin m => mul (if i = j then tau else zero) (x j)) = mul tau (x i) := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ k ih =>
      simp only [finSum]
      by_cases hlast : i.val = k
      · have hi_eq : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hlast
        subst hi_eq
        have hprev : finSum (fun j : Fin k =>
            mul (if (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) = j.castSucc then tau else zero)
                (x j.castSucc)) = zero := by
          rw [finSum_congr (g := fun _ : Fin k => (zero : R))]
          · exact finSum_zero
          · intro j
            have hne : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) ≠ j.castSucc := by
              intro heq
              have hv : k = j.val := congrArg Fin.val heq
              have hjlt : j.val < k := j.isLt
              omega
            simp [hne, zero_mul]
        rw [hprev, zero_add]
        simp
      · have hilt : i.val < k := by
          have := i.isLt
          omega
        let i' : Fin k := ⟨i.val, hilt⟩
        have hi_eq : i = i'.castSucc := Fin.ext rfl
        rw [hi_eq]
        have hlast_z : mul (if i'.castSucc = ⟨k, Nat.lt_succ_self k⟩ then tau else zero)
            (x ⟨k, Nat.lt_succ_self k⟩) = zero := by
          have hne : i'.castSucc ≠ ⟨k, Nat.lt_succ_self k⟩ := by
            intro heq
            have hv : i'.val = k := congrArg Fin.val heq
            omega
          simp [hne, zero_mul]
        rw [hlast_z, add_zero]
        have hcongr : finSum (fun j : Fin k =>
            mul (if i'.castSucc = j.castSucc then tau else zero) (x j.castSucc)) =
            finSum (fun j : Fin k =>
            mul (if i' = j then tau else zero) (x j.castSucc)) := by
          apply finSum_congr
          intro j
          by_cases h : i' = j
          · subst h; simp
          · have h2 : i'.castSucc ≠ j.castSucc := by
              intro heq
              apply h
              exact Fin.ext (congrArg (fun x : Fin (k + 1) => x.val) heq)
            simp [h, h2]
        rw [hcongr]
        exact ih (fun j => x j.castSucc) i'

/-- Concrete `CRing Int` instance (non-vacuity witness). -/
instance : CRing Int where
  zero := 0
  one := 1
  add := Int.add
  mul := Int.mul
  neg := Int.neg
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  add_left_neg := Int.add_left_neg
  mul_assoc := Int.mul_assoc
  mul_comm := Int.mul_comm
  one_mul := Int.one_mul
  left_distrib := Int.mul_add

end CRing

-- ============================================================================
-- Helper lemmas for Int/Nat casts and exact order cancellation (zero Classical.choice)
-- ============================================================================

private theorem int_le_of_mul_le_mul_pos_left {n a b : Int} (hn : 0 < n) (h : n * a ≤ n * b) :
    a ≤ b := by
  by_cases hle : a ≤ b
  · exact hle
  · have hgt : b < a := by omega
    have hmul : n * b < n * a := Int.mul_lt_mul_of_pos_left hgt hn
    omega

private theorem int_lt_of_mul_lt_mul_pos_left {n a b : Int} (hn : 0 < n) (h : n * a < n * b) :
    a < b := by
  by_cases hlt : a < b
  · exact hlt
  · have hge : b ≤ a := by omega
    have hmul : n * b ≤ n * a := Int.mul_le_mul_of_nonneg_left hge (by omega)
    omega

private theorem ofNat_mul_eq (a b : Nat) : ((a * b : Nat) : Int) = (a : Int) * (b : Int) :=
  Int.natCast_mul a b

private theorem ofNat_add_eq (a b : Nat) : ((a + b : Nat) : Int) = (a : Int) + (b : Int) :=
  Int.natCast_add a b

-- ============================================================================
-- PART 1: Theorem L1 — Arbitrary-Depth Signed Excess & Schur-Rank Equivalence
-- ============================================================================

section SignedExcess

/-- Binomial coefficient `n * (n - 1) / 2` for `n : Nat`. -/
def choose2 (n : Nat) : Nat := n * (n - 1) / 2

theorem two_mul_choose2 (n : Nat) : 2 * choose2 n = n * (n - 1) := by
  unfold choose2
  cases n with
  | zero => simp
  | succ k =>
      have h_even : 2 ∣ (k + 1) * k := by
        have hmod : k % 2 = 0 ∨ k % 2 = 1 := by omega
        cases hmod with
        | inl h0 =>
            refine ⟨(k + 1) * (k / 2), ?_⟩
            have hk : k = 2 * (k / 2) := by omega
            calc
              (k + 1) * k = (k + 1) * (2 * (k / 2)) := by rw [← hk]
              _ = 2 * ((k + 1) * (k / 2)) := by
                rw [← Nat.mul_assoc, Nat.mul_comm (k + 1) 2, Nat.mul_assoc]
        | inr h1 =>
            refine ⟨((k + 1) / 2) * k, ?_⟩
            have hk1 : k + 1 = 2 * ((k + 1) / 2) := by omega
            calc
              (k + 1) * k = (2 * ((k + 1) / 2)) * k := by rw [← hk1]
              _ = 2 * (((k + 1) / 2) * k) := Nat.mul_assoc 2 _ k
      exact Nat.mul_div_cancel' h_even

theorem two_mul_choose2_succ (n : Nat) : 2 * choose2 (n + 1) = n * (n + 1) := by
  have h := two_mul_choose2 (n + 1)
  simpa [Nat.mul_comm] using h

theorem two_mul_choose2_int (n : Nat) (hn : n ≥ 1) :
    (2 : Int) * (choose2 n : Int) = (n : Int) * ((n : Int) - 1) := by
  have hnat := two_mul_choose2 n
  have hcast : ((2 * choose2 n : Nat) : Int) = ((n * (n - 1) : Nat) : Int) :=
    congrArg Int.ofNat hnat
  rw [Int.natCast_mul, Int.natCast_mul] at hcast
  have hsub : ((n - 1 : Nat) : Int) = (n : Int) - 1 := by omega
  rw [hsub] at hcast
  exact hcast

theorem two_mul_choose2_succ_int (n : Nat) :
    (2 : Int) * (choose2 (n + 1) : Int) = (n : Int) * ((n : Int) + 1) := by
  have hnat := two_mul_choose2_succ n
  have hcast : ((2 * choose2 (n + 1) : Nat) : Int) = ((n * (n + 1) : Nat) : Int) :=
    congrArg Int.ofNat hnat
  rw [Int.natCast_mul, Int.natCast_mul, Int.natCast_add] at hcast
  exact hcast

/-- Odd-depth (`K = 2d + 3`, `d >= 1`) signed excess `e_odd = u * (m - d*(u + 1))`. -/
def signedExcessOdd (d u m : Nat) : Int :=
  (u : Int) * ((m : Int) - (d : Int) * ((u : Int) + 1))

/-- Even-depth (`K = 2d + 4`, `d >= 1`) tail parameter `n = m + d - d*u` (for `m > d*u`). -/
def evenParamN (d u m : Nat) : Nat :=
  m + d - d * u

/-- Even-depth skew count `s = C(n, 2) - C((n - u)_+, 2)` as `Int`. -/
def evenSkewS (d u m : Nat) : Int :=
  let n := evenParamN d u m
  (choose2 n : Int) - (choose2 (n - u) : Int)

/-- Even-depth (`K = 2d + 4`, `d >= 1`) signed excess `e_even = s - 2*d*u`. -/
def signedExcessEven (d u m : Nat) : Int :=
  evenSkewS d u m - 2 * (d : Int) * (u : Int)

/-- Theorem L1(a): Odd-depth exact ambient-vs-unknown excess identity for all `d, u, m`. -/
theorem odd_excess_identity (d u m : Nat) :
    (u : Int) * (m : Int) - (2 * (d : Int)) * (choose2 (u + 1) : Int) =
    signedExcessOdd d u m := by
  unfold signedExcessOdd
  have h2 := two_mul_choose2_succ_int u
  have hmul : (2 * (d : Int)) * (choose2 (u + 1) : Int) =
      (d : Int) * ((2 : Int) * (choose2 (u + 1) : Int)) := by
    rw [Int.mul_comm (2 : Int) (d : Int), Int.mul_assoc]
  rw [hmul, h2, Int.mul_sub]
  have hcomm : (d : Int) * ((u : Int) * ((u : Int) + 1)) =
      (u : Int) * ((d : Int) * ((u : Int) + 1)) := by
    rw [← Int.mul_assoc, Int.mul_comm (d : Int) (u : Int), Int.mul_assoc]
  rw [hcomm]

private theorem int_even_schur_aux_le (d u m n : Int) (hn : n = m - d * u + d) :
    2 * (u * m) - (2 * d + 1) * (u * (u + 1)) + (u - n + 1) * (u - n) =
    n * (n - 1) - 4 * d * u := by
  have hm : m = n + d * u - d := by omega
  rw [hm]
  have h1 : 2 * (u * (n + d * u - d)) = 2 * (u * n) + 2 * (d * (u * u)) - 2 * (d * u) := by
    have ha : u * (n + d * u - d) = u * n + d * (u * u) - d * u := by
      rw [Int.mul_sub, Int.mul_add]
      have p1 : u * (d * u) = d * (u * u) := by rw [← Int.mul_assoc, Int.mul_comm u d, Int.mul_assoc]
      have p2 : u * d = d * u := Int.mul_comm u d
      rw [p1, p2]
    rw [ha, Int.mul_sub, Int.mul_add]
  have h2 : (2 * d + 1) * (u * (u + 1)) = 2 * (d * (u * u)) + 2 * (d * u) + u * u + u := by
    rw [Int.add_mul, Int.one_mul, Int.mul_add u u 1, Int.mul_one, Int.mul_add (2 * d), Int.mul_assoc 2 d (u * u), Int.mul_assoc 2 d u]
    omega
  have h3 : (u - n + 1) * (u - n) = u * u - 2 * (u * n) + n * n + u - n := by
    rw [Int.add_mul, Int.one_mul, Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm n u]
    omega
  have h4 : n * (n - 1) = n * n - n := by rw [Int.mul_sub, Int.mul_one]
  have h5 : 4 * d * u = 4 * (d * u) := Int.mul_assoc 4 d u
  omega

private theorem int_even_schur_aux_gt (d u m n : Int) (hn : n = m - d * u + d) :
    2 * (u * m) - (2 * d + 1) * (u * (u + 1)) =
    n * (n - 1) - (n - u) * (n - u - 1) - 4 * d * u := by
  have hm : m = n + d * u - d := by omega
  rw [hm]
  have h1 : 2 * (u * (n + d * u - d)) = 2 * (u * n) + 2 * (d * (u * u)) - 2 * (d * u) := by
    have ha : u * (n + d * u - d) = u * n + d * (u * u) - d * u := by
      rw [Int.mul_sub, Int.mul_add]
      have p1 : u * (d * u) = d * (u * u) := by rw [← Int.mul_assoc, Int.mul_comm u d, Int.mul_assoc]
      have p2 : u * d = d * u := Int.mul_comm u d
      rw [p1, p2]
    rw [ha, Int.mul_sub, Int.mul_add]
  have h2 : (2 * d + 1) * (u * (u + 1)) = 2 * (d * (u * u)) + 2 * (d * u) + u * u + u := by
    rw [Int.add_mul, Int.one_mul, Int.mul_add u u 1, Int.mul_one, Int.mul_add (2 * d), Int.mul_assoc 2 d (u * u), Int.mul_assoc 2 d u]
    omega
  have h3 : n * (n - 1) = n * n - n := by rw [Int.mul_sub, Int.mul_one]
  have h4 : (n - u) * (n - u - 1) = n * n - 2 * (u * n) + u * u - n + u := by
    rw [Int.mul_sub, Int.mul_one, Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm n u]
    omega
  have h5 : 4 * d * u = 4 * (d * u) := Int.mul_assoc 4 d u
  omega

/-- Theorem L1(b): Exact all-depth even Schur-complement excess identity for ALL `d, u, m > d*u`:
    `u*m - (2d + 1)*C(u+1, 2) + C((u - n)_+ + 1, 2) = s - 2*d*u = signedExcessEven d u m`. -/
theorem even_schur_excess_identity (d u m : Nat) (hgt : m > d * u) :
    (u : Int) * (m : Int) - (2 * (d : Int) + 1) * (choose2 (u + 1) : Int) +
      (choose2 ((u - evenParamN d u m) + 1) : Int) =
    signedExcessEven d u m := by
  unfold signedExcessEven evenSkewS
  let n := evenParamN d u m
  have hn_def : n = m + d - d * u := rfl
  have hn_pos : n ≥ 1 := by omega
  have hdu_cast : ((d * u : Nat) : Int) = (d : Int) * (u : Int) := Int.natCast_mul d u
  have hn_int : (n : Int) = (m : Int) - (d : Int) * (u : Int) + (d : Int) := by omega
  have h2u := two_mul_choose2_succ_int u
  have h2n := two_mul_choose2_int n hn_pos
  have hmul_u : (2 : Int) * ((2 * (d : Int) + 1) * (choose2 (u + 1) : Int)) =
      (2 * (d : Int) + 1) * ((u : Int) * ((u : Int) + 1)) := by
    rw [← Int.mul_assoc, Int.mul_comm (2 : Int) (2 * (d : Int) + 1), Int.mul_assoc, h2u]
  by_cases hle : n ≤ u
  · have h_nu0 : n - u = 0 := Nat.sub_eq_zero_of_le hle
    have hc0 : choose2 (n - u) = 0 := by rw [h_nu0]; rfl
    have h2un_raw := two_mul_choose2_succ_int (u - n)
    have hsub : ((u - n : Nat) : Int) = (u : Int) - (n : Int) := by omega
    have h2un : (2 : Int) * (choose2 ((u - n) + 1) : Int) =
        ((u : Int) - (n : Int) + 1) * ((u : Int) - (n : Int)) := by
      rw [hsub, Int.mul_comm ((u : Int) - (n : Int)) ((u : Int) - (n : Int) + 1)] at h2un_raw
      exact h2un_raw
    have hcore := int_even_schur_aux_le (d : Int) (u : Int) (m : Int) (n : Int) hn_int
    have h4du : 4 * (d : Int) * (u : Int) = 2 * (2 * (d : Int) * (u : Int)) := by
      rw [Int.mul_assoc 4, Int.mul_assoc 2, ← Int.mul_assoc 2 2]; rfl
    change (u : Int) * (m : Int) - (2 * (d : Int) + 1) * (choose2 (u + 1) : Int) +
      (choose2 ((u - n) + 1) : Int) =
      (choose2 n : Int) - (choose2 (n - u) : Int) - 2 * (d : Int) * (u : Int)
    rw [hc0]
    omega
  · have hgt_u : u < n := Nat.lt_of_not_ge hle
    have h_un0 : u - n = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_lt hgt_u)
    have hc0 : choose2 ((u - n) + 1) = 0 := by rw [h_un0]; rfl
    have h2nu_raw := two_mul_choose2_int (n - u) (by omega)
    have hsub : ((n - u : Nat) : Int) = (n : Int) - (u : Int) := by omega
    have h2nu : (2 : Int) * (choose2 (n - u) : Int) =
        ((n : Int) - (u : Int)) * ((n : Int) - (u : Int) - 1) := by
      rw [hsub] at h2nu_raw
      exact h2nu_raw
    have hcore := int_even_schur_aux_gt (d : Int) (u : Int) (m : Int) (n : Int) hn_int
    have h4du : 4 * (d : Int) * (u : Int) = 2 * (2 * (d : Int) * (u : Int)) := by
      rw [Int.mul_assoc 4, Int.mul_assoc 2, ← Int.mul_assoc 2 2]; rfl
    change (u : Int) * (m : Int) - (2 * (d : Int) + 1) * (choose2 (u + 1) : Int) +
      (choose2 ((u - n) + 1) : Int) =
      (choose2 n : Int) - (choose2 (n - u) : Int) - 2 * (d : Int) * (u : Int)
    rw [hc0]
    omega

/-- Theorem L1(c): Exact `K = 6` (`d = 1`, `m = u + r`) specialization:
    when `r + 1 <= u`, `2 * signedExcessEven 1 u (u + r) = r*(r + 1) - 4*u`. -/
theorem k6_excess_strip_formula (u r : Nat) (hle : r + 1 ≤ u) :
    2 * signedExcessEven 1 u (u + r) = (r : Int) * ((r : Int) + 1) - 4 * (u : Int) := by
  unfold signedExcessEven evenSkewS evenParamN
  have hn : u + r + 1 - 1 * u = r + 1 := by omega
  have h0 : r + 1 - u = 0 := Nat.sub_eq_zero_of_le hle
  have hc0 : choose2 0 = 0 := rfl
  have h2r := two_mul_choose2_succ_int r
  simp only [hn, h0, hc0]
  omega

/-- Theorem L1(d): Uniform small-tail bound closing the `n <= d` edge case (e.g., `d = 5, u = 1`):
    for all `d >= 1`, `u >= 1`, `n <= d`, `choose2 n - choose2 (n - u) <= u * (d - 1) < 2 * d * u`. -/
theorem small_tail_strict_bound (d u n : Nat) (hd : d ≥ 1) (hu : u ≥ 1) (hn : n ≤ d) :
    (choose2 n : Int) - (choose2 (n - u) : Int) ≤ (u : Int) * ((d : Int) - 1) ∧
    (choose2 n : Int) - (choose2 (n - u) : Int) < 2 * (d : Int) * (u : Int) := by
  have hle_ud : (choose2 n : Int) - (choose2 (n - u) : Int) ≤ (u : Int) * ((d : Int) - 1) := by
    by_cases hnu : n ≤ u
    · have h0 : n - u = 0 := Nat.sub_eq_zero_of_le hnu
      have hc0 : choose2 0 = 0 := rfl
      rw [h0, hc0]
      have h2n : 2 * choose2 n = n * (n - 1) := two_mul_choose2 n
      have hprod : n * (n - 1) ≤ u * (d - 1) :=
        Nat.mul_le_mul hnu (Nat.sub_le_sub_right hn 1)
      have h2le : 2 * choose2 n ≤ 2 * (u * (d - 1)) := by omega
      have hnat_le : choose2 n ≤ u * (d - 1) := by omega
      have hcast : (choose2 n : Int) ≤ ((u * (d - 1) : Nat) : Int) :=
        Int.ofNat_le.mpr hnat_le
      rw [Int.natCast_mul] at hcast
      have hsub : ((d - 1 : Nat) : Int) = (d : Int) - 1 := by omega
      rw [hsub] at hcast
      omega
    · have hgt : u < n := Nat.lt_of_not_ge hnu
      have h2n := two_mul_choose2_int n (by omega)
      have h2nu_raw := two_mul_choose2_int (n - u) (by omega)
      have hsub_nu : ((n - u : Nat) : Int) = (n : Int) - (u : Int) := by omega
      rw [hsub_nu] at h2nu_raw
      have hdiff : (n : Int) * ((n : Int) - 1) - ((n : Int) - (u : Int)) * ((n : Int) - (u : Int) - 1) =
          (u : Int) * (2 * (n : Int) - (u : Int) - 1) := by
        rw [Int.mul_sub, Int.mul_one, Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_one,
            Int.mul_sub, Int.mul_sub, Int.mul_one, Int.mul_sub, Int.mul_sub, Int.mul_one,
            Int.mul_comm (n : Int) (u : Int)]
        have h2un : (u : Int) * (2 * (n : Int)) = 2 * ((u : Int) * (n : Int)) := by
          rw [← Int.mul_assoc, Int.mul_comm (u : Int) 2, Int.mul_assoc]
        rw [h2un]
        omega
      have hlin : 2 * (n : Int) - (u : Int) - 1 ≤ 2 * ((d : Int) - 1) := by omega
      have hmul : (u : Int) * (2 * (n : Int) - (u : Int) - 1) ≤ (u : Int) * (2 * ((d : Int) - 1)) :=
        Int.mul_le_mul_of_nonneg_left hlin (by omega)
      have hcomm2 : (u : Int) * (2 * ((d : Int) - 1)) = 2 * ((u : Int) * ((d : Int) - 1)) := by
        rw [← Int.mul_assoc, Int.mul_comm (u : Int) 2, Int.mul_assoc]
      omega
  have hlt_2du : (u : Int) * ((d : Int) - 1) < 2 * (d : Int) * (u : Int) := by
    have hmul_sub : (u : Int) * ((d : Int) - 1) = (u : Int) * (d : Int) - (u : Int) := by
      rw [Int.mul_sub, Int.mul_one]
    have hcomm_du : 2 * (d : Int) * (u : Int) = 2 * ((u : Int) * (d : Int)) := by
      rw [Int.mul_assoc 2, Int.mul_comm (d : Int) (u : Int)]
    have hpos : (1 : Int) ≤ (u : Int) * (d : Int) := by
      have h1 : 1 * 1 ≤ u * d := Nat.mul_le_mul hu hd
      have hcast := Int.ofNat_le.mpr h1
      rw [Int.natCast_mul] at hcast
      omega
    omega
  exact ⟨hle_ud, Int.lt_of_le_of_lt hle_ud hlt_2du⟩

end SignedExcess

-- ============================================================================
-- PART 2: Theorem L2 — Even-Distribution Discrepancy, Strict Hall,
--         Reverse Hall, and Cyclic-Clique Load Bounds
-- ============================================================================

section TrichotomyCombinatorics

/-- Theorem L2(a): Exact integer discrepancy bound for maximally balanced bin counts:
    `|n * c - j * u| <= j * (n - j)` for `c = j * (u / n) + a`. -/
theorem balanced_discrepancy_bound (u n j a : Nat) (hn : n ≥ 1)
    (hj : j ≤ n) (ha_j : a ≤ j) (ha_r : a ≤ u % n) (hlight : j - a ≤ n - u % n) :
    let q := u / n;
    let c := j * q + a;
    -((j : Int) * ((n : Int) - (j : Int))) ≤ (n : Int) * (c : Int) - (j : Int) * (u : Int) ∧
    (n : Int) * (c : Int) - (j : Int) * (u : Int) ≤ (j : Int) * ((n : Int) - (j : Int)) := by
  intro q c
  let rem := u % n
  have hdiv : u = n * q + rem := (Nat.div_add_mod u n).symm
  have hrem_lt : rem < n := Nat.mod_lt u hn
  have hdiff : (n : Int) * (c : Int) - (j : Int) * (u : Int) =
      (n : Int) * (a : Int) - (j : Int) * (rem : Int) := by
    have hc_eq : (c : Int) = (j : Int) * (q : Int) + (a : Int) := by
      change ((j * q + a : Nat) : Int) = (j : Int) * (q : Int) + (a : Int)
      rw [Int.natCast_add, Int.natCast_mul]
    have hu_eq : (u : Int) = (n : Int) * (q : Int) + (rem : Int) := by
      have h1 : (u : Int) = ((n * q + rem : Nat) : Int) := congrArg Int.ofNat hdiv
      rw [Int.natCast_add, Int.natCast_mul] at h1
      exact h1
    rw [hc_eq, hu_eq]
    have h1 : (n : Int) * ((j : Int) * (q : Int) + (a : Int)) =
        (n : Int) * (j : Int) * (q : Int) + (n : Int) * (a : Int) := by
      rw [Int.mul_add, Int.mul_assoc]
    have h2 : (j : Int) * ((n : Int) * (q : Int) + (rem : Int)) =
        (n : Int) * (j : Int) * (q : Int) + (j : Int) * (rem : Int) := by
      rw [Int.mul_add, ← Int.mul_assoc, Int.mul_comm (j : Int) (n : Int)]
    omega
  rw [hdiff]
  constructor
  · have h_alg : (j : Int) * ((n : Int) - (j : Int)) + ((n : Int) * (a : Int) - (j : Int) * (rem : Int)) =
        ((n : Int) - (j : Int)) * (a : Int) + (j : Int) * (((n : Int) - (rem : Int)) - ((j : Int) - (a : Int))) := by
      rw [Int.mul_sub, Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_comm (j : Int) (a : Int)]
      omega
    have ht1 : (0 : Int) ≤ ((n : Int) - (j : Int)) * (a : Int) :=
      Int.mul_nonneg (by omega) (by omega)
    have ht2 : (0 : Int) ≤ (j : Int) * (((n : Int) - (rem : Int)) - ((j : Int) - (a : Int))) :=
      Int.mul_nonneg (by omega) (by omega)
    omega
  · have h_alg : (j : Int) * ((n : Int) - (j : Int)) - ((n : Int) * (a : Int) - (j : Int) * (rem : Int)) =
        ((n : Int) - (j : Int)) * ((j : Int) - (a : Int)) + (j : Int) * ((rem : Int) - (a : Int)) := by
      rw [Int.mul_sub, Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_comm (j : Int) (n : Int)]
      omega
    have ht1 : (0 : Int) ≤ ((n : Int) - (j : Int)) * ((j : Int) - (a : Int)) :=
      Int.mul_nonneg (by omega) (by omega)
    have ht2 : (0 : Int) ≤ (j : Int) * ((rem : Int) - (a : Int)) :=
      Int.mul_nonneg (by omega) (by omega)
    omega

/-- Theorem L2(b): Strict Hall inequality `C(j, 2) < k * c` for `n <= u` and `C(n, 2) < k * u`. -/
theorem strict_hall_n_le_u (u n k j c : Nat) (hn : n ≥ 1) (_hle : n ≤ u) (hk : k ≥ 2)
    (hstrict : choose2 n < k * u) (hj1 : 1 ≤ j) (hjn : j ≤ n)
    (hc_lb : (j : Int) * (u : Int) - (j : Int) * ((n : Int) - (j : Int)) ≤ (n : Int) * (c : Int))
    (hc_ge_j : j ≤ c) :
    choose2 j < k * c := by
  have h2j : 2 * choose2 j = j * (j - 1) := two_mul_choose2 j
  have h2n_int := two_mul_choose2_int n hn
  have h2j_int := two_mul_choose2_int j hj1
  by_cases hsmall : n ≤ 2 * k
  · have hjn1 : j - 1 < 2 * k := by omega
    have h1 : j * (j - 1) < 2 * k * j := by
      have := Nat.mul_lt_mul_of_pos_left hjn1 (by omega : 0 < j)
      simpa [Nat.mul_comm] using this
    have h2 : 2 * k * j ≤ 2 * k * c := Nat.mul_le_mul_left (2 * k) hc_ge_j
    have h2kc : 2 * k * c = 2 * (k * c) := Nat.mul_assoc 2 k c
    omega
  · have hku_int : (n : Int) * ((n : Int) - 1) + 2 ≤ 2 * (k : Int) * (u : Int) := by
      have hstr_int : (choose2 n : Int) + 1 ≤ ((k * u : Nat) : Int) := by omega
      rw [Int.natCast_mul] at hstr_int
      have h2ku : 2 * (k : Int) * (u : Int) = 2 * ((k : Int) * (u : Int)) := Int.mul_assoc 2 _ _
      omega
    have hmul_lb : (2 * (k : Int)) * ((j : Int) * (u : Int) - (j : Int) * ((n : Int) - (j : Int))) ≤
        (2 * (k : Int)) * ((n : Int) * (c : Int)) :=
      Int.mul_le_mul_of_nonneg_left hc_lb (by omega)
    have hj_ku : (j : Int) * ((n : Int) * ((n : Int) - 1) + 2) ≤
        (2 * (k : Int)) * ((j : Int) * (u : Int)) := by
      have h1 := Int.mul_le_mul_of_nonneg_left hku_int (by omega : (0 : Int) ≤ (j : Int))
      have h2 : (j : Int) * (2 * (k : Int) * (u : Int)) = (2 * (k : Int)) * ((j : Int) * (u : Int)) := by
        rw [← Int.mul_assoc, Int.mul_comm (j : Int) (2 * (k : Int)), Int.mul_assoc]
      omega
    have h_ident :
        (j : Int) * ((n : Int) * ((n : Int) - 1) + 2) -
        (2 * (k : Int)) * ((j : Int) * ((n : Int) - (j : Int))) -
        (n : Int) * ((j : Int) * ((j : Int) - 1)) =
        (j : Int) * ((n : Int) - (j : Int)) * ((n : Int) - 2 * (k : Int)) + 2 * (j : Int) := by
      have p1 : (j : Int) * ((n : Int) * ((n : Int) - 1) + 2) =
          (j : Int) * (n : Int) * (n : Int) - (j : Int) * (n : Int) + 2 * (j : Int) := by
        rw [Int.mul_add, Int.mul_sub (n : Int), Int.mul_one, Int.mul_sub (j : Int), ← Int.mul_assoc, Int.mul_comm (j : Int) 2]
      have p2 : (2 * (k : Int)) * ((j : Int) * ((n : Int) - (j : Int))) =
          (j : Int) * ((n : Int) - (j : Int)) * (2 * (k : Int)) := Int.mul_comm _ _
      have p3 : (n : Int) * ((j : Int) * ((j : Int) - 1)) =
          (j : Int) * (n : Int) * (j : Int) - (j : Int) * (n : Int) := by
        rw [Int.mul_sub (j : Int), Int.mul_one, Int.mul_sub (n : Int), ← Int.mul_assoc, Int.mul_comm (n : Int) (j : Int)]
      have p4 : (j : Int) * ((n : Int) - (j : Int)) * ((n : Int) - 2 * (k : Int)) =
          (j : Int) * (n : Int) * (n : Int) - (j : Int) * (n : Int) * (j : Int) -
          (j : Int) * ((n : Int) - (j : Int)) * (2 * (k : Int)) := by
        rw [Int.mul_sub]
        congr 1
        rw [Int.mul_sub, Int.sub_mul]
        congr 1
        rw [Int.mul_assoc, Int.mul_comm (j : Int) (n : Int), ← Int.mul_assoc, Int.mul_comm (n : Int) (j : Int)]
      omega
    have h_pos1 : (0 : Int) ≤ (j : Int) * ((n : Int) - (j : Int)) * ((n : Int) - 2 * (k : Int)) :=
      Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)
    have h_strict_int : (n : Int) * ((j : Int) * ((j : Int) - 1)) < (n : Int) * (2 * (k : Int) * (c : Int)) := by
      have hrew : (2 * (k : Int)) * ((n : Int) * (c : Int)) = (n : Int) * (2 * (k : Int) * (c : Int)) := by
        rw [← Int.mul_assoc, Int.mul_comm (2 * (k : Int)) (n : Int), Int.mul_assoc, Int.mul_assoc]
      have hdist : (2 * (k : Int)) * ((j : Int) * (u : Int) - (j : Int) * ((n : Int) - (j : Int))) =
          (2 * (k : Int)) * ((j : Int) * (u : Int)) - (2 * (k : Int)) * ((j : Int) * ((n : Int) - (j : Int))) :=
        Int.mul_sub _ _ _
      omega
    have h_cancel : (j : Int) * ((j : Int) - 1) < 2 * (k : Int) * (c : Int) :=
      int_lt_of_mul_lt_mul_pos_left (by omega : (0 : Int) < (n : Int)) h_strict_int
    have hkc : ((k * c : Nat) : Int) = (k : Int) * (c : Int) := Int.natCast_mul k c
    have h2kc : 2 * (k : Int) * (c : Int) = 2 * ((k : Int) * (c : Int)) := Int.mul_assoc 2 _ _
    omega

/-- Theorem L2(c): Reverse-Hall inequality `2*k*c <= j*(2n - j - 1)` for `n <= u` and `C(n, 2) >= k*u`. -/
theorem reverse_hall_n_le_u (u n k j c : Nat) (hn : n ≥ 1) (hle : n ≤ u) (hk : k ≥ 2)
    (hge : k * u ≤ choose2 n) (hjn : j ≤ n)
    (hc_ub : (n : Int) * (c : Int) ≤ (j : Int) * (u : Int) + (j : Int) * ((n : Int) - (j : Int))) :
    2 * (k : Int) * (c : Int) ≤ (j : Int) * (2 * (n : Int) - (j : Int) - 1) := by
  have h2n : 2 * choose2 n = n * (n - 1) := two_mul_choose2 n
  have h2n_int := two_mul_choose2_int n hn
  have h2ku_nat : 2 * k * u = 2 * (k * u) := Nat.mul_assoc 2 k u
  have hku : 2 * k * u ≤ n * (n - 1) := by omega
  have hn_gt_2k : 2 * k < n := by
    have h1 : 2 * k * n ≤ 2 * k * u := Nat.mul_le_mul_left (2 * k) hle
    have h2 : 2 * k * n ≤ n * (n - 1) := Nat.le_trans h1 hku
    have h3 : n * (2 * k) ≤ n * (n - 1) := by simpa [Nat.mul_comm] using h2
    have h4 : 2 * k ≤ n - 1 := Nat.le_of_mul_le_mul_left h3 (by omega : 0 < n)
    omega
  have hku_int : 2 * (k : Int) * (u : Int) ≤ (n : Int) * ((n : Int) - 1) := by
    have hge_int : ((k * u : Nat) : Int) ≤ (choose2 n : Int) := by omega
    rw [Int.natCast_mul] at hge_int
    have h2ku : 2 * (k : Int) * (u : Int) = 2 * ((k : Int) * (u : Int)) := Int.mul_assoc 2 _ _
    omega
  have hmul_ub : (2 * (k : Int)) * ((n : Int) * (c : Int)) ≤
      (2 * (k : Int)) * ((j : Int) * (u : Int) + (j : Int) * ((n : Int) - (j : Int))) :=
    Int.mul_le_mul_of_nonneg_left hc_ub (by omega)
  have hj_ku : (2 * (k : Int)) * ((j : Int) * (u : Int)) ≤ (j : Int) * ((n : Int) * ((n : Int) - 1)) := by
    have h1 := Int.mul_le_mul_of_nonneg_left hku_int (by omega : (0 : Int) ≤ (j : Int))
    have h2 : (j : Int) * (2 * (k : Int) * (u : Int)) = (2 * (k : Int)) * ((j : Int) * (u : Int)) := by
      rw [← Int.mul_assoc, Int.mul_comm (j : Int) (2 * (k : Int)), Int.mul_assoc]
    omega
  have h_ident :
      (n : Int) * ((j : Int) * (2 * (n : Int) - (j : Int) - 1)) -
      ((j : Int) * ((n : Int) * ((n : Int) - 1)) + (2 * (k : Int)) * ((j : Int) * ((n : Int) - (j : Int)))) =
      (j : Int) * ((n : Int) - (j : Int)) * ((n : Int) - 2 * (k : Int)) := by
    have p1 : (n : Int) * ((j : Int) * (2 * (n : Int) - (j : Int) - 1)) =
        2 * ((j : Int) * (n : Int) * (n : Int)) - (j : Int) * (n : Int) * (j : Int) - (j : Int) * (n : Int) := by
      rw [← Int.mul_assoc, Int.mul_comm (n : Int) (j : Int), Int.mul_sub, Int.mul_sub, Int.mul_one]
      congr 1; congr 1
      rw [Int.mul_comm ((j : Int) * (n : Int)) (2 * (n : Int)), Int.mul_assoc, Int.mul_comm (n : Int)]
    have p2 : (j : Int) * ((n : Int) * ((n : Int) - 1)) =
        (j : Int) * (n : Int) * (n : Int) - (j : Int) * (n : Int) := by
      rw [Int.mul_sub, Int.mul_one, Int.mul_sub, Int.mul_assoc]
    have p3 : (2 * (k : Int)) * ((j : Int) * ((n : Int) - (j : Int))) =
        (j : Int) * ((n : Int) - (j : Int)) * (2 * (k : Int)) := Int.mul_comm _ _
    have p4 : (j : Int) * ((n : Int) - (j : Int)) * ((n : Int) - 2 * (k : Int)) =
        (j : Int) * (n : Int) * (n : Int) - (j : Int) * (n : Int) * (j : Int) -
        (j : Int) * ((n : Int) - (j : Int)) * (2 * (k : Int)) := by
      rw [Int.mul_sub]
      congr 1
      rw [Int.mul_sub, Int.sub_mul]
      congr 1
      rw [Int.mul_assoc, Int.mul_comm (j : Int) (n : Int), ← Int.mul_assoc, Int.mul_comm (n : Int) (j : Int)]
    omega
  have h_nn : (0 : Int) ≤ (j : Int) * ((n : Int) - (j : Int)) * ((n : Int) - 2 * (k : Int)) :=
    Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)
  have h_n_le : (n : Int) * (2 * (k : Int) * (c : Int)) ≤
      (n : Int) * ((j : Int) * (2 * (n : Int) - (j : Int) - 1)) := by
    have hrew : (2 * (k : Int)) * ((n : Int) * (c : Int)) = (n : Int) * (2 * (k : Int) * (c : Int)) := by
      rw [← Int.mul_assoc, Int.mul_comm (2 * (k : Int)) (n : Int), Int.mul_assoc, Int.mul_assoc]
    have hdist : (2 * (k : Int)) * ((j : Int) * (u : Int) + (j : Int) * ((n : Int) - (j : Int))) =
        (2 * (k : Int)) * ((j : Int) * (u : Int)) + (2 * (k : Int)) * ((j : Int) * ((n : Int) - (j : Int))) :=
      Int.mul_add _ _ _
    omega
  exact int_le_of_mul_le_mul_pos_left (by omega : (0 : Int) < (n : Int)) h_n_le

/-- Theorem L2(d): Exact cyclic-clique load dichotomy for `n > u`. -/
theorem cyclic_clique_load_dichotomy (u n k : Nat) (hu : u ≥ 1) (hgt : u < n) :
    let s := choose2 n - choose2 (n - u)
    2 * s = u * (2 * (n - u) + u - 1) ∧
    (s < k * u → (n - u) + u / 2 ≤ k) ∧
    (k * u ≤ s → k ≤ (n - u) + (u - 1) / 2) := by
  intro s
  have h2n : 2 * choose2 n = n * (n - 1) := two_mul_choose2 n
  have h2nu : 2 * choose2 (n - u) = (n - u) * (n - u - 1) := two_mul_choose2 (n - u)
  have hle_c : choose2 (n - u) ≤ choose2 n := by
    have : (n - u) * (n - u - 1) ≤ n * (n - 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    omega
  have h2s : 2 * s = u * (2 * (n - u) + u - 1) := by
    have hsub : 2 * s = 2 * choose2 n - 2 * choose2 (n - u) := by omega
    rw [hsub, h2n, h2nu]
    let a := n - u
    have ha_def : a = n - u := rfl
    have hn_eq : n = a + u := by omega
    have ha1 : a ≥ 1 := by omega
    have h_int : ((n * (n - 1) : Nat) : Int) =
        ((a * (a - 1) : Nat) : Int) + ((u * (2 * a + u - 1) : Nat) : Int) := by
      rw [Int.natCast_mul, Int.natCast_mul, Int.natCast_mul]
      have e0 : (n : Int) = (a : Int) + (u : Int) := by omega
      have e1 : ((n - 1 : Nat) : Int) = (a : Int) + (u : Int) - 1 := by omega
      have e2 : ((a - 1 : Nat) : Int) = (a : Int) - 1 := by omega
      have e3 : ((2 * a + u - 1 : Nat) : Int) = 2 * (a : Int) + (u : Int) - 1 := by omega
      rw [e0, e1, e2, e3]
      have l1 : ((a : Int) + (u : Int)) * ((a : Int) + (u : Int) - 1) =
          (a : Int) * (a : Int) + 2 * ((a : Int) * (u : Int)) + (u : Int) * (u : Int) - (a : Int) - (u : Int) := by
        rw [Int.mul_sub, Int.mul_one, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm (u : Int) (a : Int)]
        omega
      have l2 : (a : Int) * ((a : Int) - 1) = (a : Int) * (a : Int) - (a : Int) := by
        rw [Int.mul_sub, Int.mul_one]
      have l3 : (u : Int) * (2 * (a : Int) + (u : Int) - 1) =
          2 * ((a : Int) * (u : Int)) + (u : Int) * (u : Int) - (u : Int) := by
        rw [Int.mul_sub, Int.mul_one, Int.mul_add, ← Int.mul_assoc, Int.mul_comm (u : Int) 2,
            Int.mul_assoc, Int.mul_comm (u : Int) (a : Int)]
      omega
    have h_nat : n * (n - 1) = a * (a - 1) + u * (2 * a + u - 1) := by
      rw [← Int.natCast_add] at h_int
      exact Int.ofNat.inj h_int
    change n * (n - 1) - (n - u) * (n - u - 1) = u * (2 * (n - u) + u - 1)
    rw [← ha_def, h_nat]
    omega
  refine ⟨h2s, ?_, ?_⟩
  · intro hlt
    have h1 : u * (2 * (n - u) + u - 1) < u * (2 * k) := by
      have : 2 * (k * u) = u * (2 * k) := by
        rw [Nat.mul_comm k u, ← Nat.mul_assoc, Nat.mul_comm 2 u, Nat.mul_assoc]
      omega
    have h2 : 2 * (n - u) + u - 1 < 2 * k := by
      by_cases hlt2 : 2 * (n - u) + u - 1 < 2 * k
      · exact hlt2
      · have hge2 : 2 * k ≤ 2 * (n - u) + u - 1 := by omega
        have := Nat.mul_le_mul_left u hge2
        omega
    omega
  · intro hge
    have h1 : u * (2 * k) ≤ u * (2 * (n - u) + u - 1) := by
      have : 2 * (k * u) = u * (2 * k) := by
        rw [Nat.mul_comm k u, ← Nat.mul_assoc, Nat.mul_comm 2 u, Nat.mul_assoc]
      omega
    have h2 : 2 * k ≤ 2 * (n - u) + u - 1 := Nat.le_of_mul_le_mul_left h1 (by omega : 0 < u)
    omega

end TrichotomyCombinatorics

-- ============================================================================
-- PART 3: Theorem L3 — Proposition A & B Measurement-Budget Algebra
-- ============================================================================

section MeasurementBudget

/-- Theorem L3(a): Proposition A witness-lemma sufficiency inequality (all `l >= 1, u >= 1`). -/
theorem propA_witness_budget (l u m : Nat) (hu : u ≥ 1)
    (hfin : u * m ≤ l * choose2 (u + 1)) :
    m ≤ l + ((l + 1) / 2) * (u - 1) := by
  have h2u : 2 * choose2 (u + 1) = u * (u + 1) := two_mul_choose2_succ u
  have h1 : u * (2 * m) ≤ u * (l * (u + 1)) := by
    have hL : 2 * (u * m) = u * (2 * m) := by
      rw [← Nat.mul_assoc, Nat.mul_comm 2 u, Nat.mul_assoc]
    have hR : 2 * (l * choose2 (u + 1)) = u * (l * (u + 1)) := by
      calc
        2 * (l * choose2 (u + 1)) = l * (2 * choose2 (u + 1)) := by
          rw [← Nat.mul_assoc, Nat.mul_comm 2 l, Nat.mul_assoc]
        _ = l * (u * (u + 1)) := by rw [h2u]
        _ = u * (l * (u + 1)) := by rw [← Nat.mul_assoc, Nat.mul_comm l u, Nat.mul_assoc]
    omega
  have h2m : 2 * m ≤ l * (u + 1) := Nat.le_of_mul_le_mul_left h1 (by omega : 0 < u)
  have hl_le : l ≤ 2 * ((l + 1) / 2) := by omega
  have h_u1 : l * (u + 1) = 2 * l + l * (u - 1) := by
    have : u + 1 = 2 + (u - 1) := by omega
    rw [this, Nat.mul_add, Nat.mul_comm l 2]
  have h_mul : l * (u - 1) ≤ (2 * ((l + 1) / 2)) * (u - 1) :=
    Nat.mul_le_mul_right (u - 1) hl_le
  have h_assoc : (2 * ((l + 1) / 2)) * (u - 1) = 2 * (((l + 1) / 2) * (u - 1)) :=
    Nat.mul_assoc 2 ((l + 1) / 2) (u - 1)
  omega

/-- Proposition B depth-6 signed excess `e(u, r) = u*(u+r) - 3*D + C(max(u-r, 0), 2)`. -/
def propBExcess (u r : Nat) : Int :=
  (u : Int) * ((u : Int) + (r : Int)) - 3 * (choose2 (u + 1) : Int) + (choose2 (u - r) : Int)

/-- Theorem L3(b): At `r = u + 2`, `e(u, u + 2) = D = C(u + 1, 2)` for ALL `u >= 1`. -/
theorem propB_r_eq_u_plus_2 (u : Nat) :
    propBExcess u (u + 2) = (choose2 (u + 1) : Int) := by
  unfold propBExcess
  have h0 : u - (u + 2) = 0 := by omega
  have hc0 : choose2 0 = 0 := rfl
  have h2u := two_mul_choose2_succ_int u
  have hlin : (u : Int) * ((u : Int) + ((u + 2 : Nat) : Int)) =
      2 * ((u : Int) * ((u : Int) + 1)) := by
    have : ((u + 2 : Nat) : Int) = (u : Int) + 2 := by omega
    rw [this]
    simp [Int.mul_add, Int.add_mul, Int.mul_comm]
    omega
  rw [h0, hc0, hlin]
  omega

/-- Theorem L3(c): For ALL `u >= 1` and `r >= u + 3`, `e(u, r) >= D + u`. -/
theorem propB_exhaustion_r_ge_u_plus_3 (u r : Nat) (hr : r ≥ u + 3) :
    propBExcess u r ≥ (choose2 (u + 1) : Int) + (u : Int) := by
  unfold propBExcess
  have h0 : u - r = 0 := by omega
  have hc0 : choose2 0 = 0 := rfl
  have h2u := two_mul_choose2_succ_int u
  have hge_r : (u : Int) * ((u : Int) + (u : Int) + 3) ≤ (u : Int) * ((u : Int) + (r : Int)) :=
    Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  have hexp : (u : Int) * ((u : Int) + (u : Int) + 3) =
      2 * ((u : Int) * ((u : Int) + 1)) + (u : Int) := by
    simp [Int.mul_add, Int.add_mul, Int.mul_comm]
    omega
  rw [h0, hc0]
  omega

/-- Theorem L3(d): Incidence-dimension strict gap `u*L + e + (e+1)*(u-1) + 1 = u*L + (e+1)*u` (`u >= 1`). -/
theorem propB_incidence_strict_gap (u L e : Nat) (hu : u ≥ 1) :
    u * L + e + (e + 1) * (u - 1) + 1 = u * L + (e + 1) * u := by
  have h1 : (e + 1) * u = (e + 1) * (u - 1) + (e + 1) := by
    have hu1 : u = (u - 1) + 1 := by omega
    conv => lhs; rw [hu1]
    rw [Nat.mul_add, Nat.mul_one]
  omega

end MeasurementBudget

-- ============================================================================
-- PART 4: Theorem L4 — Proposition C Laurent Path Action, Orthonormality,
--         and Exact Wronskian Zero-Infinity Elimination Identity
-- ============================================================================

section PropCLaurent

/-- Coefficient of `z^k` in `e_j(z) = z^j - z^{-j}` (`j >= 1`), with `e_0(z) = 0`. -/
def oddBasisCoeff (j : Nat) (k : Int) : Int :=
  if j = 0 then 0
  else (if k = (j : Int) then 1 else 0) - (if k = -(j : Int) then 1 else 0)

/-- Multiplication of a Laurent series by `(z + z^{-1})`: coeff of `z^k` is `f(k-1) + f(k+1)`. -/
def shiftPathAction (f : Int → Int) (k : Int) : Int :=
  f (k - 1) + f (k + 1)

/-- Theorem L4(a): Exact unit-path action `(z + z^{-1}) e_j(z) = e_{j-1}(z) + e_{j+1}(z)`
    for ALL `j >= 1` and ALL Laurent exponents `k : Int`, with Dirichlet boundary `e_0 = 0`. -/
theorem laurent_path_action (j : Nat) (hj : j ≥ 1) (k : Int) :
    shiftPathAction (oddBasisCoeff j) k =
    oddBasisCoeff (j - 1) k + oddBasisCoeff (j + 1) k := by
  unfold shiftPathAction oddBasisCoeff
  by_cases hj1 : j = 1
  · subst hj1
    simp only [Nat.sub_self, ↓reduceIte]
    have hne1 : (1 : Nat) ≠ 0 := by omega
    have hne2 : (2 : Nat) ≠ 0 := by omega
    simp only [hne1, hne2, ↓reduceIte]
    by_cases c1 : k - 1 = (1 : Int) <;>
    by_cases c2 : k - 1 = -(1 : Int) <;>
    by_cases c3 : k + 1 = (1 : Int) <;>
    by_cases c4 : k + 1 = -(1 : Int) <;>
    by_cases c5 : k = (2 : Int) <;>
    by_cases c6 : k = -(2 : Int) <;>
    simp [c1, c2, c3, c4, c5, c6] <;> omega
  · have hjm : j - 1 ≠ 0 := by omega
    have hj0 : j ≠ 0 := by omega
    have hjp : j + 1 ≠ 0 := by omega
    simp only [hjm, hj0, hjp, ↓reduceIte]
    by_cases c1 : k - 1 = (j : Int) <;>
    by_cases c2 : k - 1 = -(j : Int) <;>
    by_cases c3 : k + 1 = (j : Int) <;>
    by_cases c4 : k + 1 = -(j : Int) <;>
    by_cases c5 : k = ((j - 1 : Nat) : Int) <;>
    by_cases c6 : k = -((j - 1 : Nat) : Int) <;>
    by_cases c7 : k = ((j + 1 : Nat) : Int) <;>
    by_cases c8 : k = -((j + 1 : Nat) : Int) <;>
    simp [c1, c2, c3, c4, c5, c6, c7, c8] <;> omega

/-- Constant-term pairing `[z^0](e_i(z) * e_j(z))`. -/
def oddBasisZeroTerm (i j : Nat) : Int :=
  oddBasisCoeff i (i : Int) * oddBasisCoeff j (-(i : Int)) +
  oddBasisCoeff i (-(i : Int)) * oddBasisCoeff j (i : Int)

/-- Theorem L4(b): Exact Laurent orthonormality `[z^0](e_i(z) e_j(z)) = -2 * delta_{ij}`
    for ALL `i >= 1, j >= 1`. -/
theorem laurent_orthonormality (i j : Nat) (hi : i ≥ 1) (hj : j ≥ 1) :
    oddBasisZeroTerm i j = if i = j then -2 else 0 := by
  unfold oddBasisZeroTerm oddBasisCoeff
  have hi0 : i ≠ 0 := by omega
  have hj0 : j ≠ 0 := by omega
  have h_pos_ne_neg_i : (i : Int) ≠ -(i : Int) := by omega
  have h_neg_ne_pos_i : -(i : Int) ≠ (i : Int) := by omega
  have h_neg_ne_pos_j : -(i : Int) ≠ (j : Int) := by omega
  have h_pos_ne_neg_j : (i : Int) ≠ -(j : Int) := by omega
  simp only [hi0, hj0, h_pos_ne_neg_i, h_neg_ne_pos_i, h_neg_ne_pos_j, h_pos_ne_neg_j, ↓reduceIte]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    omega
  · have hij_int : (i : Int) ≠ (j : Int) := by omega
    have hneg_int : -(i : Int) ≠ -(j : Int) := by omega
    simp only [hij, hij_int, hneg_int, ↓reduceIte]
    omega

/-- Theorem L4(c): Exact Wronskian elimination identity over ANY commutative ring `R`. -/
theorem wronskian_elimination_identity {R : Type u} [CRing R]
    (z A A' B B' C C' P P' threeD two : R)
    (h_eq : CRing.mul C C = CRing.add A (CRing.mul P B))
    (h_deriv : CRing.mul two (CRing.mul C C') =
      CRing.add A' (CRing.add (CRing.mul P' B) (CRing.mul P B')))
    (h_pow : CRing.mul z (CRing.add (CRing.mul P' B) (CRing.mul P B')) =
      CRing.mul (CRing.add (CRing.mul threeD B) (CRing.mul z B')) P) :
    CRing.sub (CRing.mul z (CRing.mul B A'))
      (CRing.mul (CRing.add (CRing.mul threeD B) (CRing.mul z B')) A) =
    CRing.mul C (CRing.sub (CRing.mul two (CRing.mul z (CRing.mul B C')))
      (CRing.mul (CRing.add (CRing.mul threeD B) (CRing.mul z B')) C)) := by
  let W := CRing.add (CRing.mul threeD B) (CRing.mul z B')
  let T := CRing.add (CRing.mul P' B) (CRing.mul P B')
  have h_step1 :
      CRing.mul C (CRing.mul two (CRing.mul z (CRing.mul B C'))) =
      CRing.add (CRing.mul z (CRing.mul B A')) (CRing.mul W (CRing.mul P B)) := by
    have hL : CRing.mul C (CRing.mul two (CRing.mul z (CRing.mul B C'))) =
        CRing.mul (CRing.mul z B) (CRing.mul two (CRing.mul C C')) := by
      calc
        CRing.mul C (CRing.mul two (CRing.mul z (CRing.mul B C')))
            = CRing.mul two (CRing.mul C (CRing.mul z (CRing.mul B C'))) :=
              CRing.mul_left_comm C two _
        _ = CRing.mul two (CRing.mul z (CRing.mul B (CRing.mul C C'))) := by
              congr 1
              rw [CRing.mul_left_comm C z, CRing.mul_left_comm C B]
        _ = CRing.mul (CRing.mul z B) (CRing.mul two (CRing.mul C C')) := by
              rw [← CRing.mul_assoc z B, CRing.mul_left_comm two (CRing.mul z B)]
    rw [hL, h_deriv, CRing.left_distrib]
    congr 1
    · rw [CRing.mul_assoc]
    · calc
        CRing.mul (CRing.mul z B) T = CRing.mul B (CRing.mul z T) := by
          rw [CRing.mul_comm z B, CRing.mul_assoc]
        _ = CRing.mul B (CRing.mul W P) := by rw [h_pow]
        _ = CRing.mul W (CRing.mul P B) := by
          rw [CRing.mul_left_comm B W P, CRing.mul_comm B P]
  have h_step2 :
      CRing.mul C (CRing.mul W C) =
      CRing.add (CRing.mul W A) (CRing.mul W (CRing.mul P B)) := by
    calc
      CRing.mul C (CRing.mul W C) = CRing.mul W (CRing.mul C C) := CRing.mul_left_comm C W C
      _ = CRing.mul W (CRing.add A (CRing.mul P B)) := by rw [h_eq]
      _ = CRing.add (CRing.mul W A) (CRing.mul W (CRing.mul P B)) := CRing.left_distrib W A _
  rw [CRing.left_distrib_sub, h_step1, h_step2]
  unfold CRing.sub
  rw [CRing.neg_add]
  calc
    CRing.add (CRing.mul z (CRing.mul B A')) (CRing.neg (CRing.mul W A))
        = CRing.add (CRing.add (CRing.mul z (CRing.mul B A')) (CRing.neg (CRing.mul W A))) CRing.zero := by
          rw [CRing.add_zero]
    _ = CRing.add (CRing.add (CRing.mul z (CRing.mul B A')) (CRing.neg (CRing.mul W A)))
          (CRing.add (CRing.mul W (CRing.mul P B)) (CRing.neg (CRing.mul W (CRing.mul P B)))) := by
          rw [CRing.add_right_neg]
    _ = CRing.add (CRing.add (CRing.mul z (CRing.mul B A')) (CRing.mul W (CRing.mul P B)))
          (CRing.add (CRing.neg (CRing.mul W A)) (CRing.neg (CRing.mul W (CRing.mul P B)))) := by
          rw [CRing.add_assoc, ← CRing.add_assoc (CRing.neg (CRing.mul W A)),
              CRing.add_comm (CRing.neg (CRing.mul W A)) (CRing.mul W (CRing.mul P B)),
              CRing.add_assoc (CRing.mul W (CRing.mul P B)), ← CRing.add_assoc]

end PropCLaurent

-- ============================================================================
-- PART 5: Theorem L5 — Result D G-Self-Adjointness, h-Free Cleared Matrix,
--         and Positive-Orthant Box Identity (Over Any CRing R)
-- ============================================================================

section ResultDAndPositivity

variable {R : Type u} [CRing R]

/-- Matrix multiplication `(A * B)_{i, k} = sum_j A_{i, j} * B_{j, k}`. -/
def matMul {m n p : Nat} (A : Fin m → Fin n → R) (B : Fin n → Fin p → R) : Fin m → Fin p → R :=
  fun i k => CRing.finSum (fun j => CRing.mul (A i j) (B j k))

/-- Matrix transpose `(A^T)_{i, j} = A_{j, i}`. -/
def matTrans {m n : Nat} (A : Fin m → Fin n → R) : Fin n → Fin m → R :=
  fun i j => A j i

/-- Outer product `(u v^T)_{i, j} = u_i * v_j`. -/
def outerProd {m n : Nat} (u : Fin m → R) (v : Fin n → R) : Fin m → Fin n → R :=
  fun i j => CRing.mul (u i) (v j)

/-- Dot product `u^T v = sum_i u_i * v_i`. -/
def dotProd {n : Nat} (u v : Fin n → R) : R :=
  CRing.finSum (fun i => CRing.mul (u i) (v i))

/-- Matrix-vector product `(A v)_i = sum_j A_{i, j} * v_j`. -/
def matVec {m n : Nat} (A : Fin m → Fin n → R) (v : Fin n → R) : Fin m → R :=
  fun i => CRing.finSum (fun j => CRing.mul (A i j) (v j))

/-- Theorem L5(a): Entrywise symmetry of `Q * K_0` when `Q^T = Q`, `B^T = B`,
    and `K_0 = (B - x b^T - b x^T) * Q`. -/
theorem resultD_top_left_sym {u : Nat}
    (Q B : Fin u → Fin u → R) (x b : Fin u → R)
    (hQ : ∀ i j, Q i j = Q j i) (hB : ∀ i j, B i j = B j i) :
    let Hsym : Fin u → Fin u → R :=
      fun i j => CRing.sub (CRing.sub (B i j) (outerProd x b i j)) (outerProd b x i j)
    let K0 := matMul Hsym Q
    ∀ i j, matMul Q K0 i j = matMul Q K0 j i := by
  intro Hsym K0 i j
  have hHsym : ∀ p q, Hsym p q = Hsym q p := by
    intro p q
    simp only [Hsym, outerProd, CRing.sub]
    rw [hB p q, CRing.mul_comm (x p) (b q), CRing.mul_comm (b p) (x q)]
    rw [CRing.add_assoc, CRing.add_comm (CRing.neg (CRing.mul (b q) (x p))), ← CRing.add_assoc]
  have hexp : ∀ a c, matMul Q K0 a c =
      CRing.finSum (fun p => CRing.finSum (fun q => CRing.mul (Q a p) (CRing.mul (Hsym p q) (Q q c)))) := by
    intro a c
    dsimp only [K0]
    unfold matMul
    apply CRing.finSum_congr
    intro p
    rw [← CRing.finSum_mul_left]
  rw [hexp i j, hexp j i, CRing.finSum_comm]
  apply CRing.finSum_congr; intro q
  apply CRing.finSum_congr; intro p
  rw [hQ i p, hQ q j, hHsym p q]
  exact CRing.mul_swap_outer (Q p i) (Hsym q p) (Q j q)

/-- Theorem L5(b): Exact off-diagonal & bottom-right `G`-self-adjointness blocks of Result D. -/
theorem resultD_G_self_adjoint_blocks {u r : Nat}
    (Q : Fin u → Fin u → R) (D S : Fin r → Fin r → R) (E : Fin u → Fin r → R)
    (hQ : ∀ i j, Q i j = Q j i) (hD : ∀ a b, D a b = D b a) (hS : ∀ a b, S a b = S b a) :
    (∀ (i : Fin u) (k : Fin r),
      matMul Q (matMul E D) i k = matMul D (matMul (matTrans E) Q) k i) ∧
    (∀ (a b : Fin r),
      matMul D (matMul S D) a b = matMul D (matMul S D) b a) := by
  constructor
  · intro i k
    have hL : matMul Q (matMul E D) i k =
        CRing.finSum (fun p => CRing.finSum (fun q => CRing.mul (Q i p) (CRing.mul (E p q) (D q k)))) := by
      unfold matMul
      apply CRing.finSum_congr; intro p; rw [← CRing.finSum_mul_left]
    have hR : matMul D (matMul (matTrans E) Q) k i =
        CRing.finSum (fun q => CRing.finSum (fun p => CRing.mul (D k q) (CRing.mul (E p q) (Q p i)))) := by
      unfold matMul matTrans
      apply CRing.finSum_congr; intro q; rw [← CRing.finSum_mul_left]
    rw [hL, hR, CRing.finSum_comm]
    apply CRing.finSum_congr; intro q
    apply CRing.finSum_congr; intro p
    rw [hQ i p, hD q k]
    exact CRing.mul_swap_outer (Q p i) (E p q) (D k q)
  · intro a b
    have hexp : ∀ x y, matMul D (matMul S D) x y =
        CRing.finSum (fun p => CRing.finSum (fun q => CRing.mul (D x p) (CRing.mul (S p q) (D q y)))) := by
      intro x y
      unfold matMul
      apply CRing.finSum_congr; intro p; rw [← CRing.finSum_mul_left]
    rw [hexp a b, hexp b a, CRing.finSum_comm]
    apply CRing.finSum_congr; intro q
    apply CRing.finSum_congr; intro p
    rw [hD a p, hD q b, hS p q]
    exact CRing.mul_swap_outer (D p a) (S q p) (D b q)

/-- Theorem L5(c): Exact `h`-free cleared transfer block `D E^T Q = (E D)^T Q` over any `CRing R`. -/
theorem resultD_h_free_cleared_block {u r : Nat}
    (Q : Fin u → Fin u → R) (D : Fin r → Fin r → R) (E : Fin u → Fin r → R)
    (hD : ∀ a b, D a b = D b a) :
    ∀ (k : Fin r) (i : Fin u),
      matMul D (matMul (matTrans E) Q) k i = matMul (matTrans (matMul E D)) Q k i := by
  intro k i
  unfold matMul matTrans
  have hL : CRing.finSum (fun q => CRing.mul (D k q) (CRing.finSum (fun p => CRing.mul (E p q) (Q p i)))) =
      CRing.finSum (fun q => CRing.finSum (fun p => CRing.mul (D k q) (CRing.mul (E p q) (Q p i)))) := by
    apply CRing.finSum_congr; intro q; rw [← CRing.finSum_mul_left]
  have hR : CRing.finSum (fun p => CRing.mul (CRing.finSum (fun q => CRing.mul (E p q) (D q k))) (Q p i)) =
      CRing.finSum (fun p => CRing.finSum (fun q => CRing.mul (CRing.mul (E p q) (D q k)) (Q p i))) := by
    apply CRing.finSum_congr; intro p; rw [← CRing.finSum_mul_right]
  rw [hL, hR, CRing.finSum_comm]
  apply CRing.finSum_congr; intro p
  apply CRing.finSum_congr; intro q
  rw [hD q k, ← CRing.mul_assoc, CRing.mul_comm (D k q) (E p q)]

/-- Theorem L5(d): Exact positive-orthant box identity over ANY commutative ring `R`:
    `(x - b*z)^T W (x - b*z) = tau*(x^T x) - (x^T T x + 2*b*x_0) + b^2*z_0`. -/
theorem positive_box_identity {m : Nat}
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
      (CRing.mul (CRing.mul b b) z0) := by
  intro diff two_b_x0
  have hbilin_sym : ∀ u v : Fin m → R, dotProd u (matVec W v) = dotProd v (matVec W u) := by
    intro u v
    unfold dotProd matVec
    have h1 : CRing.finSum (fun i => CRing.mul (u i) (CRing.finSum (fun j => CRing.mul (W i j) (v j)))) =
        CRing.finSum (fun i => CRing.finSum (fun j => CRing.mul (u i) (CRing.mul (W i j) (v j)))) := by
      apply CRing.finSum_congr; intro i; rw [← CRing.finSum_mul_left]
    have h2 : CRing.finSum (fun j => CRing.mul (v j) (CRing.finSum (fun i => CRing.mul (W j i) (u i)))) =
        CRing.finSum (fun j => CRing.finSum (fun i => CRing.mul (v j) (CRing.mul (W j i) (u i)))) := by
      apply CRing.finSum_congr; intro j; rw [← CRing.finSum_mul_left]
    rw [h1, h2, CRing.finSum_comm]
    apply CRing.finSum_congr; intro j
    apply CRing.finSum_congr; intro i
    rw [hW_sym i j]
    exact CRing.mul_swap_outer (u i) (W j i) (v j)
  have hxWx : dotProd x (matVec W x) =
      CRing.sub (CRing.mul tau (dotProd x x)) (dotProd x (matVec T x)) := by
    unfold dotProd matVec
    have h_inner : ∀ i, CRing.finSum (fun j => CRing.mul (W i j) (x j)) =
        CRing.sub (CRing.mul tau (x i)) (CRing.finSum (fun j => CRing.mul (T i j) (x j))) := by
      intro i
      have h1 : (fun j => CRing.mul (W i j) (x j)) =
          (fun j => CRing.sub (CRing.mul (if i = j then tau else CRing.zero) (x j)) (CRing.mul (T i j) (x j))) := by
        funext j; rw [hW_def i j, CRing.right_distrib_sub]
      rw [h1, CRing.finSum_sub, CRing.finSum_kronecker]
    have h_outer : (fun i => CRing.mul (x i) (CRing.finSum (fun j => CRing.mul (W i j) (x j)))) =
        (fun i => CRing.sub (CRing.mul tau (CRing.mul (x i) (x i)))
                            (CRing.mul (x i) (CRing.finSum (fun j => CRing.mul (T i j) (x j))))) := by
      funext i
      rw [h_inner i, CRing.left_distrib_sub]
      congr 1
      exact CRing.mul_left_comm (x i) tau (x i)
    rw [h_outer, CRing.finSum_sub, CRing.finSum_mul_left]
  have hWdiff : ∀ i, matVec W diff i =
      CRing.sub (matVec W x i) (CRing.mul b (matVec W z i)) := by
    intro i
    unfold matVec diff
    have h1 : (fun j => CRing.mul (W i j) (CRing.sub (x j) (CRing.mul b (z j)))) =
        (fun j => CRing.sub (CRing.mul (W i j) (x j)) (CRing.mul b (CRing.mul (W i j) (z j)))) := by
      funext j
      rw [CRing.left_distrib_sub]
      congr 1
      exact CRing.mul_left_comm (W i j) b (z j)
    rw [h1, CRing.finSum_sub, CRing.finSum_mul_left]
  have h_expand : dotProd diff (matVec W diff) =
      CRing.sub
        (CRing.sub (dotProd x (matVec W x)) (CRing.mul b (dotProd x (matVec W z))))
        (CRing.sub (CRing.mul b (dotProd z (matVec W x)))
                   (CRing.mul (CRing.mul b b) (dotProd z (matVec W z)))) := by
    unfold dotProd
    have h1 : (fun i => CRing.mul (diff i) (matVec W diff i)) =
        (fun i => CRing.sub
          (CRing.sub (CRing.mul (x i) (matVec W x i))
                     (CRing.mul b (CRing.mul (x i) (matVec W z i))))
          (CRing.sub (CRing.mul b (CRing.mul (z i) (matVec W x i)))
                     (CRing.mul (CRing.mul b b) (CRing.mul (z i) (matVec W z i))))) := by
      funext i
      rw [hWdiff i]
      show CRing.mul (CRing.sub (x i) (CRing.mul b (z i))) (CRing.sub (matVec W x i) (CRing.mul b (matVec W z i))) = _
      rw [CRing.right_distrib_sub, CRing.left_distrib_sub, CRing.left_distrib_sub]
      congr 1
      · congr 1
        exact CRing.mul_left_comm (x i) b (matVec W z i)
      · congr 1
        · exact CRing.mul_assoc b (z i) (matVec W x i)
        · rw [CRing.mul_assoc b (z i), CRing.mul_left_comm (z i) b, ← CRing.mul_assoc]
    rw [h1, CRing.finSum_sub, CRing.finSum_sub, CRing.finSum_sub,
        CRing.finSum_mul_left, CRing.finSum_mul_left, CRing.finSum_mul_left]
  rw [h_expand, hxWx, hbilin_sym z x, hWz_x, hWz_z]
  unfold CRing.sub two_b_x0
  let A := CRing.mul tau (dotProd x x)
  let B := dotProd x (matVec T x)
  let C := CRing.mul b x0
  let D := CRing.mul (CRing.mul b b) z0
  change CRing.add (CRing.add (CRing.add A (CRing.neg B)) (CRing.neg C))
                   (CRing.neg (CRing.add C (CRing.neg D))) =
         CRing.add (CRing.add A (CRing.neg (CRing.add B (CRing.add C C)))) D
  rw [CRing.neg_add, CRing.neg_neg, CRing.neg_add, CRing.neg_add]
  calc
    CRing.add (CRing.add (CRing.add A (CRing.neg B)) (CRing.neg C))
              (CRing.add (CRing.neg C) D)
        = CRing.add (CRing.add (CRing.add (CRing.add A (CRing.neg B)) (CRing.neg C)) (CRing.neg C)) D := by
          rw [← CRing.add_assoc]
    _ = CRing.add (CRing.add A (CRing.add (CRing.neg B) (CRing.add (CRing.neg C) (CRing.neg C)))) D := by
          rw [CRing.add_assoc A (CRing.neg B) (CRing.neg C),
              CRing.add_assoc A (CRing.add (CRing.neg B) (CRing.neg C)) (CRing.neg C),
              CRing.add_assoc (CRing.neg B) (CRing.neg C) (CRing.neg C)]

end ResultDAndPositivity

end OptimalMeasurementPaper3
