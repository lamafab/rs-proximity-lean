import RsProximity.CorrelatedAgreement
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.FieldTheory.RatFunc.Degree
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Data.Real.Sqrt

-- ============================================================================
-- Affine-combiner trivariate interpolation, excluded pairs, and persistence
-- ============================================================================
--
-- Implements Sections 4.1–4.3 (and Lemma 3.2) of Chiesa–Weissenberg–Yogev–Zheng
-- (2026), "Affine Combiners for Reed–Solomon Proximity Gaps":
--   1. Trivariate polynomials `AffTriPoly F := F[X][Y][Z]` (outer `Z`, middle `Y`,
--      inner `X`), matching the paper's `Q(X, Y, Z)` with `Y = α + β*X` and
--      `Z = P(X)` (NOTE: opposite to `BCIKS/GuruswamiSudan.lean`, where `Z` is the
--      scalar challenge and `Y` is `P(X)`).
--   2. Lemma 4.2: F-linear trivariate interpolation with multiplicity `m`,
--      weighted-degree bound `deg_{1,1,d} Q < m*A`, and `1 ≤ deg_Z Q ≤ M`.
--   3. Lemma 4.3: UFD factorization, finite-field Frobenius reduction
--      `Q_i(X^{e_i}, Y^{e_i}, Z) = R_i(X, Y, Z)^{e_i}`, and excluded-pair bound
--      `|E| ≤ D^2`.
--   4. Lemmas 3.2, 4.4, 4.5: combinatorial Johnson bound and persistent-pair
--      bound `|P| ≤ ℓ * max(q, n.choose 2)`.
--
-- Dependencies: CorrelatedAgreement -> AffineMCA.Interpolation.
-- Consumers: AffineMCA.CurveCount and AffineCombiners.
--
-- Part of the RsProximity library.

namespace RsProximity

open Polynomial

-- ============================================================================
-- Section 1: Trivariate polynomials `F[X][Y][Z]` and resultant helpers
-- ============================================================================

section AffTriPoly

variable {F : Type*} [Field F]

/-- Trivariate polynomial `Q(X, Y, Z)` represented as `F[X][Y][Z]`:
outer variable `Z`, middle variable `Y`, inner variable `X`.
Matches Chiesa–Weissenberg–Yogev–Zheng (2026) with `Y = α + β*X` and `Z = P(X)`. -/
abbrev AffTriPoly (R : Type*) [Semiring R] := Polynomial (Polynomial (Polynomial R))

/-- The `(i, t, j)`-th coefficient (coefficient of `X^i * Y^t * Z^j`) of `Q ∈ F[X][Y][Z]`. -/
noncomputable def affCoeff (Q : AffTriPoly F) (i t j : ℕ) : F :=
  ((Q.coeff j).coeff t).coeff i

/-- Total `(Y, Z)`-degree of `Q ∈ F[X][Y][Z]`: `max_{j, t : Q_{*,t,j} ≠ 0} (t + j)`. -/
noncomputable def affDegYZ (Q : AffTriPoly F) : ℕ :=
  Q.support.sup fun j => (Q.coeff j).natDegree + j

/-- `(1, 1, d)`-weighted degree of `Q ∈ F[X][Y][Z]`: `max_{i,t,j : Q_{i,t,j} ≠ 0} (i + t + d*j)`. -/
noncomputable def affDeg11d (d : ℕ) (Q : AffTriPoly F) : ℕ :=
  Q.support.sup fun j =>
    (Q.coeff j).support.sup fun t =>
      ((Q.coeff j).coeff t).natDegree + t + d * j

/-- Evaluate `Y ↦ α + β*X` on `G(X, Y) ∈ F[X][Y]`, yielding `F[X]`. -/
noncomputable def evalYLine (α β : F) : Polynomial (Polynomial F) →+* Polynomial F :=
  Polynomial.eval₂RingHom (RingHom.id (Polynomial F)) (C α + C β * X)

/-- Evaluate `Y ↦ α + β*X` on `Q(X, Y, Z) ∈ F[X][Y][Z]`, yielding `F[X][Z]`. -/
noncomputable def evalYLineZ (α β : F) : AffTriPoly F →+* Polynomial (Polynomial F) :=
  Polynomial.mapRingHom (evalYLine α β)

/-- Evaluate `Y ↦ α + β*X`, `Z ↦ P(X)` on `Q(X, Y, Z) ∈ F[X][Y][Z]`, yielding `F[X]`. -/
noncomputable def evalYZLine (α β : F) (P : Polynomial F) : AffTriPoly F →+* Polynomial F :=
  (Polynomial.eval₂RingHom (RingHom.id (Polynomial F)) P).comp (evalYLineZ α β)

@[simp]
lemma evalYLine_C (α β : F) (p : Polynomial F) : evalYLine α β (C p) = p := by
  simp [evalYLine]

@[simp]
lemma evalYLine_X (α β : F) : evalYLine α β X = C α + C β * X := by
  simp [evalYLine]

@[simp]
lemma evalYLineZ_C (α β : F) (G : Polynomial (Polynomial F)) :
    evalYLineZ α β (C G) = C (evalYLine α β G) := by
  simp [evalYLineZ]

@[simp]
lemma evalYLineZ_X (α β : F) : evalYLineZ α β X = X := by
  simp [evalYLineZ]

@[simp]
lemma evalYZLine_C (α β : F) (P : Polynomial F) (G : Polynomial (Polynomial F)) :
    evalYZLine α β P (C G) = evalYLine α β G := by
  simp [evalYZLine]

@[simp]
lemma evalYZLine_X (α β : F) (P : Polynomial F) : evalYZLine α β P X = P := by
  simp [evalYZLine]

@[simp]
lemma affDegYZ_zero : affDegYZ (0 : AffTriPoly F) = 0 := by
  simp [affDegYZ]

lemma affDegYZ_le_iff (Q : AffTriPoly F) (D : ℕ) :
    affDegYZ Q ≤ D ↔ ∀ j, Q.coeff j ≠ 0 → (Q.coeff j).natDegree + j ≤ D := by
  simp only [affDegYZ, Finset.sup_le_iff, mem_support_iff]

lemma le_affDegYZ_of_coeff_ne_zero {Q : AffTriPoly F} {j : ℕ} (hj : Q.coeff j ≠ 0) :
    (Q.coeff j).natDegree + j ≤ affDegYZ Q :=
  (affDegYZ_le_iff Q (affDegYZ Q)).mp le_rfl j hj

lemma affDegYZ_C (G : Polynomial (Polynomial F)) :
    affDegYZ (C G : AffTriPoly F) = G.natDegree := by
  by_cases hG : G = 0
  · simp [hG]
  · simp [affDegYZ, support_C hG]

lemma natDegree_le_affDegYZ (Q : AffTriPoly F) : Q.natDegree ≤ affDegYZ Q := by
  by_cases hQ : Q = 0
  · simp [hQ]
  · have hlc : Q.coeff Q.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr hQ
    have h := le_affDegYZ_of_coeff_ne_zero hlc
    omega

lemma affDegYZ_derivative_le (Q : AffTriPoly F) :
    affDegYZ Q.derivative ≤ affDegYZ Q - 1 := by
  rw [affDegYZ_le_iff]
  intro j hj
  rw [coeff_derivative] at hj ⊢
  have hne : Q.coeff (j + 1) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hj
    exact hj rfl
  have hle : (Q.coeff (j + 1)).natDegree + (j + 1) ≤ affDegYZ Q :=
    le_affDegYZ_of_coeff_ne_zero hne
  have hmul : (Q.coeff (j + 1) * ((j : Polynomial (Polynomial F)) + 1)).natDegree ≤
      (Q.coeff (j + 1)).natDegree := by
    have hcast : ((j : Polynomial (Polynomial F)) + 1) = C (C ((j : F) + 1)) := by
      simp [map_add, map_natCast]
    rw [hcast]
    exact natDegree_mul_C_le _ _
  omega

lemma affDegYZ_mul_le (A B : AffTriPoly F) :
    affDegYZ (A * B) ≤ affDegYZ A + affDegYZ B := by
  rw [affDegYZ_le_iff]
  intro k hk
  rw [coeff_mul] at hk ⊢
  obtain ⟨x0, hx0, hx0_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
  have hx0_sum : x0.1 + x0.2 = k := Finset.mem_antidiagonal.mp hx0
  have h1 := le_affDegYZ_of_coeff_ne_zero (left_ne_zero_of_mul hx0_ne)
  have h2 := le_affDegYZ_of_coeff_ne_zero (right_ne_zero_of_mul hx0_ne)
  have hk_le : k ≤ affDegYZ A + affDegYZ B := by omega
  have hdeg : (∑ x ∈ Finset.antidiagonal k, A.coeff x.1 * B.coeff x.2).natDegree ≤
      affDegYZ A + affDegYZ B - k := by
    refine natDegree_sum_le_of_forall_le _ _ fun x hx => ?_
    by_cases h0 : A.coeff x.1 * B.coeff x.2 = 0
    · simp [h0]
    · have hA1 := le_affDegYZ_of_coeff_ne_zero (left_ne_zero_of_mul h0)
      have hB1 := le_affDegYZ_of_coeff_ne_zero (right_ne_zero_of_mul h0)
      have hxs : x.1 + x.2 = k := Finset.mem_antidiagonal.mp hx
      have hmul := natDegree_mul_le (p := A.coeff x.1) (q := B.coeff x.2)
      omega
  omega

/-- Exact additivity of `affDegYZ` on nonzero trivariate polynomials in `F[X][Y][Z]`. -/
lemma affDegYZ_mul {A B : AffTriPoly F} (hA : A ≠ 0) (hB : B ≠ 0) :
    affDegYZ (A * B) = affDegYZ A + affDegYZ B := by
  classical
  refine le_antisymm (affDegYZ_mul_le A B) ?_
  have top_pair : ∀ P : AffTriPoly F, P ≠ 0 →
      ∃ j0 : ℕ, P.coeff j0 ≠ 0 ∧ (P.coeff j0).natDegree + j0 = affDegYZ P ∧
        ∀ j, P.coeff j ≠ 0 → j > j0 → (P.coeff j).natDegree + j < affDegYZ P := by
    intro P hP
    have hPsup : P.support.Nonempty := support_nonempty.mpr hP
    obtain ⟨j1, hj1_mem, hj1_eq⟩ :=
      Finset.exists_mem_eq_sup P.support hPsup (fun j => (P.coeff j).natDegree + j)
    let topP := P.support.filter fun j => (P.coeff j).natDegree + j = affDegYZ P
    have htopP : topP.Nonempty := ⟨j1, Finset.mem_filter.mpr ⟨hj1_mem, hj1_eq.symm⟩⟩
    let j0 := topP.max' htopP
    have hj0_mem := Finset.max'_mem topP htopP
    refine ⟨j0, mem_support_iff.mp (Finset.mem_filter.mp hj0_mem).1,
      (Finset.mem_filter.mp hj0_mem).2, fun j hj hgt => ?_⟩
    have hle := le_affDegYZ_of_coeff_ne_zero hj
    refine lt_of_le_of_ne hle fun heq => ?_
    have hmem : j ∈ topP := Finset.mem_filter.mpr ⟨mem_support_iff.mpr hj, heq⟩
    exact absurd (Finset.le_max' topP j hmem) (not_le.mpr hgt)
  obtain ⟨jA, hjA_ne, hjA_eq, hjA_max⟩ := top_pair A hA
  obtain ⟨jB, hjB_ne, hjB_eq, hjB_max⟩ := top_pair B hB
  let k := jA + jB
  have hmain_ne : A.coeff jA * B.coeff jB ≠ 0 := mul_ne_zero hjA_ne hjB_ne
  have hmain_deg : (A.coeff jA * B.coeff jB).natDegree =
      (A.coeff jA).natDegree + (B.coeff jB).natDegree := natDegree_mul hjA_ne hjB_ne
  let rest := ∑ x ∈ (Finset.antidiagonal k).erase (jA, jB), A.coeff x.1 * B.coeff x.2
  have hsplit : (A * B).coeff k = A.coeff jA * B.coeff jB + rest := by
    rw [coeff_mul]
    exact (Finset.add_sum_erase (Finset.antidiagonal k)
      (fun x => A.coeff x.1 * B.coeff x.2) (Finset.mem_antidiagonal.mpr rfl)).symm
  have hrest_lt : rest = 0 ∨ rest.natDegree < (A.coeff jA * B.coeff jB).natDegree := by
    by_cases hr : rest = 0
    · exact Or.inl hr
    · right
      have hlt_each : ∀ x ∈ (Finset.antidiagonal k).erase (jA, jB),
          A.coeff x.1 * B.coeff x.2 ≠ 0 →
            (A.coeff x.1 * B.coeff x.2).natDegree < (A.coeff jA * B.coeff jB).natDegree := by
        intro x hx hne
        have hxs : x.1 + x.2 = jA + jB := Finset.mem_antidiagonal.mp (Finset.mem_of_mem_erase hx)
        have hxne : x ≠ (jA, jB) := Finset.ne_of_mem_erase hx
        have hAx := left_ne_zero_of_mul hne
        have hBx := right_ne_zero_of_mul hne
        have h1 := le_affDegYZ_of_coeff_ne_zero hAx
        have h2 := le_affDegYZ_of_coeff_ne_zero hBx
        have hmul := natDegree_mul hAx hBx
        by_cases hgt : jA < x.1
        · have := hjA_max x.1 hAx hgt
          omega
        · have hgt2 : jB < x.2 := by
            by_contra hle
            exact hxne (Prod.ext (by omega) (by omega))
          have := hjB_max x.2 hBx hgt2
          omega
      obtain ⟨x1, hx1, hx1_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hr
      have hpos : 0 < (A.coeff jA * B.coeff jB).natDegree :=
        lt_of_le_of_lt (Nat.zero_le _) (hlt_each x1 hx1 hx1_ne)
      have hle : rest.natDegree ≤ (A.coeff jA * B.coeff jB).natDegree - 1 := by
        refine natDegree_sum_le_of_forall_le _ _ fun x hx => ?_
        by_cases h0 : A.coeff x.1 * B.coeff x.2 = 0
        · simp [h0]
        · have := hlt_each x hx h0; omega
      omega
  have hk_ne : (A * B).coeff k ≠ 0 := by
    rw [hsplit]
    rcases hrest_lt with hr | hlt
    · simpa [hr] using hmain_ne
    · intro h0
      have heq : A.coeff jA * B.coeff jB = -rest := eq_neg_of_add_eq_zero_left h0
      rw [heq, natDegree_neg] at hlt
      exact lt_irrefl _ hlt
  have hk_deg : ((A * B).coeff k).natDegree = (A.coeff jA).natDegree + (B.coeff jB).natDegree := by
    rw [hsplit]
    rcases hrest_lt with hr | hlt
    · simpa [hr] using hmain_deg
    · rw [natDegree_add_eq_left_of_natDegree_lt hlt, hmain_deg]
  have hle := le_affDegYZ_of_coeff_ne_zero hk_ne
  omega

lemma affDegYZ_prod (L : List (AffTriPoly F)) (hL : ∀ P ∈ L, P ≠ 0) :
    affDegYZ L.prod = (L.map affDegYZ).sum := by
  induction L with
  | nil =>
    simp only [List.prod_nil, List.map_nil, List.sum_nil]
    have h1 : (1 : AffTriPoly F) = C 1 := by simp
    rw [h1, affDegYZ_C, natDegree_one]
  | cons P Ps ih =>
    have hP : P ≠ 0 := hL P (by simp)
    have hPs : ∀ Q ∈ Ps, Q ≠ 0 := fun Q hQ => hL Q (by simp [hQ])
    have hPs_prod : Ps.prod ≠ 0 := List.prod_ne_zero (fun h0 => hPs 0 h0 rfl)
    rw [List.prod_cons, affDegYZ_mul hP hPs_prod, List.map_cons, List.sum_cons, ih hPs]

lemma affDeg11d_le_iff (d : ℕ) (Q : AffTriPoly F) (b : ℕ) :
    affDeg11d d Q ≤ b ↔
      ∀ j t i, affCoeff Q i t j ≠ 0 → i + t + d * j ≤ b := by
  constructor
  · intro h j t i hij
    have ht_ne : (Q.coeff j).coeff t ≠ 0 := by
      intro h0; exact hij (by simp [affCoeff, h0])
    have hj_ne : Q.coeff j ≠ 0 := by
      intro h0; exact ht_ne (by simp [h0])
    have h1 : ((Q.coeff j).coeff t).natDegree + t + d * j ≤ b := by
      have hsup1 := Finset.le_sup (f := fun j => (Q.coeff j).support.sup fun t =>
        ((Q.coeff j).coeff t).natDegree + t + d * j) (mem_support_iff.mpr hj_ne)
      have hsup2 := Finset.le_sup (f := fun t => ((Q.coeff j).coeff t).natDegree + t + d * j)
        (mem_support_iff.mpr ht_ne)
      exact (hsup2.trans hsup1).trans h
    have hi : i ≤ ((Q.coeff j).coeff t).natDegree := le_natDegree_of_ne_zero hij
    omega
  · intro h
    simp only [affDeg11d, Finset.sup_le_iff, mem_support_iff]
    intro j _ t ht_ne
    have hlc : ((Q.coeff j).coeff t).coeff ((Q.coeff j).coeff t).natDegree ≠ 0 :=
      leadingCoeff_ne_zero.mpr ht_ne
    exact h j t ((Q.coeff j).coeff t).natDegree hlc

/-- Weighted degree bound on `Q(X, α + β*X, P(X))` when `deg P ≤ d`. -/
lemma natDegree_evalYZLine_le (d : ℕ) (Q : AffTriPoly F) (α β : F) (P : Polynomial F)
    (hP : P.natDegree ≤ d) :
    (evalYZLine α β P Q).natDegree ≤ affDeg11d d Q := by
  have hQ_eq : Q = ∑ j ∈ Q.support, ∑ t ∈ (Q.coeff j).support,
      C (C ((Q.coeff j).coeff t) * X ^ t) * X ^ j := by
    conv_lhs => rw [Q.as_sum_support_C_mul_X_pow]
    refine Finset.sum_congr rfl fun j _ => ?_
    conv_lhs => rw [(Q.coeff j).as_sum_support_C_mul_X_pow]
    rw [map_sum, Finset.sum_mul]
  conv_lhs => rw [hQ_eq]
  rw [map_sum]
  refine natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
  rw [map_sum]
  refine natDegree_sum_le_of_forall_le _ _ fun t ht => ?_
  simp only [map_mul, map_pow, evalYZLine_C, evalYZLine_X, evalYLine_C, evalYLine_X]
  have hlin : (C α + C β * X : Polynomial F).natDegree ≤ 1 := by
    refine (natDegree_add_le _ _).trans (max_le (by simp) ?_)
    exact (natDegree_C_mul_le _ _).trans (by simp)
  have h1 : (((Q.coeff j).coeff t) * (C α + C β * X) ^ t * P ^ j).natDegree ≤
      ((Q.coeff j).coeff t).natDegree + t + d * j := by
    calc (((Q.coeff j).coeff t) * (C α + C β * X) ^ t * P ^ j).natDegree
        ≤ (((Q.coeff j).coeff t) * (C α + C β * X) ^ t).natDegree + (P ^ j).natDegree :=
          natDegree_mul_le
      _ ≤ ((Q.coeff j).coeff t).natDegree + ((C α + C β * X) ^ t).natDegree + (P ^ j).natDegree :=
          Nat.add_le_add_right natDegree_mul_le _
      _ ≤ ((Q.coeff j).coeff t).natDegree + t * (C α + C β * X).natDegree + j * P.natDegree :=
          Nat.add_le_add (Nat.add_le_add_left natDegree_pow_le _) natDegree_pow_le
      _ ≤ ((Q.coeff j).coeff t).natDegree + t * 1 + j * d :=
          Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left t hlin) _)
            (Nat.mul_le_mul_left j hP)
      _ = ((Q.coeff j).coeff t).natDegree + t + d * j := by ring
  have hsup1 := Finset.le_sup (f := fun j => (Q.coeff j).support.sup fun t =>
    ((Q.coeff j).coeff t).natDegree + t + d * j) hj
  have hsup2 := Finset.le_sup (f := fun t => ((Q.coeff j).coeff t).natDegree + t + d * j) ht
  exact h1.trans (hsup2.trans hsup1)

/-- `G(X, α + β*X) = 0 ↔ (Y - (α + β*X)) ∣ G(X, Y)` in `F[X][Y]`. -/
lemma evalYLine_eq_zero_iff_dvd (α β : F) (G : Polynomial (Polynomial F)) :
    evalYLine α β G = 0 ↔ (X - C (C α + C β * X)) ∣ G := by
  have heq : evalYLine α β G = G.eval (C α + C β * X) := rfl
  rw [heq, ← Polynomial.IsRoot.def, ← Polynomial.dvd_iff_isRoot]

/-- A nonzero `G(X, Y) ∈ F[X][Y]` vanishes on `Y = α + β*X` for at most `deg_Y G` pairs `(α, β)`. -/
lemma card_evalYLine_eq_zero_le [DecidableEq F] (G : Polynomial (Polynomial F)) (hG : G ≠ 0)
    (S : Finset (F × F)) :
    (S.filter fun c => evalYLine c.1 c.2 G = 0).card ≤ G.natDegree := by
  let f : F × F → Polynomial F := fun c => C c.1 + C c.2 * X
  have hf_inj : Function.Injective f := by
    intro ⟨a1, b1⟩ ⟨a2, b2⟩ h
    have h0 := congrArg (fun p : Polynomial F => p.coeff 0) h
    have h1 := congrArg (fun p : Polynomial F => p.coeff 1) h
    simp [f] at h0 h1
    exact Prod.ext h0 h1
  let T := S.filter fun c => evalYLine c.1 c.2 G = 0
  have hsub : T.image f ⊆ G.roots.toFinset := by
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨c, hc, rfl⟩
    rw [Multiset.mem_toFinset, mem_roots hG, IsRoot.def]
    exact (Finset.mem_filter.mp hc).2
  calc T.card = (T.image f).card := (Finset.card_image_of_injective T hf_inj).symm
    _ ≤ G.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ G.roots.card := Multiset.toFinset_card_le _
    _ ≤ G.natDegree := card_roots' G

/-- If `f, g ∈ R[Z]` have `natDegree f ≤ m`, `natDegree g ≤ n`, `1 ≤ m + n`, and share a root
`z ∈ R`, then `Polynomial.resultant f g m n = 0`. Works over any commutative ring `R`, even
when `deg f < m` or `deg g < n` (in particular, in positive characteristic when `p ∣ deg f`). -/
lemma resultant_eq_zero_of_common_root {R : Type*} [CommRing R]
    (f g : Polynomial R) (m n : ℕ) (hmn : 1 ≤ m + n)
    (hf : f.natDegree ≤ m) (hg : g.natDegree ≤ n)
    (z : R) (hfz : f.eval z = 0) (hgz : g.eval z = 0) :
    Polynomial.resultant f g m n = 0 := by
  let M : Matrix (Fin (m + n)) (Fin (m + n)) R := Polynomial.sylvester f g m n
  let v : Fin (m + n) → R := fun i => z ^ (i : ℕ)
  have hcol_eval : ∀ (p : Polynomial R) (d shift : ℕ),
      p.natDegree ≤ d → shift + d < m + n → p.eval z = 0 →
      (∑ i : Fin (m + n), v i *
        (if shift ≤ (i : ℕ) ∧ (i : ℕ) ≤ shift + d
          then p.coeff ((i : ℕ) - shift) else 0)) = 0 := by
    intro p d shift hp hbound hpz
    have h1 : (∑ i : Fin (m + n), v i *
        (if shift ≤ (i : ℕ) ∧ (i : ℕ) ≤ shift + d
          then p.coeff ((i : ℕ) - shift) else 0)) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin (m + n) => shift ≤ (i : ℕ) ∧ (i : ℕ) ≤ shift + d),
          v i * p.coeff ((i : ℕ) - shift) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> simp
    rw [h1]
    have h2 : (∑ i ∈ Finset.univ.filter (fun i : Fin (m + n) => shift ≤ (i : ℕ) ∧ (i : ℕ) ≤ shift + d),
        v i * p.coeff ((i : ℕ) - shift)) =
        ∑ k ∈ Finset.range (d + 1), z ^ shift * (p.coeff k * z ^ k) := by
      rw [← Fin.sum_univ_eq_sum_range (fun k => z ^ shift * (p.coeff k * z ^ k)) (d + 1)]
      symm
      refine Finset.sum_nbij (fun k : Fin (d + 1) => (⟨shift + (k : ℕ), by omega⟩ : Fin (m + n)))
        ?_ ?_ ?_ ?_
      · intro k _
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_, ?_⟩ <;> dsimp only <;> omega
      · intro k₁ _ k₂ _ h
        ext
        have hval := congrArg Fin.val h
        dsimp only at hval
        omega
      · intro i hi
        rw [Finset.mem_coe, Finset.mem_filter] at hi
        refine ⟨⟨(i : ℕ) - shift, by omega⟩, Finset.mem_coe.mpr (Finset.mem_univ _), ?_⟩
        ext; dsimp only; omega
      · intro k _
        simp only [v, Nat.add_sub_cancel_left, pow_add]
        ring
    rw [h2, ← Finset.mul_sum, ← Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hp), hpz, mul_zero]
  have hvM : Matrix.vecMul v M = 0 := by
    ext j
    simp only [Matrix.vecMul, dotProduct, Pi.zero_apply, M, Polynomial.sylvester, Matrix.of_apply]
    refine Fin.addCases (m := m) (n := n) (fun j₁ => ?_) (fun j₂ => ?_) j
    · simp only [Fin.addCases_left, Set.mem_Icc]
      exact hcol_eval g n j₁ hg (by omega) hgz
    · simp only [Fin.addCases_right, Set.mem_Icc]
      exact hcol_eval f m j₂ hf (by omega) hfz
  have hadj : Matrix.vecMul (Matrix.vecMul v M) M.adjugate = 0 := by
    rw [hvM, Matrix.zero_vecMul]
  rw [Matrix.vecMul_vecMul, Matrix.mul_adjugate, Matrix.vecMul_smul, Matrix.vecMul_one] at hadj
  have h0 := congrFun hadj ⟨0, by omega⟩
  simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, v, pow_zero, mul_one] at h0
  exact h0

/-- Weighted `Y`-degree bound on `Res_Z(R, R_Z)` for `R ∈ F[X][Y][Z]` with `affDegYZ R ≤ h`:
`deg_Y (resultant R R.derivative m n) ≤ h * (h - 1)` whenever `m = R.natDegree ≥ 1` and
`n = R.derivative.natDegree`. -/
lemma natDegree_resultant_derivative_le (R : AffTriPoly F) (h : ℕ)
    (hR_deg : affDegYZ R ≤ h) (hR_pos : 1 ≤ R.natDegree) :
    (Polynomial.resultant R R.derivative R.natDegree R.derivative.natDegree).natDegree ≤
      h * (h - 1) := by
  set m := R.natDegree
  set n := R.derivative.natDegree
  have hm_le : m ≤ h := (natDegree_le_affDegYZ R).trans hR_deg
  have hn_lt : n < m := by
    have hle : n ≤ m - 1 := natDegree_derivative_le R
    omega
  have hRd_deg : affDegYZ R.derivative ≤ h - 1 :=
    (affDegYZ_derivative_le R).trans (Nat.sub_le_sub_right hR_deg 1)
  rw [Polynomial.resultant, Matrix.det_apply]
  refine natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
  have hsmul : (Equiv.Perm.sign σ •
      ∏ j : Fin (m + n), Polynomial.sylvester R R.derivative m n (σ j) j).natDegree ≤
      (∏ j : Fin (m + n), Polynomial.sylvester R R.derivative m n (σ j) j).natDegree := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1 <;> simp [h1]
  refine hsmul.trans ?_
  by_cases hprod0 : (∏ j : Fin (m + n), Polynomial.sylvester R R.derivative m n (σ j) j) = 0
  · simp [hprod0]
  have hentry_ne : ∀ j : Fin (m + n),
      Polynomial.sylvester R R.derivative m n (σ j) j ≠ 0 := by
    intro j hj
    exact hprod0 (Finset.prod_eq_zero (Finset.mem_univ j) hj)
  have hprod_deg : (∏ j : Fin (m + n), Polynomial.sylvester R R.derivative m n (σ j) j).natDegree ≤
      ∑ j : Fin (m + n), (Polynomial.sylvester R R.derivative m n (σ j) j).natDegree :=
    natDegree_prod_le _ _
  refine hprod_deg.trans ?_
  have hcol_bound : ∀ j : Fin (m + n),
      (Polynomial.sylvester R R.derivative m n (σ j) j).natDegree + (σ j : ℕ) ≤
        Fin.addCases (m := m) (n := n)
          (fun j₁ => (h - 1) + (j₁ : ℕ))
          (fun j₂ => h + (j₂ : ℕ)) j := by
    intro j
    refine Fin.addCases (m := m) (n := n) (fun j₁ => ?_) (fun j₂ => ?_) j
    · have hne := hentry_ne (Fin.castAdd n j₁)
      simp only [Fin.addCases_left, Polynomial.sylvester, Matrix.of_apply, Set.mem_Icc] at hne ⊢
      split_ifs at hne with hrange
      · simp only [hrange, and_self, ite_true]
        have hle := (affDegYZ_le_iff R.derivative (h - 1)).mp hRd_deg
          ((σ (Fin.castAdd n j₁) : ℕ) - (j₁ : ℕ)) hne
        omega
      · exact absurd rfl hne
    · have hne := hentry_ne (Fin.natAdd m j₂)
      simp only [Fin.addCases_right, Polynomial.sylvester, Matrix.of_apply, Set.mem_Icc] at hne ⊢
      split_ifs at hne with hrange
      · simp only [hrange, and_self, ite_true]
        have hle := (affDegYZ_le_iff R h).mp hR_deg
          ((σ (Fin.natAdd m j₂) : ℕ) - (j₂ : ℕ)) hne
        omega
      · exact absurd rfl hne
  have hsum_le : (∑ j : Fin (m + n),
      ((Polynomial.sylvester R R.derivative m n (σ j) j).natDegree + (σ j : ℕ))) ≤
      ∑ j : Fin (m + n), Fin.addCases (m := m) (n := n)
        (fun j₁ => (h - 1) + (j₁ : ℕ)) (fun j₂ => h + (j₂ : ℕ)) j :=
    Finset.sum_le_sum fun j _ => hcol_bound j
  rw [Finset.sum_add_distrib] at hsum_le
  have hsum_σ : (∑ j : Fin (m + n), (σ j : ℕ)) =
      (∑ j₁ : Fin m, (j₁ : ℕ)) + (∑ j₂ : Fin n, (j₂ : ℕ)) + m * n := by
    rw [Equiv.sum_comp σ (fun i : Fin (m + n) => (i : ℕ)), Fin.sum_univ_add]
    simp only [Fin.val_castAdd, Fin.val_natAdd, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    ring
  have hsum_rhs : (∑ j : Fin (m + n), Fin.addCases (m := m) (n := n)
        (fun j₁ => (h - 1) + (j₁ : ℕ)) (fun j₂ => h + (j₂ : ℕ)) j) =
      m * (h - 1) + (∑ j₁ : Fin m, (j₁ : ℕ)) + (n * h + (∑ j₂ : Fin n, (j₂ : ℕ))) := by
    rw [Fin.sum_univ_add]
    simp only [Fin.addCases_left, Fin.addCases_right, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rw [hsum_σ, hsum_rhs] at hsum_le
  have hcancel : (∑ j : Fin (m + n),
      (Polynomial.sylvester R R.derivative m n (σ j) j).natDegree) + m * n ≤
      m * (h - 1) + n * h := by omega
  have hquad : m * (h - 1) + n * h ≤ h * (h - 1) + m * n := by
    zify [hm_le, (show 1 ≤ h by omega), (show n ≤ h - 1 by omega)]
    nlinarith
  omega

end AffTriPoly

-- ============================================================================
-- Section 2: Trivariate interpolation over `F` (Paper Lemma 4.2)
-- ============================================================================

section AffineInterpolation

variable {F : Type*} [Field F]

/-- Closed form for `∑_{s=0}^{m-1} (m - s) * (D1 - s)` over `ℝ`. -/
private lemma sum_rhs_closed_form (m D1 : ℕ) :
    6 * (∑ s ∈ Finset.range m, ((m - s : ℕ) : ℝ) * ((D1 - s : ℕ) : ℝ)) =
      if m ≤ D1 then
        (m : ℝ) * ((m : ℝ) + 1) * (3 * (D1 : ℝ) - ((m : ℝ) - 1))
      else
        6 * (∑ s ∈ Finset.range m, ((m - s : ℕ) : ℝ) * ((D1 - s : ℕ) : ℝ)) := by
  split_ifs with hmD
  · induction m with
    | zero => simp
    | succ m ih =>
      have hmD' : m ≤ D1 := by omega
      have hshift : ∑ s ∈ Finset.range (m + 1), (((m + 1 - s : ℕ) : ℝ) * ((D1 - s : ℕ) : ℝ)) =
          (∑ s ∈ Finset.range m, ((m - s : ℕ) : ℝ) * ((D1 - s : ℕ) : ℝ)) +
          ∑ s ∈ Finset.range (m + 1), ((D1 - s : ℕ) : ℝ) := by
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        have hsub : ∀ s ∈ Finset.range m,
            (((m + 1 - s : ℕ) : ℝ) * ((D1 - s : ℕ) : ℝ)) =
            ((m - s : ℕ) : ℝ) * ((D1 - s : ℕ) : ℝ) + ((D1 - s : ℕ) : ℝ) := by
          intro s hs
          have hsm : s < m := Finset.mem_range.mp hs
          have h1 : m + 1 - s = (m - s) + 1 := by omega
          rw [h1]; push_cast; ring
        rw [Finset.sum_congr rfl hsub, Finset.sum_add_distrib]
        have hlast : m + 1 - m = 1 := by omega
        rw [hlast]; push_cast; ring
      have hlin : 2 * (∑ s ∈ Finset.range (m + 1), ((D1 - s : ℕ) : ℝ)) =
          ((m : ℝ) + 1) * (2 * (D1 : ℝ) - (m : ℝ)) := by
        have hstep : ∀ s ∈ Finset.range (m + 1),
            ((D1 - s : ℕ) : ℝ) = (D1 : ℝ) - (s : ℝ) := by
          intro s hs
          have := Finset.mem_range.mp hs
          exact Nat.cast_sub (by omega)
        rw [Finset.sum_congr rfl hstep, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_range, nsmul_eq_mul]
        have htri : 2 * (∑ s ∈ Finset.range (m + 1), (s : ℝ)) = (m : ℝ) * ((m : ℝ) + 1) := by
          have hN := Finset.sum_range_id_mul_two (m + 1)
          have hR : ((∑ s ∈ Finset.range (m + 1), s) * 2 : ℝ) =
              (((m + 1) * m : ℕ) : ℝ) := by exact_mod_cast hN
          push_cast at hR ⊢
          linarith
        push_cast
        linarith
      rw [hshift, mul_add, ih hmD']
      push_cast
      linarith
  · rfl

/-- Closed form lower bound for `∑_{j=0}^{J} (U - d*j) * (D1 - j)` over `ℝ`,
where `U = d * J + r` with `1 ≤ r ≤ d` and `J ≤ D1` and `d ≤ U`. -/
private lemma sum_lhs_lower_bound (U d D1 J : ℕ) (hd : 1 ≤ d) (hJ_le : J < D1)
    (hJ_eq : J = (U - 1) / d) (hU_ge : d ≤ U) :
    (D1 : ℝ) * ((U : ℝ) ^ 2 + (d : ℝ) * (U : ℝ)) / (2 * (d : ℝ)) -
      (U : ℝ) ^ 3 / (6 * (d : ℝ) ^ 2) ≤
      ∑ j ∈ Finset.range (J + 1), ((U - d * j : ℕ) : ℝ) * ((D1 - j : ℕ) : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hU_pos : 1 ≤ U := by omega
  set r : ℕ := (U - 1) % d + 1
  have hr_ge : 1 ≤ r := by omega
  have hr_le : r ≤ d := by
    have := Nat.mod_lt (U - 1) (by omega : 0 < d)
    omega
  have hU_decomp : U = d * J + r := by
    have hdm := Nat.div_add_mod (U - 1) d
    rw [hJ_eq]
    omega
  -- Write the sum over `ℝ` without `ℕ` subtraction.
  have hcast_sum : ∑ j ∈ Finset.range (J + 1), ((U - d * j : ℕ) : ℝ) * ((D1 - j : ℕ) : ℝ) =
      (D1 : ℝ) * (∑ j ∈ Finset.range (J + 1), ((U : ℝ) - (d : ℝ) * (j : ℝ))) -
      (∑ j ∈ Finset.range (J + 1), (j : ℝ) * ((U : ℝ) - (d : ℝ) * (j : ℝ))) := by
    have hterm : ∀ j ∈ Finset.range (J + 1),
        ((U - d * j : ℕ) : ℝ) * ((D1 - j : ℕ) : ℝ) =
        (D1 : ℝ) * ((U : ℝ) - (d : ℝ) * (j : ℝ)) - (j : ℝ) * ((U : ℝ) - (d : ℝ) * (j : ℝ)) := by
      intro j hj
      have hjJ : j ≤ J := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hdj : d * j ≤ U := by nlinarith
      rw [Nat.cast_sub hdj, Nat.cast_sub (by omega : j ≤ D1), Nat.cast_mul]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
  -- Standard power sums `∑_{j=0}^J j` and `∑_{j=0}^J j^2`.
  have hsum1 : 2 * (∑ j ∈ Finset.range (J + 1), (j : ℝ)) = (J : ℝ) * ((J : ℝ) + 1) := by
    have hN := Finset.sum_range_id_mul_two (J + 1)
    have hR : ((∑ j ∈ Finset.range (J + 1), j) * 2 : ℝ) = (((J + 1) * J : ℕ) : ℝ) := by
      exact_mod_cast hN
    push_cast at hR ⊢
    linarith
  have hsum2 : 6 * (∑ j ∈ Finset.range (J + 1), (j : ℝ) ^ 2) =
      (J : ℝ) * ((J : ℝ) + 1) * (2 * (J : ℝ) + 1) := by
    clear hcast_sum hsum1 hJ_eq hU_decomp hJ_le
    induction J with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      push_cast
      ring
  have hS1 : 2 * (d : ℝ) * (∑ j ∈ Finset.range (J + 1), ((U : ℝ) - (d : ℝ) * (j : ℝ))) =
      (U : ℝ) ^ 2 + (d : ℝ) * (U : ℝ) + (r : ℝ) * ((d : ℝ) - (r : ℝ)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← Finset.mul_sum]
    push_cast
    have hUR : (U : ℝ) = (d : ℝ) * (J : ℝ) + (r : ℝ) := by exact_mod_cast hU_decomp
    have h1 : 2 * (d : ℝ) * (((J : ℝ) + 1) * (U : ℝ) - (d : ℝ) * ∑ j ∈ Finset.range (J + 1), (j : ℝ)) =
        2 * (d : ℝ) * ((J : ℝ) + 1) * (U : ℝ) - (d : ℝ) ^ 2 * (2 * ∑ j ∈ Finset.range (J + 1), (j : ℝ)) := by
      ring
    rw [h1, hsum1, hUR]
    ring
  have hS2 : 6 * (d : ℝ) ^ 2 *
      (∑ j ∈ Finset.range (J + 1), (j : ℝ) * ((U : ℝ) - (d : ℝ) * (j : ℝ))) =
      ((U : ℝ) - (r : ℝ)) * ((U : ℝ) + (d : ℝ) - (r : ℝ)) *
        ((U : ℝ) + 2 * (r : ℝ) - (d : ℝ)) := by
    have hexp : ∑ j ∈ Finset.range (J + 1), (j : ℝ) * ((U : ℝ) - (d : ℝ) * (j : ℝ)) =
        (U : ℝ) * (∑ j ∈ Finset.range (J + 1), (j : ℝ)) -
        (d : ℝ) * (∑ j ∈ Finset.range (J + 1), (j : ℝ) ^ 2) := by
      have hterm : ∀ j ∈ Finset.range (J + 1),
          (j : ℝ) * ((U : ℝ) - (d : ℝ) * (j : ℝ)) =
          (U : ℝ) * (j : ℝ) - (d : ℝ) * (j : ℝ) ^ 2 := fun j _ => by ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [hexp]
    have hUR : (U : ℝ) = (d : ℝ) * (J : ℝ) + (r : ℝ) := by exact_mod_cast hU_decomp
    have h1 : 6 * (d : ℝ) ^ 2 * ((U : ℝ) * ∑ j ∈ Finset.range (J + 1), (j : ℝ) -
        (d : ℝ) * ∑ j ∈ Finset.range (J + 1), (j : ℝ) ^ 2) =
        3 * (d : ℝ) ^ 2 * (U : ℝ) * (2 * ∑ j ∈ Finset.range (J + 1), (j : ℝ)) -
        (d : ℝ) ^ 3 * (6 * ∑ j ∈ Finset.range (J + 1), (j : ℝ) ^ 2) := by ring
    rw [h1, hsum1, hsum2, hUR]
    ring
  -- Show `((U - r)*(U + d - r)*(U + 2*r - d)) ≤ U^3` and `r*(d - r) ≥ 0`.
  have hr_nonneg : 0 ≤ (r : ℝ) * ((d : ℝ) - (r : ℝ)) := by
    have h1 : (0 : ℝ) ≤ (r : ℝ) := by positivity
    have h2 : (0 : ℝ) ≤ (d : ℝ) - (r : ℝ) := by
      have : (r : ℝ) ≤ (d : ℝ) := by exact_mod_cast hr_le
      linarith
    exact mul_nonneg h1 h2
  have hS2_le : ((U : ℝ) - (r : ℝ)) * ((U : ℝ) + (d : ℝ) - (r : ℝ)) *
      ((U : ℝ) + 2 * (r : ℝ) - (d : ℝ)) ≤ (U : ℝ) ^ 3 := by
    set a : ℝ := (d : ℝ) - (r : ℝ)
    set b : ℝ := (r : ℝ)
    have ha0 : 0 ≤ a := by
      have : (r : ℝ) ≤ (d : ℝ) := by exact_mod_cast hr_le
      linarith
    have hb0 : 0 ≤ b := by positivity
    have haU : a ≤ (U : ℝ) := by
      have : (d : ℝ) ≤ (U : ℝ) := by exact_mod_cast hU_ge
      linarith
    have hident : (U : ℝ) ^ 3 - ((U : ℝ) - b) * ((U : ℝ) + a) * ((U : ℝ) + b - a) =
        (a ^ 2 - a * b + b ^ 2) * (U : ℝ) - a * b * (a - b) := by ring
    have hquad : a * b ≤ a ^ 2 - a * b + b ^ 2 := by nlinarith [sq_nonneg (a - b)]
    have hdiff : 0 ≤ (a ^ 2 - a * b + b ^ 2) * (U : ℝ) - a * b * (a - b) := by
      by_cases hab : a ≥ b
      · have h1 : a - b ≤ (U : ℝ) := by linarith
        have h2 : a * b * (a - b) ≤ a * b * (U : ℝ) :=
          mul_le_mul_of_nonneg_left h1 (mul_nonneg ha0 hb0)
        have h3 : a * b * (U : ℝ) ≤ (a ^ 2 - a * b + b ^ 2) * (U : ℝ) :=
          mul_le_mul_of_nonneg_right hquad (by positivity)
        linarith
      · have h1 : a * b * (a - b) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (mul_nonneg ha0 hb0) (by linarith)
        have h2 : 0 ≤ (a ^ 2 - a * b + b ^ 2) * (U : ℝ) :=
          mul_nonneg (le_trans (mul_nonneg ha0 hb0) hquad) (by positivity)
        linarith
    have hrew : ((U : ℝ) - (r : ℝ)) * ((U : ℝ) + (d : ℝ) - (r : ℝ)) *
        ((U : ℝ) + 2 * (r : ℝ) - (d : ℝ)) =
        ((U : ℝ) - b) * ((U : ℝ) + a) * ((U : ℝ) + b - a) := by
      simp only [a, b]; ring
    rw [hrew]
    linarith
  rw [hcast_sum]
  have h1 : ((U : ℝ) ^ 2 + (d : ℝ) * (U : ℝ)) / (2 * (d : ℝ)) ≤
      ∑ j ∈ Finset.range (J + 1), ((U : ℝ) - (d : ℝ) * (j : ℝ)) := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (d : ℝ))]
    linarith
  have h2 : ∑ j ∈ Finset.range (J + 1), (j : ℝ) * ((U : ℝ) - (d : ℝ) * (j : ℝ)) ≤
      (U : ℝ) ^ 3 / (6 * (d : ℝ) ^ 2) := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 6 * (d : ℝ) ^ 2)]
    linarith
  have h3 : (D1 : ℝ) * (((U : ℝ) ^ 2 + (d : ℝ) * (U : ℝ)) / (2 * (d : ℝ))) ≤
      (D1 : ℝ) * ∑ j ∈ Finset.range (J + 1), ((U : ℝ) - (d : ℝ) * (j : ℝ)) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  linarith [mul_div_assoc (D1 : ℝ) ((U : ℝ) ^ 2 + (d : ℝ) * (U : ℝ)) (2 * (d : ℝ))]

/-- Core real inequality for Lemma 4.2 with opaque integer variables `(n, d, m, D, U, J)`. -/
private lemma affine_interp_sum_gt
    (n d m D U J : ℕ) (hd : 1 ≤ d) (hm3 : 3 ≤ m)
    (hmJ : m ≤ J) (hJD : J ≤ D) (hJ_eq : J = (U - 1) / d)
    (hD1_ge : ((m : ℝ) + 1 / 2) ^ 2 * (n : ℝ) / (3 * (d : ℝ)) ≤ ((D + 1 : ℕ) : ℝ))
    (hU_ge : ((m : ℝ) + 1 / 2) * Real.sqrt ((n : ℝ) * (d : ℝ)) ≤ (U : ℝ))
    (hU_lt : (U : ℝ) < ((m : ℝ) + 1 / 2) * Real.sqrt ((n : ℝ) * (d : ℝ)) + 1)
    (hdn : d < n) :
    n * ∑ s ∈ Finset.range m, (m - s) * (D - s + 1) <
      ∑ j ∈ Finset.range (J + 1), (U - d * j) * (D - j + 1) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  set M0 : ℝ := (m : ℝ) + 1 / 2 with hM0_def
  set U0 : ℝ := M0 * Real.sqrt ((n : ℝ) * (d : ℝ)) with hU0_def
  set D1R : ℝ := ((D + 1 : ℕ) : ℝ)
  have hU0_sq : U0 ^ 2 = M0 ^ 2 * (n : ℝ) * (d : ℝ) := by
    simp only [U0, mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (n : ℝ) * (d : ℝ))]
    ring
  have hU0_gt_md : (m : ℝ) * (d : ℝ) < U0 := by
    have hdnR : (d : ℝ) < (n : ℝ) := by exact_mod_cast hdn
    have hsq : (d : ℝ) < Real.sqrt ((n : ℝ) * (d : ℝ)) := by
      conv_lhs => rw [← Real.sqrt_sq hd_pos.le]
      exact Real.sqrt_lt_sqrt (by positivity) (by rw [sq]; exact mul_lt_mul_of_pos_right hdnR hd_pos)
    have hM0_gt_m : (m : ℝ) < M0 := by linarith only [hM0_def]
    rw [hU0_def]
    exact mul_lt_mul'' hM0_gt_m hsq (by positivity) hd_pos.le
  have h3d_lt_U0 : 3 * (d : ℝ) < U0 := by
    have hmR : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm3
    have h1 : 3 * (d : ℝ) ≤ (m : ℝ) * (d : ℝ) := mul_le_mul_of_nonneg_right hmR hd_pos.le
    linarith only [h1, hU0_gt_md]
  have h3d2D1 : U0 ^ 2 ≤ 3 * (d : ℝ) ^ 2 * D1R := by
    have h2 := (div_le_iff₀ (by positivity : (0 : ℝ) < 3 * (d : ℝ))).mp hD1_ge
    have h3 := mul_le_mul_of_nonneg_right h2 hd_pos.le
    rw [hU0_sq]; linarith only [h3]
  have hU_ge_d : d ≤ U := by
    have : (d : ℝ) < (U : ℝ) := by linarith only [h3d_lt_U0, hU_ge, hd_pos]
    exact Nat.cast_le.mp this.le
  suffices hstrictR :
      (n : ℝ) * ∑ s ∈ Finset.range m, ((m - s : ℕ) : ℝ) * ((D + 1 - s : ℕ) : ℝ) <
      ∑ j ∈ Finset.range (J + 1), ((U - d * j : ℕ) : ℝ) * ((D + 1 - j : ℕ) : ℝ) by
    have hL : (∑ j ∈ Finset.range (J + 1), ((U - d * j : ℕ) : ℝ) * ((D + 1 - j : ℕ) : ℝ)) =
        ((∑ j ∈ Finset.range (J + 1), (U - d * j) * (D - j + 1) : ℕ) : ℝ) := by
      push_cast
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjD : j ≤ D := by have := Finset.mem_range.mp hj; omega
      have : D + 1 - j = D - j + 1 := by omega
      rw [this]; push_cast; rfl
    have hR : ((n : ℝ) * ∑ s ∈ Finset.range m, ((m - s : ℕ) : ℝ) * ((D + 1 - s : ℕ) : ℝ)) =
        ((n * ∑ s ∈ Finset.range m, (m - s) * (D - s + 1) : ℕ) : ℝ) := by
      push_cast
      congr 1
      refine Finset.sum_congr rfl fun s hs => ?_
      have hsD : s ≤ D := by have := Finset.mem_range.mp hs; omega
      have : D + 1 - s = D - s + 1 := by omega
      rw [this]; push_cast; rfl
    rw [hL, hR] at hstrictR
    exact Nat.cast_lt.mp hstrictR
  have hlb := sum_lhs_lower_bound U d (D + 1) J hd (by omega) hJ_eq hU_ge_d
  have hrhs_closed := sum_rhs_closed_form m (D + 1)
  rw [if_pos (by omega : m ≤ D + 1)] at hrhs_closed
  have hlb_mono :
      D1R * (U0 ^ 2 + (d : ℝ) * U0) / (2 * (d : ℝ)) - U0 ^ 3 / (6 * (d : ℝ) ^ 2) ≤
      D1R * ((U : ℝ) ^ 2 + (d : ℝ) * (U : ℝ)) / (2 * (d : ℝ)) - (U : ℝ) ^ 3 / (6 * (d : ℝ) ^ 2) := by
    have hU0_pos : (0 : ℝ) < U0 := by positivity
    have h3dD1 : 3 * U0 ≤ 3 * (d : ℝ) * D1R := by
      have h1 : 3 * (d : ℝ) * U0 ≤ U0 ^ 2 := by
        rw [sq]; exact (mul_lt_mul_of_pos_right h3d_lt_U0 hU0_pos).le
      have h2 : (d : ℝ) * (3 * U0) ≤ (d : ℝ) * (3 * (d : ℝ) * D1R) := by linarith only [h1, h3d2D1]
      exact le_of_mul_le_mul_left h2 hd_pos
    have hU_lt2 : (U : ℝ) < 2 * U0 := by
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith only [hU_lt, h3d_lt_U0, hd1]
    have hfactor : 0 ≤ 3 * (d : ℝ) * D1R * ((U : ℝ) + U0 + (d : ℝ)) -
        ((U : ℝ) ^ 2 + (U : ℝ) * U0 + U0 ^ 2) := by
      have hstep1 : 3 * U0 * ((U : ℝ) + U0) ≤ 3 * (d : ℝ) * D1R * ((U : ℝ) + U0 + (d : ℝ)) := by
        have ha : 3 * U0 * ((U : ℝ) + U0) ≤ 3 * (d : ℝ) * D1R * ((U : ℝ) + U0) :=
          mul_le_mul_of_nonneg_right h3dD1 (by linarith only [hU0_pos, hU_ge])
        have hb : 0 ≤ 3 * (d : ℝ) * D1R * (d : ℝ) := by positivity
        linarith only [ha, hb]
      have hstep2 : (U : ℝ) ^ 2 + (U : ℝ) * U0 + U0 ^ 2 ≤ 3 * U0 * ((U : ℝ) + U0) := by
        have hpos1 : 0 ≤ (U : ℝ) * (2 * U0 - (U : ℝ)) := mul_nonneg (by positivity) (by linarith only [hU_lt2])
        have hpos2 : 0 ≤ 2 * U0 ^ 2 := by positivity
        linarith only [hpos1, hpos2]
      linarith only [hstep1, hstep2]
    have hnum : 0 ≤ ((U : ℝ) - U0) *
        (3 * (d : ℝ) * D1R * ((U : ℝ) + U0 + (d : ℝ)) - ((U : ℝ) ^ 2 + (U : ℝ) * U0 + U0 ^ 2)) :=
      mul_nonneg (by linarith only [hU_ge]) hfactor
    have h6d2 : (0 : ℝ) < 6 * (d : ℝ) ^ 2 := by positivity
    have hident :
        6 * (d : ℝ) ^ 2 *
          ((D1R * ((U : ℝ) ^ 2 + (d : ℝ) * (U : ℝ)) / (2 * (d : ℝ)) - (U : ℝ) ^ 3 / (6 * (d : ℝ) ^ 2)) -
           (D1R * (U0 ^ 2 + (d : ℝ) * U0) / (2 * (d : ℝ)) - U0 ^ 3 / (6 * (d : ℝ) ^ 2))) =
        ((U : ℝ) - U0) *
          (3 * (d : ℝ) * D1R * ((U : ℝ) + U0 + (d : ℝ)) - ((U : ℝ) ^ 2 + (U : ℝ) * U0 + U0 ^ 2)) := by
      field_simp [hd_pos.ne']; ring
    have hdiff_nonneg : 0 ≤
        (D1R * ((U : ℝ) ^ 2 + (d : ℝ) * (U : ℝ)) / (2 * (d : ℝ)) - (U : ℝ) ^ 3 / (6 * (d : ℝ) ^ 2)) -
        (D1R * (U0 ^ 2 + (d : ℝ) * U0) / (2 * (d : ℝ)) - U0 ^ 3 / (6 * (d : ℝ) ^ 2)) :=
      nonneg_of_mul_nonneg_right (by linarith only [hnum, hident]) h6d2
    linarith only [hdiff_nonneg]
  have hlb0_gt_rhs :
      (n : ℝ) * ∑ s ∈ Finset.range m, ((m - s : ℕ) : ℝ) * ((D + 1 - s : ℕ) : ℝ) <
      D1R * (U0 ^ 2 + (d : ℝ) * U0) / (2 * (d : ℝ)) - U0 ^ 3 / (6 * (d : ℝ) ^ 2) := by
    have hD1_pos : (0 : ℝ) < D1R := by positivity
    have hU0_pos : (0 : ℝ) < U0 := by positivity
    have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
    have h6d2_pos : (0 : ℝ) < 6 * (d : ℝ) ^ 2 := by positivity
    suffices hmul :
        6 * (d : ℝ) ^ 2 * ((n : ℝ) * ∑ s ∈ Finset.range m, ((m - s : ℕ) : ℝ) * ((D + 1 - s : ℕ) : ℝ)) <
        6 * (d : ℝ) ^ 2 * (D1R * (U0 ^ 2 + (d : ℝ) * U0) / (2 * (d : ℝ)) - U0 ^ 3 / (6 * (d : ℝ) ^ 2)) by
      exact lt_of_mul_lt_mul_left hmul h6d2_pos.le
    have hL : 6 * (d : ℝ) ^ 2 *
        ((n : ℝ) * ∑ s ∈ Finset.range m, ((m - s : ℕ) : ℝ) * ((D + 1 - s : ℕ) : ℝ)) =
        (d : ℝ) ^ 2 * (n : ℝ) * ((m : ℝ) * ((m : ℝ) + 1) * (3 * D1R - ((m : ℝ) - 1))) := by
      have : 6 * (d : ℝ) ^ 2 *
          ((n : ℝ) * ∑ s ∈ Finset.range m, ((m - s : ℕ) : ℝ) * ((D + 1 - s : ℕ) : ℝ)) =
          (d : ℝ) ^ 2 * (n : ℝ) *
            (6 * ∑ s ∈ Finset.range m, ((m - s : ℕ) : ℝ) * ((D + 1 - s : ℕ) : ℝ)) := by ring
      rw [this, hrhs_closed]
    have hR : 6 * (d : ℝ) ^ 2 *
        (D1R * (U0 ^ 2 + (d : ℝ) * U0) / (2 * (d : ℝ)) - U0 ^ 3 / (6 * (d : ℝ) ^ 2)) =
        3 * (d : ℝ) * D1R * U0 ^ 2 + U0 * (3 * (d : ℝ) ^ 2 * D1R - U0 ^ 2) := by
      field_simp [hd_pos.ne']; ring
    rw [hL, hR, hU0_sq]
    have hterm1 : 0 ≤ U0 * (3 * (d : ℝ) ^ 2 * D1R - M0 ^ 2 * (n : ℝ) * (d : ℝ)) := by
      apply mul_nonneg hU0_pos.le
      linarith only [h3d2D1, hU0_sq]
    have hterm2 : 0 < (d : ℝ) ^ 2 * (n : ℝ) * (3 / 4 * D1R + (m : ℝ) * ((m : ℝ) ^ 2 - 1)) := by
      have hm2 : 0 ≤ (m : ℝ) ^ 2 - 1 := by
        have : 1 ≤ (m : ℝ) * (m : ℝ) := by nlinarith only [hm_ge1]
        rw [sq]; linarith only [this]
      have : 0 ≤ (m : ℝ) * ((m : ℝ) ^ 2 - 1) := mul_nonneg (by positivity) hm2
      positivity
    have hident2 :
        3 * (d : ℝ) * D1R * (M0 ^ 2 * (n : ℝ) * (d : ℝ)) -
        (d : ℝ) ^ 2 * (n : ℝ) * ((m : ℝ) * ((m : ℝ) + 1) * (3 * D1R - ((m : ℝ) - 1))) =
        (d : ℝ) ^ 2 * (n : ℝ) * (3 / 4 * D1R + (m : ℝ) * ((m : ℝ) ^ 2 - 1)) := by
      rw [hM0_def]; ring
    linarith only [hterm1, hterm2, hident2]
  linarith only [hlb, hlb_mono, hlb0_gt_rhs]

/-- Parameter inequality (4.5) of Lemma 4.2: the number of interpolation unknowns
strictly exceeds the number of homogeneous linear constraints. -/
lemma affine_interp_unknowns_gt_constraints
    (n d A : ℕ) (ρ η : ℝ)
    (hd : 1 ≤ d) (hdn : d < n)
    (hρ : ρ = (d : ℝ) / (n : ℝ))
    (hη0 : 0 < η) (hη : η < 1 - Real.sqrt ρ)
    (hA : A = Nat.ceil ((Real.sqrt ρ + η) * (n : ℝ)))
    (hη2 : 4 / ρ ≤ (n : ℝ) * η ^ 2) :
    let m := Nat.ceil (2 / η)
    let D := Nat.ceil ((m + 1 / 2 : ℝ) ^ 2 / (3 * ρ)) - 1
    let M := min D ((m * A - D - 1) / d)
    3 ≤ m ∧ 1 ≤ D ∧ m ≤ M ∧ M ≤ D ∧ D + 1 ≤ m * A ∧ A ≤ n ∧
      n * ∑ s ∈ Finset.range (min m (M + 1)), (m - s) * (D - s + 1) <
        ∑ j ∈ Finset.range (M + 1), (m * A - D - d * j) * (D - j + 1) := by
  intro m D M
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hρ_pos : 0 < ρ := by rw [hρ]; positivity
  have hρ_lt1 : ρ < 1 := by
    rw [hρ, div_lt_one hn_pos]; exact_mod_cast hdn
  have hsqrt_lt1 : Real.sqrt ρ < 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hρ_pos.le hρ_lt1
  have hsqrt_pos : 0 < Real.sqrt ρ := Real.sqrt_pos.mpr hρ_pos
  have hη_lt1 : η < 1 := by linarith only [hη, hsqrt_pos]
  have hm_ge3 : 3 ≤ m := by
    have h2 : (2 : ℝ) < 2 / η := by rw [lt_div_iff₀ hη0]; linarith only [hη_lt1]
    have hmR : (2 : ℝ) < (m : ℝ) := h2.trans_le (Nat.le_ceil _)
    exact Nat.cast_lt.mp (show ((2 : ℕ) : ℝ) < (m : ℝ) by simpa using hmR)
  have hmη_ge2 : 2 ≤ (m : ℝ) * η := (div_le_iff₀ hη0).mp (Nat.le_ceil (2 / η))
  have hmη_lt3 : (m : ℝ) * η < 3 := by
    have h := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 2 / η by positivity)
    have h1 : (m : ℝ) * η < (2 / η + 1) * η := mul_lt_mul_of_pos_right h hη0
    have h2 : (2 / η + 1) * η = 2 + η := by field_simp [hη0.ne']
    linarith only [h1, h2, hη_lt1]
  have hA_le_n : A ≤ n := by
    rw [hA]
    exact Nat.ceil_le.mpr (by nlinarith only [hη, hn_pos])
  set M0 : ℝ := (m : ℝ) + 1 / 2 with hM0_def
  have hM0_ge : (7 / 2 : ℝ) ≤ M0 := by
    have : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge3
    linarith only [this, hM0_def]
  have hDceil_ge5 : 5 ≤ Nat.ceil (M0 ^ 2 / (3 * ρ)) := by
    have h1 : (4 : ℝ) < M0 ^ 2 / (3 * ρ) := by
      rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 3 * ρ)]
      nlinarith only [hM0_ge, hρ_lt1]
    have h2 : ((4 : ℕ) : ℝ) < (Nat.ceil (M0 ^ 2 / (3 * ρ)) : ℝ) := by
      simpa using h1.trans_le (Nat.le_ceil _)
    exact Nat.cast_lt.mp h2
  have hD_eq : D = Nat.ceil (M0 ^ 2 / (3 * ρ)) - 1 := rfl
  have hD_ge4 : 4 ≤ D := by omega
  have hD1_eq : D + 1 = Nat.ceil (M0 ^ 2 / (3 * ρ)) := by omega
  have hD1_ge : M0 ^ 2 / (3 * ρ) ≤ ((D + 1 : ℕ) : ℝ) := by
    rw [hD1_eq]; exact Nat.le_ceil _
  have hD1_lt : ((D + 1 : ℕ) : ℝ) < M0 ^ 2 / (3 * ρ) + 1 := by
    rw [hD1_eq]; exact Nat.ceil_lt_add_one (by positivity)
  have hD1_le_half : ((D + 1 : ℕ) : ℝ) ≤ (m : ℝ) * η * (n : ℝ) / 2 := by
    have hstep1 : M0 ^ 2 / (3 * ρ) + 1 ≤ 2 * (m : ℝ) ^ 2 / (3 * ρ) := by
      have hmR : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge3
      rw [div_add' _ _ _ (by positivity), div_le_div_iff_of_pos_right (by positivity)]
      nlinarith only [hmR, hM0_def, hρ_lt1]
    have hstep2 : 2 * (m : ℝ) ^ 2 / (3 * ρ) ≤ (m : ℝ) * η * (n : ℝ) / 2 := by
      have h4 : 4 ≤ ρ * (n : ℝ) * η ^ 2 := by
        have := (div_le_iff₀ hρ_pos).mp hη2
        linarith only [this]
      rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < 3 * ρ) (by positivity : (0 : ℝ) < 2)]
      nlinarith only [h4, hmη_lt3, hη0, hρ_pos, hn_pos]
    linarith only [hD1_lt, hstep1, hstep2]
  set U0 : ℝ := M0 * Real.sqrt ((n : ℝ) * (d : ℝ)) with hU0_def
  set U : ℕ := Nat.ceil U0
  have hU0_sq : U0 ^ 2 = M0 ^ 2 * (n : ℝ) * (d : ℝ) := by
    simp only [U0, mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (n : ℝ) * (d : ℝ))]
    ring
  have hU0_eq_rho : U0 = M0 * Real.sqrt ρ * (n : ℝ) := by
    have h1 : Real.sqrt ((n : ℝ) * (d : ℝ)) = Real.sqrt ρ * (n : ℝ) := by
      rw [hρ, Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity)]
      have hsq : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
      have hsq2 : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
      field_simp [hsq]
      nlinarith only [hsq2]
    simp only [U0, h1]; ring
  have hU_ge : U0 ≤ (U : ℝ) := Nat.le_ceil U0
  have hU_lt : (U : ℝ) < U0 + 1 := Nat.ceil_lt_add_one (by positivity)
  have hU_add_D_le : U + D ≤ m * A := by
    have hA_ge : (Real.sqrt ρ + η) * (n : ℝ) ≤ (A : ℝ) := by
      rw [hA]; exact Nat.le_ceil _
    have hmA_ge : (m : ℝ) * (Real.sqrt ρ + η) * (n : ℝ) ≤ ((m * A : ℕ) : ℝ) := by
      rw [Nat.cast_mul]
      have := mul_le_mul_of_nonneg_left hA_ge (by positivity : (0 : ℝ) ≤ (m : ℝ))
      linarith only [this]
    have hdiff : ((D + 1 : ℕ) : ℝ) - 1 < ((m * A : ℕ) : ℝ) - (U : ℝ) := by
      have h1 : (1 / 2 : ℝ) * Real.sqrt ρ ≤ (m : ℝ) * η / 2 := by
        linarith only [hmη_ge2, hsqrt_lt1]
      have h2 : (1 / 2 : ℝ) * Real.sqrt ρ * (n : ℝ) ≤ (m : ℝ) * η / 2 * (n : ℝ) :=
        mul_le_mul_of_nonneg_right h1 hn_pos.le
      have hU0_expand : U0 = (m : ℝ) * Real.sqrt ρ * (n : ℝ) + (1 / 2) * Real.sqrt ρ * (n : ℝ) := by
        rw [hU0_eq_rho, hM0_def]; ring
      have hmA_expand : (m : ℝ) * (Real.sqrt ρ + η) * (n : ℝ) =
          (m : ℝ) * Real.sqrt ρ * (n : ℝ) + (m : ℝ) * η * (n : ℝ) := by ring
      linarith only [hmA_ge, hmA_expand, hU_lt, hU0_expand, hD1_le_half, h2]
    have hR : ((U + D : ℕ) : ℝ) < ((m * A + 1 : ℕ) : ℝ) := by
      push_cast at hdiff ⊢; linarith only [hdiff]
    have hN : U + D < m * A + 1 := Nat.cast_lt.mp hR
    omega
  have hU_pos : 1 ≤ U := by
    have h0 : (0 : ℝ) < U0 := by positivity
    have h1 : (0 : ℝ) < (U : ℝ) := h0.trans_le hU_ge
    have h2 : (0 : ℕ) < U := Nat.cast_pos.mp h1
    omega
  have hD1_le_mA : D + 1 ≤ m * A := by omega
  set J : ℕ := (U - 1) / d
  have hU0_gt_md : (m : ℝ) * (d : ℝ) < U0 := by
    have hdnR : (d : ℝ) < (n : ℝ) := by exact_mod_cast hdn
    have hsq : (d : ℝ) < Real.sqrt ((n : ℝ) * (d : ℝ)) := by
      conv_lhs => rw [← Real.sqrt_sq hd_pos.le]
      exact Real.sqrt_lt_sqrt (by positivity) (by rw [sq]; exact mul_lt_mul_of_pos_right hdnR hd_pos)
    have hM0_gt_m : (m : ℝ) < M0 := by linarith only [hM0_def]
    rw [hU0_def]
    exact mul_lt_mul'' hM0_gt_m hsq (by positivity) hd_pos.le
  have hm_le_J : m ≤ J := by
    have hU_gt_mdR : ((m * d : ℕ) : ℝ) < (U : ℝ) := by
      rw [Nat.cast_mul]; exact hU0_gt_md.trans_le hU_ge
    have hU_gt_md : m * d < U := Nat.cast_lt.mp hU_gt_mdR
    have h1 : m * d ≤ U - 1 := by omega
    exact (Nat.le_div_iff_mul_le hd).mpr h1
  have hD1_ge_nd : M0 ^ 2 * (n : ℝ) / (3 * (d : ℝ)) ≤ ((D + 1 : ℕ) : ℝ) := by
    have hrew : M0 ^ 2 / (3 * ρ) = M0 ^ 2 * (n : ℝ) / (3 * (d : ℝ)) := by
      rw [hρ]; field_simp [hn_pos.ne', hd_pos.ne']
    linarith only [hD1_ge, hrew]
  have hJ_le_D : J ≤ D := by
    have h3d2D1 : U0 ^ 2 ≤ 3 * (d : ℝ) ^ 2 * ((D + 1 : ℕ) : ℝ) := by
      have h2 := (div_le_iff₀ (by positivity : (0 : ℝ) < 3 * (d : ℝ))).mp hD1_ge_nd
      have h3 := mul_le_mul_of_nonneg_right h2 hd_pos.le
      rw [hU0_sq]; linarith only [h3]
    have h3d_lt_U0 : 3 * (d : ℝ) < U0 := by
      have hmR : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge3
      have h1 : 3 * (d : ℝ) ≤ (m : ℝ) * (d : ℝ) := mul_le_mul_of_nonneg_right hmR hd_pos.le
      linarith only [h1, hU0_gt_md]
    have hU0_lt_D1d : U0 < ((D + 1 : ℕ) : ℝ) * (d : ℝ) := by
      have hU0_pos : (0 : ℝ) < U0 := by positivity
      have h1 : 3 * (d : ℝ) * U0 < U0 ^ 2 := by
        rw [sq]; exact mul_lt_mul_of_pos_right h3d_lt_U0 hU0_pos
      have h2 : 3 * (d : ℝ) * U0 < 3 * (d : ℝ) * (((D + 1 : ℕ) : ℝ) * (d : ℝ)) := by
        linarith only [h1, h3d2D1]
      exact lt_of_mul_lt_mul_left h2 (by positivity)
    have hU1_lt : U - 1 < (D + 1) * d := by
      have h1 : (U : ℝ) - 1 < ((D + 1 : ℕ) : ℝ) * (d : ℝ) := by linarith only [hU_lt, hU0_lt_D1d]
      have h2 : ((U - 1 : ℕ) : ℝ) < (((D + 1) * d : ℕ) : ℝ) := by
        rw [Nat.cast_sub hU_pos, Nat.cast_mul]; simpa using h1
      exact Nat.cast_lt.mp h2
    have hJ_lt : J < D + 1 := (Nat.div_lt_iff_lt_mul hd).mpr hU1_lt
    omega
  have hJ_le_M : J ≤ M := le_min hJ_le_D (Nat.div_le_div_right (by omega : U - 1 ≤ m * A - D - 1))
  have hm_le_M : m ≤ M := hm_le_J.trans hJ_le_M
  have hM_le_D : M ≤ D := min_le_left _ _
  refine ⟨hm_ge3, by omega, hm_le_M, hM_le_D, hD1_le_mA, hA_le_n, ?_⟩
  rw [min_eq_left (by omega : m ≤ M + 1)]
  have hstrict := affine_interp_sum_gt n d m D U J hd hm_ge3 hm_le_J hJ_le_D rfl
    hD1_ge_nd hU_ge hU_lt hdn
  have hsum_mono : ∑ j ∈ Finset.range (J + 1), (U - d * j) * (D - j + 1) ≤
      ∑ j ∈ Finset.range (M + 1), (m * A - D - d * j) * (D - j + 1) := by
    calc ∑ j ∈ Finset.range (J + 1), (U - d * j) * (D - j + 1)
        ≤ ∑ j ∈ Finset.range (J + 1), (m * A - D - d * j) * (D - j + 1) :=
          Finset.sum_le_sum fun j _ => Nat.mul_le_mul_right _ (by omega)
      _ ≤ ∑ j ∈ Finset.range (M + 1), (m * A - D - d * j) * (D - j + 1) :=
          Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
  exact lt_of_lt_of_le hstrict hsum_mono

/-- Core of Lemma 4.2 with abstract integer parameters `(m, D, M)`, keeping Lean elaboration fast. -/
private theorem exists_affine_interpolant_core [DecidableEq F]
    (L : Finset F) (d A m D M : ℕ)
    (hMD : M ≤ D)
    (hD1mA : D + 1 ≤ m * A) (hAn : A ≤ L.card)
    (hcount : L.card * ∑ s ∈ Finset.range (min m (M + 1)), (m - s) * (D - s + 1) <
        ∑ j ∈ Finset.range (M + 1), (m * A - D - d * j) * (D - j + 1))
    (f g : F → F) :
    ∃ Q : AffTriPoly F,
      Q ≠ 0 ∧
      affDegYZ Q ≤ D ∧
      1 ≤ Q.natDegree ∧
      Q.natDegree ≤ M ∧
      affDeg11d d Q < m * A ∧
      ∀ (α β : F) (P : Polynomial F),
        P.natDegree ≤ d →
        A ≤ (L.filter fun z => f z + (α + β * z) * g z = P.eval z).card →
        evalYZLine α β P Q = 0 := by
  -- Monomial index set `Idx = {(i, t, j) : j ≤ M, t ≤ D - j, i < m*A - D - d*j}`.
  let Idx : Finset (ℕ × ℕ × ℕ) :=
    (Finset.range (M + 1)).biUnion fun j =>
      (Finset.range (D - j + 1)).biUnion fun t =>
        (Finset.range (m * A - D - d * j)).image fun i => (i, t, j)
  have hIdx_mem : ∀ i t j : ℕ, (i, t, j) ∈ Idx ↔ j ≤ M ∧ t ≤ D - j ∧ i < m * A - D - d * j := by
    intro i t j
    simp only [Idx, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨j', hj', t', ht', i', hi', rfl, rfl, rfl⟩
      exact ⟨by omega, by omega, hi'⟩
    · rintro ⟨hj, ht, hi⟩
      exact ⟨j, by omega, t, by omega, i, hi, rfl, rfl, rfl⟩
  have hIdx_card : Idx.card = ∑ j ∈ Finset.range (M + 1), (m * A - D - d * j) * (D - j + 1) := by
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.card_biUnion]
      · trans ∑ _t ∈ Finset.range (D - j + 1), (m * A - D - d * j)
        · refine Finset.sum_congr rfl fun t _ => ?_
          rw [Finset.card_image_of_injective _ (fun a b (h : (a, t, j) = (b, t, j)) => by
            injection h), Finset.card_range]
        · rw [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm]
      · intro t1 _ t2 _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rcases Finset.mem_image.mp hx1 with ⟨i1, _, rfl⟩
        rcases Finset.mem_image.mp hx2 with ⟨i2, _, heq⟩
        exact hne ((Prod.mk.inj heq).2 |> Prod.mk.inj |> And.left).symm
    · intro j1 _ j2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_biUnion.mp hx1 with ⟨t1, _, hx1'⟩
      rcases Finset.mem_biUnion.mp hx2 with ⟨t2, _, hx2'⟩
      rcases Finset.mem_image.mp hx1' with ⟨i1, _, rfl⟩
      rcases Finset.mem_image.mp hx2' with ⟨i2, _, heq⟩
      exact hne ((Prod.mk.inj heq).2 |> Prod.mk.inj |> And.right).symm
  -- Constraint index set `Constr = {(z, r, s, u) : z ∈ L, s < min m (M+1), r < m - s, u ≤ D - s}`.
  let Constr : Finset (F × ℕ × ℕ × ℕ) :=
    L.biUnion fun z =>
      (Finset.range (min m (M + 1))).biUnion fun s =>
        (Finset.range (m - s)).biUnion fun r =>
          (Finset.range (D - s + 1)).image fun u => (z, r, s, u)
  have hConstr_mem : ∀ z r s u, (z, r, s, u) ∈ Constr ↔
      z ∈ L ∧ s < min m (M + 1) ∧ r < m - s ∧ u ≤ D - s := by
    intro z r s u
    simp only [Constr, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨z', hz', s', hs', r', hr', u', hu', rfl, rfl, rfl, rfl⟩
      exact ⟨hz', hs', hr', by omega⟩
    · rintro ⟨hz, hs, hr, hu⟩
      exact ⟨z, hz, s, hs, r, hr, u, by omega, rfl, rfl, rfl, rfl⟩
  have hConstr_card : Constr.card =
      L.card * ∑ s ∈ Finset.range (min m (M + 1)), (m - s) * (D - s + 1) := by
    have hinner : ∀ z : F,
        ((Finset.range (min m (M + 1))).biUnion fun s =>
          (Finset.range (m - s)).biUnion fun r =>
            (Finset.range (D - s + 1)).image fun u => (z, r, s, u)).card =
        ∑ s ∈ Finset.range (min m (M + 1)), (m - s) * (D - s + 1) := by
      intro z
      rw [Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.card_biUnion]
        · trans ∑ _r ∈ Finset.range (m - s), (D - s + 1)
          · refine Finset.sum_congr rfl fun r _ => ?_
            rw [Finset.card_image_of_injective _ (fun a b (h : (z, r, s, a) = (z, r, s, b)) => by
              injection h with _ h1; injection h1 with _ h2; injection h2), Finset.card_range]
          · rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
        · intro r1 _ r2 _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          rcases Finset.mem_image.mp hx1 with ⟨u1, _, rfl⟩
          rcases Finset.mem_image.mp hx2 with ⟨u2, _, heq⟩
          exact hne ((Prod.mk.inj heq).2 |> Prod.mk.inj |> And.left).symm
      · intro s1 _ s2 _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rcases Finset.mem_biUnion.mp hx1 with ⟨r1, _, hx1'⟩
        rcases Finset.mem_biUnion.mp hx2 with ⟨r2, _, hx2'⟩
        rcases Finset.mem_image.mp hx1' with ⟨u1, _, rfl⟩
        rcases Finset.mem_image.mp hx2' with ⟨u2, _, heq⟩
        exact hne (((Prod.mk.inj heq).2 |> Prod.mk.inj).2 |> Prod.mk.inj |> And.left).symm
    rw [Finset.card_biUnion]
    · simp only [hinner, Finset.sum_const, smul_eq_mul]
    · intro z1 _ z2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_biUnion.mp hx1 with ⟨s1, _, hx1'⟩
      rcases Finset.mem_biUnion.mp hx2 with ⟨s2, _, hx2'⟩
      rcases Finset.mem_biUnion.mp hx1' with ⟨r1, _, hx1''⟩
      rcases Finset.mem_biUnion.mp hx2' with ⟨r2, _, hx2''⟩
      rcases Finset.mem_image.mp hx1'' with ⟨u1, _, rfl⟩
      rcases Finset.mem_image.mp hx2'' with ⟨u2, _, heq⟩
      exact hne (Prod.mk.inj heq).1.symm
  -- Define the Hasse constraint linear map `T : (Idx → F) →ₗ[F] (Constr → F)`.
  let hassePoly (v : {x // x ∈ Idx} → F) (z : F) (r s : ℕ) : Polynomial F :=
    ∑ x : {x // x ∈ Idx},
      C (v x * (x.1.1.choose r : F) * (x.1.2.2.choose s : F) * z ^ (x.1.1 - r)) *
        X ^ x.1.2.1 * (C (f z) + C (g z) * X) ^ (x.1.2.2 - s)
  let T : ({x // x ∈ Idx} → F) →ₗ[F] ({c // c ∈ Constr} → F) :=
    { toFun := fun v c => (hassePoly v c.1.1 c.1.2.1 c.1.2.2.1).coeff c.1.2.2.2
      map_add' := fun v w => by
        ext c
        simp only [hassePoly, Pi.add_apply, add_mul, map_add, add_mul, Finset.sum_add_distrib,
          coeff_add]
      map_smul' := fun a v => by
        ext c
        simp only [hassePoly, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc,
          map_mul, ← Finset.mul_sum, coeff_C_mul] }
  have hfinrank_lt : Module.finrank F ({c // c ∈ Constr} → F) <
      Module.finrank F ({x // x ∈ Idx} → F) := by
    rw [Module.finrank_pi, Module.finrank_pi, Fintype.card_coe, Fintype.card_coe,
      hConstr_card, hIdx_card]
    exact hcount
  obtain ⟨v, hv_ker, hv_ne⟩ : ∃ v : {x // x ∈ Idx} → F, v ∈ LinearMap.ker T ∧ v ≠ 0 := by
    have hker_pos : 0 < Module.finrank F (LinearMap.ker T) := by
      have hrk := LinearMap.finrank_range_add_finrank_ker T
      have hrange : Module.finrank F (LinearMap.range T) ≤
          Module.finrank F ({c // c ∈ Constr} → F) := Submodule.finrank_le _
      omega
    have hker_ne : LinearMap.ker T ≠ ⊥ := by
      intro hbot
      rw [hbot, finrank_bot] at hker_pos
      omega
    exact Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  -- Assemble `Q ∈ F[X][Y][Z]` from `v`.
  let Q : AffTriPoly F :=
    ∑ x : {x // x ∈ Idx},
      C (C (C (v x) * X ^ x.1.1) * X ^ x.1.2.1) * X ^ x.1.2.2
  have hQ_coeff : ∀ i t j : ℕ, affCoeff Q i t j =
      if h : (i, t, j) ∈ Idx then v ⟨(i, t, j), h⟩ else 0 := by
    intro i t j
    simp only [affCoeff, Q, finset_sum_coeff]
    have hterm : ∀ x : {x // x ∈ Idx},
        (((C (C (C (v x) * X ^ x.1.1) * X ^ x.1.2.1) * X ^ x.1.2.2 : AffTriPoly F).coeff j).coeff t).coeff i =
        if x.1 = (i, t, j) then v x else 0 := by
      intro ⟨⟨i', t', j'⟩, hx⟩
      rw [coeff_C_mul_X_pow]
      by_cases hj : j = j'
      · subst hj
        rw [if_pos rfl, coeff_C_mul_X_pow]
        by_cases ht : t = t'
        · subst ht
          rw [if_pos rfl, coeff_C_mul_X_pow]
          by_cases hi : i = i'
          · subst hi; simp
          · simp [hi, Ne.symm hi]
        · simp [ht, Ne.symm ht]
      · simp [hj, Ne.symm hj]
    simp_rw [hterm]
    split_ifs with hmem
    · rw [Finset.sum_eq_single ⟨(i, t, j), hmem⟩]
      · simp
      · intro x _ hxne
        rw [if_neg]
        intro heq
        exact hxne (Subtype.ext heq)
      · intro h; exact absurd (Finset.mem_univ _) h
    · refine Finset.sum_eq_zero fun x _ => ?_
      rw [if_neg]
      intro heq
      exact hmem (heq ▸ x.2)
  have hQ_ne : Q ≠ 0 := by
    intro hQ0
    apply hv_ne
    ext ⟨⟨i, t, j⟩, hx⟩
    have h0 : affCoeff Q i t j = 0 := by simp [affCoeff, hQ0]
    rw [hQ_coeff, dif_pos hx] at h0
    exact h0
  have hQ_degYZ : affDegYZ Q ≤ D := by
    rw [affDegYZ_le_iff]
    intro j hj
    have hdeg_le : (Q.coeff j).natDegree ≤ D - j := by
      rw [natDegree_le_iff_coeff_eq_zero]
      intro t ht
      ext i
      rw [coeff_zero]
      change affCoeff Q i t j = 0
      rw [hQ_coeff]
      split_ifs with hmem
      · have h := (hIdx_mem i t j).mp hmem
        omega
      · rfl
    have hj_le : j ≤ D := by
      by_contra hgt
      apply hj
      ext t i
      rw [coeff_zero, coeff_zero]
      change affCoeff Q i t j = 0
      rw [hQ_coeff]
      split_ifs with hmem
      · have h := (hIdx_mem i t j).mp hmem
        omega
      · rfl
    omega
  have hQ_degZ_le : Q.natDegree ≤ M := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro j hj
    ext t i
    rw [coeff_zero, coeff_zero]
    change affCoeff Q i t j = 0
    rw [hQ_coeff]
    split_ifs with hmem
    · have h := (hIdx_mem i t j).mp hmem
      omega
    · rfl
  have hQ_deg11d : affDeg11d d Q < m * A := by
    have hle : affDeg11d d Q ≤ m * A - 1 := by
      rw [affDeg11d_le_iff]
      intro j t i hij
      rw [hQ_coeff] at hij
      split_ifs at hij with hmem
      · have h := (hIdx_mem i t j).mp hmem
        omega
      · exact absurd rfl hij
    omega
  -- Every Hasse polynomial `hassePoly v z r s` vanishes identically for `z ∈ L, r + s < m`.
  have hhasse_zero : ∀ z ∈ L, ∀ r s : ℕ, r + s < m → hassePoly v z r s = 0 := by
    intro z hz r s hrs
    by_cases hsM : M < s
    · refine Finset.sum_eq_zero fun x _ => ?_
      have hx := (hIdx_mem x.1.1 x.1.2.1 x.1.2.2).mp x.2
      have hch : x.1.2.2.choose s = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [hch]
    · ext u
      rw [coeff_zero]
      by_cases hu : u ≤ D - s
      · have hc : (z, r, s, u) ∈ Constr :=
          (hConstr_mem z r s u).mpr ⟨hz, by omega, by omega, hu⟩
        have hker := congrFun (LinearMap.mem_ker.mp hv_ker) ⟨(z, r, s, u), hc⟩
        exact hker
      · refine coeff_eq_zero_of_natDegree_lt ?_
        have hdeg : (hassePoly v z r s).natDegree ≤ D - s := by
          refine natDegree_sum_le_of_forall_le _ _ fun x _ => ?_
          by_cases hjs : x.1.2.2 < s
          · have hch : x.1.2.2.choose s = 0 := Nat.choose_eq_zero_of_lt hjs
            simp [hch]
          · have hx := (hIdx_mem x.1.1 x.1.2.1 x.1.2.2).mp x.2
            have hlin : (C (f z) + C (g z) * X : Polynomial F).natDegree ≤ 1 := by
              refine (natDegree_add_le _ _).trans (max_le (by simp) ?_)
              exact (natDegree_C_mul_le _ _).trans (by simp)
            calc (C (v x * (x.1.1.choose r : F) * (x.1.2.2.choose s : F) * z ^ (x.1.1 - r)) *
                  X ^ x.1.2.1 * (C (f z) + C (g z) * X) ^ (x.1.2.2 - s)).natDegree
                ≤ (C (v x * (x.1.1.choose r : F) * (x.1.2.2.choose s : F) * z ^ (x.1.1 - r)) *
                    X ^ x.1.2.1).natDegree +
                  ((C (f z) + C (g z) * X) ^ (x.1.2.2 - s)).natDegree := natDegree_mul_le
              _ ≤ x.1.2.1 + (x.1.2.2 - s) * (C (f z) + C (g z) * X).natDegree := by
                  refine Nat.add_le_add ?_ natDegree_pow_le
                  exact (natDegree_C_mul_le _ _).trans (by simp)
              _ ≤ x.1.2.1 + (x.1.2.2 - s) * 1 :=
                  Nat.add_le_add_left (Nat.mul_le_mul_left _ hlin) _
              _ ≤ D - s := by omega
        omega
  -- Multiplicity vanishing: for `z ∈ L` with `f z + (α + β * z) * g z = P.eval z`,
  -- `(X - C z) ^ m ∣ evalYZLine α β P Q`.
  have hdvd_at : ∀ (α β : F) (P : Polynomial F) (z : F),
      z ∈ L → f z + (α + β * z) * g z = P.eval z →
      (X - C z) ^ m ∣ evalYZLine α β P Q := by
    intro α β P z hz hagree
    let Y' : Polynomial F := C α + C β * (X + C z)
    let Z0 : Polynomial F := C (f z) + Y' * C (g z)
    let Δ : Polynomial F := P.comp (X + C z) - Z0
    have hX_dvd_Δ : X ∣ Δ := by
      rw [show (X : Polynomial F) = X - C 0 by simp, dvd_iff_isRoot, IsRoot.def]
      simp only [Δ, Z0, Y', eval_sub, eval_comp, eval_add, eval_mul, eval_C, eval_X, zero_add]
      rw [← hagree]; ring
    rcases hX_dvd_Δ with ⟨W, hΔ_eq⟩
    have hcomp : (evalYZLine α β P Q).comp (X + C z) =
        ∑ x : {x // x ∈ Idx},
          C (v x) * (X + C z) ^ x.1.1 * Y' ^ x.1.2.1 * (Δ + Z0) ^ x.1.2.2 := by
      have hQZ : evalYZLine α β P Q =
          ∑ x : {x // x ∈ Idx},
            C (v x) * X ^ x.1.1 * (C α + C β * X) ^ x.1.2.1 * P ^ x.1.2.2 := by
        simp only [Q, map_sum, map_mul, map_pow, evalYZLine_C, evalYZLine_X,
          evalYLine_C, evalYLine_X]
      rw [hQZ, sum_comp]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [mul_comp, pow_comp, C_comp, X_comp, add_comp, Y', Δ]
      ring
    have hXm_dvd : X ^ m ∣ (evalYZLine α β P Q).comp (X + C z) := by
      rw [hcomp]
      have hexp : ∀ x : {x // x ∈ Idx},
          C (v x) * (X + C z) ^ x.1.1 * Y' ^ x.1.2.1 * (Δ + Z0) ^ x.1.2.2 =
          ∑ r ∈ Finset.range (x.1.1 + 1), ∑ s ∈ Finset.range (x.1.2.2 + 1),
            C (v x * (x.1.1.choose r : F) * (x.1.2.2.choose s : F) * z ^ (x.1.1 - r)) *
              Y' ^ x.1.2.1 * Z0 ^ (x.1.2.2 - s) * (X ^ r * Δ ^ s) := by
        intro x
        rw [add_pow X (C z) x.1.1, add_pow Δ Z0 x.1.2.2]
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
        simp only [map_mul, map_pow, map_natCast]
        ring
      simp_rw [hexp]
      let Rmax := m * A + 1
      let Smax := M + 1
      have hpad : ∀ x : {x // x ∈ Idx},
          (∑ r ∈ Finset.range (x.1.1 + 1), ∑ s ∈ Finset.range (x.1.2.2 + 1),
            C (v x * (x.1.1.choose r : F) * (x.1.2.2.choose s : F) * z ^ (x.1.1 - r)) *
              Y' ^ x.1.2.1 * Z0 ^ (x.1.2.2 - s) * (X ^ r * Δ ^ s)) =
          ∑ r ∈ Finset.range Rmax, ∑ s ∈ Finset.range Smax,
            C (v x * (x.1.1.choose r : F) * (x.1.2.2.choose s : F) * z ^ (x.1.1 - r)) *
              Y' ^ x.1.2.1 * Z0 ^ (x.1.2.2 - s) * (X ^ r * Δ ^ s) := by
        intro x
        have hx := (hIdx_mem x.1.1 x.1.2.1 x.1.2.2).mp x.2
        rw [Finset.sum_subset (Finset.range_mono (by omega : x.1.1 + 1 ≤ Rmax))]
        · refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.sum_subset (Finset.range_mono (by omega : x.1.2.2 + 1 ≤ Smax))]
          intro s _ hs
          have hch : x.1.2.2.choose s = 0 :=
            Nat.choose_eq_zero_of_lt (by rw [Finset.mem_range] at hs; omega)
          simp [hch]
        · intro r _ hr
          refine Finset.sum_eq_zero fun s _ => ?_
          have hch : x.1.1.choose r = 0 :=
            Nat.choose_eq_zero_of_lt (by rw [Finset.mem_range] at hr; omega)
          simp [hch]
      simp_rw [hpad]
      rw [Finset.sum_comm]
      refine Finset.dvd_sum fun r _ => ?_
      rw [Finset.sum_comm]
      refine Finset.dvd_sum fun s _ => ?_
      by_cases hrs : r + s < m
      · rw [← Finset.sum_mul]
        have hcoeff_eq : (∑ x : {x // x ∈ Idx},
            C (v x * (x.1.1.choose r : F) * (x.1.2.2.choose s : F) * z ^ (x.1.1 - r)) *
              Y' ^ x.1.2.1 * Z0 ^ (x.1.2.2 - s)) =
            (hassePoly v z r s).eval₂ C Y' := by
          simp only [hassePoly, eval₂_finset_sum, eval₂_mul, eval₂_pow, eval₂_C, eval₂_X,
            eval₂_add, Z0]
          refine Finset.sum_congr rfl fun x _ => ?_
          ring
        rw [hcoeff_eq, hhasse_zero z hz r s hrs, eval₂_zero, zero_mul]
        exact dvd_zero _
      · refine Finset.dvd_sum fun x _ => ?_
        have hpow_dvd : X ^ m ∣ X ^ r * Δ ^ s := by
          rw [hΔ_eq, mul_pow]
          have : X ^ r * (X ^ s * W ^ s) = X ^ (r + s) * W ^ s := by rw [pow_add]; ring
          rw [this]
          exact dvd_mul_of_dvd_left (pow_dvd_pow X (by omega)) _
        exact dvd_mul_of_dvd_right hpow_dvd _
    rcases hXm_dvd with ⟨U, hU⟩
    have hcomp_back : ((evalYZLine α β P Q).comp (X + C z)).comp (X - C z) =
        (X ^ m * U).comp (X - C z) := congrArg (fun p : Polynomial F => p.comp (X - C z)) hU
    have h1 : ((evalYZLine α β P Q).comp (X + C z)).comp (X - C z) = evalYZLine α β P Q := by
      rw [comp_assoc]
      simp [add_comp]
    rw [h1, mul_comp, pow_comp, X_comp] at hcomp_back
    exact ⟨U.comp (X - C z), hcomp_back⟩
  -- Prove the vanishing condition (4.2) for every `(α, β, P)` with `deg P ≤ d` and `|S| ≥ A`.
  have hvanish : ∀ (α β : F) (P : Polynomial F),
      P.natDegree ≤ d →
      A ≤ (L.filter fun z => f z + (α + β * z) * g z = P.eval z).card →
      evalYZLine α β P Q = 0 := by
    intro α β P hP hS
    set S := L.filter fun z => f z + (α + β * z) * g z = P.eval z
    have hprod_dvd : (∏ z ∈ S, (X - C z) ^ m) ∣ evalYZLine α β P Q := by
      refine Finset.prod_dvd_of_coprime ?_ fun z hz => ?_
      · intro z1 _ z2 _ hne
        exact ((Polynomial.isCoprime_X_sub_C_of_isUnit_sub
          (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hne))).pow_left).pow_right
      · have hz' := Finset.mem_filter.mp hz
        exact hdvd_at α β P z hz'.1 hz'.2
    by_contra hne
    have hdeg_le : (∏ z ∈ S, (X - C z) ^ m).natDegree ≤ (evalYZLine α β P Q).natDegree :=
      Polynomial.natDegree_le_of_dvd hprod_dvd hne
    have hprod_deg : (∏ z ∈ S, (X - C z) ^ m).natDegree = S.card * m := by
      have hmonic : ∀ z ∈ S, ((X - C z : Polynomial F) ^ m).Monic :=
        fun z _ => (monic_X_sub_C z).pow m
      rw [natDegree_prod_of_monic _ _ hmonic]
      simp [natDegree_pow]
    have hdeg_ub : (evalYZLine α β P Q).natDegree ≤ affDeg11d d Q :=
      natDegree_evalYZLine_le d Q α β P hP
    have : m * A ≤ S.card * m := by nlinarith
    omega
  -- Prove `1 ≤ Q.natDegree`.
  have hQ_degZ_pos : 1 ≤ Q.natDegree := by
    by_contra h0
    have hdeg0 : Q.natDegree = 0 := by omega
    have hQ_eq_C : Q = C (Q.coeff 0) := eq_C_of_natDegree_eq_zero hdeg0
    have hC0_ne : Q.coeff 0 ≠ 0 := by
      intro h
      rw [h, map_zero] at hQ_eq_C
      exact hQ_ne hQ_eq_C
    obtain ⟨t0, ht0_ne⟩ : ∃ t0, (Q.coeff 0).coeff t0 ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hC0_ne (Polynomial.ext fun t => by simp [hall t])
    set p0 : Polynomial F := (Q.coeff 0).coeff t0
    have hp0_dvd : ∀ z ∈ L, (X - C z) ^ m ∣ p0 := by
      intro z hz
      have hcomp_dvd : X ^ m ∣ p0.comp (X + C z) := by
        rw [Polynomial.X_pow_dvd_iff]
        intro r hr
        have hzero := hhasse_zero z hz r 0 (by omega)
        have hcoeff := congrArg (fun p : Polynomial F => p.coeff t0) hzero
        simp only [hassePoly, coeff_zero, finset_sum_coeff] at hcoeff
        have hterm_eq : ∀ x : {x // x ∈ Idx},
            (C (v x * (x.1.1.choose r : F) * (x.1.2.2.choose 0 : F) * z ^ (x.1.1 - r)) *
              X ^ x.1.2.1 * (C (f z) + C (g z) * X) ^ (x.1.2.2 - 0)).coeff t0 =
            if x.1.2.2 = 0 ∧ x.1.2.1 = t0 then
              v x * (x.1.1.choose r : F) * z ^ (x.1.1 - r) else 0 := by
          intro ⟨⟨i', t', j'⟩, hx⟩
          by_cases hj' : j' = 0
          · subst hj'
            simp only [Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.sub_zero, pow_zero,
              coeff_C_mul_X_pow]
            by_cases ht' : t' = t0
            · subst ht'; simp
            · simp [ht', Ne.symm ht']
          · have hv0 : v ⟨(i', t', j'), hx⟩ = 0 := by
              have hq0 : affCoeff Q i' t' j' = 0 := by
                simp only [affCoeff]
                rw [hQ_eq_C, coeff_C, if_neg hj', coeff_zero, coeff_zero]
              rw [hQ_coeff, dif_pos hx] at hq0
              exact hq0
            simp [hj', hv0]
        simp_rw [hterm_eq] at hcoeff
        have hcomp_coeff : (p0.comp (X + C z)).coeff r =
            ∑ i ∈ Finset.range (p0.natDegree + 1),
              p0.coeff i * (i.choose r : F) * z ^ (i - r) := by
          conv_lhs => rw [as_sum_range_C_mul_X_pow p0]
          rw [sum_comp, finset_sum_coeff]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [mul_comp, C_comp, pow_comp, X_comp, add_pow, Finset.mul_sum, finset_sum_coeff]
          by_cases hri : r ≤ i
          · rw [Finset.sum_eq_single r]
            · have : C (p0.coeff i) * (X ^ r * C z ^ (i - r) * (i.choose r : Polynomial F)) =
                  C (p0.coeff i * (i.choose r : F) * z ^ (i - r)) * X ^ r := by
                simp only [map_mul, map_pow, map_natCast]; ring
              rw [this, coeff_C_mul_X_pow, if_pos rfl]
            · intro k _ hkne
              have : C (p0.coeff i) * (X ^ k * C z ^ (i - k) * (i.choose k : Polynomial F)) =
                  C (p0.coeff i * (i.choose k : F) * z ^ (i - k)) * X ^ k := by
                simp only [map_mul, map_pow, map_natCast]; ring
              rw [this, coeff_C_mul_X_pow, if_neg hkne.symm]
            · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
          · rw [Finset.sum_eq_zero]
            · have hch : i.choose r = 0 := Nat.choose_eq_zero_of_lt (by omega)
              simp [hch]
            · intro k hk
              have hkne : r ≠ k := by have := Finset.mem_range.mp hk; omega
              have : C (p0.coeff i) * (X ^ k * C z ^ (i - k) * (i.choose k : Polynomial F)) =
                  C (p0.coeff i * (i.choose k : F) * z ^ (i - k)) * X ^ k := by
                simp only [map_mul, map_pow, map_natCast]; ring
              rw [this, coeff_C_mul_X_pow, if_neg hkne]
        rw [hcomp_coeff, ← hcoeff]
        have hsum_eq : (∑ x : {x // x ∈ Idx},
            if x.1.2.2 = 0 ∧ x.1.2.1 = t0 then v x * (x.1.1.choose r : F) * z ^ (x.1.1 - r) else 0) =
            ∑ i ∈ Finset.range (p0.natDegree + 1),
              p0.coeff i * (i.choose r : F) * z ^ (i - r) := by
          have hfilter : (∑ x : {x // x ∈ Idx},
              if x.1.2.2 = 0 ∧ x.1.2.1 = t0 then v x * (x.1.1.choose r : F) * z ^ (x.1.1 - r) else 0) =
              ∑ i ∈ Finset.range (m * A - D),
                p0.coeff i * (i.choose r : F) * z ^ (i - r) := by
            rw [← Finset.sum_filter]
            refine Finset.sum_nbij (fun x : {x // x ∈ Idx} => x.1.1) ?_ ?_ ?_ ?_
            · intro x hx
              rw [Finset.mem_filter] at hx
              have hmem := (hIdx_mem x.1.1 x.1.2.1 x.1.2.2).mp x.2
              rw [hx.2.1] at hmem
              rw [Finset.mem_range]
              dsimp only
              omega
            · intro x1 hx1 x2 hx2 hEq
              rw [Finset.mem_coe, Finset.mem_filter] at hx1 hx2
              apply Subtype.ext
              rcases x1 with ⟨⟨i1, t1, j1⟩, _⟩
              rcases x2 with ⟨⟨i2, t2, j2⟩, _⟩
              dsimp only at hEq hx1 hx2 ⊢
              exact Prod.ext hEq (Prod.ext (hx1.2.2.trans hx2.2.2.symm) (hx1.2.1.trans hx2.2.1.symm))
            · intro i hi
              rw [Finset.mem_coe, Finset.mem_range] at hi
              have ht0D : t0 ≤ D := by
                have hle := (affDegYZ_le_iff Q D).mp hQ_degYZ 0 hC0_ne
                have ht0_le : t0 ≤ (Q.coeff 0).natDegree := le_natDegree_of_ne_zero ht0_ne
                omega
              have hmem : (i, t0, 0) ∈ Idx :=
                (hIdx_mem i t0 0).mpr ⟨Nat.zero_le _, by omega, by simpa using hi⟩
              refine ⟨⟨(i, t0, 0), hmem⟩, ?_, rfl⟩
              rw [Finset.mem_coe, Finset.mem_filter]
              exact ⟨Finset.mem_univ _, rfl, rfl⟩
            · intro x hx
              rw [Finset.mem_filter] at hx
              have heq : x.1 = (x.1.1, t0, 0) := by
                rcases x with ⟨⟨i', t', j'⟩, _⟩
                dsimp only at hx ⊢
                exact Prod.ext rfl (Prod.ext hx.2.2 hx.2.1)
              have hmem : (x.1.1, t0, 0) ∈ Idx := heq ▸ x.2
              have hp0_eq : p0.coeff x.1.1 = affCoeff Q x.1.1 t0 0 := rfl
              have hv_eq : v x = v ⟨(x.1.1, t0, 0), hmem⟩ := congrArg v (Subtype.ext heq)
              dsimp only
              rw [hp0_eq, hQ_coeff, dif_pos hmem, hv_eq]
          rw [hfilter]
          have hp0_deg_lt : p0.natDegree < m * A - D := by
            have hlc : p0.coeff p0.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr ht0_ne
            change affCoeff Q p0.natDegree t0 0 ≠ 0 at hlc
            rw [hQ_coeff] at hlc
            split_ifs at hlc with hmem
            · have := (hIdx_mem p0.natDegree t0 0).mp hmem
              omega
            · exact absurd rfl hlc
          symm
          rw [Finset.sum_subset (Finset.range_mono (by omega : p0.natDegree + 1 ≤ m * A - D))]
          intro i _ hi
          have hgt : p0.natDegree < i := by rw [Finset.mem_range] at hi; omega
          rw [coeff_eq_zero_of_natDegree_lt hgt]
          simp
        exact hsum_eq.symm
      rcases hcomp_dvd with ⟨U, hU⟩
      have hback : (p0.comp (X + C z)).comp (X - C z) = (X ^ m * U).comp (X - C z) :=
        congrArg (fun p : Polynomial F => p.comp (X - C z)) hU
      have h1 : (p0.comp (X + C z)).comp (X - C z) = p0 := by
        rw [comp_assoc]; simp [add_comp]
      rw [h1, mul_comp, pow_comp, X_comp] at hback
      exact ⟨U.comp (X - C z), hback⟩
    have hprod_dvd : (∏ z ∈ L, (X - C z) ^ m) ∣ p0 := by
      refine Finset.prod_dvd_of_coprime ?_ hp0_dvd
      intro z1 _ z2 _ hne
      exact ((Polynomial.isCoprime_X_sub_C_of_isUnit_sub
        (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hne))).pow_left).pow_right
    have hdeg_le : (∏ z ∈ L, (X - C z) ^ m).natDegree ≤ p0.natDegree :=
      Polynomial.natDegree_le_of_dvd hprod_dvd ht0_ne
    have hprod_deg : (∏ z ∈ L, (X - C z) ^ m).natDegree = L.card * m := by
      have hmonic : ∀ z ∈ L, ((X - C z : Polynomial F) ^ m).Monic :=
        fun z _ => (monic_X_sub_C z).pow m
      rw [natDegree_prod_of_monic _ _ hmonic]
      simp [natDegree_pow]
    have hp0_deg_lt : p0.natDegree < m * A := by
      have hlc : affCoeff Q p0.natDegree t0 0 ≠ 0 := leadingCoeff_ne_zero.mpr ht0_ne
      have hle := (affDeg11d_le_iff d Q (affDeg11d d Q)).mp le_rfl 0 t0 p0.natDegree hlc
      omega
    have : m * A ≤ L.card * m := by nlinarith
    omega
  exact ⟨Q, hQ_ne, hQ_degYZ, hQ_degZ_pos, hQ_degZ_le, hQ_deg11d, hvanish⟩

/-- Paper Lemma 4.2: Trivariate interpolation over `F` along affine lines.
Produces a nonzero `Q ∈ F[X][Y][Z]` with `affDegYZ Q ≤ D`, `1 ≤ Q.natDegree ≤ M`,
`affDeg11d d Q < m * A`, such that `Q(X, α + β*X, P(X)) = 0` whenever `deg P ≤ d`
and `|S_{α,β}(P)| ≥ A`. -/
theorem exists_affine_interpolant [DecidableEq F]
    (L : Finset F) (d A : ℕ) (ρ η : ℝ)
    (hd : 1 ≤ d) (hdn : d < L.card)
    (hρ : ρ = (d : ℝ) / (L.card : ℝ))
    (hη0 : 0 < η) (hη : η < 1 - Real.sqrt ρ)
    (hA : A = Nat.ceil ((Real.sqrt ρ + η) * (L.card : ℝ)))
    (hη2 : 4 / ρ ≤ (L.card : ℝ) * η ^ 2)
    (f g : F → F) :
    let m := Nat.ceil (2 / η)
    let D := Nat.ceil ((m + 1 / 2 : ℝ) ^ 2 / (3 * ρ)) - 1
    let M := min D ((m * A - D - 1) / d)
    ∃ Q : AffTriPoly F,
      Q ≠ 0 ∧
      affDegYZ Q ≤ D ∧
      1 ≤ Q.natDegree ∧
      Q.natDegree ≤ M ∧
      affDeg11d d Q < m * A ∧
      ∀ (α β : F) (P : Polynomial F),
        P.natDegree ≤ d →
        A ≤ (L.filter fun z => f z + (α + β * z) * g z = P.eval z).card →
        evalYZLine α β P Q = 0 := by
  intro m D M
  have ⟨_, _, _, hMD, hD1mA, hAn, hcount⟩ :=
    affine_interp_unknowns_gt_constraints L.card d A ρ η hd hdn hρ hη0 hη hA hη2
  exact exists_affine_interpolant_core L d A m D M hMD hD1mA hAn hcount f g

end AffineInterpolation

-- ============================================================================
-- Section 3: Factorization, Frobenius reduction, and excluded pairs (Lemma 4.3)
-- ============================================================================

section AffineFactorization

variable {F : Type*} [Field F]

/-- `affIsCharPow F e` means `e = 1` or `e = p ^ f` where `p = char F` is prime. -/
def affIsCharPow (F : Type*) [Field F] (e : ℕ) : Prop :=
  e = 1 ∨ ∃ p f : ℕ, CharP F p ∧ p.Prime ∧ e = p ^ f

lemma affIsCharPow.pos {e : ℕ} (he : affIsCharPow F e) : 1 ≤ e := by
  rcases he with rfl | ⟨p, f, _, hp, rfl⟩
  · exact le_rfl
  · exact Nat.one_le_pow f p hp.pos

lemma affIsCharPow.mul {e1 e2 : ℕ} (h1 : affIsCharPow F e1) (h2 : affIsCharPow F e2) :
    affIsCharPow F (e1 * e2) := by
  rcases h1 with rfl | ⟨p1, f1, hc1, hp1, rfl⟩
  · simpa using h2
  · rcases h2 with rfl | ⟨p2, f2, hc2, hp2, rfl⟩
    · right; exact ⟨p1, f1, hc1, hp1, by simp⟩
    · have hp : p1 = p2 := CharP.eq F hc1 hc2
      subst hp
      right; exact ⟨p1, f1 + f2, hc1, hp1, (pow_add p1 f1 f2).symm⟩

lemma affIsCharPow.add_pow {R : Type*} [CommRing R] [Algebra F R] {e : ℕ}
    (he : affIsCharPow F e) (a b : R) :
    (a + b) ^ e = a ^ e + b ^ e := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact Subsingleton.elim _ _
  rcases he with rfl | ⟨p, f, hchar, hp, rfl⟩
  · simp
  · haveI : Fact p.Prime := ⟨hp⟩
    haveI : CharP R p := charP_of_injective_algebraMap (algebraMap F R).injective p
    exact add_pow_char_pow a b p f

lemma affIsCharPow.pow_injective {R : Type*} [CommRing R] [IsDomain R] [Algebra F R] {e : ℕ}
    (he : affIsCharPow F e) :
    Function.Injective (fun a : R => a ^ e) := by
  intro a b hab
  dsimp only at hab
  have h1 : a ^ e = (a - b) ^ e + b ^ e := by
    have : a = (a - b) + b := by ring
    conv_lhs => rw [this]
    exact he.add_pow (a - b) b
  have h2 : (a - b) ^ e = 0 := by
    have : (a - b) ^ e + b ^ e = 0 + b ^ e := by rw [← h1, hab, zero_add]
    exact add_right_cancel this
  exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero h2)

/-- The `e`-th power Frobenius ring hom on any `F`-algebra when `affIsCharPow F e`. -/
def frobPowHom {e : ℕ} (he : affIsCharPow F e) : F →+* F where
  toFun := fun a => a ^ e
  map_one' := one_pow e
  map_mul' := fun a b => mul_pow a b e
  map_zero' := zero_pow (by have := he.pos; omega)
  map_add' := fun a b => he.add_pow a b

/-- Over a finite field `F`, `a ↦ a^e` is a ring automorphism whenever `affIsCharPow F e`. -/
noncomputable def frobPowEquiv [Fintype F] {e : ℕ} (he : affIsCharPow F e) : F ≃+* F :=
  RingEquiv.ofBijective (frobPowHom he)
    ((Fintype.bijective_iff_injective_and_card (frobPowHom he)).mpr
      ⟨he.pow_injective (R := F), rfl⟩)

/-- The unique `e`-th root ring automorphism `a ↦ a^{1/e}` over a finite field `F`. -/
noncomputable def frobRoot [Fintype F] {e : ℕ} (he : affIsCharPow F e) : F ≃+* F :=
  (frobPowEquiv he).symm

@[simp]
lemma frobRoot_pow [Fintype F] {e : ℕ} (he : affIsCharPow F e) (a : F) :
    (frobRoot he a) ^ e = a :=
  (frobPowEquiv he).apply_symm_apply a

@[simp]
lemma frobRoot_of_pow [Fintype F] {e : ℕ} (he : affIsCharPow F e) (a : F) :
    frobRoot he (a ^ e) = a :=
  (frobPowEquiv he).symm_apply_apply a

/-- Ring homomorphism on `F[X][Y][Z]` substituting `X ↦ X^e`, `Y ↦ Y^e`, `Z ↦ Z`. -/
noncomputable def substXYPow (e : ℕ) : AffTriPoly F →+* AffTriPoly F :=
  Polynomial.mapRingHom
    (Polynomial.eval₂RingHom (Polynomial.C.comp (Polynomial.compRingHom (X ^ e))) (X ^ e))

lemma substXYPow_comp (e1 e2 : ℕ) (Q : AffTriPoly F) :
    substXYPow e1 (substXYPow e2 Q) = substXYPow (e2 * e1) Q := by
  change ((substXYPow e1).comp (substXYPow e2)) Q = substXYPow (e2 * e1) Q
  congr 1
  apply Polynomial.ringHom_ext'
  · apply Polynomial.ringHom_ext'
    · apply Polynomial.ringHom_ext'
      · ext c; simp [substXYPow, Polynomial.compRingHom]
      · simp only [RingHom.comp_apply, substXYPow, Polynomial.compRingHom, coe_mapRingHom,
          Polynomial.map_C, coe_eval₂RingHom, eval₂_C, eval₂_X, map_pow]
        rw [← pow_mul, mul_comm e2 e1]
    · simp [substXYPow, pow_mul, mul_comm]
  · simp [substXYPow]

lemma substXYPow_injective {e : ℕ} (he : 1 ≤ e) :
    Function.Injective (substXYPow (F := F) e) := by
  have hX_inj : Function.Injective (Polynomial.compRingHom (X ^ e : Polynomial F)) := by
    intro p q hpq
    change p.comp (X ^ e) = q.comp (X ^ e) at hpq
    ext i
    have hcoeff : (p.comp (X ^ e)).coeff (e * i) = (q.comp (X ^ e)).coeff (e * i) :=
      congrArg (fun r : Polynomial F => r.coeff (e * i)) hpq
    have hcomp_coeff : ∀ r : Polynomial F, (r.comp (X ^ e)).coeff (e * i) = r.coeff i := by
      intro r
      conv_lhs => rw [as_sum_range_C_mul_X_pow r]
      rw [sum_comp, finset_sum_coeff]
      by_cases hi : i < r.natDegree + 1
      · rw [Finset.sum_eq_single i]
        · rw [mul_comp, C_comp, pow_comp, X_comp, ← pow_mul, coeff_C_mul_X_pow, if_pos rfl]
        · intro k _ hkne
          rw [mul_comp, C_comp, pow_comp, X_comp, ← pow_mul, coeff_C_mul_X_pow, if_neg]
          intro hEq
          exact hkne (Nat.eq_of_mul_eq_mul_left (by omega : 0 < e) hEq.symm)
        · intro h; exact absurd (Finset.mem_range.mpr hi) h
      · rw [Finset.sum_eq_zero]
        · exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm
        · intro k hk
          rw [mul_comp, C_comp, pow_comp, X_comp, ← pow_mul, coeff_C_mul_X_pow, if_neg]
          intro hEq
          have hk' := Finset.mem_range.mp hk
          have : k = i := Nat.eq_of_mul_eq_mul_left (by omega : 0 < e) hEq.symm
          omega
    rw [hcomp_coeff p, hcomp_coeff q] at hcoeff
    exact hcoeff
  have hXY_inj : Function.Injective
      (Polynomial.eval₂RingHom (Polynomial.C.comp (Polynomial.compRingHom (X ^ e : Polynomial F)))
        (X ^ e : Polynomial (Polynomial F))) := by
    intro G H hGH
    refine Polynomial.ext fun t => ?_
    apply hX_inj
    have hcoeff := congrArg (fun r : Polynomial (Polynomial F) => r.coeff (e * t)) hGH
    dsimp only at hcoeff
    have heval_coeff : ∀ r : Polynomial (Polynomial F),
        (Polynomial.eval₂RingHom (Polynomial.C.comp (Polynomial.compRingHom (X ^ e)))
          (X ^ e) r).coeff (e * t) = (r.coeff t).comp (X ^ e) := by
      intro r
      conv_lhs => rw [as_sum_range_C_mul_X_pow r]
      rw [map_sum, finset_sum_coeff]
      by_cases ht : t < r.natDegree + 1
      · rw [Finset.sum_eq_single t]
        · simp only [map_mul, map_pow, coe_eval₂RingHom, eval₂_C, eval₂_X, RingHom.comp_apply,
            ← pow_mul, coeff_C_mul_X_pow]
          simp [Polynomial.compRingHom, Polynomial.comp]
        · intro k _ hkne
          simp only [map_mul, map_pow, coe_eval₂RingHom, eval₂_C, eval₂_X, RingHom.comp_apply,
            ← pow_mul, coeff_C_mul_X_pow]
          rw [if_neg]
          intro hEq
          exact hkne (Nat.eq_of_mul_eq_mul_left (by omega : 0 < e) hEq.symm)
        · intro h; exact absurd (Finset.mem_range.mpr ht) h
      · rw [Finset.sum_eq_zero]
        · rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_comp]
        · intro k hk
          have hk' := Finset.mem_range.mp hk
          simp only [map_mul, map_pow, coe_eval₂RingHom, eval₂_C, eval₂_X, RingHom.comp_apply,
            ← pow_mul, coeff_C_mul_X_pow]
          rw [if_neg]
          intro hEq
          have : k = t := Nat.eq_of_mul_eq_mul_left (by omega : 0 < e) hEq.symm
          omega
    rw [heval_coeff G, heval_coeff H] at hcoeff
    exact hcoeff
  exact Polynomial.map_injective _ hXY_inj

/-- Applying `evalYZLine` after `substXYPow` relates `Q(X^e, (α' + β'*X)^e, P(X^e))`
to `(evalYZLine α β P Q).comp (X^e)` when `α'^e = α, β'^e = β`. -/
lemma evalYZLine_substXYPow [Fintype F] {e : ℕ} (he : affIsCharPow F e)
    (α β : F) (P : Polynomial F) (Q : AffTriPoly F) :
    evalYZLine (frobRoot he α) (frobRoot he β) (P.comp (X ^ e)) (substXYPow e Q) =
      (evalYZLine α β P Q).comp (X ^ e) := by
  change ((evalYZLine (frobRoot he α) (frobRoot he β) (P.comp (X ^ e))).comp (substXYPow e)) Q =
      ((Polynomial.compRingHom (X ^ e)).comp (evalYZLine α β P)) Q
  congr 1
  apply Polynomial.ringHom_ext'
  · apply Polynomial.ringHom_ext'
    · apply Polynomial.ringHom_ext'
      · ext c
        simp [evalYZLine, evalYLineZ, evalYLine, substXYPow, Polynomial.compRingHom]
      · simp [evalYZLine, evalYLineZ, evalYLine, substXYPow, Polynomial.compRingHom]
    · simp only [RingHom.comp_apply, substXYPow, coe_mapRingHom, Polynomial.map_C,
        coe_eval₂RingHom, eval₂_X, evalYZLine_C, evalYLine_X, map_pow, Polynomial.compRingHom]
      rw [he.add_pow, ← C_pow, frobRoot_pow, mul_pow, ← C_pow, frobRoot_pow]
      simp [eval₂_add, eval₂_mul, eval₂_C, eval₂_X]
  · simp [evalYZLine, evalYLineZ, substXYPow, Polynomial.compRingHom, Polynomial.comp]

/-- Frobenius reduction of a single irreducible factor `Q ∈ F[X][Y][Z]` with `1 ≤ deg_Z Q`
over a finite field `F`: produces `(e, R)` with `affIsCharPow F e`, `Irreducible R`,
`1 ≤ R.natDegree`, `R.derivative ≠ 0`, `e * R.natDegree = Q.natDegree`,
`affDegYZ R ≤ affDegYZ Q`, and `R ^ e = substXYPow e Q`. -/
lemma exists_frob_reduction [Fintype F] (Q : AffTriPoly F)
    (hQ_irr : Irreducible Q) (hQ_degZ : 1 ≤ Q.natDegree) :
    ∃ (e : ℕ) (R : AffTriPoly F),
      affIsCharPow F e ∧
      Irreducible R ∧
      1 ≤ R.natDegree ∧
      R.derivative ≠ 0 ∧
      e * R.natDegree = Q.natDegree ∧
      affDegYZ R ≤ affDegYZ Q ∧
      R ^ e = substXYPow e Q := by
  induction hn : Q.natDegree using Nat.strong_induction_on generalizing Q with
  | h n ih =>
    by_cases hderiv : Q.derivative ≠ 0
    · refine ⟨1, Q, Or.inl rfl, hQ_irr, hQ_degZ, hderiv, by simp [hn], le_rfl, ?_⟩
      rw [pow_one]
      symm
      change substXYPow 1 Q = RingHom.id _ Q
      congr 1
      apply Polynomial.ringHom_ext'
      · apply Polynomial.ringHom_ext'
        · apply Polynomial.ringHom_ext'
          · ext c; simp [substXYPow, Polynomial.compRingHom]
          · simp [substXYPow, Polynomial.compRingHom]
        · simp [substXYPow]
      · simp [substXYPow]
    · push Not at hderiv
      set p := ringChar F
      have hQne : Q ≠ 0 := hQ_irr.ne_zero
      have hlc_ne : Q.coeff Q.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr hQne
      have hp_ne0 : p ≠ 0 := by
        intro hp0
        haveI : CharP F 0 := by simpa [p, hp0] using ringChar.charP F
        haveI : CharZero F := CharP.charP_to_charZero F
        have htop : (Q.derivative).coeff (Q.natDegree - 1) =
            Q.coeff Q.natDegree * ((Q.natDegree : Polynomial (Polynomial F))) := by
          rw [coeff_derivative]
          have hsub : Q.natDegree - 1 + 1 = Q.natDegree := by omega
          rw [hsub]
          congr 1
          exact_mod_cast hsub
        rw [hderiv, coeff_zero] at htop
        have hnat_ne : (Q.natDegree : Polynomial (Polynomial F)) ≠ 0 := by
          intro h0
          have hF0 : (Q.natDegree : F) = 0 := by
            have := congrArg (fun G : Polynomial (Polynomial F) => (G.coeff 0).coeff 0) h0
            simpa using this
          exact (Nat.cast_ne_zero.mpr (by omega : Q.natDegree ≠ 0)) hF0
        exact mul_ne_zero hlc_ne hnat_ne htop.symm
      have hp_char : CharP F p := ringChar.charP F
      have hp_prime : p.Prime := (CharP.char_is_prime_or_zero F p).resolve_right hp_ne0
      have hp_ge2 : 2 ≤ p := hp_prime.two_le
      have hp_pow : affIsCharPow F p := Or.inr ⟨p, 1, hp_char, hp_prime, by simp⟩
      have hp_dvd_idx : ∀ j, Q.coeff j ≠ 0 → p ∣ j := by
        intro j hj
        by_cases hj0 : j = 0
        · subst hj0; exact dvd_zero p
        have hd0 : (Q.derivative).coeff (j - 1) = 0 := by rw [hderiv, coeff_zero]
        rw [coeff_derivative] at hd0
        have hsub : j - 1 + 1 = j := by omega
        rw [hsub] at hd0
        have hcast_eq : ((j - 1 : ℕ) : Polynomial (Polynomial F)) + 1 =
            (j : Polynomial (Polynomial F)) := by
          rw [← Nat.cast_add_one, hsub]
        rw [hcast_eq] at hd0
        have hcast0 : (j : Polynomial (Polynomial F)) = 0 := (mul_eq_zero.mp hd0).resolve_left hj
        have hF0 : (j : F) = 0 := by
          have := congrArg (fun G : Polynomial (Polynomial F) => (G.coeff 0).coeff 0) hcast0
          simpa using this
        exact (CharP.cast_eq_zero_iff F p j).mp hF0
      -- Define `Q1` by taking `p`-th roots of coefficients and dividing `Z`-exponents by `p`.
      let rMap : Polynomial (Polynomial F) →+* Polynomial (Polynomial F) :=
        Polynomial.mapRingHom (Polynomial.mapRingHom (frobRoot hp_pow).toRingHom)
      have hrMap_inj : Function.Injective rMap :=
        Polynomial.map_injective _ (Polynomial.map_injective _ (frobRoot hp_pow).injective)
      let Q1 : AffTriPoly F :=
        ∑ j ∈ Finset.range (Q.natDegree / p + 1), C (rMap (Q.coeff (p * j))) * X ^ j
      have hQ1_coeff : ∀ j, Q1.coeff j = rMap (Q.coeff (p * j)) := by
        intro j
        simp only [Q1, finset_sum_coeff]
        by_cases hle : j ≤ Q.natDegree / p
        · rw [Finset.sum_eq_single j]
          · rw [coeff_C_mul_X_pow, if_pos rfl]
          · intro j' _ hne; rw [coeff_C_mul_X_pow, if_neg hne.symm]
          · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
        · rw [Finset.sum_eq_zero]
          · have hgt : Q.natDegree < p * j := by
              have h1 : Q.natDegree / p + 1 ≤ j := by omega
              have h2 := Nat.lt_mul_div_succ Q.natDegree hp_prime.pos
              have h3 : p * (Q.natDegree / p + 1) ≤ p * j := Nat.mul_le_mul_left p h1
              omega
            rw [coeff_eq_zero_of_natDegree_lt hgt, map_zero]
          · intro j' hj'
            have hne : j ≠ j' := by have := Finset.mem_range.mp hj'; omega
            rw [coeff_C_mul_X_pow, if_neg hne]
      -- Verify `Q1 ^ p = substXYPow p Q`.
      have htri_mul_pow : ∀ (A B : AffTriPoly F) (k : ℕ), (A * B) ^ k = A ^ k * B ^ k := by
        intro A B k
        induction k with
        | zero => simp
        | succ k ih => rw [pow_succ, pow_succ, pow_succ, ih]; ring
      have hpow_inner : ∀ G : Polynomial (Polynomial F),
          (rMap G) ^ p = Polynomial.eval₂RingHom
            (Polynomial.C.comp (Polynomial.compRingHom (X ^ p))) (X ^ p) G := by
        intro G
        induction G using Polynomial.induction_on' with
        | add A B hA hB =>
          rw [map_add, map_add, hp_pow.add_pow, hA, hB]
        | monomial t a =>
          rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow, mul_pow]
          simp only [rMap, coe_mapRingHom, Polynomial.map_C, Polynomial.map_X,
            coe_eval₂RingHom, eval₂_C, eval₂_X, RingHom.comp_apply, ← pow_mul]
          congr 1
          · rw [← C_pow]
            congr 1
            induction a using Polynomial.induction_on' with
            | add u v hu hv =>
              rw [Polynomial.map_add, map_add, hp_pow.add_pow, hu, hv]
            | monomial i c =>
              rw [← C_mul_X_pow_eq_monomial, Polynomial.map_mul, Polynomial.map_pow, map_mul,
                map_pow, mul_pow]
              simp only [Polynomial.map_C, Polynomial.map_X,
                Polynomial.compRingHom, coe_eval₂RingHom, eval₂_C, eval₂_X,
                ← C_pow, ← pow_mul, mul_comm i p]
              have hfr : ((frobRoot hp_pow).toRingHom c) ^ p = c := frobRoot_pow hp_pow c
              rw [hfr]
          · rw [mul_comm t p]
      have hQ1_pow : Q1 ^ p = substXYPow p Q := by
        have hsum_pow : ∀ (s : Finset ℕ) (g : ℕ → AffTriPoly F),
            (∑ j ∈ s, g j) ^ p = ∑ j ∈ s, (g j) ^ p := by
          intro s g
          induction s using Finset.induction_on with
          | empty => simp [zero_pow (by omega : p ≠ 0)]
          | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hp_pow.add_pow, ih]
        have hQ_decomp : Q = ∑ j ∈ Finset.range (Q.natDegree / p + 1),
            C (Q.coeff (p * j)) * X ^ (p * j) := by
          refine Polynomial.ext fun k => ?_
          rw [finset_sum_coeff]
          by_cases hk : Q.coeff k = 0
          · rw [hk]; symm
            refine Finset.sum_eq_zero fun j _ => ?_
            rw [coeff_C_mul_X_pow]
            split_ifs with heq
            · rw [← heq, hk]
            · rfl
          · obtain ⟨j, rfl⟩ := hp_dvd_idx k hk
            have hj_le : j ≤ Q.natDegree / p := by
              have hle : p * j ≤ Q.natDegree := le_natDegree_of_ne_zero hk
              exact (Nat.le_div_iff_mul_le hp_prime.pos).mpr (by rw [mul_comm]; exact hle)
            rw [Finset.sum_eq_single j]
            · rw [coeff_C_mul_X_pow, if_pos rfl]
            · intro j' _ hne
              rw [coeff_C_mul_X_pow, if_neg]
              intro hEq
              exact hne (Nat.eq_of_mul_eq_mul_left hp_prime.pos hEq.symm)
            · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
        conv_lhs => rw [show Q1 = ∑ j ∈ Finset.range (Q.natDegree / p + 1),
          C (rMap (Q.coeff (p * j))) * X ^ j from rfl]
        rw [hsum_pow]
        conv_rhs => rw [hQ_decomp, map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [htri_mul_pow, ← C_pow, ← pow_mul, mul_comm j p, hpow_inner]
        simp [substXYPow]
      have hp_dvd_deg : p ∣ Q.natDegree := hp_dvd_idx Q.natDegree hlc_ne
      have hQ1_deg : Q1.natDegree = Q.natDegree / p := by
        apply le_antisymm
        · rw [natDegree_le_iff_coeff_eq_zero]
          intro j hj
          rw [hQ1_coeff]
          have hgt : Q.natDegree < p * j := by
            have h1 := Nat.mul_div_cancel' hp_dvd_deg
            nlinarith
          rw [coeff_eq_zero_of_natDegree_lt hgt, map_zero]
        · apply le_natDegree_of_ne_zero
          rw [hQ1_coeff, Nat.mul_div_cancel' hp_dvd_deg]
          exact fun h0 => hlc_ne (hrMap_inj (h0.trans (map_zero rMap).symm))
      have hQ1_pos : 1 ≤ Q1.natDegree := by
        rw [hQ1_deg]
        have h1 := Nat.mul_div_cancel' hp_dvd_deg
        have hpos : 0 < Q.natDegree / p := by nlinarith
        omega
      have hQ1_lt : Q1.natDegree < n := by
        rw [hQ1_deg, ← hn]
        exact Nat.div_lt_self (by omega) hp_ge2
      have hQ1_degYZ : affDegYZ Q1 ≤ affDegYZ Q := by
        rw [affDegYZ_le_iff]
        intro j hj
        rw [hQ1_coeff] at hj ⊢
        have hne : Q.coeff (p * j) ≠ 0 := fun h0 => hj (by rw [h0, map_zero])
        have hdeg_map : (rMap (Q.coeff (p * j))).natDegree = (Q.coeff (p * j)).natDegree :=
          Polynomial.natDegree_map_eq_of_injective
            (Polynomial.map_injective _ (frobRoot hp_pow).injective) _
        rw [hdeg_map]
        have hle := le_affDegYZ_of_coeff_ne_zero hne
        have hpj : j ≤ p * j := Nat.le_mul_of_pos_left j hp_prime.pos
        omega
      -- Show `Irreducible Q1` by lifting any factorization `Q1 = A * B` to `Q = A' * B'`.
      have hQ1_irr : Irreducible Q1 := by
        have hunit_iff : ∀ P : AffTriPoly F, IsUnit P ↔ P ≠ 0 ∧ P.natDegree = 0 ∧
            (P.coeff 0).natDegree = 0 ∧ ((P.coeff 0).coeff 0).natDegree = 0 := by
          intro P
          constructor
          · intro hU
            have hne := hU.ne_zero
            rcases Polynomial.isUnit_iff.mp hU with ⟨G, hGU, rfl⟩
            rcases Polynomial.isUnit_iff.mp hGU with ⟨g, hgU, rfl⟩
            rcases Polynomial.isUnit_iff.mp hgU with ⟨c, _, rfl⟩
            exact ⟨hne, by simp, by simp, by simp⟩
          · rintro ⟨hne, hZ, hY, hX⟩
            have h1 : P = C (C (C (((P.coeff 0).coeff 0).coeff 0))) := by
              have hz := eq_C_of_natDegree_eq_zero hZ
              have hy := eq_C_of_natDegree_eq_zero hY
              have hx := eq_C_of_natDegree_eq_zero hX
              conv_lhs => rw [hz, hy, hx]
            have hc : (((P.coeff 0).coeff 0).coeff 0) ≠ 0 := by
              intro h0; rw [h0, map_zero, map_zero, map_zero] at h1; exact hne h1
            rw [h1]
            exact ((isUnit_iff_ne_zero.mpr hc).map C).map C |>.map C
        let frobLift (A : AffTriPoly F) : AffTriPoly F :=
          ∑ j ∈ Finset.range (A.natDegree + 1),
            C ((A.coeff j).map (Polynomial.mapRingHom (frobPowHom hp_pow))) * X ^ (p * j)
        have hfrobLift_pow : ∀ A : AffTriPoly F, A ^ p = substXYPow p (frobLift A) := by
          intro A
          have hsum_pow : ∀ (s : Finset ℕ) (g : ℕ → AffTriPoly F),
              (∑ j ∈ s, g j) ^ p = ∑ j ∈ s, (g j) ^ p := by
            intro s g
            induction s using Finset.induction_on with
            | empty => simp [zero_pow (by omega : p ≠ 0)]
            | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hp_pow.add_pow, ih]
          conv_lhs => rw [as_sum_range_C_mul_X_pow A]
          rw [hsum_pow]
          simp only [frobLift, map_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [htri_mul_pow, ← C_pow, ← pow_mul, mul_comm j p]
          simp only [substXYPow, map_mul, map_pow, coe_mapRingHom,
            Polynomial.map_C, Polynomial.map_X]
          congr 2
          rw [← C_pow]
          congr 1
          induction (A.coeff j) using Polynomial.induction_on' with
          | add u v hu hv => rw [hp_pow.add_pow, Polynomial.map_add, map_add, hu, hv]
          | monomial t a =>
            rw [← C_mul_X_pow_eq_monomial, mul_pow, ← C_pow, ← pow_mul, mul_comm t p]
            simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X,
              map_mul, map_pow, coe_eval₂RingHom, eval₂_C, eval₂_X, RingHom.comp_apply]
            congr 1
            · rw [← C_pow]
              congr 1
              induction a using Polynomial.induction_on' with
              | add u v hu hv => rw [hp_pow.add_pow, map_add, map_add, hu, hv]
              | monomial i c =>
                rw [← C_mul_X_pow_eq_monomial, mul_pow, ← C_pow, ← pow_mul, mul_comm i p]
                simp only [coe_mapRingHom, map_mul, map_pow, Polynomial.map_C,
                  Polynomial.map_X, Polynomial.compRingHom, coe_eval₂RingHom, eval₂_C, eval₂_X,
                  frobPowHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, pow_mul]
            · rw [pow_mul]
        have hfrobLift_unit : ∀ A : AffTriPoly F, IsUnit (frobLift A) → IsUnit A := by
          intro A hU
          have hAp : IsUnit (A ^ p) := by
            rw [hfrobLift_pow]; exact hU.map (substXYPow p)
          exact (isUnit_pow_iff (by omega : p ≠ 0)).mp hAp
        refine ⟨?_, ?_⟩
        · intro hU
          have h1 := (hunit_iff Q1).mp hU
          omega
        · intro A B hAB
          have hpow_eq : substXYPow p Q = substXYPow p (frobLift A * frobLift B) := by
            rw [← hQ1_pow, hAB, htri_mul_pow, hfrobLift_pow A, hfrobLift_pow B, map_mul]
          have hQ_eq : Q = frobLift A * frobLift B := substXYPow_injective hp_prime.pos hpow_eq
          rcases hQ_irr.isUnit_or_isUnit hQ_eq with hA | hB
          · exact Or.inl (hfrobLift_unit A hA)
          · exact Or.inr (hfrobLift_unit B hB)
      obtain ⟨e', R, he', hR_irr, hR_pos, hR_deriv, hR_deg, hR_degYZ, hR_pow⟩ :=
        ih Q1.natDegree hQ1_lt Q1 hQ1_irr hQ1_pos rfl
      refine ⟨p * e', R, hp_pow.mul he', hR_irr, hR_pos, hR_deriv, ?_, hR_degYZ.trans hQ1_degYZ, ?_⟩
      · rw [mul_assoc, hR_deg, hQ1_deg, Nat.mul_div_cancel' hp_dvd_deg, hn]
      · rw [mul_comm p e', pow_mul, hR_pow, ← map_pow, hQ1_pow, substXYPow_comp, mul_comm p e']

/-- If `R ∈ F[X][Y][Z]` is irreducible with `1 ≤ deg_Z R` and `R_Z ≠ 0`, then
`Res_Z(R, R_Z) ∈ F[X][Y]` is nonzero. -/
lemma affTriPoly_resultant_derivative_ne_zero (R : AffTriPoly F)
    (hR_irr : Irreducible R) (hR_pos : 1 ≤ R.natDegree) (hR_deriv : R.derivative ≠ 0) :
    Polynomial.resultant R R.derivative R.natDegree R.derivative.natDegree ≠ 0 := by
  let K := FractionRing (Polynomial (Polynomial F))
  let ι : Polynomial (Polynomial F) →+* K := algebraMap (Polynomial (Polynomial F)) K
  have hι_inj : Function.Injective ι := IsFractionRing.injective _ K
  -- `R` is primitive over the UFD `F[X][Y]` because `R` is irreducible with `deg_Z R ≥ 1`.
  have hR_prim : R.IsPrimitive := by
    rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd]
    intro c hc
    rcases hc with ⟨S, hS⟩
    rcases hR_irr.isUnit_or_isUnit hS with hC | hSU
    · exact Polynomial.isUnit_C.mp hC
    · exfalso
      rcases Polynomial.isUnit_iff.mp hSU with ⟨g, _, rfl⟩
      have hdeg0 : R.natDegree = 0 := by rw [hS, ← C_mul, natDegree_C]
      omega
  have hR_map_irr : Irreducible (R.map ι) :=
    (Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map hR_prim).mp hR_irr
  have hR_map_deg : (R.map ι).natDegree = R.natDegree :=
    Polynomial.natDegree_map_eq_of_injective hι_inj R
  have hRd_map_deg : (R.derivative.map ι).natDegree = R.derivative.natDegree :=
    Polynomial.natDegree_map_eq_of_injective hι_inj R.derivative
  have hRd_map_ne : R.derivative.map ι ≠ 0 := by
    intro h0
    exact hR_deriv (Polynomial.map_injective ι hι_inj (by simpa using h0))
  have hnot_dvd : ¬ (R.map ι ∣ R.derivative.map ι) := by
    intro hdvd
    have hle := Polynomial.natDegree_le_of_dvd hdvd hRd_map_ne
    have hlt : R.derivative.natDegree ≤ R.natDegree - 1 := natDegree_derivative_le R
    omega
  have hcop : IsCoprime (R.map ι) (R.derivative.map ι) :=
    hR_map_irr.coprime_iff_not_dvd.mpr hnot_dvd
  have hres_ne : (R.map ι).resultant (R.derivative.map ι) ≠ 0 := by
    intro h0
    exact ((Polynomial.resultant_eq_zero_iff).mp h0).2 hcop
  have hres_eq : ι (Polynomial.resultant R R.derivative R.natDegree R.derivative.natDegree) =
      (R.map ι).resultant (R.derivative.map ι) := by
    rw [← Polynomial.resultant_map_map, hR_map_deg, hRd_map_deg]
  intro h0
  rw [h0, map_zero] at hres_eq
  exact hres_ne hres_eq.symm

/-- A reduced irreducible factor `(e, R)` of the interpolant `Q`. -/
structure AffineReducedFactor (F : Type*) [Field F] where
  e : ℕ
  he : affIsCharPow F e
  R : AffTriPoly F
  hR_irr : Irreducible R
  hR_degZ : 1 ≤ R.natDegree
  hR_deriv : R.derivative ≠ 0

/-- Step 1 of Lemma 4.3: factor `Q` into `C_poly` and reduced irreducible factors `(e_i, R_i)`. -/
private lemma exists_affine_factorization_list [Fintype F]
    (Q : AffTriPoly F) (D M : ℕ)
    (hQ_ne : Q ≠ 0) (hQ_degYZ : affDegYZ Q ≤ D) (hQ_degZ : Q.natDegree ≤ M) :
    ∃ (C_poly : Polynomial (Polynomial F)) (factors : List (AffineReducedFactor F)),
      C_poly ≠ 0 ∧
      C_poly.natDegree + (factors.map fun f => affDegYZ f.R).sum ≤ D ∧
      (∀ f ∈ factors, f.e ≤ M ∧ 1 ≤ affDegYZ f.R) ∧
      ∀ (α β : F) (P : Polynomial F),
        evalYLine α β C_poly ≠ 0 →
        evalYZLine α β P Q = 0 →
        ∃ f ∈ factors,
          evalYZLine (frobRoot f.he α) (frobRoot f.he β) (P.comp (X ^ f.e)) f.R = 0 := by
  classical
  let fs : Multiset (AffTriPoly F) := UniqueFactorizationMonoid.factors Q
  have hfs_prod : Associated fs.prod Q := UniqueFactorizationMonoid.factors_prod hQ_ne
  rcases hfs_prod with ⟨u, hu⟩
  have hfs_irr : ∀ q ∈ fs, Irreducible q := fun q hq =>
    UniqueFactorizationMonoid.irreducible_of_factor q hq
  let fs0 : Multiset (AffTriPoly F) := fs.filter fun q => q.natDegree = 0
  let fs1 : Multiset (AffTriPoly F) := fs.filter fun q => q.natDegree ≠ 0
  have hfs_split : fs = fs0 + fs1 := (Multiset.filter_add_not _ fs).symm
  have hQ_fact : Q = (u : AffTriPoly F) * fs0.prod * fs1.prod := by
    rw [← hu, hfs_split, Multiset.prod_add]; ring
  have hu_deg0 : (u : AffTriPoly F).natDegree = 0 := by
    rcases Polynomial.isUnit_iff.mp u.isUnit with ⟨g, _, hg⟩
    rw [← hg, natDegree_C]
  have hfs0_deg0 : fs0.prod.natDegree = 0 := by
    have hle : fs0.prod.natDegree ≤ (fs0.map Polynomial.natDegree).sum :=
      Polynomial.natDegree_multiset_prod_le fs0
    have hsum0 : (fs0.map Polynomial.natDegree).sum = 0 := by
      refine Multiset.sum_eq_zero fun n hn => ?_
      rcases Multiset.mem_map.mp hn with ⟨q, hq, rfl⟩
      exact (Multiset.mem_filter.mp hq).2
    omega
  have hC_deg0 : ((u : AffTriPoly F) * fs0.prod).natDegree = 0 := by
    have hle := Polynomial.natDegree_mul_le (p := (u : AffTriPoly F)) (q := fs0.prod)
    omega
  let C_poly : Polynomial (Polynomial F) := ((u : AffTriPoly F) * fs0.prod).coeff 0
  have hC_eq : (u : AffTriPoly F) * fs0.prod = C C_poly := eq_C_of_natDegree_eq_zero hC_deg0
  have hC_ne : C_poly ≠ 0 := by
    intro h0
    rw [hC_eq, h0, map_zero, zero_mul] at hQ_fact
    exact hQ_ne hQ_fact
  let Qlist : List (AffTriPoly F) := fs1.toList
  have hQlist_prod : Qlist.prod = fs1.prod := Multiset.prod_toList fs1
  have hQlist_mem : ∀ q ∈ Qlist, Irreducible q ∧ 1 ≤ q.natDegree := by
    intro q hq
    have hq' := Multiset.mem_filter.mp (Multiset.mem_toList.mp hq)
    exact ⟨hfs_irr q hq'.1, by omega⟩
  have hQ_eq_list : Q = C C_poly * Qlist.prod := by rw [hQ_fact, hC_eq, hQlist_prod]
  have hred_exists : ∀ q : {q // q ∈ Qlist},
      ∃ (f : AffineReducedFactor F),
        f.e * f.R.natDegree = q.1.natDegree ∧
        affDegYZ f.R ≤ affDegYZ q.1 ∧
        f.R ^ f.e = substXYPow f.e q.1 := by
    intro ⟨q, hq⟩
    have ⟨hirr, hpos⟩ := hQlist_mem q hq
    obtain ⟨e, R, he, hR_irr, hR_pos, hR_deriv, hdeg, hdegYZ, hpow⟩ :=
      exists_frob_reduction q hirr hpos
    exact ⟨⟨e, he, R, hR_irr, hR_pos, hR_deriv⟩, hdeg, hdegYZ, hpow⟩
  let mkFactor : {q // q ∈ Qlist} → AffineReducedFactor F := fun q => (hred_exists q).choose
  let factors : List (AffineReducedFactor F) := Qlist.attach.map mkFactor
  have hQlist_ne : ∀ q ∈ Qlist, q ≠ 0 := fun q hq => (hQlist_mem q hq).1.ne_zero
  have hQlist_prod_ne : Qlist.prod ≠ 0 := List.prod_ne_zero (fun h0 => hQlist_ne 0 h0 rfl)
  have hdeg_sum_Q : C_poly.natDegree + (Qlist.map affDegYZ).sum ≤ D := by
    have h1 : affDegYZ Q = affDegYZ (C C_poly) + affDegYZ Qlist.prod := by
      conv_lhs => rw [hQ_eq_list]
      exact affDegYZ_mul (C_ne_zero.mpr hC_ne) hQlist_prod_ne
    rw [affDegYZ_C, affDegYZ_prod Qlist hQlist_ne] at h1
    omega
  have hdeg_sum_R : C_poly.natDegree + (factors.map fun f => affDegYZ f.R).sum ≤ D := by
    have hle : (factors.map fun f => affDegYZ f.R).sum ≤ (Qlist.map affDegYZ).sum := by
      simp only [factors, List.map_map]
      have hmap_eq : Qlist.map affDegYZ = Qlist.attach.map (fun q => affDegYZ q.1) :=
        (List.attach_map_val (l := Qlist) (f := affDegYZ)).symm
      rw [hmap_eq]
      exact List.sum_le_sum fun q _ => (hred_exists q).choose_spec.2.1
    omega
  have hfactors_prop : ∀ f ∈ factors, f.e ≤ M ∧ 1 ≤ affDegYZ f.R := by
    intro f hf
    rcases List.mem_map.mp hf with ⟨q, _, rfl⟩
    have hspec := (hred_exists q).choose_spec
    have hq_dvd_prod : q.1 ∣ Qlist.prod := List.dvd_prod q.2
    have hq_dvd_Q : q.1 ∣ Q := by
      rw [hQ_eq_list]
      exact dvd_mul_of_dvd_right hq_dvd_prod (C C_poly)
    have hq_degZ_le : q.1.natDegree ≤ M :=
      (Polynomial.natDegree_le_of_dvd hq_dvd_Q hQ_ne).trans hQ_degZ
    have hdeg_eq : (mkFactor q).e * (mkFactor q).R.natDegree = q.1.natDegree := hspec.1
    have he_le : (mkFactor q).e ≤ M := by
      have hpos : 1 ≤ (mkFactor q).R.natDegree := (mkFactor q).hR_degZ
      have h1 : (mkFactor q).e ≤ (mkFactor q).e * (mkFactor q).R.natDegree :=
        Nat.le_mul_of_pos_right _ hpos
      omega
    have hdeg_pos : 1 ≤ affDegYZ (mkFactor q).R :=
      (mkFactor q).hR_degZ.trans (natDegree_le_affDegYZ _)
    exact ⟨he_le, hdeg_pos⟩
  refine ⟨C_poly, factors, hC_ne, hdeg_sum_R, hfactors_prop, ?_⟩
  intro α β P hnotC hQ0
  rw [hQ_eq_list, map_mul, evalYZLine_C] at hQ0
  have hprod0 : evalYZLine α β P Qlist.prod = 0 := (mul_eq_zero.mp hQ0).resolve_left hnotC
  rw [map_list_prod] at hprod0
  obtain ⟨q, hq_mem, hq0⟩ : ∃ q ∈ Qlist, evalYZLine α β P q = 0 := by
    have := List.prod_eq_zero_iff.mp hprod0
    rcases List.mem_map.mp this with ⟨q, hq, hEq⟩
    exact ⟨q, hq, hEq⟩
  let f := mkFactor ⟨q, hq_mem⟩
  have hf_mem : f ∈ factors := List.mem_map.mpr ⟨⟨q, hq_mem⟩, List.mem_attach _ _, rfl⟩
  have hf_pow : f.R ^ f.e = substXYPow f.e q := (hred_exists ⟨q, hq_mem⟩).choose_spec.2.2
  have hR0 : evalYZLine (frobRoot f.he α) (frobRoot f.he β) (P.comp (X ^ f.e)) f.R = 0 := by
    apply eq_zero_of_pow_eq_zero (n := f.e)
    rw [← map_pow, hf_pow, evalYZLine_substXYPow, hq0, zero_comp]
  exact ⟨f, hf_mem, hR0⟩

/-- Helper: counting `(α, β)` where `G(X, α^{1/e} + β^{1/e}*X) = 0` via the bijection `frobRoot`. -/
private lemma card_evalYLine_frobRoot_eq_zero_le [Fintype F] [DecidableEq F]
    {e : ℕ} (he : affIsCharPow F e) (G : Polynomial (Polynomial F)) (hG : G ≠ 0) :
    (Finset.univ.filter fun c : F × F =>
      evalYLine (frobRoot he c.1) (frobRoot he c.2) G = 0).card ≤ G.natDegree := by
  let φ : F × F → F × F := fun c => (frobRoot he c.1, frobRoot he c.2)
  have hφ_inj : Function.Injective φ := by
    intro ⟨a1, b1⟩ ⟨a2, b2⟩ h
    exact Prod.ext ((frobRoot he).injective (congrArg Prod.fst h))
      ((frobRoot he).injective (congrArg Prod.snd h))
  let S := Finset.univ.filter fun c : F × F => evalYLine (frobRoot he c.1) (frobRoot he c.2) G = 0
  let T := Finset.univ.filter fun c : F × F => evalYLine c.1 c.2 G = 0
  have himg : S.image φ ⊆ T := by
    intro c hc
    rcases Finset.mem_image.mp hc with ⟨c0, hc0, rfl⟩
    rw [Finset.mem_filter] at hc0 ⊢
    exact ⟨Finset.mem_univ _, hc0.2⟩
  calc S.card = (S.image φ).card := (Finset.card_image_of_injective S hφ_inj).symm
    _ ≤ T.card := Finset.card_le_card himg
    _ ≤ G.natDegree := card_evalYLine_eq_zero_le G hG Finset.univ

/-- Paper Lemma 4.3: Factorization, Frobenius reduction, and excluded pairs `E` with `|E| ≤ D^2`. -/
theorem exists_affine_factorization [Fintype F] [DecidableEq F]
    (Q : AffTriPoly F) (D M : ℕ)
    (hQ_ne : Q ≠ 0) (hQ_degYZ : affDegYZ Q ≤ D) (hQ_degZ : Q.natDegree ≤ M) :
    ∃ (C_poly : Polynomial (Polynomial F)) (factors : List (AffineReducedFactor F))
      (E : Finset (F × F)),
      C_poly ≠ 0 ∧
      C_poly.natDegree + (factors.map fun f => affDegYZ f.R).sum ≤ D ∧
      (∀ f ∈ factors, f.e ≤ M ∧ 1 ≤ affDegYZ f.R) ∧
      E.card ≤ D ^ 2 ∧
      ∀ (α β : F) (P : Polynomial F),
        (α, β) ∉ E →
        evalYZLine α β P Q = 0 →
        ∃ f ∈ factors,
          evalYZLine (frobRoot f.he α) (frobRoot f.he β) (P.comp (X ^ f.e)) f.R = 0 ∧
          evalYZLine (frobRoot f.he α) (frobRoot f.he β) (P.comp (X ^ f.e)) f.R.derivative ≠ 0 := by
  obtain ⟨C_poly, factors, hC_ne, hdeg_sum_R, hfactors_prop, hroot_factor⟩ :=
    exists_affine_factorization_list Q D M hQ_ne hQ_degYZ hQ_degZ
  let E_C : Finset (F × F) := Finset.univ.filter fun c => evalYLine c.1 c.2 C_poly = 0
  let resOf (f : AffineReducedFactor F) : Polynomial (Polynomial F) :=
    Polynomial.resultant f.R f.R.derivative f.R.natDegree f.R.derivative.natDegree
  let E_f (f : AffineReducedFactor F) : Finset (F × F) :=
    Finset.univ.filter fun c =>
      evalYLine (frobRoot f.he c.1) (frobRoot f.he c.2) (resOf f) = 0
  let E : Finset (F × F) := E_C ∪ factors.foldr (fun f acc => E_f f ∪ acc) ∅
  have hmem_E : ∀ c : F × F, c ∈ E ↔
      evalYLine c.1 c.2 C_poly = 0 ∨
      ∃ f ∈ factors, evalYLine (frobRoot f.he c.1) (frobRoot f.he c.2) (resOf f) = 0 := by
    intro c
    have hfold : ∀ (L : List (AffineReducedFactor F)),
        c ∈ L.foldr (fun f acc => E_f f ∪ acc) ∅ ↔ ∃ f ∈ L, c ∈ E_f f := by
      intro L
      induction L with
      | nil => simp
      | cons f fs ih =>
        simp only [List.foldr_cons, Finset.mem_union, ih, List.mem_cons, exists_eq_or_imp]
    simp only [E, Finset.mem_union, hfold, E_C, E_f, Finset.mem_filter, Finset.mem_univ, true_and]
  have hEC_card : E_C.card ≤ C_poly.natDegree :=
    card_evalYLine_eq_zero_le C_poly hC_ne Finset.univ
  have hEf_card : ∀ f ∈ factors, (E_f f).card ≤ affDegYZ f.R * (affDegYZ f.R - 1) := by
    intro f _
    have hres_ne : resOf f ≠ 0 :=
      affTriPoly_resultant_derivative_ne_zero f.R f.hR_irr f.hR_degZ f.hR_deriv
    have hres_deg : (resOf f).natDegree ≤ affDegYZ f.R * (affDegYZ f.R - 1) :=
      natDegree_resultant_derivative_le f.R (affDegYZ f.R) le_rfl f.hR_degZ
    exact (card_evalYLine_frobRoot_eq_zero_le f.he (resOf f) hres_ne).trans hres_deg
  have hE_card : E.card ≤ D ^ 2 := by
    have hfold_card : ∀ (L : List (AffineReducedFactor F)),
        (L.foldr (fun f acc => E_f f ∪ acc) ∅).card ≤
          (L.map fun f => (E_f f).card).sum := by
      intro L
      induction L with
      | nil => simp
      | cons f fs ih =>
        simp only [List.foldr_cons, List.map_cons, List.sum_cons]
        exact (Finset.card_union_le _ _).trans (Nat.add_le_add_left ih _)
    have h1 : E.card ≤ C_poly.natDegree +
        (factors.map fun f => affDegYZ f.R * (affDegYZ f.R - 1)).sum := by
      calc E.card ≤ E_C.card + (factors.foldr (fun f acc => E_f f ∪ acc) ∅).card :=
            Finset.card_union_le _ _
        _ ≤ C_poly.natDegree + (factors.map fun f => (E_f f).card).sum :=
            Nat.add_le_add hEC_card (hfold_card factors)
        _ ≤ C_poly.natDegree + (factors.map fun f => affDegYZ f.R * (affDegYZ f.R - 1)).sum := by
            refine Nat.add_le_add_left ?_ _
            exact List.sum_le_sum fun f hf => hEf_card f hf
    have hadd_sq : ∀ a b : ℕ, a ^ 2 + b ^ 2 ≤ (a + b) ^ 2 := by
      intro a b; rw [add_sq]; omega
    have hquad_list : ∀ (L : List ℕ), (L.map fun h => h * (h - 1)).sum ≤ L.sum ^ 2 := by
      intro L
      induction L with
      | nil => simp
      | cons h hs ih =>
        simp only [List.map_cons, List.sum_cons]
        have h1 : h * (h - 1) ≤ h ^ 2 := by
          rw [sq]; exact Nat.mul_le_mul_left h (Nat.sub_le h 1)
        have h2 := hadd_sq h hs.sum
        omega
    have h2 : C_poly.natDegree +
        (factors.map fun f => affDegYZ f.R * (affDegYZ f.R - 1)).sum ≤
        (C_poly.natDegree + (factors.map fun f => affDegYZ f.R).sum) ^ 2 := by
      have hsq := hquad_list (factors.map fun f => affDegYZ f.R)
      rw [List.map_map] at hsq
      have hC_sq : C_poly.natDegree ≤ C_poly.natDegree ^ 2 := by
        rw [sq]; exact Nat.le_mul_self _
      have hcross := hadd_sq C_poly.natDegree (factors.map fun f => affDegYZ f.R).sum
      exact (Nat.add_le_add hC_sq hsq).trans hcross
    exact h1.trans (h2.trans (Nat.pow_le_pow_left hdeg_sum_R 2))
  refine ⟨C_poly, factors, E, hC_ne, hdeg_sum_R, hfactors_prop, hE_card, ?_⟩
  intro α β P hnotE hQ0
  have hnotC : evalYLine α β C_poly ≠ 0 := fun h => hnotE ((hmem_E (α, β)).mpr (Or.inl h))
  obtain ⟨f, hf_mem, hR0⟩ := hroot_factor α β P hnotC hQ0
  have hRd_ne :
      evalYZLine (frobRoot f.he α) (frobRoot f.he β) (P.comp (X ^ f.e)) f.R.derivative ≠ 0 := by
    intro hRd0
    apply hnotE
    rw [hmem_E]
    right
    refine ⟨f, hf_mem, ?_⟩
    set α' := frobRoot f.he α
    set β' := frobRoot f.he β
    set P' := P.comp (X ^ f.e)
    have hres_map : evalYLine α' β' (resOf f) =
        Polynomial.resultant (evalYLineZ α' β' f.R) (evalYLineZ α' β' f.R.derivative)
          f.R.natDegree f.R.derivative.natDegree := by
      simp only [resOf, evalYLineZ]
      exact (Polynomial.resultant_map_map f.R f.R.derivative f.R.natDegree
        f.R.derivative.natDegree (evalYLine α' β')).symm
    rw [hres_map]
    refine resultant_eq_zero_of_common_root _ _ f.R.natDegree f.R.derivative.natDegree
      (by have := f.hR_degZ; omega)
      (Polynomial.natDegree_map_le) (Polynomial.natDegree_map_le) P' ?_ ?_
    · simpa [evalYZLine] using hR0
    · simpa [evalYZLine] using hRd0
  exact ⟨f, hf_mem, hR0, hRd_ne⟩

end AffineFactorization

-- ============================================================================
-- Section 4: Johnson bound and persistent coefficient pairs (Lemmas 3.2, 4.4, 4.5)
-- ============================================================================

section AffinePersistent

variable {F : Type*} [Field F]

/-- Paper Lemma 3.2 ([MS77, Ch. 17, Theorem 3]): combinatorial Johnson bound for
a family of subsets of an `n`-element set `L`, each of size `≥ a * n` and with
pairwise intersections of size `≤ b * n`, where `0 < a ≤ 1` and `0 ≤ b < a^2`. -/
theorem johnson_family_card_le {α : Type*} [DecidableEq α]
    (L : Finset α) (𝓕 : Finset (Finset α))
    (a b : ℝ) (ha0 : 0 < a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hba : b < a ^ 2)
    (hsub : ∀ S ∈ 𝓕, S ⊆ L)
    (hsize : ∀ S ∈ 𝓕, a * (L.card : ℝ) ≤ (S.card : ℝ))
    (hinter : ∀ S₁ ∈ 𝓕, ∀ S₂ ∈ 𝓕, S₁ ≠ S₂ → ((S₁ ∩ S₂).card : ℝ) ≤ b * (L.card : ℝ)) :
    (𝓕.card : ℝ) ≤ (a - b) / (a ^ 2 - b) := by
  have hdenom : 0 < a ^ 2 - b := by linarith
  have hnum : 0 ≤ a - b := by nlinarith
  by_cases hM0 : 𝓕.card = 0
  · rw [hM0, Nat.cast_zero]
    exact div_nonneg hnum hdenom.le
  by_cases hL0 : L.card = 0
  · have hLempty : L = ∅ := Finset.card_eq_zero.mp hL0
    have hle1 : 𝓕.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro S₁ hS₁ S₂ hS₂
      have h1 : S₁ = ∅ := Finset.subset_empty.mp (hLempty ▸ hsub S₁ hS₁)
      have h2 : S₂ = ∅ := Finset.subset_empty.mp (hLempty ▸ hsub S₂ hS₂)
      exact h1.trans h2.symm
    have h1_le : (1 : ℝ) ≤ (a - b) / (a ^ 2 - b) := by
      rw [le_div_iff₀ hdenom]; nlinarith
    exact le_trans (by exact_mod_cast hle1) h1_le
  have hLpos : (0 : ℝ) < (L.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hL0
  let deg : α → ℕ := fun x => (𝓕.filter fun S => x ∈ S).card
  -- First moment: `∑_{x ∈ L} deg x = ∑_{S ∈ 𝓕} |S|`.
  have hsum1 : ∑ x ∈ L, deg x = ∑ S ∈ 𝓕, S.card := by
    simp only [deg, Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S hS => ?_
    rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (hsub S hS)]
  have hsum1R : (∑ x ∈ L, (deg x : ℝ)) = ∑ S ∈ 𝓕, (S.card : ℝ) := by
    exact_mod_cast hsum1
  -- Second moment: `∑_{x ∈ L} deg x * (deg x - 1) = ∑_{S₁ ∈ 𝓕} ∑_{S₂ ∈ 𝓕.erase S₁} |S₁ ∩ S₂|`.
  have hsum2 : ∑ x ∈ L, deg x ^ 2 =
      ∑ S₁ ∈ 𝓕, ∑ S₂ ∈ 𝓕, (S₁ ∩ S₂).card := by
    have hpt : ∀ x ∈ L, deg x ^ 2 = ∑ S₁ ∈ 𝓕, ∑ S₂ ∈ 𝓕, if x ∈ S₁ ∧ x ∈ S₂ then 1 else 0 := by
      intro x _
      simp only [deg, sq, Finset.card_filter, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun S₁ _ => Finset.sum_congr rfl fun S₂ _ => ?_
      by_cases h1 : x ∈ S₁ <;> by_cases h2 : x ∈ S₂ <;> simp [h1, h2]
    rw [Finset.sum_congr rfl hpt, Finset.sum_comm]
    refine Finset.sum_congr rfl fun S₁ hS₁ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S₂ _ => ?_
    rw [← Finset.card_filter]
    have hfeq : L.filter (fun x => x ∈ S₁ ∧ x ∈ S₂) = S₁ ∩ S₂ := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_inter]
      exact ⟨fun h => h.2, fun h => ⟨hsub S₁ hS₁ h.1, h⟩⟩
    rw [hfeq]
  have hsum2_le : (∑ x ∈ L, ((deg x : ℝ) ^ 2)) ≤
      (∑ S ∈ 𝓕, (S.card : ℝ)) + (𝓕.card : ℝ) * ((𝓕.card : ℝ) - 1) * b * (L.card : ℝ) := by
    have hcast2 : (∑ x ∈ L, ((deg x : ℝ) ^ 2)) =
        ∑ S₁ ∈ 𝓕, ∑ S₂ ∈ 𝓕, ((S₁ ∩ S₂).card : ℝ) := by
      exact_mod_cast hsum2
    rw [hcast2]
    have hsplit : ∀ S₁ ∈ 𝓕, ∑ S₂ ∈ 𝓕, ((S₁ ∩ S₂).card : ℝ) =
        (S₁.card : ℝ) + ∑ S₂ ∈ 𝓕.erase S₁, ((S₁ ∩ S₂).card : ℝ) := by
      intro S₁ hS₁
      rw [← Finset.add_sum_erase _ _ hS₁, Finset.inter_self]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    refine add_le_add le_rfl ?_
    calc ∑ S₁ ∈ 𝓕, ∑ S₂ ∈ 𝓕.erase S₁, ((S₁ ∩ S₂).card : ℝ)
        ≤ ∑ S₁ ∈ 𝓕, ∑ _S₂ ∈ 𝓕.erase S₁, b * (L.card : ℝ) := by
          refine Finset.sum_le_sum fun S₁ hS₁ => Finset.sum_le_sum fun S₂ hS₂ => ?_
          exact hinter S₁ hS₁ S₂ (Finset.mem_of_mem_erase hS₂) (Finset.ne_of_mem_erase hS₂).symm
      _ = ∑ S₁ ∈ 𝓕, ((𝓕.erase S₁).card : ℝ) * (b * (L.card : ℝ)) := by
          refine Finset.sum_congr rfl fun S₁ _ => by rw [Finset.sum_const, nsmul_eq_mul]
      _ = ∑ _S₁ ∈ 𝓕, ((𝓕.card : ℝ) - 1) * (b * (L.card : ℝ)) := by
          refine Finset.sum_congr rfl fun S₁ hS₁ => ?_
          have h1 : 1 ≤ 𝓕.card := Nat.pos_of_ne_zero hM0
          rw [Finset.card_erase_of_mem hS₁, Nat.cast_sub h1, Nat.cast_one]
      _ = (𝓕.card : ℝ) * ((𝓕.card : ℝ) - 1) * b * (L.card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
  -- Cauchy–Schwarz: `(∑_{x ∈ L} deg x)^2 ≤ |L| * ∑_{x ∈ L} deg x ^ 2`.
  have hcs : (∑ x ∈ L, (deg x : ℝ)) ^ 2 ≤ (L.card : ℝ) * ∑ x ∈ L, (deg x : ℝ) ^ 2 := by
    have hnn : (0 : ℝ) ≤ ∑ x ∈ L, ∑ y ∈ L, ((deg x : ℝ) - (deg y : ℝ)) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hexp : ∑ x ∈ L, ∑ y ∈ L, ((deg x : ℝ) - (deg y : ℝ)) ^ 2 =
        2 * ((L.card : ℝ) * ∑ x ∈ L, (deg x : ℝ) ^ 2 - (∑ x ∈ L, (deg x : ℝ)) ^ 2) := by
      have hterm : ∀ x ∈ L, ∑ y ∈ L, ((deg x : ℝ) - (deg y : ℝ)) ^ 2 =
          (L.card : ℝ) * (deg x : ℝ) ^ 2 - 2 * (deg x : ℝ) * ∑ y ∈ L, (deg y : ℝ) +
          ∑ y ∈ L, (deg y : ℝ) ^ 2 := by
        intro x _
        have h1 : ∀ y ∈ L, ((deg x : ℝ) - (deg y : ℝ)) ^ 2 =
            (deg x : ℝ) ^ 2 - 2 * (deg x : ℝ) * (deg y : ℝ) + (deg y : ℝ) ^ 2 := fun y _ => by ring
        rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul]
      have : ∑ x ∈ L, 2 * (deg x : ℝ) = 2 * ∑ x ∈ L, (deg x : ℝ) := (Finset.mul_sum _ _ _).symm
      rw [this]; ring
    linarith
  set M : ℝ := (𝓕.card : ℝ)
  set n : ℝ := (L.card : ℝ)
  have hMpos : 0 < M := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hM0)
  set T : ℝ := ∑ S ∈ 𝓕, (S.card : ℝ)
  have hT_ge : M * (a * n) ≤ T := by
    calc M * (a * n) = ∑ _S ∈ 𝓕, a * n := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ S ∈ 𝓕, (S.card : ℝ) := Finset.sum_le_sum fun S hS => hsize S hS
  have hcs' : T ^ 2 ≤ n * (T + M * (M - 1) * b * n) := by
    have h1 : T ^ 2 ≤ n * ∑ x ∈ L, (deg x : ℝ) ^ 2 := by rw [← hsum1R]; exact hcs
    have h2 : n * ∑ x ∈ L, (deg x : ℝ) ^ 2 ≤ n * (T + M * (M - 1) * b * n) :=
      mul_le_mul_of_nonneg_left hsum2_le hLpos.le
    exact h1.trans h2
  rw [le_div_iff₀ hdenom]
  by_cases hM1 : M ≤ 1
  · nlinarith
  · set s : ℝ := T / (M * n)
    have hs_ge : a ≤ s := by
      rw [le_div_iff₀ (mul_pos hMpos hLpos)]
      nlinarith
    have hs_le1 : s ≤ 1 := by
      rw [div_le_one (mul_pos hMpos hLpos)]
      calc T = ∑ S ∈ 𝓕, (S.card : ℝ) := rfl
        _ ≤ ∑ _S ∈ 𝓕, n := Finset.sum_le_sum fun S hS =>
            Nat.cast_le.mpr (Finset.card_le_card (hsub S hS))
        _ = M * n := by rw [Finset.sum_const, nsmul_eq_mul]
    have hT_eq : T = s * (M * n) := (div_mul_cancel₀ T (mul_pos hMpos hLpos).ne').symm
    have hineq_s : M * (s ^ 2 - b) ≤ s - b := by
      have hsub : (s * (M * n)) ^ 2 ≤ n * (s * (M * n) + M * (M - 1) * b * n) := by
        rw [← hT_eq]; exact hcs'
      have hfactor : M * n ^ 2 * (M * (s ^ 2 - b) - (s - b)) ≤ 0 := by nlinarith
      have hpos : 0 < M * n ^ 2 := mul_pos hMpos (sq_pos_of_pos hLpos)
      have hnonpos : M * (s ^ 2 - b) - (s - b) ≤ 0 :=
        nonpos_of_mul_nonpos_right hfactor hpos
      linarith
    have hs_denom : 0 < s ^ 2 - b := by nlinarith
    have hmono : (s - b) * (a ^ 2 - b) ≤ (a - b) * (s ^ 2 - b) := by
      have hident : (a - b) * (s ^ 2 - b) - (s - b) * (a ^ 2 - b) =
          (s - a) * (a * s - b * (s + a - 1)) := by ring
      have hnonneg : 0 ≤ a * s - b * (s + a - 1) := by
        by_cases h1 : s + a - 1 ≤ 0
        · have : b * (s + a - 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hb0 h1
          nlinarith
        · have hle : s + a - 1 ≤ s := by linarith
          have hba_le : b ≤ a := by nlinarith
          have : b * (s + a - 1) ≤ a * s := by nlinarith
          linarith
      have hprod : 0 ≤ (s - a) * (a * s - b * (s + a - 1)) :=
        mul_nonneg (by linarith) hnonneg
      linarith
    have hM_mul : M * (a ^ 2 - b) * (s ^ 2 - b) ≤ (a - b) * (s ^ 2 - b) := by
      have h1 : M * (s ^ 2 - b) * (a ^ 2 - b) ≤ (s - b) * (a ^ 2 - b) :=
        mul_le_mul_of_nonneg_right hineq_s hdenom.le
      linarith
    exact le_of_mul_le_mul_right hM_mul hs_denom

/-- An exceptional triple `(α, β, P)` with `deg P ≤ d`, `|S_{α,β}(P)| ≥ A`, and no
admissible polynomial witnesses `(p, q)` with agreement loss `≤ 1`. -/
def IsExceptionalTriple [DecidableEq F] (L : Finset F) (d A : ℕ) (f g : F → F)
    (α β : F) (P : Polynomial F) : Prop :=
  P.natDegree ≤ d ∧
  A ≤ (L.filter fun z => f z + (α + β * z) * g z = P.eval z).card ∧
  ¬ ∃ p q : Polynomial F,
      p.natDegree ≤ d ∧ (X * q).natDegree ≤ d ∧
      P = p + (C α + C β * X) * q ∧
      ((L.filter fun z => f z + (α + β * z) * g z = P.eval z).filter fun x =>
        p.eval x ≠ f x ∨ q.eval x ≠ g x).card ≤ 1

/-- Reduced evaluation agreement of a rational function `r ∈ F(X)` with `v : F` at `z : F`. -/
def ratEvalEq (r : RatFunc F) (z v : F) : Prop :=
  r.denom.eval z ≠ 0 ∧ r.num.eval z = v * r.denom.eval z

/-- A rational pair `(F_rat, G_rat) ∈ F(X) × F(X)` explains the persistence of `(α, β, P)`
at threshold `B` and degree bound `d`. -/
def RationalExplains [DecidableEq F] (L : Finset F) (d B : ℕ) (f g : F → F)
    (α β : F) (P : Polynomial F) (F_rat G_rat : RatFunc F) : Prop :=
  (∃ H L0 : Polynomial F, L0 ≠ 0 ∧ L0.natDegree ≤ 1 ∧ H.natDegree ≤ d ∧
    G_rat = algebraMap (Polynomial F) (RatFunc F) H / algebraMap (Polynomial F) (RatFunc F) L0) ∧
  algebraMap (Polynomial F) (RatFunc F) P =
    F_rat + algebraMap (Polynomial F) (RatFunc F) (C α + C β * X) * G_rat ∧
  ∃ I : Finset F, I ⊆ L ∧ B ≤ I.card ∧
    ∀ z ∈ I, ratEvalEq F_rat z (f z) ∧ ratEvalEq G_rat z (g z)

/-- A triple `(α, β, P)` is persistent at threshold `B` if some rational pair explains it. -/
def IsPersistentTriple [DecidableEq F] (L : Finset F) (d B : ℕ) (f g : F → F)
    (α β : F) (P : Polynomial F) : Prop :=
  ∃ F_rat G_rat : RatFunc F, RationalExplains L d B f g α β P F_rat G_rat

/-- Helper: if `r = algebraMap H / algebraMap L0` with `L0 ≠ 0`, `L0.eval z ≠ 0`, and
`H.eval z = v * L0.eval z`, then `ratEvalEq r z v`. -/
lemma ratEvalEq_of_div {H L0 : Polynomial F} {r : RatFunc F} {z v : F}
    (hL0 : L0 ≠ 0)
    (hr : r = algebraMap (Polynomial F) (RatFunc F) H / algebraMap (Polynomial F) (RatFunc F) L0)
    (hzL0 : L0.eval z ≠ 0) (heval : H.eval z = v * L0.eval z) :
    ratEvalEq r z v := by
  have hdvd : r.denom ∣ L0 := (RatFunc.denom_dvd hL0).mpr ⟨H, hr⟩
  have hden_ne : r.denom.eval z ≠ 0 := by
    rcases hdvd with ⟨q, hq⟩
    intro h0
    apply hzL0
    rw [hq, eval_mul, h0, zero_mul]
  have hcross : r.num * L0 = r.denom * H := by
    have h1 : algebraMap (Polynomial F) (RatFunc F) r.num /
        algebraMap (Polynomial F) (RatFunc F) r.denom =
        algebraMap (Polynomial F) (RatFunc F) H /
        algebraMap (Polynomial F) (RatFunc F) L0 := by
      rw [RatFunc.num_div_denom, hr]
    have hden_alg : algebraMap (Polynomial F) (RatFunc F) r.denom ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial F) (RatFunc F))).mpr
        (RatFunc.denom_ne_zero r)
    have hL0_alg : algebraMap (Polynomial F) (RatFunc F) L0 ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial F) (RatFunc F))).mpr hL0
    have hmul : algebraMap (Polynomial F) (RatFunc F) (r.num * L0) =
        algebraMap (Polynomial F) (RatFunc F) (r.denom * H) := by
      rw [map_mul, map_mul]
      have hEq := (div_eq_div_iff hden_alg hL0_alg).mp h1
      rw [mul_comm (algebraMap (Polynomial F) (RatFunc F) r.denom)]
      exact hEq
    exact IsFractionRing.injective (Polynomial F) (RatFunc F) hmul
  have hev := congrArg (fun p : Polynomial F => p.eval z) hcross
  simp only [eval_mul] at hev
  rw [heval] at hev
  have hnum : r.num.eval z = v * r.denom.eval z := by
    apply mul_right_cancel₀ hzL0
    linear_combination hev
  exact ⟨hden_ne, hnum⟩

/-- Paper Lemma 4.4: For any fixed rational pair `(F_rat, G_rat) ∈ F(X) × F(X)`, the number of
pairs `(α, β) ∈ F × F` for which `P := F_rat + (α + β*X) * G_rat` is a polynomial and
`(α, β, P)` is exceptional is at most `max (Fintype.card F) (L.card.choose 2)`. -/
theorem card_exceptional_of_fixed_rational [Fintype F] [DecidableEq F]
    (L : Finset F) (d A : ℕ) (f g : F → F) (F_rat G_rat : RatFunc F) :
    (by classical exact (Finset.univ.filter fun c : F × F =>
      ∃ P : Polynomial F,
        algebraMap (Polynomial F) (RatFunc F) P =
          F_rat + algebraMap (Polynomial F) (RatFunc F) (C c.1 + C c.2 * X) * G_rat ∧
        IsExceptionalTriple L d A f g c.1 c.2 P).card) ≤
      max (Fintype.card F) (L.card.choose 2) := by
  classical
  set S := Finset.univ.filter fun c : F × F =>
    ∃ P : Polynomial F,
      algebraMap (Polynomial F) (RatFunc F) P =
        F_rat + algebraMap (Polynomial F) (RatFunc F) (C c.1 + C c.2 * X) * G_rat ∧
      IsExceptionalTriple L d A f g c.1 c.2 P
  by_cases hpoly : ∃ p q : Polynomial F, p.natDegree ≤ d ∧ (X * q).natDegree ≤ d ∧
      F_rat = algebraMap (Polynomial F) (RatFunc F) p ∧
      G_rat = algebraMap (Polynomial F) (RatFunc F) q
  · -- Case 1: polynomial witnesses `(p, q)` of bounded degrees exist -> bound by `L.card.choose 2`.
    rcases hpoly with ⟨p, q, hp_deg, hXq_deg, rfl, rfl⟩
    refine le_trans ?_ (le_max_right _ _)
    let I' : Finset F := L.filter fun z => p.eval z = f z ∧ q.eval z = g z
    have hexists_pair : ∀ c ∈ S, ∃ s : Finset F, s ∈ L.powersetCard 2 ∧
        ∀ z ∈ s, f z + (c.1 + c.2 * z) * g z = (p + (C c.1 + C c.2 * X) * q).eval z ∧
          z ∉ I' := by
      intro c hc
      rcases (Finset.mem_filter.mp hc).2 with ⟨P, hP_eq, hP_deg, hP_agree, hnot_wit⟩
      have hP_poly : P = p + (C c.1 + C c.2 * X) * q := by
        apply IsFractionRing.injective (Polynomial F) (RatFunc F)
        simpa [map_add, map_mul] using hP_eq
      subst hP_poly
      set Acc := (L.filter fun z => f z + (c.1 + c.2 * z) * g z =
          (p + (C c.1 + C c.2 * X) * q).eval z).filter fun x =>
        p.eval x ≠ f x ∨ q.eval x ≠ g x
      have hAcc_ge2 : 2 ≤ Acc.card := by
        by_contra hlt
        apply hnot_wit
        refine ⟨p, q, hp_deg, hXq_deg, rfl, ?_⟩
        change Acc.card ≤ 1
        omega
      obtain ⟨s, hs_sub, hs_card⟩ := Finset.exists_subset_card_eq hAcc_ge2
      refine ⟨s, Finset.mem_powersetCard.mpr ⟨?_, hs_card⟩, ?_⟩
      · intro z hz
        exact (Finset.mem_filter.mp (Finset.mem_filter.mp (hs_sub hz)).1).1
      · intro z hz
        have hz' := Finset.mem_filter.mp (hs_sub hz)
        have hz1 := Finset.mem_filter.mp hz'.1
        refine ⟨hz1.2, ?_⟩
        intro hzI
        have hzI' := (Finset.mem_filter.mp hzI).2
        rcases hz'.2 with hpne | hqne
        · exact hpne hzI'.1
        · exact hqne hzI'.2
    let pickPair : {c // c ∈ S} → Finset F := fun c => (hexists_pair c.1 c.2).choose
    have hpick_mem : ∀ c : {c // c ∈ S}, pickPair c ∈ L.powersetCard 2 :=
      fun c => (hexists_pair c.1 c.2).choose_spec.1
    have hpick_inj : Function.Injective pickPair := by
      intro ⟨c1, hc1⟩ ⟨c2, hc2⟩ hEq
      have hsp1 := (hexists_pair c1 hc1).choose_spec
      have hsp2 := (hexists_pair c2 hc2).choose_spec
      have hcard2 : (pickPair ⟨c1, hc1⟩).card = 2 := (Finset.mem_powersetCard.mp hsp1.1).2
      obtain ⟨z1, z2, hzne, hs_eq⟩ := Finset.card_eq_two.mp hcard2
      have hlin : ∀ z ∈ pickPair ⟨c1, hc1⟩, (c1.1 - c2.1) + (c1.2 - c2.2) * z = 0 := by
        intro z hz
        have hz1 := hsp1.2 z hz
        have hz2_mem : z ∈ pickPair ⟨c2, hc2⟩ := by rw [← hEq]; exact hz
        have hz2 := hsp2.2 z hz2_mem
        have heq1 : (f z - p.eval z) + (c1.1 + c1.2 * z) * (g z - q.eval z) = 0 := by
          have := hz1.1
          simp only [eval_add, eval_mul, eval_C, eval_X] at this
          linear_combination this
        have heq2 : (f z - p.eval z) + (c2.1 + c2.2 * z) * (g z - q.eval z) = 0 := by
          have := hz2.1
          simp only [eval_add, eval_mul, eval_C, eval_X] at this
          linear_combination this
        have hg_ne : g z - q.eval z ≠ 0 := by
          intro h0
          have hgq : q.eval z = g z := (sub_eq_zero.mp h0).symm
          have hfp : p.eval z = f z := by
            rw [h0, mul_zero, add_zero] at heq1
            exact (sub_eq_zero.mp heq1).symm
          have hzL : z ∈ L := (Finset.mem_powersetCard.mp hsp1.1).1 hz
          exact hz1.2 (Finset.mem_filter.mpr ⟨hzL, hfp, hgq⟩)
        apply mul_right_cancel₀ hg_ne
        rw [zero_mul]
        linear_combination heq1 - heq2
      have h1 := hlin z1 (by rw [hs_eq]; simp)
      have h2 := hlin z2 (by rw [hs_eq]; simp)
      have hβ : c1.2 = c2.2 := by
        have hmul : (c1.2 - c2.2) * (z1 - z2) = 0 := by linear_combination h1 - h2
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hzne))
      have hα : c1.1 = c2.1 := by
        rw [hβ, sub_self, zero_mul, add_zero] at h1
        exact sub_eq_zero.mp h1
      exact Subtype.ext (Prod.ext hα hβ)
    have hcard_le : Fintype.card {c // c ∈ S} ≤ (L.powersetCard 2).card := by
      have himg : (Finset.univ.image pickPair) ⊆ L.powersetCard 2 := by
        intro s hs
        rcases Finset.mem_image.mp hs with ⟨c, _, rfl⟩
        exact hpick_mem c
      calc Fintype.card {c // c ∈ S}
          = (Finset.univ.image pickPair).card := by
              rw [Finset.card_image_of_injective _ hpick_inj, Finset.card_univ]
        _ ≤ (L.powersetCard 2).card := Finset.card_le_card himg
    rw [Fintype.card_coe, Finset.card_powersetCard] at hcard_le
    exact hcard_le
  · -- Case 2: not bounded-degree polynomials -> `S` lies in a proper affine subspace of `F × F`.
    refine le_trans ?_ (le_max_left _ _)
    by_cases hSempty : S = ∅
    · change S.card ≤ Fintype.card F
      rw [hSempty, Finset.card_empty]
      exact Nat.zero_le _
    obtain ⟨c0, hc0⟩ := Finset.nonempty_iff_ne_empty.mpr hSempty
    rcases (Finset.mem_filter.mp hc0).2 with ⟨P0, hP0_eq, hP0_deg, _, _⟩
    let W : Submodule F (F × F) :=
      { carrier := {w | ∃ Q : Polynomial F, Q.natDegree ≤ d ∧
          algebraMap (Polynomial F) (RatFunc F) Q =
            algebraMap (Polynomial F) (RatFunc F) (C w.1 + C w.2 * X) * G_rat}
        add_mem' := by
          rintro w1 w2 ⟨Q1, hQ1, h1⟩ ⟨Q2, hQ2, h2⟩
          refine ⟨Q1 + Q2, (natDegree_add_le Q1 Q2).trans (max_le hQ1 hQ2), ?_⟩
          rw [map_add, h1, h2, ← add_mul, ← map_add]
          congr 2
          simp only [Prod.fst_add, Prod.snd_add, map_add]; ring
        zero_mem' := ⟨0, by simp, by simp⟩
        smul_mem' := by
          rintro a w ⟨Q, hQ, h1⟩
          refine ⟨C a * Q, (natDegree_C_mul_le a Q).trans hQ, ?_⟩
          rw [map_mul, h1, ← mul_assoc, ← map_mul]
          congr 2
          simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, map_mul]; ring }
    have hW_ne_top : W ≠ ⊤ := by
      intro htop
      have h10 : ((1 : F), (0 : F)) ∈ W := by rw [htop]; trivial
      have h01 : ((0 : F), (1 : F)) ∈ W := by rw [htop]; trivial
      rcases h10 with ⟨q, hq_deg, hq_eq⟩
      rcases h01 with ⟨q', hq'_deg, hq'_eq⟩
      simp only [map_one, map_zero, zero_mul, add_zero, one_mul] at hq_eq
      simp only [map_zero, map_one, one_mul, zero_add] at hq'_eq
      have hXq_eq : X * q = q' := by
        apply IsFractionRing.injective (Polynomial F) (RatFunc F)
        rw [map_mul, hq_eq, ← hq'_eq]
      have hXq_deg : (X * q).natDegree ≤ d := by rw [hXq_eq]; exact hq'_deg
      let p : Polynomial F := P0 - (C c0.1 + C c0.2 * X) * q
      have hp_deg : p.natDegree ≤ d := by
        have hmul_eq : (C c0.1 + C c0.2 * X) * q = C c0.1 * q + C c0.2 * (X * q) := by ring
        refine (natDegree_sub_le P0 _).trans (max_le hP0_deg ?_)
        rw [hmul_eq]
        exact (natDegree_add_le _ _).trans
          (max_le ((natDegree_C_mul_le _ _).trans hq_deg)
            ((natDegree_C_mul_le _ _).trans hXq_deg))
      have hp_eq : F_rat = algebraMap (Polynomial F) (RatFunc F) p := by
        simp only [p, map_sub, map_mul, hP0_eq, hq_eq]
        ring
      exact hpoly ⟨p, q, hp_deg, hXq_deg, hp_eq, hq_eq.symm⟩
    have hW_finrank : Module.finrank F W ≤ 1 := by
      have hlt : Module.finrank F W < Module.finrank F (F × F) :=
        Submodule.finrank_lt hW_ne_top
      have h2 : Module.finrank F (F × F) = 2 := by
        rw [Module.finrank_prod, Module.finrank_self]
      omega
    have hW_card : Fintype.card W ≤ Fintype.card F := by
      have hcard := Module.card_eq_pow_finrank (K := F) (V := W)
      rw [hcard]
      have hq1 : 1 ≤ Fintype.card F := Fintype.card_pos
      calc Fintype.card F ^ Module.finrank F W
          ≤ Fintype.card F ^ 1 := Nat.pow_le_pow_right hq1 hW_finrank
        _ = Fintype.card F := pow_one _
    have htrans_mem : ∀ c ∈ S, c - c0 ∈ W := by
      intro c hc
      rcases (Finset.mem_filter.mp hc).2 with ⟨P, hP_eq, hP_deg, _, _⟩
      refine ⟨P - P0, (natDegree_sub_le P P0).trans (max_le hP_deg hP0_deg), ?_⟩
      rw [map_sub, hP_eq, hP0_eq]
      have hrew : C (c - c0).1 + C (c - c0).2 * X =
          (C c.1 + C c.2 * X) - (C c0.1 + C c0.2 * X) := by
        simp only [Prod.fst_sub, Prod.snd_sub, map_sub]; ring
      rw [hrew, map_sub]; ring
    let f_tr : {c // c ∈ S} → W := fun c => ⟨c.1 - c0, htrans_mem c.1 c.2⟩
    have hf_tr_inj : Function.Injective f_tr := by
      intro c1 c2 h
      have hsub : c1.1 - c0 = c2.1 - c0 := congrArg Subtype.val h
      exact Subtype.ext (sub_left_inj.mp hsub)
    have hcard_le : Fintype.card {c // c ∈ S} ≤ Fintype.card W :=
      Fintype.card_le_of_injective f_tr hf_tr_inj
    rw [Fintype.card_coe] at hcard_le
    exact hcard_le.trans hW_card

/-- Paper Lemma 4.5: Bounding the number of persistent exceptional pairs `P`:
`|P| ≤ ℓ * max(q, L.card.choose 2)`, where `ℓ = n * (B - d - 1) / (B^2 - n * (d + 1))`. -/
theorem card_persistent_exceptional_le [Fintype F] [DecidableEq F]
    (L : Finset F) (d A B : ℕ) (f g : F → F)
    (hL_pos : 0 < L.card)
    (hB_le : B ≤ L.card)
    (hB_sq : (L.card : ℝ) * ((d : ℝ) + 1) < (B : ℝ) ^ 2) :
    ((by classical exact (Finset.univ.filter fun c : F × F =>
        ∃ P : Polynomial F,
          IsExceptionalTriple L d A f g c.1 c.2 P ∧
          IsPersistentTriple L d B f g c.1 c.2 P).card : ℕ) : ℝ) ≤
      (((L.card : ℝ) * ((B : ℝ) - (d : ℝ) - 1)) /
        ((B : ℝ) ^ 2 - (L.card : ℝ) * ((d : ℝ) + 1))) *
        (max (Fintype.card F) (L.card.choose 2) : ℝ) := by
  classical
  set Pset := Finset.univ.filter fun c : F × F =>
    ∃ P : Polynomial F,
      IsExceptionalTriple L d A f g c.1 c.2 P ∧
      IsPersistentTriple L d B f g c.1 c.2 P
  have hn_pos : (0 : ℝ) < (L.card : ℝ) := by exact_mod_cast hL_pos
  have hB_pos : 0 < B := by
    by_contra h0
    have hB0 : B = 0 := by omega
    rw [hB0, Nat.cast_zero, zero_pow (by norm_num)] at hB_sq
    have : (0 : ℝ) < (L.card : ℝ) * ((d : ℝ) + 1) := by positivity
    linarith
  have hB_gt_d1 : d + 1 < B := by
    have hBn : (B : ℝ) ≤ (L.card : ℝ) := by exact_mod_cast hB_le
    have h1 : (L.card : ℝ) * ((d : ℝ) + 1) < (L.card : ℝ) * (B : ℝ) := by nlinarith
    have h2 : (d : ℝ) + 1 < (B : ℝ) := lt_of_mul_lt_mul_left h1 hn_pos.le
    have h3 : ((d + 1 : ℕ) : ℝ) < (B : ℝ) := by push_cast; exact h2
    exact Nat.cast_lt.mp h3
  have hex_rat : ∀ c : {c // c ∈ Pset}, ∃ rp : RatFunc F × RatFunc F,
      ∃ P : Polynomial F,
        IsExceptionalTriple L d A f g c.1.1 c.1.2 P ∧
        RationalExplains L d B f g c.1.1 c.1.2 P rp.1 rp.2 := by
    intro c
    rcases (Finset.mem_filter.mp c.2).2 with ⟨P, hE, F_rat, G_rat, hR⟩
    exact ⟨(F_rat, G_rat), P, hE, hR⟩
  let ratOf : {c // c ∈ Pset} → RatFunc F × RatFunc F := fun c => (hex_rat c).choose
  let RatPairs : Finset (RatFunc F × RatFunc F) := Finset.univ.image ratOf
  let agreeSet (rp : RatFunc F × RatFunc F) : Finset F :=
    L.filter fun z => ratEvalEq rp.1 z (f z) ∧ ratEvalEq rp.2 z (g z)
  have hinter_le : ∀ rp₁ ∈ RatPairs, ∀ rp₂ ∈ RatPairs, rp₁ ≠ rp₂ →
      (agreeSet rp₁ ∩ agreeSet rp₂).card ≤ d + 1 := by
    intro rp₁ hrp₁ rp₂ hrp₂ hne
    rcases Finset.mem_image.mp hrp₁ with ⟨c₁, _, rfl⟩
    rcases Finset.mem_image.mp hrp₂ with ⟨c₂, _, rfl⟩
    rcases (hex_rat c₁).choose_spec with ⟨P₁, hE₁, ⟨H₁, L₁, hL₁0, hL₁deg, hH₁deg, hG₁eq⟩, hP₁eq, _⟩
    rcases (hex_rat c₂).choose_spec with ⟨P₂, hE₂, ⟨H₂, L₂, hL₂0, hL₂deg, hH₂deg, hG₂eq⟩, hP₂eq, _⟩
    set rp1 := ratOf c₁
    set rp2 := ratOf c₂
    have hHG_eval : ∀ (r : RatFunc F) (H L0 : Polynomial F) (z : F),
        L0 ≠ 0 →
        r = algebraMap (Polynomial F) (RatFunc F) H / algebraMap (Polynomial F) (RatFunc F) L0 →
        ratEvalEq r z (g z) → H.eval z = g z * L0.eval z := by
      intro r H L0 z hL0 hr hrat
      have hcross : r.num * L0 = r.denom * H := by
        have h1 : algebraMap (Polynomial F) (RatFunc F) r.num /
            algebraMap (Polynomial F) (RatFunc F) r.denom =
            algebraMap (Polynomial F) (RatFunc F) H /
            algebraMap (Polynomial F) (RatFunc F) L0 := by rw [RatFunc.num_div_denom, hr]
        have hd_alg : algebraMap (Polynomial F) (RatFunc F) r.denom ≠ 0 :=
          (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (RatFunc.denom_ne_zero r)
        have hL_alg : algebraMap (Polynomial F) (RatFunc F) L0 ≠ 0 :=
          (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hL0
        have hmul : algebraMap (Polynomial F) (RatFunc F) (r.num * L0) =
            algebraMap (Polynomial F) (RatFunc F) (r.denom * H) := by
          rw [map_mul, map_mul]
          have hEq := (div_eq_div_iff hd_alg hL_alg).mp h1
          rw [mul_comm (algebraMap (Polynomial F) (RatFunc F) r.denom)]
          exact hEq
        exact IsFractionRing.injective (Polynomial F) (RatFunc F) hmul
      have hev := congrArg (fun p : Polynomial F => p.eval z) hcross
      simp only [eval_mul] at hev
      rw [hrat.2] at hev
      apply mul_left_cancel₀ hrat.1
      linear_combination hev.symm
    by_cases hGeq : rp1.2 = rp2.2
    · have hFne : rp1.1 ≠ rp2.1 := fun hFeq => hne (Prod.ext hFeq hGeq)
      let poly : Polynomial F :=
        (P₁ - P₂) * L₁ - (C (c₁.1.1 - c₂.1.1) + C (c₁.1.2 - c₂.1.2) * X) * H₁
      have hpoly_ne : poly ≠ 0 := by
        intro h0
        apply hFne
        have hL₁_alg : algebraMap (Polynomial F) (RatFunc F) L₁ ≠ 0 :=
          (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hL₁0
        have halg := congrArg (algebraMap (Polynomial F) (RatFunc F)) h0
        simp only [poly, map_sub, map_mul, map_add, map_zero] at halg
        have hdiff : algebraMap (Polynomial F) (RatFunc F) P₁ -
            algebraMap (Polynomial F) (RatFunc F) P₂ =
            (rp1.1 - rp2.1) +
            algebraMap (Polynomial F) (RatFunc F)
              (C (c₁.1.1 - c₂.1.1) + C (c₁.1.2 - c₂.1.2) * X) * rp1.2 := by
          rw [hP₁eq, hP₂eq, ← hGeq]
          have hlin : C (c₁.1.1 - c₂.1.1) + C (c₁.1.2 - c₂.1.2) * X =
              (C c₁.1.1 + C c₁.1.2 * X) - (C c₂.1.1 + C c₂.1.2 * X) := by
            simp only [map_sub]; ring
          rw [hlin, map_sub]; ring
        have hH₁_eq : algebraMap (Polynomial F) (RatFunc F) H₁ =
            rp1.2 * algebraMap (Polynomial F) (RatFunc F) L₁ := by
          rw [hG₁eq, div_mul_cancel₀ _ hL₁_alg]
        have hprod0 : (rp1.1 - rp2.1) * algebraMap (Polynomial F) (RatFunc F) L₁ = 0 := by
          have hsub : (algebraMap (Polynomial F) (RatFunc F) P₁ -
              algebraMap (Polynomial F) (RatFunc F) P₂) *
              algebraMap (Polynomial F) (RatFunc F) L₁ -
              algebraMap (Polynomial F) (RatFunc F)
                (C (c₁.1.1 - c₂.1.1) + C (c₁.1.2 - c₂.1.2) * X) *
                algebraMap (Polynomial F) (RatFunc F) H₁ = 0 := by
            simpa [map_add, map_mul] using halg
          rw [hdiff, hH₁_eq] at hsub
          linear_combination hsub
        exact sub_eq_zero.mp ((mul_eq_zero.mp hprod0).resolve_right hL₁_alg)
      have hpoly_deg : poly.natDegree ≤ d + 1 := by
        have h1 : ((P₁ - P₂) * L₁).natDegree ≤ d + 1 := by
          refine natDegree_mul_le.trans ?_
          have := (natDegree_sub_le P₁ P₂).trans (max_le hE₁.1 hE₂.1)
          omega
        have h2 : ((C (c₁.1.1 - c₂.1.1) + C (c₁.1.2 - c₂.1.2) * X) * H₁).natDegree ≤ d + 1 := by
          refine natDegree_mul_le.trans ?_
          have hlin : (C (c₁.1.1 - c₂.1.1) + C (c₁.1.2 - c₂.1.2) * X : Polynomial F).natDegree ≤ 1 := by
            refine (natDegree_add_le _ _).trans (max_le (by simp) ?_)
            exact (natDegree_C_mul_le _ _).trans (by simp)
          omega
        exact (natDegree_sub_le _ _).trans (max_le h1 h2)
      have hroot : ∀ z ∈ agreeSet rp1 ∩ agreeSet rp2, poly.eval z = 0 := by
        intro z hz
        have hz1 := (Finset.mem_filter.mp (Finset.mem_inter.mp hz).1).2
        have hz2 := (Finset.mem_filter.mp (Finset.mem_inter.mp hz).2).2
        have hP_eval : ∀ (c : F × F) (P : Polynomial F) (rp : RatFunc F × RatFunc F),
            algebraMap (Polynomial F) (RatFunc F) P =
              rp.1 + algebraMap (Polynomial F) (RatFunc F) (C c.1 + C c.2 * X) * rp.2 →
            ratEvalEq rp.1 z (f z) → ratEvalEq rp.2 z (g z) →
            P.eval z = f z + (c.1 + c.2 * z) * g z := by
          intro c P rp hPeq hFev hGev
          have hd1 : algebraMap (Polynomial F) (RatFunc F) rp.1.denom ≠ 0 :=
            (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (RatFunc.denom_ne_zero rp.1)
          have hd2 : algebraMap (Polynomial F) (RatFunc F) rp.2.denom ≠ 0 :=
            (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (RatFunc.denom_ne_zero rp.2)
          have h1 : rp.1 * algebraMap (Polynomial F) (RatFunc F) rp.1.denom =
              algebraMap (Polynomial F) (RatFunc F) rp.1.num := by
            have hEq := RatFunc.num_div_denom rp.1
            have hmul : algebraMap (Polynomial F) (RatFunc F) rp.1.num /
                algebraMap (Polynomial F) (RatFunc F) rp.1.denom *
                algebraMap (Polynomial F) (RatFunc F) rp.1.denom =
                rp.1 * algebraMap (Polynomial F) (RatFunc F) rp.1.denom :=
              congrArg (· * algebraMap (Polynomial F) (RatFunc F) rp.1.denom) hEq
            rw [div_mul_cancel₀ _ hd1] at hmul
            exact hmul.symm
          have h2 : rp.2 * algebraMap (Polynomial F) (RatFunc F) rp.2.denom =
              algebraMap (Polynomial F) (RatFunc F) rp.2.num := by
            have hEq := RatFunc.num_div_denom rp.2
            have hmul : algebraMap (Polynomial F) (RatFunc F) rp.2.num /
                algebraMap (Polynomial F) (RatFunc F) rp.2.denom *
                algebraMap (Polynomial F) (RatFunc F) rp.2.denom =
                rp.2 * algebraMap (Polynomial F) (RatFunc F) rp.2.denom :=
              congrArg (· * algebraMap (Polynomial F) (RatFunc F) rp.2.denom) hEq
            rw [div_mul_cancel₀ _ hd2] at hmul
            exact hmul.symm
          have hpoly_id : P * rp.1.denom * rp.2.denom =
              rp.1.num * rp.2.denom + (C c.1 + C c.2 * X) * rp.2.num * rp.1.denom := by
            apply IsFractionRing.injective (Polynomial F) (RatFunc F)
            rw [map_mul, map_mul, map_add, map_mul, map_mul, map_mul, hPeq]
            linear_combination algebraMap (Polynomial F) (RatFunc F) rp.2.denom * h1 +
              algebraMap (Polynomial F) (RatFunc F) (C c.1 + C c.2 * X) *
                algebraMap (Polynomial F) (RatFunc F) rp.1.denom * h2
          have hev := congrArg (fun p : Polynomial F => p.eval z) hpoly_id
          simp only [eval_mul, eval_add, eval_C, eval_X, hFev.2, hGev.2] at hev
          apply mul_right_cancel₀ (mul_ne_zero hFev.1 hGev.1)
          linear_combination hev
        have hP1z := hP_eval c₁.1 P₁ rp1 hP₁eq hz1.1 hz1.2
        have hP2z := hP_eval c₂.1 P₂ rp2 hP₂eq hz2.1 hz2.2
        have hH1z := hHG_eval rp1.2 H₁ L₁ z hL₁0 hG₁eq hz1.2
        simp only [poly, eval_sub, eval_mul, eval_add, eval_C, eval_X, hP1z, hP2z, hH1z]
        ring
      refine (Finset.card_le_card ?_).trans
        ((Multiset.toFinset_card_le _).trans ((card_roots' poly).trans hpoly_deg))
      intro z hz
      rw [Multiset.mem_toFinset, mem_roots hpoly_ne, IsRoot.def]
      exact hroot z hz
    · let poly : Polynomial F := H₁ * L₂ - H₂ * L₁
      have hpoly_ne : poly ≠ 0 := by
        intro h0
        apply hGeq
        have hL₁_alg : algebraMap (Polynomial F) (RatFunc F) L₁ ≠ 0 :=
          (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hL₁0
        have hL₂_alg : algebraMap (Polynomial F) (RatFunc F) L₂ ≠ 0 :=
          (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hL₂0
        rw [hG₁eq, hG₂eq, div_eq_div_iff hL₁_alg hL₂_alg]
        have h1 : H₁ * L₂ = H₂ * L₁ := sub_eq_zero.mp h0
        simpa [map_mul] using congrArg (algebraMap (Polynomial F) (RatFunc F)) h1
      have hpoly_deg : poly.natDegree ≤ d + 1 := by
        have h1 : (H₁ * L₂).natDegree ≤ d + 1 := natDegree_mul_le.trans (by omega)
        have h2 : (H₂ * L₁).natDegree ≤ d + 1 := natDegree_mul_le.trans (by omega)
        exact (natDegree_sub_le _ _).trans (max_le h1 h2)
      refine (Finset.card_le_card ?_).trans
        ((Multiset.toFinset_card_le _).trans ((card_roots' poly).trans hpoly_deg))
      intro z hz
      have hz1 := (Finset.mem_filter.mp (Finset.mem_inter.mp hz).1).2
      have hz2 := (Finset.mem_filter.mp (Finset.mem_inter.mp hz).2).2
      have hH1z := hHG_eval rp1.2 H₁ L₁ z hL₁0 hG₁eq hz1.2
      have hH2z := hHG_eval rp2.2 H₂ L₂ z hL₂0 hG₂eq hz2.2
      rw [Multiset.mem_toFinset, mem_roots hpoly_ne, IsRoot.def]
      simp only [poly, eval_sub, eval_mul, hH1z, hH2z]
      ring
  have hagree_ge : ∀ rp ∈ RatPairs, B ≤ (agreeSet rp).card := by
    intro rp hrp
    rcases Finset.mem_image.mp hrp with ⟨c, _, rfl⟩
    rcases (hex_rat c).choose_spec with ⟨_, _, _, _, I, hIL, hBI, hIagree⟩
    refine hBI.trans (Finset.card_le_card fun z hz => ?_)
    exact Finset.mem_filter.mpr ⟨hIL hz, hIagree z hz⟩
  have hagree_inj : Set.InjOn agreeSet RatPairs := by
    intro rp₁ hrp₁ rp₂ hrp₂ hEq
    by_contra hne
    have h1 := hinter_le rp₁ hrp₁ rp₂ hrp₂ hne
    rw [hEq, Finset.inter_self] at h1
    have h2 := hagree_ge rp₂ hrp₂
    omega
  let 𝓕 : Finset (Finset F) := RatPairs.image agreeSet
  have h𝓕_card : (𝓕.card : ℝ) ≤
      ((L.card : ℝ) * ((B : ℝ) - (d : ℝ) - 1)) / ((B : ℝ) ^ 2 - (L.card : ℝ) * ((d : ℝ) + 1)) := by
    set a : ℝ := (B : ℝ) / (L.card : ℝ)
    set b : ℝ := ((d : ℝ) + 1) / (L.card : ℝ)
    have ha0 : 0 < a := div_pos (by exact_mod_cast hB_pos) hn_pos
    have ha1 : a ≤ 1 := (div_le_one hn_pos).mpr (by exact_mod_cast hB_le)
    have hb0 : 0 ≤ b := by positivity
    have hba : b < a ^ 2 := by
      rw [show a ^ 2 = (B : ℝ) ^ 2 / (L.card : ℝ) ^ 2 by simp [a, div_pow]]
      rw [div_lt_div_iff₀ hn_pos (sq_pos_of_pos hn_pos)]
      nlinarith
    have hjb := johnson_family_card_le L 𝓕 a b ha0 ha1 hb0 hba
      (by
        intro S hS
        rcases Finset.mem_image.mp hS with ⟨rp, _, rfl⟩
        exact Finset.filter_subset _ _)
      (by
        intro S hS
        rcases Finset.mem_image.mp hS with ⟨rp, hrp, rfl⟩
        have : a * (L.card : ℝ) = (B : ℝ) := div_mul_cancel₀ _ hn_pos.ne'
        rw [this]
        exact_mod_cast hagree_ge rp hrp)
      (by
        intro S₁ hS₁ S₂ hS₂ hne
        rcases Finset.mem_image.mp hS₁ with ⟨rp₁, hrp₁, rfl⟩
        rcases Finset.mem_image.mp hS₂ with ⟨rp₂, hrp₂, rfl⟩
        have hrp_ne : rp₁ ≠ rp₂ := fun h => hne (congrArg agreeSet h)
        have : b * (L.card : ℝ) = (d : ℝ) + 1 := div_mul_cancel₀ _ hn_pos.ne'
        rw [this]
        exact_mod_cast hinter_le rp₁ hrp₁ rp₂ hrp₂ hrp_ne)
    have hrew : (a - b) / (a ^ 2 - b) =
        ((L.card : ℝ) * ((B : ℝ) - (d : ℝ) - 1)) /
          ((B : ℝ) ^ 2 - (L.card : ℝ) * ((d : ℝ) + 1)) := by
      simp only [a, b]
      field_simp [hn_pos.ne']
      ring
    rw [← hrew]
    exact hjb
  have hRat_card : (RatPairs.card : ℝ) ≤
      ((L.card : ℝ) * ((B : ℝ) - (d : ℝ) - 1)) / ((B : ℝ) ^ 2 - (L.card : ℝ) * ((d : ℝ) + 1)) := by
    have hEq : 𝓕.card = RatPairs.card := Finset.card_image_of_injOn hagree_inj
    rw [← hEq]; exact h𝓕_card
  have hcover : Pset ⊆ RatPairs.biUnion fun rp =>
      Finset.univ.filter fun c : F × F =>
        ∃ P : Polynomial F,
          algebraMap (Polynomial F) (RatFunc F) P =
            rp.1 + algebraMap (Polynomial F) (RatFunc F) (C c.1 + C c.2 * X) * rp.2 ∧
          IsExceptionalTriple L d A f g c.1 c.2 P := by
    intro c hc
    rw [Finset.mem_biUnion]
    refine ⟨ratOf ⟨c, hc⟩, Finset.mem_image.mpr ⟨⟨c, hc⟩, Finset.mem_univ _, rfl⟩, ?_⟩
    rw [Finset.mem_filter]
    rcases (hex_rat ⟨c, hc⟩).choose_spec with ⟨P, hE, _, hPeq, _⟩
    exact ⟨Finset.mem_univ _, P, hPeq, hE⟩
  have hPset_card : Pset.card ≤ RatPairs.card * max (Fintype.card F) (L.card.choose 2) := by
    calc Pset.card
        ≤ (RatPairs.biUnion fun rp => Finset.univ.filter fun c : F × F =>
            ∃ P : Polynomial F,
              algebraMap (Polynomial F) (RatFunc F) P =
                rp.1 + algebraMap (Polynomial F) (RatFunc F) (C c.1 + C c.2 * X) * rp.2 ∧
              IsExceptionalTriple L d A f g c.1 c.2 P).card := Finset.card_le_card hcover
      _ ≤ ∑ rp ∈ RatPairs, (Finset.univ.filter fun c : F × F =>
            ∃ P : Polynomial F,
              algebraMap (Polynomial F) (RatFunc F) P =
                rp.1 + algebraMap (Polynomial F) (RatFunc F) (C c.1 + C c.2 * X) * rp.2 ∧
              IsExceptionalTriple L d A f g c.1 c.2 P).card := Finset.card_biUnion_le
      _ ≤ ∑ _rp ∈ RatPairs, max (Fintype.card F) (L.card.choose 2) :=
            Finset.sum_le_sum fun rp _ => by
              simpa using card_exceptional_of_fixed_rational L d A f g rp.1 rp.2
      _ = RatPairs.card * max (Fintype.card F) (L.card.choose 2) := by
            rw [Finset.sum_const, smul_eq_mul]
  have hcast : (Pset.card : ℝ) ≤ (RatPairs.card : ℝ) * (max (Fintype.card F) (L.card.choose 2) : ℝ) := by
    exact_mod_cast hPset_card
  exact hcast.trans (mul_le_mul_of_nonneg_right hRat_card (by positivity))

end AffinePersistent

end RsProximity
