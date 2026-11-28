import RsProximity.BCIKS.UniqueDecodingCA

-- ============================================================================
-- Guruswami–Sudan trivariate interpolation over F[Z] (BCIKS Section 5.2.1–5.2.2)
-- ============================================================================
--
-- Trivariate polynomials `Q(X, Y, Z)` represented as `Polynomial (Polynomial (Polynomial F))`
-- (outer variable `Y`, middle variable `X`, inner variable `Z`), bivariate shift and
-- vanishing multiplicity, monomial counting (Claim B.1), `Y`-degree and total `(Y, Z)`-degree
-- bounds via homogeneous Cramer's rule (Claim 5.4 / Appendix B.1), and the Step 2 vanishing
-- lemma (`Q(X, P_z(X), z) = 0` for all `z ∈ S`).
--
-- Dependencies: BCIKS.UniqueDecodingCA (for `exists_poly_kernel_deg_le`) -> BCIKS.GuruswamiSudan.
-- Consumer: BCIKS.HenselWeight and BCIKS.JohnsonCA.
--
-- Part of the RsProximity library.

namespace RsProximity

open Polynomial

section Trivariate

variable {F : Type*} [Field F]

/-- Evaluate the inner variable `Z` of `Q ∈ F[Z][X][Y]` at `z : F`, yielding `F[X][Y]`. -/
noncomputable def evalZ_Y (z : F) :
    Polynomial (Polynomial (Polynomial F)) →+* Polynomial (Polynomial F) :=
  Polynomial.mapRingHom (evalZ z)

/-- Evaluate the middle variable `X` of `Q ∈ F[Z][X][Y]` at `x : F`, yielding `F[Z][Y]`. -/
noncomputable def evalX_Y (x : F) :
    Polynomial (Polynomial (Polynomial F)) →+* Polynomial (Polynomial F) :=
  Polynomial.mapRingHom (evalX x)

/-- Substitute `Y ↦ P(X)` in `Q ∈ F[X][Y]`, yielding `F[X]`. -/
noncomputable def evalY (P : Polynomial F) :
    Polynomial (Polynomial F) →+* Polynomial F :=
  Polynomial.eval₂RingHom (RingHom.id (Polynomial F)) P

@[simp]
lemma evalY_C (P p : Polynomial F) : evalY P (C p) = p := by
  simp [evalY]

@[simp]
lemma evalY_X (P : Polynomial F) : evalY P X = P := by
  simp [evalY]

/-- Shift `(X, Y) ↦ (X + x, Y + y)` on `R[X][Y]`. -/
noncomputable def shiftXY {R : Type*} [CommRing R] (x y : R) :
    Polynomial (Polynomial R) →+* Polynomial (Polynomial R) :=
  Polynomial.eval₂RingHom
    (Polynomial.C.comp (Polynomial.eval₂RingHom Polynomial.C (X + C x)))
    (X + C (C y))

lemma shiftXY_C_monomial {R : Type*} [CommRing R] (x y r : R) (i j : ℕ) :
    shiftXY x y (C (C r * X ^ i) * X ^ j) =
      C (C r * (X + C x) ^ i) * (X + C (C y)) ^ j := by
  simp only [shiftXY, map_mul, map_pow, coe_eval₂RingHom, eval₂_C, eval₂_X,
    RingHom.comp_apply]

/-- Coefficient `(b, a)` of `shiftXY x y Q` for a finite-support polynomial `Q`. -/
lemma coeff_coeff_shiftXY {R : Type*} [CommRing R] (x y : R)
    (Q : Polynomial (Polynomial R)) (a b : ℕ) :
    ((shiftXY x y Q).coeff b).coeff a =
      ∑ j ∈ Q.support, ∑ i ∈ (Q.coeff j).support,
        ((Q.coeff j).coeff i) * (i.choose a : R) * (j.choose b : R) *
          x ^ (i - a) * y ^ (j - b) := by
  -- Express `Q` as a sum over its `(j, i)` support.
  have hQ_eq : Q = ∑ j ∈ Q.support, ∑ i ∈ (Q.coeff j).support,
      C (C ((Q.coeff j).coeff i) * X ^ i) * X ^ j := by
    conv_lhs => rw [Q.as_sum_support_C_mul_X_pow]
    refine Finset.sum_congr rfl fun j _ => ?_
    conv_lhs => rw [(Q.coeff j).as_sum_support_C_mul_X_pow]
    rw [map_sum, Finset.sum_mul]
  conv_lhs => rw [hQ_eq]
  rw [map_sum]
  simp only [map_sum, shiftXY_C_monomial, finset_sum_coeff]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  have hpowY : (X + C (C y) : Polynomial (Polynomial R)) ^ j =
      ∑ b' ∈ Finset.range (j + 1), C (C ((j.choose b' : R) * y ^ (j - b'))) * X ^ b' := by
    rw [add_pow]
    refine Finset.sum_congr rfl fun b' _ => ?_
    simp only [map_mul, map_pow, map_natCast]
    ring
  have hpowX : (X + C x : Polynomial R) ^ i =
      ∑ a' ∈ Finset.range (i + 1), C ((i.choose a' : R) * x ^ (i - a')) * X ^ a' := by
    rw [add_pow]
    refine Finset.sum_congr rfl fun a' _ => ?_
    simp only [map_mul, map_pow, map_natCast]
    ring
  rw [hpowY, Finset.mul_sum, finset_sum_coeff]
  have hcoeffY : (∑ b' ∈ Finset.range (j + 1),
      (C (C ((Q.coeff j).coeff i) * (X + C x) ^ i) *
        (C (C ((j.choose b' : R) * y ^ (j - b'))) * X ^ b')).coeff b) =
      C ((Q.coeff j).coeff i) * (X + C x) ^ i * C ((j.choose b : R) * y ^ (j - b)) := by
    by_cases hb : b < j + 1
    · rw [Finset.sum_eq_single b]
      · rw [← mul_assoc, ← C_mul, coeff_C_mul_X_pow]
        simp
      · intro b' _ hbne
        rw [← mul_assoc, ← C_mul, coeff_C_mul_X_pow]
        simp [hbne.symm]
      · intro h; exact absurd (Finset.mem_range.mpr hb) h
    · rw [Finset.sum_eq_zero]
      · have hch : j.choose b = 0 := Nat.choose_eq_zero_of_lt (by omega)
        simp [hch]
      · intro b' hb'
        have hbne : b ≠ b' := by
          have := Finset.mem_range.mp hb'
          omega
        rw [← mul_assoc, ← C_mul, coeff_C_mul_X_pow]
        simp [hbne]
  rw [hcoeffY, hpowX, Finset.mul_sum, Finset.sum_mul, finset_sum_coeff]
  by_cases ha : a < i + 1
  · rw [Finset.sum_eq_single a]
    · have h1 : C ((Q.coeff j).coeff i) *
          (C ((i.choose a : R) * x ^ (i - a)) * X ^ a) *
          C ((j.choose b : R) * y ^ (j - b)) =
          C (((Q.coeff j).coeff i) * (i.choose a : R) * (j.choose b : R) *
            x ^ (i - a) * y ^ (j - b)) * X ^ a := by
        simp only [map_mul]
        ring
      rw [h1, coeff_C_mul_X_pow]
      simp
    · intro a' _ hane
      have h1 : C ((Q.coeff j).coeff i) *
          (C ((i.choose a' : R) * x ^ (i - a')) * X ^ a') *
          C ((j.choose b : R) * y ^ (j - b)) =
          C (((Q.coeff j).coeff i) * (i.choose a' : R) * (j.choose b : R) *
            x ^ (i - a') * y ^ (j - b)) * X ^ a' := by
        simp only [map_mul]
        ring
      rw [h1, coeff_C_mul_X_pow]
      simp [hane.symm]
    · intro h; exact absurd (Finset.mem_range.mpr ha) h
  · rw [Finset.sum_eq_zero]
    · have hch : i.choose a = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [hch]
    · intro a' ha'
      have hane : a ≠ a' := by
        have := Finset.mem_range.mp ha'
        omega
      have h1 : C ((Q.coeff j).coeff i) *
          (C ((i.choose a' : R) * x ^ (i - a')) * X ^ a') *
          C ((j.choose b : R) * y ^ (j - b)) =
          C (((Q.coeff j).coeff i) * (i.choose a' : R) * (j.choose b : R) *
            x ^ (i - a') * y ^ (j - b)) * X ^ a' := by
        simp only [map_mul]
        ring
      rw [h1, coeff_C_mul_X_pow]
      simp [hane]

/-- Key multiplicity-to-root lemma: if `shiftXY x (P.eval x) Q` has zero `(b, a)`
coefficients for all `a + b < m`, then `(X - C x) ^ m ∣ evalY P Q` in `F[X]`. -/
lemma X_sub_C_pow_dvd_evalY_of_shiftXY
    (Q : Polynomial (Polynomial F)) (P : Polynomial F) (x : F) (m : ℕ)
    (hmult : ∀ a b : ℕ, a + b < m → ((shiftXY x (P.eval x) Q).coeff b).coeff a = 0) :
    (X - C x) ^ m ∣ evalY P Q := by
  let Pshift : Polynomial F := P.comp (X + C x) - C (P.eval x)
  have hX_dvd_Pshift : X ∣ Pshift := by
    rw [show (X : Polynomial F) = X - C 0 by simp, dvd_iff_isRoot, IsRoot.def]
    simp [Pshift, eval_comp]
  rcases hX_dvd_Pshift with ⟨R, hPshift_eq⟩
  -- Compare `(evalY P Q).comp (X + C x)` with `evalY Pshift (shiftXY x (P.eval x) Q)`.
  have hcomp_eq : (evalY P Q).comp (X + C x) = evalY Pshift (shiftXY x (P.eval x) Q) := by
    have hcompHom : (Polynomial.compRingHom (X + C x)).comp (evalY P) =
        (evalY Pshift).comp (shiftXY x (P.eval x)) := by
      apply Polynomial.ringHom_ext'
      · apply Polynomial.ringHom_ext'
        · ext c
          simp [evalY, shiftXY, Polynomial.compRingHom]
        · simp [evalY, shiftXY, Polynomial.compRingHom]
      · simp [evalY, shiftXY, Pshift, Polynomial.compRingHom, Polynomial.comp]
    exact RingHom.congr_fun hcompHom Q
  -- Show `X ^ m ∣ evalY Pshift (shiftXY x (P.eval x) Q)`.
  have hXm_dvd : X ^ m ∣ (evalY P Q).comp (X + C x) := by
    rw [hcomp_eq]
    set S := shiftXY x (P.eval x) Q
    rw [S.as_sum_support_C_mul_X_pow, map_sum]
    refine Finset.dvd_sum fun b _ => ?_
    rw [map_mul, evalY_C, map_pow, evalY_X, hPshift_eq, mul_pow]
    rw [(S.coeff b).as_sum_support_C_mul_X_pow, Finset.sum_mul]
    refine Finset.dvd_sum fun a _ => ?_
    by_cases hab : a + b < m
    · rw [hmult a b hab, map_zero, zero_mul, zero_mul]
      exact dvd_zero _
    · have hm_le : m ≤ a + b := Nat.le_of_not_lt hab
      have hpow : (X : Polynomial F) ^ m ∣ (X : Polynomial F) ^ (a + b) := pow_dvd_pow X hm_le
      have hrew : C ((S.coeff b).coeff a) * X ^ a * (X ^ b * R ^ b) =
          X ^ (a + b) * (C ((S.coeff b).coeff a) * R ^ b) := by
        rw [pow_add]; ring
      rw [hrew]
      exact dvd_mul_of_dvd_left hpow _
  -- Compose with `X - C x` to conclude `(X - C x) ^ m ∣ evalY P Q`.
  rcases hXm_dvd with ⟨T, hT⟩
  refine ⟨T.comp (X - C x), ?_⟩
  have h := congrArg (fun p : Polynomial F => p.comp (X - C x)) hT
  simp only [Polynomial.comp_assoc, Polynomial.add_comp, Polynomial.X_comp,
    Polynomial.C_comp, sub_add_cancel, Polynomial.comp_X, Polynomial.mul_comp,
    Polynomial.pow_comp] at h
  exact h

/-- `shiftXY` commutes with evaluating `Z ↦ z`. -/
lemma evalZ_Y_shiftXY (z x : F) (wZ : Polynomial F)
    (Q : Polynomial (Polynomial (Polynomial F))) :
    evalZ_Y z (shiftXY (C x) wZ Q) = shiftXY x (wZ.eval z) (evalZ_Y z Q) := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial j a =>
    rw [← C_mul_X_pow_eq_monomial]
    induction a using Polynomial.induction_on' with
    | add p q hp hq =>
      simp only [map_add, add_mul, hp, hq]
    | monomial i c =>
      rw [← C_mul_X_pow_eq_monomial, shiftXY_C_monomial]
      have h1 : evalZ_Y z (C (C c * X ^ i) * X ^ j : Polynomial (Polynomial (Polynomial F))) =
          C (C (c.eval z) * X ^ i) * X ^ j := by
        simp [evalZ_Y, evalZ]
      rw [h1, shiftXY_C_monomial]
      simp [evalZ_Y, evalZ]

end Trivariate

section MonomialCounting

/-- Monomial set `{(i, j) | i + k * j < D}` represented as a `Finset (ℕ × ℕ)`. -/
def gsMonomials (k D : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range D ×ˢ Finset.range D).filter fun p => p.1 + k * p.2 < D

lemma mem_gsMonomials {k D : ℕ} (hk : 0 < k) {p : ℕ × ℕ} :
    p ∈ gsMonomials k D ↔ p.1 + k * p.2 < D := by
  simp only [gsMonomials, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨⟨by omega, ?_⟩, h⟩
    have : p.2 ≤ k * p.2 := Nat.le_mul_of_pos_left p.2 hk
    omega

/-- Claim B.1 (BCIKS Appendix B.2): for `k ≥ 1`, the number of `(i, j)` with
`i + k * j < D` satisfies `2 * k * #monomials ≥ D * (D + k)`. -/
lemma two_mul_k_mul_card_gsMonomials_ge (k D : ℕ) (hk : 0 < k) :
    D * (D + k) ≤ 2 * k * (gsMonomials k D).card := by
  set a := D / k
  set r := D % k
  have hD : D = k * a + r := (Nat.div_add_mod D k).symm
  have hr : r < k := Nat.mod_lt D hk
  -- Count `gsMonomials k D` by summing fiber sizes over `j ∈ Finset.range (a + 1)`.
  have hcard : (gsMonomials k D).card = ∑ j ∈ Finset.range (a + 1), (D - k * j) := by
    have hfib : (gsMonomials k D).card =
        ∑ j ∈ Finset.range (a + 1), ((gsMonomials k D).filter fun p => p.2 = j).card := by
      refine Finset.card_eq_sum_card_fiberwise fun p hp => ?_
      rw [Finset.mem_coe, mem_gsMonomials hk] at hp
      rw [Finset.mem_coe, Finset.mem_range]
      have : k * p.2 < k * (a + 1) := by nlinarith
      exact Nat.lt_of_mul_lt_mul_left this
    rw [hfib]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    have hbij : ((gsMonomials k D).filter fun p => p.2 = j) =
        (Finset.range (D - k * j)).image (fun i => (i, j)) := by
      ext ⟨i, j'⟩
      simp only [Finset.mem_filter, mem_gsMonomials hk, Finset.mem_image, Finset.mem_range,
        Prod.mk.injEq]
      constructor
      · rintro ⟨h1, rfl⟩
        exact ⟨i, by omega, rfl, rfl⟩
      · rintro ⟨i', hi', rfl, rfl⟩
        refine ⟨?_, rfl⟩
        have hkj : k * j ≤ D := by nlinarith
        omega
    rw [hbij, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1),
      Finset.card_range]
  -- Evaluate `2 * ∑_{j=0}^a (D - k * j) = (a + 1) * (2 * D - k * a)`.
  have hsum2 : 2 * ∑ j ∈ Finset.range (a + 1), (D - k * j) = (a + 1) * (k * a + 2 * r) := by
    have hsub : ∀ j ∈ Finset.range (a + 1), k * j ≤ D := by
      intro j hj
      rw [Finset.mem_range] at hj
      nlinarith
    have hadd : (∑ j ∈ Finset.range (a + 1), (D - k * j)) +
        (∑ j ∈ Finset.range (a + 1), k * j) = (a + 1) * D := by
      rw [← Finset.sum_add_distrib]
      calc
        ∑ j ∈ Finset.range (a + 1), ((D - k * j) + k * j)
            = ∑ _j ∈ Finset.range (a + 1), D :=
              Finset.sum_congr rfl fun j hj => Nat.sub_add_cancel (hsub j hj)
        _ = (a + 1) * D := by simp
    have hgauss : 2 * ∑ j ∈ Finset.range (a + 1), j = a * (a + 1) := by
      have h := Finset.sum_range_id_mul_two (a + 1)
      simpa [mul_comm] using h
    have hk_sum : 2 * ∑ j ∈ Finset.range (a + 1), k * j = k * (a * (a + 1)) := by
      rw [← Finset.mul_sum, ← mul_assoc, mul_comm 2 k, mul_assoc, hgauss]
    nlinarith
  -- Multiply by `k`: `k * (a + 1) * (k * a + 2 * r) ≥ (k * a + r) * (k * a + r + k)`.
  rw [hcard]
  have hcalc : 2 * k * ∑ j ∈ Finset.range (a + 1), (D - k * j) =
      k * ((a + 1) * (k * a + 2 * r)) := by
    rw [← hsum2]; ring
  rw [hcalc, hD]
  have hrk : r * r ≤ r * k := Nat.mul_le_mul_left r hr.le
  nlinarith

/-- Closed-form sum of `j` and `1` for a prefix of `j = 0, ..., J - 1` of the
monomial table `{(i, j) | i + k * j < D}` plus `rem` elements in row `J`. -/
private lemma prefix_count_and_weight (k D J : ℕ) (hJD : k * J ≤ D) :
    (2 * ∑ j ∈ Finset.range J, (D - k * j) = J * (2 * D - k * (J - 1))) ∧
    (6 * ∑ j ∈ Finset.range J, j * (D - k * j) +
      k * (J * (J - 1) * (2 * J - 1)) = 3 * D * (J * (J - 1))) := by
  constructor
  · induction J with
    | zero => simp
    | succ J ih =>
      have hJD' : k * J ≤ D := by nlinarith
      have h1 := ih hJD'
      rw [Finset.sum_range_succ, mul_add, h1]
      cases J with
      | zero => simp
      | succ J' =>
        simp only [Nat.add_sub_cancel]
        have hsub1 : k * (J' + 1) ≤ D := hJD'
        have hsub2 : k * J' ≤ 2 * D := by nlinarith
        have hsub3 : k * (J' + 1) ≤ 2 * D := by nlinarith
        zify [hsub1, hsub2, hsub3]
        ring
  · induction J with
    | zero => simp
    | succ J ih =>
      have hJD' : k * J ≤ D := by nlinarith
      have h1 := ih hJD'
      rw [Finset.sum_range_succ, mul_add]
      cases J with
      | zero => simp
      | succ J' =>
        have h2a : 2 * (J' + 1) - 1 = 2 * J' + 1 := by omega
        have h2b : 2 * (J' + 1 + 1) - 1 = 2 * J' + 3 := by omega
        simp only [Nat.add_sub_cancel, h2a, h2b] at h1 ⊢
        have hsub1 : k * (J' + 1) ≤ D := hJD'
        zify [hsub1] at h1 ⊢
        linarith

end MonomialCounting

section Interpolation

variable {F : Type*} [Field F]

/-- Total `(Y, Z)`-degree of `Q ∈ F[Z][X][Y]`: maximum of `j + (Q_{i, j}).natDegree`
over all nonzero monomials `Q_{i, j}(Z) X^i Y^j`. -/
noncomputable def degYZ (Q : Polynomial (Polynomial (Polynomial F))) : ℕ :=
  Q.support.sup fun j => j + degZ (Q.coeff j)

lemma degYZ_le_iff (Q : Polynomial (Polynomial (Polynomial F))) (D : ℕ) :
    degYZ Q ≤ D ↔ ∀ j i, ((Q.coeff j).coeff i) ≠ 0 → j + ((Q.coeff j).coeff i).natDegree ≤ D := by
  simp only [degYZ, Finset.sup_le_iff, mem_support_iff]
  constructor
  · intro h j i hij
    have hj : Q.coeff j ≠ 0 := by
      intro h0; rw [h0, coeff_zero] at hij; exact hij rfl
    have h1 := h j hj
    have h2 : ((Q.coeff j).coeff i).natDegree ≤ degZ (Q.coeff j) :=
      (degZ_le_iff (Q.coeff j) (degZ (Q.coeff j))).mp le_rfl i
    omega
  · intro h j hj
    have hdz : degZ (Q.coeff j) ≤ D - j := by
      rw [degZ_le_iff]
      intro i
      by_cases hij : (Q.coeff j).coeff i = 0
      · rw [hij, natDegree_zero]; exact Nat.zero_le _
      · have := h j i hij; omega
    have hjD : j ≤ D := by
      obtain ⟨i, hi⟩ : ∃ i, (Q.coeff j).coeff i ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hj (Polynomial.ext fun i => by simp [hall i])
      have := h j i hi
      omega
    omega

/-- Helper constructing the `MonPrefix ∪ MonTop` finset for plain natural parameters. -/
private lemma mon_subset_card_and_sum (k D J rem : ℕ) (hk : 0 < k)
    (hkJ : k * J < D) (hrem : rem ≤ D - k * J) :
    ∃ Mon : Finset (ℕ × ℕ),
      Mon ⊆ gsMonomials k D ∧
      Mon.card = (∑ j ∈ Finset.range J, (D - k * j)) + rem ∧
      (∀ p ∈ Mon, p.2 ≤ J) ∧
      ∑ p ∈ Mon, p.2 = (∑ j ∈ Finset.range J, j * (D - k * j)) + J * rem := by
  let MonPrefix : Finset (ℕ × ℕ) := (gsMonomials k D).filter fun p => p.2 < J
  let MonTop : Finset (ℕ × ℕ) := (Finset.range rem).image fun i => (i, J)
  let Mon : Finset (ℕ × ℕ) := MonPrefix ∪ MonTop
  have hMon_sub : Mon ⊆ gsMonomials k D := by
    intro p hp
    rcases Finset.mem_union.mp hp with hp1 | hp2
    · exact (Finset.mem_filter.mp hp1).1
    · rcases Finset.mem_image.mp hp2 with ⟨i, hi, rfl⟩
      rw [mem_gsMonomials hk]
      have hi' : i < rem := Finset.mem_range.mp hi
      dsimp only
      omega
  have hMon_disj : Disjoint MonPrefix MonTop := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have hlt : p.2 < J := (Finset.mem_filter.mp hp1).2
    rcases Finset.mem_image.mp hp2 with ⟨i, _, rfl⟩
    exact Nat.lt_irrefl J hlt
  have hfib_row : ∀ j ∈ Finset.range J, (MonPrefix.filter fun p => p.2 = j) =
      (Finset.range (D - k * j)).image fun i => (i, j) := by
    intro j hj
    have hjlt : j < J := Finset.mem_range.mp hj
    have hkj : k * j ≤ D := (Nat.mul_le_mul_left k hjlt.le).trans hkJ.le
    ext ⟨i, j'⟩
    simp only [MonPrefix, Finset.mem_filter, mem_gsMonomials hk, Finset.mem_image,
      Finset.mem_range, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨h1, _⟩, rfl⟩; exact ⟨i, by omega, rfl, rfl⟩
    · rintro ⟨i', hi', rfl, rfl⟩; exact ⟨⟨by omega, hjlt⟩, rfl⟩
  have hMonPrefix_card : MonPrefix.card = ∑ j ∈ Finset.range J, (D - k * j) := by
    have hfib : MonPrefix.card =
        ∑ j ∈ Finset.range J, (MonPrefix.filter fun p => p.2 = j).card := by
      refine Finset.card_eq_sum_card_fiberwise fun p hp => ?_
      rw [Finset.mem_coe] at hp ⊢
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
    rw [hfib]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [hfib_row j hj, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1),
      Finset.card_range]
  have hMonTop_card : MonTop.card = rem := by
    rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1), Finset.card_range]
  have hMon_card : Mon.card = (∑ j ∈ Finset.range J, (D - k * j)) + rem := by
    rw [Finset.card_union_of_disjoint hMon_disj, hMonPrefix_card, hMonTop_card]
  have hMon_j_le : ∀ p ∈ Mon, p.2 ≤ J := by
    intro p hp
    rcases Finset.mem_union.mp hp with hp1 | hp2
    · exact (Finset.mem_filter.mp hp1).2.le
    · rcases Finset.mem_image.mp hp2 with ⟨i, _, rfl⟩; exact le_rfl
  have hsum_j_eq : ∑ p ∈ Mon, p.2 =
      (∑ j ∈ Finset.range J, j * (D - k * j)) + J * rem := by
    rw [Finset.sum_union hMon_disj]
    congr 1
    · have hfib : ∑ p ∈ MonPrefix, p.2 =
          ∑ j ∈ Finset.range J, ∑ p ∈ MonPrefix.filter (fun p => p.2 = j), p.2 :=
        (Finset.sum_fiberwise_of_maps_to
          (fun p hp => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2) _).symm
      rw [hfib]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [hfib_row j hj, Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).1)]
      simp [mul_comm]
    · rw [Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).1)]
      simp [mul_comm]
  exact ⟨Mon, hMon_sub, hMon_card, hMon_j_le, hsum_j_eq⟩

private lemma gsMonomials_card_eq_prefixSum (k D : ℕ) (hk : 0 < k) :
    (gsMonomials k D).card = ∑ j ∈ Finset.range (D / k + 1), (D - k * j) := by
  have hfib : (gsMonomials k D).card =
      ∑ j ∈ Finset.range (D / k + 1), ((gsMonomials k D).filter fun p => p.2 = j).card := by
    refine Finset.card_eq_sum_card_fiberwise fun p hp => ?_
    rw [Finset.mem_coe, mem_gsMonomials hk] at hp
    rw [Finset.mem_coe, Finset.mem_range]
    have hdiv := Nat.div_add_mod D k
    have hmod := Nat.mod_lt D hk
    have : k * p.2 < k * (D / k + 1) := by nlinarith
    exact Nat.lt_of_mul_lt_mul_left this
  rw [hfib]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjle : j ≤ D / k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hkj : k * j ≤ D := (Nat.mul_le_mul_left k hjle).trans (Nat.mul_div_le D k)
  have hbij : ((gsMonomials k D).filter fun p => p.2 = j) =
      (Finset.range (D - k * j)).image fun i => (i, j) := by
    ext ⟨i, j'⟩
    simp only [Finset.mem_filter, mem_gsMonomials hk, Finset.mem_image, Finset.mem_range,
      Prod.mk.injEq]
    constructor
    · rintro ⟨h1, rfl⟩; exact ⟨i, by omega, rfl, rfl⟩
    · rintro ⟨i', hi', rfl, rfl⟩; exact ⟨by omega, rfl⟩
  rw [hbij, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1), Finset.card_range]

/-- Pure real-algebra step for the total `(Y, Z)`-degree bound (Appendix B.1):
completing the cube shows `6 * k^2 * (S2 + JR * rem) < DX_real^3`. -/
private lemma dc_cube_bound
    (DX_real DX_c numEq n k m JR S1 S2 rem : ℝ)
    (hn : 0 < n) (hk : 0 < k) (hm : 3 ≤ m)
    (hkn1 : 1 ≤ k * n)
    (hDX_pos : 0 < DX_real) (hDX_le : DX_real ≤ DX_c)
    (hDX_sq : DX_real ^ 2 = (m + 1 / 2) ^ 2 * k * n)
    (hnumEq : 2 * numEq = n * (m * (m + 1)))
    (hJR_pos : 0 < JR) (hkJ_lt : k * JR < DX_real)
    (hrem : rem = numEq + 1 - S1)
    (hp1 : 2 * S1 = JR * (2 * DX_c - k * (JR - 1)))
    (hp2 : 6 * S2 + k * (JR * (JR - 1) * (2 * (JR - 1) + 1)) =
      3 * DX_c * (JR * (JR - 1))) :
    (S2 + JR * rem) * (6 * k ^ 2) < DX_real ^ 3 := by
  have hDC_eq : 6 * (S2 + JR * rem) =
      6 * JR * (numEq + 1) - 3 * DX_c * JR * (JR + 1) +
        k * JR * (JR - 1) * (JR + 1) := by
    rw [hrem]
    linear_combination hp2 - 3 * JR * hp1
  have hDC_le : 6 * (S2 + JR * rem) ≤
      6 * JR * (numEq + 1) - 3 * DX_real * JR * (JR + 1) +
        k * JR * (JR - 1) * (JR + 1) := by
    have h1 : 3 * DX_real * (JR * (JR + 1)) ≤ 3 * DX_c * (JR * (JR + 1)) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  have hcube_nonneg : 0 ≤ (DX_real - k * JR) ^ 3 := pow_nonneg (by linarith) 3
  have hDX_ge3 : 3 ≤ DX_real := by
    have hsq : (3.5 : ℝ) ^ 2 ≤ DX_real ^ 2 := by rw [hDX_sq]; nlinarith
    nlinarith
  have hnumEq_k : 2 * k * numEq = DX_real ^ 2 - (1 / 4) * k * n := by
    have : 2 * k * numEq = k * (2 * numEq) := by ring
    rw [this, hnumEq, hDX_sq]
    ring
  have hmul := mul_le_mul_of_nonneg_left hDC_le (sq_nonneg k)
  have halg : k ^ 2 *
      (6 * JR * (numEq + 1) - 3 * DX_real * JR * (JR + 1) +
        k * JR * (JR - 1) * (JR + 1)) =
      DX_real ^ 3 - (DX_real - k * JR) ^ 3 -
        k ^ 2 * JR * (3 * DX_real - 6 + (3 / 4) * n + k) := by
    have : 6 * k ^ 2 * JR * numEq = 3 * k * JR * (2 * k * numEq) := by ring
    rw [show k ^ 2 * (6 * JR * (numEq + 1) - 3 * DX_real * JR * (JR + 1) +
        k * JR * (JR - 1) * (JR + 1)) =
        6 * k ^ 2 * JR * numEq + 6 * k ^ 2 * JR - 3 * k ^ 2 * DX_real * JR * (JR + 1) +
        k ^ 3 * JR * (JR - 1) * (JR + 1) by ring, this, hnumEq_k]
    ring
  have hextra_pos : 0 < k ^ 2 * JR * (3 * DX_real - 6 + (3 / 4) * n + k) := by
    have h1 : 0 < 3 * DX_real - 6 + (3 / 4) * n + k := by linarith
    positivity
  linarith

/-- Helper constructing `numEq + 1` monomials from `gsMonomials k ⌈DX_real⌉` with
bounded `Y`-degree `≤ m / √ρ` and bounded total `Y`-weight `< (m + 1/2)^3 * n / (6 * √ρ)`. -/
private lemma exists_monomial_subset_bounds
    (n k m DX_c : ℕ) (hn : 0 < n) (hk : 0 < k) (hm : 3 ≤ m)
    (hDX_c_def : DX_c = Nat.ceil (((m : ℝ) + 1 / 2) * Real.sqrt ((k : ℝ) / (n : ℝ)) * (n : ℝ))) :
    let ρ : ℝ := (k : ℝ) / (n : ℝ)
    let numEq : ℕ := n * (m * (m + 1) / 2)
    ∃ (Mon : Finset (ℕ × ℕ)) (J : ℕ),
      Mon ⊆ gsMonomials k DX_c ∧
      Mon.card = numEq + 1 ∧
      (∀ p ∈ Mon, p.2 ≤ J) ∧
      (J : ℝ) ≤ (m : ℝ) / Real.sqrt ρ ∧
      ((∑ p ∈ Mon, p.2 : ℕ) : ℝ) <
        ((m : ℝ) + 1 / 2) ^ 3 * (n : ℝ) / (6 * Real.sqrt ρ) := by
  intro ρ numEq
  set DX_real : ℝ := ((m : ℝ) + 1 / 2) * Real.sqrt ρ * (n : ℝ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hρ_pos : 0 < ρ := div_pos hk_pos hn_pos
  have hsqrt_pos : 0 < Real.sqrt ρ := Real.sqrt_pos.mpr hρ_pos
  have hDX_real_pos : 0 < DX_real := by positivity
  have hDX_real_le : DX_real ≤ (DX_c : ℝ) := by
    rw [hDX_c_def]; exact Nat.le_ceil DX_real
  have hlt_DX_c : ∀ a : ℕ, a < DX_c → (a : ℝ) < DX_real := by
    intro a ha
    rw [hDX_c_def] at ha
    exact (Nat.lt_ceil).mp ha
  have hDX_sq : DX_real ^ 2 = ((m : ℝ) + 1 / 2) ^ 2 * (k : ℝ) * (n : ℝ) := by
    simp only [DX_real, ρ]
    rw [mul_pow, mul_pow, Real.sq_sqrt (div_nonneg hk_pos.le hn_pos.le)]
    field_simp [hn_pos.ne']
  have hnumEq_2 : 2 * numEq = n * (m * (m + 1)) := by
    have heven : 2 ∣ m * (m + 1) := by
      rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
      · exact ⟨r * (r + r + 1), by ring⟩
      · exact ⟨(2 * r + 1) * (r + 1), by ring⟩
    simp only [numEq]
    rcases heven with ⟨t, ht⟩
    rw [ht, Nat.mul_div_cancel_left t (by norm_num)]
    ring
  have hnumEq_lt : numEq < (gsMonomials k DX_c).card := by
    have hB1 := two_mul_k_mul_card_gsMonomials_ge k DX_c hk
    have h1 : (2 * numEq : ℝ) = (n : ℝ) * ((m : ℝ) * ((m : ℝ) + 1)) := by
      exact_mod_cast hnumEq_2
    have h2 : (2 * k * numEq : ℝ) = (k : ℝ) * (n : ℝ) * ((m : ℝ) * ((m : ℝ) + 1)) := by
      calc (2 * k * numEq : ℝ) = (k : ℝ) * (2 * numEq : ℝ) := by ring
        _ = (k : ℝ) * ((n : ℝ) * ((m : ℝ) * ((m : ℝ) + 1))) := by rw [h1]
        _ = (k : ℝ) * (n : ℝ) * ((m : ℝ) * ((m : ℝ) + 1)) := by ring
    have h3 : DX_real ^ 2 - (2 * k * numEq : ℝ) = (1 / 4) * (k : ℝ) * (n : ℝ) := by
      rw [hDX_sq, h2]; ring
    have h4 : DX_real ^ 2 ≤ (DX_c : ℝ) ^ 2 := sq_le_sq' (by linarith) hDX_real_le
    have hlt_R : (2 * k * numEq : ℝ) < (DX_c : ℝ) * ((DX_c : ℝ) + (k : ℝ)) := by nlinarith
    have hlt_nat : 2 * k * numEq < DX_c * (DX_c + k) := by
      have hcast : ((2 * k * numEq : ℕ) : ℝ) < ((DX_c * (DX_c + k) : ℕ) : ℝ) := by
        push_cast; exact hlt_R
      exact_mod_cast hcast
    exact Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le hlt_nat hB1)
  let prefixSum : ℕ → ℕ := fun r => ∑ j ∈ Finset.range r, (DX_c - k * j)
  have hex_r : ∃ r : ℕ, numEq < prefixSum r := by
    refine ⟨DX_c / k + 1, ?_⟩
    dsimp only [prefixSum]
    rw [← gsMonomials_card_eq_prefixSum k DX_c hk]
    exact hnumEq_lt
  classical
  have hr0_gt : numEq < prefixSum (Nat.find hex_r) := Nat.find_spec hex_r
  have hr0_pos : 0 < Nat.find hex_r := by
    by_contra h0
    have h0' : Nat.find hex_r = 0 := by omega
    rw [h0'] at hr0_gt
    simp [prefixSum] at hr0_gt
  obtain ⟨J, hr0_eq⟩ : ∃ J, Nat.find hex_r = J + 1 := ⟨Nat.find hex_r - 1, by omega⟩
  have hprev_le : prefixSum J ≤ numEq := by
    by_contra hgt
    exact Nat.find_min hex_r (show J < Nat.find hex_r by omega) (Nat.lt_of_not_ge hgt)
  set rem : ℕ := numEq + 1 - prefixSum J
  have hrem_pos : 1 ≤ rem := by omega
  have hrem_le : rem ≤ DX_c - k * J := by
    have hsucc : prefixSum (J + 1) = prefixSum J + (DX_c - k * J) :=
      Finset.sum_range_succ _ J
    rw [hr0_eq, hsucc] at hr0_gt
    omega
  have hkJ_lt_DX_c : k * J < DX_c := by omega
  -- Key bound #1: `(J : ℝ) ≤ m / √ρ`.
  have hJ_le_m : (J : ℝ) ≤ (m : ℝ) / Real.sqrt ρ := by
    have hpref_calc := (prefix_count_and_weight k DX_c J hkJ_lt_DX_c.le).1
    have h2pref : (J : ℝ) * (2 * (DX_c : ℝ) - (k : ℝ) * ((J : ℝ) - 1)) ≤
        (n : ℝ) * ((m : ℝ) * ((m : ℝ) + 1)) := by
      have hle_nat : 2 * prefixSum J ≤ 2 * numEq := Nat.mul_le_mul_left 2 hprev_le
      rw [show 2 * prefixSum J = J * (2 * DX_c - k * (J - 1)) from hpref_calc, hnumEq_2] at hle_nat
      rcases J with _ | J'
      · simp only [Nat.cast_zero, zero_mul]
        positivity
      · simp only [Nat.add_sub_cancel] at hle_nat
        have hsub : k * J' ≤ 2 * DX_c := by nlinarith
        have hcast : (((J' + 1) * (2 * DX_c - k * J') : ℕ) : ℝ) ≤ ((n * (m * (m + 1)) : ℕ) : ℝ) := by
          exact_mod_cast hle_nat
        push_cast [Nat.cast_sub hsub] at hcast ⊢
        linarith
    have h2DX : (J : ℝ) * (2 * DX_real - (k : ℝ) * ((J : ℝ) - 1)) ≤
        (n : ℝ) * ((m : ℝ) * ((m : ℝ) + 1)) :=
      (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg J)).trans h2pref
    have hmul := mul_le_mul_of_nonneg_left h2DX hk_pos.le
    have ht_sq : (1 / 4) * (k : ℝ) * (n : ℝ) ≤ (DX_real - (k : ℝ) * (J : ℝ)) ^ 2 := by
      have hkn_nonneg : 0 ≤ (k : ℝ) ^ 2 * (J : ℝ) := by positivity
      nlinarith [hDX_sq]
    have hkn_sq : (1 / 2 * Real.sqrt ρ * (n : ℝ)) ^ 2 = (1 / 4) * (k : ℝ) * (n : ℝ) := by
      simp only [ρ]
      rw [mul_pow, mul_pow, Real.sq_sqrt (div_nonneg hk_pos.le hn_pos.le)]
      field_simp [hn_pos.ne']
      ring
    have hkJ_lt_real : (k : ℝ) * (J : ℝ) < DX_real := by
      have hlt : ((k * J : ℕ) : ℝ) < DX_real := hlt_DX_c (k * J) hkJ_lt_DX_c
      simpa [Nat.cast_mul] using hlt
    have ht_ge : 1 / 2 * Real.sqrt ρ * (n : ℝ) ≤ DX_real - (k : ℝ) * (J : ℝ) := by
      have ha : 0 ≤ 1 / 2 * Real.sqrt ρ * (n : ℝ) := by positivity
      have hb : 0 ≤ DX_real - (k : ℝ) * (J : ℝ) := by linarith
      nlinarith [ht_sq, hkn_sq]
    have hkJ_le : (k : ℝ) * (J : ℝ) ≤ (m : ℝ) * Real.sqrt ρ * (n : ℝ) := by
      have hdef : DX_real = ((m : ℝ) + 1 / 2) * Real.sqrt ρ * (n : ℝ) := rfl
      linarith
    rw [le_div_iff₀ hsqrt_pos]
    have hrew : (J : ℝ) * Real.sqrt ρ * (Real.sqrt ρ * (n : ℝ)) = (k : ℝ) * (J : ℝ) := by
      calc (J : ℝ) * Real.sqrt ρ * (Real.sqrt ρ * (n : ℝ))
          = (J : ℝ) * ((Real.sqrt ρ) ^ 2 * (n : ℝ)) := by ring
        _ = (J : ℝ) * (ρ * (n : ℝ)) := by rw [Real.sq_sqrt hρ_pos.le]
        _ = (k : ℝ) * (J : ℝ) := by simp only [ρ]; field_simp [hn_pos.ne']
    have hpos : 0 < Real.sqrt ρ * (n : ℝ) := mul_pos hsqrt_pos hn_pos
    exact le_of_mul_le_mul_right (by linarith) hpos
  obtain ⟨Mon, hMon_sub, hMon_card0, hMon_j_le, hsum_j_eq⟩ :=
    mon_subset_card_and_sum k DX_c J rem hk hkJ_lt_DX_c hrem_le
  have hMon_card : Mon.card = numEq + 1 := by
    change Mon.card = prefixSum J + rem at hMon_card0
    omega
  -- Key bound #2: `∑ p ∈ Mon, p.2 < (m + 1/2)^3 * n / (6 * √ρ)`.
  have hDC_lt : ((∑ p ∈ Mon, p.2 : ℕ) : ℝ) <
      ((m : ℝ) + 1 / 2) ^ 3 * (n : ℝ) / (6 * Real.sqrt ρ) := by
    have hrhs_eq : ((m : ℝ) + 1 / 2) ^ 3 * (n : ℝ) / (6 * Real.sqrt ρ) =
        DX_real ^ 3 / (6 * (k : ℝ) ^ 2) := by
      have h1 : DX_real ^ 3 = ((m : ℝ) + 1 / 2) ^ 3 * (ρ * Real.sqrt ρ) * (n : ℝ) ^ 3 := by
        calc DX_real ^ 3 = ((m : ℝ) + 1 / 2) ^ 3 * ((Real.sqrt ρ) ^ 2 * Real.sqrt ρ) * (n : ℝ) ^ 3 := by
              simp only [DX_real]; ring
          _ = ((m : ℝ) + 1 / 2) ^ 3 * (ρ * Real.sqrt ρ) * (n : ℝ) ^ 3 := by
              rw [Real.sq_sqrt hρ_pos.le]
      rw [h1]
      simp only [ρ]
      field_simp [hn_pos.ne', hk_pos.ne', hsqrt_pos.ne']
      rw [Real.sq_sqrt (div_nonneg hk_pos.le hn_pos.le)]
      field_simp [hn_pos.ne']
    rw [hrhs_eq, lt_div_iff₀ (by positivity : (0 : ℝ) < 6 * (k : ℝ) ^ 2)]
    have ⟨hpref1, hpref2⟩ := prefix_count_and_weight k DX_c J hkJ_lt_DX_c.le
    have hrem_eq : (rem : ℝ) = (numEq : ℝ) + 1 - (prefixSum J : ℝ) := by
      have h : rem + prefixSum J = numEq + 1 := Nat.sub_add_cancel (by omega)
      have hcast : ((rem + prefixSum J : ℕ) : ℝ) = ((numEq + 1 : ℕ) : ℝ) := congrArg Nat.cast h
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_one] at hcast
      linarith
    rcases J with _ | J'
    · rw [hsum_j_eq]
      simp only [Finset.range_zero, Finset.sum_empty, zero_mul, add_zero, Nat.cast_zero, zero_mul]
      exact pow_pos hDX_real_pos 3
    · have hsub1 : k * J' ≤ 2 * DX_c := by
        have h1 : k * J' ≤ k * (J' + 1) := Nat.mul_le_mul_left k (Nat.le_succ J')
        omega
      have hS1_eq : 2 * prefixSum (J' + 1) = (J' + 1) * (2 * DX_c - k * J') := by
        simpa only [Nat.add_sub_cancel] using hpref1
      have h2J : 2 * (J' + 1) - 1 = 2 * J' + 1 := by omega
      have hS2_eq : 6 * (∑ j ∈ Finset.range (J' + 1), j * (DX_c - k * j)) +
          k * ((J' + 1) * J' * (2 * J' + 1)) =
          3 * DX_c * ((J' + 1) * J') := by
        simpa only [Nat.add_sub_cancel, h2J] using hpref2
      have hJR_sub : ((J' : ℕ) : ℝ) = ((J' + 1 : ℕ) : ℝ) - 1 := by
        rw [Nat.cast_add, Nat.cast_one]; ring
      have hp1R : 2 * (prefixSum (J' + 1) : ℝ) =
          ((J' + 1 : ℕ) : ℝ) * (2 * (DX_c : ℝ) - (k : ℝ) * (((J' + 1 : ℕ) : ℝ) - 1)) := by
        have hcast : ((2 * prefixSum (J' + 1) : ℕ) : ℝ) =
            (((J' + 1) * (2 * DX_c - k * J') : ℕ) : ℝ) := congrArg Nat.cast hS1_eq
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hsub1, Nat.cast_mul, Nat.cast_mul,
          Nat.cast_ofNat, hJR_sub] at hcast
        exact hcast
      have hp2R : 6 * ((∑ j ∈ Finset.range (J' + 1), j * (DX_c - k * j) : ℕ) : ℝ) +
          (k : ℝ) * (((J' + 1 : ℕ) : ℝ) * (((J' + 1 : ℕ) : ℝ) - 1) *
            (2 * (((J' + 1 : ℕ) : ℝ) - 1) + 1)) =
          3 * (DX_c : ℝ) * (((J' + 1 : ℕ) : ℝ) * (((J' + 1 : ℕ) : ℝ) - 1)) := by
        have hcast : ((6 * (∑ j ∈ Finset.range (J' + 1), j * (DX_c - k * j)) +
            k * ((J' + 1) * J' * (2 * J' + 1)) : ℕ) : ℝ) =
            ((3 * DX_c * ((J' + 1) * J') : ℕ) : ℝ) := congrArg Nat.cast hS2_eq
        simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at hcast ⊢
        linear_combination hcast
      have hnumEq_2R : 2 * (numEq : ℝ) = (n : ℝ) * ((m : ℝ) * ((m : ℝ) + 1)) := by
        rw [← Nat.cast_ofNat (n := 2), ← Nat.cast_mul, hnumEq_2]
        simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      have hkn1 : (1 : ℝ) ≤ (k : ℝ) * (n : ℝ) := by
        have : 1 ≤ k * n := Nat.mul_pos hk hn
        have hcast : (1 : ℝ) ≤ ((k * n : ℕ) : ℝ) := by exact_mod_cast this
        rwa [Nat.cast_mul] at hcast
      have hkJ_lt_real : (k : ℝ) * ((J' + 1 : ℕ) : ℝ) < DX_real := by
        have hlt : ((k * (J' + 1) : ℕ) : ℝ) < DX_real := hlt_DX_c (k * (J' + 1)) hkJ_lt_DX_c
        rwa [Nat.cast_mul] at hlt
      have hJR_pos : (0 : ℝ) < ((J' + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos J'
      have hm3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have hsum_cast : ((∑ p ∈ Mon, p.2 : ℕ) : ℝ) =
          ((∑ j ∈ Finset.range (J' + 1), j * (DX_c - k * j) : ℕ) : ℝ) +
            ((J' + 1 : ℕ) : ℝ) * (rem : ℝ) := by
        rw [hsum_j_eq, Nat.cast_add, Nat.cast_mul]
      rw [hsum_cast]
      exact dc_cube_bound DX_real (DX_c : ℝ) (numEq : ℝ) (n : ℝ) (k : ℝ) (m : ℝ)
        ((J' + 1 : ℕ) : ℝ) (prefixSum (J' + 1) : ℝ)
        ((∑ j ∈ Finset.range (J' + 1), j * (DX_c - k * j) : ℕ) : ℝ) (rem : ℝ)
        hn_pos hk_pos hm3 hkn1 hDX_real_pos hDX_real_le hDX_sq hnumEq_2R
        hJR_pos hkJ_lt_real hrem_eq hp1R hp2R
  exact ⟨Mon, J, hMon_sub, hMon_card, hMon_j_le, hJ_le_m, hDC_lt⟩

/-- Claim 5.4 (BCIKS Section 5.2.1 & Appendix B.1–B.2):
for `m ≥ 3`, `0 < k`, `0 < n = |L|`, `ρ = k / n`, `DX_real = (m + 1/2) * √ρ * n`,
`DX_c = ⌈DX_real⌉`, there exists a nonzero trivariate polynomial `Q(X, Y, Z) ∈ F[Z][X][Y]`
such that:
1. Every nonzero monomial `Q_{i, j}(Z) X^i Y^j` satisfies `i + k * j < DX_c`.
2. `Q` vanishes to multiplicity `≥ m` at `(x, u0 x + u1 x * Z)` for every `x ∈ L`.
3. `Q.natDegree` (its `Y`-degree `DY`) satisfies `(DY : ℝ) ≤ m / √ρ`.
4. `degYZ Q` (its total `(Y, Z)`-degree) satisfies
   `(degYZ Q : ℝ) < (m + 1/2)^3 * n / (6 * √ρ)`. -/
theorem exists_gs_interpolant [DecidableEq F]
    (L : Finset F) (hL : 0 < L.card) (k : ℕ) (hk : 0 < k) (m : ℕ) (hm : 3 ≤ m)
    (u0 u1 : F → F) :
    let n : ℕ := L.card
    let ρ : ℝ := (k : ℝ) / (n : ℝ)
    let DX_real : ℝ := ((m : ℝ) + 1 / 2) * Real.sqrt ρ * (n : ℝ)
    let DX_c : ℕ := Nat.ceil DX_real
    ∃ Q : Polynomial (Polynomial (Polynomial F)),
      Q ≠ 0 ∧
      (∀ j i, (Q.coeff j).coeff i ≠ 0 → i + k * j < DX_c) ∧
      (∀ x ∈ L, ∀ a b : ℕ, a + b < m →
        ((shiftXY (C x) (C (u0 x) + C (u1 x) * X) Q).coeff b).coeff a = 0) ∧
      (Q.natDegree : ℝ) ≤ (m : ℝ) / Real.sqrt ρ ∧
      (degYZ Q : ℝ) < ((m : ℝ) + 1 / 2) ^ 3 * (n : ℝ) / (6 * Real.sqrt ρ) := by
  classical
  intro n ρ DX_real DX_c
  let pairs : Finset (ℕ × ℕ) :=
    (Finset.range m ×ˢ Finset.range m).filter fun p => p.1 + p.2 < m
  have hpairs_card : pairs.card = m * (m + 1) / 2 := by
    have hfib : pairs.card = ∑ a ∈ Finset.range m, (pairs.filter fun p => p.1 = a).card := by
      refine Finset.card_eq_sum_card_fiberwise fun p hp => ?_
      rw [Finset.mem_coe] at hp ⊢
      exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
    have hrow : ∀ a ∈ Finset.range m, (pairs.filter fun p => p.1 = a).card = m - a := by
      intro a ha
      rw [Finset.mem_range] at ha
      have hbij : (pairs.filter fun p => p.1 = a) =
          (Finset.range (m - a)).image fun b => (a, b) := by
        ext ⟨a', b'⟩
        simp only [pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
          Finset.mem_image, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨⟨_, _⟩, hlt⟩, rfl⟩
          exact ⟨b', by omega, rfl, rfl⟩
        · rintro ⟨b, hb, rfl, rfl⟩
          exact ⟨⟨⟨ha, by omega⟩, by omega⟩, rfl⟩
      rw [hbij, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
        Finset.card_range]
    have h2 : 2 * ∑ a ∈ Finset.range m, (m - a) = m * (m + 1) := by
      have hsub : (∑ a ∈ Finset.range m, (m - a)) + (∑ a ∈ Finset.range m, a) = m * m := by
        rw [← Finset.sum_add_distrib]
        calc
          ∑ a ∈ Finset.range m, ((m - a) + a) = ∑ _a ∈ Finset.range m, m :=
            Finset.sum_congr rfl fun a ha => Nat.sub_add_cancel (Finset.mem_range.mp ha).le
          _ = m * m := by simp
      have hg : 2 * ∑ a ∈ Finset.range m, a = m * (m - 1) := by
        have h := Finset.sum_range_id_mul_two m
        simpa [mul_comm] using h
      cases m with
      | zero => simp
      | succ m' =>
        simp only [Nat.add_sub_cancel] at hg
        nlinarith
    have hsum : pairs.card = ∑ a ∈ Finset.range m, (m - a) :=
      hfib.trans (Finset.sum_congr rfl hrow)
    omega
  set numEq : ℕ := n * (m * (m + 1) / 2)
  have hnumEq_eq : numEq = n * pairs.card := by simp [numEq, hpairs_card]
  obtain ⟨Mon, J, hMon_sub, hMon_card, hMon_j_le, hJ_le_m, hDC_lt⟩ :=
    exists_monomial_subset_bounds n k m DX_c hL hk hm rfl
  -- Set up the `numEq × (numEq + 1)` homogeneous linear system over `F[Z]`.
  let eRow : Fin numEq ≃ L × pairs :=
    (finCongr hnumEq_eq).trans <|
    (finProdFinEquiv.symm).trans <|
    Equiv.prodCongr L.equivFin.symm pairs.equivFin.symm
  let eCol : Fin (numEq + 1) ≃ Mon :=
    (finCongr hMon_card.symm).trans Mon.equivFin.symm
  let M : Matrix (Fin numEq) (Fin (numEq + 1)) (Polynomial F) := Matrix.of fun row col =>
    let x := (eRow row).1.1
    let a := (eRow row).2.1.1
    let b := (eRow row).2.1.2
    let i := (eCol col).1.1
    let j := (eCol col).1.2
    C ((i.choose a : F) * (j.choose b : F) * x ^ (i - a)) *
      (C (u0 x) + C (u1 x) * X) ^ (j - b)
  let colDeg : Fin (numEq + 1) → ℕ := fun col => (eCol col).1.2
  have hM_deg : ∀ row col, (M row col).natDegree ≤ colDeg col := by
    intro row col
    simp only [M, Matrix.of_apply, colDeg]
    set x := (eRow row).1.1
    set a := (eRow row).2.1.1
    set b := (eRow row).2.1.2
    set i := (eCol col).1.1
    set j := (eCol col).1.2
    have h1 := natDegree_C_mul_le
      ((i.choose a : F) * (j.choose b : F) * x ^ (i - a))
      ((C (u0 x) + C (u1 x) * X) ^ (j - b))
    have h2 := natDegree_pow_le (p := C (u0 x) + C (u1 x) * X) (n := j - b)
    have hlin : (C (u0 x) + C (u1 x) * X).natDegree ≤ 1 := by
      have ha1 := natDegree_add_le (C (u0 x)) (C (u1 x) * X)
      have ha2 := natDegree_C_mul_le (u1 x) (X : Polynomial F)
      rw [natDegree_C] at ha1
      rw [natDegree_X] at ha2
      omega
    have h3 : (j - b) * (C (u0 x) + C (u1 x) * X).natDegree ≤ j := by
      calc (j - b) * (C (u0 x) + C (u1 x) * X).natDegree
          ≤ (j - b) * 1 := Nat.mul_le_mul_left _ hlin
        _ = j - b := mul_one _
        _ ≤ j := Nat.sub_le j b
    omega
  -- Since `numEq < numEq + 1`, every `(numEq + 1) × (numEq + 1)` minor has duplicate rows, hence `det = 0`.
  have hminor : ∀ rows : Fin (numEq + 1) → Fin numEq, (M.submatrix rows id).det = 0 := by
    intro rows
    have hnotinj : ¬ Function.Injective rows := by
      intro hinj
      have hcard := Fintype.card_le_of_injective rows hinj
      simp at hcard
    unfold Function.Injective at hnotinj
    push Not at hnotinj
    rcases hnotinj with ⟨r1, r2, hreq, hrne⟩
    exact Matrix.det_zero_of_row_eq hrne (funext fun c => by simp [hreq])
  -- Homogeneous Cramer's rule gives a nonzero polynomial kernel vector `v`.
  obtain ⟨v, hv_ne, hv_ker, hv_deg⟩ :=
    exists_poly_kernel_deg_le (Nat.succ_pos numEq) M colDeg hM_deg hminor
  -- Assemble `Q ∈ F[Z][X][Y]`.
  let Q : Polynomial (Polynomial (Polynomial F)) :=
    ∑ col : Fin (numEq + 1),
      C (C (v col) * X ^ (eCol col).1.1) * X ^ (eCol col).1.2
  have hQ_coeff : ∀ j i : ℕ, (Q.coeff j).coeff i =
      if h : (i, j) ∈ Mon then v (eCol.symm ⟨(i, j), h⟩) else 0 := by
    intro j i
    simp only [Q, finset_sum_coeff]
    have hterm : ∀ col : Fin (numEq + 1),
        ((C (C (v col) * X ^ (eCol col).1.1) * X ^ (eCol col).1.2).coeff j).coeff i =
        if (eCol col).1 = (i, j) then v col else 0 := by
      intro col
      rw [coeff_C_mul_X_pow]
      by_cases hj : j = (eCol col).1.2
      · rw [if_pos hj, coeff_C_mul_X_pow]
        by_cases hi : i = (eCol col).1.1
        · rw [if_pos hi]
          have hpair : (eCol col).1 = (i, j) := Prod.ext hi.symm hj.symm
          rw [if_pos hpair]
        · rw [if_neg hi]
          have hpair : (eCol col).1 ≠ (i, j) := fun h => hi (congrArg Prod.fst h).symm
          rw [if_neg hpair]
      · rw [if_neg hj, coeff_zero]
        have hpair : (eCol col).1 ≠ (i, j) := fun h => hj (congrArg Prod.snd h).symm
        rw [if_neg hpair]
    simp_rw [hterm]
    by_cases hmem : (i, j) ∈ Mon
    · rw [dif_pos hmem]
      rw [Finset.sum_eq_single (eCol.symm ⟨(i, j), hmem⟩)]
      · simp
      · intro col _ hne
        have hpne : (eCol col).1 ≠ (i, j) := by
          intro hEq
          apply hne
          apply eCol.injective
          rw [Equiv.apply_symm_apply]
          exact Subtype.ext hEq
        rw [if_neg hpne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [dif_neg hmem]
      refine Finset.sum_eq_zero fun col _ => ?_
      have hpne : (eCol col).1 ≠ (i, j) := fun hEq => hmem (hEq ▸ (eCol col).2)
      rw [if_neg hpne]
  have hQ_ne : Q ≠ 0 := by
    intro h0
    apply hv_ne
    funext col
    have h := congrArg (fun q : Polynomial (Polynomial (Polynomial F)) =>
      (q.coeff (eCol col).1.2).coeff (eCol col).1.1) h0
    dsimp only at h
    rw [coeff_zero, coeff_zero, hQ_coeff, dif_pos (eCol col).2] at h
    simpa using h
  have hQ_mon : ∀ j i, (Q.coeff j).coeff i ≠ 0 → i + k * j < DX_c := by
    intro j i hij
    rw [hQ_coeff] at hij
    by_cases hmem : (i, j) ∈ Mon
    · exact (mem_gsMonomials hk).mp (hMon_sub hmem)
    · rw [dif_neg hmem] at hij
      exact absurd rfl hij
  have hQ_mult : ∀ x ∈ L, ∀ a b : ℕ, a + b < m →
      ((shiftXY (C x) (C (u0 x) + C (u1 x) * X) Q).coeff b).coeff a = 0 := by
    intro x hxL a b hab
    have hab_mem : (a, b) ∈ pairs := by
      simp only [pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      exact ⟨⟨by omega, by omega⟩, hab⟩
    let row : Fin numEq := eRow.symm (⟨x, hxL⟩, ⟨(a, b), hab_mem⟩)
    have hrow_ker := congrFun hv_ker row
    rw [Pi.zero_apply, Matrix.mulVec, dotProduct] at hrow_ker
    rw [coeff_coeff_shiftXY]
    -- Rewrite the double sum over `(Q.support, (Q.coeff j).support)` as a sum over `Fin (numEq + 1)`.
    have hsum_eq : ∑ j ∈ Q.support, ∑ i ∈ (Q.coeff j).support,
        ((Q.coeff j).coeff i) * (i.choose a : Polynomial F) * (j.choose b : Polynomial F) *
          (C x) ^ (i - a) * (C (u0 x) + C (u1 x) * X) ^ (j - b) =
        ∑ col : Fin (numEq + 1), M row col * v col := by
      have hsupp_sub : ∀ j ∈ Q.support, ∀ i ∈ (Q.coeff j).support, (i, j) ∈ Mon := by
        intro j _ i hi
        have hne : (Q.coeff j).coeff i ≠ 0 := mem_support_iff.mp hi
        rw [hQ_coeff] at hne
        by_contra hnot
        rw [dif_neg hnot] at hne
        exact hne rfl
      -- Compare both sides as sums over `p ∈ Mon`!
      have hL_eq : ∑ j ∈ Q.support, ∑ i ∈ (Q.coeff j).support,
          ((Q.coeff j).coeff i) * (i.choose a : Polynomial F) * (j.choose b : Polynomial F) *
            (C x) ^ (i - a) * (C (u0 x) + C (u1 x) * X) ^ (j - b) =
          ∑ p ∈ Mon, ((Q.coeff p.2).coeff p.1) * (p.1.choose a : Polynomial F) *
            (p.2.choose b : Polynomial F) * (C x) ^ (p.1 - a) *
            (C (u0 x) + C (u1 x) * X) ^ (p.2 - b) := by
        let term : ℕ × ℕ → Polynomial F := fun p =>
          ((Q.coeff p.2).coeff p.1) * (p.1.choose a : Polynomial F) *
            (p.2.choose b : Polynomial F) * (C x) ^ (p.1 - a) *
            (C (u0 x) + C (u1 x) * X) ^ (p.2 - b)
        have hterm0 : ∀ p : ℕ × ℕ, (Q.coeff p.2).coeff p.1 = 0 → term p = 0 := by
          intro p hp; simp [term, hp]
        -- Express RHS as a fiberwise sum over `j ∈ Mon.image Prod.snd`, then match with `Q.support`.
        have hQ_j_sub : Q.support ⊆ Mon.image Prod.snd := by
          intro j hj
          have hjne : Q.coeff j ≠ 0 := mem_support_iff.mp hj
          obtain ⟨i, hi⟩ : ∃ i, (Q.coeff j).coeff i ≠ 0 := by
            by_contra hall; push Not at hall
            exact hjne (Polynomial.ext fun i => by simp [hall i])
          exact Finset.mem_image.mpr ⟨(i, j), hsupp_sub j hj i (mem_support_iff.mpr hi), rfl⟩
        rw [Finset.sum_subset hQ_j_sub]
        · rw [← Finset.sum_fiberwise_of_maps_to
            (g := Prod.snd) (s := Mon) (t := Mon.image Prod.snd)
            (fun p hp => Finset.mem_image_of_mem _ hp) term]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hi_sub : (Q.coeff j).support ⊆ (Mon.filter fun p => p.2 = j).image Prod.fst := by
            intro i hi
            by_cases hjQ : j ∈ Q.support
            · exact Finset.mem_image.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨hsupp_sub j hjQ i hi, rfl⟩, rfl⟩
            · have h0 : Q.coeff j = 0 := notMem_support_iff.mp hjQ
              rw [h0, support_zero] at hi
              exact absurd hi (Finset.notMem_empty i)
          rw [Finset.sum_subset hi_sub]
          · have hinj : Set.InjOn Prod.fst (Mon.filter fun p => p.2 = j : Set (ℕ × ℕ)) := by
              rintro ⟨i1, j1⟩ h1 ⟨i2, j2⟩ h2 hEq
              have hj1 : j1 = j := (Finset.mem_filter.mp h1).2
              have hj2 : j2 = j := (Finset.mem_filter.mp h2).2
              exact Prod.ext hEq (hj1.trans hj2.symm)
            rw [Finset.sum_image (fun p1 hp1 p2 hp2 h => hinj hp1 hp2 h)]
            refine Finset.sum_congr rfl fun p hp => ?_
            have hpj : p.2 = j := (Finset.mem_filter.mp hp).2
            simp [term, hpj]
          · intro i _ hi_not
            have h0 : (Q.coeff j).coeff i = 0 := notMem_support_iff.mp hi_not
            simp [h0]
        · intro j _ hj_not
          have h0 : Q.coeff j = 0 := notMem_support_iff.mp hj_not
          simp [h0]
      rw [hL_eq]
      rw [← Finset.sum_coe_sort Mon]
      rw [← Equiv.sum_comp eCol]
      refine Finset.sum_congr rfl fun col _ => ?_
      have heRow_val : eRow row = (⟨x, hxL⟩, ⟨(a, b), hab_mem⟩) := Equiv.apply_symm_apply _ _
      simp only [M, Matrix.of_apply, heRow_val]
      rw [hQ_coeff, dif_pos (eCol col).2, Equiv.symm_apply_apply]
      simp only [map_mul, map_pow, map_natCast]
      ring
    rw [hsum_eq, hrow_ker]
  -- Bound `Q.natDegree ≤ J ≤ m / √ρ`.
  have hQ_Ydeg : (Q.natDegree : ℝ) ≤ (m : ℝ) / Real.sqrt ρ := by
    have hleJ : Q.natDegree ≤ J := by
      refine natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_
      apply Polynomial.ext
      intro i
      rw [coeff_zero, hQ_coeff]
      by_cases hmem : (i, j) ∈ Mon
      · exact absurd (hMon_j_le (i, j) hmem) (not_le.mpr hj)
      · exact dif_neg hmem
    exact le_trans (Nat.cast_le.mpr hleJ) hJ_le_m
  -- Bound `degYZ Q ≤ ∑ p ∈ Mon, p.2 < (m + 1/2)^3 * n / (6 * √ρ)`.
  have hQ_YZdeg : (degYZ Q : ℝ) < ((m : ℝ) + 1 / 2) ^ 3 * (n : ℝ) / (6 * Real.sqrt ρ) := by
    have hsum_colDeg : ∑ col : Fin (numEq + 1), colDeg col = ∑ p ∈ Mon, p.2 := by
      simp only [colDeg]
      rw [← Finset.sum_coe_sort Mon]
      exact Equiv.sum_comp eCol (fun p : Mon => p.1.2)
    have hle_DC : degYZ Q ≤ ∑ p ∈ Mon, p.2 := by
      rw [degYZ_le_iff]
      intro j i hij
      rw [hQ_coeff] at hij
      by_cases hmem : (i, j) ∈ Mon
      · rw [hQ_coeff, dif_pos hmem]
        set col := eCol.symm ⟨(i, j), hmem⟩
        have hcol_j : colDeg col = j := by
          simp [colDeg, col]
        have hv := hv_deg col
        rw [hsum_colDeg, hcol_j] at hv
        have hj_le_sum : j ≤ ∑ p ∈ Mon, p.2 := by
          have := Finset.single_le_sum (f := fun p : ℕ × ℕ => p.2) (fun _ _ => Nat.zero_le _) hmem
          simpa using this
        omega
      · rw [dif_neg hmem] at hij
        exact absurd rfl hij
    exact lt_of_le_of_lt (Nat.cast_le.mpr hle_DC) hDC_lt
  exact ⟨Q, hQ_ne, hQ_mon, hQ_mult, hQ_Ydeg, hQ_YZdeg⟩

/-- Step 2 (BCIKS Section 5.2.2): if `Q(X, Y, Z)` satisfies the Guruswami–Sudan
weighted-degree bound `< DX_c = ⌈DX_real⌉` and multiplicity `≥ m` at `(x, u0 x + u1 x * Z)`
for all `x ∈ L`, and `P_z` (of degree `< k`) agrees with `lineWord u0 u1 z` on at least
`(1 - δ) * |L|` points with `DX_real ≤ m * (1 - δ) * |L|`, then `Q(X, P_z(X), z) = 0`. -/
theorem evalY_evalZ_eq_zero_of_mult [DecidableEq F]
    (L : Finset F) (k m : ℕ) (δ DX_real : ℝ)
    (u0 u1 : F → F) (z : F) (Pz : Polynomial F)
    (hPz_deg : Pz.natDegree < k)
    (hPz_agree : ((L.filter fun x => lineWord u0 u1 z x = Pz.eval x).card : ℝ) ≥
      (1 - δ) * (L.card : ℝ))
    (hDX_le : DX_real ≤ (m : ℝ) * (1 - δ) * (L.card : ℝ))
    (Q : Polynomial (Polynomial (Polynomial F)))
    (hQ_mon : ∀ j i, (Q.coeff j).coeff i ≠ 0 → i + k * j < Nat.ceil DX_real)
    (hQ_mult : ∀ x ∈ L, ∀ a b : ℕ, a + b < m →
      ((shiftXY (C x) (C (u0 x) + C (u1 x) * X) Q).coeff b).coeff a = 0) :
    evalY Pz (evalZ_Y z Q) = 0 := by
  set Fpoly : Polynomial F := evalY Pz (evalZ_Y z Q)
  set Agree : Finset F := L.filter fun x => lineWord u0 u1 z x = Pz.eval x
  -- Show `(X - C x) ^ m ∣ Fpoly` for every `x ∈ Agree`.
  have hdvd_pt : ∀ x ∈ Agree, (X - C x) ^ m ∣ Fpoly := by
    intro x hx
    rw [Finset.mem_filter] at hx
    apply X_sub_C_pow_dvd_evalY_of_shiftXY (evalZ_Y z Q) Pz x m
    intro a b hab
    have hshift := evalZ_Y_shiftXY z x (C (u0 x) + C (u1 x) * X) Q
    have hval : (C (u0 x) + C (u1 x) * X).eval z = Pz.eval x := by
      simp only [eval_add, eval_mul, eval_C, eval_X]
      simpa [lineWord, mul_comm] using hx.2
    rw [← hval, ← hshift]
    have h0 := hQ_mult x hx.1 a b hab
    change ((((shiftXY (C x) (C (u0 x) + C (u1 x) * X) Q).map (evalZ z)).coeff b).coeff a) = 0
    rw [coeff_map]
    change (((shiftXY (C x) (C (u0 x) + C (u1 x) * X) Q).coeff b).map (evalRingHom z)).coeff a = 0
    rw [coeff_map, h0, map_zero]
  -- Product of `(X - C x) ^ m` over `Agree` divides `Fpoly`.
  have hdvd_prod : (∏ x ∈ Agree, (X - C x) ^ m) ∣ Fpoly := by
    refine Finset.prod_dvd_of_coprime ?_ hdvd_pt
    intro x1 _ x2 _ hne
    apply IsCoprime.pow
    have hne' : x1 - x2 ≠ 0 := sub_ne_zero.mpr hne
    refine ⟨-C (x1 - x2)⁻¹, C (x1 - x2)⁻¹, ?_⟩
    calc
      -C (x1 - x2)⁻¹ * (X - C x1) + C (x1 - x2)⁻¹ * (X - C x2)
          = C ((x1 - x2)⁻¹ * (x1 - x2)) := by simp only [map_mul, map_sub]; ring
      _ = 1 := by rw [inv_mul_cancel₀ hne', map_one]
  -- Bound `Fpoly.natDegree < Nat.ceil DX_real`.
  have hF_deg : Fpoly.natDegree < Nat.ceil DX_real ∨ Fpoly = 0 := by
    by_cases h0 : Fpoly = 0
    · exact Or.inr h0
    · left
      -- Expand `Fpoly = ∑ j ∈ (evalZ_Y z Q).support, ...`.
      have hF_eq : Fpoly = ∑ j ∈ Q.support, ∑ i ∈ (Q.coeff j).support,
          C (((Q.coeff j).coeff i).eval z) * X ^ i * Pz ^ j := by
        simp only [Fpoly]
        conv_lhs => rw [Q.as_sum_support_C_mul_X_pow]
        rw [map_sum, map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        conv_lhs => rw [(Q.coeff j).as_sum_support_C_mul_X_pow]
        rw [map_mul, map_pow, map_sum, map_sum, Finset.sum_mul, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [evalZ_Y, evalZ, evalY]
      rw [hF_eq]
      by_contra hge
      have hceil_le : Nat.ceil DX_real ≤ (∑ j ∈ Q.support, ∑ i ∈ (Q.coeff j).support,
          C (((Q.coeff j).coeff i).eval z) * X ^ i * Pz ^ j).natDegree := by omega
      have hbound : (∑ j ∈ Q.support, ∑ i ∈ (Q.coeff j).support,
          C (((Q.coeff j).coeff i).eval z) * X ^ i * Pz ^ j).natDegree < Nat.ceil DX_real := by
        have hpos : 0 < Nat.ceil DX_real := by
          by_contra h0c
          have h0c' : Nat.ceil DX_real = 0 := by omega
          apply h0
          rw [hF_eq]
          refine Finset.sum_eq_zero fun j hj => Finset.sum_eq_zero fun i hi => ?_
          have := hQ_mon j i (mem_support_iff.mp hi)
          omega
        refine lt_of_le_of_lt (natDegree_sum_le _ _) ?_
        rw [Finset.fold_max_lt]
        refine ⟨hpos, fun j hj => ?_⟩
        refine lt_of_le_of_lt (natDegree_sum_le _ _) ?_
        rw [Finset.fold_max_lt]
        refine ⟨hpos, fun i hi => ?_⟩
        have hlt_mon : i + k * j < Nat.ceil DX_real := hQ_mon j i (mem_support_iff.mp hi)
        have h1 := natDegree_mul_le (p := C (((Q.coeff j).coeff i).eval z) * X ^ i) (q := Pz ^ j)
        have h2 := natDegree_C_mul_le (((Q.coeff j).coeff i).eval z) (X ^ i : Polynomial F)
        have h3 := natDegree_pow_le (p := Pz) (n := j)
        rw [natDegree_X_pow] at h2
        have h4 : j * Pz.natDegree ≤ k * j := by nlinarith
        dsimp only [Function.comp_apply]
        omega
      omega
  rcases hF_deg with hlt | h0
  · by_contra hFne
    have hprod_deg : (∏ x ∈ Agree, (X - C x) ^ m).natDegree = m * Agree.card := by
      have hmonic : ∀ x ∈ Agree, ((X - C x : Polynomial F) ^ m).Monic :=
        fun x _ => (monic_X_sub_C x).pow m
      rw [natDegree_prod_of_monic _ _ hmonic]
      simp [mul_comm]
    have hle := Polynomial.natDegree_le_of_dvd hdvd_prod hFne
    rw [hprod_deg] at hle
    have hlt_real : (Fpoly.natDegree : ℝ) < DX_real := (Nat.lt_ceil).mp hlt
    have hm_le_F : ((m * Agree.card : ℕ) : ℝ) ≤ (Fpoly.natDegree : ℝ) := by exact_mod_cast hle
    push_cast at hm_le_F
    have h1 : (m : ℝ) * ((1 - δ) * (L.card : ℝ)) ≤ (m : ℝ) * (Agree.card : ℝ) :=
      mul_le_mul_of_nonneg_left hPz_agree (Nat.cast_nonneg m)
    linarith
  · exact h0

end Interpolation

end RsProximity
