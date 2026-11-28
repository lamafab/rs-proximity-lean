import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.Data.Real.Basic

-- ============================================================================
-- The Polishchuk–Spielman bivariate quotient lemma (BCIKS Lemma 4.3)
-- ============================================================================
--
-- Bivariate polynomials `F[Z][X]` (represented as `Polynomial (Polynomial F)`,
-- outer variable `X`, inner variable `Z`), the variable-swap automorphism,
-- `X`- and `Z`-degrees, and the degree-bounded Polishchuk–Spielman lemma
-- (Ben-Sasson et al., ePrint 2020/654, Lemma 4.3 / Appendix D).
--
-- Dependencies: Mathlib only.
-- Consumer: BCIKS.UniqueDecodingCA uses `polishchuk_spielman` to divide the
-- Berlekamp–Welch bivariate polynomials in the unique-decoding regime.
--
-- Part of the RsProximity library.

namespace RsProximity

open Polynomial

section Bivariate

variable {F : Type*} [Field F]

/-- Swap the outer variable `X` and inner variable `Z` of `F[Z][X]`. -/
noncomputable def swapVarHom : (Polynomial (Polynomial F)) →+* (Polynomial (Polynomial F)) :=
  Polynomial.eval₂RingHom (Polynomial.mapRingHom Polynomial.C) (Polynomial.C Polynomial.X)

@[simp]
lemma swapVarHom_C (p : Polynomial F) : swapVarHom (C p) = p.map C := by
  simp [swapVarHom]

@[simp]
lemma swapVarHom_X : swapVarHom (X : Polynomial (Polynomial F)) = C X := by
  simp [swapVarHom]

lemma swapVarHom_comp_self :
    (swapVarHom (F := F)).comp swapVarHom = RingHom.id _ := by
  apply Polynomial.ringHom_ext'
  · apply Polynomial.ringHom_ext'
    · ext a
      simp [swapVarHom]
    · simp [swapVarHom]
  · simp [swapVarHom]

/-- Variable-swap ring automorphism on `F[Z][X]`. -/
noncomputable def swapVar : (Polynomial (Polynomial F)) ≃+* (Polynomial (Polynomial F)) :=
  RingEquiv.ofRingHom swapVarHom swapVarHom swapVarHom_comp_self swapVarHom_comp_self

@[simp]
lemma swapVar_C (p : Polynomial F) : swapVar (C p) = p.map C := swapVarHom_C p

@[simp]
lemma swapVar_X : swapVar (X : Polynomial (Polynomial F)) = C X := swapVarHom_X

@[simp]
lemma swapVar_swapVar (P : Polynomial (Polynomial F)) : swapVar (swapVar P) = P :=
  RingHom.congr_fun swapVarHom_comp_self P

/-- Substituting `z : F` for the inner variable `Z` in `F[Z][X]`, leaving `F[X]`. -/
noncomputable def evalZ (z : F) : (Polynomial (Polynomial F)) →+* Polynomial F :=
  Polynomial.mapRingHom (Polynomial.evalRingHom z)

/-- Substituting `x : F` for the outer variable `X` in `F[Z][X]`, leaving `F[Z]`. -/
noncomputable def evalX (x : F) : (Polynomial (Polynomial F)) →+* Polynomial F :=
  Polynomial.eval₂RingHom (RingHom.id (Polynomial F)) (Polynomial.C x)

@[simp]
lemma evalZ_C (z : F) (p : Polynomial F) : evalZ z (C p) = C (p.eval z) := by
  simp [evalZ]

@[simp]
lemma evalZ_X (z : F) : evalZ z (X : Polynomial (Polynomial F)) = X := by
  simp [evalZ]

@[simp]
lemma evalX_C (x : F) (p : Polynomial F) : evalX x (C p) = p := by
  simp [evalX]

@[simp]
lemma evalX_X (x : F) : evalX x (X : Polynomial (Polynomial F)) = C x := by
  simp [evalX]

lemma evalZ_swapVar (x : F) (P : Polynomial (Polynomial F)) :
    evalZ x (swapVar P) = evalX x P := by
  change (evalZ x).comp swapVarHom P = evalX x P
  congr 1
  apply Polynomial.ringHom_ext'
  · apply Polynomial.ringHom_ext'
    · ext a; simp [evalZ, evalX, swapVarHom]
    · simp [evalZ, evalX, swapVarHom]
  · simp [evalZ, evalX, swapVarHom]

lemma evalX_swapVar (z : F) (P : Polynomial (Polynomial F)) :
    evalX z (swapVar P) = evalZ z P := by
  simpa [swapVar_swapVar] using (evalZ_swapVar z (swapVar P)).symm

lemma coeff_coeff_swapVar (P : Polynomial (Polynomial F)) (i j : ℕ) :
    ((swapVar P).coeff j).coeff i = (P.coeff i).coeff j := by
  induction P using Polynomial.induction_on' generalizing i j with
  | add p q hp hq =>
    simp [map_add, hp, hq]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, swapVar_C, swapVar_X, ← C_pow]
    rw [mul_comm, coeff_C_mul, coeff_map, coeff_C_mul_X_pow]
    by_cases h : i = n
    · subst h
      simp [coeff_X_pow]
    · simp [h, coeff_X_pow]

/-- Degree in the outer variable `X` of `P ∈ F[Z][X]`. -/
noncomputable def degX (P : Polynomial (Polynomial F)) : ℕ := P.natDegree

/-- Degree in the inner variable `Z` of `P ∈ F[Z][X]`. -/
noncomputable def degZ (P : Polynomial (Polynomial F)) : ℕ := (swapVar P).natDegree

lemma degX_swapVar (P : Polynomial (Polynomial F)) : degX (swapVar P) = degZ P := rfl

lemma degZ_swapVar (P : Polynomial (Polynomial F)) : degZ (swapVar P) = degX P := by
  simp [degZ, degX]

lemma degZ_le_iff (P : Polynomial (Polynomial F)) (d : ℕ) :
    degZ P ≤ d ↔ ∀ i, (P.coeff i).natDegree ≤ d := by
  constructor
  · intro h i
    refine natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_
    rw [← coeff_coeff_swapVar]
    have h0 : (swapVar P).coeff j = 0 := coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt h hj)
    rw [h0, coeff_zero]
  · intro h
    refine natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_
    ext i
    rw [coeff_coeff_swapVar, coeff_zero]
    exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (h i) hj)

lemma degX_mul {P Q : Polynomial (Polynomial F)} (hP : P ≠ 0) (hQ : Q ≠ 0) :
    degX (P * Q) = degX P + degX Q :=
  natDegree_mul hP hQ

lemma degZ_mul {P Q : Polynomial (Polynomial F)} (hP : P ≠ 0) (hQ : Q ≠ 0) :
    degZ (P * Q) = degZ P + degZ Q := by
  simp only [degZ, map_mul]
  exact natDegree_mul (map_ne_zero_iff _ swapVar.injective |>.mpr hP)
    (map_ne_zero_iff _ swapVar.injective |>.mpr hQ)

lemma card_evalX_eq_zero_le [DecidableEq F] (G : Polynomial (Polynomial F)) (hG : G ≠ 0)
    (S : Finset F) :
    (S.filter fun x => evalX x G = 0).card ≤ degX G := by
  have hswap_ne : swapVar G ≠ 0 := by
    intro h0
    exact hG (swapVar.injective (by simpa using h0))
  obtain ⟨j, hj⟩ : ∃ j, (swapVar G).coeff j ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hswap_ne (Polynomial.ext fun j => by simp [hall j])
  set g : Polynomial F := (swapVar G).coeff j
  have hg_deg : g.natDegree ≤ degX G := by
    have hle : degZ (swapVar G) ≤ degX G := by rw [degZ_swapVar]
    exact (degZ_le_iff (swapVar G) (degX G)).mp hle j
  refine (Finset.card_le_card ?_).trans
    ((Multiset.toFinset_card_le _).trans ((card_roots' g).trans hg_deg))
  intro x hx
  rw [Finset.mem_filter] at hx
  rw [Multiset.mem_toFinset, mem_roots hj, IsRoot.def]
  have h1 : evalZ x (swapVar G) = 0 := by rw [evalZ_swapVar]; exact hx.2
  have h2 := congrArg (fun p : Polynomial F => p.coeff j) h1
  simpa [evalZ, g] using h2

lemma card_evalZ_eq_zero_le [DecidableEq F] (G : Polynomial (Polynomial F)) (hG : G ≠ 0)
    (S : Finset F) :
    (S.filter fun z => evalZ z G = 0).card ≤ degZ G := by
  have hswap_ne : swapVar G ≠ 0 := by
    intro h0
    exact hG (swapVar.injective (by simpa using h0))
  have h := card_evalX_eq_zero_le (swapVar G) hswap_ne S
  simpa [evalX_swapVar, degX_swapVar] using h

end Bivariate

section ResultantBounds

variable {F : Type*} [Field F]

/-- If `B(X, z) = P(X) * A(X, z)` with `deg P ≤ bX - aX` and `degX A ≤ aX`,
then `(Z - z) ^ aX` divides `resultant A B aX bX` in `F[Z]`. -/
lemma X_sub_C_pow_dvd_resultant
    (A B : Polynomial (Polynomial F)) (aX bX : ℕ)
    (hA : A.natDegree ≤ aX) (hab : aX ≤ bX)
    (z : F) (P : Polynomial F) (hP : P.natDegree ≤ bX - aX)
    (heval : evalZ z B = P * evalZ z A) :
    (X - C z) ^ aX ∣ Polynomial.resultant A B aX bX := by
  let P' : Polynomial (Polynomial F) := P.map C
  have hP'_deg : (-P').natDegree + aX ≤ bX := by
    rw [natDegree_neg]
    have h1 : P'.natDegree ≤ P.natDegree := natDegree_map_le
    omega
  set B' : Polynomial (Polynomial F) := B + A * (-P')
  have hres_eq : Polynomial.resultant A B' aX bX = Polynomial.resultant A B aX bX :=
    Polynomial.resultant_add_mul_right A B (-P') aX bX hP'_deg hA
  have hB'_eval : evalZ z B' = 0 := by
    have hP'_eval : evalZ z P' = P := by
      change (P.map C).map (evalRingHom z) = P
      rw [Polynomial.map_map]
      have hcomp : (evalRingHom z).comp C = RingHom.id F := by
        ext a; simp
      rw [hcomp, Polynomial.map_id]
    simp only [B', map_add, map_mul, map_neg, hP'_eval, heval]
    ring
  have hdvd_coeff : ∀ i : ℕ, (X - C z) ∣ B'.coeff i := by
    intro i
    rw [dvd_iff_isRoot, IsRoot.def]
    have h := congrArg (fun p : Polynomial F => p.coeff i) hB'_eval
    simpa [evalZ] using h
  choose q hq using hdvd_coeff
  let B'' : Polynomial (Polynomial F) :=
    ∑ i ∈ B'.support, monomial i (q i)
  have hB'_eq : B' = C (X - C z) * B'' := by
    apply Polynomial.ext
    intro i
    rw [coeff_C_mul]
    simp only [B'', finset_sum_coeff, coeff_monomial]
    by_cases hi : i ∈ B'.support
    · rw [Finset.sum_eq_single i]
      · simp [hq i]
      · intro j _ hji; simp [hji]
      · intro h; exact absurd hi h
    · rw [Finset.sum_eq_zero]
      · rw [mul_zero]; exact (notMem_support_iff (p := B')).mp hi
      · intro j hj
        have hji : j ≠ i := fun h => hi (h ▸ hj)
        simp [hji]
  rw [← hres_eq, hB'_eq, Polynomial.resultant_C_mul_right]
  exact dvd_mul_right _ _

/-- `degZ (resultant A B aX bX) ≤ aX * bZ + aZ * bX`. -/
lemma natDegree_resultant_le
    (A B : Polynomial (Polynomial F)) (aX bX aZ bZ : ℕ)
    (hAZ : degZ A ≤ aZ) (hBZ : degZ B ≤ bZ) :
    (Polynomial.resultant A B aX bX).natDegree ≤ aX * bZ + aZ * bX := by
  classical
  have hAcoeff : ∀ i, (A.coeff i).natDegree ≤ aZ := (degZ_le_iff A aZ).mp hAZ
  have hBcoeff : ∀ i, (B.coeff i).natDegree ≤ bZ := (degZ_le_iff B bZ).mp hBZ
  rw [Polynomial.resultant, Matrix.det_apply]
  refine (natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun σ _ => ?_⟩
  have hsmul : (Equiv.Perm.sign σ •
      ∏ i : Fin (aX + bX), A.sylvester B aX bX (σ i) i).natDegree ≤
      (∏ i : Fin (aX + bX), A.sylvester B aX bX (σ i) i).natDegree := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1
    · rw [h1, one_smul]
    · rw [h1, Units.neg_smul, one_smul, natDegree_neg]
  refine hsmul.trans ((natDegree_prod_le _ _).trans ?_)
  have hcol : ∀ j : Fin (aX + bX),
      (A.sylvester B aX bX (σ j) j).natDegree ≤
        if (j : ℕ) < aX then bZ else aZ := by
    intro j
    induction j using Fin.addCases with
    | left j₁ =>
      simp only [Fin.val_castAdd, j₁.isLt, ↓reduceIte, Polynomial.sylvester,
        Matrix.of_apply, Fin.addCases_left]
      split_ifs
      · exact hBcoeff _
      · simp
    | right j₁ =>
      have hnot : ¬ (aX + (j₁ : ℕ) < aX) := by omega
      simp only [Fin.val_natAdd, hnot, ↓reduceIte, Polynomial.sylvester,
        Matrix.of_apply, Fin.addCases_right]
      split_ifs
      · exact hAcoeff _
      · simp
  calc
    ∑ j : Fin (aX + bX), (A.sylvester B aX bX (σ j) j).natDegree
        ≤ ∑ j : Fin (aX + bX), (if (j : ℕ) < aX then bZ else aZ) :=
          Finset.sum_le_sum fun j _ => hcol j
    _ = aX * bZ + aZ * bX := by
          rw [Fin.sum_univ_add]
          have hL : ∑ j : Fin aX, (if (j.castAdd bX : ℕ) < aX then bZ else aZ) = aX * bZ := by
            simp
          have hR : ∑ j : Fin bX, (if (j.natAdd aX : ℕ) < aX then bZ else aZ) = aZ * bX := by
            simp [mul_comm]
          rw [hL, hR]

/-- Coprime polynomials in `F[Z][X]` remain coprime in `RatFunc F[X]`. -/
lemma isCoprime_map_ratFunc_of_isRelPrime
    {A B : Polynomial (Polynomial F)} (hAB : IsRelPrime A B) :
    IsCoprime (A.map (algebraMap (Polynomial F) (RatFunc F)))
      (B.map (algebraMap (Polynomial F) (RatFunc F))) := by
  classical
  let ι := algebraMap (Polynomial F) (RatFunc F)
  let g := EuclideanDomain.gcd (A.map ι) (B.map ι)
  have hgA : g ∣ A.map ι := EuclideanDomain.gcd_dvd_left _ _
  have hgB : g ∣ B.map ι := EuclideanDomain.gcd_dvd_right _ _
  have hg_unit : IsUnit g := by
    by_contra hnot
    let h0 : Polynomial (Polynomial F) :=
      IsLocalization.integerNormalization (nonZeroDivisors (Polynomial F)) g
    obtain ⟨c, hc_nzd, hh0_smul⟩ :=
      IsLocalization.integerNormalization_spec (nonZeroDivisors (Polynomial F)) g
    have hh0_eq : h0.map ι = C (ι c) * g := by
      simpa only [Algebra.smul_def, Polynomial.algebraMap_apply, ι, h0] using hh0_smul
    let h := h0.primPart
    have hh_prim : h.IsPrimitive := h0.isPrimitive_primPart
    have hc_ne : ι c ≠ 0 := by
      intro h0c
      have hc0 : c = 0 := (FaithfulSMul.algebraMap_injective (Polynomial F) (RatFunc F))
        (by simpa [ι] using h0c)
      exact mem_nonZeroDivisors_iff_ne_zero.mp hc_nzd hc0
    have hh0_ne : h0 ≠ 0 := by
      intro hz
      rw [hz, Polynomial.map_zero] at hh0_eq
      have hg0 : g = 0 := by
        have hCne : (C (ι c) : Polynomial (RatFunc F)) ≠ 0 := by simpa using hc_ne
        exact (mul_eq_zero.mp hh0_eq.symm).resolve_left hCne
      have hA0 : A.map ι = 0 := zero_dvd_iff.mp (hg0 ▸ hgA)
      have hB0 : B.map ι = 0 := zero_dvd_iff.mp (hg0 ▸ hgB)
      have hA0' : A = 0 := by
        apply Polynomial.map_injective ι (FaithfulSMul.algebraMap_injective _ _)
        simpa using hA0
      have hB0' : B = 0 := by
        apply Polynomial.map_injective ι (FaithfulSMul.algebraMap_injective _ _)
        simpa using hB0
      subst hA0' hB0'
      have : IsUnit (0 : Polynomial (Polynomial F)) := hAB (dvd_refl 0) (dvd_refl 0)
      exact not_isUnit_zero this
    have hcont_ne : ι h0.content ≠ 0 := by
      intro h0c
      have hc0 : h0.content = 0 := (FaithfulSMul.algebraMap_injective _ _)
        (by simpa [ι] using h0c)
      exact hh0_ne (Polynomial.content_eq_zero_iff.mp hc0)
    have hmap_h_eq : h.map ι = C ((ι h0.content)⁻¹ * ι c) * g := by
      have h1 : h0 = C h0.content * h := h0.eq_C_content_mul_primPart
      have h2 := congrArg (Polynomial.map ι) h1
      rw [Polynomial.map_mul, Polynomial.map_C, hh0_eq] at h2
      calc
        h.map ι = C (ι h0.content)⁻¹ * (C (ι h0.content) * h.map ι) := by
          rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ hcont_ne, map_one, one_mul]
        _ = C (ι h0.content)⁻¹ * (C (ι c) * g) := by rw [← h2]
        _ = C ((ι h0.content)⁻¹ * ι c) * g := by rw [← mul_assoc, ← C_mul]
    have hu_coeff : IsUnit (C ((ι h0.content)⁻¹ * ι c) : Polynomial (RatFunc F)) :=
      isUnit_C.mpr (IsUnit.mk0 _ (mul_ne_zero (inv_ne_zero hcont_ne) hc_ne))
    have hh_dvd_Amap : h.map ι ∣ A.map ι := by
      rw [hmap_h_eq]
      exact (IsUnit.mul_left_dvd hu_coeff).mpr hgA
    have hh_dvd_Bmap : h.map ι ∣ B.map ι := by
      rw [hmap_h_eq]
      exact (IsUnit.mul_left_dvd hu_coeff).mpr hgB
    have hdvd_of_map : ∀ P : Polynomial (Polynomial F), h.map ι ∣ P.map ι → h ∣ P := by
      intro P hPmap
      by_cases hP0 : P = 0
      · rw [hP0]; exact dvd_zero h
      have hPc_ne : ι P.content ≠ 0 := by
        intro h0c
        have hc0 : P.content = 0 := (FaithfulSMul.algebraMap_injective _ _)
          (by simpa [ι] using h0c)
        exact hP0 (Polynomial.content_eq_zero_iff.mp hc0)
      have hPmap' : h.map ι ∣ P.primPart.map ι := by
        have h1 := congrArg (Polynomial.map ι) P.eq_C_content_mul_primPart
        rw [Polynomial.map_mul, Polynomial.map_C] at h1
        rw [h1] at hPmap
        exact (IsUnit.dvd_mul_left (isUnit_C.mpr (IsUnit.mk0 _ hPc_ne))).mp hPmap
      have h1 : h ∣ P.primPart :=
        hh_prim.dvd_of_fraction_map_dvd_fraction_map P.isPrimitive_primPart hPmap'
      rw [P.eq_C_content_mul_primPart]
      exact dvd_mul_of_dvd_right h1 _
    have hh_dvd_A : h ∣ A := hdvd_of_map A hh_dvd_Amap
    have hh_dvd_B : h ∣ B := hdvd_of_map B hh_dvd_Bmap
    have hh_unit : IsUnit h := hAB hh_dvd_A hh_dvd_B
    have hhmap_unit : IsUnit (h.map ι) := hh_unit.map (Polynomial.mapRingHom ι)
    rw [hmap_h_eq, IsUnit.mul_iff] at hhmap_unit
    exact hnot hhmap_unit.2
  obtain ⟨u, hu⟩ := hg_unit
  have hab := EuclideanDomain.gcd_eq_gcd_ab (A.map ι) (B.map ι)
  refine ⟨EuclideanDomain.gcdA (A.map ι) (B.map ι) * ↑u⁻¹,
    EuclideanDomain.gcdB (A.map ι) (B.map ι) * ↑u⁻¹, ?_⟩
  calc
    EuclideanDomain.gcdA (A.map ι) (B.map ι) * ↑u⁻¹ * A.map ι +
        EuclideanDomain.gcdB (A.map ι) (B.map ι) * ↑u⁻¹ * B.map ι
        = (A.map ι * EuclideanDomain.gcdA (A.map ι) (B.map ι) +
            B.map ι * EuclideanDomain.gcdB (A.map ι) (B.map ι)) * ↑u⁻¹ := by ring
    _ = g * ↑u⁻¹ := by rw [← hab]
    _ = 1 := by rw [← hu]; simp

/-- If `A, B ∈ F[Z][X]` are nonzero, coprime, have `degX A ≤ aX`, `degX B ≤ bX`,
and at least one degree bound is tight, then `resultant A B aX bX ≠ 0`. -/
lemma resultant_ne_zero_of_isRelPrime
    {A B : Polynomial (Polynomial F)} (hA0 : A ≠ 0) (hB0 : B ≠ 0)
    (hAB : IsRelPrime A B) {aX bX : ℕ}
    (hA : A.natDegree ≤ aX) (hB : B.natDegree ≤ bX)
    (htight : A.natDegree = aX ∨ B.natDegree = bX) :
    Polynomial.resultant A B aX bX ≠ 0 := by
  let ι := algebraMap (Polynomial F) (RatFunc F)
  have hι_inj : Function.Injective ι := FaithfulSMul.algebraMap_injective _ _
  have hcop : IsCoprime (A.map ι) (B.map ι) := isCoprime_map_ratFunc_of_isRelPrime hAB
  have hres_nat_ne : Polynomial.resultant A B A.natDegree B.natDegree ≠ 0 := by
    intro h0
    have hmap0 : Polynomial.resultant (A.map ι) (B.map ι)
        (A.map ι).natDegree (B.map ι).natDegree = 0 := by
      rw [natDegree_map_eq_of_injective hι_inj, natDegree_map_eq_of_injective hι_inj,
        Polynomial.resultant_map_map, h0, map_zero]
    have hiff := (Polynomial.resultant_eq_zero_iff (f := A.map ι) (g := B.map ι)).mp hmap0
    exact hiff.2 hcop
  rcases htight with hAeq | hBeq
  · have hsum : B.natDegree + (bX - B.natDegree) = bX := Nat.add_sub_of_le hB
    rw [← hAeq, ← hsum, Polynomial.resultant_add_right_deg A B A.natDegree B.natDegree
      (bX - B.natDegree) le_rfl]
    refine mul_ne_zero (pow_ne_zero _ ?_) hres_nat_ne
    exact leadingCoeff_ne_zero.mpr hA0
  · have hsum : A.natDegree + (aX - A.natDegree) = aX := Nat.add_sub_of_le hA
    rw [← hBeq, ← hsum, Polynomial.resultant_add_left_deg A B A.natDegree B.natDegree
      (aX - A.natDegree) le_rfl]
    refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
      (pow_ne_zero _ ?_)) hres_nat_ne
    exact leadingCoeff_ne_zero.mpr hB0

end ResultantBounds

section PolishchukSpielman

variable {F : Type*} [Field F]

/-- Core coprime case of Polishchuk–Spielman: if `A, B ∈ F[Z][X]` are nonzero,
coprime, have tight bounds in `X` and `Z`, and satisfy the degree-bounded
specialization hypotheses with `bX / nX + bZ / nZ < 1`, then `aX = 0` and `aZ = 0`. -/
private lemma polishchuk_spielman_coprime [DecidableEq F]
    (A B : Polynomial (Polynomial F))
    (hA0 : A ≠ 0) (hB0 : B ≠ 0) (hAB : IsRelPrime A B)
    (aX bX aZ bZ : ℕ)
    (haX : degX A ≤ aX) (hbX : degX B ≤ bX) (habX : aX ≤ bX)
    (haZ : degZ A ≤ aZ) (hbZ : degZ B ≤ bZ) (habZ : aZ ≤ bZ)
    (htightX : degX A = aX ∨ degX B = bX)
    (htightZ : degZ A = aZ ∨ degZ B = bZ)
    (SX SZ : Finset F) (hSX : 0 < SX.card) (hSZ : 0 < SZ.card)
    (hXspec : ∀ x ∈ SX, ∃ P : Polynomial F, P.natDegree ≤ bZ - aZ ∧
      evalX x B = P * evalX x A)
    (hZspec : ∀ z ∈ SZ, ∃ P : Polynomial F, P.natDegree ≤ bX - aX ∧
      evalZ z B = P * evalZ z A)
    (hfrac : (bX : ℝ) / SX.card + (bZ : ℝ) / SZ.card < 1) :
    aX = 0 ∧ aZ = 0 := by
  let D : ℕ := aX * bZ + aZ * bX
  have hXbound : aX * SZ.card ≤ D := by
    let RX : Polynomial F := Polynomial.resultant A B aX bX
    have hRX_ne : RX ≠ 0 :=
      resultant_ne_zero_of_isRelPrime hA0 hB0 hAB haX hbX htightX
    have hRX_deg : RX.natDegree ≤ D := natDegree_resultant_le A B aX bX aZ bZ haZ hbZ
    have hRX_dvd : (∏ z ∈ SZ, (X - C z) ^ aX) ∣ RX := by
      refine Finset.prod_dvd_of_coprime ?_ ?_
      · intro z1 _ z2 _ hne
        apply IsCoprime.pow
        have hne' : z1 - z2 ≠ 0 := sub_ne_zero.mpr hne
        refine ⟨-C (z1 - z2)⁻¹, C (z1 - z2)⁻¹, ?_⟩
        calc
          -C (z1 - z2)⁻¹ * (X - C z1) + C (z1 - z2)⁻¹ * (X - C z2)
              = C ((z1 - z2)⁻¹ * (z1 - z2)) := by simp only [map_mul, map_sub]; ring
          _ = 1 := by rw [inv_mul_cancel₀ hne', map_one]
      · intro z hz
        obtain ⟨P, hPdeg, hPeq⟩ := hZspec z hz
        exact X_sub_C_pow_dvd_resultant A B aX bX haX habX z P hPdeg hPeq
    have hprod_deg : (∏ z ∈ SZ, (X - C z) ^ aX).natDegree = aX * SZ.card := by
      have hmonic : ∀ z ∈ SZ, ((X - C z : Polynomial F) ^ aX).Monic :=
        fun z _ => (monic_X_sub_C z).pow aX
      rw [natDegree_prod_of_monic _ _ hmonic]
      simp [mul_comm]
    have hle := Polynomial.natDegree_le_of_dvd hRX_dvd hRX_ne
    omega
  have hZbound : aZ * SX.card ≤ D := by
    let RZ : Polynomial F := Polynomial.resultant (swapVar A) (swapVar B) aZ bZ
    have hA0' : swapVar A ≠ 0 := (map_ne_zero_iff _ swapVar.injective).mpr hA0
    have hB0' : swapVar B ≠ 0 := (map_ne_zero_iff _ swapVar.injective).mpr hB0
    have hAB' : IsRelPrime (swapVar A) (swapVar B) := by
      intro d hdA hdB
      have hdA' : swapVar d ∣ A := by
        simpa [swapVar_swapVar] using map_dvd swapVar.toRingHom hdA
      have hdB' : swapVar d ∣ B := by
        simpa [swapVar_swapVar] using map_dvd swapVar.toRingHom hdB
      have hu : IsUnit (swapVar d) := hAB hdA' hdB'
      simpa [swapVar_swapVar] using hu.map swapVar.toRingHom
    have hRZ_ne : RZ ≠ 0 :=
      resultant_ne_zero_of_isRelPrime hA0' hB0' hAB' haZ hbZ htightZ
    have hRZ_deg : RZ.natDegree ≤ D := by
      have h := natDegree_resultant_le (swapVar A) (swapVar B) aZ bZ aX bX
        (by rw [degZ_swapVar]; exact haX) (by rw [degZ_swapVar]; exact hbX)
      simpa only [RZ, D, add_comm] using h
    have hRZ_dvd : (∏ x ∈ SX, (X - C x) ^ aZ) ∣ RZ := by
      refine Finset.prod_dvd_of_coprime ?_ ?_
      · intro x1 _ x2 _ hne
        apply IsCoprime.pow
        have hne' : x1 - x2 ≠ 0 := sub_ne_zero.mpr hne
        refine ⟨-C (x1 - x2)⁻¹, C (x1 - x2)⁻¹, ?_⟩
        calc
          -C (x1 - x2)⁻¹ * (X - C x1) + C (x1 - x2)⁻¹ * (X - C x2)
              = C ((x1 - x2)⁻¹ * (x1 - x2)) := by simp only [map_mul, map_sub]; ring
          _ = 1 := by rw [inv_mul_cancel₀ hne', map_one]
      · intro x hx
        obtain ⟨P, hPdeg, hPeq⟩ := hXspec x hx
        have hPeq' : evalZ x (swapVar B) = P * evalZ x (swapVar A) := by
          simpa [evalZ_swapVar] using hPeq
        exact X_sub_C_pow_dvd_resultant (swapVar A) (swapVar B) aZ bZ haZ habZ x P hPdeg hPeq'
    have hprod_deg : (∏ x ∈ SX, (X - C x) ^ aZ).natDegree = aZ * SX.card := by
      have hmonic : ∀ x ∈ SX, ((X - C x : Polynomial F) ^ aZ).Monic :=
        fun x _ => (monic_X_sub_C x).pow aZ
      rw [natDegree_prod_of_monic _ _ hmonic]
      simp [mul_comm]
    have hle := Polynomial.natDegree_le_of_dvd hRZ_dvd hRZ_ne
    omega
  have hD0 : D = 0 := by
    by_contra hDne
    have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hDne
    have hSXpos : (0 : ℝ) < (SX.card : ℝ) := by exact_mod_cast hSX
    have hSZpos : (0 : ℝ) < (SZ.card : ℝ) := by exact_mod_cast hSZ
    have hX_R : (aX : ℝ) * (SZ.card : ℝ) ≤ (D : ℝ) := by exact_mod_cast hXbound
    have hZ_R : (aZ : ℝ) * (SX.card : ℝ) ≤ (D : ℝ) := by exact_mod_cast hZbound
    have h1 : (aX : ℝ) * (bZ : ℝ) ≤ ((bZ : ℝ) / (SZ.card : ℝ)) * (D : ℝ) := by
      have hdiv : (aX : ℝ) ≤ (D : ℝ) / (SZ.card : ℝ) := (le_div_iff₀ hSZpos).mpr hX_R
      calc
        (aX : ℝ) * (bZ : ℝ) ≤ ((D : ℝ) / (SZ.card : ℝ)) * (bZ : ℝ) :=
          mul_le_mul_of_nonneg_right hdiv (Nat.cast_nonneg bZ)
        _ = ((bZ : ℝ) / (SZ.card : ℝ)) * (D : ℝ) := by ring
    have h2 : (aZ : ℝ) * (bX : ℝ) ≤ ((bX : ℝ) / (SX.card : ℝ)) * (D : ℝ) := by
      have hdiv : (aZ : ℝ) ≤ (D : ℝ) / (SX.card : ℝ) := (le_div_iff₀ hSXpos).mpr hZ_R
      calc
        (aZ : ℝ) * (bX : ℝ) ≤ ((D : ℝ) / (SX.card : ℝ)) * (bX : ℝ) :=
          mul_le_mul_of_nonneg_right hdiv (Nat.cast_nonneg bX)
        _ = ((bX : ℝ) / (SX.card : ℝ)) * (D : ℝ) := by ring
    have hD_eq : (D : ℝ) = (aX : ℝ) * (bZ : ℝ) + (aZ : ℝ) * (bX : ℝ) := by
      simp only [D]; push_cast; ring
    nlinarith
  have haX0 : aX = 0 := by
    have : aX * SZ.card = 0 := by omega
    exact (Nat.mul_eq_zero.mp this).resolve_right (Nat.ne_of_gt hSZ)
  have haZ0 : aZ = 0 := by
    have : aZ * SX.card = 0 := by omega
    exact (Nat.mul_eq_zero.mp this).resolve_right (Nat.ne_of_gt hSX)
  exact ⟨haX0, haZ0⟩

/-- The Polishchuk–Spielman lemma (BCIKS Lemma 4.3 / Appendix D):
if `A, B ∈ F[Z][X]` satisfy the degree bounds and specialize to degree-bounded
quotients along `SX` in `X` and `SZ` in `Z` with `bX / |SX| + bZ / |SZ| < 1`,
and `A ≠ 0` (or `B ≠ 0`, which forces `A ≠ 0`), then `A ∣ B` in `F[Z][X]` with
quotient `P` of degrees `degX P ≤ bX - aX`, `degZ P ≤ bZ - aZ`, matching the
specializations on all but at most `aX` points of `SX` and `aZ` points of `SZ`. -/
theorem polishchuk_spielman [DecidableEq F]
    (A B : Polynomial (Polynomial F))
    (aX bX aZ bZ : ℕ)
    (haX : degX A ≤ aX) (hbX : degX B ≤ bX) (habX : aX ≤ bX)
    (haZ : degZ A ≤ aZ) (hbZ : degZ B ≤ bZ) (habZ : aZ ≤ bZ)
    (SX SZ : Finset F) (hSX : 0 < SX.card) (hSZ : 0 < SZ.card)
    (hXspec : ∀ x ∈ SX, ∃ P : Polynomial F, P.natDegree ≤ bZ - aZ ∧
      evalX x B = P * evalX x A)
    (hZspec : ∀ z ∈ SZ, ∃ P : Polynomial F, P.natDegree ≤ bX - aX ∧
      evalZ z B = P * evalZ z A)
    (hfrac : (bX : ℝ) / SX.card + (bZ : ℝ) / SZ.card < 1) :
    ∃ P : Polynomial (Polynomial F),
      B = P * A ∧ degX P ≤ bX - aX ∧ degZ P ≤ bZ - aZ ∧
      (∀ x ∈ SX, evalX x A ≠ 0 →
        ∀ Px : Polynomial F, evalX x B = Px * evalX x A → evalX x P = Px) ∧
      (∀ z ∈ SZ, evalZ z A ≠ 0 →
        ∀ Pz : Polynomial F, evalZ z B = Pz * evalZ z A → evalZ z P = Pz) := by
  classical
  -- Helper for the matching conclusions once `B = P * A`.
  have hfinish : ∀ P : Polynomial (Polynomial F),
      B = P * A → degX P ≤ bX - aX → degZ P ≤ bZ - aZ →
      ∃ P' : Polynomial (Polynomial F),
        B = P' * A ∧ degX P' ≤ bX - aX ∧ degZ P' ≤ bZ - aZ ∧
        (∀ x ∈ SX, evalX x A ≠ 0 →
          ∀ Px : Polynomial F, evalX x B = Px * evalX x A → evalX x P' = Px) ∧
        (∀ z ∈ SZ, evalZ z A ≠ 0 →
          ∀ Pz : Polynomial F, evalZ z B = Pz * evalZ z A → evalZ z P' = Pz) := by
    intro P hBA hPX hPZ
    refine ⟨P, hBA, hPX, hPZ, ?_, ?_⟩
    · intro x _ hAx Px hPx
      have h1 : evalX x P * evalX x A = Px * evalX x A := by
        rw [← map_mul, ← hBA, hPx]
      exact mul_right_cancel₀ hAx h1
    · intro z _ hAz Pz hPz
      have h1 : evalZ z P * evalZ z A = Pz * evalZ z A := by
        rw [← map_mul, ← hBA, hPz]
      exact mul_right_cancel₀ hAz h1
  -- Trivial case `B = 0`.
  by_cases hB0 : B = 0
  · subst hB0
    exact hfinish 0 (by simp) (by simp [degX]) (by simp [degZ])
  -- Otherwise `A ≠ 0` (since `bX < SX.card`).
  have hbX_lt : bX < SX.card := by
    have hSXpos : (0 : ℝ) < (SX.card : ℝ) := by exact_mod_cast hSX
    have hSZpos : (0 : ℝ) < (SZ.card : ℝ) := by exact_mod_cast hSZ
    have h0 : (0 : ℝ) ≤ (bZ : ℝ) / (SZ.card : ℝ) := div_nonneg (Nat.cast_nonneg bZ) hSZpos.le
    have hlt : (bX : ℝ) / (SX.card : ℝ) < 1 := by linarith
    have : (bX : ℝ) < (SX.card : ℝ) := (div_lt_one hSXpos).mp hlt
    exact_mod_cast this
  have hbZ_lt : bZ < SZ.card := by
    have hSXpos : (0 : ℝ) < (SX.card : ℝ) := by exact_mod_cast hSX
    have hSZpos : (0 : ℝ) < (SZ.card : ℝ) := by exact_mod_cast hSZ
    have h0 : (0 : ℝ) ≤ (bX : ℝ) / (SX.card : ℝ) := div_nonneg (Nat.cast_nonneg bX) hSXpos.le
    have hlt : (bZ : ℝ) / (SZ.card : ℝ) < 1 := by linarith
    have : (bZ : ℝ) < (SZ.card : ℝ) := (div_lt_one hSZpos).mp hlt
    exact_mod_cast this
  have hA0 : A ≠ 0 := by
    intro h0
    subst h0
    have hall : ∀ x ∈ SX, evalX x B = 0 := by
      intro x hx
      obtain ⟨P, _, hP⟩ := hXspec x hx
      simpa using hP
    have hcard : SX.card ≤ degX B := by
      have hsub : SX ⊆ SX.filter (fun x => evalX x B = 0) := fun x hx =>
        Finset.mem_filter.mpr ⟨hx, hall x hx⟩
      exact (Finset.card_le_card hsub).trans (card_evalX_eq_zero_le B hB0 SX)
    omega
  -- Factor out `G = gcd A B` in the UFD `F[Z][X]`.
  letI : NormalizedGCDMonoid (Polynomial (Polynomial F)) :=
    UniqueFactorizationMonoid.toNormalizedGCDMonoid (Polynomial (Polynomial F))
  let G := gcd A B
  have hGA : G ∣ A := gcd_dvd_left A B
  have hGB : G ∣ B := gcd_dvd_right A B
  rcases hGA with ⟨A', hAeq⟩
  rcases hGB with ⟨B', hBeq⟩
  have hG0 : G ≠ 0 := fun h0 => hA0 (by rw [hAeq, h0, zero_mul])
  have hA'0 : A' ≠ 0 := fun h0 => hA0 (by rw [hAeq, h0, mul_zero])
  have hB'0 : B' ≠ 0 := fun h0 => hB0 (by rw [hBeq, h0, mul_zero])
  have hrel : IsRelPrime A' B' := by
    intro d hdA hdB
    have hGdA : G * d ∣ A := by rw [hAeq]; exact mul_dvd_mul_left G hdA
    have hGdB : G * d ∣ B := by rw [hBeq]; exact mul_dvd_mul_left G hdB
    have hGdG : G * d ∣ G := dvd_gcd hGdA hGdB
    rcases hGdG with ⟨e, he⟩
    have hde : d * e = 1 := by
      apply mul_left_cancel₀ hG0
      calc G * (d * e) = G * d * e := (mul_assoc _ _ _).symm
        _ = G := he.symm
        _ = G * 1 := (mul_one G).symm
    exact IsUnit.of_mul_eq_one e hde
  -- Degree bookkeeping after dividing by `G`.
  set gX := degX G
  set gZ := degZ G
  have hdegXA : degX A = gX + degX A' := by rw [hAeq, degX_mul hG0 hA'0]
  have hdegXB : degX B = gX + degX B' := by rw [hBeq, degX_mul hG0 hB'0]
  have hdegZA : degZ A = gZ + degZ A' := by rw [hAeq, degZ_mul hG0 hA'0]
  have hdegZB : degZ B = gZ + degZ B' := by rw [hBeq, degZ_mul hG0 hB'0]
  have hgX_le : gX ≤ aX := by omega
  have hgZ_le : gZ ≤ aZ := by omega
  -- Tighten `(aX - gX, bX - gX)` and `(aZ - gZ, bZ - gZ)` so at least one bound is exact.
  set δX := min ((aX - gX) - degX A') ((bX - gX) - degX B')
  set δZ := min ((aZ - gZ) - degZ A') ((bZ - gZ) - degZ B')
  set aX' := (aX - gX) - δX
  set bX' := (bX - gX) - δX
  set aZ' := (aZ - gZ) - δZ
  set bZ' := (bZ - gZ) - δZ
  have haX' : degX A' ≤ aX' := by omega
  have hbX' : degX B' ≤ bX' := by omega
  have habX' : aX' ≤ bX' := by omega
  have hdiffX' : bX' - aX' = bX - aX := by omega
  have htightX' : degX A' = aX' ∨ degX B' = bX' := by omega
  have haZ' : degZ A' ≤ aZ' := by omega
  have hbZ' : degZ B' ≤ bZ' := by omega
  have habZ' : aZ' ≤ bZ' := by omega
  have hdiffZ' : bZ' - aZ' = bZ - aZ := by omega
  have htightZ' : degZ A' = aZ' ∨ degZ B' = bZ' := by omega
  -- Filter `SX` and `SZ` to points where `G` does not vanish.
  set SX' := SX.filter fun x => evalX x G ≠ 0
  set SZ' := SZ.filter fun z => evalZ z G ≠ 0
  have hSX'_card : SX.card - gX ≤ SX'.card := by
    have hcompl : (SX.filter fun x => evalX x G = 0).card + SX'.card = SX.card := by
      simpa only [SX', ne_eq] using
        (Finset.card_filter_add_card_filter_not (s := SX) (p := fun x => evalX x G = 0))
    have hle : (SX.filter fun x => evalX x G = 0).card ≤ gX := card_evalX_eq_zero_le G hG0 SX
    omega
  have hSZ'_card : SZ.card - gZ ≤ SZ'.card := by
    have hcompl : (SZ.filter fun z => evalZ z G = 0).card + SZ'.card = SZ.card := by
      simpa only [SZ', ne_eq] using
        (Finset.card_filter_add_card_filter_not (s := SZ) (p := fun z => evalZ z G = 0))
    have hle : (SZ.filter fun z => evalZ z G = 0).card ≤ gZ := card_evalZ_eq_zero_le G hG0 SZ
    omega
  have hSX'_pos : 0 < SX'.card := by omega
  have hSZ'_pos : 0 < SZ'.card := by omega
  have hXspec' : ∀ x ∈ SX', ∃ P : Polynomial F, P.natDegree ≤ bZ' - aZ' ∧
      evalX x B' = P * evalX x A' := by
    intro x hx
    rw [Finset.mem_filter] at hx
    obtain ⟨P, hPdeg, hPeq⟩ := hXspec x hx.1
    refine ⟨P, by omega, ?_⟩
    apply mul_left_cancel₀ hx.2
    calc evalX x G * evalX x B' = evalX x B := by rw [hBeq, map_mul]
      _ = P * evalX x A := hPeq
      _ = P * (evalX x G * evalX x A') := by rw [hAeq, map_mul]
      _ = evalX x G * (P * evalX x A') := by ring
  have hZspec' : ∀ z ∈ SZ', ∃ P : Polynomial F, P.natDegree ≤ bX' - aX' ∧
      evalZ z B' = P * evalZ z A' := by
    intro z hz
    rw [Finset.mem_filter] at hz
    obtain ⟨P, hPdeg, hPeq⟩ := hZspec z hz.1
    refine ⟨P, by omega, ?_⟩
    apply mul_left_cancel₀ hz.2
    calc evalZ z G * evalZ z B' = evalZ z B := by rw [hBeq, map_mul]
      _ = P * evalZ z A := hPeq
      _ = P * (evalZ z G * evalZ z A') := by rw [hAeq, map_mul]
      _ = evalZ z G * (P * evalZ z A') := by ring
  have hfrac' : (bX' : ℝ) / SX'.card + (bZ' : ℝ) / SZ'.card < 1 := by
    have hmono : ∀ (b g n n' : ℕ), g ≤ b → b < n → n - g ≤ n' →
        ((b - g : ℕ) : ℝ) / (n' : ℝ) ≤ (b : ℝ) / (n : ℝ) := by
      intro b g n n' hgb hbn hnn'
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hn'_pos : (0 : ℝ) < (n' : ℝ) := by exact_mod_cast (by omega : 0 < n')
      rw [div_le_div_iff₀ hn'_pos hn_pos]
      have h1 : ((b - g : ℕ) : ℝ) = (b : ℝ) - (g : ℝ) := Nat.cast_sub hgb
      have h2 : (n : ℝ) - (g : ℝ) ≤ (n' : ℝ) := by
        have hcast : ((n - g : ℕ) : ℝ) ≤ (n' : ℝ) := Nat.cast_le.mpr hnn'
        rwa [Nat.cast_sub (by omega : g ≤ n)] at hcast
      have hbnR : (b : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hbn.le
      rw [h1]
      nlinarith
    have h1 : (bX' : ℝ) / SX'.card ≤ (bX : ℝ) / SX.card := by
      have hle : (bX' : ℝ) / SX'.card ≤ ((bX - gX : ℕ) : ℝ) / SX'.card :=
        div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) (Nat.cast_nonneg _)
      exact hle.trans (hmono bX gX SX.card SX'.card (by omega) hbX_lt hSX'_card)
    have h2 : (bZ' : ℝ) / SZ'.card ≤ (bZ : ℝ) / SZ.card := by
      have hle : (bZ' : ℝ) / SZ'.card ≤ ((bZ - gZ : ℕ) : ℝ) / SZ'.card :=
        div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) (Nat.cast_nonneg _)
      exact hle.trans (hmono bZ gZ SZ.card SZ'.card (by omega) hbZ_lt hSZ'_card)
    linarith
  obtain ⟨haX'0, haZ'0⟩ := polishchuk_spielman_coprime A' B' hA'0 hB'0 hrel
    aX' bX' aZ' bZ' haX' hbX' habX' haZ' hbZ' habZ' htightX' htightZ'
    SX' SZ' hSX'_pos hSZ'_pos hXspec' hZspec' hfrac'
  -- `degX A' = 0` and `degZ A' = 0`, so `A' = C (C c)` for a nonzero scalar `c : F`.
  have hdegXA'0 : A'.natDegree = 0 := by have := haX'; rw [haX'0] at this; exact Nat.eq_zero_of_le_zero this
  have hdegZA'0 : degZ A' = 0 := by have := haZ'; rw [haZ'0] at this; exact Nat.eq_zero_of_le_zero this
  obtain ⟨pA, hpA⟩ := Polynomial.natDegree_eq_zero.mp hdegXA'0
  have hpA_deg : pA.natDegree = 0 := by
    have h0 := (degZ_le_iff A' 0).mp (le_of_eq hdegZA'0) 0
    rw [← hpA, coeff_C_zero] at h0
    exact Nat.eq_zero_of_le_zero h0
  obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp hpA_deg
  have hA'_const : A' = C (C c) := by rw [← hpA, ← hc]
  have hc0 : c ≠ 0 := by
    intro h0
    apply hA'0
    rw [hA'_const, h0, map_zero, map_zero]
  -- Quotient `P = C (C c⁻¹) * B'`.
  let P : Polynomial (Polynomial F) := C (C c⁻¹) * B'
  have hBA : B = P * A := by
    rw [hBeq, hAeq, hA'_const]
    calc
      G * B' = (C (C c⁻¹) * C (C c)) * (G * B') := by
        rw [← map_mul, ← map_mul, inv_mul_cancel₀ hc0, map_one, map_one, one_mul]
      _ = P * (G * C (C c)) := by simp only [P]; ring
  have hPX : degX P ≤ bX - aX := by
    have h1 : P.natDegree ≤ B'.natDegree := natDegree_C_mul_le (C c⁻¹) B'
    change P.natDegree ≤ bX - aX
    change B'.natDegree ≤ bX' at hbX'
    omega
  have hPZ : degZ P ≤ bZ - aZ := by
    have hswapP : swapVar P = C (C c⁻¹) * swapVar B' := by
      simp [P, map_mul]
    have h1 : (swapVar P).natDegree ≤ (swapVar B').natDegree := by
      rw [hswapP]; exact natDegree_C_mul_le (C c⁻¹) (swapVar B')
    change (swapVar P).natDegree ≤ bZ - aZ
    change (swapVar B').natDegree ≤ bZ' at hbZ'
    omega
  exact hfinish P hBA hPX hPZ

end PolishchukSpielman

end RsProximity
