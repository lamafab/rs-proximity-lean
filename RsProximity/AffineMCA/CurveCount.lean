import RsProximity.AffineMCA.Interpolation
import RsProximity.AffineMCA.CurveField
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

-- ============================================================================
-- Hensel pullback and curve counting for nonpersistent pairs (Lemmas 3.11 & 4.7)
-- ============================================================================
--
-- Implements Part 4 of Stage 3C (Chiesa–Weissenberg–Yogev–Zheng 2026,
-- Lemmas 3.11 and 4.7):
--   1. Field `K := AlgebraicClosure (RatFunc F)`, transcendental element `T₀`,
--      and the `F_q`-linear persistence helper (`isPersistentTriple_of_second_K_solution`).
--   2. Lemma 3.11: Hensel polynomials `N_k ∈ K[W][Z][V]` with `deg_V(N_k) ≤ k`
--      and `deg_{W,V,Z}(N_k) ≤ 1 + (2k - 1)(h - 1)`, pullback polynomials
--      `F_z ∈ K[W][Z][V]` with `deg_V(F_z) ≤ e*d` and `deg_{W,V,Z}(F_z) ≤ 2*e*d*h`,
--      and injective reconstruction map `Φ`.
--   3. Double-counting + plane Bézout (Case A) + linear shear + function-field
--      height/Sylvester counting via `AffineMCA.CurveField` (Case B).
--   4. Lemma 4.7: `|N| ≤ 4 * d^2 * M^2 * D^3 * (n / (A - B))^2`.
--
-- Dependencies: AffineMCA.Interpolation, AffineMCA.CurveField -> AffineMCA.CurveCount.
-- Consumers: AffineCombiners.
--
-- Part of the RsProximity library.

namespace RsProximity

open Polynomial

-- ============================================================================
-- Section 1: Ambient field `K = AlgebraicClosure (RatFunc F)` and persistence
-- ============================================================================

section AmbientField

variable (F : Type*) [Field F]

/-- Algebraically closed field `K := AlgebraicClosure (RatFunc F)`. -/
abbrev AlgRF := AlgebraicClosure (RatFunc F)

/-- Canonical field embedding `F →+* AlgRF F`. -/
noncomputable def embF : F →+* AlgRF F :=
  (algebraMap (RatFunc F) (AlgRF F)).comp (algebraMap F (RatFunc F))

/-- Transcendental element `T₀ ∈ AlgRF F` (the image of `RatFunc.X`). -/
noncomputable def T0 : AlgRF F :=
  algebraMap (RatFunc F) (AlgRF F) RatFunc.X

lemma embF_injective : Function.Injective (embF F) :=
  (algebraMap (RatFunc F) (AlgRF F)).injective.comp (algebraMap F (RatFunc F)).injective

/-- `AlgRF F` is infinite because powers of `T₀` are pairwise distinct. -/
instance instInfiniteAlgRF : Infinite (AlgRF F) := by
  refine Infinite.of_injective (fun n : ℕ => (T0 F) ^ n) fun m n h => ?_
  have hrf : (RatFunc.X : RatFunc F) ^ m = (RatFunc.X : RatFunc F) ^ n := by
    apply (algebraMap (RatFunc F) (AlgRF F)).injective
    simpa [T0, map_pow] using h
  have hpoly : (X ^ m : Polynomial F) = X ^ n := by
    apply IsFractionRing.injective (Polynomial F) (RatFunc F)
    simpa [map_pow, RatFunc.algebraMap_X] using hrf
  have hdeg := congrArg Polynomial.natDegree hpoly
  simpa using hdeg

/-- `T₀` is transcendental over `F`: `p(T₀) = 0 ↔ p = 0` for `p ∈ F[X]`. -/
lemma eval₂_embF_T0_eq_zero_iff (p : Polynomial F) :
    p.eval₂ (embF F) (T0 F) = 0 ↔ p = 0 := by
  have heq : p.eval₂ (embF F) (T0 F) =
      algebraMap (RatFunc F) (AlgRF F) (algebraMap (Polynomial F) (RatFunc F) p) := by
    induction p using Polynomial.induction_on' with
    | add a b ha hb => simp [eval₂_add, map_add, ha, hb]
    | monomial n c =>
      rw [← C_mul_X_pow_eq_monomial]
      simp [eval₂_mul, eval₂_C, eval₂_pow, eval₂_X, map_mul, map_pow, embF, T0,
        RatFunc.algebraMap_C, RatFunc.algebraMap_X]
  rw [heq]
  constructor
  · intro h
    have hrf : algebraMap (Polynomial F) (RatFunc F) p = 0 :=
      (algebraMap (RatFunc F) (AlgRF F)).injective (h.trans (map_zero _).symm)
    exact IsFractionRing.injective (Polynomial F) (RatFunc F) (hrf.trans (map_zero _).symm)
  · rintro rfl; simp

/-- `F_q`-linear persistence helper: if an `F`-triple `(α, β, P)` (`deg P ≤ d`) agrees with `(f, g)`
on `I₀ ⊆ L` (`|I₀| > B ≥ d`), and there exists ANY distinct `K`-triple `(αK, βK, PK)` (`deg PK ≤ d`)
satisfying the same agreement equations on `I₀`, then `(α, β, P)` is persistent at threshold `B`. -/
theorem isPersistentTriple_of_second_K_solution {F : Type*} [Field F] [DecidableEq F]
    {K : Type*} [Field K] (ι : F →+* K)
    (L I0 : Finset F) (d B : ℕ) (f g : F → F)
    (hI0_sub : I0 ⊆ L) (hdB : d ≤ B) (hBI0 : B < I0.card)
    (α β : F) (P : Polynomial F) (hP_deg : P.natDegree ≤ d)
    (hP_agree : ∀ z ∈ I0, f z + (α + β * z) * g z = P.eval z)
    (αK βK : K) (PK : Polynomial K) (hPK_deg : PK.natDegree ≤ d)
    (hPK_ne : αK ≠ ι α ∨ βK ≠ ι β ∨ PK ≠ P.map ι)
    (hPK_agree : ∀ z ∈ I0, ι (f z) + (αK + βK * ι z) * ι (g z) = PK.eval (ι z)) :
    IsPersistentTriple L d B f g α β P := by
  classical
  -- Homogeneous linear system over `F`: unknowns `u : Fin (d + 3) → F` where
  -- `u 0 = dα`, `u 1 = dβ`, `u (2 + i) = coeff dP i` (`0 ≤ i ≤ d`).
  let M_F : Matrix {z // z ∈ I0} (Fin (d + 3)) F := Matrix.of fun z j =>
    if (j : ℕ) = 0 then -(g z.1)
    else if (j : ℕ) = 1 then -(z.1 * g z.1)
    else z.1 ^ ((j : ℕ) - 2)
  -- Build nonzero `uK : Fin (d + 3) → K` in `ker (M_F.map ι)`.
  let Δα : K := αK - ι α
  let Δβ : K := βK - ι β
  let ΔP : Polynomial K := PK - P.map ι
  have hΔP_deg : ΔP.natDegree ≤ d :=
    (natDegree_sub_le _ _).trans (max_le hPK_deg (Polynomial.natDegree_map_le.trans hP_deg))
  let uK : Fin (d + 3) → K := fun j =>
    if (j : ℕ) = 0 then Δα
    else if (j : ℕ) = 1 then Δβ
    else ΔP.coeff ((j : ℕ) - 2)
  have huK_ne : uK ≠ 0 := by
    intro h0
    rcases hPK_ne with hα | hβ | hP
    · apply hα
      have := congrFun h0 ⟨0, by omega⟩
      simpa [uK, Δα, sub_eq_zero] using this
    · apply hβ
      have := congrFun h0 ⟨1, by omega⟩
      simpa [uK, Δβ, sub_eq_zero] using this
    · apply hP
      have hΔ0 : ΔP = 0 := by
        ext i
        rw [coeff_zero]
        by_cases hi : i ≤ d
        · have := congrFun h0 ⟨i + 2, by omega⟩
          simpa [uK] using this
        · exact coeff_eq_zero_of_natDegree_lt (by omega)
      exact sub_eq_zero.mp hΔ0
  have huK_ker : (M_F.map ι).mulVec uK = 0 := by
    ext ⟨z, hz⟩
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, Matrix.map_apply]
    -- Split `Fin (d + 3)` into `0`, `1`, and `2 + i` (`i : Fin (d + 1)`).
    have hsplit : (∑ j : Fin (d + 3), ι (M_F ⟨z, hz⟩ j) * uK j) =
        -(ι (g z)) * Δα + (-(ι z * ι (g z))) * Δβ +
          ∑ i ∈ Finset.range (d + 1), ΔP.coeff i * (ι z) ^ i := by
      have h1 : ∀ (n : ℕ) (h : Fin (n + 1) → K),
          (∑ j : Fin (n + 1), h j) = h 0 + ∑ j : Fin n, h j.succ :=
        fun n h => Fin.sum_univ_succ h
      rw [h1 (d + 2), h1 (d + 1)]
      have h0_eq : ι (M_F ⟨z, hz⟩ 0) * uK 0 = -(ι (g z)) * Δα := by
        simp [M_F, uK, map_neg]
      have h1_eq : ι (M_F ⟨z, hz⟩ (Fin.succ 0)) * uK (Fin.succ 0) = -(ι z * ι (g z)) * Δβ := by
        simp [M_F, uK, map_neg, map_mul]
      rw [h0_eq, h1_eq, ← add_assoc]
      congr 1
      rw [← Fin.sum_univ_eq_sum_range (fun i => ΔP.coeff i * (ι z) ^ i) (d + 1)]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hv : ((i.succ.succ : Fin (d + 3)) : ℕ) = (i : ℕ) + 2 := rfl
      simp only [M_F, Matrix.of_apply, uK, hv, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero,
        and_false, ↓reduceIte, show (i : ℕ) + 2 ≠ 1 by omega, Nat.add_sub_cancel, map_pow]
      ring
    rw [hsplit, ← Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hΔP_deg)]
    have h1 := hPK_agree z hz
    have h2 : ι (f z) + (ι α + ι β * ι z) * ι (g z) = (P.map ι).eval (ι z) := by
      have := congrArg ι (hP_agree z hz)
      simpa [map_add, map_mul, Polynomial.eval_map, Polynomial.eval₂_hom] using this
    simp only [ΔP, Δα, Δβ, eval_sub]
    linear_combination -h1 + h2
  -- Extract a nonzero `uF : Fin (d + 3) → F` in `ker (M_F.mulVec)` using left-inverse!
  obtain ⟨uF, huF_ne, huF_ker⟩ : ∃ uF : Fin (d + 3) → F, uF ≠ 0 ∧ M_F.mulVec uF = 0 := by
    by_contra hall
    push Not at hall
    have hinj : Function.Injective (Matrix.mulVecLin M_F) := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro u hu
      by_contra hne
      exact hall u hne (LinearMap.mem_ker.mp hu)
    obtain ⟨L_inv, hLinv⟩ := LinearMap.exists_leftInverse_of_injective (Matrix.mulVecLin M_F)
      (LinearMap.ker_eq_bot.mpr hinj)
    let N_F : Matrix (Fin (d + 3)) {z // z ∈ I0} F := LinearMap.toMatrix' L_inv
    have hNM : N_F * M_F = 1 := by
      apply Matrix.toLin'.injective
      rw [Matrix.toLin'_mul, Matrix.toLin'_one]
      have h1 : Matrix.toLin' N_F = L_inv := Matrix.toLin'_toMatrix' L_inv
      rw [h1]; exact hLinv
    have hNM_K : N_F.map ι * M_F.map ι = 1 := by
      rw [← Matrix.map_mul, hNM, Matrix.map_one ι (map_zero ι) (map_one ι)]
    have huK0 : uK = 0 := by
      calc uK = (1 : Matrix (Fin (d + 3)) (Fin (d + 3)) K).mulVec uK := (Matrix.one_mulVec uK).symm
        _ = (N_F.map ι * M_F.map ι).mulVec uK := by rw [hNM_K]
        _ = (N_F.map ι).mulVec ((M_F.map ι).mulVec uK) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [huK_ker, Matrix.mulVec_zero]
    exact huK_ne huK0
  -- Unpack `uF` into `(dα, dβ, dP)` over `F`.
  let dα : F := uF 0
  let dβ : F := uF (Fin.succ 0)
  let dP : Polynomial F := ∑ i : Fin (d + 1), Polynomial.C (uF i.succ.succ) * X ^ (i : ℕ)
  have hdP_deg : dP.natDegree ≤ d := by
    refine natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
    exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp i.2)
  have hdP_eval : ∀ z ∈ I0, dP.eval z = (dα + dβ * z) * g z := by
    intro z hz
    have hrow := congrFun huF_ker ⟨z, hz⟩
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hrow
    have hsplit : (∑ j : Fin (d + 3), M_F ⟨z, hz⟩ j * uF j) =
        -(g z) * dα + (-(z * g z)) * dβ + dP.eval z := by
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
      have h0 : M_F ⟨z, hz⟩ 0 * uF 0 = -(g z) * dα := by simp [M_F, dα]
      have h1 : M_F ⟨z, hz⟩ (Fin.succ 0) * uF (Fin.succ 0) = -(z * g z) * dβ := by simp [M_F, dβ]
      rw [h0, h1, ← add_assoc]
      congr 1
      simp only [dP, eval_finset_sum, eval_mul, eval_C, eval_pow, eval_X]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hv : ((i.succ.succ : Fin (d + 3)) : ℕ) = (i : ℕ) + 2 := rfl
      simp only [M_F, Matrix.of_apply, hv, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero,
        and_false, ↓reduceIte, show (i : ℕ) + 2 ≠ 1 by omega, Nat.add_sub_cancel]
      ring
    rw [hsplit] at hrow
    linear_combination hrow
  -- Show `L0 := C dα + C dβ * X ≠ 0` (if `L0 = 0`, then `dP` has `> d` roots, forcing `uF = 0`).
  let L0 : Polynomial F := Polynomial.C dα + Polynomial.C dβ * X
  have hL0_deg : L0.natDegree ≤ 1 :=
    (natDegree_add_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp)))
  have hL0_ne : L0 ≠ 0 := by
    intro h0
    have hdα0 : dα = 0 := by
      have := congrArg (fun p : Polynomial F => p.coeff 0) h0; simpa [L0] using this
    have hdβ0 : dβ = 0 := by
      have := congrArg (fun p : Polynomial F => p.coeff 1) h0; simpa [L0] using this
    have hdP0 : dP = 0 := by
      by_contra hne
      have hsub : I0 ⊆ dP.roots.toFinset := by
        intro z hz
        rw [Multiset.mem_toFinset, mem_roots hne, IsRoot.def, hdP_eval z hz, hdα0, hdβ0]
        simp
      have hcard := (Finset.card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans (card_roots' dP))
      omega
    apply huF_ne
    ext j
    simp only [Pi.zero_apply]
    refine Fin.cases hdα0 (fun j1 => Fin.cases hdβ0 (fun i => ?_) j1) j
    have hcoeff : dP.coeff (i : ℕ) = 0 := by rw [hdP0, coeff_zero]
    simp only [dP, finset_sum_coeff, coeff_C_mul_X_pow] at hcoeff
    rw [Finset.sum_eq_single i] at hcoeff
    · simpa using hcoeff
    · intro k _ hne; rw [if_neg (fun h => hne (Fin.ext h.symm))]
    · intro h; exact absurd (Finset.mem_univ i) h
  -- Build the explaining rational pair `(F_rat, G_rat)` on `I := I0.filter (L0.eval · ≠ 0)`.
  let G_rat : RatFunc F := algebraMap (Polynomial F) (RatFunc F) dP / algebraMap (Polynomial F) (RatFunc F) L0
  let F_rat : RatFunc F := algebraMap (Polynomial F) (RatFunc F) P -
    algebraMap (Polynomial F) (RatFunc F) (Polynomial.C α + Polynomial.C β * X) * G_rat
  let I : Finset F := I0.filter fun z => L0.eval z ≠ 0
  have hI_card : B ≤ I.card := by
    have hbad_card : (I0.filter fun z => L0.eval z = 0).card ≤ 1 := by
      have hsub : I0.filter (fun z => L0.eval z = 0) ⊆ L0.roots.toFinset := by
        intro z hz
        rw [Multiset.mem_toFinset, mem_roots hL0_ne, IsRoot.def]
        exact (Finset.mem_filter.mp hz).2
      exact (Finset.card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans ((card_roots' L0).trans hL0_deg))
    have hpart := Finset.card_filter_add_card_filter_not (s := I0) (p := fun z => L0.eval z = 0)
    have hI_eq : I = I0.filter (fun z => ¬ L0.eval z = 0) := rfl
    rw [← hI_eq] at hpart
    omega
  refine ⟨F_rat, G_rat, ⟨dP, L0, hL0_ne, hL0_deg, hdP_deg, rfl⟩, by simp [F_rat], I,
    (Finset.filter_subset _ _).trans hI0_sub, hI_card, fun z hz => ?_⟩
  have hzI0 : z ∈ I0 := (Finset.mem_filter.mp hz).1
  have hzL0 : L0.eval z ≠ 0 := (Finset.mem_filter.mp hz).2
  have hG_rat : ratEvalEq G_rat z (g z) := by
    refine ratEvalEq_of_div hL0_ne rfl hzL0 ?_
    have hL0z : L0.eval z = dα + dβ * z := by simp [L0]
    rw [hL0z, mul_comm, hdP_eval z hzI0]
  have hF_rat : ratEvalEq F_rat z (f z) := by
    let H_F : Polynomial F := P * L0 - (Polynomial.C α + Polynomial.C β * X) * dP
    have hF_div : F_rat = algebraMap (Polynomial F) (RatFunc F) H_F /
        algebraMap (Polynomial F) (RatFunc F) L0 := by
      have hL0_alg : algebraMap (Polynomial F) (RatFunc F) L0 ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hL0_ne
      simp only [F_rat, G_rat, H_F, map_sub, map_mul]
      field_simp [hL0_alg]
    refine ratEvalEq_of_div hL0_ne hF_div hzL0 ?_
    have hL0z : L0.eval z = dα + dβ * z := by simp [L0]
    simp only [H_F, eval_sub, eval_mul, eval_add, eval_C, eval_X, ← hP_agree z hzI0, hdP_eval z hzI0, hL0z]
    ring
  exact ⟨hF_rat, hG_rat⟩

end AmbientField

-- ============================================================================
-- Section 2: Lemma 3.11 — Hensel lift in `K[W][Z][V]` and pullback `F_z`
-- ============================================================================

section HenselPullback

variable {F : Type*} [Field F]

/-- Base curve polynomial `R₀(W, Z) := R(T₀, W, Z) ∈ K[W][Z]` (independent of `V`). -/
noncomputable def R0_K (R : AffTriPoly F) : BiWZ (AlgRF F) :=
  R.map (Polynomial.mapRingHom (Polynomial.eval₂RingHom (embF F) (T0 F)))

/-- Derivative polynomial `S(W, Z) := R_Z(T₀, W, Z) ∈ K[W][Z]` (independent of `V`). -/
noncomputable def S_K (R : AffTriPoly F) : BiWZ (AlgRF F) :=
  (R0_K R).derivative

lemma S_K_eq_R0_deriv (R : AffTriPoly F) : S_K R = R0_K R.derivative := by
  simp [S_K, R0_K, Polynomial.derivative_map]

lemma degWZ_R0_K_le (R : AffTriPoly F) (h : ℕ) (hR : affDegYZ R ≤ h) :
    degWZ (R0_K R) ≤ h := by
  rw [degWZ_le_iff]
  intro j hj
  rw [R0_K, coeff_map, coe_mapRingHom] at hj ⊢
  have hjR : R.coeff j ≠ 0 := fun h0 => hj (by rw [h0, Polynomial.map_zero])
  have hle := (affDegYZ_le_iff R h).mp hR j hjR
  have hmap := Polynomial.natDegree_map_le (f := Polynomial.eval₂RingHom (embF F) (T0 F)) (p := R.coeff j)
  omega

lemma degWZ_S_K_le (R : AffTriPoly F) (h : ℕ) (hR : affDegYZ R ≤ h) :
    degWZ (S_K R) ≤ h - 1 := by
  rw [S_K_eq_R0_deriv]
  exact degWZ_R0_K_le R.derivative (h - 1) ((affDegYZ_derivative_le R).trans (Nat.sub_le_sub_right hR 1))

/-- Evaluating `R0_K R` at `(w, z0)` when `w = ι α' + ι β' * T0`, `z0 = P'.eval₂ ι T0`. -/
lemma evalWZ_R0_K_eq (R : AffTriPoly F) (α' β' : F) (P' : Polynomial F) :
    evalWZ (embF F α' + embF F β' * T0 F) (P'.eval₂ (embF F) (T0 F)) (R0_K R) =
      (evalYZLine α' β' P' R).eval₂ (embF F) (T0 F) := by
  let lhsHom : AffTriPoly F →+* AlgRF F :=
    (evalWZ (embF F α' + embF F β' * T0 F) (P'.eval₂ (embF F) (T0 F))).comp
      (Polynomial.mapRingHom (Polynomial.mapRingHom (Polynomial.eval₂RingHom (embF F) (T0 F))))
  let rhsHom : AffTriPoly F →+* AlgRF F :=
    (Polynomial.eval₂RingHom (embF F) (T0 F)).comp (evalYZLine α' β' P')
  change lhsHom R = rhsHom R
  congr 1
  apply Polynomial.ringHom_ext'
  · apply Polynomial.ringHom_ext'
    · apply Polynomial.ringHom_ext'
      · ext c; simp [lhsHom, rhsHom, evalWZ, evalYZLine, evalYLineZ, evalYLine]
      · simp [lhsHom, rhsHom, evalWZ, evalYZLine, evalYLineZ, evalYLine]
    · simp [lhsHom, rhsHom, evalWZ, evalYZLine, evalYLineZ, evalYLine]
  · simp [lhsHom, rhsHom, evalWZ, evalYZLine, evalYLineZ]

/-- Taylor coefficient `A_{a, b}(W, V, Z) ∈ K[W][Z][V]` of `u^a * U^b` in
`R(T₀ + u, W + V*u, Z + U)`. -/
noncomputable def taylorCoeff (R : AffTriPoly F) (a b : ℕ) : TriWZV (AlgRF F) :=
  ∑ j ∈ R.support, ∑ t ∈ (R.coeff j).support, ∑ i ∈ ((R.coeff j).coeff t).support,
    ∑ x ∈ Finset.antidiagonal a,
      Polynomial.C (Polynomial.C (Polynomial.C
        (embF F (affCoeff R i t j) * ((j.choose b : ℕ) : AlgRF F) *
          ((i.choose x.1 : ℕ) : AlgRF F) * ((t.choose x.2 : ℕ) : AlgRF F) *
          (T0 F) ^ (i - x.1)) * X ^ (t - x.2)) * X ^ (j - b)) * X ^ x.2

lemma natDegree_taylorCoeff_le (R : AffTriPoly F) (a b : ℕ) :
    (taylorCoeff R a b).natDegree ≤ a := by
  refine natDegree_sum_le_of_forall_le _ _ fun j _ =>
    natDegree_sum_le_of_forall_le _ _ fun t _ =>
    natDegree_sum_le_of_forall_le _ _ fun i _ =>
    natDegree_sum_le_of_forall_le _ _ fun x hx => ?_
  have hxs := Finset.mem_antidiagonal.mp hx
  exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)

lemma degWVZ_taylorCoeff_le (R : AffTriPoly F) (h a b : ℕ) (hR : affDegYZ R ≤ h) :
    degWVZ (taylorCoeff R a b) ≤ h - b := by
  refine degWVZ_sum_le _ _ _ fun j hj =>
    degWVZ_sum_le _ _ _ fun t ht =>
    degWVZ_sum_le _ _ _ fun i _ =>
    degWVZ_sum_le _ _ _ fun x hx => ?_
  have hj_ne : R.coeff j ≠ 0 := mem_support_iff.mp hj
  have ht_ne : (R.coeff j).coeff t ≠ 0 := mem_support_iff.mp ht
  have htj : t + j ≤ h := by
    have h1 := (affDegYZ_le_iff R h).mp hR j hj_ne
    have h2 : t ≤ (R.coeff j).natDegree := le_natDegree_of_ne_zero ht_ne
    omega
  by_cases hjb : j < b
  · have hch : j.choose b = 0 := Nat.choose_eq_zero_of_lt hjb
    simp [hch]
  · by_cases htx : t < x.2
    · have hch : t.choose x.2 = 0 := Nat.choose_eq_zero_of_lt htx
      simp [hch]
    · refine (degWVZ_mul_le _ _).trans ?_
      rw [degWVZ_C]
      have hX2 : degWVZ ((X : TriWZV (AlgRF F)) ^ x.2) ≤ x.2 := by
        simpa [degWVZ_X] using degWVZ_pow_le (X : TriWZV (AlgRF F)) x.2
      have hWZ : degWZ (Polynomial.C (Polynomial.C (embF F (affCoeff R i t j) *
            ((j.choose b : ℕ) : AlgRF F) * ((i.choose x.1 : ℕ) : AlgRF F) *
            ((t.choose x.2 : ℕ) : AlgRF F) * (T0 F) ^ (i - x.1)) * X ^ (t - x.2)) * X ^ (j - b)) ≤
          (t - x.2) + (j - b) := by
        refine (degWZ_mul_le _ _).trans ?_
        rw [degWZ_C]
        have h1 := natDegree_C_mul_X_pow_le
          (a := embF F (affCoeff R i t j) * ((j.choose b : ℕ) : AlgRF F) * ((i.choose x.1 : ℕ) : AlgRF F) *
            ((t.choose x.2 : ℕ) : AlgRF F) * (T0 F) ^ (i - x.1)) (n := t - x.2)
        have h2 : degWZ ((X : BiWZ (AlgRF F)) ^ (j - b)) ≤ j - b := by
          simpa [degWZ_X] using degWZ_pow_le (X : BiWZ (AlgRF F)) (j - b)
        omega
      omega

lemma taylorCoeff_zero_one (R : AffTriPoly F) :
    taylorCoeff R 0 1 = Polynomial.C (S_K R) := by
  have hanti : Finset.antidiagonal 0 = {(0, 0)} := rfl
  simp only [taylorCoeff, hanti, Finset.sum_singleton, Nat.choose_zero_right, Nat.cast_one,
    mul_one, Nat.sub_zero, pow_zero]
  rw [S_K_eq_R0_deriv]
  have hR_sum : R = ∑ j ∈ R.support, ∑ t ∈ (R.coeff j).support, ∑ i ∈ ((R.coeff j).coeff t).support,
      Polynomial.C (Polynomial.C (Polynomial.C (affCoeff R i t j) * X ^ i) * X ^ t) * X ^ j := by
    conv_lhs => rw [R.as_sum_support_C_mul_X_pow]
    refine Finset.sum_congr rfl fun j _ => ?_
    conv_lhs => rw [(R.coeff j).as_sum_support_C_mul_X_pow]
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun t _ => ?_
    conv_lhs => rw [((R.coeff j).coeff t).as_sum_support_C_mul_X_pow]
    rw [map_sum, Finset.sum_mul, map_sum, Finset.sum_mul]
    rfl
  conv_rhs => rw [hR_sum]
  simp only [R0_K, map_sum, Polynomial.map_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun i _ => ?_
  by_cases hj0 : j = 0
  · subst hj0
    simp only [Nat.choose_zero_succ, Nat.cast_zero, mul_zero, zero_mul, map_zero, pow_zero,
      mul_one, derivative_C, Polynomial.map_zero]
  · rw [derivative_C_mul_X_pow, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
      Polynomial.map_X, map_mul, map_pow]
    simp only [coe_mapRingHom, Polynomial.map_C, Polynomial.map_X,
      coe_eval₂RingHom, eval₂_C, eval₂_X, Nat.choose_one_right, map_mul, map_pow, map_natCast]
    ring

/-- Monomial Taylor expansion helper for `taylor_expansion_poly`. -/
private lemma taylor_expansion_monomial (i t j h k : ℕ) (hj : j ≤ h)
    (c w v z0 : AlgRF F) (Δ : Polynomial (AlgRF F)) :
    (Polynomial.C c * (X + Polynomial.C (T0 F)) ^ i *
      (Polynomial.C v * X + Polynomial.C w) ^ t * (Δ + Polynomial.C z0) ^ j).coeff k =
    ∑ a ∈ Finset.range (k + 1), ∑ b ∈ Finset.range (h + 1),
      (∑ x ∈ Finset.antidiagonal a,
        c * ((j.choose b : ℕ) : AlgRF F) * ((i.choose x.1 : ℕ) : AlgRF F) *
        ((t.choose x.2 : ℕ) : AlgRF F) * (T0 F) ^ (i - x.1) * w ^ (t - x.2) *
        z0 ^ (j - b) * v ^ x.2) * (Δ ^ b).coeff (k - a) := by
  let term (a1 a2 b : ℕ) : AlgRF F :=
    c * ((j.choose b : ℕ) : AlgRF F) * ((i.choose a1 : ℕ) : AlgRF F) *
      ((t.choose a2 : ℕ) : AlgRF F) * (T0 F) ^ (i - a1) * w ^ (t - a2) *
      z0 ^ (j - b) * v ^ a2
  rw [add_pow X (Polynomial.C (T0 F)) i, add_pow (Polynomial.C v * X) (Polynomial.C w) t,
    add_pow Δ (Polynomial.C z0) j]
  simp only [Finset.mul_sum, Finset.sum_mul, finset_sum_coeff]
  have hsingle : ∀ a1 a2 b : ℕ,
      (Polynomial.C c *
        (X ^ a1 * Polynomial.C (T0 F) ^ (i - a1) * (i.choose a1 : Polynomial (AlgRF F))) *
        ((Polynomial.C v * X) ^ a2 * Polynomial.C w ^ (t - a2) * (t.choose a2 : Polynomial (AlgRF F))) *
        (Δ ^ b * Polynomial.C z0 ^ (j - b) * (j.choose b : Polynomial (AlgRF F)))).coeff k =
      if a1 + a2 ≤ k then term a1 a2 b * (Δ ^ b).coeff (k - (a1 + a2)) else 0 := by
    intro a1 a2 b
    have hrearr :
        Polynomial.C c *
          (X ^ a1 * Polynomial.C (T0 F) ^ (i - a1) * (i.choose a1 : Polynomial (AlgRF F))) *
          ((Polynomial.C v * X) ^ a2 * Polynomial.C w ^ (t - a2) * (t.choose a2 : Polynomial (AlgRF F))) *
          (Δ ^ b * Polynomial.C z0 ^ (j - b) * (j.choose b : Polynomial (AlgRF F))) =
        Polynomial.C (term a1 a2 b) * (Δ ^ b * X ^ (a1 + a2)) := by
      simp only [term, map_mul, map_pow, map_natCast, mul_pow, pow_add]; ring
    rw [hrearr, coeff_C_mul, coeff_mul_X_pow']
    split_ifs <;> ring
  simp_rw [hsingle]
  -- Pad `b ∈ range (j + 1)` to `range (h + 1)` and swap `(a1, a2)` into `a = a1 + a2`.
  have hpad : ∀ (a1 a2 : ℕ),
      (∑ b ∈ Finset.range (j + 1), if a1 + a2 ≤ k then term a1 a2 b * (Δ ^ b).coeff (k - (a1 + a2)) else 0) =
      ∑ b ∈ Finset.range (h + 1), if a1 + a2 ≤ k then term a1 a2 b * (Δ ^ b).coeff (k - (a1 + a2)) else 0 := by
    intro a1 a2
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun b _ hb => ?_
    have hgt : j < b := by rw [Finset.mem_range] at hb; omega
    split_ifs <;> simp [term, Nat.choose_eq_zero_of_lt hgt]
  -- Bring `b` to the outer sum on LHS: currently `∑ b ∈ range (j+1), ∑ a2 ∈ range (t+1), ∑ a1 ∈ range (i+1)`.
  have hlhs_pad :
      (∑ b ∈ Finset.range (j + 1), ∑ a2 ∈ Finset.range (t + 1), ∑ a1 ∈ Finset.range (i + 1),
        if a1 + a2 ≤ k then term a1 a2 b * (Δ ^ b).coeff (k - (a1 + a2)) else 0) =
      ∑ b ∈ Finset.range (h + 1), ∑ a2 ∈ Finset.range (t + 1), ∑ a1 ∈ Finset.range (i + 1),
        if a1 + a2 ≤ k then term a1 a2 b * (Δ ^ b).coeff (k - (a1 + a2)) else 0 := by
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun b _ hb => ?_
    have hgt : j < b := by rw [Finset.mem_range] at hb; omega
    refine Finset.sum_eq_zero fun a2 _ => Finset.sum_eq_zero fun a1 _ => ?_
    split_ifs <;> simp [term, Nat.choose_eq_zero_of_lt hgt]
  rw [hlhs_pad]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm, ← Finset.sum_product']
  let S2 := (Finset.range (k + 1)).sigma fun a => Finset.antidiagonal a
  have hrhs_sig : (∑ a ∈ Finset.range (k + 1), ∑ x ∈ Finset.antidiagonal a,
      c * ((j.choose b : ℕ) : AlgRF F) * ((i.choose x.1 : ℕ) : AlgRF F) *
      ((t.choose x.2 : ℕ) : AlgRF F) * (T0 F) ^ (i - x.1) * w ^ (t - x.2) *
      z0 ^ (j - b) * v ^ x.2 * (Δ ^ b).coeff (k - a)) =
      ∑ p ∈ S2, term p.2.1 p.2.2 b * (Δ ^ b).coeff (k - p.1) :=
    (Finset.sum_sigma (Finset.range (k + 1)) Finset.antidiagonal
      (fun p : (_ : ℕ) × (ℕ × ℕ) => term p.2.1 p.2.2 b * (Δ ^ b).coeff (k - p.1))).symm
  rw [hrhs_sig]
  let S1 := (Finset.range (i + 1) ×ˢ Finset.range (t + 1)).filter fun x => x.1 + x.2 ≤ k
  let S2' := S2.filter fun p => p.2.1 ≤ i ∧ p.2.2 ≤ t
  rw [← Finset.sum_filter]
  have hS2 : (∑ p ∈ S2, term p.2.1 p.2.2 b * (Δ ^ b).coeff (k - p.1)) =
      ∑ p ∈ S2', term p.2.1 p.2.2 b * (Δ ^ b).coeff (k - p.1) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun p _ hp => ?_
    rw [Finset.mem_filter, not_and] at hp
    by_cases hp1 : p.2.1 ≤ i
    · have hgt : t < p.2.2 := by have := hp (by assumption); omega
      simp [term, Nat.choose_eq_zero_of_lt hgt]
    · have hgt : i < p.2.1 := by omega
      simp [term, Nat.choose_eq_zero_of_lt hgt]
  rw [hS2]
  refine Finset.sum_nbij (fun x : ℕ × ℕ => (⟨x.1 + x.2, x⟩ : (a : ℕ) × (ℕ × ℕ))) ?_ ?_ ?_ ?_
  · intro x hx
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hx
    rw [Finset.mem_filter, Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal]
    dsimp only
    exact ⟨⟨by omega, rfl⟩, by omega, by omega⟩
  · intro x1 _ x2 _ hEq; exact eq_of_heq (Sigma.mk.inj hEq).2
  · intro p hp
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal] at hp
    refine ⟨p.2, ?_, ?_⟩
    · rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
      exact ⟨⟨by omega, by omega⟩, by omega⟩
    · rcases p with ⟨a, x⟩; dsimp only at hp ⊢; exact Sigma.ext hp.1.2 HEq.rfl
  · intro x _; rfl

/-- Polynomial-expansion identity for `taylorCoeff`: evaluating `R(T₀ + u, w + v*u, z₀ + Δ(u))`
in `K[u]` matches `∑_{a, b} (evalWVZ w v z₀ (taylorCoeff R a b)) * u^a * Δ(u)^b`. -/
lemma taylor_expansion_poly (R : AffTriPoly F) (h : ℕ) (hR : affDegYZ R ≤ h)
    (w v z0 : AlgRF F) (Δ : Polynomial (AlgRF F)) (k : ℕ) :
    let evalU : AffTriPoly F →+* Polynomial (AlgRF F) :=
      Polynomial.eval₂RingHom
        (Polynomial.eval₂RingHom
          (Polynomial.eval₂RingHom (Polynomial.C.comp (embF F)) (Polynomial.C (T0 F) + X))
          (Polynomial.C w + Polynomial.C v * X))
        (Polynomial.C z0 + Δ)
    (evalU R).coeff k =
      ∑ a ∈ Finset.range (k + 1), ∑ b ∈ Finset.range (h + 1),
        evalWVZ w v z0 (taylorCoeff R a b) * (Δ ^ b).coeff (k - a) := by
  intro evalU
  have hR_sum : R = ∑ j ∈ R.support, ∑ t ∈ (R.coeff j).support, ∑ i ∈ ((R.coeff j).coeff t).support,
      Polynomial.C (Polynomial.C (Polynomial.C (affCoeff R i t j) * X ^ i) * X ^ t) * X ^ j := by
    conv_lhs => rw [R.as_sum_support_C_mul_X_pow]
    refine Finset.sum_congr rfl fun j _ => ?_
    conv_lhs => rw [(R.coeff j).as_sum_support_C_mul_X_pow]
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun t _ => ?_
    conv_lhs => rw [((R.coeff j).coeff t).as_sum_support_C_mul_X_pow]
    rw [map_sum, Finset.sum_mul, map_sum, Finset.sum_mul]
    rfl
  have hlhs : evalU R = ∑ j ∈ R.support, ∑ t ∈ (R.coeff j).support, ∑ i ∈ ((R.coeff j).coeff t).support,
      Polynomial.C (embF F (affCoeff R i t j)) * (X + Polynomial.C (T0 F)) ^ i *
        (Polynomial.C v * X + Polynomial.C w) ^ t * (Δ + Polynomial.C z0) ^ j := by
    conv_lhs => rw [hR_sum]
    simp only [map_sum, map_mul, map_pow, evalU, coe_eval₂RingHom, eval₂_C, eval₂_X,
      RingHom.comp_apply]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun t _ =>
      Finset.sum_congr rfl fun i _ => by ring
  rw [hlhs, finset_sum_coeff]
  simp_rw [finset_sum_coeff]
  have hterm : ∀ j ∈ R.support, ∀ t ∈ (R.coeff j).support, ∀ i ∈ ((R.coeff j).coeff t).support,
      (Polynomial.C (embF F (affCoeff R i t j)) * (X + Polynomial.C (T0 F)) ^ i *
        (Polynomial.C v * X + Polynomial.C w) ^ t * (Δ + Polynomial.C z0) ^ j).coeff k =
      ∑ a ∈ Finset.range (k + 1), ∑ b ∈ Finset.range (h + 1),
        (∑ x ∈ Finset.antidiagonal a,
          embF F (affCoeff R i t j) * ((j.choose b : ℕ) : AlgRF F) *
          ((i.choose x.1 : ℕ) : AlgRF F) * ((t.choose x.2 : ℕ) : AlgRF F) *
          (T0 F) ^ (i - x.1) * w ^ (t - x.2) * z0 ^ (j - b) * v ^ x.2) *
        (Δ ^ b).coeff (k - a) := by
    intro j hj t _ i _
    have hj_le : j ≤ h := by
      have := (affDegYZ_le_iff R h).mp hR j (mem_support_iff.mp hj); omega
    exact taylor_expansion_monomial i t j h k hj_le (embF F (affCoeff R i t j)) w v z0 Δ
  rw [Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun t ht =>
    Finset.sum_congr rfl fun i hi => hterm j hj t ht i hi]
  have hrhs_eval : ∀ a b : ℕ,
      evalWVZ w v z0 (taylorCoeff R a b) * (Δ ^ b).coeff (k - a) =
        ∑ j ∈ R.support, ∑ t ∈ (R.coeff j).support, ∑ i ∈ ((R.coeff j).coeff t).support,
          (∑ x ∈ Finset.antidiagonal a,
            embF F (affCoeff R i t j) * ((j.choose b : ℕ) : AlgRF F) *
            ((i.choose x.1 : ℕ) : AlgRF F) * ((t.choose x.2 : ℕ) : AlgRF F) *
            (T0 F) ^ (i - x.1) * w ^ (t - x.2) * z0 ^ (j - b) * v ^ x.2) *
          (Δ ^ b).coeff (k - a) := by
    intro a b
    have hev : evalWVZ w v z0 (taylorCoeff R a b) =
        ∑ j ∈ R.support, ∑ t ∈ (R.coeff j).support, ∑ i ∈ ((R.coeff j).coeff t).support,
          ∑ x ∈ Finset.antidiagonal a,
            embF F (affCoeff R i t j) * ((j.choose b : ℕ) : AlgRF F) *
            ((i.choose x.1 : ℕ) : AlgRF F) * ((t.choose x.2 : ℕ) : AlgRF F) *
            (T0 F) ^ (i - x.1) * w ^ (t - x.2) * z0 ^ (j - b) * v ^ x.2 := by
      simp only [taylorCoeff, map_sum, map_mul, map_pow, evalWVZ_C, evalWVZ_X, evalWZ_C, evalWZ_X,
        eval_C, eval_X]
    rw [hev, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun t _ => ?_
    exact Finset.sum_mul _ _ _
  simp_rw [hrhs_eval]
  trans ∑ j ∈ R.support, ∑ t ∈ (R.coeff j).support,
      ∑ a ∈ Finset.range (k + 1), ∑ b ∈ Finset.range (h + 1),
      ∑ i ∈ ((R.coeff j).coeff t).support,
        (∑ x ∈ Finset.antidiagonal a,
          embF F (affCoeff R i t j) * ((j.choose b : ℕ) : AlgRF F) *
          ((i.choose x.1 : ℕ) : AlgRF F) * ((t.choose x.2 : ℕ) : AlgRF F) *
          (T0 F) ^ (i - x.1) * w ^ (t - x.2) * z0 ^ (j - b) * v ^ x.2) *
        (Δ ^ b).coeff (k - a)
  · refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
  trans ∑ j ∈ R.support,
      ∑ a ∈ Finset.range (k + 1), ∑ b ∈ Finset.range (h + 1),
      ∑ t ∈ (R.coeff j).support, ∑ i ∈ ((R.coeff j).coeff t).support,
        (∑ x ∈ Finset.antidiagonal a,
          embF F (affCoeff R i t j) * ((j.choose b : ℕ) : AlgRF F) *
          ((i.choose x.1 : ℕ) : AlgRF F) * ((t.choose x.2 : ℕ) : AlgRF F) *
          (T0 F) ^ (i - x.1) * w ^ (t - x.2) * z0 ^ (j - b) * v ^ x.2) *
        (Δ ^ b).coeff (k - a)
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_comm

/-- Convolution coefficient `powerCoeff N b m` = coefficient of `u^m` in `(∑_{j=1}^∞ N_j u^j)^b`.
Defined recursively on `b` (and only accesses `N j` for `1 ≤ j ≤ m`, and `< m` when `b ≥ 2`). -/
noncomputable def powerCoeff {R : Type*} [CommRing R] (N : ℕ → R) : ℕ → ℕ → R
  | 0, m => if m = 0 then 1 else 0
  | b + 1, m => ∑ j ∈ Finset.Icc 1 m, N j * powerCoeff N b (m - j)

lemma powerCoeff_eq_zero_of_lt {R : Type*} [CommRing R] (N : ℕ → R) {b m : ℕ} (h : m < b) :
    powerCoeff N b m = 0 := by
  induction b generalizing m with
  | zero => omega
  | succ b ih =>
    simp only [powerCoeff]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hj' := Finset.mem_Icc.mp hj
    rw [ih (by omega), mul_zero]

lemma powerCoeff_congr {R : Type*} [CommRing R] {N1 N2 : ℕ → R} {b m k : ℕ}
    (hmk : m ≤ k) (hN : ∀ j, 1 ≤ j → j ≤ k → N1 j = N2 j) :
    powerCoeff N1 b m = powerCoeff N2 b m := by
  induction b generalizing m with
  | zero => rfl
  | succ b ih =>
    simp only [powerCoeff]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := Finset.mem_Icc.mp hj
    rw [hN j hj'.1 (by omega), ih (by omega)]

lemma powerCoeff_congr_strict {R : Type*} [CommRing R] {N1 N2 : ℕ → R} {b m : ℕ}
    (hb : 2 ≤ b) (hN : ∀ j, 1 ≤ j → j < m → N1 j = N2 j) :
    powerCoeff N1 b m = powerCoeff N2 b m := by
  cases b with
  | zero => omega
  | succ b' =>
    simp only [powerCoeff]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := Finset.mem_Icc.mp hj
    by_cases hjm : j = m
    · subst hjm
      rw [Nat.sub_self, powerCoeff_eq_zero_of_lt N1 (by omega),
        powerCoeff_eq_zero_of_lt N2 (by omega), mul_zero, mul_zero]
    · rw [hN j hj'.1 (by omega),
        powerCoeff_congr (k := m - 1) (by omega) fun r hr1 hr2 => hN r hr1 (by omega)]

/-- Hensel numerator polynomials `henselNum R h k ∈ K[W][Z][V]` (Lemma 3.11), defined by strong
recursion on `k`: `c_k = henselNum R h k / (S_K R)^(2*k - 1)`. -/
noncomputable def henselNum (R : AffTriPoly F) (h : ℕ) : ℕ → TriWZV (AlgRF F)
  | 0 => 0
  | k + 1 =>
    let prev : ℕ → TriWZV (AlgRF F) := fun j => if j < k + 1 then henselNum R h j else 0
    (-(∑ a ∈ Finset.range (k + 2), ∑ b ∈ Finset.range (h + 1),
      if a = 0 ∧ b ≤ 1 then 0
      else taylorCoeff R a b * (Polynomial.C (S_K R)) ^ (2 * a + b - 2) *
        powerCoeff prev b (k + 1 - a)))

lemma henselNum_zero (R : AffTriPoly F) (h : ℕ) : henselNum R h 0 = 0 := by
  rw [henselNum]

lemma henselNum_succ (R : AffTriPoly F) (h : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    henselNum R h k =
      -(∑ a ∈ Finset.range (k + 1), ∑ b ∈ Finset.range (h + 1),
        if a = 0 ∧ b ≤ 1 then 0
        else taylorCoeff R a b * (Polynomial.C (S_K R)) ^ (2 * a + b - 2) *
          powerCoeff (henselNum R h) b (k - a)) := by
  cases k with
  | zero => omega
  | succ k' =>
    conv_lhs => rw [henselNum]
    congr 1
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    split_ifs with h01
    · rfl
    · congr 1
      by_cases ha0 : a = 0
      · subst ha0
        exact powerCoeff_congr_strict (by omega) fun j _ hj => by
          have hj' : j < k' + 1 := by omega
          simp [hj']
      · exact powerCoeff_congr (k := k') (by omega) fun j _ hj => by
          have hjk : j < k' + 1 := by omega
          simp [hjk]

/-- Both degree bounds of Lemma 3.11 (including the `V`-degree refinement `deg_V(N_k) ≤ k`):
for `k ≥ 1` and `affDegYZ R ≤ h` (`1 ≤ h`),
1. `(henselNum R h k).natDegree ≤ k`,
2. `degWVZ (henselNum R h k) ≤ 1 + (2 * k - 1) * (h - 1)`. -/
lemma henselNum_deg_bounds (R : AffTriPoly F) (h : ℕ) (hh : 1 ≤ h) (hR : affDegYZ R ≤ h) :
    ∀ k : ℕ, 1 ≤ k →
      (henselNum R h k).natDegree ≤ k ∧
      degWVZ (henselNum R h k) ≤ 1 + (2 * k - 1) * (h - 1) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    have hpow_deg : ∀ b m : ℕ, m < k → b ≤ m →
        (powerCoeff (henselNum R h) b m).natDegree ≤ m ∧
        degWVZ (powerCoeff (henselNum R h) b m) ≤ b + (2 * m - b) * (h - 1) := by
      intro b
      induction b with
      | zero =>
        intro m _ _
        simp only [powerCoeff]
        split_ifs with hm0
        · subst hm0
          have h1 : (1 : TriWZV (AlgRF F)) = Polynomial.C (1 : BiWZ (AlgRF F)) := (map_one _).symm
          rw [h1, natDegree_C, degWVZ_C, degWZ_one]
          exact ⟨le_rfl, Nat.zero_le _⟩
        · simp
      | succ b ihb =>
        intro m hmk hbm
        simp only [powerCoeff]
        refine ⟨natDegree_sum_le_of_forall_le _ _ fun j hj => ?_,
          degWVZ_sum_le _ _ _ fun j hj => ?_⟩
        · have hj' := Finset.mem_Icc.mp hj
          by_cases hlt : m - j < b
          · rw [powerCoeff_eq_zero_of_lt _ hlt, mul_zero, natDegree_zero]; exact Nat.zero_le _
          · have h1 := (ih j (by omega) hj'.1).1
            have h2 := (ihb (m - j) (by omega) (by omega)).1
            exact natDegree_mul_le.trans (by omega)
        · have hj' := Finset.mem_Icc.mp hj
          by_cases hlt : m - j < b
          · rw [powerCoeff_eq_zero_of_lt _ hlt, mul_zero, degWVZ_zero]; exact Nat.zero_le _
          · have h1 := (ih j (by omega) hj'.1).2
            have h2 := (ihb (m - j) (by omega) (by omega)).2
            have hmul := degWVZ_mul_le (henselNum R h j) (powerCoeff (henselNum R h) b (m - j))
            have hcalc : (1 + (2 * j - 1) * (h - 1)) + (b + (2 * (m - j) - b) * (h - 1)) =
                (b + 1) + (2 * m - (b + 1)) * (h - 1) := by
              zify [(show 1 ≤ 2 * j by omega), (show b ≤ 2 * (m - j) by omega),
                (show b + 1 ≤ 2 * m by omega), (show j ≤ m by omega), hh]
              ring
            omega
    -- Same bound for `powerCoeff` at `m = k` when `b ≥ 2` (only accesses `j < k`).
    have hpow_deg_k : ∀ b : ℕ, 2 ≤ b → b ≤ k →
        (powerCoeff (henselNum R h) b k).natDegree ≤ k ∧
        degWVZ (powerCoeff (henselNum R h) b k) ≤ b + (2 * k - b) * (h - 1) := by
      intro b hb2 hbk
      cases b with
      | zero => omega
      | succ b' =>
        simp only [powerCoeff]
        refine ⟨natDegree_sum_le_of_forall_le _ _ fun j hj => ?_,
          degWVZ_sum_le _ _ _ fun j hj => ?_⟩
        · have hj' := Finset.mem_Icc.mp hj
          by_cases hlt : k - j < b'
          · rw [powerCoeff_eq_zero_of_lt _ hlt, mul_zero, natDegree_zero]; exact Nat.zero_le _
          · have hjk : j < k := by omega
            have h1 := (ih j hjk hj'.1).1
            have h2 := (hpow_deg b' (k - j) (by omega) (by omega)).1
            exact natDegree_mul_le.trans (by omega)
        · have hj' := Finset.mem_Icc.mp hj
          by_cases hlt : k - j < b'
          · rw [powerCoeff_eq_zero_of_lt _ hlt, mul_zero, degWVZ_zero]; exact Nat.zero_le _
          · have hjk : j < k := by omega
            have h1 := (ih j hjk hj'.1).2
            have h2 := (hpow_deg b' (k - j) (by omega) (by omega)).2
            have hmul := degWVZ_mul_le (henselNum R h j) (powerCoeff (henselNum R h) b' (k - j))
            have hcalc : (1 + (2 * j - 1) * (h - 1)) + (b' + (2 * (k - j) - b') * (h - 1)) =
                (b' + 1) + (2 * k - (b' + 1)) * (h - 1) := by
              zify [(show 1 ≤ 2 * j by omega), (show b' ≤ 2 * (k - j) by omega),
                (show b' + 1 ≤ 2 * k by omega), (show j ≤ k by omega), hh]
              ring
            omega
    rw [henselNum_succ R h hk, natDegree_neg, degWVZ_neg]
    have hS_degWVZ : degWVZ (Polynomial.C (S_K R) : TriWZV (AlgRF F)) ≤ h - 1 := by
      rw [degWVZ_C]; exact degWZ_S_K_le R h hR
    refine ⟨natDegree_sum_le_of_forall_le _ _ fun a ha => natDegree_sum_le_of_forall_le _ _ fun b _ => ?_,
      degWVZ_sum_le _ _ _ fun a ha => degWVZ_sum_le _ _ _ fun b hb => ?_⟩
    · have ha' : a ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      split_ifs with h01
      · simp
      · by_cases hlt : k - a < b
        · rw [powerCoeff_eq_zero_of_lt _ hlt, mul_zero, natDegree_zero]; exact Nat.zero_le _
        · have hA_deg := natDegree_taylorCoeff_le R a b
          have hS_deg : ((Polynomial.C (S_K R) : TriWZV (AlgRF F)) ^ (2 * a + b - 2)).natDegree = 0 := by
            rw [← map_pow, natDegree_C]
          have hP_deg : (powerCoeff (henselNum R h) b (k - a)).natDegree ≤ k - a := by
            by_cases ha0 : a = 0
            · subst ha0; simp only [Nat.sub_zero]; exact (hpow_deg_k b (by omega) (by omega)).1
            · exact (hpow_deg b (k - a) (by omega) (by omega)).1
          calc (taylorCoeff R a b * Polynomial.C (S_K R) ^ (2 * a + b - 2) *
                powerCoeff (henselNum R h) b (k - a)).natDegree
              ≤ (taylorCoeff R a b * Polynomial.C (S_K R) ^ (2 * a + b - 2)).natDegree +
                (powerCoeff (henselNum R h) b (k - a)).natDegree := natDegree_mul_le
            _ ≤ (taylorCoeff R a b).natDegree + (Polynomial.C (S_K R) ^ (2 * a + b - 2)).natDegree +
                (powerCoeff (henselNum R h) b (k - a)).natDegree := Nat.add_le_add_right natDegree_mul_le _
            _ ≤ k := by omega
    · have ha' : a ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      have hb_le_h : b ≤ h := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
      split_ifs with h01
      · simp
      · by_cases hlt : k - a < b
        · rw [powerCoeff_eq_zero_of_lt _ hlt, mul_zero, degWVZ_zero]; exact Nat.zero_le _
        · have hA_deg := degWVZ_taylorCoeff_le R h a b hR
          have hS_pow : degWVZ ((Polynomial.C (S_K R) : TriWZV (AlgRF F)) ^ (2 * a + b - 2)) ≤
              (2 * a + b - 2) * (h - 1) :=
            (degWVZ_pow_le _ _).trans (Nat.mul_le_mul_left _ hS_degWVZ)
          have hP_deg : degWVZ (powerCoeff (henselNum R h) b (k - a)) ≤
              b + (2 * (k - a) - b) * (h - 1) := by
            by_cases ha0 : a = 0
            · subst ha0; simp only [Nat.sub_zero]; exact (hpow_deg_k b (by omega) (by omega)).2
            · exact (hpow_deg b (k - a) (by omega) (by omega)).2
          have hmul1 := degWVZ_mul_le (taylorCoeff R a b * Polynomial.C (S_K R) ^ (2 * a + b - 2))
            (powerCoeff (henselNum R h) b (k - a))
          have hmul2 := degWVZ_mul_le (taylorCoeff R a b) (Polynomial.C (S_K R) ^ (2 * a + b - 2))
          have hcalc : (h - b) + (2 * a + b - 2) * (h - 1) + (b + (2 * (k - a) - b) * (h - 1)) =
              1 + (2 * k - 1) * (h - 1) := by
            zify [hb_le_h, (show 2 ≤ 2 * a + b by omega),
              (show b ≤ 2 * (k - a) by omega), (show 1 ≤ 2 * k by omega), ha', hh]
            ring
          omega

/-- Hensel coefficient uniqueness: if `Δ(u) ∈ K[u]` satisfies `Δ.coeff 0 = 0`,
`evalWZ w z0 (S_K R) ≠ 0`, and `R(T₀ + u, w + v*u, z₀ + Δ(u)) = 0` in `K[u]`,
then for every `k ≥ 1`, `(S_K R)(w, z₀)^(2k - 1) * Δ.coeff k = henselNum R h k (w, v, z₀)`. -/
lemma hensel_coeff_eq_evalWVZ (R : AffTriPoly F) (h : ℕ) (hR : affDegYZ R ≤ h)
    (w v z0 : AlgRF F) (hS : evalWZ w z0 (S_K R) ≠ 0)
    (Δ : Polynomial (AlgRF F)) (hΔ0 : Δ.coeff 0 = 0)
    (hvanish :
      Polynomial.eval₂RingHom
        (Polynomial.eval₂RingHom
          (Polynomial.eval₂RingHom (Polynomial.C.comp (embF F)) (Polynomial.C (T0 F) + X))
          (Polynomial.C w + Polynomial.C v * X))
        (Polynomial.C z0 + Δ) R = 0) :
    ∀ k : ℕ, 1 ≤ k →
      (evalWZ w z0 (S_K R)) ^ (2 * k - 1) * Δ.coeff k = evalWVZ w v z0 (henselNum R h k) := by
  set s := evalWZ w z0 (S_K R)
  -- First show `Δ^b` has `coeff m = 0` for `m < b` (since `Δ.coeff 0 = 0`).
  have hΔ_pow_lt : ∀ b m : ℕ, m < b → (Δ ^ b).coeff m = 0 := by
    intro b
    induction b with
    | zero => intro m h; omega
    | succ b ih =>
      intro m h
      rw [pow_succ', coeff_mul]
      refine Finset.sum_eq_zero fun x hx => ?_
      have hxs := Finset.mem_antidiagonal.mp hx
      by_cases hx1 : x.1 = 0
      · rw [hx1, hΔ0, zero_mul]
      · rw [ih x.2 (by omega), mul_zero]
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    -- Relate `evalWVZ (powerCoeff (henselNum R h) b m)` to `s^(2*m - b) * (Δ^b).coeff m`.
    have hpow_eval : ∀ b m : ℕ, (m < k ∨ (m = k ∧ 2 ≤ b)) → b ≤ m →
        evalWVZ w v z0 (powerCoeff (henselNum R h) b m) =
          s ^ (2 * m - b) * (Δ ^ b).coeff m := by
      intro b
      induction b with
      | zero =>
        intro m _ _
        simp only [powerCoeff, pow_zero, coeff_one]
        split_ifs with hm0
        · subst hm0; simp
        · simp
      | succ b ihb =>
        intro m hcond hbm
        simp only [powerCoeff, map_sum, map_mul]
        rw [pow_succ', coeff_mul, Finset.mul_sum]
        have hsum_Icc : (∑ x ∈ Finset.antidiagonal m, s ^ (2 * m - (b + 1)) * (Δ.coeff x.1 * (Δ ^ b).coeff x.2)) =
            ∑ j ∈ Finset.Icc 1 m, s ^ (2 * m - (b + 1)) * (Δ.coeff j * (Δ ^ b).coeff (m - j)) := by
          rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x y => s ^ (2 * m - (b + 1)) * (Δ.coeff x * (Δ ^ b).coeff y)) m]
          rw [Finset.sum_range_succ']
          simp only [hΔ0, zero_mul, mul_zero, add_zero]
          refine Finset.sum_nbij (fun j => j + 1) ?_ ?_ ?_ ?_
          · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; dsimp only; omega
          · intro j1 _ j2 _ h; dsimp only at h; omega
          · intro j hj; rw [Finset.mem_coe, Finset.mem_Icc] at hj
            exact ⟨j - 1, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by dsimp only; omega⟩
          · intro j _; rfl
        rw [hsum_Icc]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj' := Finset.mem_Icc.mp hj
        by_cases hlt : m - j < b
        · rw [powerCoeff_eq_zero_of_lt _ hlt, map_zero, mul_zero, hΔ_pow_lt b (m - j) hlt, mul_zero, mul_zero]
        · have hjk : j < k := by
            rcases hcond with hlt_k | ⟨rfl, hb2⟩
            · omega
            · omega
          have h1 := ih j hjk hj'.1
          have h2 := ihb (m - j) (Or.inl (by omega)) (by omega)
          rw [← h1, h2]
          have hexp : (2 * j - 1) + (2 * (m - j) - b) = 2 * m - (b + 1) := by omega
          calc s ^ (2 * j - 1) * Δ.coeff j * (s ^ (2 * (m - j) - b) * (Δ ^ b).coeff (m - j))
              = (s ^ (2 * j - 1) * s ^ (2 * (m - j) - b)) * (Δ.coeff j * (Δ ^ b).coeff (m - j)) := by ring
            _ = s ^ (2 * m - (b + 1)) * (Δ.coeff j * (Δ ^ b).coeff (m - j)) := by rw [← pow_add, hexp]
    -- Take `.coeff k` of `hvanish = 0` via `taylor_expansion_poly`.
    have hcoeff0 : ∑ a ∈ Finset.range (k + 1), ∑ b ∈ Finset.range (h + 1),
        evalWVZ w v z0 (taylorCoeff R a b) * (Δ ^ b).coeff (k - a) = 0 := by
      have ht := taylor_expansion_poly R h hR w v z0 Δ k
      dsimp only at ht
      rw [hvanish, coeff_zero] at ht
      exact ht.symm
    -- Separate the `(a = 0, b = 1)` term (`s * Δ.coeff k`) and multiply by `s^(2*k - 2)`.
    have hmul0 : s ^ (2 * k - 2) * (∑ a ∈ Finset.range (k + 1), ∑ b ∈ Finset.range (h + 1),
        evalWVZ w v z0 (taylorCoeff R a b) * (Δ ^ b).coeff (k - a)) = 0 := by
      rw [hcoeff0, mul_zero]
    rw [Finset.mul_sum] at hmul0
    have hsplit : ∑ a ∈ Finset.range (k + 1), s ^ (2 * k - 2) *
        (∑ b ∈ Finset.range (h + 1), evalWVZ w v z0 (taylorCoeff R a b) * (Δ ^ b).coeff (k - a)) =
        s ^ (2 * k - 1) * Δ.coeff k +
        ∑ a ∈ Finset.range (k + 1), ∑ b ∈ Finset.range (h + 1),
          if a = 0 ∧ b ≤ 1 then 0
          else evalWVZ w v z0 (taylorCoeff R a b) * s ^ (2 * a + b - 2) *
            evalWVZ w v z0 (powerCoeff (henselNum R h) b (k - a)) := by
      -- First split `a = 0` vs `a ≥ 1`.
      have h0_mem : 0 ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
      rw [← Finset.add_sum_erase _ _ h0_mem]
      symm
      rw [← Finset.add_sum_erase _ _ h0_mem, ← add_assoc]
      congr 1
      · -- `a = 0`: split `b = 0` (gives `(Δ^0).coeff k = 0`), `b = 1` (gives `s^(2k-1) * Δ.coeff k`), and `b ≥ 2`.
        have h1_mem : 1 ∈ Finset.range (h + 1) := by
          -- Note if `h = 0`, `S_K R = 0`, contradicting `hS`!
          have hh1 : 1 ≤ h := by
            by_contra hh0
            have h0 : h = 0 := by omega
            have hdegZ0 : R.natDegree = 0 := by
              have := (natDegree_le_affDegYZ R).trans hR; omega
            have hRd0 : R.derivative = 0 := by rw [eq_C_of_natDegree_eq_zero hdegZ0, derivative_C]
            exact hS (by dsimp only [s]; rw [S_K_eq_R0_deriv, hRd0, R0_K, Polynomial.map_zero, map_zero])
          exact Finset.mem_range.mpr (by omega)
        have hb0_mem : 0 ∈ (Finset.range (h + 1)).erase 1 :=
          Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
        rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ h1_mem, ← Finset.add_sum_erase _ _ hb0_mem]
        symm
        rw [← Finset.add_sum_erase _ _ h1_mem, ← Finset.add_sum_erase _ _ hb0_mem]
        simp only [true_and, le_refl, ↓reduceIte, Nat.zero_le, zero_add, Nat.sub_zero]
        have hterm0 : s ^ (2 * k - 2) * (evalWVZ w v z0 (taylorCoeff R 0 0) * (Δ ^ 0).coeff k) = 0 := by
          rw [pow_zero, coeff_one, if_neg (by omega), mul_zero, mul_zero]
        have hterm1 : s ^ (2 * k - 2) * (evalWVZ w v z0 (taylorCoeff R 0 1) * (Δ ^ 1).coeff k) =
            s ^ (2 * k - 1) * Δ.coeff k := by
          rw [taylorCoeff_zero_one, evalWVZ_C, pow_one]
          have hexp : 2 * k - 2 + 1 = 2 * k - 1 := by omega
          calc s ^ (2 * k - 2) * (s * Δ.coeff k) = (s ^ (2 * k - 2) * s ^ 1) * Δ.coeff k := by ring
            _ = s ^ (2 * k - 1) * Δ.coeff k := by rw [← pow_add, hexp]
        rw [hterm0, hterm1, zero_add]
        congr 1
        refine Finset.sum_congr rfl fun b hb => ?_
        have hb1 : b ≠ 1 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hb)).1
        have hb0 : b ≠ 0 := (Finset.mem_erase.mp hb).1
        have hb2 : 2 ≤ b := by omega
        rw [if_neg (by omega : ¬ b ≤ 1)]
        by_cases hlt : k < b
        · rw [hΔ_pow_lt b k hlt, powerCoeff_eq_zero_of_lt _ hlt, map_zero, mul_zero, mul_zero, mul_zero]
        · rw [hpow_eval b k (Or.inr ⟨rfl, hb2⟩) (by omega)]
          have hexp : (2 * 0 + b - 2) + (2 * k - b) = 2 * k - 2 := by omega
          symm
          calc evalWVZ w v z0 (taylorCoeff R 0 b) * s ^ (2 * 0 + b - 2) * (s ^ (2 * k - b) * (Δ ^ b).coeff k)
              = (s ^ (2 * 0 + b - 2) * s ^ (2 * k - b)) * (evalWVZ w v z0 (taylorCoeff R 0 b) * (Δ ^ b).coeff k) := by ring
            _ = s ^ (2 * k - 2) * (evalWVZ w v z0 (taylorCoeff R 0 b) * (Δ ^ b).coeff k) := by rw [← pow_add, hexp]
      · -- `a ≥ 1`:
        refine Finset.sum_congr rfl fun a ha => ?_
        have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
        have ha_le : a ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_of_mem_erase ha))
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [if_neg (by omega : ¬ (a = 0 ∧ b ≤ 1))]
        by_cases hlt : k - a < b
        · rw [hΔ_pow_lt b (k - a) hlt, powerCoeff_eq_zero_of_lt _ hlt, map_zero, mul_zero, mul_zero, mul_zero]
        · rw [hpow_eval b (k - a) (Or.inl (by omega)) (by omega)]
          have hexp : (2 * a + b - 2) + (2 * (k - a) - b) = 2 * k - 2 := by omega
          calc evalWVZ w v z0 (taylorCoeff R a b) * s ^ (2 * a + b - 2) *
                (s ^ (2 * (k - a) - b) * (Δ ^ b).coeff (k - a))
              = (s ^ (2 * a + b - 2) * s ^ (2 * (k - a) - b)) *
                (evalWVZ w v z0 (taylorCoeff R a b) * (Δ ^ b).coeff (k - a)) := by ring
            _ = s ^ (2 * k - 2) * (evalWVZ w v z0 (taylorCoeff R a b) * (Δ ^ b).coeff (k - a)) := by
                  rw [← pow_add, hexp]
    rw [hsplit] at hmul0
    have heval_neg : ∀ G : TriWZV (AlgRF F), evalWVZ w v z0 (-G) = -evalWVZ w v z0 G := fun G =>
      eq_neg_of_add_eq_zero_left (by
        have h0 : -G + G = 0 := neg_add_cancel G
        rw [← (evalWVZ w v z0).map_add, h0, map_zero])
    rw [henselNum_succ R h hk, heval_neg]
    have hsum_eq : evalWVZ w v z0 (∑ a ∈ Finset.range (k + 1), ∑ b ∈ Finset.range (h + 1),
        if a = 0 ∧ b ≤ 1 then 0
        else taylorCoeff R a b * Polynomial.C (S_K R) ^ (2 * a + b - 2) *
          powerCoeff (henselNum R h) b (k - a)) =
        ∑ a ∈ Finset.range (k + 1), ∑ b ∈ Finset.range (h + 1),
          if a = 0 ∧ b ≤ 1 then 0
          else evalWVZ w v z0 (taylorCoeff R a b) * s ^ (2 * a + b - 2) *
            evalWVZ w v z0 (powerCoeff (henselNum R h) b (k - a)) := by
      simp only [map_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      split_ifs
      · simp
      · simp only [map_mul, map_pow, evalWVZ_C, s]
    rw [hsum_eq]
    linear_combination hmul0

/-- Pullback polynomial `F_z(W, V, Z) ∈ K[W][Z][V]` of the agreement hyperplane `H_z` along the
Hensel map `Φ`, cleared of the common denominator `S(W, Z)^(2*e*d - 1)`. -/
noncomputable def pullbackPoly (R : AffTriPoly F) (h e d : ℕ) (f g : F → F) (z : F) :
    TriWZV (AlgRF F) :=
  (Polynomial.C (S_K R)) ^ (2 * e * d - 1) *
    (Polynomial.C X - Polynomial.C (Polynomial.C (Polynomial.C (embF F (f z)))) -
      (Polynomial.C (Polynomial.C (X ^ e)) +
        Polynomial.C (Polynomial.C (Polynomial.C (embF F z - (T0 F) ^ e))) * X ^ e) *
        Polynomial.C (Polynomial.C (Polynomial.C (embF F (g z))))) +
  ∑ j ∈ Finset.Icc 1 d,
    Polynomial.C (Polynomial.C (Polynomial.C ((embF F z - (T0 F) ^ e) ^ j))) *
      (Polynomial.C (S_K R)) ^ (2 * e * (d - j)) * henselNum R h (e * j)

lemma natDegree_pullbackPoly_le (R : AffTriPoly F) (h e d : ℕ)
    (hh : 1 ≤ h) (he : 1 ≤ e) (hd : 1 ≤ d) (hR : affDegYZ R ≤ h) (f g : F → F) (z : F) :
    (pullbackPoly R h e d f g z).natDegree ≤ e * d := by
  refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
  · refine natDegree_mul_le.trans ?_
    have hS0 : ((Polynomial.C (S_K R) : TriWZV (AlgRF F)) ^ (2 * e * d - 1)).natDegree = 0 := by
      rw [← map_pow, natDegree_C]
    have hlin : (Polynomial.C X - Polynomial.C (Polynomial.C (Polynomial.C (embF F (f z)))) -
        (Polynomial.C (Polynomial.C (X ^ e)) +
          Polynomial.C (Polynomial.C (Polynomial.C (embF F z - (T0 F) ^ e))) * X ^ e) *
          Polynomial.C (Polynomial.C (Polynomial.C (embF F (g z)))) : TriWZV (AlgRF F)).natDegree ≤ e := by
      refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · exact (natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
      · refine natDegree_mul_le.trans ?_
        have h1 : (Polynomial.C (Polynomial.C (X ^ e)) +
            Polynomial.C (Polynomial.C (Polynomial.C (embF F z - (T0 F) ^ e))) * X ^ e :
            TriWZV (AlgRF F)).natDegree ≤ e :=
          (natDegree_add_le _ _).trans (max_le (by simp) (natDegree_C_mul_X_pow_le _ _))
        have h2 : (Polynomial.C (Polynomial.C (Polynomial.C (embF F (g z)))) :
            TriWZV (AlgRF F)).natDegree = 0 := natDegree_C _
        omega
    have hed : e ≤ e * d := Nat.le_mul_of_pos_right e hd
    omega
  · refine natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
    have hj' := Finset.mem_Icc.mp hj
    have hC0 : (Polynomial.C (Polynomial.C (Polynomial.C ((embF F z - (T0 F) ^ e) ^ j))) *
        (Polynomial.C (S_K R) : TriWZV (AlgRF F)) ^ (2 * e * (d - j))).natDegree = 0 := by
      rw [← map_pow, ← map_mul, natDegree_C]
    have hN := (henselNum_deg_bounds R h hh hR (e * j) (by nlinarith)).1
    have hmul := natDegree_mul_le (p := Polynomial.C (Polynomial.C (Polynomial.C ((embF F z - (T0 F) ^ e) ^ j))) *
      (Polynomial.C (S_K R) : TriWZV (AlgRF F)) ^ (2 * e * (d - j))) (q := henselNum R h (e * j))
    have hejd : e * j ≤ e * d := Nat.mul_le_mul_left e hj'.2
    omega

lemma degWVZ_pullbackPoly_le (R : AffTriPoly F) (h e d : ℕ)
    (hh : 1 ≤ h) (he : 1 ≤ e) (hd : 1 ≤ d) (hR : affDegYZ R ≤ h) (f g : F → F) (z : F) :
    degWVZ (pullbackPoly R h e d f g z) ≤ 2 * e * d * h := by
  have hS_deg : degWVZ (Polynomial.C (S_K R) : TriWZV (AlgRF F)) ≤ h - 1 := by
    rw [degWVZ_C]; exact degWZ_S_K_le R h hR
  have hconst_deg : ∀ c : AlgRF F, degWVZ (Polynomial.C (Polynomial.C (Polynomial.C c)) : TriWZV (AlgRF F)) = 0 := by
    intro c; rw [degWVZ_C, degWZ_C, natDegree_C]
  refine (degWVZ_add_le _ _).trans (max_le ?_ ?_)
  · refine (degWVZ_mul_le _ _).trans ?_
    have h1 : degWVZ ((Polynomial.C (S_K R) : TriWZV (AlgRF F)) ^ (2 * e * d - 1)) ≤
        (2 * e * d - 1) * (h - 1) :=
      (degWVZ_pow_le _ _).trans (Nat.mul_le_mul_left _ hS_deg)
    have h2 : degWVZ (Polynomial.C X - Polynomial.C (Polynomial.C (Polynomial.C (embF F (f z)))) -
        (Polynomial.C (Polynomial.C (X ^ e)) +
          Polynomial.C (Polynomial.C (Polynomial.C (embF F z - (T0 F) ^ e))) * X ^ e) *
          Polynomial.C (Polynomial.C (Polynomial.C (embF F (g z)))) : TriWZV (AlgRF F)) ≤ e := by
      refine (degWVZ_sub_le _ _).trans (max_le ?_ ?_)
      · refine (degWVZ_sub_le _ _).trans (max_le ?_ ?_)
        · rw [degWVZ_C, degWZ_X]; exact he
        · rw [hconst_deg]; exact Nat.zero_le _
      · refine (degWVZ_mul_le _ _).trans ?_
        rw [hconst_deg, add_zero]
        refine (degWVZ_add_le _ _).trans (max_le ?_ ?_)
        · rw [degWVZ_C, degWZ_C, natDegree_X_pow]
        · refine (degWVZ_mul_le _ _).trans ?_
          rw [hconst_deg, zero_add]
          simpa [degWVZ_X] using degWVZ_pow_le (X : TriWZV (AlgRF F)) e
    have hcalc : (2 * e * d - 1) * (h - 1) + e ≤ 2 * e * d * h := by
      have h1_le : 1 ≤ 2 * e * d := by nlinarith
      zify [h1_le, hh]
      nlinarith
    omega
  · refine degWVZ_sum_le _ _ _ fun j hj => ?_
    have hj' := Finset.mem_Icc.mp hj
    have h1 : degWVZ (Polynomial.C (Polynomial.C (Polynomial.C ((embF F z - (T0 F) ^ e) ^ j))) *
        (Polynomial.C (S_K R) : TriWZV (AlgRF F)) ^ (2 * e * (d - j))) ≤
        2 * e * (d - j) * (h - 1) := by
      refine (degWVZ_mul_le _ _).trans ?_
      rw [hconst_deg, zero_add]
      exact (degWVZ_pow_le _ _).trans (Nat.mul_le_mul_left _ hS_deg)
    have h2 := (henselNum_deg_bounds R h hh hR (e * j) (by nlinarith)).2
    have hmul := degWVZ_mul_le
      (Polynomial.C (Polynomial.C (Polynomial.C ((embF F z - (T0 F) ^ e) ^ j))) *
        (Polynomial.C (S_K R) : TriWZV (AlgRF F)) ^ (2 * e * (d - j)))
      (henselNum R h (e * j))
    have hcalc : 2 * e * (d - j) * (h - 1) + (1 + (2 * (e * j) - 1) * (h - 1)) ≤ 2 * e * d * h := by
      have h1_le : 1 ≤ 2 * (e * j) := by nlinarith
      zify [hj'.2, h1_le, hh]
      nlinarith
    omega

/-- Reconstruction map `Φ : K^3 → K × K × K[X]_{≤ d}` defined on `{S_K R ≠ 0}`:
`(w, v, z₀) ↦ (w^e - T₀^e * v^e, v^e, z₀ + ∑_{j=1}^d (N_{ej}(w, v, z₀) / S(w, z₀)^(2ej - 1)) * (X - T₀^e)^j)`. -/
noncomputable def reconstructTriple (R : AffTriPoly F) (h e d : ℕ) (w v z0 : AlgRF F) :
    AlgRF F × AlgRF F × Polynomial (AlgRF F) :=
  let s := evalWZ w z0 (S_K R)
  (w ^ e - (T0 F) ^ e * v ^ e,
   v ^ e,
   Polynomial.C z0 + ∑ j ∈ Finset.Icc 1 d,
     Polynomial.C (evalWVZ w v z0 (henselNum R h (e * j)) / s ^ (2 * (e * j) - 1)) *
       (X - Polynomial.C ((T0 F) ^ e)) ^ j)

lemma reconstructTriple_natDegree_le (R : AffTriPoly F) (h e d : ℕ) (w v z0 : AlgRF F) :
    (reconstructTriple R h e d w v z0).2.2.natDegree ≤ d := by
  refine (natDegree_add_le _ _).trans (max_le (by simp) ?_)
  refine natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
  have hj' := Finset.mem_Icc.mp hj
  refine (natDegree_C_mul_le _ _).trans ?_
  refine natDegree_pow_le.trans ?_
  rw [natDegree_X_sub_C, mul_one]
  exact hj'.2

/-- `reconstructTriple` is injective on `K^3` whenever `affIsCharPow F e`. -/
lemma reconstructTriple_injective (R : AffTriPoly F) (h e d : ℕ) (he : affIsCharPow F e) :
    Function.Injective (fun p : AlgRF F × AlgRF F × AlgRF F => reconstructTriple R h e d p.1 p.2.1 p.2.2) := by
  rintro ⟨w1, v1, z1⟩ ⟨w2, v2, z2⟩ hEq
  haveI : Algebra F (AlgRF F) := (embF F).toAlgebra
  have h1 := congrArg Prod.fst hEq
  have h2 := congrArg (fun x => x.2.1) hEq
  have h3 := congrArg (fun x => x.2.2.eval ((T0 F) ^ e)) hEq
  dsimp only [reconstructTriple] at h1 h2 h3
  have hv : v1 = v2 := he.pow_injective (R := AlgRF F) h2
  have hw_pow : w1 ^ e = w2 ^ e := by rw [hv] at h1; linear_combination h1
  have hw : w1 = w2 := he.pow_injective (R := AlgRF F) hw_pow
  have heval_sum : ∀ w v z0 : AlgRF F,
      (Polynomial.C z0 + ∑ j ∈ Finset.Icc 1 d,
        Polynomial.C (evalWVZ w v z0 (henselNum R h (e * j)) /
          (evalWZ w z0 (S_K R)) ^ (2 * (e * j) - 1)) *
          (X - Polynomial.C ((T0 F) ^ e)) ^ j).eval ((T0 F) ^ e) = z0 := by
    intro w v z0
    simp only [eval_add, eval_C, eval_finset_sum, eval_mul, eval_pow, eval_sub, eval_X, sub_self]
    have hsum0 : (∑ j ∈ Finset.Icc 1 d,
        evalWVZ w v z0 (henselNum R h (e * j)) / (evalWZ w z0 (S_K R)) ^ (2 * (e * j) - 1) *
          (0 : AlgRF F) ^ j) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have hj' := Finset.mem_Icc.mp hj
      rw [zero_pow (by omega), mul_zero]
    rw [hsum0, add_zero]
  rw [heval_sum, heval_sum] at h3
  exact Prod.ext hw (Prod.ext hv h3)

/-- Exact agreement equivalence on `{S_K R ≠ 0}`:
`pullbackPoly(w, v, z₀) = 0 ↔ Φ(w, v, z₀)` satisfies the agreement equation at `z`. -/
lemma evalWVZ_pullbackPoly_eq_zero_iff (R : AffTriPoly F) (h e d : ℕ) (he : 1 ≤ e) (hd : 1 ≤ d)
    (f g : F → F) (z : F) (w v z0 : AlgRF F) (hS : evalWZ w z0 (S_K R) ≠ 0) :
    evalWVZ w v z0 (pullbackPoly R h e d f g z) = 0 ↔
      embF F (f z) + ((reconstructTriple R h e d w v z0).1 +
        (reconstructTriple R h e d w v z0).2.1 * embF F z) * embF F (g z) =
        (reconstructTriple R h e d w v z0).2.2.eval (embF F z) := by
  set s := evalWZ w z0 (S_K R)
  have hs_pow : s ^ (2 * e * d - 1) ≠ 0 := pow_ne_zero _ hS
  have heval_lhs : evalWVZ w v z0 (pullbackPoly R h e d f g z) =
      s ^ (2 * e * d - 1) * ((reconstructTriple R h e d w v z0).2.2.eval (embF F z) -
        (embF F (f z) + ((reconstructTriple R h e d w v z0).1 +
          (reconstructTriple R h e d w v z0).2.1 * embF F z) * embF F (g z))) := by
    have hev_lin : evalWVZ w v z0
        (Polynomial.C X - Polynomial.C (Polynomial.C (Polynomial.C (embF F (f z)))) -
          (Polynomial.C (Polynomial.C (X ^ e)) +
            Polynomial.C (Polynomial.C (Polynomial.C (embF F z - (T0 F) ^ e))) * X ^ e) *
            Polynomial.C (Polynomial.C (Polynomial.C (embF F (g z))))) =
        z0 - embF F (f z) - (w ^ e + (embF F z - T0 F ^ e) * v ^ e) * embF F (g z) := by
      have hsub1 := (evalWVZ w v z0).map_sub
        (Polynomial.C X - Polynomial.C (Polynomial.C (Polynomial.C (embF F (f z)))))
        ((Polynomial.C (Polynomial.C (X ^ e)) +
          Polynomial.C (Polynomial.C (Polynomial.C (embF F z - (T0 F) ^ e))) * X ^ e) *
          Polynomial.C (Polynomial.C (Polynomial.C (embF F (g z)))))
      have hsub2 := (evalWVZ w v z0).map_sub
        (Polynomial.C X) (Polynomial.C (Polynomial.C (Polynomial.C (embF F (f z)))))
      have hmul := (evalWVZ w v z0).map_mul
        (Polynomial.C (Polynomial.C (X ^ e)) +
          Polynomial.C (Polynomial.C (Polynomial.C (embF F z - (T0 F) ^ e))) * X ^ e)
        (Polynomial.C (Polynomial.C (Polynomial.C (embF F (g z)))))
      have hadd := (evalWVZ w v z0).map_add
        (Polynomial.C (Polynomial.C (X ^ e)))
        (Polynomial.C (Polynomial.C (Polynomial.C (embF F z - (T0 F) ^ e))) * X ^ e)
      rw [hsub1, hsub2, hmul, hadd, (evalWVZ w v z0).map_mul, (evalWVZ w v z0).map_pow,
        evalWVZ_C, evalWVZ_C, evalWVZ_C, evalWVZ_C, evalWVZ_C, evalWVZ_X, evalWZ_X,
        evalWZ_C, evalWZ_C, evalWZ_C, evalWZ_C, eval_C, eval_C, eval_C, eval_pow, eval_X]
    have hev_pb : evalWVZ w v z0 (pullbackPoly R h e d f g z) =
        s ^ (2 * e * d - 1) * (z0 - embF F (f z) - (w ^ e + (embF F z - T0 F ^ e) * v ^ e) * embF F (g z)) +
        ∑ j ∈ Finset.Icc 1 d, (embF F z - T0 F ^ e) ^ j * s ^ (2 * e * (d - j)) *
          evalWVZ w v z0 (henselNum R h (e * j)) := by
      unfold pullbackPoly
      rw [(evalWVZ w v z0).map_add, (evalWVZ w v z0).map_mul, (evalWVZ w v z0).map_pow,
        evalWVZ_C, hev_lin, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [(evalWVZ w v z0).map_mul, (evalWVZ w v z0).map_mul, (evalWVZ w v z0).map_pow,
        evalWVZ_C, evalWVZ_C, evalWZ_C, eval_C]
    rw [hev_pb]
    simp only [reconstructTriple, eval_add, eval_C, eval_finset_sum, eval_mul, eval_pow,
      eval_sub, eval_X]
    have hsum_eq : s ^ (2 * e * d - 1) * (∑ j ∈ Finset.Icc 1 d,
        evalWVZ w v z0 (henselNum R h (e * j)) / s ^ (2 * (e * j) - 1) * (embF F z - T0 F ^ e) ^ j) =
        ∑ j ∈ Finset.Icc 1 d,
          (embF F z - T0 F ^ e) ^ j * s ^ (2 * e * (d - j)) * evalWVZ w v z0 (henselNum R h (e * j)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' := Finset.mem_Icc.mp hj
      have hexp : 2 * e * d - 1 = 2 * e * (d - j) + (2 * (e * j) - 1) := by
        have h1 : 1 ≤ 2 * (e * j) := by nlinarith
        have h2 : 1 ≤ 2 * e * d := by nlinarith
        zify [h1, h2, hj'.2]; ring
      rw [hexp, pow_add]
      have hsj : s ^ (2 * (e * j) - 1) ≠ 0 := pow_ne_zero _ hS
      field_simp [hsj]
    rw [← hsum_eq]; ring
  rw [heval_lhs, mul_eq_zero, or_iff_right hs_pow, sub_eq_zero, eq_comm]

/-- Reconstruction of an `F`-triple `(α, β, P)` from its base point
`(w, v, z₀) = (ι α' + ι β' * T₀, ι β', P(T₀^e))` whenever `R(X, α' + β'*X, P(X^e)) = 0` and
`R_Z(X, α' + β'*X, P(X^e)) ≠ 0`. -/
lemma reconstructTriple_of_F_triple [Fintype F]
    (R : AffTriPoly F) (h e d : ℕ) (he : affIsCharPow F e) (hR : affDegYZ R ≤ h)
    (α β : F) (P : Polynomial F) (hP_deg : P.natDegree ≤ d)
    (hR0 : evalYZLine (frobRoot he α) (frobRoot he β) (P.comp (X ^ e)) R = 0)
    (hRd_ne : evalYZLine (frobRoot he α) (frobRoot he β) (P.comp (X ^ e)) R.derivative ≠ 0) :
    let w := embF F (frobRoot he α) + embF F (frobRoot he β) * T0 F
    let v := embF F (frobRoot he β)
    let z0 := P.eval₂ (embF F) ((T0 F) ^ e)
    evalWZ w z0 (R0_K R) = 0 ∧
    evalWZ w z0 (S_K R) ≠ 0 ∧
    reconstructTriple R h e d w v z0 = (embF F α, embF F β, P.map (embF F)) := by
  intro w v z0
  haveI : Algebra F (AlgRF F) := (embF F).toAlgebra
  have hP'_eval : (P.comp (X ^ e)).eval₂ (embF F) (T0 F) = z0 := by
    rw [Polynomial.eval₂_comp, Polynomial.eval₂_pow, Polynomial.eval₂_X]
  have hR0_ev : evalWZ w z0 (R0_K R) = 0 := by
    rw [← hP'_eval, evalWZ_R0_K_eq, hR0, eval₂_zero]
  have hS_ne : evalWZ w z0 (S_K R) ≠ 0 := by
    rw [S_K_eq_R0_deriv, ← hP'_eval, evalWZ_R0_K_eq]
    exact (eval₂_embF_T0_eq_zero_iff F _).not.mpr hRd_ne
  -- Expand `P((T₀ + u)^e) = P(T₀^e + u^e) = z₀ + Δ(u)` in `K[u]`.
  let Pshift : Polynomial (AlgRF F) := (P.map (embF F)).comp (Polynomial.C ((T0 F) ^ e) + X)
  let Δ : Polynomial (AlgRF F) := Pshift.comp (X ^ e) - Polynomial.C z0
  have hPshift0 : Pshift.coeff 0 = z0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp, eval_add, eval_C, eval_X,
      add_zero, Polynomial.eval_map]
  have hΔ0 : Δ.coeff 0 = 0 := by
    have he_ne0 : e ≠ 0 := Nat.ne_of_gt he.pos
    rw [Polynomial.coeff_zero_eq_eval_zero]
    simp only [Δ, eval_sub, eval_comp, eval_pow, eval_X, zero_pow he_ne0, eval_C]
    rw [← Polynomial.coeff_zero_eq_eval_zero, hPshift0, sub_self]
  have hcomp_eq : Polynomial.C z0 + Δ = ((P.comp (X ^ e)).map (embF F)).comp (Polynomial.C (T0 F) + X) := by
    have hpow_add : (Polynomial.C (T0 F) + X : Polynomial (AlgRF F)) ^ e =
        Polynomial.C ((T0 F) ^ e) + X ^ e := by
      haveI : Algebra F (Polynomial (AlgRF F)) := (Polynomial.C.comp (embF F)).toAlgebra
      rw [he.add_pow, ← C_pow]
    simp only [Δ, Pshift, add_sub_cancel, Polynomial.map_comp, Polynomial.map_pow, Polynomial.map_X]
    rw [Polynomial.comp_assoc, Polynomial.comp_assoc]
    congr 1
    simp [add_comp, C_comp, pow_comp, X_comp, hpow_add]
  have hvanish : Polynomial.eval₂RingHom
      (Polynomial.eval₂RingHom
        (Polynomial.eval₂RingHom (Polynomial.C.comp (embF F)) (Polynomial.C (T0 F) + X))
        (Polynomial.C w + Polynomial.C v * X))
      (Polynomial.C z0 + Δ) R = 0 := by
    rw [hcomp_eq]
    let lhsHom : AffTriPoly F →+* Polynomial (AlgRF F) :=
      Polynomial.eval₂RingHom
        (Polynomial.eval₂RingHom
          (Polynomial.eval₂RingHom (Polynomial.C.comp (embF F)) (Polynomial.C (T0 F) + X))
          (Polynomial.C w + Polynomial.C v * X))
        (((P.comp (X ^ e)).map (embF F)).comp (Polynomial.C (T0 F) + X))
    let rhsHom : AffTriPoly F →+* Polynomial (AlgRF F) :=
      (Polynomial.compRingHom (Polynomial.C (T0 F) + X)).comp
        ((Polynomial.mapRingHom (embF F)).comp (evalYZLine (frobRoot he α) (frobRoot he β) (P.comp (X ^ e))))
    have hhom : lhsHom = rhsHom := by
      apply Polynomial.ringHom_ext'
      · apply Polynomial.ringHom_ext'
        · apply Polynomial.ringHom_ext'
          · ext c; simp [lhsHom, rhsHom, Polynomial.compRingHom, evalYZLine, evalYLineZ, evalYLine]
          · simp [lhsHom, rhsHom, Polynomial.compRingHom, evalYZLine, evalYLineZ, evalYLine]
        · simp only [RingHom.comp_apply, lhsHom, rhsHom, Polynomial.compRingHom, evalYZLine,
            evalYLineZ, evalYLine, coe_eval₂RingHom, eval₂_C, eval₂_X, coe_mapRingHom,
            RingHom.id_apply, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
            Polynomial.map_X, eval₂_add, eval₂_mul, w, v]
          simp only [map_add, map_mul]; ring
      · simp only [RingHom.comp_apply, lhsHom, rhsHom, Polynomial.compRingHom, evalYZLine,
          evalYLineZ, coe_eval₂RingHom, eval₂_X, coe_mapRingHom, Polynomial.map_X]
        rfl
    change lhsHom R = 0
    rw [hhom]
    simp [rhsHom, hR0]
  have hhensel := hensel_coeff_eq_evalWVZ R h hR w v z0 hS_ne Δ hΔ0 hvanish
  have hΔ_coeff_ej : ∀ j : ℕ, 1 ≤ j → Δ.coeff (e * j) = Pshift.coeff j := by
    intro j hj
    have hepos : 0 < e := he.pos
    have hnej0 : e * j ≠ 0 := by nlinarith
    simp only [Δ, coeff_sub, coeff_C, if_neg hnej0, sub_zero]
    conv_lhs => rw [as_sum_range_C_mul_X_pow Pshift]
    rw [sum_comp, finset_sum_coeff]
    by_cases hjdeg : j < Pshift.natDegree + 1
    · rw [Finset.sum_eq_single j]
      · rw [mul_comp, C_comp, pow_comp, X_comp, ← pow_mul, coeff_C_mul_X_pow, if_pos rfl]
      · intro k _ hne
        rw [mul_comp, C_comp, pow_comp, X_comp, ← pow_mul, coeff_C_mul_X_pow, if_neg]
        intro hEq; exact hne (Nat.eq_of_mul_eq_mul_left hepos hEq.symm)
      · intro h; exact absurd (Finset.mem_range.mpr hjdeg) h
    · rw [Finset.sum_eq_zero]
      · exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm
      · intro k hk
        have hk' := Finset.mem_range.mp hk
        rw [mul_comp, C_comp, pow_comp, X_comp, ← pow_mul, coeff_C_mul_X_pow, if_neg]
        intro hEq; have : k = j := Nat.eq_of_mul_eq_mul_left hepos hEq.symm; omega
  have hPshift_deg : Pshift.natDegree ≤ d := by
    refine Polynomial.natDegree_comp_le.trans ?_
    have h1 : (P.map (embF F)).natDegree ≤ d := Polynomial.natDegree_map_le.trans hP_deg
    have h2 : (Polynomial.C ((T0 F) ^ e) + X : Polynomial (AlgRF F)).natDegree ≤ 1 :=
      (natDegree_add_le _ _).trans (max_le (by simp) (by simp))
    nlinarith
  refine ⟨hR0_ev, hS_ne, ?_⟩
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · dsimp only [reconstructTriple, w, v]
    rw [he.add_pow, mul_pow, ← RingHom.map_pow (embF F), ← RingHom.map_pow (embF F),
      frobRoot_pow, frobRoot_pow]
    ring
  · dsimp only [reconstructTriple, v]
    rw [← RingHom.map_pow (embF F), frobRoot_pow]
  · dsimp only [reconstructTriple]
    have hP_reconstruct : P.map (embF F) = Pshift.comp (X - Polynomial.C ((T0 F) ^ e)) := by
      simp only [Pshift, Polynomial.comp_assoc]
      have hlin : (Polynomial.C ((T0 F) ^ e) + X).comp (X - Polynomial.C ((T0 F) ^ e)) = X := by
        simp [add_comp, C_comp, X_comp]
      rw [hlin, comp_X]
    rw [hP_reconstruct]
    have hPshift_sum : Pshift = ∑ j ∈ Finset.range (d + 1), Polynomial.C (Pshift.coeff j) * X ^ j := by
      conv_lhs => rw [as_sum_range_C_mul_X_pow Pshift]
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hj => ?_
      have hgt : Pshift.natDegree < j := by rw [Finset.mem_range] at hj; omega
      rw [coeff_eq_zero_of_natDegree_lt hgt, map_zero, zero_mul]
    conv_rhs => rw [hPshift_sum]
    rw [sum_comp, Finset.sum_range_succ']
    simp only [pow_zero, mul_one, C_comp, hPshift0, add_comm]
    congr 1
    rw [show Finset.Icc 1 d = (Finset.range d).image (· + 1) by
      ext j; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      exact ⟨fun ⟨h1, h2⟩ => ⟨j - 1, by omega, by omega⟩, by rintro ⟨k, hk, rfl⟩; omega⟩]
    rw [Finset.sum_image (fun a _ b _ h => by omega)]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 : 1 ≤ j + 1 := by omega
    have hej : 1 ≤ e * (j + 1) := by have := he.pos; nlinarith
    have hcoeff := hhensel (e * (j + 1)) hej
    rw [hΔ_coeff_ej (j + 1) h1] at hcoeff
    have hs_pow : (evalWZ w z0 (S_K R)) ^ (2 * (e * (j + 1)) - 1) ≠ 0 := pow_ne_zero _ hS_ne
    have hdiv : evalWVZ w v z0 (henselNum R h (e * (j + 1))) /
        (evalWZ w z0 (S_K R)) ^ (2 * (e * (j + 1)) - 1) = Pshift.coeff (j + 1) :=
      (div_eq_iff hs_pow).mpr (by rw [mul_comm (Pshift.coeff (j + 1))]; exact hcoeff.symm)
    rw [hdiv, mul_comp, C_comp, pow_comp, X_comp]

end HenselPullback

-- ============================================================================
-- Section 3: Double counting, linear shear, plane Bézout (Case A), and Case B
-- ============================================================================

section CurveCounting

/-- Generic double-counting lemma for a nonempty set `T`. -/
lemma exists_good_coord_double_count_of_nonempty {α β : Type*} [DecidableEq α] [DecidableEq β]
    (T : Finset α) (hT : T.Nonempty) (L Bad : Finset β) (A B : ℕ)
    (Agrees : α → β → Prop) [∀ t z, Decidable (Agrees t z)]
    (hBA : B < A) (hBad_card : Bad.card ≤ B)
    (hagree : ∀ t ∈ T, A ≤ (L.filter fun z => Agrees t z).card) :
    ∃ z ∈ L \ Bad, (A - B) * T.card ≤ L.card * (T.filter fun t => Agrees t z).card := by
  let Good := L \ Bad
  -- For every `t ∈ T`, `|{z ∈ Good : Agrees t z}| ≥ A - B`.
  have hgood_t : ∀ t ∈ T, A - B ≤ (Good.filter fun z => Agrees t z).card := by
    intro t ht
    have hsub : L.filter (fun z => Agrees t z) ⊆ (Good.filter fun z => Agrees t z) ∪ Bad := by
      intro z hz
      rw [Finset.mem_filter] at hz
      by_cases hzB : z ∈ Bad
      · exact Finset.mem_union_right _ hzB
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hz.1, hzB⟩, hz.2⟩)
    have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have htA := hagree t ht
    omega
  have hGood_ne : Good.Nonempty := by
    obtain ⟨t0, ht0⟩ := hT
    have hpos : 0 < (Good.filter fun z => Agrees t0 z).card := by
      have := hgood_t t0 ht0; omega
    obtain ⟨z0, hz0⟩ := Finset.card_pos.mp hpos
    exact ⟨z0, (Finset.mem_filter.mp hz0).1⟩
  -- Double count pairs `(t, z) ∈ T × Good` with `Agrees t z`.
  have hdouble : (A - B) * T.card ≤ ∑ z ∈ Good, (T.filter fun t => Agrees t z).card := by
    calc (A - B) * T.card
        = ∑ _t ∈ T, (A - B) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ t ∈ T, (Good.filter fun z => Agrees t z).card := Finset.sum_le_sum hgood_t
      _ = ∑ t ∈ T, ∑ z ∈ Good, if Agrees t z then 1 else 0 := by
          refine Finset.sum_congr rfl fun t _ => Finset.card_filter _ _
      _ = ∑ z ∈ Good, ∑ t ∈ T, if Agrees t z then 1 else 0 := Finset.sum_comm
      _ = ∑ z ∈ Good, (T.filter fun t => Agrees t z).card := by
          refine Finset.sum_congr rfl fun z _ => (Finset.card_filter _ _).symm
  obtain ⟨z0, hz0_mem, hz0_max⟩ := Finset.exists_max_image Good
    (fun z => (T.filter fun t => Agrees t z).card) hGood_ne
  refine ⟨z0, hz0_mem, ?_⟩
  calc (A - B) * T.card
      ≤ ∑ z ∈ Good, (T.filter fun t => Agrees t z).card := hdouble
    _ ≤ ∑ _z ∈ Good, (T.filter fun t => Agrees t z0).card := Finset.sum_le_sum hz0_max
    _ = Good.card * (T.filter fun t => Agrees t z0).card := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ L.card * (T.filter fun t => Agrees t z0).card :=
        Nat.mul_le_mul_right _ (Finset.card_le_card Finset.sdiff_subset)

/-- Linear shear ring hom `shearBiWZHom lam : K[W][Z] →+* K[W][Z]` sending `W ↦ W - lam * Z, Z ↦ Z`. -/
noncomputable def shearBiWZHom {K : Type*} [Field K] (lam : K) : BiWZ K →+* BiWZ K :=
  Polynomial.eval₂RingHom
    (Polynomial.eval₂RingHom (Polynomial.C.comp Polynomial.C)
      (Polynomial.C X - Polynomial.C (Polynomial.C lam) * X))
    X

lemma shearBiWZHom_comp {K : Type*} [Field K] (lam1 lam2 : K) :
    (shearBiWZHom lam1).comp (shearBiWZHom lam2) = shearBiWZHom (lam1 + lam2) := by
  apply Polynomial.ringHom_ext'
  · apply Polynomial.ringHom_ext'
    · ext c; simp [shearBiWZHom]
    · simp only [RingHom.comp_apply, shearBiWZHom, coe_eval₂RingHom, eval₂_C, eval₂_X,
        eval₂_sub, eval₂_mul, map_add]
      ring
  · simp [shearBiWZHom]

lemma shearBiWZHom_zero {K : Type*} [Field K] :
    shearBiWZHom (0 : K) = RingHom.id (BiWZ K) := by
  apply Polynomial.ringHom_ext'
  · apply Polynomial.ringHom_ext'
    · ext c; simp [shearBiWZHom]
    · simp [shearBiWZHom]
  · simp [shearBiWZHom]

/-- Linear shear automorphism `shearBiWZ lam : K[W][Z] ≃+* K[W][Z]` (`W ↦ W - lam * Z, Z ↦ Z`). -/
noncomputable def shearBiWZ {K : Type*} [Field K] (lam : K) : BiWZ K ≃+* BiWZ K :=
  RingEquiv.ofRingHom (shearBiWZHom lam) (shearBiWZHom (-lam))
    (by rw [shearBiWZHom_comp, add_neg_cancel, shearBiWZHom_zero])
    (by rw [shearBiWZHom_comp, neg_add_cancel, shearBiWZHom_zero])

lemma evalWZ_shearBiWZ {K : Type*} [Field K] (lam w z : K) (A : BiWZ K) :
    evalWZ (w + lam * z) z (shearBiWZ lam A) = evalWZ w z A := by
  change ((evalWZ (w + lam * z) z).comp (shearBiWZHom lam)) A = evalWZ w z A
  congr 1
  apply Polynomial.ringHom_ext'
  · apply Polynomial.ringHom_ext'
    · ext c; simp [shearBiWZHom, evalWZ]
    · simp [shearBiWZHom, evalWZ]
  · simp [shearBiWZHom, evalWZ]

lemma degWZ_shearBiWZ_le {K : Type*} [Field K] (lam : K) (A : BiWZ K) :
    degWZ (shearBiWZ lam A) ≤ degWZ A := by
  have hlin : degWZ (Polynomial.C X - Polynomial.C (Polynomial.C lam) * X : BiWZ K) ≤ 1 := by
    refine (degWZ_sub_le _ _).trans (max_le ?_ ?_)
    · rw [degWZ_C, natDegree_X]
    · refine (degWZ_mul_le _ _).trans ?_
      rw [degWZ_C, natDegree_C, degWZ_X]
  have hA_decomp : A = ∑ j ∈ A.support, ∑ i ∈ (A.coeff j).support,
      Polynomial.C (Polynomial.C ((A.coeff j).coeff i) * X ^ i) * X ^ j := by
    conv_lhs => rw [A.as_sum_support_C_mul_X_pow]
    refine Finset.sum_congr rfl fun j _ => ?_
    conv_lhs => rw [(A.coeff j).as_sum_support_C_mul_X_pow]
    rw [map_sum, Finset.sum_mul]
  conv_lhs => rw [hA_decomp]
  rw [map_sum]
  refine degWZ_sum_le _ _ _ fun j hj => ?_
  rw [map_sum]
  refine degWZ_sum_le _ _ _ fun i hi => ?_
  have hj_ne : A.coeff j ≠ 0 := mem_support_iff.mp hj
  have hi_ne : (A.coeff j).coeff i ≠ 0 := mem_support_iff.mp hi
  have hij : i + j ≤ degWZ A := by
    have h1 := (degWZ_le_iff A (degWZ A)).mp le_rfl j hj_ne
    have h2 : i ≤ (A.coeff j).natDegree := le_natDegree_of_ne_zero hi_ne
    omega
  have hterm : shearBiWZ lam (Polynomial.C (Polynomial.C ((A.coeff j).coeff i) * X ^ i) * X ^ j) =
      Polynomial.C (Polynomial.C ((A.coeff j).coeff i)) *
        (Polynomial.C X - Polynomial.C (Polynomial.C lam) * X) ^ i * X ^ j := by
    simp [shearBiWZ, shearBiWZHom, map_mul, map_pow]
  rw [hterm]
  calc degWZ (Polynomial.C (Polynomial.C ((A.coeff j).coeff i)) *
        (Polynomial.C X - Polynomial.C (Polynomial.C lam) * X) ^ i * X ^ j)
      ≤ degWZ (Polynomial.C (Polynomial.C ((A.coeff j).coeff i)) *
          (Polynomial.C X - Polynomial.C (Polynomial.C lam) * X) ^ i) + degWZ ((X : BiWZ K) ^ j) :=
        degWZ_mul_le _ _
    _ ≤ degWZ (Polynomial.C (Polynomial.C ((A.coeff j).coeff i))) +
          degWZ ((Polynomial.C X - Polynomial.C (Polynomial.C lam) * X) ^ i) + degWZ ((X : BiWZ K) ^ j) :=
        Nat.add_le_add_right (degWZ_mul_le _ _) _
    _ ≤ 0 + i * 1 + j * 1 := by
        refine Nat.add_le_add (Nat.add_le_add ?_ ?_) ?_
        · rw [degWZ_C, natDegree_C]
        · exact (degWZ_pow_le _ i).trans (Nat.mul_le_mul_left i hlin)
        · simpa [degWZ_X] using degWZ_pow_le (X : BiWZ K) j
    _ ≤ degWZ A := by omega

/-- Linear shear automorphism `shearTri lam : K[W][Z][V] ≃+* K[W][Z][V]` fixing `V`. -/
noncomputable def shearTri {K : Type*} [Field K] (lam : K) : TriWZV K ≃+* TriWZV K :=
  Polynomial.mapEquiv (shearBiWZ lam)

lemma natDegree_shearTri {K : Type*} [Field K] (lam : K) (F : TriWZV K) :
    (shearTri lam F).natDegree = F.natDegree :=
  Polynomial.natDegree_map_eq_of_injective (shearBiWZ lam).injective F

lemma degWVZ_shearTri_le {K : Type*} [Field K] (lam : K) (F : TriWZV K) :
    degWVZ (shearTri lam F) ≤ degWVZ F := by
  rw [degWVZ_le_iff]
  intro k hk
  change (F.map (shearBiWZ lam).toRingHom).coeff k ≠ 0 at hk
  rw [coeff_map] at hk
  have hkF : F.coeff k ≠ 0 := fun h0 => hk (by rw [h0, map_zero])
  change degWZ ((F.map (shearBiWZ lam).toRingHom).coeff k) + k ≤ degWVZ F
  rw [coeff_map]
  change degWZ (shearBiWZ lam (F.coeff k)) + k ≤ degWVZ F
  have h1 := degWZ_shearBiWZ_le lam (F.coeff k)
  have h2 := (degWVZ_le_iff F (degWVZ F)).mp le_rfl k hkF
  omega

lemma evalWZV_V_shearTri {K : Type*} [Field K] (lam w z : K) (F : TriWZV K) :
    evalWZV_V (w + lam * z) z (shearTri lam F) = evalWZV_V w z F := by
  change (F.map (shearBiWZ lam).toRingHom).map (evalWZ (w + lam * z) z) = F.map (evalWZ w z)
  rw [Polynomial.map_map]
  congr 1
  exact RingHom.ext fun A => evalWZ_shearBiWZ lam w z A

lemma evalWVZ_shearTri {K : Type*} [Field K] (lam w v z : K) (F : TriWZV K) :
    evalWVZ (w + lam * z) v z (shearTri lam F) = evalWVZ w v z F := by
  simp only [evalWVZ, RingHom.comp_apply, evalWZV_V_shearTri]

/-- `W`-partial derivative of `A ∈ K[W][Z]`. -/
private noncomputable def derivWBiWZ {K : Type*} [Field K] (A : BiWZ K) : BiWZ K :=
  ∑ j ∈ A.support, Polynomial.C (A.coeff j).derivative * X ^ j

private lemma coeff_derivWBiWZ {K : Type*} [Field K] (A : BiWZ K) (k : ℕ) :
    (derivWBiWZ A).coeff k = (A.coeff k).derivative := by
  simp only [derivWBiWZ, finset_sum_coeff, coeff_C_mul_X_pow]
  by_cases hk : k ∈ A.support
  · rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hj; simp [hj.symm]
    · intro h; exact absurd hk h
  · rw [Finset.sum_eq_zero]
    · have h0' : A.coeff k = 0 := by simpa using hk
      simp [h0']
    · intro j hj; have hne : k ≠ j := fun h => hk (h ▸ hj); simp [hne]

private lemma derivWBiWZ_add {K : Type*} [Field K] (A1 A2 : BiWZ K) :
    derivWBiWZ (A1 + A2) = derivWBiWZ A1 + derivWBiWZ A2 := by
  refine Polynomial.ext fun k => ?_
  rw [coeff_add, coeff_derivWBiWZ, coeff_derivWBiWZ, coeff_derivWBiWZ, coeff_add, derivative_add]

private lemma derivWBiWZ_C_mul_X_pow {K : Type*} [Field K] (j : ℕ) (p : Polynomial K) :
    derivWBiWZ (Polynomial.C p * X ^ j) = Polynomial.C p.derivative * X ^ j := by
  refine Polynomial.ext fun k => ?_
  rw [coeff_derivWBiWZ, coeff_C_mul_X_pow, coeff_C_mul_X_pow]
  split_ifs <;> simp

/-- Chain rule for linear shear: `∂/∂Z (shearBiWZ lam A) = shearBiWZ lam (A_Z - lam * A_W)`. -/
private lemma derivative_shearBiWZ {K : Type*} [Field K] (lam : K) (A : BiWZ K) :
    (shearBiWZ lam A).derivative =
      shearBiWZ lam (A.derivative - Polynomial.C (Polynomial.C lam) * derivWBiWZ A) := by
  have hshX : shearBiWZ lam (X : BiWZ K) = X := by simp [shearBiWZ, shearBiWZHom]
  have hshC : ∀ c : K, shearBiWZ lam (Polynomial.C (Polynomial.C c)) = Polynomial.C (Polynomial.C c) := by
    intro c; simp [shearBiWZ, shearBiWZHom]
  have hshCW : shearBiWZ lam (Polynomial.C (X : Polynomial K)) =
      Polynomial.C X - Polynomial.C (Polynomial.C lam) * X := by
    simp [shearBiWZ, shearBiWZHom]
  have hC_deriv : ∀ q : Polynomial K,
      (shearBiWZ lam (Polynomial.C q)).derivative =
        -Polynomial.C (Polynomial.C lam) * shearBiWZ lam (Polynomial.C q.derivative) := by
    intro q
    induction q using Polynomial.induction_on' with
    | add q1 q2 hq1 hq2 =>
      rw [map_add, map_add, derivative_add, hq1, hq2, derivative_add, map_add, map_add, mul_add]
    | monomial i c =>
      rw [← C_mul_X_pow_eq_monomial]
      have h1 : shearBiWZ lam (Polynomial.C (Polynomial.C c * X ^ i)) =
          Polynomial.C (Polynomial.C c) * (Polynomial.C X - Polynomial.C (Polynomial.C lam) * X) ^ i := by
        rw [map_mul, map_pow, map_mul, map_pow, hshC, hshCW]
      rw [h1, derivative_mul, derivative_C, zero_mul, zero_add, derivative_pow]
      have hlin_d : (Polynomial.C X - Polynomial.C (Polynomial.C lam) * X : BiWZ K).derivative =
          -Polynomial.C (Polynomial.C lam) := by
        rw [derivative_sub, derivative_C, zero_sub, derivative_C_mul, derivative_X, mul_one]
      rw [hlin_d]
      by_cases hi0 : i = 0
      · subst hi0; simp
      · rw [derivative_C_mul_X_pow]
        have h2 : shearBiWZ lam (Polynomial.C (Polynomial.C (c * (i : K)) * X ^ (i - 1))) =
            Polynomial.C (Polynomial.C c) *
              (Polynomial.C X - Polynomial.C (Polynomial.C lam) * X) ^ (i - 1) *
              Polynomial.C (i : Polynomial K) := by
          rw [map_mul, map_pow, map_mul, map_pow, hshC, hshCW]
          simp only [map_mul, map_natCast]; ring
        rw [h2]; ring
  induction A using Polynomial.induction_on' with
  | add A1 A2 h1 h2 =>
    rw [map_add, derivative_add, h1, h2, derivative_add, derivWBiWZ_add, mul_add]
    have : A1.derivative + A2.derivative -
        (Polynomial.C (Polynomial.C lam) * derivWBiWZ A1 + Polynomial.C (Polynomial.C lam) * derivWBiWZ A2) =
        (A1.derivative - Polynomial.C (Polynomial.C lam) * derivWBiWZ A1) +
        (A2.derivative - Polynomial.C (Polynomial.C lam) * derivWBiWZ A2) := by ring
    rw [this, map_add]
  | monomial j p =>
    rw [← C_mul_X_pow_eq_monomial]
    rw [map_mul, map_pow, hshX, derivative_mul, hC_deriv p, derivative_X_pow,
      derivWBiWZ_C_mul_X_pow j p, derivative_C_mul_X_pow]
    simp only [map_sub, map_mul, map_pow, hshC, hshX]
    have hCj : shearBiWZ lam (Polynomial.C (j : Polynomial K)) = Polynomial.C (j : Polynomial K) := by
      rw [← map_natCast Polynomial.C, hshC, map_natCast]
    rw [hCj]
    ring

/-- Existence of a good linear shear: for any irreducible `P ∈ K[W][Z]` over an infinite field `K`
with `1 ≤ P.natDegree` and `P.derivative ≠ 0`, there exist `lam ∈ K` and `c0 ∈ K \ {0}` such that
`P_mon := C (C c0) * shearBiWZ lam P` is a `PlaneCurveData K` of degree `degWZ P`. -/
lemma exists_good_shear {K : Type*} [Field K] [Infinite K]
    (P : BiWZ K) (hP_irr : Irreducible P) (hP_degZ : 1 ≤ P.natDegree) (hP_deriv : P.derivative ≠ 0) :
    ∃ (lam c0 : K) (Cdata : PlaneCurveData K),
      c0 ≠ 0 ∧
      Cdata.P = Polynomial.C (Polynomial.C c0) * shearBiWZ lam P ∧
      Cdata.P.natDegree = degWZ P := by
  set h0 := degWZ P
  have hh0_pos : 1 ≤ h0 := hP_degZ.trans (by
    have hlc : P.coeff P.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr hP_irr.ne_zero
    have := (degWZ_le_iff P h0).mp le_rfl P.natDegree hlc
    omega)
  let topPoly : Polynomial K :=
    ∑ j ∈ Finset.range (h0 + 1),
      Polynomial.C ((P.coeff j).coeff (h0 - j)) * (-X) ^ (h0 - j)
  have htopPoly_ne : topPoly ≠ 0 := by
    have hPsup : P.support.Nonempty := support_nonempty.mpr hP_irr.ne_zero
    obtain ⟨j0, hj0_mem, hj0_eq⟩ := Finset.exists_mem_eq_sup P.support hPsup
      (fun j => (P.coeff j).natDegree + j)
    have hj0_ne : P.coeff j0 ≠ 0 := mem_support_iff.mp hj0_mem
    have hj0_deg : (P.coeff j0).natDegree + j0 = h0 := hj0_eq.symm
    have hcoeff_ne : (P.coeff j0).coeff (h0 - j0) ≠ 0 := by
      have : h0 - j0 = (P.coeff j0).natDegree := by omega
      rw [this]; exact leadingCoeff_ne_zero.mpr hj0_ne
    intro h0_eq
    have hc := congrArg (fun p : Polynomial K => p.coeff (h0 - j0)) h0_eq
    simp only [topPoly, coeff_zero, finset_sum_coeff] at hc
    rw [Finset.sum_eq_single j0] at hc
    · rw [show (-X : Polynomial K) ^ (h0 - j0) = Polynomial.C ((-1 : K) ^ (h0 - j0)) * X ^ (h0 - j0) by
        rw [neg_eq_neg_one_mul, mul_pow, map_pow, map_neg, map_one]] at hc
      rw [← mul_assoc, ← map_mul, coeff_C_mul_X_pow, if_pos rfl] at hc
      exact mul_ne_zero hcoeff_ne (pow_ne_zero _ (by norm_num)) hc
    · intro j hj hne
      have hj' : j ≤ h0 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [show (-X : Polynomial K) ^ (h0 - j) = Polynomial.C ((-1 : K) ^ (h0 - j)) * X ^ (h0 - j) by
        rw [neg_eq_neg_one_mul, mul_pow, map_pow, map_neg, map_one],
        ← mul_assoc, ← map_mul, coeff_C_mul_X_pow, if_neg (by omega)]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  have hshear_top : ∀ lam : K, (shearBiWZ lam P).coeff h0 = Polynomial.C (topPoly.eval lam) := by
    intro lam
    have hP_decomp : P = ∑ j ∈ Finset.range (h0 + 1), ∑ i ∈ Finset.range (h0 - j + 1),
        Polynomial.C (Polynomial.C ((P.coeff j).coeff i) * X ^ i) * X ^ j := by
      conv_lhs => rw [as_sum_range_C_mul_X_pow P]
      have hPdeg : P.natDegree ≤ h0 := by
        have hlc := leadingCoeff_ne_zero.mpr hP_irr.ne_zero
        have := (degWZ_le_iff P h0).mp le_rfl P.natDegree hlc
        omega
      rw [Finset.sum_subset (Finset.range_mono (by omega : P.natDegree + 1 ≤ h0 + 1))]
      · refine Finset.sum_congr rfl fun j hj => ?_
        have hj' : j ≤ h0 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        conv_lhs => rw [as_sum_range_C_mul_X_pow (P.coeff j)]
        rw [map_sum, Finset.sum_mul]
        by_cases hj0 : P.coeff j = 0
        · simp [hj0]
        · have hdegj : (P.coeff j).natDegree ≤ h0 - j := by
            have := (degWZ_le_iff P h0).mp le_rfl j hj0; omega
          refine Finset.sum_subset (Finset.range_mono (by omega)) fun i _ hi => ?_
          have hgt : (P.coeff j).natDegree < i := by rw [Finset.mem_range] at hi; omega
          rw [coeff_eq_zero_of_natDegree_lt hgt]; simp
      · intro j _ hj
        have hgt : P.natDegree < j := by rw [Finset.mem_range] at hj; omega
        rw [coeff_eq_zero_of_natDegree_lt hgt]; simp
    conv_lhs => rw [hP_decomp]
    rw [map_sum, finset_sum_coeff]
    simp only [topPoly, eval_finset_sum, eval_mul, eval_C, eval_pow, eval_neg, eval_X, map_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j ≤ h0 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [finset_sum_coeff]
    rw [Finset.sum_eq_single (h0 - j)]
    · have hterm : shearBiWZ lam (Polynomial.C (Polynomial.C ((P.coeff j).coeff (h0 - j)) * X ^ (h0 - j)) * X ^ j) =
          Polynomial.C (Polynomial.C ((P.coeff j).coeff (h0 - j))) *
            (Polynomial.C X + Polynomial.C (Polynomial.C (-lam)) * X) ^ (h0 - j) * X ^ j := by
        have hshX : shearBiWZ lam (X : BiWZ K) = X := by simp [shearBiWZ, shearBiWZHom]
        have hshC : ∀ c : K, shearBiWZ lam (Polynomial.C (Polynomial.C c)) = Polynomial.C (Polynomial.C c) := by
          intro c; simp [shearBiWZ, shearBiWZHom]
        have hshCW : shearBiWZ lam (Polynomial.C (X : Polynomial K)) =
            Polynomial.C X + Polynomial.C (Polynomial.C (-lam)) * X := by
          have : shearBiWZ lam (Polynomial.C (X : Polynomial K)) =
              Polynomial.C X - Polynomial.C (Polynomial.C lam) * X := by simp [shearBiWZ, shearBiWZHom]
          rw [this, map_neg, map_neg]; ring
        rw [map_mul, map_pow, map_mul, map_pow, map_mul, map_pow, hshC, hshCW, hshX]
      rw [hterm, add_pow, Finset.mul_sum, Finset.sum_mul, finset_sum_coeff]
      rw [Finset.sum_eq_single 0]
      · simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
          mul_pow, ← map_pow]
        have heq : Polynomial.C (Polynomial.C ((P.coeff j).coeff (h0 - j))) *
            (Polynomial.C (Polynomial.C ((-lam) ^ (h0 - j))) * X ^ (h0 - j)) * X ^ j =
            Polynomial.C (Polynomial.C ((P.coeff j).coeff (h0 - j) * (-lam) ^ (h0 - j))) * X ^ h0 := by
          rw [map_mul, map_mul]
          calc Polynomial.C (Polynomial.C ((P.coeff j).coeff (h0 - j))) *
                (Polynomial.C (Polynomial.C ((-lam) ^ (h0 - j))) * X ^ (h0 - j)) * X ^ j
              = Polynomial.C (Polynomial.C ((P.coeff j).coeff (h0 - j))) *
                Polynomial.C (Polynomial.C ((-lam) ^ (h0 - j))) * (X ^ (h0 - j) * X ^ j) := by ring
            _ = _ := by rw [← pow_add, Nat.sub_add_cancel hj']
        rw [heq, coeff_C_mul_X_pow, if_pos rfl]
      · intro r hr hr0
        have hr' : r ≤ h0 - j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        have hlt : (Polynomial.C (Polynomial.C ((P.coeff j).coeff (h0 - j))) *
            ((Polynomial.C X) ^ r * (Polynomial.C (Polynomial.C (-lam)) * X) ^ (h0 - j - r) *
              ((h0 - j).choose r : BiWZ K)) * X ^ j).natDegree < h0 := by
          have hrearr : Polynomial.C (Polynomial.C ((P.coeff j).coeff (h0 - j))) *
              ((Polynomial.C X) ^ r * (Polynomial.C (Polynomial.C (-lam)) * X) ^ (h0 - j - r) *
                ((h0 - j).choose r : BiWZ K)) * X ^ j =
              Polynomial.C (Polynomial.C ((P.coeff j).coeff (h0 - j) * (-lam) ^ (h0 - j - r) *
                ((h0 - j).choose r : K)) * X ^ r) * X ^ (h0 - r) := by
            simp only [mul_pow, map_mul, map_pow, map_natCast]
            have hexp : (h0 - j - r) + j = h0 - r := by omega
            calc _ = Polynomial.C (Polynomial.C ((P.coeff j).coeff (h0 - j))) *
                  Polynomial.C (Polynomial.C (-lam)) ^ (h0 - j - r) *
                  ((h0 - j).choose r : BiWZ K) * Polynomial.C X ^ r * (X ^ (h0 - j - r) * X ^ j) := by ring
              _ = _ := by rw [← pow_add, hexp]
          rw [hrearr]
          exact (natDegree_C_mul_X_pow_le _ _).trans_lt (by omega)
        exact coeff_eq_zero_of_natDegree_lt hlt
      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
    · intro i hi hne
      have hi' : i < h0 - j := by have := Finset.mem_range.mp hi; omega
      set T := shearBiWZ lam (Polynomial.C (Polynomial.C ((P.coeff j).coeff i) * X ^ i) * X ^ j)
      have hdeg_lt : T.natDegree < h0 := by
        have h1 : degWZ T ≤ degWZ (Polynomial.C (Polynomial.C ((P.coeff j).coeff i) * X ^ i) * X ^ j) :=
          degWZ_shearBiWZ_le lam _
        have h2 : degWZ (Polynomial.C (Polynomial.C ((P.coeff j).coeff i) * X ^ i) * X ^ j) ≤ i + j := by
          refine (degWZ_mul_le _ _).trans ?_
          rw [degWZ_C]
          have ha := natDegree_C_mul_X_pow_le (a := (P.coeff j).coeff i) (n := i)
          have hb : degWZ ((X : BiWZ K) ^ j) ≤ j := by simpa [degWZ_X] using degWZ_pow_le (X : BiWZ K) j
          omega
        have h3 : T.natDegree ≤ degWZ T := by
          by_cases h0' : T = 0
          · rw [h0', natDegree_zero]; exact Nat.zero_le _
          · have hlc := leadingCoeff_ne_zero.mpr h0'
            have := (degWZ_le_iff T (degWZ T)).mp le_rfl T.natDegree hlc; omega
        omega
      exact coeff_eq_zero_of_natDegree_lt hdeg_lt
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  have hderiv_bad_subsingleton : ∀ lam1 lam2 : K,
      (shearBiWZ lam1 P).derivative = 0 → (shearBiWZ lam2 P).derivative = 0 → lam1 = lam2 := by
    intro lam1 lam2 h1 h2
    rw [derivative_shearBiWZ lam1 P] at h1
    rw [derivative_shearBiWZ lam2 P] at h2
    have he1 : P.derivative = Polynomial.C (Polynomial.C lam1) * derivWBiWZ P :=
      sub_eq_zero.mp ((shearBiWZ lam1).injective (h1.trans (map_zero _).symm))
    have he2 : P.derivative = Polynomial.C (Polynomial.C lam2) * derivWBiWZ P :=
      sub_eq_zero.mp ((shearBiWZ lam2).injective (h2.trans (map_zero _).symm))
    have hdiff : Polynomial.C (Polynomial.C (lam1 - lam2)) * derivWBiWZ P = 0 := by
      rw [map_sub, map_sub, sub_mul, ← he1, ← he2, sub_self]
    have hderivW_ne : derivWBiWZ P ≠ 0 := by
      intro h0; rw [h0, mul_zero] at he1; exact hP_deriv he1
    have hC0 : Polynomial.C (Polynomial.C (lam1 - lam2) : Polynomial K) = 0 :=
      (mul_eq_zero.mp hdiff).resolve_right hderivW_ne
    exact sub_eq_zero.mp (C_eq_zero.mp (C_eq_zero.mp hC0))
  -- Pick `lam ∈ K` avoiding roots of `topPoly` and the at-most-one bad `lam` for `derivative = 0`.
  have hfin_bad : ({lam : K | topPoly.eval lam = 0} ∪ {lam : K | (shearBiWZ lam P).derivative = 0}).Finite := by
    classical
    refine Set.Finite.union ?_ ?_
    · refine topPoly.roots.toFinset.finite_toSet.subset fun lam hlam => ?_
      rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots htopPoly_ne, IsRoot.def]; exact hlam
    · exact Set.Subsingleton.finite fun x hx y hy => hderiv_bad_subsingleton x y hx hy
  obtain ⟨lam, hlam_good⟩ := (Set.Infinite.diff Set.infinite_univ hfin_bad).nonempty
  have htop_ne : topPoly.eval lam ≠ 0 := fun h => hlam_good.2 (Or.inl h)
  have hderiv_ne : (shearBiWZ lam P).derivative ≠ 0 := fun h => hlam_good.2 (Or.inr h)
  let c0 : K := (topPoly.eval lam)⁻¹
  have hc0_ne : c0 ≠ 0 := inv_ne_zero htop_ne
  let Pmon : BiWZ K := Polynomial.C (Polynomial.C c0) * shearBiWZ lam P
  have hPmon_degWZ : degWZ Pmon ≤ h0 := by
    refine (degWZ_mul_le _ _).trans ?_
    rw [degWZ_C, natDegree_C, zero_add]
    exact degWZ_shearBiWZ_le lam P
  have hPmon_degZ : Pmon.natDegree = h0 := by
    apply le_antisymm
    · by_cases h0' : Pmon = 0
      · simp [h0']
      · have hlc := leadingCoeff_ne_zero.mpr h0'
        have := (degWZ_le_iff Pmon h0).mp hPmon_degWZ Pmon.natDegree hlc
        omega
    · apply le_natDegree_of_ne_zero
      rw [show Pmon.coeff h0 = Polynomial.C c0 * (shearBiWZ lam P).coeff h0 from coeff_C_mul _,
        hshear_top lam, ← map_mul, inv_mul_cancel₀ htop_ne, map_one]
      exact one_ne_zero
  have hPmon_monic : Pmon.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hPmon_degZ]
    rw [show Pmon.coeff h0 = Polynomial.C c0 * (shearBiWZ lam P).coeff h0 from coeff_C_mul _,
      hshear_top lam, ← map_mul, inv_mul_cancel₀ htop_ne, map_one]
  have hPmon_irr : Irreducible Pmon := by
    have hunit : IsUnit (Polynomial.C (Polynomial.C c0) : BiWZ K) :=
      ((isUnit_iff_ne_zero.mpr hc0_ne).map Polynomial.C).map Polynomial.C
    have hshear_irr : Irreducible (shearBiWZ lam P) :=
      (MulEquiv.irreducible_iff (shearBiWZ lam).toMulEquiv).mpr hP_irr
    exact (associated_unit_mul_left (shearBiWZ lam P) (Polynomial.C (Polynomial.C c0)) hunit).symm.irreducible hshear_irr
  have hPmon_deriv : Pmon.derivative ≠ 0 := by
    rw [show Pmon = Polynomial.C (Polynomial.C c0) * shearBiWZ lam P from rfl, derivative_C_mul]
    exact mul_ne_zero (C_ne_zero.mpr (C_ne_zero.mpr hc0_ne)) hderiv_ne
  exact ⟨lam, c0, ⟨Pmon, hPmon_monic, hPmon_irr, by omega, hPmon_deriv, by rw [hPmon_degZ]; exact hPmon_degWZ⟩,
    hc0_ne, rfl, hPmon_degZ⟩

/-- Classical plane Bézout bound in `K[Z][V]` (represented as `BiWZ K`):
if `G ∈ K[Z][V]` is irreducible and `¬ G ∣ H`, then the number of common zeros `(z, v) ∈ K × K`
of `G` and `H` is at most `degWZ G * degWZ H`.
Uses `resultant_mem_pow_of_common_roots` on the Dedekind domain `K[Z]`! -/
theorem card_common_zeros_bivar_le {K : Type*} [Field K] [DecidableEq K]
    (G H : BiWZ K) (hG_irr : Irreducible G) (hndvd : ¬ G ∣ H)
    (Pts : Finset (K × K))
    (hzeros : ∀ p ∈ Pts, evalWZ p.1 p.2 G = 0 ∧ evalWZ p.1 p.2 H = 0) :
    Pts.card ≤ degWZ G * degWZ H := by
  classical
  have hH_ne : H ≠ 0 := fun h0 => hndvd (by rw [h0]; exact dvd_zero G)
  by_cases hG_degV0 : G.natDegree = 0
  · -- `G = C g(Z)` where `g ∈ K[Z]` is irreducible of degree `≥ 1` (`degWZ G = g.natDegree`).
    let g : Polynomial K := G.coeff 0
    have hG_eq : G = Polynomial.C g := eq_C_of_natDegree_eq_zero hG_degV0
    have hg_ne : g ≠ 0 := fun h => hG_irr.ne_zero (by rw [hG_eq, h, map_zero])
    have hg_irr : Irreducible g := by
      refine ⟨fun hu => hG_irr.not_isUnit (by rw [hG_eq]; exact hu.map Polynomial.C), fun a b hab => ?_⟩
      have hC : G = Polynomial.C a * Polynomial.C b := by rw [hG_eq, hab, map_mul]
      rcases hG_irr.isUnit_or_isUnit hC with ha | hb
      · exact Or.inl (Polynomial.isUnit_C.mp ha)
      · exact Or.inr (Polynomial.isUnit_C.mp hb)
    -- Every `p ∈ Pts` has `g.eval p.1 = 0`, and `H(p.1, V) ≠ 0` (else `g ∣ H.coeff k` for all `k`, so `G ∣ H`!).
    have hz_set : Pts.image Prod.fst ⊆ g.roots.toFinset := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨p, hp, rfl⟩
      rw [Multiset.mem_toFinset, mem_roots hg_ne, IsRoot.def]
      have := (hzeros p hp).1
      rwa [hG_eq, evalWZ_C] at this
    have hH_z_ne : ∀ z ∈ Pts.image Prod.fst, H.map (Polynomial.evalRingHom z) ≠ 0 := by
      intro z hz h0
      have hz_root : g.eval z = 0 := by
        have := hz_set hz
        rw [Multiset.mem_toFinset, mem_roots hg_ne, IsRoot.def] at this
        exact this
      -- Since `g` is irreducible and `g(z) = 0`, `g` is associated to `X - C z`, so `g ∣ H.coeff k` for all `k`!
      have hg_dvd_lin : g ∣ X - Polynomial.C z := by
        rcases Polynomial.dvd_iff_isRoot.mpr hz_root with ⟨u, hu⟩
        rcases hg_irr.isUnit_or_isUnit hu with h1 | h2
        · exact absurd h1 (Polynomial.irreducible_X_sub_C z).not_isUnit
        · rcases h2 with ⟨u', hu'⟩
          exact ⟨(u'⁻¹ : (Polynomial K)ˣ).val, by rw [hu, ← hu', mul_assoc, Units.mul_inv, mul_one]⟩
      apply hndvd
      rw [hG_eq]
      have hcoeff_dvd : ∀ k : ℕ, g ∣ H.coeff k := by
        intro k
        have hk0 : (H.coeff k).eval z = 0 := by
          have := congrArg (fun p : Polynomial K => p.coeff k) h0
          simpa [coeff_map] using this
        exact hg_dvd_lin.trans (Polynomial.dvd_iff_isRoot.mpr hk0)
      choose qOf hqOf using hcoeff_dvd
      refine ⟨∑ k ∈ H.support, Polynomial.C (qOf k) * X ^ k, ?_⟩
      refine Polynomial.ext fun k => ?_
      simp only [coeff_C_mul, finset_sum_coeff]
      by_cases hk : k ∈ H.support
      · rw [Finset.sum_eq_single k]
        · rw [coeff_X_pow, if_pos rfl, mul_one, hqOf k]
        · intro j _ hj; rw [coeff_X_pow, if_neg hj.symm, mul_zero]
        · intro h; exact absurd hk h
      · rw [Finset.sum_eq_zero]
        · have h0' : H.coeff k = 0 := by simpa using hk
          simp [h0']
        · intro j hj; have hne : k ≠ j := fun h => hk (h ▸ hj); rw [coeff_X_pow, if_neg hne, mul_zero]
    -- Count `Pts` by fiber over `z ∈ Pts.image Prod.fst`.
    have hcard_fiber : ∀ z ∈ Pts.image (Prod.fst : K × K → K),
        (Pts.filter fun p => p.1 = z).card ≤ degWZ H := by
      intro z hz
      let Fz := Pts.filter fun p => p.1 = z
      have hsub : Fz.image (Prod.snd : K × K → K) ⊆ (H.map (Polynomial.evalRingHom z)).roots.toFinset := by
        intro v hv
        rcases Finset.mem_image.mp hv with ⟨p, hp, rfl⟩
        have hp' := Finset.mem_filter.mp hp
        rw [Multiset.mem_toFinset, mem_roots (hH_z_ne z hz), IsRoot.def, Polynomial.eval_map]
        have hHz := (hzeros p hp'.1).2
        rw [← hp'.2]; exact hHz
      have hinj : Set.InjOn (Prod.snd : K × K → K) (Fz : Set (K × K)) := by
        intro p1 hp1 p2 hp2 hEq
        exact Prod.ext ((Finset.mem_filter.mp hp1).2.trans (Finset.mem_filter.mp hp2).2.symm) hEq
      have hHdeg : H.natDegree ≤ degWZ H := by
        have hlc := leadingCoeff_ne_zero.mpr hH_ne
        have := (degWZ_le_iff H (degWZ H)).mp le_rfl H.natDegree hlc
        omega
      calc Fz.card = (Fz.image (Prod.snd : K × K → K)).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (H.map (Polynomial.evalRingHom z)).roots.toFinset.card := Finset.card_le_card hsub
        _ ≤ (H.map (Polynomial.evalRingHom z)).natDegree :=
            (Multiset.toFinset_card_le _).trans (card_roots' _)
        _ ≤ H.natDegree := Polynomial.natDegree_map_le
        _ ≤ degWZ H := hHdeg
    calc Pts.card
        = ∑ z ∈ Pts.image (Prod.fst : K × K → K), (Pts.filter fun p => p.1 = z).card :=
          (Finset.card_eq_sum_card_fiberwise (fun p hp => Finset.mem_image_of_mem (Prod.fst : K × K → K) hp))
      _ ≤ ∑ _z ∈ Pts.image (Prod.fst : K × K → K), degWZ H := Finset.sum_le_sum hcard_fiber
      _ = (Pts.image (Prod.fst : K × K → K)).card * degWZ H := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ g.natDegree * degWZ H := Nat.mul_le_mul_right _
          ((Finset.card_le_card hz_set).trans ((Multiset.toFinset_card_le _).trans (card_roots' g)))
      _ = degWZ G * degWZ H := by rw [hG_eq, degWZ_C]
  · -- `1 ≤ G.natDegree`: `Res := Polynomial.resultant G H G.natDegree H.natDegree ∈ K[Z]` is nonzero!
    set m := G.natDegree
    set n := H.natDegree
    have hm1 : 1 ≤ m := by omega
    let Res : Polynomial K := Polynomial.resultant G H m n
    -- `G` is primitive over `K[Z]` (since `G` is irreducible with `deg_V G ≥ 1`).
    have hG_prim : G.IsPrimitive := by
      rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd]
      intro c hc
      rcases hc with ⟨S, hS⟩
      rcases hG_irr.isUnit_or_isUnit hS with hC | hSU
      · exact Polynomial.isUnit_C.mp hC
      · exfalso
        rcases Polynomial.isUnit_iff.mp hSU with ⟨g, _, rfl⟩
        have hdeg0 : G.natDegree = 0 := by rw [hS, ← C_mul, natDegree_C]
        omega
    have hRes_ne : Res ≠ 0 := by
      let ι : Polynomial K →+* RatFunc K := algebraMap (Polynomial K) (RatFunc K)
      have hG_rat_irr : Irreducible (G.map ι) :=
        (Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map hG_prim).mp hG_irr
      have hndvd_rat : ¬ G.map ι ∣ H.map ι := by
        intro hdvd
        rcases hdvd with ⟨Q, hQ⟩
        -- Clear denominator `d ∈ K[Z] \ {0}` of `Q` so `C d * H = G * Q0` in `K[Z][V]`.
        let d : Polynomial K := ∏ k ∈ Q.support, (Q.coeff k).denom
        have hd_ne : d ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ => RatFunc.denom_ne_zero _
        have hcoef : ∀ k : ℕ, ∃ ak : Polynomial K, ι d * Q.coeff k = ι ak := by
          intro k
          by_cases hk : k ∈ Q.support
          · let rest := ∏ j ∈ Q.support.erase k, (Q.coeff j).denom
            have hd_eq : d = rest * (Q.coeff k).denom := (Finset.prod_erase_mul Q.support _ hk).symm
            refine ⟨rest * (Q.coeff k).num, ?_⟩
            rw [hd_eq, map_mul, mul_assoc]
            have hdk : ι (Q.coeff k).denom ≠ 0 :=
              (map_ne_zero_iff ι (IsFractionRing.injective _ _)).mpr (RatFunc.denom_ne_zero _)
            have h1 : ι (Q.coeff k).denom * Q.coeff k = ι (Q.coeff k).num := by
              have hEq := RatFunc.num_div_denom (Q.coeff k)
              have hmul : ι (Q.coeff k).denom * (ι (Q.coeff k).num / ι (Q.coeff k).denom) =
                  ι (Q.coeff k).denom * Q.coeff k := congrArg (ι (Q.coeff k).denom * ·) hEq
              rw [mul_div_cancel₀ _ hdk] at hmul; exact hmul.symm
            rw [h1, map_mul]
          · have h0 : Q.coeff k = 0 := by simpa using hk
            exact ⟨0, by simp [h0]⟩
        choose ak hak using hcoef
        let Q0 : BiWZ K := ∑ k ∈ Q.support, Polynomial.C (ak k) * X ^ k
        have hQ0_map : Q0.map ι = Polynomial.C (ι d) * Q := by
          ext k
          simp only [Q0, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
            Polynomial.map_X, finset_sum_coeff, coeff_C_mul]
          by_cases hk : k ∈ Q.support
          · rw [Finset.sum_eq_single k]
            · rw [coeff_X_pow, if_pos rfl, mul_one, hak k]
            · intro j _ hj; rw [coeff_X_pow, if_neg hj.symm, mul_zero]
            · intro h; exact absurd hk h
          · rw [Finset.sum_eq_zero]
            · have h0 : Q.coeff k = 0 := by simpa using hk
              simp [h0]
            · intro j hj; have hne : k ≠ j := fun h => hk (h ▸ hj); rw [coeff_X_pow, if_neg hne, mul_zero]
        have hmul_eq : Polynomial.C d * H = G * Q0 := by
          apply Polynomial.map_injective ι (IsFractionRing.injective _ _)
          rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_mul, hQ0_map, hQ]; ring
        have hdvd_dH : G ∣ Polynomial.C d * H := ⟨Q0, hmul_eq⟩
        -- Since `G` is prime in the UFD `K[Z][V]` and `¬ G ∣ C d` (as `deg_V G ≥ 1`), `G ∣ H`!
        have hG_prime : Prime G := UniqueFactorizationMonoid.irreducible_iff_prime.mp hG_irr
        rcases hG_prime.dvd_or_dvd hdvd_dH with hGd | hGH
        · have hle := Polynomial.natDegree_le_of_dvd hGd (C_ne_zero.mpr hd_ne)
          rw [natDegree_C] at hle; omega
        · exact hndvd hGH
      have hcop : IsCoprime (G.map ι) (H.map ι) := hG_rat_irr.coprime_iff_not_dvd.mpr hndvd_rat
      intro h0
      have hres_map : Polynomial.resultant (G.map ι) (H.map ι) (G.map ι).natDegree (H.map ι).natDegree = 0 := by
        rw [Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective _ _),
          Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective _ _),
          Polynomial.resultant_map_map G H m n ι, show Polynomial.resultant G H m n = Res from rfl,
          h0, map_zero]
      exact ((Polynomial.resultant_eq_zero_iff).mp hres_map).2 hcop
    -- Weighted `Z`-degree bound on `Res`: `Res.natDegree ≤ degWZ G * degWZ H`.
    have hRes_deg : Res.natDegree ≤ degWZ G * degWZ H := by
      set d1 := degWZ G
      set d2 := degWZ H
      have hm_le : m ≤ d1 := by
        have := (degWZ_le_iff G d1).mp le_rfl m (leadingCoeff_ne_zero.mpr hG_irr.ne_zero); omega
      have hn_le : n ≤ d2 := by
        have := (degWZ_le_iff H d2).mp le_rfl n (leadingCoeff_ne_zero.mpr hH_ne); omega
      rw [show Res = Polynomial.resultant G H m n from rfl, Polynomial.resultant, Matrix.det_apply]
      refine natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
      have hsmul : (Equiv.Perm.sign σ •
          ∏ j : Fin (m + n), Polynomial.sylvester G H m n (σ j) j).natDegree ≤
          (∏ j : Fin (m + n), Polynomial.sylvester G H m n (σ j) j).natDegree := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1 <;> simp [h1]
      refine hsmul.trans ?_
      by_cases hprod0 : (∏ j : Fin (m + n), Polynomial.sylvester G H m n (σ j) j) = 0
      · simp [hprod0]
      have hentry_ne : ∀ j : Fin (m + n), Polynomial.sylvester G H m n (σ j) j ≠ 0 :=
        fun j hj => hprod0 (Finset.prod_eq_zero (Finset.mem_univ j) hj)
      refine (natDegree_prod_le _ _).trans ?_
      have hcol_bound : ∀ j : Fin (m + n),
          (Polynomial.sylvester G H m n (σ j) j).natDegree + (σ j : ℕ) ≤
            Fin.addCases (m := m) (n := n) (fun j₁ => d2 + (j₁ : ℕ)) (fun j₂ => d1 + (j₂ : ℕ)) j := by
        intro j
        refine Fin.addCases (m := m) (n := n) (fun j₁ => ?_) (fun j₂ => ?_) j
        · have hne := hentry_ne (Fin.castAdd n j₁)
          simp only [Fin.addCases_left, Polynomial.sylvester, Matrix.of_apply, Set.mem_Icc] at hne ⊢
          split_ifs at hne with hrange
          · rw [if_pos hrange]
            have hle := (degWZ_le_iff H d2).mp le_rfl ((σ (Fin.castAdd n j₁) : ℕ) - (j₁ : ℕ)) hne
            omega
          · exact absurd rfl hne
        · have hne := hentry_ne (Fin.natAdd m j₂)
          simp only [Fin.addCases_right, Polynomial.sylvester, Matrix.of_apply, Set.mem_Icc] at hne ⊢
          split_ifs at hne with hrange
          · rw [if_pos hrange]
            have hle := (degWZ_le_iff G d1).mp le_rfl ((σ (Fin.natAdd m j₂) : ℕ) - (j₂ : ℕ)) hne
            omega
          · exact absurd rfl hne
      have hsum_le := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hcol_bound j
      rw [Finset.sum_add_distrib] at hsum_le
      have hsum_σ : (∑ j : Fin (m + n), (σ j : ℕ)) =
          (∑ j₁ : Fin m, (j₁ : ℕ)) + (∑ j₂ : Fin n, (j₂ : ℕ)) + m * n := by
        rw [Equiv.sum_comp σ (fun i : Fin (m + n) => (i : ℕ)), Fin.sum_univ_add]
        simp only [Fin.val_castAdd, Fin.val_natAdd, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        ring
      have hsum_rhs : (∑ j : Fin (m + n), Fin.addCases (m := m) (n := n)
            (fun j₁ => d2 + (j₁ : ℕ)) (fun j₂ => d1 + (j₂ : ℕ)) j) =
          m * d2 + (∑ j₁ : Fin m, (j₁ : ℕ)) + (n * d1 + (∑ j₂ : Fin n, (j₂ : ℕ))) := by
        rw [Fin.sum_univ_add]
        simp only [Fin.addCases_left, Fin.addCases_right, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      rw [hsum_σ, hsum_rhs] at hsum_le
      have hcancel : (∑ j : Fin (m + n), (Polynomial.sylvester G H m n (σ j) j).natDegree) + m * n ≤
          m * d2 + n * d1 := by omega
      have hquad : m * d2 + n * d1 ≤ d1 * d2 + m * n := by
        zify [hm_le, hn_le]
        nlinarith
      omega
    -- For every `z ∈ Zs := Pts.image Prod.fst`, the fiber `r_z := (Pts.filter (·.1 = z)).card`
    -- satisfies `(X - C z) ^ r_z ∣ Res` via `resultant_mem_pow_of_common_roots` on `O = Polynomial K`!
    let Zs : Finset K := Pts.image Prod.fst
    let fiber (z : K) : Finset K := (Pts.filter fun p => p.1 = z).image Prod.snd
    have hfiber_card : ∀ z : K, (fiber z).card = (Pts.filter fun p => p.1 = z).card := by
      intro z
      refine Finset.card_image_of_injOn fun p1 hp1 p2 hp2 hEq => ?_
      exact Prod.ext ((Finset.mem_filter.mp hp1).2.trans (Finset.mem_filter.mp hp2).2.symm) hEq
    -- Note: if `G.map (evalRingHom z) = 0`, then `X - C z ∣ G.coeff k` for all `k`, contradicting `hG_prim`!
    have hG_z_ne : ∀ z : K, G.map (Polynomial.evalRingHom z) ≠ 0 := by
      intro z h0
      have hdvd_C : Polynomial.C (X - Polynomial.C z) ∣ G := by
        have hcoef : ∀ k : ℕ, X - Polynomial.C z ∣ G.coeff k := fun k => by
          rw [Polynomial.dvd_iff_isRoot, IsRoot.def]
          have := congrArg (fun p : Polynomial K => p.coeff k) h0
          simpa [coeff_map] using this
        choose qOf hqOf using hcoef
        refine ⟨∑ k ∈ G.support, Polynomial.C (qOf k) * X ^ k, ?_⟩
        refine Polynomial.ext fun k => ?_
        simp only [coeff_C_mul, finset_sum_coeff]
        by_cases hk : k ∈ G.support
        · rw [Finset.sum_eq_single k]
          · rw [coeff_X_pow, if_pos rfl, mul_one, hqOf k]
          · intro j _ hj; rw [coeff_X_pow, if_neg hj.symm, mul_zero]
          · intro h; exact absurd hk h
        · rw [Finset.sum_eq_zero]
          · have h0' : G.coeff k = 0 := by simpa using hk
            simp [h0']
          · intro j hj; have hne : k ≠ j := fun h => hk (h ▸ hj); rw [coeff_X_pow, if_neg hne, mul_zero]
      have hU := (Polynomial.isPrimitive_iff_isUnit_of_C_dvd.mp hG_prim) (X - Polynomial.C z) hdvd_C
      exact (Polynomial.irreducible_X_sub_C z).not_isUnit hU
    have hdvd_z : ∀ z ∈ Zs, (X - Polynomial.C z) ^ (fiber z).card ∣ Res := by
      intro z _
      let v : IsDedekindDomain.HeightOneSpectrum (Polynomial K) :=
        ⟨Ideal.span ({X - Polynomial.C z} : Set (Polynomial K)),
          (Ideal.span_singleton_prime (Polynomial.X_sub_C_ne_zero z)).mpr
            (Polynomial.irreducible_X_sub_C z).prime,
          Ideal.span_singleton_eq_bot.not.mpr (Polynomial.X_sub_C_ne_zero z)⟩
      have hres_surj : Function.Surjective (Polynomial.evalRingHom z) :=
        fun c => ⟨Polynomial.C c, by simp⟩
      have hres_ker : RingHom.ker (Polynomial.evalRingHom z) = v.asIdeal := by
        ext p
        rw [RingHom.mem_ker, Polynomial.coe_evalRingHom, Ideal.mem_span_singleton]
        exact (Polynomial.dvd_iff_isRoot (p := p) (a := z)).symm
      have hroots_z : ∀ a ∈ fiber z,
          (G.map (Polynomial.evalRingHom z)).eval a = 0 ∧
          (H.map (Polynomial.evalRingHom z)).eval a = 0 := by
        intro a ha
        rcases Finset.mem_image.mp ha with ⟨p, hp, rfl⟩
        have hp' := Finset.mem_filter.mp hp
        have hz0 := hzeros p hp'.1
        rw [Polynomial.eval_map, Polynomial.eval_map, ← hp'.2]
        exact hz0
      have hcard_le : (fiber z).card ≤ m + n := by
        have hsub : fiber z ⊆ (G.map (Polynomial.evalRingHom z)).roots.toFinset := by
          intro a ha
          rw [Multiset.mem_toFinset, mem_roots (hG_z_ne z), IsRoot.def]
          exact (hroots_z a ha).1
        have h1 : (fiber z).card ≤ (G.map (Polynomial.evalRingHom z)).natDegree :=
          (Finset.card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans (card_roots' _))
        have h2 : (G.map (Polynomial.evalRingHom z)).natDegree ≤ m := Polynomial.natDegree_map_le
        omega
      have hmem := PlaneCurveData.resultant_mem_pow_of_common_roots v (Polynomial.evalRingHom z)
        hres_surj hres_ker G H m n le_rfl le_rfl (fiber z) hcard_le hroots_z
      change Polynomial.resultant G H m n ∈ Ideal.span ({X - Polynomial.C z} : Set (Polynomial K)) ^ (fiber z).card at hmem
      rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hmem
      exact hmem
    have hprod_dvd : (∏ z ∈ Zs, (X - Polynomial.C z) ^ (fiber z).card) ∣ Res := by
      refine Finset.prod_dvd_of_coprime ?_ hdvd_z
      intro z1 _ z2 _ hne
      exact ((Polynomial.isCoprime_X_sub_C_of_isUnit_sub
        (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hne))).pow_left).pow_right
    have hprod_deg : (∏ z ∈ Zs, (X - Polynomial.C z) ^ (fiber z).card).natDegree = Pts.card := by
      have hmonic : ∀ z ∈ Zs, ((X - Polynomial.C z : Polynomial K) ^ (fiber z).card).Monic :=
        fun z _ => (monic_X_sub_C z).pow _
      rw [natDegree_prod_of_monic _ _ hmonic]
      simp_rw [natDegree_pow, natDegree_X_sub_C, mul_one, hfiber_card]
      exact (Finset.card_eq_sum_card_fiberwise (fun p hp => Finset.mem_image_of_mem Prod.fst hp)).symm
    have hdeg_le := Polynomial.natDegree_le_of_dvd hprod_dvd hRes_ne
    omega

/-- Exact additivity of `degWZ` on nonzero bivariate polynomials in `BiWZ K`. -/
lemma degWZ_mul {K : Type*} [Field K] {A B : BiWZ K} (hA : A ≠ 0) (hB : B ≠ 0) :
    degWZ (A * B) = degWZ A + degWZ B := by
  classical
  refine le_antisymm (degWZ_mul_le A B) ?_
  have top_pair : ∀ P : BiWZ K, P ≠ 0 →
      ∃ j0 : ℕ, P.coeff j0 ≠ 0 ∧ (P.coeff j0).natDegree + j0 = degWZ P ∧
        ∀ j, P.coeff j ≠ 0 → j > j0 → (P.coeff j).natDegree + j < degWZ P := by
    intro P hP
    have hPsup : P.support.Nonempty := support_nonempty.mpr hP
    obtain ⟨j1, hj1_mem, hj1_eq⟩ :=
      Finset.exists_mem_eq_sup P.support hPsup (fun j => (P.coeff j).natDegree + j)
    let topP := P.support.filter fun j => (P.coeff j).natDegree + j = degWZ P
    have htopP : topP.Nonempty := ⟨j1, Finset.mem_filter.mpr ⟨hj1_mem, hj1_eq.symm⟩⟩
    let j0 := topP.max' htopP
    have hj0_mem := Finset.max'_mem topP htopP
    refine ⟨j0, mem_support_iff.mp (Finset.mem_filter.mp hj0_mem).1,
      (Finset.mem_filter.mp hj0_mem).2, fun j hj hgt => ?_⟩
    have hle := (degWZ_le_iff P (degWZ P)).mp le_rfl j hj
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
        have h1 := (degWZ_le_iff A (degWZ A)).mp le_rfl x.1 hAx
        have h2 := (degWZ_le_iff B (degWZ B)).mp le_rfl x.2 hBx
        have hmul := natDegree_mul hAx hBx
        by_cases hgt : jA < x.1
        · have := hjA_max x.1 hAx hgt; omega
        · have hgt2 : jB < x.2 := by
            by_contra hle; exact hxne (Prod.ext (by omega) (by omega))
          have := hjB_max x.2 hBx hgt2; omega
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
  have hle := (degWZ_le_iff (A * B) (degWZ (A * B))).mp le_rfl k hk_ne
  omega

lemma degWZ_list_prod {K : Type*} [Field K] (L : List (BiWZ K)) (hL : ∀ P ∈ L, P ≠ 0) :
    degWZ L.prod = (L.map degWZ).sum := by
  induction L with
  | nil => simp [degWZ_one]
  | cons P Ps ih =>
    have hP : P ≠ 0 := hL P (by simp)
    have hPs : ∀ Q ∈ Ps, Q ≠ 0 := fun Q hQ => hL Q (by simp [hQ])
    have hPs_prod : Ps.prod ≠ 0 := List.prod_ne_zero (fun h0 => hPs 0 h0 rfl)
    rw [List.prod_cons, degWZ_mul hP hPs_prod, List.map_cons, List.sum_cons, ih hPs]

/-- **Case A (Vertical line `W = w₀`):** bounds nonpersistent points on `W = w₀` by
`b^2 * (n / (A - B))^2` via plane Bézout in `K[Z][V]`. -/
theorem card_nonpersistent_on_vertical_line {K ι : Type*} [Field K] [IsAlgClosed K] [Infinite K]
    [DecidableEq K] [DecidableEq ι]
    (L : Finset ι) (A B b : ℕ) (hBA : B < A)
    (S : BiWZ K) (Fz : ι → TriWZV K) (hFz_deg : ∀ z ∈ L, degWVZ (Fz z) ≤ b)
    (w0 : K) (Pts : Finset (K × K × K))
    (hPts_w : ∀ p ∈ Pts, p.1 = w0)
    (hPts_S : ∀ p ∈ Pts, evalWZ p.1 p.2.2 S ≠ 0)
    (hPts_agree : ∀ p ∈ Pts, A ≤ (L.filter fun z => evalWVZ p.1 p.2.1 p.2.2 (Fz z) = 0).card)
    (hPts_nonpers : ∀ p ∈ Pts, ∀ I0 : Finset ι, I0 ⊆ L → B < I0.card →
      (∀ z ∈ I0, evalWVZ p.1 p.2.1 p.2.2 (Fz z) = 0) →
      ¬ ∃ p' : K × K × K, p' ≠ p ∧ evalWZ p'.1 p'.2.2 S ≠ 0 ∧
        ∀ z ∈ I0, evalWVZ p'.1 p'.2.1 p'.2.2 (Fz z) = 0) :
    (Pts.card : ℝ) ≤ (b : ℝ) ^ 2 * ((L.card : ℝ) / ((A : ℝ) - (B : ℝ))) ^ 2 := by
  classical
  have hAB_pos : (0 : ℝ) < (A : ℝ) - (B : ℝ) := by
    have : (B : ℝ) < (A : ℝ) := by exact_mod_cast hBA
    linarith
  by_cases hPts_empty : Pts = ∅
  · rw [hPts_empty, Finset.card_empty, Nat.cast_zero]; positivity
  have hPts_ne : Pts.Nonempty := Finset.nonempty_iff_ne_empty.mpr hPts_empty
  -- Specialize `W = w0` into `BiWZ K` (variables `(Z, V)`): `Gz z ∈ K[Z][V]`.
  let evalW0 : TriWZV K →+* BiWZ K :=
    Polynomial.mapRingHom (Polynomial.mapRingHom (Polynomial.evalRingHom w0))
  let Gz (z : ι) : BiWZ K := evalW0 (Fz z)
  have heval_Gz : ∀ (z : ι) (v z0 : K), evalWZ z0 v (Gz z) = evalWVZ w0 v z0 (Fz z) := by
    intro z v z0
    change ((evalWZ z0 v).comp evalW0) (Fz z) = evalWVZ w0 v z0 (Fz z)
    congr 1
    apply Polynomial.ringHom_ext'
    · apply Polynomial.ringHom_ext'
      · apply Polynomial.ringHom_ext'
        · ext c; simp [evalW0, evalWVZ, evalWZV_V, evalWZ]
        · simp [evalW0, evalWVZ, evalWZV_V, evalWZ]
      · simp [evalW0, evalWVZ, evalWZV_V, evalWZ]
    · simp [evalW0, evalWVZ, evalWZV_V, evalWZ]
  have hGz_deg : ∀ z ∈ L, degWZ (Gz z) ≤ b := by
    intro z hz
    rw [degWZ_le_iff]
    intro k hk
    rw [show (Gz z).coeff k = ((Fz z).coeff k).map (Polynomial.evalRingHom w0) by
      simp [Gz, evalW0]] at hk ⊢
    have hFk_ne : (Fz z).coeff k ≠ 0 := fun h0 => hk (by rw [h0, Polynomial.map_zero])
    have h1 := (degWVZ_le_iff (Fz z) b).mp (hFz_deg z hz) k hFk_ne
    have h2 : (((Fz z).coeff k).map (Polynomial.evalRingHom w0)).natDegree ≤ degWZ ((Fz z).coeff k) := by
      refine Polynomial.natDegree_map_le.trans ?_
      have hlc := leadingCoeff_ne_zero.mpr hFk_ne
      have := (degWZ_le_iff _ _).mp le_rfl _ hlc; omega
    omega
  -- Step 1: `Bad1 := {z ∈ L : Gz z = 0}` has size `≤ B` (else any `v' ≠ v` gives a 2nd point!).
  let Bad1 := L.filter fun z => Gz z = 0
  have hBad1_le : Bad1.card ≤ B := by
    by_contra hgt
    obtain ⟨p, hp⟩ := hPts_ne
    obtain ⟨v', hv'_ne⟩ := exists_ne p.2.1
    refine hPts_nonpers p hp Bad1 (Finset.filter_subset _ _) (by omega) (fun z hz => ?_)
      ⟨(w0, v', p.2.2), fun hEq => hv'_ne (congrArg (fun q => q.2.1) hEq), ?_, fun z hz => ?_⟩
    · rw [hPts_w p hp, ← heval_Gz, (Finset.mem_filter.mp hz).2, map_zero]
    · rw [← hPts_w p hp]; exact hPts_S p hp
    · rw [← heval_Gz, (Finset.mem_filter.mp hz).2, map_zero]
  obtain ⟨z1, hz1_mem, hz1_dc⟩ := exists_good_coord_double_count_of_nonempty Pts hPts_ne L Bad1 A B
    (fun p z => evalWVZ p.1 p.2.1 p.2.2 (Fz z) = 0) hBA hBad1_le hPts_agree
  have hz1_L : z1 ∈ L := (Finset.mem_sdiff.mp hz1_mem).1
  have hG1_ne : Gz z1 ≠ 0 := fun h0 => (Finset.mem_sdiff.mp hz1_mem).2 (Finset.mem_filter.mpr ⟨hz1_L, h0⟩)
  let Pts1 := Pts.filter fun p => evalWVZ p.1 p.2.1 p.2.2 (Fz z1) = 0
  -- Factor `Gz z1` in the UFD `BiWZ K` into irreducible factors `Hs : List (BiWZ K)`.
  let Hs : List (BiWZ K) := (UniqueFactorizationMonoid.factors (Gz z1)).toList
  have hHs_irr : ∀ H ∈ Hs, Irreducible H := fun H hH =>
    UniqueFactorizationMonoid.irreducible_of_factor H (Multiset.mem_toList.mp hH)
  have hHs_ne : ∀ H ∈ Hs, H ≠ 0 := fun H hH => (hHs_irr H hH).ne_zero
  obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod hG1_ne
  have hG1_fact : Gz z1 = (u : BiWZ K) * Hs.prod := by
    rw [← hu, Multiset.prod_toList, mul_comm]
  have hHs_deg_sum : (Hs.map degWZ).sum ≤ b := by
    have hu_deg : degWZ (u : BiWZ K) = 0 := by
      rcases Polynomial.isUnit_iff.mp u.isUnit with ⟨g, hgU, hgu⟩
      rcases Polynomial.isUnit_iff.mp hgU with ⟨c, _, rfl⟩
      rw [← hgu, degWZ_C, natDegree_C]
    have hprod_ne : Hs.prod ≠ 0 := List.prod_ne_zero (fun h0 => hHs_ne 0 h0 rfl)
    have h1 := degWZ_mul u.ne_zero hprod_ne
    rw [← hG1_fact, hu_deg, zero_add, degWZ_list_prod Hs hHs_ne] at h1
    rw [← h1]; exact hGz_deg z1 hz1_L
  -- Every `p ∈ Pts1` vanishes on some `H ∈ Hs`.
  have hPts1_cover : ∀ p ∈ Pts1, ∃ H ∈ Hs, evalWZ p.2.2 p.2.1 H = 0 := by
    intro p hp
    have hp_Pts : p ∈ Pts := (Finset.mem_filter.mp hp).1
    have hp_z1 : evalWZ p.2.2 p.2.1 (Gz z1) = 0 := by
      rw [heval_Gz, ← hPts_w p hp_Pts]; exact (Finset.mem_filter.mp hp).2
    rw [hG1_fact, map_mul] at hp_z1
    have hu_ev : evalWZ p.2.2 p.2.1 (u : BiWZ K) ≠ 0 := by
      rcases Polynomial.isUnit_iff.mp u.isUnit with ⟨g, hgU, hgu⟩
      rcases Polynomial.isUnit_iff.mp hgU with ⟨c, hcU, rfl⟩
      rw [← hgu, evalWZ_C, eval_C]; exact isUnit_iff_ne_zero.mp hcU
    have hprod0 : evalWZ p.2.2 p.2.1 Hs.prod = 0 := (mul_eq_zero.mp hp_z1).resolve_left hu_ev
    rw [map_list_prod] at hprod0
    rcases List.mem_map.mp (List.prod_eq_zero_iff.mp hprod0) with ⟨H, hH, hH0⟩
    exact ⟨H, hH, hH0⟩
  -- Bound each fiber `PtsH H := Pts1.filter (fun p => evalWZ p.2.2 p.2.1 H = 0)`.
  have hfiber_bound : ∀ H ∈ Hs,
      ((Pts1.filter fun p => evalWZ p.2.2 p.2.1 H = 0).card : ℝ) ≤
        (degWZ H : ℝ) * (b : ℝ) * ((L.card : ℝ) / ((A : ℝ) - (B : ℝ))) := by
    intro H hH
    set PtsH := Pts1.filter fun p => evalWZ p.2.2 p.2.1 H = 0
    by_cases hPtsH_empty : PtsH = ∅
    · rw [hPtsH_empty, Finset.card_empty, Nat.cast_zero]
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        (div_nonneg (Nat.cast_nonneg _) hAB_pos.le)
    have hPtsH_ne : PtsH.Nonempty := Finset.nonempty_iff_ne_empty.mpr hPtsH_empty
    have hH_irr : Irreducible H := hHs_irr H hH
    let BadH := L.filter fun z => H ∣ Gz z
    have hBadH_le : BadH.card ≤ B := by
      by_contra hgt
      obtain ⟨p, hp⟩ := hPtsH_ne
      have hp1 : p ∈ Pts1 := (Finset.mem_filter.mp hp).1
      have hp_Pts : p ∈ Pts := (Finset.mem_filter.mp hp1).1
      have hp_H : evalWZ p.2.2 p.2.1 H = 0 := (Finset.mem_filter.mp hp).2
      have hSw0 : S.map (Polynomial.evalRingHom w0) ≠ 0 := by
        intro h0
        have : evalWZ w0 p.2.2 S = 0 := by
          have h1 : (S.map (Polynomial.evalRingHom w0)).eval p.2.2 = evalWZ w0 p.2.2 S := by
            rw [Polynomial.eval_map]; rfl
          rw [← h1, h0, eval_zero]
        exact hPts_S p hp_Pts (by rw [hPts_w p hp_Pts]; exact this)
      obtain ⟨v', z', hp'_ne, hS', hH'⟩ : ∃ v' z' : K, (w0, v', z') ≠ p ∧
          evalWZ w0 z' S ≠ 0 ∧ evalWZ z' v' H = 0 := by
        by_cases hH0 : H.natDegree = 0
        · obtain ⟨v', hv'_ne⟩ := exists_ne p.2.1
          refine ⟨v', p.2.2, fun hEq => hv'_ne (congrArg (fun q => q.2.1) hEq),
            by rw [← hPts_w p hp_Pts]; exact hPts_S p hp_Pts, ?_⟩
          rw [eq_C_of_natDegree_eq_zero hH0, evalWZ_C] at hp_H ⊢
          exact hp_H
        · have hlc_ne : H.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hH_irr.ne_zero
          let badZ : Polynomial K :=
            H.leadingCoeff * S.map (Polynomial.evalRingHom w0) * (X - Polynomial.C p.2.2)
          have hbadZ_ne : badZ ≠ 0 :=
            mul_ne_zero (mul_ne_zero hlc_ne hSw0) (Polynomial.X_sub_C_ne_zero _)
          have hfin : {z' : K | badZ.eval z' = 0}.Finite :=
            badZ.roots.toFinset.finite_toSet.subset fun z' hz' => by
              rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hbadZ_ne, IsRoot.def]; exact hz'
          obtain ⟨z', hz'⟩ := (Set.Infinite.diff Set.infinite_univ hfin).nonempty
          have hbadZ_z' : badZ.eval z' ≠ 0 := hz'.2
          have hlc_z' : H.leadingCoeff.eval z' ≠ 0 := fun h => hbadZ_z' (by simp [badZ, h])
          have hS_z' : (S.map (Polynomial.evalRingHom w0)).eval z' ≠ 0 := fun h => hbadZ_z' (by simp [badZ, h])
          have hzne : z' ≠ p.2.2 := fun h => hbadZ_z' (by simp [badZ, h])
          have hHz'_deg : (H.map (Polynomial.evalRingHom z')).natDegree = H.natDegree := by
            apply le_antisymm Polynomial.natDegree_map_le
            apply le_natDegree_of_ne_zero
            rw [coeff_map]; exact hlc_z'
          have hHz'_ne0 : (H.map (Polynomial.evalRingHom z')).degree ≠ 0 := by
            have hne : H.map (Polynomial.evalRingHom z') ≠ 0 := fun h => by
              rw [h, natDegree_zero] at hHz'_deg; exact hH0 hHz'_deg.symm
            rw [Polynomial.degree_eq_natDegree hne, hHz'_deg]
            exact_mod_cast hH0
          obtain ⟨v', hv'⟩ := IsAlgClosed.exists_root (H.map (Polynomial.evalRingHom z')) hHz'_ne0
          refine ⟨v', z', fun hEq => hzne (congrArg (fun q => q.2.2) hEq), ?_, ?_⟩
          · have h1 : (S.map (Polynomial.evalRingHom w0)).eval z' = evalWZ w0 z' S := by
              rw [Polynomial.eval_map]; rfl
            rwa [← h1]
          · have h1 : (H.map (Polynomial.evalRingHom z')).eval v' = evalWZ z' v' H := by
              rw [Polynomial.eval_map]; rfl
            rwa [← h1]
      refine hPts_nonpers p hp_Pts BadH (Finset.filter_subset _ _) (by omega) (fun z hz => ?_)
        ⟨(w0, v', z'), hp'_ne, hS', fun z hz => ?_⟩
      · rcases (Finset.mem_filter.mp hz).2 with ⟨Q, hQ⟩
        rw [hPts_w p hp_Pts, ← heval_Gz, hQ, map_mul, hp_H, zero_mul]
      · rcases (Finset.mem_filter.mp hz).2 with ⟨Q, hQ⟩
        rw [← heval_Gz, hQ, map_mul, hH', zero_mul]
    obtain ⟨z2, hz2_mem, hz2_dc⟩ := exists_good_coord_double_count_of_nonempty PtsH hPtsH_ne L BadH A B
      (fun p z => evalWVZ p.1 p.2.1 p.2.2 (Fz z) = 0) hBA hBadH_le
      (fun p hp => hPts_agree p (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1)
    have hz2_L : z2 ∈ L := (Finset.mem_sdiff.mp hz2_mem).1
    have hH_ndvd : ¬ H ∣ Gz z2 := fun h => (Finset.mem_sdiff.mp hz2_mem).2 (Finset.mem_filter.mpr ⟨hz2_L, h⟩)
    let PtsH2 := PtsH.filter fun p => evalWVZ p.1 p.2.1 p.2.2 (Fz z2) = 0
    -- Inject `PtsH2` into `K × K` via `p ↦ (p.2.2, p.2.1)` (since `p.1 = w0`).
    have hinj : Set.InjOn (fun p : K × K × K => (p.2.2, p.2.1)) (PtsH2 : Set (K × K × K)) := by
      intro p1 hp1 p2 hp2 hEq
      have hw1 := hPts_w p1 (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp1).1).1).1
      have hw2 := hPts_w p2 (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp2).1).1).1
      exact Prod.ext (hw1.trans hw2.symm) (Prod.ext (congrArg Prod.snd hEq) (congrArg Prod.fst hEq))
    have hbezout : PtsH2.card ≤ degWZ H * b := by
      calc PtsH2.card = (PtsH2.image fun p : K × K × K => (p.2.2, p.2.1)).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ degWZ H * degWZ (Gz z2) := by
            refine card_common_zeros_bivar_le H (Gz z2) hH_irr hH_ndvd _ fun q hq => ?_
            rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
            have hp_H : evalWZ p.2.2 p.2.1 H = 0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
            have hp_Pts : p ∈ Pts :=
              (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1
            have hp_z2 : evalWZ p.2.2 p.2.1 (Gz z2) = 0 := by
              rw [heval_Gz, ← hPts_w p hp_Pts]; exact (Finset.mem_filter.mp hp).2
            exact ⟨hp_H, hp_z2⟩
        _ ≤ degWZ H * b := Nat.mul_le_mul_left _ (hGz_deg z2 hz2_L)
    have hdcR : ((A : ℝ) - (B : ℝ)) * (PtsH.card : ℝ) ≤ (L.card : ℝ) * (PtsH2.card : ℝ) := by
      have h1 : (((A - B) * PtsH.card : ℕ) : ℝ) ≤ ((L.card * PtsH2.card : ℕ) : ℝ) := by
        exact_mod_cast hz2_dc
      rw [Nat.cast_mul, Nat.cast_sub hBA.le, Nat.cast_mul] at h1
      exact h1
    have hbezR : (PtsH2.card : ℝ) ≤ (degWZ H : ℝ) * (b : ℝ) := by exact_mod_cast hbezout
    rw [mul_div_assoc', le_div_iff₀ hAB_pos]
    nlinarith
  -- Sum over `H ∈ Hs` and multiply by outer `v_ratio`.
  have hPts1_le : (Pts1.card : ℝ) ≤ (b : ℝ) ^ 2 * ((L.card : ℝ) / ((A : ℝ) - (B : ℝ))) := by
    have hcov_card : ∀ (L_H : List (BiWZ K)),
        (Pts1.filter fun p => ∃ H ∈ L_H, evalWZ p.2.2 p.2.1 H = 0).card ≤
          (L_H.map fun H => (Pts1.filter fun p => evalWZ p.2.2 p.2.1 H = 0).card).sum := by
      intro L_H
      induction L_H with
      | nil => simp
      | cons H L_H ih =>
        simp only [List.mem_cons, exists_eq_or_imp, List.map_cons, List.sum_cons]
        have hsub : (Pts1.filter fun p => evalWZ p.2.2 p.2.1 H = 0 ∨ ∃ H' ∈ L_H, evalWZ p.2.2 p.2.1 H' = 0) ⊆
            (Pts1.filter fun p => evalWZ p.2.2 p.2.1 H = 0) ∪
            (Pts1.filter fun p => ∃ H' ∈ L_H, evalWZ p.2.2 p.2.1 H' = 0) := by
          intro p hp; rw [Finset.mem_filter] at hp
          rcases hp.2 with h1 | h2
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp.1, h1⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp.1, h2⟩)
        exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left ih _))
    have hPts1_eq : Pts1 = Pts1.filter fun p => ∃ H ∈ Hs, evalWZ p.2.2 p.2.1 H = 0 := by
      refine Finset.ext fun p => ?_
      conv_rhs => rw [Finset.mem_filter]
      exact ⟨fun h => ⟨h, hPts1_cover p h⟩, fun h => h.1⟩
    have hcard_nat : Pts1.card ≤ (Hs.map fun H => (Pts1.filter fun p => evalWZ p.2.2 p.2.1 H = 0).card).sum := by
      conv_lhs => rw [hPts1_eq]
      exact hcov_card Hs
    have hsumR_aux : ∀ (L_H : List (BiWZ K)),
        (∀ H ∈ L_H, ((Pts1.filter fun p => evalWZ p.2.2 p.2.1 H = 0).card : ℝ) ≤
          (degWZ H : ℝ) * (b : ℝ) * ((L.card : ℝ) / ((A : ℝ) - (B : ℝ)))) →
        ((L_H.map fun H => (Pts1.filter fun p => evalWZ p.2.2 p.2.1 H = 0).card).sum : ℝ) ≤
          ((L_H.map degWZ).sum : ℝ) * (b : ℝ) * ((L.card : ℝ) / ((A : ℝ) - (B : ℝ))) := by
      intro L_H hfb
      induction L_H with
      | nil => simp
      | cons H L_H ih =>
        simp only [List.map_cons, List.sum_cons, Nat.cast_add]
        have h1 := hfb H (List.mem_cons_self ..)
        have h2 := ih fun H' hH' => hfb H' (List.mem_cons_of_mem H hH')
        linarith
    have hsumR := hsumR_aux Hs hfiber_bound
    have hdegR : ((Hs.map degWZ).sum : ℝ) ≤ (b : ℝ) := by exact_mod_cast hHs_deg_sum
    have h1 : (Pts1.card : ℝ) ≤ ((Hs.map degWZ).sum : ℝ) * (b : ℝ) * ((L.card : ℝ) / ((A : ℝ) - (B : ℝ))) :=
      le_trans (Nat.cast_le.mpr hcard_nat) hsumR
    have hv_nn : (0 : ℝ) ≤ (L.card : ℝ) / ((A : ℝ) - (B : ℝ)) :=
      div_nonneg (Nat.cast_nonneg _) hAB_pos.le
    have h2 : ((Hs.map degWZ).sum : ℝ) * (b : ℝ) * ((L.card : ℝ) / ((A : ℝ) - (B : ℝ))) ≤
        (b : ℝ) ^ 2 * ((L.card : ℝ) / ((A : ℝ) - (B : ℝ))) := by
      rw [sq]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hdegR (Nat.cast_nonneg b)) hv_nn
    exact h1.trans h2
  have hdc1R : ((A : ℝ) - (B : ℝ)) * (Pts.card : ℝ) ≤ (L.card : ℝ) * (Pts1.card : ℝ) := by
    have h1 : (((A - B) * Pts.card : ℕ) : ℝ) ≤ ((L.card * Pts1.card : ℕ) : ℝ) := by
      exact_mod_cast hz1_dc
    rw [Nat.cast_mul, Nat.cast_sub hBA.le, Nat.cast_mul] at h1
    exact h1
  have hv_pos : (0 : ℝ) ≤ (L.card : ℝ) / ((A : ℝ) - (B : ℝ)) :=
    div_nonneg (Nat.cast_nonneg _) hAB_pos.le
  have hdiv1 : (Pts.card : ℝ) ≤ ((L.card : ℝ) / ((A : ℝ) - (B : ℝ))) * (Pts1.card : ℝ) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hAB_pos]; linarith
  calc (Pts.card : ℝ) ≤ ((L.card : ℝ) / ((A : ℝ) - (B : ℝ))) * (Pts1.card : ℝ) := hdiv1
    _ ≤ ((L.card : ℝ) / ((A : ℝ) - (B : ℝ))) * ((b : ℝ) ^ 2 * ((L.card : ℝ) / ((A : ℝ) - (B : ℝ)))) :=
        mul_le_mul_of_nonneg_left hPts1_le hv_pos
    _ = (b : ℝ) ^ 2 * ((L.card : ℝ) / ((A : ℝ) - (B : ℝ))) ^ 2 := by ring

/-- **Case B (Plane curve `C : PlaneCurveData K`):** bounds nonpersistent points on `C \ {S = 0}`
by `2 * D_V * h0 * b * (n / (A - B))^2` via `AffineMCA.CurveField`'s product formula, curve height,
and DVR Sylvester nullity bound. -/
theorem card_nonpersistent_on_plane_curve {K ι : Type*} [Field K] [IsAlgClosed K] [Infinite K]
    [DecidableEq K] [DecidableEq ι]
    (C : PlaneCurveData K) (S : BiWZ K) (hS_ndvd : ¬ C.P ∣ S)
    (L : Finset ι) (A B D_V b : ℕ) (hBA : B < A)
    (Fz : ι → TriWZV K)
    (hFz_degV : ∀ z ∈ L, (Fz z).natDegree ≤ D_V)
    (hFz_degWVZ : ∀ z ∈ L, degWVZ (Fz z) ≤ b)
    (Pts : Finset (K × K × K))
    (hPts_P : ∀ p ∈ Pts, evalWZ p.1 p.2.2 C.P = 0)
    (hPts_S : ∀ p ∈ Pts, evalWZ p.1 p.2.2 S ≠ 0)
    (hPts_agree : ∀ p ∈ Pts, A ≤ (L.filter fun z => evalWVZ p.1 p.2.1 p.2.2 (Fz z) = 0).card)
    (hPts_nonpers : ∀ p ∈ Pts, ∀ I0 : Finset ι, I0 ⊆ L → B < I0.card →
      (∀ z ∈ I0, evalWVZ p.1 p.2.1 p.2.2 (Fz z) = 0) →
      ¬ ∃ p' : K × K × K, p' ≠ p ∧ evalWZ p'.1 p'.2.2 S ≠ 0 ∧
        ∀ z ∈ I0, evalWVZ p'.1 p'.2.1 p'.2.2 (Fz z) = 0) :
    (Pts.card : ℝ) ≤
      2 * (D_V : ℝ) * (C.P.natDegree : ℝ) * (b : ℝ) *
        ((L.card : ℝ) / ((A : ℝ) - (B : ℝ))) ^ 2 := by
  classical
  have hAB_pos : (0 : ℝ) < (A : ℝ) - (B : ℝ) := by
    have : (B : ℝ) < (A : ℝ) := by exact_mod_cast hBA
    linarith
  have hv_nn : (0 : ℝ) ≤ (L.card : ℝ) / ((A : ℝ) - (B : ℝ)) :=
    div_nonneg (Nat.cast_nonneg _) hAB_pos.le
  by_cases hPts_empty : Pts = ∅
  · rw [hPts_empty, Finset.card_empty, Nat.cast_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
      (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) (sq_nonneg _)
  have hPts_ne : Pts.Nonempty := Finset.nonempty_iff_ne_empty.mpr hPts_empty
  -- Step 1: `Bad1 := {z ∈ L : (Fz z).map C.biWZToKC = 0}` has size `≤ B`.
  let Bad1 := L.filter fun z => (Fz z).map C.biWZToKC = 0
  have hBad1_le : Bad1.card ≤ B := by
    by_contra hgt
    obtain ⟨p, hp⟩ := hPts_ne
    obtain ⟨v', hv'_ne⟩ := exists_ne p.2.1
    have hev_zero : ∀ z ∈ Bad1, ∀ v0 : K, evalWVZ p.1 v0 p.2.2 (Fz z) = 0 := by
      intro z hz v0
      have hFC0 : (Fz z).map C.biWZToKC = 0 := (Finset.mem_filter.mp hz).2
      have hV0 : evalWZV_V p.1 p.2.2 (Fz z) = 0 := by
        ext k
        rw [evalWZV_V, coe_mapRingHom, coeff_map, coeff_zero]
        have hk0 : C.biWZToKC ((Fz z).coeff k) = 0 := by
          have hk := congrArg (fun q : Polynomial C.KC => q.coeff k) hFC0
          dsimp only at hk; rwa [coeff_map, coeff_zero] at hk
        rcases (C.biWZToKC_eq_zero_iff_dvd ((Fz z).coeff k)).mp hk0 with ⟨Q, hQ⟩
        rw [hQ, map_mul, hPts_P p hp, zero_mul]
      simp [evalWVZ, hV0]
    exact hPts_nonpers p hp Bad1 (Finset.filter_subset _ _) (by omega)
      (fun z hz => hev_zero z hz p.2.1)
      ⟨(p.1, v', p.2.2), fun hEq => hv'_ne (congrArg (fun q => q.2.1) hEq),
        hPts_S p hp, fun z hz => hev_zero z hz v'⟩
  obtain ⟨z1, hz1_mem, hz1_dc⟩ := exists_good_coord_double_count_of_nonempty Pts hPts_ne L Bad1 A B
    (fun p z => evalWVZ p.1 p.2.1 p.2.2 (Fz z) = 0) hBA hBad1_le hPts_agree
  have hz1_L : z1 ∈ L := (Finset.mem_sdiff.mp hz1_mem).1
  let F1C : Polynomial C.KC := (Fz z1).map C.biWZToKC
  have hF1C_ne : F1C ≠ 0 := fun h0 =>
    (Finset.mem_sdiff.mp hz1_mem).2 (Finset.mem_filter.mpr ⟨hz1_L, h0⟩)
  let Pts1 := Pts.filter fun p => evalWVZ p.1 p.2.1 p.2.2 (Fz z1) = 0
  let baseOf (p : K × K × K) : K × K := (p.1, p.2.2)
  let BasePts : Finset (K × K) := Pts1.image baseOf
  have hBase_P : ∀ q ∈ BasePts, evalWZ q.1 q.2 C.P = 0 := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
    exact hPts_P p (Finset.mem_filter.mp hp).1
  have hlifts : ∀ q : K × K, ∃ v : IsDedekindDomain.HeightOneSpectrum C.OC,
      evalWZ q.1 q.2 C.P = 0 → ∀ A : BiWZ K, C.resMap v (C.biWZToOC A) = evalWZ q.1 q.2 A := by
    intro q
    by_cases hqP : evalWZ q.1 q.2 C.P = 0
    · obtain ⟨v, hv⟩ := C.exists_place_over_point q.1 q.2 hqP
      exact ⟨v, fun _ => hv⟩
    · have hP0_mon : (C.P.map (Polynomial.evalRingHom (0 : K))).Monic := C.hP_mon.map _
      have hP0_deg : (C.P.map (Polynomial.evalRingHom (0 : K))).degree ≠ 0 := by
        rw [Polynomial.degree_eq_natDegree hP0_mon.ne_zero, C.hP_mon.natDegree_map]
        exact_mod_cast (by have := C.hP_degZ; omega : C.P.natDegree ≠ 0)
      obtain ⟨z0, hz0⟩ := IsAlgClosed.exists_root _ hP0_deg
      have hPz0 : evalWZ 0 z0 C.P = 0 := by
        have : (C.P.map (Polynomial.evalRingHom (0 : K))).eval z0 = evalWZ 0 z0 C.P := by
          rw [Polynomial.eval_map]; rfl
        rw [← this]; exact hz0
      obtain ⟨v0, _⟩ := C.exists_place_over_point 0 z0 hPz0
      exact ⟨v0, fun h => absurd h hqP⟩
  choose vOf hvOf using hlifts
  have hvOf_inj : Set.InjOn vOf (BasePts : Set (K × K)) := by
    intro q1 hq1 q2 hq2 hEq
    have ⟨hw, hz⟩ := C.eq_of_place_over_points (vOf q1) q1.1 q1.2 q2.1 q2.2
      (hvOf q1 (hBase_P q1 hq1)) (hEq ▸ hvOf q2 (hBase_P q2 hq2))
    exact Prod.ext hw hz
  let Gs : List (Polynomial C.KC) := (UniqueFactorizationMonoid.factors F1C).toList
  have hGs_irr : ∀ G ∈ Gs, Irreducible G := fun G hG =>
    UniqueFactorizationMonoid.irreducible_of_factor G (Multiset.mem_toList.mp hG)
  have hGs_ne : ∀ G ∈ Gs, G ≠ 0 := fun G hG => (hGs_irr G hG).ne_zero
  have hGs_deg_pos : ∀ G ∈ Gs, 1 ≤ G.natDegree := by
    intro G hG
    by_contra h0
    have hdeg0 : G.natDegree = 0 := by omega
    have hG_C : G = Polynomial.C (G.coeff 0) := eq_C_of_natDegree_eq_zero hdeg0
    have hc_ne : G.coeff 0 ≠ 0 := fun h => (hGs_ne G hG) (by rw [hG_C, h, map_zero])
    exact (hGs_irr G hG).not_isUnit (by rw [hG_C]; exact (isUnit_iff_ne_zero.mpr hc_ne).map Polynomial.C)
  obtain ⟨u1, hu1⟩ := UniqueFactorizationMonoid.factors_prod hF1C_ne
  obtain ⟨c1, hc1U, hc1_eq⟩ := Polynomial.isUnit_iff.mp u1.isUnit
  have hc1_ne : c1 ≠ 0 := isUnit_iff_ne_zero.mp hc1U
  have hF1C_fact : F1C = Polynomial.C c1 * Gs.prod := by
    rw [← hu1, Multiset.prod_toList, ← hc1_eq, mul_comm]
  have hGs_deg_sum : (Gs.map Polynomial.natDegree).sum ≤ D_V := by
    have hprod_ne : Gs.prod ≠ 0 := List.prod_ne_zero (fun h0 => hGs_ne 0 h0 rfl)
    have hdeg_prod_aux : ∀ (L_G : List (Polynomial C.KC)), (∀ H ∈ L_G, H ≠ 0) →
        L_G.prod.natDegree = (L_G.map Polynomial.natDegree).sum := by
      intro L_G hLG
      induction L_G with
      | nil => simp
      | cons G L_G ih =>
        have hG : G ≠ 0 := hLG G (by simp)
        have hLG' : ∀ H ∈ L_G, H ≠ 0 := fun H hH => hLG H (by simp [hH])
        have hLG_prod : L_G.prod ≠ 0 := List.prod_ne_zero (fun h0 => hLG' 0 h0 rfl)
        rw [List.prod_cons, List.map_cons, List.sum_cons, natDegree_mul hG hLG_prod, ih hLG']
    have hF1C_deg : F1C.natDegree ≤ D_V := Polynomial.natDegree_map_le.trans (hFz_degV z1 hz1_L)
    rw [← hdeg_prod_aux Gs hGs_ne, ← natDegree_C_mul hc1_ne, ← hF1C_fact]
    exact hF1C_deg
  have hheight_budget :
      (∑ᶠ v : IsDedekindDomain.HeightOneSpectrum C.OC, PlaneCurveData.polyMinOrdV C.KC v F1C) +
        (Gs.map C.curveHeight).sum ≤ (C.P.natDegree : ℤ) * (b : ℤ) := by
    have hH_prod_aux : ∀ (L_G : List (Polynomial C.KC)), (∀ H ∈ L_G, H ≠ 0) →
        C.curveHeight L_G.prod = (L_G.map C.curveHeight).sum := by
      intro L_G hLG
      induction L_G with
      | nil =>
        simp only [List.prod_nil, List.map_nil, List.sum_nil]
        have h1 : (1 : Polynomial C.KC) = Polynomial.C (1 : C.KC) := (map_one _).symm
        rw [h1, C.curveHeight_C one_ne_zero]
      | cons G L_G ih =>
        have hG : G ≠ 0 := hLG G (by simp)
        have hLG' : ∀ H ∈ L_G, H ≠ 0 := fun H hH => hLG H (by simp [hH])
        have hLG_prod : L_G.prod ≠ 0 := List.prod_ne_zero (fun h0 => hLG' 0 h0 rfl)
        rw [List.prod_cons, List.map_cons, List.sum_cons, C.curveHeight_mul hG hLG_prod, ih hLG']
    have hH_prod : C.curveHeight F1C = (Gs.map C.curveHeight).sum := by
      have hprod_ne : Gs.prod ≠ 0 := List.prod_ne_zero (fun h0 => hGs_ne 0 h0 rfl)
      rw [hF1C_fact, C.curveHeight_mul (C_ne_zero.mpr hc1_ne) hprod_ne, C.curveHeight_C hc1_ne, zero_add]
      exact hH_prod_aux Gs hGs_ne
    rw [← hH_prod]
    have hdef : C.curveHeight F1C =
        -(∑ᶠ v : IsDedekindDomain.HeightOneSpectrum C.OC, PlaneCurveData.polyMinOrdV C.KC v F1C) -
        (∑ᶠ v : IsDedekindDomain.HeightOneSpectrum C.OInf,
          PlaneCurveData.polyMinOrdVOverX (K := K) C.LInf v (F1C.map C.isoInf.toRingHom)) := rfl
    rw [hdef]
    have hinf := C.neg_sum_inf_polyMinOrdV_le (Fz z1) b (hFz_degWVZ z1 hz1_L) hF1C_ne
    linarith
  let PtsVert := Pts1.filter fun p => evalWZV_V p.1 p.2.2 (Fz z1) = 0
  let PtsNonVert := Pts1.filter fun p => evalWZV_V p.1 p.2.2 (Fz z1) ≠ 0
  -- Part 1: Vertical points `PtsVert`.
  have hPtsVert_le : (PtsVert.card : ℝ) ≤
      (D_V : ℝ) *
        ((∑ᶠ v : IsDedekindDomain.HeightOneSpectrum C.OC, PlaneCurveData.polyMinOrdV C.KC v F1C : ℤ) : ℝ) *
        ((L.card : ℝ) / ((A : ℝ) - (B : ℝ))) := by
    let BaseVert : Finset (K × K) := PtsVert.image baseOf
    have hvert_fiber : ∀ q ∈ BaseVert,
        ((PtsVert.filter fun p => baseOf p = q).card : ℝ) ≤
          (D_V : ℝ) * ((L.card : ℝ) / ((A : ℝ) - (B : ℝ))) := by
      intro q hq
      set Fq := PtsVert.filter fun p => baseOf p = q
      have hFq_ne : Fq.Nonempty := by
        rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
        exact ⟨p, Finset.mem_filter.mpr ⟨hp, rfl⟩⟩
      let Badq := L.filter fun z => evalWZV_V q.1 q.2 (Fz z) = 0
      have hBadq_le : Badq.card ≤ B := by
        by_contra hgt
        obtain ⟨p, hp⟩ := hFq_ne
        have hp_vert : p ∈ PtsVert := (Finset.mem_filter.mp hp).1
        have hp_base : baseOf p = q := (Finset.mem_filter.mp hp).2
        have hp_Pts : p ∈ Pts := (Finset.mem_filter.mp (Finset.mem_filter.mp hp_vert).1).1
        obtain ⟨v', hv'_ne⟩ := exists_ne p.2.1
        refine hPts_nonpers p hp_Pts Badq (Finset.filter_subset _ _) (by omega)
          (fun z hz => ?_)
          ⟨(p.1, v', p.2.2), fun hEq => hv'_ne (congrArg (fun r => r.2.1) hEq),
            hPts_S p hp_Pts, fun z hz => ?_⟩
        · have hV0 : evalWZV_V p.1 p.2.2 (Fz z) = 0 := by
            have := (Finset.mem_filter.mp hz).2
            rw [← hp_base] at this; exact this
          simp [evalWVZ, hV0]
        · have hV0 : evalWZV_V p.1 p.2.2 (Fz z) = 0 := by
            have := (Finset.mem_filter.mp hz).2
            rw [← hp_base] at this; exact this
          simp [evalWVZ, hV0]
      obtain ⟨z2, hz2_mem, hz2_dc⟩ := exists_good_coord_double_count_of_nonempty Fq hFq_ne L Badq A B
        (fun p z => evalWVZ p.1 p.2.1 p.2.2 (Fz z) = 0) hBA hBadq_le
        (fun p hp => hPts_agree p (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1)
      have hz2_L : z2 ∈ L := (Finset.mem_sdiff.mp hz2_mem).1
      have hFz2_ne : evalWZV_V q.1 q.2 (Fz z2) ≠ 0 := fun h0 =>
        (Finset.mem_sdiff.mp hz2_mem).2 (Finset.mem_filter.mpr ⟨hz2_L, h0⟩)
      let Fq2 := Fq.filter fun p => evalWVZ p.1 p.2.1 p.2.2 (Fz z2) = 0
      have hFq2_le : Fq2.card ≤ D_V := by
        have hinj : Set.InjOn (fun p : K × K × K => p.2.1) (Fq2 : Set (K × K × K)) := by
          intro p1 hp1 p2 hp2 hEq
          have hb1 : baseOf p1 = q := (Finset.mem_filter.mp (Finset.mem_filter.mp hp1).1).2
          have hb2 : baseOf p2 = q := (Finset.mem_filter.mp (Finset.mem_filter.mp hp2).1).2
          have hb : (p1.1, p1.2.2) = (p2.1, p2.2.2) := hb1.trans hb2.symm
          exact Prod.ext (Prod.mk.inj hb).1 (Prod.ext hEq (Prod.mk.inj hb).2)
        have hsub : (Fq2.image fun p => p.2.1) ⊆ (evalWZV_V q.1 q.2 (Fz z2)).roots.toFinset := by
          intro v0 hv0
          rcases Finset.mem_image.mp hv0 with ⟨p, hp, rfl⟩
          have hb : (p.1, p.2.2) = (q.1, q.2) := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
          rw [Multiset.mem_toFinset, mem_roots hFz2_ne, IsRoot.def]
          have h0 : evalWVZ p.1 p.2.1 p.2.2 (Fz z2) = 0 := (Finset.mem_filter.mp hp).2
          rw [(Prod.mk.inj hb).1, (Prod.mk.inj hb).2] at h0; exact h0
        calc Fq2.card = (Fq2.image fun p => p.2.1).card := (Finset.card_image_of_injOn hinj).symm
          _ ≤ (evalWZV_V q.1 q.2 (Fz z2)).roots.toFinset.card := Finset.card_le_card hsub
          _ ≤ (evalWZV_V q.1 q.2 (Fz z2)).natDegree :=
              (Multiset.toFinset_card_le _).trans (card_roots' _)
          _ ≤ (Fz z2).natDegree := Polynomial.natDegree_map_le
          _ ≤ D_V := hFz_degV z2 hz2_L
      have hdcR : ((A : ℝ) - (B : ℝ)) * (Fq.card : ℝ) ≤ (L.card : ℝ) * (Fq2.card : ℝ) := by
        have h1 : (((A - B) * Fq.card : ℕ) : ℝ) ≤ ((L.card * Fq2.card : ℕ) : ℝ) := by exact_mod_cast hz2_dc
        rw [Nat.cast_mul, Nat.cast_sub hBA.le, Nat.cast_mul] at h1; exact h1
      have hFq2R : (Fq2.card : ℝ) ≤ (D_V : ℝ) := by exact_mod_cast hFq2_le
      rw [mul_div_assoc', le_div_iff₀ hAB_pos]
      nlinarith
    have hBaseVert_sub : BaseVert ⊆ BasePts :=
      Finset.image_subset_image (Finset.filter_subset _ _)
    have hBaseVert_le_sum : (BaseVert.card : ℤ) ≤
        ∑ᶠ v : IsDedekindDomain.HeightOneSpectrum C.OC, PlaneCurveData.polyMinOrdV C.KC v F1C := by
      let VVert : Finset (IsDedekindDomain.HeightOneSpectrum C.OC) := BaseVert.image vOf
      have hVVert_card : VVert.card = BaseVert.card :=
        Finset.card_image_of_injOn (hvOf_inj.mono (Finset.coe_subset.mpr hBaseVert_sub))
      have hmin_nn : ∀ v : IsDedekindDomain.HeightOneSpectrum C.OC,
          0 ≤ PlaneCurveData.polyMinOrdV C.KC v F1C := fun v => by
        rw [PlaneCurveData.le_polyMinOrdV_iff C.KC v hF1C_ne]
        intro k _; rw [coeff_map, PlaneCurveData.biWZToKC, RingHom.comp_apply]
        exact ordV_coe_nonneg C.KC v _
      have hmin_ge1 : ∀ v ∈ VVert, 1 ≤ PlaneCurveData.polyMinOrdV C.KC v F1C := by
        intro v hv
        rcases Finset.mem_image.mp hv with ⟨q, hq, rfl⟩
        rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
        have hV0 : evalWZV_V p.1 p.2.2 (Fz z1) = 0 := (Finset.mem_filter.mp hp).2
        have hres0 : ((Fz z1).map C.biWZToOC).map (C.resMap (vOf (baseOf p))) = 0 := by
          rw [C.map_resMap_biWZToOC_eq_evalWZV_V _ p.1 p.2.2
            (hvOf (baseOf p) (hPts_P p (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1)), hV0]
        rw [PlaneCurveData.le_polyMinOrdV_iff C.KC (vOf (baseOf p)) hF1C_ne]
        intro k hk
        rw [coeff_map, PlaneCurveData.biWZToKC, RingHom.comp_apply] at hk ⊢
        have hneO : C.biWZToOC ((Fz z1).coeff k) ≠ 0 := fun h => hk (by rw [h, map_zero])
        rw [ordV_coe_eq_intOrdV C.KC _ hneO]
        have hmem_v : C.biWZToOC ((Fz z1).coeff k) ∈ (vOf (baseOf p)).asIdeal := by
          rw [← C.resMap_ker, RingHom.mem_ker]
          have hck := congrArg (fun r : Polynomial K => r.coeff k) hres0
          dsimp only at hck; rwa [coeff_map, coeff_map, coeff_zero] at hck
        exact_mod_cast (intOrdV_pos_iff_mem _ hneO).mpr hmem_v
      have hfin_F1 := PlaneCurveData.polyMinOrdV_finite_support (O := C.OC) C.KC hF1C_ne
      let Sbig := VVert ∪ hfin_F1.toFinset
      rw [finsum_eq_sum_of_support_subset _ (s := Sbig) (fun v hv =>
        Finset.mem_coe.mpr (Finset.mem_union_right _ (hfin_F1.mem_toFinset.mpr hv)))]
      calc (BaseVert.card : ℤ) = (VVert.card : ℤ) := by rw [hVVert_card]
        _ = ∑ _v ∈ VVert, (1 : ℤ) := by simp [Finset.sum_const]
        _ ≤ ∑ v ∈ VVert, PlaneCurveData.polyMinOrdV C.KC v F1C := Finset.sum_le_sum hmin_ge1
        _ ≤ ∑ v ∈ Sbig, PlaneCurveData.polyMinOrdV C.KC v F1C :=
            Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (fun v _ _ => hmin_nn v)
    have hPtsVert_sum : (PtsVert.card : ℝ) ≤ (BaseVert.card : ℝ) * (D_V : ℝ) * ((L.card : ℝ) / ((A : ℝ) - (B : ℝ))) := by
      have hfib : PtsVert.card = ∑ q ∈ BaseVert, (PtsVert.filter fun p => baseOf p = q).card :=
        Finset.card_eq_sum_card_fiberwise (fun p hp => Finset.mem_image_of_mem baseOf hp)
      have hcast : (PtsVert.card : ℝ) = ∑ q ∈ BaseVert, ((PtsVert.filter fun p => baseOf p = q).card : ℝ) := by
        rw [hfib, Nat.cast_sum]
      rw [hcast]
      calc ∑ q ∈ BaseVert, ((PtsVert.filter fun p => baseOf p = q).card : ℝ)
          ≤ ∑ _q ∈ BaseVert, (D_V : ℝ) * ((L.card : ℝ) / ((A : ℝ) - (B : ℝ))) :=
            Finset.sum_le_sum hvert_fiber
        _ = (BaseVert.card : ℝ) * (D_V : ℝ) * ((L.card : ℝ) / ((A : ℝ) - (B : ℝ))) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
    have hBV_R : (BaseVert.card : ℝ) ≤
        ((∑ᶠ v : IsDedekindDomain.HeightOneSpectrum C.OC, PlaneCurveData.polyMinOrdV C.KC v F1C : ℤ) : ℝ) := by
      exact_mod_cast hBaseVert_le_sum
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hBV_R (Nat.cast_nonneg D_V)) hv_nn
    linarith
  -- Part 2: Choose primitive scalings for each `G ∈ Gs` at each finite place `v`.
  have hprim_ex : ∀ (G : Polynomial C.KC) (v : IsDedekindDomain.HeightOneSpectrum C.OC),
      ∃ (c : C.KC) (Gv : Polynomial C.OC),
        G ≠ 0 → c ≠ 0 ∧ Gv.map (algebraMap C.OC C.KC) = Polynomial.C c * G ∧
          PlaneCurveData.polyMinOrdV C.KC v (Polynomial.C c * G) = 0 := by
    intro G v
    by_cases hG : G ≠ 0
    · obtain ⟨c, Gv, hc, hmap, hmin⟩ := PlaneCurveData.exists_primitive_scaling C.KC v hG
      exact ⟨c, Gv, fun _ => ⟨hc, hmap, hmin⟩⟩
    · exact ⟨1, 0, fun h => absurd h hG⟩
  choose cGOf GvOf hprimSpec using hprim_ex
  have hNonVert_cover : ∀ p ∈ PtsNonVert, ∃ G ∈ Gs,
      ((GvOf G (vOf (baseOf p))).map (C.resMap (vOf (baseOf p)))).eval p.2.1 = 0 := by
    intro p hp
    have hp1 : p ∈ Pts1 := (Finset.mem_filter.mp hp).1
    have hp_neV : evalWZV_V p.1 p.2.2 (Fz z1) ≠ 0 := (Finset.mem_filter.mp hp).2
    have hp_Pts : p ∈ Pts := (Finset.mem_filter.mp hp1).1
    have hp_z1 : evalWVZ p.1 p.2.1 p.2.2 (Fz z1) = 0 := (Finset.mem_filter.mp hp1).2
    set v := vOf (baseOf p)
    have hv_pt : ∀ A : BiWZ K, C.resMap v (C.biWZToOC A) = evalWZ p.1 p.2.2 A :=
      hvOf (baseOf p) (hPts_P p hp_Pts)
    have hF1C_min0 : PlaneCurveData.polyMinOrdV C.KC v F1C = 0 := by
      apply le_antisymm
      · obtain ⟨k0, hk0⟩ : ∃ k0, (evalWZV_V p.1 p.2.2 (Fz z1)).coeff k0 ≠ 0 := by
          by_contra hall; push Not at hall; exact hp_neV (Polynomial.ext hall)
        rw [← C.map_resMap_biWZToOC_eq_evalWZV_V v p.1 p.2.2 hv_pt, coeff_map, coeff_map] at hk0
        have hnmem : C.biWZToOC ((Fz z1).coeff k0) ∉ v.asIdeal := by
          rw [← C.resMap_ker v, RingHom.mem_ker]; exact hk0
        have hneO : C.biWZToOC ((Fz z1).coeff k0) ≠ 0 := fun h => hnmem (by rw [h]; exact v.asIdeal.zero_mem)
        have hord0 : intOrdV v (C.biWZToOC ((Fz z1).coeff k0)) = 0 := by
          by_contra hpos; exact hnmem ((intOrdV_pos_iff_mem v hneO).mp (Nat.pos_of_ne_zero hpos))
        have hle := PlaneCurveData.polyMinOrdV_le_coeff C.KC v (G := F1C) (k := k0)
          (by rw [coeff_map, PlaneCurveData.biWZToKC, RingHom.comp_apply]
              exact (map_ne_zero_iff _ (IsFractionRing.injective C.OC C.KC)).mpr hneO)
        rw [coeff_map, PlaneCurveData.biWZToKC, RingHom.comp_apply, ordV_coe_eq_intOrdV C.KC v hneO, hord0] at hle
        exact hle
      · rw [PlaneCurveData.le_polyMinOrdV_iff C.KC v hF1C_ne]
        intro k _; rw [coeff_map, PlaneCurveData.biWZToKC, RingHom.comp_apply]; exact ordV_coe_nonneg C.KC v _
    let c_prod : C.KC := (Gs.map fun G => cGOf G v).prod
    have hc_prod_ne : c_prod ≠ 0 := by
      refine List.prod_ne_zero fun h0 => ?_
      rcases List.mem_map.mp h0 with ⟨G, hG, hEq⟩
      exact (hprimSpec G v (hGs_ne G hG)).1 hEq
    let Pv : Polynomial C.OC := (Gs.map fun G => GvOf G v).prod
    have hPv_map_aux : ∀ (L_G : List (Polynomial C.KC)), (∀ H ∈ L_G, H ≠ 0) →
        ((L_G.map fun G => GvOf G v).prod).map (algebraMap C.OC C.KC) =
          Polynomial.C (L_G.map fun G => cGOf G v).prod * L_G.prod := by
      intro L_G hLG
      induction L_G with
      | nil => simp
      | cons G L_G ih =>
        have hG : G ≠ 0 := hLG G (by simp)
        have hLG' : ∀ H ∈ L_G, H ≠ 0 := fun H hH => hLG H (by simp [hH])
        simp only [List.map_cons, List.prod_cons, Polynomial.map_mul, map_mul]
        rw [(hprimSpec G v hG).2.1, ih hLG']; ring
    have hPv_map : Pv.map (algebraMap C.OC C.KC) = Polynomial.C c_prod * Gs.prod :=
      hPv_map_aux Gs hGs_ne
    have hPv_min0_aux : ∀ (L_G : List (Polynomial C.KC)), (∀ H ∈ L_G, H ≠ 0) →
        PlaneCurveData.polyMinOrdV C.KC v (((L_G.map fun G => GvOf G v).prod).map (algebraMap C.OC C.KC)) = 0 := by
      intro L_G hLG
      induction L_G with
      | nil =>
        simp only [List.map_nil, List.prod_nil, Polynomial.map_one]
        have h1 : (1 : Polynomial C.KC) = Polynomial.C (1 : C.KC) := (map_one _).symm
        rw [h1, PlaneCurveData.polyMinOrdV_C C.KC v one_ne_zero, ordV_one]
      | cons G L_G ih =>
        have hG : G ≠ 0 := hLG G (by simp)
        have hLG' : ∀ H ∈ L_G, H ≠ 0 := fun H hH => hLG H (by simp [hH])
        have hsp := hprimSpec G v hG
        have h1ne : (GvOf G v).map (algebraMap C.OC C.KC) ≠ 0 := by
          rw [hsp.2.1]; exact mul_ne_zero (C_ne_zero.mpr hsp.1) hG
        have h2ne : ((L_G.map fun H => GvOf H v).prod).map (algebraMap C.OC C.KC) ≠ 0 := by
          rw [Polynomial.map_list_prod]
          refine List.prod_ne_zero fun h0 => ?_
          rcases List.mem_map.mp h0 with ⟨q, hq, hq0⟩
          rcases List.mem_map.mp hq with ⟨H, hH, rfl⟩
          have hspH := hprimSpec H v (hLG' H hH)
          rw [hspH.2.1] at hq0
          exact mul_ne_zero (C_ne_zero.mpr hspH.1) (hLG' H hH) hq0
        simp only [List.map_cons, List.prod_cons, Polynomial.map_mul]
        rw [PlaneCurveData.polyMinOrdV_mul C.KC v h1ne h2ne, hsp.2.1, hsp.2.2, ih hLG', zero_add]
    have hPv_min0 : PlaneCurveData.polyMinOrdV C.KC v (Pv.map (algebraMap C.OC C.KC)) = 0 :=
      hPv_min0_aux Gs hGs_ne
    let u : C.KC := c_prod / c1
    have hu_ne : u ≠ 0 := div_ne_zero hc_prod_ne hc1_ne
    have hrel : Pv.map (algebraMap C.OC C.KC) = Polynomial.C u * F1C := by
      rw [hPv_map, hF1C_fact, ← mul_assoc, ← map_mul]
      congr 2; simp only [u]; field_simp [hc1_ne]
    have hu_ord0 : ordV C.KC v u = 0 := by
      have h1 := PlaneCurveData.polyMinOrdV_C_mul C.KC v hu_ne hF1C_ne
      rw [← hrel, hPv_min0, hF1C_min0, add_zero] at h1
      exact h1.symm
    obtain ⟨a, b_den, hb_nmem, hab_eq⟩ := PlaneCurveData.exists_frac_denom_not_mem C.KC v (le_of_eq hu_ord0.symm)
    have hOC_eq : Polynomial.C b_den * Pv = Polynomial.C a * (Fz z1).map C.biWZToOC := by
      apply Polynomial.map_injective (algebraMap C.OC C.KC) (IsFractionRing.injective C.OC C.KC)
      rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_mul, Polynomial.map_C,
        Polynomial.map_map, hrel, ← mul_assoc, ← map_mul, hab_eq]
      rfl
    have hev_res := congrArg (fun r : Polynomial C.OC => (r.map (C.resMap v)).eval p.2.1) hOC_eq
    simp only [Polynomial.map_mul, Polynomial.map_C, eval_mul, eval_C] at hev_res
    rw [C.map_resMap_biWZToOC_eq_evalWZV_V v p.1 p.2.2 hv_pt] at hev_res
    have hpz1' : (evalWZV_V p.1 p.2.2 (Fz z1)).eval p.2.1 = 0 := hp_z1
    rw [hpz1', mul_zero] at hev_res
    have hrb_ne : C.resMap v b_den ≠ 0 := fun h0 => hb_nmem ((C.resMap_ker v) ▸ h0)
    have hPv0 : (Pv.map (C.resMap v)).eval p.2.1 = 0 := (mul_eq_zero.mp hev_res).resolve_left hrb_ne
    have hPv_eval : (Pv.map (C.resMap v)).eval p.2.1 =
        (Gs.map fun G => ((GvOf G v).map (C.resMap v)).eval p.2.1).prod := by
      simp only [Pv, Polynomial.map_list_prod, Polynomial.eval_list_prod, List.map_map]
      rfl
    rw [hPv_eval] at hPv0
    rcases List.mem_map.mp (List.prod_eq_zero_iff.mp hPv0) with ⟨G, hG, hG0⟩
    exact ⟨G, hG, hG0⟩
  -- Part 3: Bound each irreducible component `G ∈ Gs` via `sum_common_roots_le_of_coprime`!
  have hPtsG_bound : ∀ G ∈ Gs,
      ((PtsNonVert.filter fun p =>
        ((GvOf G (vOf (baseOf p))).map (C.resMap (vOf (baseOf p)))).eval p.2.1 = 0).card : ℝ) ≤
      ((D_V : ℝ) * (C.curveHeight G : ℝ) + (G.natDegree : ℝ) * ((C.P.natDegree : ℝ) * (b : ℝ))) *
        ((L.card : ℝ) / ((A : ℝ) - (B : ℝ))) := by
    intro G hG
    set PtsG := PtsNonVert.filter fun p =>
      ((GvOf G (vOf (baseOf p))).map (C.resMap (vOf (baseOf p)))).eval p.2.1 = 0
    have hH_nn : (0 : ℝ) ≤ (C.curveHeight G : ℝ) := by exact_mod_cast C.curveHeight_nonneg (hGs_ne G hG)
    by_cases hPtsG_empty : PtsG = ∅
    · rw [hPtsG_empty, Finset.card_empty, Nat.cast_zero]
      exact mul_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hH_nn)
        (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))) hv_nn
    have hPtsG_ne : PtsG.Nonempty := Finset.nonempty_iff_ne_empty.mpr hPtsG_empty
    let BadG := L.filter fun z => G ∣ (Fz z).map C.biWZToKC
    have hBadG_le : BadG.card ≤ B := by
      by_contra hgt
      obtain ⟨p, hp⟩ := hPtsG_ne
      have hp_nv : p ∈ PtsNonVert := (Finset.mem_filter.mp hp).1
      have hp_root : ((GvOf G (vOf (baseOf p))).map (C.resMap (vOf (baseOf p)))).eval p.2.1 = 0 :=
        (Finset.mem_filter.mp hp).2
      have hp_Pts : p ∈ Pts := (Finset.mem_filter.mp (Finset.mem_filter.mp hp_nv).1).1
      have hsp := hprimSpec G (vOf (baseOf p)) (hGs_ne G hG)
      have hp_BadG : ∀ z ∈ BadG, evalWVZ p.1 p.2.1 p.2.2 (Fz z) = 0 := fun z hz =>
        C.evalWVZ_eq_zero_of_dvd_and_prim_root (vOf (baseOf p)) p.1 p.2.1 p.2.2
          (hvOf (baseOf p) (hPts_P p hp_Pts)) hsp.1 hsp.2.1 hsp.2.2 hp_root
          (Fz z) (Finset.mem_filter.mp hz).2
      have hinf := C.infinite_zeros_of_dvd_curve S hS_ndvd G (hGs_deg_pos G hG) (BadG.image Fz)
        (fun F hF => by
          rcases Finset.mem_image.mp hF with ⟨z, hz, rfl⟩
          exact (Finset.mem_filter.mp hz).2)
      obtain ⟨p', hp'_mem, hp'_ne⟩ := (hinf.diff (Set.finite_singleton p)).nonempty
      refine hPts_nonpers p hp_Pts BadG (Finset.filter_subset _ _) (by omega) hp_BadG
        ⟨p', hp'_ne, hp'_mem.2.1, fun z hz => hp'_mem.2.2 (Fz z) (Finset.mem_image_of_mem Fz hz)⟩
    obtain ⟨z2, hz2_mem, hz2_dc⟩ := exists_good_coord_double_count_of_nonempty PtsG hPtsG_ne L BadG A B
      (fun p z => evalWVZ p.1 p.2.1 p.2.2 (Fz z) = 0) hBA hBadG_le
      (fun p hp => hPts_agree p (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1)
    have hz2_L : z2 ∈ L := (Finset.mem_sdiff.mp hz2_mem).1
    have hG_ndvd : ¬ G ∣ (Fz z2).map C.biWZToKC := fun h =>
      (Finset.mem_sdiff.mp hz2_mem).2 (Finset.mem_filter.mpr ⟨hz2_L, h⟩)
    have hF2C_ne : (Fz z2).map C.biWZToKC ≠ 0 := fun h0 => hG_ndvd (by rw [h0]; exact dvd_zero G)
    have hcop : IsCoprime G ((Fz z2).map C.biWZToKC) :=
      (hGs_irr G hG).coprime_iff_not_dvd.mpr hG_ndvd
    let PtsG2 := PtsG.filter fun p => evalWVZ p.1 p.2.1 p.2.2 (Fz z2) = 0
    let BaseG2 : Finset (K × K) := PtsG2.image baseOf
    have hBaseG2_sub : BaseG2 ⊆ BasePts :=
      Finset.image_subset_image fun p hp =>
        (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1
    let VG2 : Finset (IsDedekindDomain.HeightOneSpectrum C.OC) := BaseG2.image vOf
    let rootsOf (v : IsDedekindDomain.HeightOneSpectrum C.OC) : Finset K :=
      (PtsG2.filter fun p => vOf (baseOf p) = v).image fun p => p.2.1
    have hcard_G2_eq : (PtsG2.card : ℤ) = ∑ v ∈ VG2, ((rootsOf v).card : ℤ) := by
      have hfib := Finset.card_eq_sum_card_fiberwise (s := PtsG2) (t := VG2)
        (f := fun p => vOf (baseOf p)) (fun p hp =>
          Finset.mem_image_of_mem vOf (Finset.mem_image_of_mem baseOf hp))
      rw [hfib, Nat.cast_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      congr 1
      symm
      refine Finset.card_image_of_injOn fun p1 hp1 p2 hp2 hEq => ?_
      have hp1' := Finset.mem_filter.mp hp1
      have hp2' := Finset.mem_filter.mp hp2
      have hbase_eq : (p1.1, p1.2.2) = (p2.1, p2.2.2) :=
        hvOf_inj (hBaseG2_sub (Finset.mem_image_of_mem baseOf hp1'.1))
          (hBaseG2_sub (Finset.mem_image_of_mem baseOf hp2'.1)) (hp1'.2.trans hp2'.2.symm)
      exact Prod.ext (Prod.mk.inj hbase_eq).1 (Prod.ext hEq (Prod.mk.inj hbase_eq).2)
    have hsylv := C.sum_common_roots_le_of_coprime G (hGs_ne G hG) (Fz z2) b (hFz_degWVZ z2 hz2_L)
      hF2C_ne hcop VG2 (fun v => cGOf G v) (fun v => GvOf G v)
      (fun v _ => (hprimSpec G v (hGs_ne G hG)).1)
      (fun v _ => (hprimSpec G v (hGs_ne G hG)).2.1)
      (fun v _ => (hprimSpec G v (hGs_ne G hG)).2.2)
      rootsOf (fun v _ a ha => by
        rcases Finset.mem_image.mp ha with ⟨p, hp, rfl⟩
        have hp' := Finset.mem_filter.mp hp
        have hv_eq : vOf (baseOf p) = v := hp'.2
        have hp_G : p ∈ PtsG := (Finset.mem_filter.mp hp'.1).1
        have hp_z2 : evalWVZ p.1 p.2.1 p.2.2 (Fz z2) = 0 := (Finset.mem_filter.mp hp'.1).2
        have hp_root : ((GvOf G (vOf (baseOf p))).map (C.resMap (vOf (baseOf p)))).eval p.2.1 = 0 :=
          (Finset.mem_filter.mp hp_G).2
        have hp_Pts : p ∈ Pts :=
          (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp_G).1).1).1
        rw [← hv_eq]
        refine ⟨hp_root, ?_⟩
        rw [C.map_resMap_biWZToOC_eq_evalWZV_V _ p.1 p.2.2 (hvOf (baseOf p) (hPts_P p hp_Pts))]
        exact hp_z2)
    have hF2C_deg : ((Fz z2).map C.biWZToKC).natDegree ≤ D_V :=
      Polynomial.natDegree_map_le.trans (hFz_degV z2 hz2_L)
    have hPtsG2_le_Z : (PtsG2.card : ℤ) ≤
        (D_V : ℤ) * C.curveHeight G + (G.natDegree : ℤ) * ((C.P.natDegree : ℤ) * (b : ℤ)) := by
      rw [hcard_G2_eq]
      have h1 : (((Fz z2).map C.biWZToKC).natDegree : ℤ) ≤ (D_V : ℤ) := by exact_mod_cast hF2C_deg
      have h2 : 0 ≤ C.curveHeight G := C.curveHeight_nonneg (hGs_ne G hG)
      have h3 := mul_le_mul_of_nonneg_right h1 h2
      linarith
    have hPtsG2_le_R : (PtsG2.card : ℝ) ≤
        (D_V : ℝ) * (C.curveHeight G : ℝ) + (G.natDegree : ℝ) * ((C.P.natDegree : ℝ) * (b : ℝ)) := by
      exact_mod_cast hPtsG2_le_Z
    have hdcR : ((A : ℝ) - (B : ℝ)) * (PtsG.card : ℝ) ≤ (L.card : ℝ) * (PtsG2.card : ℝ) := by
      have h1 : (((A - B) * PtsG.card : ℕ) : ℝ) ≤ ((L.card * PtsG2.card : ℕ) : ℝ) := by exact_mod_cast hz2_dc
      rw [Nat.cast_mul, Nat.cast_sub hBA.le, Nat.cast_mul] at h1; exact h1
    rw [mul_div_assoc', le_div_iff₀ hAB_pos]
    nlinarith
  have hPtsNonVert_le : (PtsNonVert.card : ℝ) ≤
      ((D_V : ℝ) * ((Gs.map C.curveHeight).sum : ℝ) +
        ((Gs.map Polynomial.natDegree).sum : ℝ) * ((C.P.natDegree : ℝ) * (b : ℝ))) *
        ((L.card : ℝ) / ((A : ℝ) - (B : ℝ))) := by
    have hcov_card : ∀ (L_G : List (Polynomial C.KC)),
        (PtsNonVert.filter fun p => ∃ G ∈ L_G,
          ((GvOf G (vOf (baseOf p))).map (C.resMap (vOf (baseOf p)))).eval p.2.1 = 0).card ≤
        (L_G.map fun G => (PtsNonVert.filter fun p =>
          ((GvOf G (vOf (baseOf p))).map (C.resMap (vOf (baseOf p)))).eval p.2.1 = 0).card).sum := by
      intro L_G
      induction L_G with
      | nil => simp
      | cons G L_G ih =>
        simp only [List.mem_cons, exists_eq_or_imp, List.map_cons, List.sum_cons]
        have hsub : (PtsNonVert.filter fun p =>
            ((GvOf G (vOf (baseOf p))).map (C.resMap (vOf (baseOf p)))).eval p.2.1 = 0 ∨
            ∃ G' ∈ L_G, ((GvOf G' (vOf (baseOf p))).map (C.resMap (vOf (baseOf p)))).eval p.2.1 = 0) ⊆
            (PtsNonVert.filter fun p =>
              ((GvOf G (vOf (baseOf p))).map (C.resMap (vOf (baseOf p)))).eval p.2.1 = 0) ∪
            (PtsNonVert.filter fun p =>
              ∃ G' ∈ L_G, ((GvOf G' (vOf (baseOf p))).map (C.resMap (vOf (baseOf p)))).eval p.2.1 = 0) := by
          intro p hp; rw [Finset.mem_filter] at hp
          rcases hp.2 with h1 | h2
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp.1, h1⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp.1, h2⟩)
        exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left ih _))
    have hNV_eq : PtsNonVert = PtsNonVert.filter fun p => ∃ G ∈ Gs,
        ((GvOf G (vOf (baseOf p))).map (C.resMap (vOf (baseOf p)))).eval p.2.1 = 0 := by
      refine Finset.ext fun p => ?_
      conv_rhs => rw [Finset.mem_filter]
      exact ⟨fun h => ⟨h, hNonVert_cover p h⟩, fun h => h.1⟩
    have hcard_nat : PtsNonVert.card ≤
        (Gs.map fun G => (PtsNonVert.filter fun p =>
          ((GvOf G (vOf (baseOf p))).map (C.resMap (vOf (baseOf p)))).eval p.2.1 = 0).card).sum := by
      conv_lhs => rw [hNV_eq]
      exact hcov_card Gs
    have hsumR_aux : ∀ (L_G : List (Polynomial C.KC)),
        (∀ G ∈ L_G, ((PtsNonVert.filter fun p =>
          ((GvOf G (vOf (baseOf p))).map (C.resMap (vOf (baseOf p)))).eval p.2.1 = 0).card : ℝ) ≤
          ((D_V : ℝ) * (C.curveHeight G : ℝ) + (G.natDegree : ℝ) * ((C.P.natDegree : ℝ) * (b : ℝ))) *
            ((L.card : ℝ) / ((A : ℝ) - (B : ℝ)))) →
        ((L_G.map fun G => (PtsNonVert.filter fun p =>
          ((GvOf G (vOf (baseOf p))).map (C.resMap (vOf (baseOf p)))).eval p.2.1 = 0).card).sum : ℝ) ≤
          ((D_V : ℝ) * ((L_G.map C.curveHeight).sum : ℝ) +
            ((L_G.map Polynomial.natDegree).sum : ℝ) * ((C.P.natDegree : ℝ) * (b : ℝ))) *
            ((L.card : ℝ) / ((A : ℝ) - (B : ℝ))) := by
      intro L_G hfb
      induction L_G with
      | nil => simp
      | cons G L_G ih =>
        simp only [List.map_cons, List.sum_cons, Nat.cast_add, Int.cast_add]
        have h1 := hfb G (List.mem_cons_self ..)
        have h2 := ih fun G' hG' => hfb G' (List.mem_cons_of_mem G hG')
        linarith
    exact le_trans (by exact_mod_cast hcard_nat) (hsumR_aux Gs hPtsG_bound)
  have hPts1_split : Pts1.card = PtsVert.card + PtsNonVert.card :=
    (Finset.card_filter_add_card_filter_not (s := Pts1) (p := fun p => evalWZV_V p.1 p.2.2 (Fz z1) = 0)).symm
  have hbudget_R :
      ((∑ᶠ v : IsDedekindDomain.HeightOneSpectrum C.OC, PlaneCurveData.polyMinOrdV C.KC v F1C : ℤ) : ℝ) +
        ((Gs.map C.curveHeight).sum : ℝ) ≤ (C.P.natDegree : ℝ) * (b : ℝ) := by
    exact_mod_cast hheight_budget
  have hdeg_R : ((Gs.map Polynomial.natDegree).sum : ℝ) ≤ (D_V : ℝ) := by exact_mod_cast hGs_deg_sum
  have hPts1_le : (Pts1.card : ℝ) ≤
      2 * (D_V : ℝ) * (C.P.natDegree : ℝ) * (b : ℝ) * ((L.card : ℝ) / ((A : ℝ) - (B : ℝ))) := by
    have hcast : (Pts1.card : ℝ) = (PtsVert.card : ℝ) + (PtsNonVert.card : ℝ) := by exact_mod_cast hPts1_split
    rw [hcast]
    have h1 : (PtsVert.card : ℝ) + (PtsNonVert.card : ℝ) ≤
        ((D_V : ℝ) * (((∑ᶠ v : IsDedekindDomain.HeightOneSpectrum C.OC, PlaneCurveData.polyMinOrdV C.KC v F1C : ℤ) : ℝ) +
            ((Gs.map C.curveHeight).sum : ℝ)) +
          ((Gs.map Polynomial.natDegree).sum : ℝ) * ((C.P.natDegree : ℝ) * (b : ℝ))) *
          ((L.card : ℝ) / ((A : ℝ) - (B : ℝ))) := by linarith [hPtsVert_le, hPtsNonVert_le]
    have h2 : (D_V : ℝ) * (((∑ᶠ v : IsDedekindDomain.HeightOneSpectrum C.OC, PlaneCurveData.polyMinOrdV C.KC v F1C : ℤ) : ℝ) +
            ((Gs.map C.curveHeight).sum : ℝ)) +
          ((Gs.map Polynomial.natDegree).sum : ℝ) * ((C.P.natDegree : ℝ) * (b : ℝ)) ≤
        2 * (D_V : ℝ) * (C.P.natDegree : ℝ) * (b : ℝ) := by
      have ha : (D_V : ℝ) * (((∑ᶠ v : IsDedekindDomain.HeightOneSpectrum C.OC, PlaneCurveData.polyMinOrdV C.KC v F1C : ℤ) : ℝ) +
          ((Gs.map C.curveHeight).sum : ℝ)) ≤ (D_V : ℝ) * ((C.P.natDegree : ℝ) * (b : ℝ)) :=
        mul_le_mul_of_nonneg_left hbudget_R (Nat.cast_nonneg D_V)
      have hb : ((Gs.map Polynomial.natDegree).sum : ℝ) * ((C.P.natDegree : ℝ) * (b : ℝ)) ≤
          (D_V : ℝ) * ((C.P.natDegree : ℝ) * (b : ℝ)) :=
        mul_le_mul_of_nonneg_right hdeg_R (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      linarith
    exact h1.trans (mul_le_mul_of_nonneg_right h2 hv_nn)
  have hdc1R : ((A : ℝ) - (B : ℝ)) * (Pts.card : ℝ) ≤ (L.card : ℝ) * (Pts1.card : ℝ) := by
    have h1 : (((A - B) * Pts.card : ℕ) : ℝ) ≤ ((L.card * Pts1.card : ℕ) : ℝ) := by exact_mod_cast hz1_dc
    rw [Nat.cast_mul, Nat.cast_sub hBA.le, Nat.cast_mul] at h1; exact h1
  have hdiv1 : (Pts.card : ℝ) ≤ ((L.card : ℝ) / ((A : ℝ) - (B : ℝ))) * (Pts1.card : ℝ) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hAB_pos]; linarith
  calc (Pts.card : ℝ) ≤ ((L.card : ℝ) / ((A : ℝ) - (B : ℝ))) * (Pts1.card : ℝ) := hdiv1
    _ ≤ ((L.card : ℝ) / ((A : ℝ) - (B : ℝ))) *
          (2 * (D_V : ℝ) * (C.P.natDegree : ℝ) * (b : ℝ) * ((L.card : ℝ) / ((A : ℝ) - (B : ℝ)))) :=
        mul_le_mul_of_nonneg_left hPts1_le hv_nn
    _ = 2 * (D_V : ℝ) * (C.P.natDegree : ℝ) * (b : ℝ) * ((L.card : ℝ) / ((A : ℝ) - (B : ℝ))) ^ 2 := by ring

end CurveCounting

-- ============================================================================
-- Section 4: Lemma 4.7 — Bounding nonpersistent, non-excluded pairs `|N|`
-- ============================================================================

section NonPersistentBound

variable {F : Type*} [Field F]

/-- Per-factor bound for Lemma 4.7: for a single reduced factor `fac = (e, R)` with `h := affDegYZ R ≥ 1`,
the number of nonpersistent exceptional pairs `(α, β)` with a witness `P` vanishing on `R` and not on `R_Z`
is at most `4 * d^2 * e^2 * h^3 * (n / (A - B))^2`. -/
lemma card_nonpersistent_of_factor [Fintype F] [DecidableEq F]
    (L : Finset F) (d A B : ℕ) (f g : F → F)
    (hd : 1 ≤ d) (hdB : d ≤ B) (hBA : B < A)
    (fac : AffineReducedFactor F) :
    let h := affDegYZ fac.R
    ((by classical exact (Finset.univ.filter fun c : F × F =>
        ∃ P : Polynomial F,
          IsExceptionalTriple L d A f g c.1 c.2 P ∧
          ¬ IsPersistentTriple L d B f g c.1 c.2 P ∧
          evalYZLine (frobRoot fac.he c.1) (frobRoot fac.he c.2) (P.comp (X ^ fac.e)) fac.R = 0 ∧
          evalYZLine (frobRoot fac.he c.1) (frobRoot fac.he c.2) (P.comp (X ^ fac.e)) fac.R.derivative ≠ 0).card : ℕ) : ℝ) ≤
      4 * (d : ℝ) ^ 2 * (fac.e : ℝ) ^ 2 * (h : ℝ) ^ 3 *
        ((L.card : ℝ) / ((A : ℝ) - (B : ℝ))) ^ 2 := by
  classical
  intro h
  have hh1 : 1 ≤ h := fac.hR_degZ.trans (natDegree_le_affDegYZ fac.R)
  have he1 : 1 ≤ fac.e := fac.he.pos
  have hAB_pos : (0 : ℝ) < (A : ℝ) - (B : ℝ) := by
    have : (B : ℝ) < (A : ℝ) := by exact_mod_cast hBA
    linarith
  set T := Finset.univ.filter fun c : F × F =>
    ∃ P : Polynomial F,
      IsExceptionalTriple L d A f g c.1 c.2 P ∧
      ¬ IsPersistentTriple L d B f g c.1 c.2 P ∧
      evalYZLine (frobRoot fac.he c.1) (frobRoot fac.he c.2) (P.comp (X ^ fac.e)) fac.R = 0 ∧
      evalYZLine (frobRoot fac.he c.1) (frobRoot fac.he c.2) (P.comp (X ^ fac.e)) fac.R.derivative ≠ 0
  by_cases hT_empty : T = ∅
  · change (T.card : ℝ) ≤ _
    rw [hT_empty, Finset.card_empty, Nat.cast_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
      (sq_nonneg _)) (pow_nonneg (Nat.cast_nonneg _) 3)) (sq_nonneg _)
  have hchooseP : ∀ c : F × F, ∃ P : Polynomial F,
      c ∈ T →
        IsExceptionalTriple L d A f g c.1 c.2 P ∧
        ¬ IsPersistentTriple L d B f g c.1 c.2 P ∧
        evalYZLine (frobRoot fac.he c.1) (frobRoot fac.he c.2) (P.comp (X ^ fac.e)) fac.R = 0 ∧
        evalYZLine (frobRoot fac.he c.1) (frobRoot fac.he c.2) (P.comp (X ^ fac.e)) fac.R.derivative ≠ 0 := by
    intro c
    by_cases hc : c ∈ T
    · rcases (Finset.mem_filter.mp hc).2 with ⟨P, hP⟩
      exact ⟨P, fun _ => hP⟩
    · exact ⟨0, fun h => absurd h hc⟩
  choose POf hPOf using hchooseP
  let ptOf (c : F × F) : AlgRF F × AlgRF F × AlgRF F :=
    (embF F (frobRoot fac.he c.1) + embF F (frobRoot fac.he c.2) * T0 F,
     embF F (frobRoot fac.he c.2),
     (POf c).eval₂ (embF F) ((T0 F) ^ fac.e))
  have hpt_rec : ∀ c ∈ T,
      evalWZ (ptOf c).1 (ptOf c).2.2 (R0_K fac.R) = 0 ∧
      evalWZ (ptOf c).1 (ptOf c).2.2 (S_K fac.R) ≠ 0 ∧
      reconstructTriple fac.R h fac.e d (ptOf c).1 (ptOf c).2.1 (ptOf c).2.2 =
        (embF F c.1, embF F c.2, (POf c).map (embF F)) := by
    intro c hc
    have hsp := hPOf c hc
    exact reconstructTriple_of_F_triple fac.R h fac.e d fac.he le_rfl c.1 c.2 (POf c) hsp.1.1 hsp.2.2.1 hsp.2.2.2
  have hpt_inj : Set.InjOn ptOf (T : Set (F × F)) := by
    intro c1 hc1 c2 hc2 hEq
    have h1 := (hpt_rec c1 hc1).2.2
    have h2 := (hpt_rec c2 hc2).2.2
    rw [hEq] at h1
    have htr := h1.symm.trans h2
    exact Prod.ext (embF_injective F (congrArg Prod.fst htr))
      (embF_injective F (congrArg (fun x => x.2.1) htr))
  let Pts : Finset (AlgRF F × AlgRF F × AlgRF F) := T.image ptOf
  have hT_eq_Pts : T.card = Pts.card := (Finset.card_image_of_injOn hpt_inj).symm
  let Fz (z : F) : TriWZV (AlgRF F) := pullbackPoly fac.R h fac.e d f g z
  have hPts_R0 : ∀ p ∈ Pts, evalWZ p.1 p.2.2 (R0_K fac.R) = 0 := by
    intro p hp; rcases Finset.mem_image.mp hp with ⟨c, hc, rfl⟩; exact (hpt_rec c hc).1
  have hPts_S : ∀ p ∈ Pts, evalWZ p.1 p.2.2 (S_K fac.R) ≠ 0 := by
    intro p hp; rcases Finset.mem_image.mp hp with ⟨c, hc, rfl⟩; exact (hpt_rec c hc).2.1
  have hPts_agree : ∀ p ∈ Pts, A ≤ (L.filter fun z => evalWVZ p.1 p.2.1 p.2.2 (Fz z) = 0).card := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨c, hc, rfl⟩
    have hsp := hPOf c hc
    have hrec := hpt_rec c hc
    refine hsp.1.2.1.trans (Finset.card_le_card fun z hz => ?_)
    rw [Finset.mem_filter] at hz ⊢
    refine ⟨hz.1, ?_⟩
    rw [evalWVZ_pullbackPoly_eq_zero_iff fac.R h fac.e d he1 hd f g z _ _ _ hrec.2.1, hrec.2.2]
    have h1 := congrArg (embF F) hz.2
    simpa [map_add, map_mul, Polynomial.eval_map, Polynomial.eval₂_hom] using h1
  have hPts_nonpers : ∀ p ∈ Pts, ∀ I0 : Finset F, I0 ⊆ L → B < I0.card →
      (∀ z ∈ I0, evalWVZ p.1 p.2.1 p.2.2 (Fz z) = 0) →
      ¬ ∃ p' : AlgRF F × AlgRF F × AlgRF F, p' ≠ p ∧ evalWZ p'.1 p'.2.2 (S_K fac.R) ≠ 0 ∧
        ∀ z ∈ I0, evalWVZ p'.1 p'.2.1 p'.2.2 (Fz z) = 0 := by
    intro p hp I0 hI0 hBI0 hp_I0 ⟨p', hp'_ne, hp'_S, hp'_I0⟩
    rcases Finset.mem_image.mp hp with ⟨c, hc, rfl⟩
    have hsp := hPOf c hc
    have hrec := hpt_rec c hc
    apply hsp.2.1
    let tr' := reconstructTriple fac.R h fac.e d p'.1 p'.2.1 p'.2.2
    have htr'_ne : tr'.1 ≠ embF F c.1 ∨ tr'.2.1 ≠ embF F c.2 ∨ tr'.2.2 ≠ (POf c).map (embF F) := by
      by_contra hall
      push Not at hall
      have hEq : reconstructTriple fac.R h fac.e d p'.1 p'.2.1 p'.2.2 =
          reconstructTriple fac.R h fac.e d (ptOf c).1 (ptOf c).2.1 (ptOf c).2.2 := by
        rw [hrec.2.2]
        exact Prod.ext hall.1 (Prod.ext hall.2.1 hall.2.2)
      exact hp'_ne (reconstructTriple_injective fac.R h fac.e d fac.he hEq)
    refine isPersistentTriple_of_second_K_solution (embF F) L I0 d B f g hI0 hdB hBI0
      c.1 c.2 (POf c) hsp.1.1 (fun z hz => ?_) tr'.1 tr'.2.1 tr'.2.2
      (reconstructTriple_natDegree_le fac.R h fac.e d p'.1 p'.2.1 p'.2.2) htr'_ne (fun z hz => ?_)
    · have h0 := (evalWVZ_pullbackPoly_eq_zero_iff fac.R h fac.e d he1 hd f g z _ _ _ hrec.2.1).mp (hp_I0 z hz)
      rw [hrec.2.2] at h0
      apply embF_injective F
      simpa [map_add, map_mul, Polynomial.eval_map, Polynomial.eval₂_hom] using h0
    · exact (evalWVZ_pullbackPoly_eq_zero_iff fac.R h fac.e d he1 hd f g z _ _ _ hp'_S).mp (hp'_I0 z hz)
  have hR0_ne : R0_K fac.R ≠ 0 := by
    intro h0
    obtain ⟨c0, hc0⟩ := Finset.nonempty_iff_ne_empty.mpr hT_empty
    have hS0 : S_K fac.R = 0 := by rw [S_K, h0, derivative_zero]
    exact (hpt_rec c0 hc0).2.1 (by rw [hS0, map_zero])
  let allFactors : List (BiWZ (AlgRF F)) := (UniqueFactorizationMonoid.factors (R0_K fac.R)).toList
  have hall_irr : ∀ P ∈ allFactors, Irreducible P := fun P hP =>
    UniqueFactorizationMonoid.irreducible_of_factor P (Multiset.mem_toList.mp hP)
  have hall_ne : ∀ P ∈ allFactors, P ≠ 0 := fun P hP => (hall_irr P hP).ne_zero
  obtain ⟨uR, huR⟩ := UniqueFactorizationMonoid.factors_prod hR0_ne
  have hR0_fact : R0_K fac.R = (uR : BiWZ (AlgRF F)) * allFactors.prod := by
    rw [← huR, Multiset.prod_toList, mul_comm]
  have hall_deg_sum : (allFactors.map degWZ).sum ≤ h := by
    have huR_deg : degWZ (uR : BiWZ (AlgRF F)) = 0 := by
      rcases Polynomial.isUnit_iff.mp uR.isUnit with ⟨g, hgU, hgu⟩
      rcases Polynomial.isUnit_iff.mp hgU with ⟨c, _, rfl⟩
      rw [← hgu, degWZ_C, natDegree_C]
    have hprod_ne : allFactors.prod ≠ 0 := List.prod_ne_zero (fun h0 => hall_ne 0 h0 rfl)
    have h1 := degWZ_mul uR.ne_zero hprod_ne
    rw [← hR0_fact, huR_deg, zero_add, degWZ_list_prod allFactors hall_ne] at h1
    rw [← h1]; exact degWZ_R0_K_le fac.R h le_rfl
  let goodFactors : List (BiWZ (AlgRF F)) := allFactors.filter fun P => ¬ P ∣ S_K fac.R
  have hgood_deg_sum : (goodFactors.map degWZ).sum ≤ h := by
    have hsub : ∀ (L_P : List (BiWZ (AlgRF F))),
        ((L_P.filter fun P => ¬ P ∣ S_K fac.R).map degWZ).sum ≤ (L_P.map degWZ).sum := by
      intro L_P
      induction L_P with
      | nil => simp
      | cons P Ps ih =>
        rw [List.filter_cons]
        split_ifs <;> simp only [List.map_cons, List.sum_cons] <;> omega
    exact (hsub allFactors).trans hall_deg_sum
  have hPts_cover : ∀ p ∈ Pts, ∃ P ∈ goodFactors, evalWZ p.1 p.2.2 P = 0 := by
    intro p hp
    have hR0p := hPts_R0 p hp
    rw [hR0_fact, map_mul] at hR0p
    have huR_ev : evalWZ p.1 p.2.2 (uR : BiWZ (AlgRF F)) ≠ 0 := by
      rcases Polynomial.isUnit_iff.mp uR.isUnit with ⟨g, hgU, hgu⟩
      rcases Polynomial.isUnit_iff.mp hgU with ⟨c, hcU, rfl⟩
      rw [← hgu, evalWZ_C, eval_C]; exact isUnit_iff_ne_zero.mp hcU
    have hprod0 : evalWZ p.1 p.2.2 allFactors.prod = 0 := (mul_eq_zero.mp hR0p).resolve_left huR_ev
    rw [map_list_prod] at hprod0
    rcases List.mem_map.mp (List.prod_eq_zero_iff.mp hprod0) with ⟨P, hP, hP0⟩
    have hP_ndvd : ¬ P ∣ S_K fac.R := by
      rintro ⟨Q, hQ⟩
      exact hPts_S p hp (by rw [hQ, map_mul, hP0, zero_mul])
    exact ⟨P, List.mem_filter.mpr ⟨hP, by simpa using hP_ndvd⟩, hP0⟩
  -- Bound each factor `P ∈ goodFactors` by `4 * d^2 * e^2 * degWZ P * h^2 * v_ratio^2`!
  have hfactor_bound : ∀ P ∈ goodFactors,
      ((Pts.filter fun p => evalWZ p.1 p.2.2 P = 0).card : ℝ) ≤
        4 * (d : ℝ) ^ 2 * (fac.e : ℝ) ^ 2 * (degWZ P : ℝ) * (h : ℝ) ^ 2 *
          ((L.card : ℝ) / ((A : ℝ) - (B : ℝ))) ^ 2 := by
    intro P hP
    have hP_mem := List.mem_filter.mp hP
    have hP_irr : Irreducible P := hall_irr P hP_mem.1
    have hP_ndvd_S : ¬ P ∣ S_K fac.R := by simpa using hP_mem.2
    set PtsP := Pts.filter fun p => evalWZ p.1 p.2.2 P = 0
    have hP_deg_pos : 1 ≤ degWZ P := by
      by_contra h0
      have hd0 : degWZ P = 0 := by omega
      have hZ0 : P.natDegree = 0 := by
        have := (degWZ_le_iff P 0).mp hd0.le P.natDegree (leadingCoeff_ne_zero.mpr hP_irr.ne_zero); omega
      have hW0 : (P.coeff 0).natDegree = 0 := by
        by_cases hC0 : P.coeff 0 = 0
        · simp [hC0]
        · have := (degWZ_le_iff P 0).mp hd0.le 0 hC0; omega
      have hP_const : P = Polynomial.C (Polynomial.C ((P.coeff 0).coeff 0)) := by
        have hz := eq_C_of_natDegree_eq_zero hZ0
        have hw := eq_C_of_natDegree_eq_zero hW0
        conv_lhs => rw [hz, hw]
      have hc0 : (P.coeff 0).coeff 0 ≠ 0 := fun h0' =>
        hP_irr.ne_zero (by rw [hP_const, h0', map_zero, map_zero])
      exact hP_irr.not_isUnit (by rw [hP_const]; exact ((isUnit_iff_ne_zero.mpr hc0).map Polynomial.C).map Polynomial.C)
    by_cases hP_degZ0 : P.natDegree = 0
    · -- Case A: vertical line `W = w0`!
      let gW : Polynomial (AlgRF F) := P.coeff 0
      have hP_eq : P = Polynomial.C gW := eq_C_of_natDegree_eq_zero hP_degZ0
      have hgW_ne : gW ≠ 0 := fun h0' => hP_irr.ne_zero (by rw [hP_eq, h0', map_zero])
      have hgW_deg : 1 ≤ gW.natDegree := by rwa [hP_eq, degWZ_C] at hP_deg_pos
      have hgW_deg_ne0 : gW.degree ≠ 0 := by
        rw [Polynomial.degree_eq_natDegree hgW_ne]; exact_mod_cast (by omega : gW.natDegree ≠ 0)
      obtain ⟨w0, hw0⟩ := IsAlgClosed.exists_root gW hgW_deg_ne0
      have hgW_irr : Irreducible gW := by
        refine ⟨fun hu => hP_irr.not_isUnit (by rw [hP_eq]; exact hu.map Polynomial.C), fun a b hab => ?_⟩
        rcases hP_irr.isUnit_or_isUnit (show P = Polynomial.C a * Polynomial.C b by rw [hP_eq, hab, map_mul]) with h1 | h2
        · exact Or.inl (Polynomial.isUnit_C.mp h1)
        · exact Or.inr (Polynomial.isUnit_C.mp h2)
      have hPtsP_w0 : ∀ p ∈ PtsP, p.1 = w0 := by
        intro p hp
        have hp_P : gW.eval p.1 = 0 := by
          have := (Finset.mem_filter.mp hp).2
          rwa [hP_eq, evalWZ_C] at this
        rcases Polynomial.dvd_iff_isRoot.mpr hw0 with ⟨u, hu⟩
        rcases hgW_irr.isUnit_or_isUnit hu with h1 | h2
        · exact absurd h1 (Polynomial.irreducible_X_sub_C w0).not_isUnit
        · rcases Polynomial.isUnit_iff.mp h2 with ⟨c, hcU, rfl⟩
          rw [hu, eval_mul, eval_sub, eval_X, eval_C, eval_C] at hp_P
          exact sub_eq_zero.mp ((mul_eq_zero.mp hp_P).resolve_right (isUnit_iff_ne_zero.mp hcU))
      have hA := card_nonpersistent_on_vertical_line L A B (2 * fac.e * d * h) hBA (S_K fac.R) Fz
        (fun z _ => degWVZ_pullbackPoly_le fac.R h fac.e d hh1 he1 hd le_rfl f g z)
        w0 PtsP hPtsP_w0 (fun p hp => hPts_S p (Finset.mem_filter.mp hp).1)
        (fun p hp => hPts_agree p (Finset.mem_filter.mp hp).1)
        (fun p hp => hPts_nonpers p (Finset.mem_filter.mp hp).1)
      have h1 : ((2 * fac.e * d * h : ℕ) : ℝ) ^ 2 ≤
          4 * (d : ℝ) ^ 2 * (fac.e : ℝ) ^ 2 * (degWZ P : ℝ) * (h : ℝ) ^ 2 := by
        have hdegP_ge1 : (1 : ℝ) ≤ (degWZ P : ℝ) := by exact_mod_cast hP_deg_pos
        have hrew : ((2 * fac.e * d * h : ℕ) : ℝ) ^ 2 =
            4 * (d : ℝ) ^ 2 * (fac.e : ℝ) ^ 2 * 1 * (h : ℝ) ^ 2 := by push_cast; ring
        rw [hrew]
        have hnn : 0 ≤ 4 * (d : ℝ) ^ 2 * (fac.e : ℝ) ^ 2 * (h : ℝ) ^ 2 := by positivity
        nlinarith
      exact hA.trans (mul_le_mul_of_nonneg_right h1 (sq_nonneg _))
    · -- Case B: `1 ≤ P.natDegree`!
      have hP_deriv : P.derivative ≠ 0 := by
        intro hd0
        have hP_dvd_R0 : P ∣ R0_K fac.R := by
          rw [hR0_fact]; exact dvd_mul_of_dvd_right (List.dvd_prod hP_mem.1) _
        rcases hP_dvd_R0 with ⟨Q, hQ⟩
        exact hP_ndvd_S ⟨Q.derivative, by rw [S_K, hQ, derivative_mul, hd0, zero_mul, zero_add]⟩
      obtain ⟨lam, c0, Cdata, _, hC_eq, hC_deg⟩ :=
        exists_good_shear P hP_irr (by omega) hP_deriv
      let shPt (p : AlgRF F × AlgRF F × AlgRF F) : AlgRF F × AlgRF F × AlgRF F :=
        (p.1 + lam * p.2.2, p.2.1, p.2.2)
      have hshPt_inj : Function.Injective shPt := by
        rintro ⟨w1, v1, z1⟩ ⟨w2, v2, z2⟩ hEq
        have hz : z1 = z2 := congrArg (fun x => x.2.2) hEq
        have hv : v1 = v2 := congrArg (fun x => x.2.1) hEq
        have hw : w1 + lam * z1 = w2 + lam * z2 := congrArg Prod.fst hEq
        rw [hz] at hw
        exact Prod.ext (add_right_cancel hw) (Prod.ext hv hz)
      let PtsSh := PtsP.image shPt
      let Ssh : BiWZ (AlgRF F) := shearBiWZ lam (S_K fac.R)
      let FzSh (z : F) : TriWZV (AlgRF F) := shearTri lam (Fz z)
      have hSsh_ndvd : ¬ Cdata.P ∣ Ssh := by
        rintro ⟨Q, hQ⟩
        apply hP_ndvd_S
        have h1 : shearBiWZ lam P ∣ Ssh := ⟨Polynomial.C (Polynomial.C c0) * Q, by rw [hQ, hC_eq]; ring⟩
        rcases h1 with ⟨Q', hQ'⟩
        refine ⟨(shearBiWZ lam).symm Q', ?_⟩
        have h2 := congrArg (shearBiWZ lam).symm hQ'
        simpa [Ssh, map_mul] using h2
      have hB := card_nonpersistent_on_plane_curve Cdata Ssh hSsh_ndvd L A B (fac.e * d)
        (2 * fac.e * d * h) hBA FzSh
        (fun z _ => by rw [natDegree_shearTri]; exact natDegree_pullbackPoly_le fac.R h fac.e d hh1 he1 hd le_rfl f g z)
        (fun z _ => (degWVZ_shearTri_le lam _).trans (degWVZ_pullbackPoly_le fac.R h fac.e d hh1 he1 hd le_rfl f g z))
        PtsSh
        (fun q hq => by
          rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
          rw [hC_eq, map_mul, evalWZ_C, eval_C, evalWZ_shearBiWZ, (Finset.mem_filter.mp hp).2, mul_zero])
        (fun q hq => by
          rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
          rw [evalWZ_shearBiWZ]; exact hPts_S p (Finset.mem_filter.mp hp).1)
        (fun q hq => by
          rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
          have heq : (L.filter fun z => evalWVZ (shPt p).1 (shPt p).2.1 (shPt p).2.2 (FzSh z) = 0) =
              L.filter fun z => evalWVZ p.1 p.2.1 p.2.2 (Fz z) = 0 := by
            ext z; simp only [Finset.mem_filter, shPt, FzSh, evalWVZ_shearTri]
          rw [heq]; exact hPts_agree p (Finset.mem_filter.mp hp).1)
        (fun q hq I0 hI0 hBI0 hq_I0 ⟨q', hq'_ne, hq'_S, hq'_I0⟩ => by
          rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
          let p' : AlgRF F × AlgRF F × AlgRF F := (q'.1 - lam * q'.2.2, q'.2.1, q'.2.2)
          have hsh_p' : shPt p' = q' := by simp only [shPt, p', sub_add_cancel]
          have hp'_ne : p' ≠ p := fun h0' => hq'_ne (by rw [← hsh_p', h0'])
          refine hPts_nonpers p (Finset.mem_filter.mp hp).1 I0 hI0 hBI0 (fun z hz => ?_)
            ⟨p', hp'_ne, ?_, fun z hz => ?_⟩
          · have := hq_I0 z hz; rwa [evalWVZ_shearTri] at this
          · rw [← hsh_p'] at hq'_S; rwa [evalWZ_shearBiWZ] at hq'_S
          · have := hq'_I0 z hz; rw [← hsh_p'] at this; rwa [evalWVZ_shearTri] at this)
      rw [Finset.card_image_of_injective PtsP hshPt_inj, hC_deg] at hB
      have hh_ge1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh1
      have hcast : (2 : ℝ) * ((fac.e * d : ℕ) : ℝ) * (degWZ P : ℝ) * ((2 * fac.e * d * h : ℕ) : ℝ) ≤
          4 * (d : ℝ) ^ 2 * (fac.e : ℝ) ^ 2 * (degWZ P : ℝ) * (h : ℝ) ^ 2 := by
        have hrew : (2 : ℝ) * ((fac.e * d : ℕ) : ℝ) * (degWZ P : ℝ) * ((2 * fac.e * d * h : ℕ) : ℝ) =
            4 * (d : ℝ) ^ 2 * (fac.e : ℝ) ^ 2 * (degWZ P : ℝ) * (h : ℝ) := by push_cast; ring
        rw [hrew, sq]
        have hnn : 0 ≤ 4 * (d : ℝ) ^ 2 * (fac.e : ℝ) ^ 2 * (degWZ P : ℝ) * (h : ℝ) := by positivity
        nlinarith
      exact hB.trans (mul_le_mul_of_nonneg_right hcast (sq_nonneg _))
  -- Sum over `goodFactors` (`∑ degWZ P ≤ h`)!
  have hcov_card : ∀ (L_P : List (BiWZ (AlgRF F))),
      (Pts.filter fun p => ∃ P ∈ L_P, evalWZ p.1 p.2.2 P = 0).card ≤
      (L_P.map fun P => (Pts.filter fun p => evalWZ p.1 p.2.2 P = 0).card).sum := by
    intro L_P
    induction L_P with
    | nil => simp
    | cons P Ps ih =>
      simp only [List.mem_cons, exists_eq_or_imp, List.map_cons, List.sum_cons]
      have hsub : (Pts.filter fun p => evalWZ p.1 p.2.2 P = 0 ∨ ∃ P' ∈ Ps, evalWZ p.1 p.2.2 P' = 0) ⊆
          (Pts.filter fun p => evalWZ p.1 p.2.2 P = 0) ∪
          (Pts.filter fun p => ∃ P' ∈ Ps, evalWZ p.1 p.2.2 P' = 0) := by
        intro p hp; rw [Finset.mem_filter] at hp
        rcases hp.2 with h1 | h2
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp.1, h1⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp.1, h2⟩)
      exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left ih _))
  have hPts_eq : Pts = Pts.filter fun p => ∃ P ∈ goodFactors, evalWZ p.1 p.2.2 P = 0 := by
    ext p; rw [Finset.mem_filter]; exact ⟨fun hp => ⟨hp, hPts_cover p hp⟩, fun hp => hp.1⟩
  have hcard_nat : Pts.card ≤ (goodFactors.map fun P => (Pts.filter fun p => evalWZ p.1 p.2.2 P = 0).card).sum := by
    conv_lhs => rw [hPts_eq]
    exact hcov_card goodFactors
  have hsumR_aux : ∀ (L_P : List (BiWZ (AlgRF F))),
      (∀ P ∈ L_P, ((Pts.filter fun p => evalWZ p.1 p.2.2 P = 0).card : ℝ) ≤
        4 * (d : ℝ) ^ 2 * (fac.e : ℝ) ^ 2 * (degWZ P : ℝ) * (h : ℝ) ^ 2 *
          ((L.card : ℝ) / ((A : ℝ) - (B : ℝ))) ^ 2) →
      ((L_P.map fun P => (Pts.filter fun p => evalWZ p.1 p.2.2 P = 0).card).sum : ℝ) ≤
        4 * (d : ℝ) ^ 2 * (fac.e : ℝ) ^ 2 * ((L_P.map degWZ).sum : ℝ) * (h : ℝ) ^ 2 *
          ((L.card : ℝ) / ((A : ℝ) - (B : ℝ))) ^ 2 := by
    intro L_P hfb
    induction L_P with
    | nil => simp
    | cons P Ps ih =>
      simp only [List.map_cons, List.sum_cons, Nat.cast_add]
      have h1 := hfb P (List.mem_cons_self ..)
      have h2 := ih fun P' hP' => hfb P' (List.mem_cons_of_mem P hP')
      linarith
  have hsumR := hsumR_aux goodFactors hfactor_bound
  have hdegR : ((goodFactors.map degWZ).sum : ℝ) ≤ (h : ℝ) := by exact_mod_cast hgood_deg_sum
  change (T.card : ℝ) ≤ _
  rw [hT_eq_Pts]
  have h1 : (Pts.card : ℝ) ≤
      4 * (d : ℝ) ^ 2 * (fac.e : ℝ) ^ 2 * ((goodFactors.map degWZ).sum : ℝ) * (h : ℝ) ^ 2 *
        ((L.card : ℝ) / ((A : ℝ) - (B : ℝ))) ^ 2 := le_trans (by exact_mod_cast hcard_nat) hsumR
  have h2 : 4 * (d : ℝ) ^ 2 * (fac.e : ℝ) ^ 2 * ((goodFactors.map degWZ).sum : ℝ) * (h : ℝ) ^ 2 *
      ((L.card : ℝ) / ((A : ℝ) - (B : ℝ))) ^ 2 ≤
      4 * (d : ℝ) ^ 2 * (fac.e : ℝ) ^ 2 * (h : ℝ) ^ 3 *
        ((L.card : ℝ) / ((A : ℝ) - (B : ℝ))) ^ 2 := by
    have hcoeff_nn : 0 ≤ 4 * (d : ℝ) ^ 2 * (fac.e : ℝ) ^ 2 * (h : ℝ) ^ 2 *
        ((L.card : ℝ) / ((A : ℝ) - (B : ℝ))) ^ 2 :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (sq_nonneg _))
        (sq_nonneg _)) (sq_nonneg _)
    have hmul := mul_le_mul_of_nonneg_left hdegR hcoeff_nn
    linarith
  exact h1.trans h2

/-- **Paper Lemma 4.7:** Bounding the number of nonpersistent, non-excluded exceptional pairs `N`:
`|N| ≤ 4 * d^2 * M^2 * D^3 * (L.card / (A - B))^2`. -/
theorem card_nonpersistent_exceptional_le [Fintype F] [DecidableEq F]
    (L : Finset F) (d A B D M : ℕ) (f g : F → F)
    (hd : 1 ≤ d) (hdB : d ≤ B) (hBA : B < A)
    (factors : List (AffineReducedFactor F))
    (hfactors_deg : (factors.map fun fac => affDegYZ fac.R).sum ≤ D)
    (hfactors_prop : ∀ fac ∈ factors, fac.e ≤ M ∧ 1 ≤ affDegYZ fac.R)
    (E : Finset (F × F))
    (hcover : ∀ (α β : F) (P : Polynomial F),
      (α, β) ∉ E →
      IsExceptionalTriple L d A f g α β P →
      ∃ fac ∈ factors,
        evalYZLine (frobRoot fac.he α) (frobRoot fac.he β) (P.comp (X ^ fac.e)) fac.R = 0 ∧
        evalYZLine (frobRoot fac.he α) (frobRoot fac.he β) (P.comp (X ^ fac.e)) fac.R.derivative ≠ 0) :
    ((by classical exact (Finset.univ.filter fun c : F × F =>
        c ∉ E ∧ ∃ P : Polynomial F,
          IsExceptionalTriple L d A f g c.1 c.2 P ∧
          ¬ IsPersistentTriple L d B f g c.1 c.2 P).card : ℕ) : ℝ) ≤
      4 * (d : ℝ) ^ 2 * (M : ℝ) ^ 2 * (D : ℝ) ^ 3 *
        ((L.card : ℝ) / ((A : ℝ) - (B : ℝ))) ^ 2 := by
  classical
  set Nset := Finset.univ.filter fun c : F × F =>
    c ∉ E ∧ ∃ P : Polynomial F,
      IsExceptionalTriple L d A f g c.1 c.2 P ∧
      ¬ IsPersistentTriple L d B f g c.1 c.2 P
  let Tfac (fac : AffineReducedFactor F) : Finset (F × F) :=
    Finset.univ.filter fun c : F × F =>
      ∃ P : Polynomial F,
        IsExceptionalTriple L d A f g c.1 c.2 P ∧
        ¬ IsPersistentTriple L d B f g c.1 c.2 P ∧
        evalYZLine (frobRoot fac.he c.1) (frobRoot fac.he c.2) (P.comp (X ^ fac.e)) fac.R = 0 ∧
        evalYZLine (frobRoot fac.he c.1) (frobRoot fac.he c.2) (P.comp (X ^ fac.e)) fac.R.derivative ≠ 0
  have hsub : Nset ⊆ factors.foldr (fun fac acc => Tfac fac ∪ acc) ∅ := by
    have hmem_fold : ∀ (L_f : List (AffineReducedFactor F)) (c : F × F),
        c ∈ L_f.foldr (fun fac acc => Tfac fac ∪ acc) ∅ ↔ ∃ fac ∈ L_f, c ∈ Tfac fac := by
      intro L_f c
      induction L_f with
      | nil => simp
      | cons fac fs ih =>
        simp only [List.foldr_cons, Finset.mem_union, ih, List.mem_cons, exists_eq_or_imp]
    intro c hc
    rw [hmem_fold]
    rcases (Finset.mem_filter.mp hc).2 with ⟨hnotE, P, hExc, hNP⟩
    obtain ⟨fac, hfac, hR0, hRd⟩ := hcover c.1 c.2 P hnotE hExc
    exact ⟨fac, hfac, Finset.mem_filter.mpr ⟨Finset.mem_univ _, P, hExc, hNP, hR0, hRd⟩⟩
  have hfold_card : ∀ (L_f : List (AffineReducedFactor F)),
      (L_f.foldr (fun fac acc => Tfac fac ∪ acc) ∅).card ≤
        (L_f.map fun fac => (Tfac fac).card).sum := by
    intro L_f
    induction L_f with
    | nil => simp
    | cons fac fs ih =>
      simp only [List.foldr_cons, List.map_cons, List.sum_cons]
      exact (Finset.card_union_le _ _).trans (Nat.add_le_add_left ih _)
  have hN_card : Nset.card ≤ (factors.map fun fac => (Tfac fac).card).sum :=
    (Finset.card_le_card hsub).trans (hfold_card factors)
  have hsum_bound : ∀ (L_f : List (AffineReducedFactor F)),
      (∀ fac ∈ L_f, fac.e ≤ M) →
      ((L_f.map fun fac => (Tfac fac).card).sum : ℝ) ≤
        4 * (d : ℝ) ^ 2 * (M : ℝ) ^ 2 * ((L_f.map fun fac => (affDegYZ fac.R) ^ 3).sum : ℝ) *
          ((L.card : ℝ) / ((A : ℝ) - (B : ℝ))) ^ 2 := by
    intro L_f hM
    induction L_f with
    | nil => simp
    | cons fac fs ih =>
      simp only [List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_pow]
      have h1 : ((Tfac fac).card : ℝ) ≤
          4 * (d : ℝ) ^ 2 * (fac.e : ℝ) ^ 2 * (affDegYZ fac.R : ℝ) ^ 3 *
            ((L.card : ℝ) / ((A : ℝ) - (B : ℝ))) ^ 2 :=
        card_nonpersistent_of_factor L d A B f g hd hdB hBA fac
      have heM : (fac.e : ℝ) ^ 2 ≤ (M : ℝ) ^ 2 := by
        have hle : (fac.e : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM fac (by simp)
        exact pow_le_pow_left₀ (Nat.cast_nonneg _) hle 2
      have h1' : ((Tfac fac).card : ℝ) ≤
          4 * (d : ℝ) ^ 2 * (M : ℝ) ^ 2 * (affDegYZ fac.R : ℝ) ^ 3 *
            ((L.card : ℝ) / ((A : ℝ) - (B : ℝ))) ^ 2 := by
        have hnn : 0 ≤ 4 * (d : ℝ) ^ 2 * (affDegYZ fac.R : ℝ) ^ 3 *
            ((L.card : ℝ) / ((A : ℝ) - (B : ℝ))) ^ 2 :=
          mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
            (pow_nonneg (Nat.cast_nonneg _) 3)) (sq_nonneg _)
        have hmul := mul_le_mul_of_nonneg_right heM hnn
        linarith
      have h2 := ih fun fac' hfac' => hM fac' (by simp [hfac'])
      linarith
  have hcube_sum : ∀ (L_n : List ℕ), (L_n.map fun x => x ^ 3).sum ≤ L_n.sum ^ 3 := by
    intro L_n
    induction L_n with
    | nil => simp
    | cons a as ih =>
      simp only [List.map_cons, List.sum_cons]
      have hpow : a ^ 3 + as.sum ^ 3 ≤ (a + as.sum) ^ 3 := by
        have : (a + as.sum) ^ 3 = a ^ 3 + 3 * a ^ 2 * as.sum + 3 * a * as.sum ^ 2 + as.sum ^ 3 := by ring
        omega
      omega
  have hcube_D : (factors.map fun fac => (affDegYZ fac.R) ^ 3).sum ≤ D ^ 3 := by
    have h1 := hcube_sum (factors.map fun fac => affDegYZ fac.R)
    rw [List.map_map] at h1
    exact h1.trans (Nat.pow_le_pow_left hfactors_deg 3)
  have hcube_R : ((factors.map fun fac => (affDegYZ fac.R) ^ 3).sum : ℝ) ≤ (D : ℝ) ^ 3 := by
    exact_mod_cast hcube_D
  change (Nset.card : ℝ) ≤ _
  have h1 := le_trans (Nat.cast_le.mpr hN_card)
    (hsum_bound factors fun fac hfac => (hfactors_prop fac hfac).1)
  have hnn : 0 ≤ 4 * (d : ℝ) ^ 2 * (M : ℝ) ^ 2 * ((L.card : ℝ) / ((A : ℝ) - (B : ℝ))) ^ 2 :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (sq_nonneg _)) (sq_nonneg _)
  have hmul := mul_le_mul_of_nonneg_left hcube_R hnn
  linarith

end NonPersistentBound

end RsProximity
