import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Localization.NormTrace
import Mathlib.RingTheory.Norm.Defs
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.FieldTheory.RatFunc.Degree
import Mathlib.FieldTheory.Separable
import Mathlib.FieldTheory.SeparableDegree
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Vandermonde

-- ============================================================================
-- Function-field geometry on a plane curve over an algebraically closed field
-- ============================================================================
--
-- Supports Part 4 (Lemma 4.7) of Chiesa–Weissenberg–Yogev–Zheng (2026) without
-- needing general projective algebraic geometry (Hilbert polynomials / Heintz
-- Bézout in K^{d+3}). Instead, for a monic irreducible separable plane curve
-- `P(W, Z) = 0` of total degree `h₀ ≥ 1` over an algebraically closed field `K`:
--   1. Trivariate polynomials `K[W][Z][V]` (inner `W`, middle `Z`, outer `V`).
--   2. Dedekind domain `O_C := integralClosure K[W] K(C)` and Smith-normal-form
--      valuation-sum identities (`∑_{v finite} ord_v(u) = deg(norm u)` and
--      `∑_{v | (T)} ord_v(u) = ord_T(norm u)`).
--   3. Infinity involution `W ↦ 1/U, Z ↦ Z'/U`, product formula on `K(C)`,
--      curve height `H_C` (additive via Gauss's lemma), and infinity degree
--      bound `-∑_{v | ∞} min_k ord_v(F_k) ≤ h₀ * deg_{W,V,Z}(F)`.
--   4. Point-lifting `v(w, z₀)` (injective on curve points), primitive scaling
--      in `O_C[V]`, and the DVR Sylvester nullity bound.
--
-- Dependencies: Mathlib only.
-- Consumers: AffineMCA.CurveCount.
--
-- Part of the RsProximity library.

namespace RsProximity

open Polynomial

-- ============================================================================
-- Section 1: Polynomials `K[W][Z]` and `K[W][Z][V]` and total-degree helpers
-- ============================================================================

section CurvePoly

variable {K : Type*} [Field K]

/-- Bivariate polynomial `A(W, Z)` represented as `K[W][Z]` (outer `Z`, inner `W`). -/
abbrev BiWZ (K : Type*) [Semiring K] := Polynomial (Polynomial K)

/-- Trivariate polynomial `F(W, V, Z)` represented as `K[W][Z][V]`
(outer `V`, middle `Z`, inner `W`). Thus `F.natDegree` is `deg_V F`. -/
abbrev TriWZV (K : Type*) [Semiring K] := Polynomial (Polynomial (Polynomial K))

/-- Total `(W, Z)`-degree of `A ∈ K[W][Z]`. -/
noncomputable def degWZ (A : BiWZ K) : ℕ :=
  A.support.sup fun b => (A.coeff b).natDegree + b

/-- Total `(W, V, Z)`-degree of `F ∈ K[W][Z][V]`. -/
noncomputable def degWVZ (F : TriWZV K) : ℕ :=
  F.support.sup fun k => degWZ (F.coeff k) + k

/-- Evaluate `A(W, Z) ∈ K[W][Z]` at `(w, z) ∈ K × K`. -/
noncomputable def evalWZ (w z : K) : BiWZ K →+* K :=
  Polynomial.eval₂RingHom (Polynomial.evalRingHom w) z

/-- Evaluate `F(W, V, Z) ∈ K[W][Z][V]` at `(w, z) ∈ K × K`, yielding `F(w, V, z) ∈ K[V]`. -/
noncomputable def evalWZV_V (w z : K) : TriWZV K →+* Polynomial K :=
  Polynomial.mapRingHom (evalWZ w z)

/-- Evaluate `F(W, V, Z) ∈ K[W][Z][V]` at `(w, v, z) ∈ K^3`. -/
noncomputable def evalWVZ (w v z : K) : TriWZV K →+* K :=
  (Polynomial.evalRingHom v).comp (evalWZV_V w z)

@[simp]
lemma evalWZ_C (w z : K) (p : Polynomial K) : evalWZ w z (C p) = p.eval w := by
  simp [evalWZ]

@[simp]
lemma evalWZ_X (w z : K) : evalWZ w z X = z := by
  simp [evalWZ]

@[simp]
lemma evalWZV_V_C (w z : K) (A : BiWZ K) : evalWZV_V w z (C A) = C (evalWZ w z A) := by
  simp [evalWZV_V]

@[simp]
lemma evalWZV_V_X (w z : K) : evalWZV_V w z X = X := by
  simp [evalWZV_V]

@[simp]
lemma evalWVZ_C (w v z : K) (A : BiWZ K) : evalWVZ w v z (C A) = evalWZ w z A := by
  simp [evalWVZ]

@[simp]
lemma evalWVZ_X (w v z : K) : evalWVZ w v z X = v := by
  simp [evalWVZ]

@[simp]
lemma degWZ_zero : degWZ (0 : BiWZ K) = 0 := by simp [degWZ]

@[simp]
lemma degWVZ_zero : degWVZ (0 : TriWZV K) = 0 := by simp [degWVZ]

lemma degWZ_le_iff (A : BiWZ K) (b : ℕ) :
    degWZ A ≤ b ↔ ∀ j, A.coeff j ≠ 0 → (A.coeff j).natDegree + j ≤ b := by
  simp only [degWZ, Finset.sup_le_iff, mem_support_iff]

lemma degWVZ_le_iff (F : TriWZV K) (b : ℕ) :
    degWVZ F ≤ b ↔ ∀ k, F.coeff k ≠ 0 → degWZ (F.coeff k) + k ≤ b := by
  simp only [degWVZ, Finset.sup_le_iff, mem_support_iff]

lemma degWZ_C (p : Polynomial K) : degWZ (C p) = p.natDegree := by
  by_cases hp : p = 0
  · simp [hp]
  · simp [degWZ, support_C hp]

lemma degWZ_one : degWZ (1 : BiWZ K) = 0 := by
  have h : (1 : BiWZ K) = C (1 : Polynomial K) := (map_one C).symm
  rw [h, degWZ_C, natDegree_one]

lemma degWZ_X : degWZ (X : BiWZ K) = 1 := by
  have h : (X : BiWZ K).support = {1} := support_X (by norm_num)
  simp [degWZ, h]

lemma degWVZ_C (A : BiWZ K) : degWVZ (C A) = degWZ A := by
  by_cases hA : A = 0
  · simp [hA]
  · simp [degWVZ, support_C hA]

lemma degWVZ_X : degWVZ (X : TriWZV K) = 1 := by
  have h : (X : TriWZV K).support = {1} := support_X (by norm_num)
  simp [degWVZ, h, degWZ_one]

lemma degWZ_add_le (A B : BiWZ K) : degWZ (A + B) ≤ max (degWZ A) (degWZ B) := by
  rw [degWZ_le_iff]
  intro j hj
  rw [coeff_add] at hj ⊢
  have h1 : (A.coeff j + B.coeff j).natDegree ≤ max (A.coeff j).natDegree (B.coeff j).natDegree :=
    natDegree_add_le _ _
  by_cases hA : A.coeff j = 0
  · rw [hA, zero_add] at hj ⊢
    have := (degWZ_le_iff B (degWZ B)).mp le_rfl j hj
    exact this.trans (le_max_right _ _)
  · by_cases hB : B.coeff j = 0
    · rw [hB, add_zero] at hj ⊢
      have := (degWZ_le_iff A (degWZ A)).mp le_rfl j hA
      exact this.trans (le_max_left _ _)
    · have hAd := (degWZ_le_iff A (degWZ A)).mp le_rfl j hA
      have hBd := (degWZ_le_iff B (degWZ B)).mp le_rfl j hB
      omega

lemma degWZ_neg (A : BiWZ K) : degWZ (-A) = degWZ A := by
  simp [degWZ, support_neg]

lemma degWZ_sub_le (A B : BiWZ K) : degWZ (A - B) ≤ max (degWZ A) (degWZ B) := by
  rw [sub_eq_add_neg]
  simpa [degWZ_neg] using degWZ_add_le A (-B)

lemma degWZ_mul_le (A B : BiWZ K) : degWZ (A * B) ≤ degWZ A + degWZ B := by
  rw [degWZ_le_iff]
  intro k hk
  rw [coeff_mul] at hk ⊢
  obtain ⟨x0, hx0, hx0_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
  have hx0s := Finset.mem_antidiagonal.mp hx0
  have h1 := (degWZ_le_iff A (degWZ A)).mp le_rfl x0.1 (left_ne_zero_of_mul hx0_ne)
  have h2 := (degWZ_le_iff B (degWZ B)).mp le_rfl x0.2 (right_ne_zero_of_mul hx0_ne)
  have hdeg : (∑ x ∈ Finset.antidiagonal k, A.coeff x.1 * B.coeff x.2).natDegree ≤
      degWZ A + degWZ B - k := by
    refine natDegree_sum_le_of_forall_le _ _ fun x hx => ?_
    by_cases h0 : A.coeff x.1 * B.coeff x.2 = 0
    · simp [h0]
    · have hA1 := (degWZ_le_iff A (degWZ A)).mp le_rfl x.1 (left_ne_zero_of_mul h0)
      have hB1 := (degWZ_le_iff B (degWZ B)).mp le_rfl x.2 (right_ne_zero_of_mul h0)
      have hxs := Finset.mem_antidiagonal.mp hx
      have hmul := natDegree_mul_le (p := A.coeff x.1) (q := B.coeff x.2)
      omega
  omega

lemma degWZ_pow_le (A : BiWZ K) (n : ℕ) : degWZ (A ^ n) ≤ n * degWZ A := by
  induction n with
  | zero => rw [pow_zero, zero_mul, degWZ_one]
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact (degWZ_mul_le _ _).trans (Nat.add_le_add_right ih _)

lemma degWVZ_add_le (F G : TriWZV K) : degWVZ (F + G) ≤ max (degWVZ F) (degWVZ G) := by
  rw [degWVZ_le_iff]
  intro k hk
  rw [coeff_add] at hk ⊢
  by_cases hF : F.coeff k = 0
  · rw [hF, zero_add] at hk ⊢
    exact ((degWVZ_le_iff G (degWVZ G)).mp le_rfl k hk).trans (le_max_right _ _)
  · by_cases hG : G.coeff k = 0
    · rw [hG, add_zero] at hk ⊢
      exact ((degWVZ_le_iff F (degWVZ F)).mp le_rfl k hF).trans (le_max_left _ _)
    · have h1 := degWZ_add_le (F.coeff k) (G.coeff k)
      have hFd := (degWVZ_le_iff F (degWVZ F)).mp le_rfl k hF
      have hGd := (degWVZ_le_iff G (degWVZ G)).mp le_rfl k hG
      omega

lemma degWVZ_neg (F : TriWZV K) : degWVZ (-F) = degWVZ F := by
  unfold degWVZ
  rw [Polynomial.support_neg]
  refine Finset.sup_congr rfl fun k _ => ?_
  rw [Polynomial.coeff_neg, degWZ_neg]

lemma degWVZ_sub_le (F G : TriWZV K) : degWVZ (F - G) ≤ max (degWVZ F) (degWVZ G) := by
  have h : F - G = F + (-G) := sub_eq_add_neg F G
  rw [h, ← degWVZ_neg G]
  exact degWVZ_add_le F (-G)

lemma degWVZ_sum_le {ι : Type*} (s : Finset ι) (f : ι → TriWZV K) (b : ℕ)
    (hf : ∀ i ∈ s, degWVZ (f i) ≤ b) :
    degWVZ (∑ i ∈ s, f i) ≤ b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (degWVZ_add_le _ _).trans
      (max_le (hf a (Finset.mem_insert_self a s))
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi)))

lemma degWVZ_mul_le (F G : TriWZV K) : degWVZ (F * G) ≤ degWVZ F + degWVZ G := by
  rw [degWVZ_le_iff]
  intro k hk
  rw [coeff_mul] at hk ⊢
  obtain ⟨x0, hx0, hx0_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
  have hx0s := Finset.mem_antidiagonal.mp hx0
  have h1 := (degWVZ_le_iff F (degWVZ F)).mp le_rfl x0.1 (left_ne_zero_of_mul hx0_ne)
  have h2 := (degWVZ_le_iff G (degWVZ G)).mp le_rfl x0.2 (right_ne_zero_of_mul hx0_ne)
  have hsum_deg : degWZ (∑ x ∈ Finset.antidiagonal k, F.coeff x.1 * G.coeff x.2) ≤
      degWVZ F + degWVZ G - k := by
    have haux : ∀ (s : Finset (ℕ × ℕ)),
        (∀ x ∈ s, x.1 + x.2 = k) →
        degWZ (∑ x ∈ s, F.coeff x.1 * G.coeff x.2) ≤ degWVZ F + degWVZ G - k := by
      intro s hs
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha]
        refine (degWZ_add_le _ _).trans (max_le ?_ (ih fun x hx => hs x (Finset.mem_insert_of_mem hx)))
        by_cases h0 : F.coeff a.1 * G.coeff a.2 = 0
        · simp [h0]
        · have hF1 := (degWVZ_le_iff F (degWVZ F)).mp le_rfl a.1 (left_ne_zero_of_mul h0)
          have hG1 := (degWVZ_le_iff G (degWVZ G)).mp le_rfl a.2 (right_ne_zero_of_mul h0)
          have has := hs a (Finset.mem_insert_self a s)
          have hmul := degWZ_mul_le (F.coeff a.1) (G.coeff a.2)
          omega
    exact haux _ fun x hx => Finset.mem_antidiagonal.mp hx
  omega

lemma degWVZ_pow_le (F : TriWZV K) (n : ℕ) : degWVZ (F ^ n) ≤ n * degWVZ F := by
  induction n with
  | zero =>
    rw [pow_zero, zero_mul, ← Polynomial.C_1, degWVZ_C, ← Polynomial.C_1, degWZ_C, natDegree_one]
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact (degWVZ_mul_le _ _).trans (Nat.add_le_add_right ih _)

lemma degWZ_sum_le {ι : Type*} (s : Finset ι) (f : ι → BiWZ K) (b : ℕ)
    (hf : ∀ i ∈ s, degWZ (f i) ≤ b) :
    degWZ (∑ i ∈ s, f i) ≤ b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (degWZ_add_le _ _).trans
      (max_le (hf a (Finset.mem_insert_self a s))
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi)))

end CurvePoly

-- ============================================================================
-- Section 2: Dedekind domain valuation sum = norm degree & T-adic order
-- ============================================================================

section DedekindNormValuation

variable {K : Type*} [Field K]

/-- The `T`-adic order (multiplicity of `X` as a root) of a nonzero polynomial `p ∈ K[T]`. -/
noncomputable def polyOrdX (p : Polynomial K) : ℕ :=
  p.rootMultiplicity 0

lemma polyOrdX_mul {p q : Polynomial K} (hp : p ≠ 0) (hq : q ≠ 0) :
    polyOrdX (p * q) = polyOrdX p + polyOrdX q :=
  Polynomial.rootMultiplicity_mul (mul_ne_zero hp hq)

lemma polyOrdX_of_associated {p q : Polynomial K} (h : Associated p q) :
    polyOrdX p = polyOrdX q := by
  rcases h with ⟨u, rfl⟩
  by_cases hp : p = 0
  · simp [hp, polyOrdX]
  · rw [polyOrdX_mul hp u.ne_zero]
    rcases Polynomial.isUnit_iff.mp u.isUnit with ⟨c, hc, hu⟩
    have hu0 : polyOrdX (u : Polynomial K) = 0 := by
      rw [← hu, polyOrdX, Polynomial.rootMultiplicity_C]
    omega

/-- `finrank K (K[T] ⧸ Ideal.span {p}) = p.natDegree` for nonzero `p ∈ K[T]`. -/
lemma finrank_quotient_span_poly {p : Polynomial K} (hp : p ≠ 0) :
    Module.finrank K (Polynomial K ⧸ Ideal.span {p}) = p.natDegree := by
  let e := (AdjoinRoot.powerBasis hp).basis
  change Module.finrank K (AdjoinRoot p) = p.natDegree
  rw [Module.finrank_eq_card_basis e, Fintype.card_fin, AdjoinRoot.powerBasis_dim]

/-- `Ideal.span {p} ⊔ Ideal.span {X ^ N} = Ideal.span {X ^ min (polyOrdX p) N}` in `K[T]`. -/
lemma span_sup_X_pow_eq (p : Polynomial K) (hp : p ≠ 0) (N : ℕ) :
    Ideal.span ({p} : Set (Polynomial K)) ⊔ Ideal.span ({X ^ N} : Set (Polynomial K)) =
      Ideal.span ({X ^ min (polyOrdX p) N} : Set (Polynomial K)) := by
  set k := polyOrdX p
  have hXk_dvd : X ^ k ∣ p := by
    simpa [k, polyOrdX] using Polynomial.pow_rootMultiplicity_dvd p 0
  rcases hXk_dvd with ⟨q, hq_eq⟩
  have hq0 : q.eval 0 ≠ 0 := by
    intro h0
    have hX_dvd_q : X ∣ q := by
      simpa using (Polynomial.dvd_iff_isRoot (p := q) (a := 0)).mpr h0
    rcases hX_dvd_q with ⟨r, hr⟩
    have hXk1 : X ^ (k + 1) ∣ p := ⟨r, by rw [hq_eq, hr, pow_succ]; ring⟩
    have hle : k + 1 ≤ k :=
      (Polynomial.le_rootMultiplicity_iff hp).mpr (by simpa using hXk1)
    omega
  have hcop : IsCoprime q (X ^ (N - min k N)) := by
    have hcopX : IsCoprime q X := by
      have h1 : IsCoprime (X : Polynomial K) q :=
        (Polynomial.irreducible_X.coprime_iff_not_dvd).mpr fun hdvd => by
          have hdvd0 : X - C 0 ∣ q := by simpa using hdvd
          exact hq0 (Polynomial.dvd_iff_isRoot.mp hdvd0)
      exact h1.symm
    exact hcopX.pow_right
  apply le_antisymm
  · refine sup_le ?_ ?_
    · rw [Ideal.span_singleton_le_span_singleton]
      exact (pow_dvd_pow X (min_le_left k N)).trans ⟨q, hq_eq⟩
    · rw [Ideal.span_singleton_le_span_singleton]
      exact pow_dvd_pow X (min_le_right k N)
  · rw [Ideal.span_singleton_le_iff_mem]
    rcases hcop with ⟨a, b, hab⟩
    by_cases hkN : k ≤ N
    · rw [min_eq_left hkN] at hab ⊢
      have hmem1 : a * p ∈ Ideal.span ({p} : Set (Polynomial K)) :=
        Ideal.mul_mem_left (Ideal.span ({p} : Set (Polynomial K))) a
          (Ideal.subset_span (Set.mem_singleton p))
      have hmem2 : b * X ^ N ∈ Ideal.span ({X ^ N} : Set (Polynomial K)) :=
        Ideal.mul_mem_left (Ideal.span ({X ^ N} : Set (Polynomial K))) b
          (Ideal.subset_span (Set.mem_singleton (X ^ N)))
      have hsum : a * p + b * X ^ N ∈
          Ideal.span ({p} : Set (Polynomial K)) ⊔ Ideal.span ({X ^ N} : Set (Polynomial K)) :=
        Submodule.add_mem_sup hmem1 hmem2
      have hEq : a * p + b * X ^ N = X ^ k := by
        rw [hq_eq]
        have hXN : (X : Polynomial K) ^ N = X ^ k * X ^ (N - k) := by
          rw [← pow_add, Nat.add_sub_of_le hkN]
        rw [hXN]
        calc a * (X ^ k * q) + b * (X ^ k * X ^ (N - k))
            = X ^ k * (a * q + b * X ^ (N - k)) := by ring
          _ = X ^ k * 1 := by rw [hab]
          _ = X ^ k := mul_one _
      rwa [hEq] at hsum
    · rw [min_eq_right (by omega : N ≤ k)]
      exact Submodule.mem_sup_right (Ideal.subset_span (Set.mem_singleton (X ^ N)))

/-- Over an algebraically closed field `K`, if `O` is a Dedekind domain that is integral over
`K[T]`, then for every height-one prime `v` of `O`, the residue field `O ⧸ v.asIdeal` is
isomorphic to `K` as a `K`-algebra (and hence has `finrank K = 1`). -/
lemma residue_bijective_of_isIntegral_poly [IsAlgClosed K] {O : Type*} [CommRing O] [IsDedekindDomain O]
    [Algebra K O] [Algebra (Polynomial K) O] [IsScalarTower K (Polynomial K) O]
    [Algebra.IsIntegral (Polynomial K) O]
    (v : IsDedekindDomain.HeightOneSpectrum O) :
    Function.Bijective (algebraMap K (O ⧸ v.asIdeal)) := by
  classical
  haveI : v.asIdeal.IsMaximal := v.isMaximal
  letI : Field (O ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
  let p : Ideal (Polynomial K) := Ideal.comap (algebraMap (Polynomial K) O) v.asIdeal
  have hp_prime : p.IsPrime := Ideal.IsPrime.comap _
  have hp_ne_bot : p ≠ ⊥ := by
    obtain ⟨x, hx_mem, hx_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot v.ne_bot
    have hint : IsIntegral (Polynomial K) x := Algebra.IsIntegral.isIntegral x
    have hex : ∃ n : ℕ, ∃ f : Polynomial (Polynomial K), f ≠ 0 ∧ f.natDegree = n ∧
        Polynomial.aeval x f = 0 := by
      rcases hint with ⟨f, hmon, hf⟩
      exact ⟨f.natDegree, f, hmon.ne_zero, rfl, by simpa [Polynomial.aeval_def] using hf⟩
    let n0 := Nat.find hex
    obtain ⟨f, hf_ne, hf_deg, hf_eval⟩ := Nat.find_spec hex
    have hf0_ne : f.coeff 0 ≠ 0 := by
      intro h0
      have hX_dvd : X ∣ f := by
        rw [show (X : Polynomial (Polynomial K)) = X - C 0 by simp, Polynomial.dvd_iff_isRoot,
          Polynomial.IsRoot.def, ← Polynomial.coeff_zero_eq_eval_zero]
        exact h0
      rcases hX_dvd with ⟨g, hg⟩
      have hg_ne : g ≠ 0 := fun h => hf_ne (by rw [hg, h, mul_zero])
      have hg_eval : Polynomial.aeval x g = 0 := by
        have hmul : x * Polynomial.aeval x g = 0 := by
          have := congrArg (Polynomial.aeval x) hg
          simpa [map_mul, aeval_X, hf_eval] using this.symm
        exact (mul_eq_zero.mp hmul).resolve_left hx_ne
      have hg_deg : g.natDegree < n0 := by
        have hdeg : f.natDegree = g.natDegree + 1 := by
          rw [hg, mul_comm, natDegree_mul_X hg_ne]
        omega
      exact Nat.find_min hex hg_deg ⟨g, hg_ne, rfl, hg_eval⟩
    have hf_split : f = C (f.coeff 0) + X * f.divX :=
      (Polynomial.X_mul_divX_add f).symm.trans (add_comm _ _)
    have hcoeff_mem : algebraMap (Polynomial K) O (f.coeff 0) ∈ v.asIdeal := by
      have hev := congrArg (Polynomial.aeval x) hf_split
      rw [hf_eval, map_add, map_mul, aeval_C, aeval_X] at hev
      have hneg : algebraMap (Polynomial K) O (f.coeff 0) = -(x * Polynomial.aeval x f.divX) :=
        eq_neg_of_add_eq_zero_left hev.symm
      rw [hneg]
      exact v.asIdeal.neg_mem (v.asIdeal.mul_mem_right _ hx_mem)
    intro hbot
    have hmem_p : f.coeff 0 ∈ p := hcoeff_mem
    rw [hbot, Ideal.mem_bot] at hmem_p
    exact hf0_ne hmem_p
  obtain ⟨q, hq_gen⟩ := Submodule.IsPrincipal.principal p
  have hq_span : p = Ideal.span ({q} : Set (Polynomial K)) := hq_gen
  have hq_ne : q ≠ 0 := by
    intro h0
    rw [h0] at hq_span
    rw [Ideal.span_singleton_eq_bot.mpr rfl] at hq_span
    exact hp_ne_bot hq_span
  have hq_not_unit : ¬ IsUnit q := by
    intro hU
    have htop : p = ⊤ := by rw [hq_span, Ideal.span_singleton_eq_top]; exact hU
    exact hp_prime.ne_top htop
  have hq_deg_pos : 0 < q.natDegree := by
    by_contra h0
    have hdeg0 : q.natDegree = 0 := by omega
    rw [eq_C_of_natDegree_eq_zero hdeg0] at hq_not_unit hq_ne
    exact hq_not_unit ((isUnit_iff_ne_zero.mpr (C_ne_zero.mp hq_ne)).map C)
  have hq_deg_ne0 : q.degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree hq_ne]
    exact_mod_cast (by omega : q.natDegree ≠ 0)
  obtain ⟨w, hw_root⟩ := IsAlgClosed.exists_root q hq_deg_ne0
  have hq_irr : Irreducible q := by
    have hspan_prime : (Ideal.span ({q} : Set (Polynomial K))).IsPrime := by
      rw [← hq_span]; exact hp_prime
    exact ((Ideal.span_singleton_prime hq_ne).mp hspan_prime).irreducible
  have hXw_mem : X - C w ∈ p := by
    rcases Polynomial.dvd_iff_isRoot.mpr hw_root with ⟨u, hu⟩
    rcases hq_irr.isUnit_or_isUnit hu with h1 | h2
    · exact absurd h1 (Polynomial.irreducible_X_sub_C w).not_isUnit
    · rcases h2 with ⟨u', hu'⟩
      have hmem_q : q ∈ p := by rw [hq_span]; exact Ideal.subset_span rfl
      have heq : X - C w = q * (u'⁻¹ : (Polynomial K)ˣ).val := by
        rw [hu, ← hu', mul_assoc, Units.mul_inv, mul_one]
      rw [heq]
      exact p.mul_mem_right _ hmem_q
  have hC_alg : ∀ c : K, algebraMap (Polynomial K) O (C c) = algebraMap K O c := fun c => by
    rw [IsScalarTower.algebraMap_apply K (Polynomial K) O c]
    rfl
  have hpoly_eval : ∀ a : Polynomial K,
      Ideal.Quotient.mk v.asIdeal (algebraMap (Polynomial K) O a) =
        algebraMap K (O ⧸ v.asIdeal) (a.eval w) := by
    intro a
    have hmk_X : Ideal.Quotient.mk v.asIdeal (algebraMap (Polynomial K) O X) =
        algebraMap K (O ⧸ v.asIdeal) w := by
      have h0 : Ideal.Quotient.mk v.asIdeal (algebraMap (Polynomial K) O (X - C w)) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr hXw_mem
      rw [map_sub, map_sub, hC_alg, sub_eq_zero] at h0
      exact h0
    induction a using Polynomial.induction_on' with
    | add a1 a2 h1 h2 => simp [map_add, h1, h2]
    | monomial n c =>
      rw [← C_mul_X_pow_eq_monomial]
      simp only [map_mul, map_pow, eval_mul, eval_C, eval_pow, eval_X, hmk_X, hC_alg]
      rfl
  refine ⟨(algebraMap K (O ⧸ v.asIdeal)).injective, fun x => ?_⟩
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨f, hmon, hf_eval⟩ := Algebra.IsIntegral.isIntegral (R := Polynomial K) r
  let fK : Polynomial K := f.map (Polynomial.evalRingHom w)
  have hfK_mon : fK.Monic := hmon.map _
  have hfK_eval : Polynomial.aeval (Ideal.Quotient.mk v.asIdeal r) fK = 0 := by
    have hmk_ev := congrArg (Ideal.Quotient.mk v.asIdeal) hf_eval
    rw [map_zero] at hmk_ev
    rw [← hmk_ev, Polynomial.aeval_def, Polynomial.eval₂_map]
    have hcomp : (algebraMap K (O ⧸ v.asIdeal)).comp (Polynomial.evalRingHom w) =
        (Ideal.Quotient.mk v.asIdeal).comp (algebraMap (Polynomial K) O) := by
      refine RingHom.ext fun a => (hpoly_eval a).symm
    rw [hcomp, ← Polynomial.hom_eval₂]
  have hintK : IsIntegral K (Ideal.Quotient.mk v.asIdeal r) :=
    ⟨fK, hfK_mon, by simpa [Polynomial.aeval_def] using hfK_eval⟩
  have hmp := minpoly.irreducible hintK
  have hmp_deg_ne0 : (minpoly K (Ideal.Quotient.mk v.asIdeal r)).degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree (minpoly.ne_zero hintK)]
    exact_mod_cast (minpoly.natDegree_pos hintK).ne'
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_root (minpoly K (Ideal.Quotient.mk v.asIdeal r)) hmp_deg_ne0
  rcases Polynomial.dvd_iff_isRoot.mpr hc with ⟨g, hg⟩
  rcases hmp.isUnit_or_isUnit hg with h1 | h2
  · exact absurd h1 (Polynomial.irreducible_X_sub_C c).not_isUnit
  · rcases Polynomial.isUnit_iff.mp h2 with ⟨u, hu, rfl⟩
    have haev := minpoly.aeval K (Ideal.Quotient.mk v.asIdeal r)
    rw [hg, map_mul, aeval_C] at haev
    have hu_ne : algebraMap K (O ⧸ v.asIdeal) u ≠ 0 :=
      (map_ne_zero_iff _ (algebraMap K (O ⧸ v.asIdeal)).injective).mpr (isUnit_iff_ne_zero.mp hu)
    have hroot0 : Polynomial.aeval (Ideal.Quotient.mk v.asIdeal r) (X - C c) = 0 :=
      (mul_eq_zero.mp haev).resolve_right hu_ne
    simp only [map_sub, aeval_X, aeval_C, sub_eq_zero] at hroot0
    exact ⟨c, hroot0.symm⟩

/-- The canonical `K`-algebra isomorphism `O ⧸ v.asIdeal ≃ₐ[K] K` when `K` is algebraically closed. -/
noncomputable def residueAlgEquiv [IsAlgClosed K] {O : Type*} [CommRing O] [IsDedekindDomain O]
    [Algebra K O] [Algebra (Polynomial K) O] [IsScalarTower K (Polynomial K) O]
    [Algebra.IsIntegral (Polynomial K) O]
    (v : IsDedekindDomain.HeightOneSpectrum O) : (O ⧸ v.asIdeal) ≃ₐ[K] K :=
  (AlgEquiv.ofBijective (Algebra.ofId K (O ⧸ v.asIdeal))
    (residue_bijective_of_isIntegral_poly v)).symm

lemma finrank_quotient_heightOne_eq_one [IsAlgClosed K] {O : Type*} [CommRing O] [IsDedekindDomain O]
    [Algebra K O] [Algebra (Polynomial K) O] [IsScalarTower K (Polynomial K) O]
    [Algebra.IsIntegral (Polynomial K) O]
    (v : IsDedekindDomain.HeightOneSpectrum O) :
    Module.finrank K (O ⧸ v.asIdeal) = 1 := by
  rw [(residueAlgEquiv v).toLinearEquiv.finrank_eq, Module.finrank_self]

/-- In a Dedekind domain `O` integral over `K[T]` (`K` algebraically closed),
`O ⧸ v.asIdeal ^ e` is finite-dimensional over `K` of dimension `e`. -/
lemma finite_and_finrank_quotient_heightOne_pow [IsAlgClosed K] {O : Type*} [CommRing O]
    [IsDedekindDomain O] [Algebra K O] [Algebra (Polynomial K) O]
    [IsScalarTower K (Polynomial K) O] [Algebra.IsIntegral (Polynomial K) O]
    (v : IsDedekindDomain.HeightOneSpectrum O) (e : ℕ) :
    Module.Finite K (O ⧸ v.asIdeal ^ e) ∧ Module.finrank K (O ⧸ v.asIdeal ^ e) = e := by
  induction e with
  | zero =>
    rw [pow_zero, Ideal.one_eq_top]
    haveI : Subsingleton (O ⧸ (⊤ : Ideal O)) := Ideal.Quotient.subsingleton_iff.mpr rfl
    exact ⟨Module.Finite.of_surjective (0 : K →ₗ[K] O ⧸ (⊤ : Ideal O))
      (fun y => ⟨0, Subsingleton.elim _ y⟩), Module.finrank_zero_of_subsingleton⟩
  | succ e ih =>
    haveI : Module.Finite K (O ⧸ v.asIdeal ^ e) := ih.1
    have hlt : v.asIdeal ^ (e + 1) < v.asIdeal ^ e := by
      refine lt_of_le_of_ne (Ideal.pow_le_pow_right (Nat.le_succ e)) ?_
      intro hEq
      have h1 : v.asIdeal ^ e * v.asIdeal = v.asIdeal ^ e * ⊤ := by
        rw [← pow_succ, hEq, Ideal.mul_top]
      have hne0 : v.asIdeal ^ e ≠ 0 := pow_ne_zero e v.ne_bot
      exact v.isPrime.ne_top (mul_left_cancel₀ hne0 h1)
    obtain ⟨π, hπ_mem, hπ_nmem⟩ := SetLike.exists_of_lt hlt
    let φRing : (O ⧸ v.asIdeal ^ (e + 1)) →+* (O ⧸ v.asIdeal ^ e) :=
      Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ e))
    let φ : (O ⧸ v.asIdeal ^ (e + 1)) →ₗ[K] (O ⧸ v.asIdeal ^ e) :=
      { toFun := φRing
        map_add' := φRing.map_add
        map_smul' := fun c x => by
          obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
          simp only [RingHom.id_apply, Algebra.smul_def, map_mul]
          rfl }
    have hφ_mk : ∀ r : O, φ (Ideal.Quotient.mk (v.asIdeal ^ (e + 1)) r) =
        Ideal.Quotient.mk (v.asIdeal ^ e) r := fun _ => rfl
    have hφ_surj : Function.Surjective φ :=
      Ideal.Quotient.factor_surjective (Ideal.pow_le_pow_right (Nat.le_succ e))
    have hmem_ker : ∀ x : O, Ideal.Quotient.mk (v.asIdeal ^ (e + 1)) (x * π) ∈ LinearMap.ker φ := by
      intro x
      rw [LinearMap.mem_ker, hφ_mk, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mul_mem_left _ x hπ_mem
    let ψ : O →ₗ[K] LinearMap.ker φ :=
      { toFun := fun x => ⟨Ideal.Quotient.mk (v.asIdeal ^ (e + 1)) (x * π), hmem_ker x⟩
        map_add' := fun x y => by ext; simp [add_mul, map_add]
        map_smul' := fun c x => by
          ext
          simp only [RingHom.id_apply, SetLike.val_smul, Algebra.smul_def]
          rw [mul_assoc, map_mul]; rfl }
    have hψ_ker : LinearMap.ker ψ = v.asIdeal.restrictScalars K := by
      ext x
      rw [LinearMap.mem_ker, Subtype.ext_iff]
      change Ideal.Quotient.mk (v.asIdeal ^ (e + 1)) (x * π) = 0 ↔ x ∈ v.asIdeal
      rw [Ideal.Quotient.eq_zero_iff_mem]
      constructor
      · intro hxπ
        have hdvd_prod : v.asIdeal ^ (e + 1) ∣ Ideal.span {x} * Ideal.span {π} := by
          rw [Ideal.span_singleton_mul_span_singleton, Ideal.dvd_iff_le,
            Ideal.span_singleton_le_iff_mem]
          exact hxπ
        have hve_dvd : v.asIdeal ^ e ∣ Ideal.span {π} := by
          rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]; exact hπ_mem
        rcases hve_dvd with ⟨J, hJ⟩
        rw [hJ, mul_comm (v.asIdeal ^ e) J, ← mul_assoc, pow_succ, mul_comm (v.asIdeal ^ e) v.asIdeal]
          at hdvd_prod
        have hdvd_xJ : v.asIdeal ∣ Ideal.span {x} * J := by
          rcases hdvd_prod with ⟨T, hT⟩
          refine ⟨T, ?_⟩
          apply mul_right_cancel₀ (pow_ne_zero e v.ne_bot)
          calc Ideal.span {x} * J * v.asIdeal ^ e
              = v.asIdeal * v.asIdeal ^ e * T := hT
            _ = v.asIdeal * T * v.asIdeal ^ e := by ring
        have hprime_v : Prime v.asIdeal := Ideal.prime_of_isPrime v.ne_bot v.isPrime
        rcases hprime_v.dvd_or_dvd hdvd_xJ with hvx | hvJ
        · rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem] at hvx
          exact hvx
        · exfalso
          apply hπ_nmem
          rw [← Ideal.span_singleton_le_iff_mem, ← Ideal.dvd_iff_le, hJ, pow_succ]
          exact mul_dvd_mul_left (v.asIdeal ^ e) hvJ
      · intro hxv
        rw [pow_succ, mul_comm (v.asIdeal ^ e) v.asIdeal]
        exact Ideal.mul_mem_mul hxv hπ_mem
    have hsup_eq : Ideal.span {π} ⊔ v.asIdeal ^ (e + 1) = v.asIdeal ^ e := by
      have hle : Ideal.span {π} ⊔ v.asIdeal ^ (e + 1) ≤ v.asIdeal ^ e :=
        sup_le ((Ideal.span_singleton_le_iff_mem _).mpr hπ_mem)
          (Ideal.pow_le_pow_right (Nat.le_succ e))
      rcases Ideal.dvd_iff_le.mpr hle with ⟨J, hJ⟩
      have hJ_dvd_v : J ∣ v.asIdeal := by
        have hle2 : v.asIdeal ^ (e + 1) ≤ Ideal.span {π} ⊔ v.asIdeal ^ (e + 1) := le_sup_right
        rw [hJ, pow_succ] at hle2
        rcases Ideal.dvd_iff_le.mpr hle2 with ⟨T, hT⟩
        exact ⟨T, mul_left_cancel₀ (pow_ne_zero e v.ne_bot) (by
          calc v.asIdeal ^ e * v.asIdeal = v.asIdeal ^ e * J * T := hT
            _ = v.asIdeal ^ e * (J * T) := mul_assoc _ _ _)⟩
      rcases hJ_dvd_v with ⟨T, hT⟩
      have hprime_v : Irreducible v.asIdeal := (Ideal.prime_of_isPrime v.ne_bot v.isPrime).irreducible
      rcases hprime_v.isUnit_or_isUnit hT with hJU | hTU
      · rw [Ideal.isUnit_iff.mp hJU, Ideal.mul_top] at hJ
        exact hJ
      · exfalso
        rw [Ideal.isUnit_iff.mp hTU, Ideal.mul_top] at hT
        have hJ' : Ideal.span {π} ⊔ v.asIdeal ^ (e + 1) = v.asIdeal ^ (e + 1) := by
          rw [hJ, ← hT, ← pow_succ]
        apply hπ_nmem
        have : π ∈ Ideal.span {π} ⊔ v.asIdeal ^ (e + 1) :=
          Ideal.mem_sup_left (Ideal.subset_span (Set.mem_singleton π))
        rwa [hJ'] at this
    have hψ_surj : Function.Surjective ψ := by
      rintro ⟨y, hy⟩
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
      rw [LinearMap.mem_ker, hφ_mk, Ideal.Quotient.eq_zero_iff_mem, ← hsup_eq] at hy
      rcases Submodule.mem_sup.mp hy with ⟨a, ha, b, hb, rfl⟩
      rcases Ideal.mem_span_singleton.mp ha with ⟨x, rfl⟩
      refine ⟨x, ?_⟩
      ext
      simp only [ψ, LinearMap.coe_mk, AddHom.coe_mk, mul_comm x π, map_add]
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hb, add_zero]
    have hker_iso : (O ⧸ v.asIdeal) ≃ₗ[K] LinearMap.ker φ :=
      (Submodule.quotEquivOfEq (v.asIdeal.restrictScalars K) (LinearMap.ker ψ) hψ_ker.symm).trans
        (ψ.quotKerEquivOfSurjective hψ_surj)
    haveI : Module.Finite K (O ⧸ v.asIdeal) :=
      Module.Finite.equiv (residueAlgEquiv v).toLinearEquiv.symm
    haveI : Module.Finite K (LinearMap.ker φ) := Module.Finite.equiv hker_iso
    have hrange_eq : LinearMap.range φ = ⊤ := LinearMap.range_eq_top.mpr hφ_surj
    have hquot_iso : ((O ⧸ v.asIdeal ^ (e + 1)) ⧸ LinearMap.ker φ) ≃ₗ[K] (O ⧸ v.asIdeal ^ e) :=
      φ.quotKerEquivOfSurjective hφ_surj
    haveI : Module.Finite K ((O ⧸ v.asIdeal ^ (e + 1)) ⧸ LinearMap.ker φ) :=
      Module.Finite.equiv hquot_iso.symm
    haveI hfin_succ : Module.Finite K (O ⧸ v.asIdeal ^ (e + 1)) :=
      Module.Finite.of_submodule_quotient (LinearMap.ker φ)
    have hrk := LinearMap.finrank_range_add_finrank_ker φ
    have hrange_dim : Module.finrank K (LinearMap.range φ) = e := by
      rw [hrange_eq, finrank_top, ih.2]
    have hker_dim : Module.finrank K (LinearMap.ker φ) = 1 := by
      rw [← hker_iso.finrank_eq, finrank_quotient_heightOne_eq_one v]
    exact ⟨hfin_succ, by omega⟩

/-- The `v`-adic order of an integral element `u ∈ O` (`0` when `u = 0`). -/
noncomputable def intOrdV {O : Type*} [CommRing O] [IsDedekindDomain O]
    (v : IsDedekindDomain.HeightOneSpectrum O) (u : O) : ℕ := by
  classical
  exact if u = 0 then 0
    else (Associates.mk v.asIdeal).count (Associates.mk (Ideal.span ({u} : Set O))).factors

/-- The `v`-adic integer valuation `ord_v : L → ℤ` (`0` when `x = 0`), satisfying
`v.valuation L x = WithZero.exp (-ordV L v x)` for `x ≠ 0`. -/
noncomputable def ordV {O : Type*} [CommRing O] [IsDedekindDomain O]
    (L : Type*) [Field L] [Algebra O L] [IsFractionRing O L]
    (v : IsDedekindDomain.HeightOneSpectrum O) (x : L) : ℤ :=
  if h : v.valuation L x = 0 then 0 else -Multiplicative.toAdd (WithZero.unzero h)

lemma ordV_coe_eq_intOrdV {O : Type*} [CommRing O] [IsDedekindDomain O]
    (L : Type*) [Field L] [Algebra O L] [IsFractionRing O L]
    (v : IsDedekindDomain.HeightOneSpectrum O) {u : O} (hu : u ≠ 0) :
    ordV L v (algebraMap O L u) = (intOrdV v u : ℤ) := by
  have hval : v.valuation L (algebraMap O L u) = v.intValuation u :=
    v.valuation_of_algebraMap u
  have hne : v.valuation L (algebraMap O L u) ≠ 0 := by
    rw [hval, v.intValuation_if_neg hu]
    exact WithZero.coe_ne_zero
  simp only [ordV, dif_neg hne, intOrdV, if_neg hu]
  have hunz : WithZero.unzero hne =
      Multiplicative.ofAdd (-(Associates.mk v.asIdeal).count
        (Associates.mk (Ideal.span ({u} : Set O))).factors : ℤ) := by
    rw [← WithZero.coe_inj, WithZero.coe_unzero, hval, v.intValuation_if_neg hu]
    rfl
  rw [hunz, toAdd_ofAdd, neg_neg]

lemma ordV_coe_nonneg {O : Type*} [CommRing O] [IsDedekindDomain O]
    (L : Type*) [Field L] [Algebra O L] [IsFractionRing O L]
    (v : IsDedekindDomain.HeightOneSpectrum O) (u : O) :
    0 ≤ ordV L v (algebraMap O L u) := by
  by_cases hu : u = 0
  · simp [hu, ordV]
  · rw [ordV_coe_eq_intOrdV L v hu]; exact Nat.cast_nonneg _

lemma ordV_mul {O : Type*} [CommRing O] [IsDedekindDomain O]
    (L : Type*) [Field L] [Algebra O L] [IsFractionRing O L]
    (v : IsDedekindDomain.HeightOneSpectrum O) {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) :
    ordV L v (x * y) = ordV L v x + ordV L v y := by
  have hvx : v.valuation L x ≠ 0 := (Valuation.ne_zero_iff (v.valuation L)).mpr hx
  have hvy : v.valuation L y ≠ 0 := (Valuation.ne_zero_iff (v.valuation L)).mpr hy
  have hvxy : v.valuation L (x * y) ≠ 0 := (Valuation.ne_zero_iff (v.valuation L)).mpr (mul_ne_zero hx hy)
  simp only [ordV, dif_neg hvx, dif_neg hvy, dif_neg hvxy]
  have hunz : WithZero.unzero hvxy = WithZero.unzero hvx * WithZero.unzero hvy := by
    rw [← WithZero.coe_inj, WithZero.coe_mul, WithZero.coe_unzero, WithZero.coe_unzero,
      WithZero.coe_unzero, map_mul]
  rw [hunz, toAdd_mul]; ring

lemma ordV_one {O : Type*} [CommRing O] [IsDedekindDomain O]
    (L : Type*) [Field L] [Algebra O L] [IsFractionRing O L]
    (v : IsDedekindDomain.HeightOneSpectrum O) :
    ordV L v (1 : L) = 0 := by
  have h := ordV_mul L v (one_ne_zero (α := L)) one_ne_zero
  rw [one_mul] at h
  linarith

lemma ordV_div {O : Type*} [CommRing O] [IsDedekindDomain O]
    (L : Type*) [Field L] [Algebra O L] [IsFractionRing O L]
    (v : IsDedekindDomain.HeightOneSpectrum O) {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) :
    ordV L v (x / y) = ordV L v x - ordV L v y := by
  have h := ordV_mul L v (div_ne_zero hx hy) hy
  rw [div_mul_cancel₀ x hy] at h
  linarith

lemma ordV_pow {O : Type*} [CommRing O] [IsDedekindDomain O]
    (L : Type*) [Field L] [Algebra O L] [IsFractionRing O L]
    (v : IsDedekindDomain.HeightOneSpectrum O) {x : L} (hx : x ≠ 0) (n : ℕ) :
    ordV L v (x ^ n) = n * ordV L v x := by
  induction n with
  | zero => simp [ordV_one]
  | succ n ih =>
    rw [pow_succ, ordV_mul L v (pow_ne_zero n hx) hx, ih]
    push_cast; ring

lemma ordV_neg {O : Type*} [CommRing O] [IsDedekindDomain O]
    (L : Type*) [Field L] [Algebra O L] [IsFractionRing O L]
    (v : IsDedekindDomain.HeightOneSpectrum O) (x : L) :
    ordV L v (-x) = ordV L v x := by
  simp only [ordV, Valuation.map_neg]

lemma ordV_add_ge_min {O : Type*} [CommRing O] [IsDedekindDomain O]
    (L : Type*) [Field L] [Algebra O L] [IsFractionRing O L]
    (v : IsDedekindDomain.HeightOneSpectrum O) {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x + y ≠ 0) :
    min (ordV L v x) (ordV L v y) ≤ ordV L v (x + y) := by
  have hvx : v.valuation L x ≠ 0 := (Valuation.ne_zero_iff (v.valuation L)).mpr hx
  have hvy : v.valuation L y ≠ 0 := (Valuation.ne_zero_iff (v.valuation L)).mpr hy
  have hvxy : v.valuation L (x + y) ≠ 0 := (Valuation.ne_zero_iff (v.valuation L)).mpr hxy
  have hmax : v.valuation L (x + y) ≤ max (v.valuation L x) (v.valuation L y) :=
    (v.valuation L).map_add x y
  simp only [ordV, dif_neg hvx, dif_neg hvy, dif_neg hvxy]
  rcases le_max_iff.mp hmax with hle | hle
  · refine (min_le_left _ _).trans ?_
    have hunz : WithZero.unzero hvxy ≤ WithZero.unzero hvx := by
      rw [← WithZero.coe_le_coe, WithZero.coe_unzero, WithZero.coe_unzero]; exact hle
    exact neg_le_neg (Multiplicative.toAdd_le.mpr hunz)
  · refine (min_le_right _ _).trans ?_
    have hunz : WithZero.unzero hvxy ≤ WithZero.unzero hvy := by
      rw [← WithZero.coe_le_coe, WithZero.coe_unzero, WithZero.coe_unzero]; exact hle
    exact neg_le_neg (Multiplicative.toAdd_le.mpr hunz)

lemma intOrdV_ge_iff_mem_pow {O : Type*} [CommRing O] [IsDedekindDomain O]
    (v : IsDedekindDomain.HeightOneSpectrum O) {u : O} (hu : u ≠ 0) (e : ℕ) :
    e ≤ intOrdV v u ↔ u ∈ v.asIdeal ^ e := by
  rw [← v.intValuation_le_pow_iff_mem u e, v.intValuation_if_neg hu, WithZero.exp_le_exp]
  simp only [intOrdV, if_neg hu]
  omega

lemma intOrdV_pos_iff_mem {O : Type*} [CommRing O] [IsDedekindDomain O]
    (v : IsDedekindDomain.HeightOneSpectrum O) {u : O} (hu : u ≠ 0) :
    0 < intOrdV v u ↔ u ∈ v.asIdeal := by
  simpa [pow_one] using intOrdV_ge_iff_mem_pow v hu 1

lemma intOrdV_finite_support {O : Type*} [CommRing O] [IsDedekindDomain O]
    {u : O} (hu : u ≠ 0) :
    {v : IsDedekindDomain.HeightOneSpectrum O | intOrdV v u ≠ 0}.Finite := by
  classical
  have hspan_ne : Ideal.span ({u} : Set O) ≠ 0 := Ideal.span_singleton_eq_bot.not.mpr hu
  let M : Finset (Ideal O) := (UniqueFactorizationMonoid.normalizedFactors (Ideal.span ({u} : Set O))).toFinset
  have hinj : Set.InjOn (fun v : IsDedekindDomain.HeightOneSpectrum O => v.asIdeal)
      {v | intOrdV v u ≠ 0} := fun _ _ _ _ hEq => IsDedekindDomain.HeightOneSpectrum.ext hEq
  have hsub : (fun v : IsDedekindDomain.HeightOneSpectrum O => v.asIdeal) ''
      {v | intOrdV v u ≠ 0} ⊆ (M : Set (Ideal O)) := by
    rintro _ ⟨v, hv, rfl⟩
    rw [Finset.mem_coe, Multiset.mem_toFinset]
    have hpos : 0 < intOrdV v u := Nat.pos_of_ne_zero hv
    have hmem : u ∈ v.asIdeal := (intOrdV_pos_iff_mem v hu).mp hpos
    have hdvd : v.asIdeal ∣ Ideal.span ({u} : Set O) :=
      Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hmem)
    have hprime_v : Prime v.asIdeal := Ideal.prime_of_isPrime v.ne_bot v.isPrime
    obtain ⟨q, hq_mem, hq_assoc⟩ :=
      UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hspan_ne hprime_v.irreducible hdvd
    rcases hq_assoc with ⟨w, hw⟩
    rw [Ideal.isUnit_iff.mp w.isUnit, Ideal.mul_top] at hw
    dsimp only
    rwa [hw]
  exact Set.Finite.of_finite_image (M.finite_toSet.subset hsub) hinj

/-- Helper: product of pairwise coprime ideals equals their infimum. -/
private lemma ideal_prod_eq_iInf {O : Type*} [CommRing O] {ι : Type*}
    (A : Finset ι) (f : ι → Ideal O)
    (hcop : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → IsCoprime (f i) (f j)) :
    ∏ i ∈ A, f i = ⨅ i ∈ A, f i := by
  classical
  induction A using Finset.induction_on with
  | empty => simp [Ideal.one_eq_top]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.iInf_insert, ih (fun i hi j hj =>
      hcop i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj))]
    have hcop_prod : IsCoprime (f a) (∏ i ∈ s, f i) :=
      IsCoprime.prod_right fun i hi => hcop a (Finset.mem_insert_self a s) i
        (Finset.mem_insert_of_mem hi) (fun h => ha (h ▸ hi))
    rw [ih (fun i hi j hj =>
      hcop i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj))] at hcop_prod
    exact Ideal.mul_eq_inf_of_isCoprime hcop_prod

/-- Helper: in any commutative ring, `(I ⊓ J) ⊔ K = (I ⊔ K) ⊓ (J ⊔ K)` when `IsCoprime I J`. -/
private lemma inf_sup_of_isCoprime {R : Type*} [CommRing R] {I J K : Ideal R}
    (hcop : IsCoprime I J) : (I ⊓ J) ⊔ K = (I ⊔ K) ⊓ (J ⊔ K) := by
  apply le_antisymm
  · exact sup_le (le_inf (inf_le_left.trans le_sup_left) (inf_le_right.trans le_sup_left))
      (le_inf le_sup_right le_sup_right)
  · intro x hx
    rw [Ideal.isCoprime_iff_sup_eq] at hcop
    have h1 : (1 : R) ∈ I ⊔ J := by rw [hcop]; trivial
    rcases Submodule.mem_sup.mp h1 with ⟨a, ha, b, hb, hab⟩
    rcases Submodule.mem_sup.mp hx.1 with ⟨i1, hi1, k1, hk1, hEq1⟩
    rcases Submodule.mem_sup.mp hx.2 with ⟨j2, hj2, k2, hk2, hEq2⟩
    have hx_eq : x = (b * i1 + a * j2) + (b * k1 + a * k2) := by
      have h1' : b * x = b * i1 + b * k1 := by rw [← hEq1]; ring
      have h2' : a * x = a * j2 + a * k2 := by rw [← hEq2]; ring
      have hsum : (a + b) * x = x := by rw [hab, one_mul]
      linear_combination -hsum + h1' + h2'
    rw [hx_eq]
    refine Submodule.add_mem_sup ?_ (K.add_mem (K.mul_mem_left b hk1) (K.mul_mem_left a hk2))
    refine ⟨I.add_mem (I.mul_mem_left b hi1) (I.mul_mem_right j2 ha),
      J.add_mem (J.mul_mem_right i1 hb) (J.mul_mem_left a hj2)⟩

/-- Helper: `(⨅ i ∈ A, f i) ⊔ J = ⨅ i ∈ A, (f i ⊔ J)` when `{f i}` are pairwise coprime. -/
private lemma ideal_iInf_sup_distrib {O : Type*} [CommRing O] {ι : Type*}
    (A : Finset ι) (f : ι → Ideal O) (J : Ideal O)
    (hcop : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → IsCoprime (f i) (f j)) :
    (⨅ i ∈ A, f i) ⊔ J = ⨅ i ∈ A, (f i ⊔ J) := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.iInf_insert, Finset.iInf_insert]
    have hcop_s : IsCoprime (f a) (⨅ i ∈ s, f i) := by
      rw [← ideal_prod_eq_iInf s f (fun i hi j hj =>
        hcop i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj))]
      exact IsCoprime.prod_right fun i hi => hcop a (Finset.mem_insert_self a s) i
        (Finset.mem_insert_of_mem hi) (fun h => ha (h ▸ hi))
    rw [inf_sup_of_isCoprime hcop_s, ih (fun i hi j hj =>
      hcop i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj))]

/-- Helper: `finrank K (O ⧸ ⨅ v : S, v^e_v) = ∑ v ∈ S, e_v` via CRT. -/
private lemma finrank_quotient_iInf_heightOne [IsAlgClosed K] {O : Type*} [CommRing O]
    [IsDedekindDomain O] [Algebra K O] [Algebra (Polynomial K) O]
    [IsScalarTower K (Polynomial K) O] [Algebra.IsIntegral (Polynomial K) O]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum O))
    (e : IsDedekindDomain.HeightOneSpectrum O → ℕ) :
    Module.finrank K (O ⧸ ⨅ v : S, v.1.asIdeal ^ e v.1) = ∑ v ∈ S, e v := by
  have hpair_cop : Pairwise (Function.onFun IsCoprime fun v : S => v.1.asIdeal ^ e v.1) := by
    intro v1 v2 hne
    have hne' : v1.1.asIdeal ≠ v2.1.asIdeal :=
      fun h => hne (Subtype.ext (IsDedekindDomain.HeightOneSpectrum.ext h))
    have hcop1 : IsCoprime v1.1.asIdeal v2.1.asIdeal := by
      rw [Ideal.isCoprime_iff_sup_eq]
      by_contra hnt
      have h1 := v1.1.isMaximal.eq_of_le hnt le_sup_left
      have h2 := v2.1.isMaximal.eq_of_le hnt le_sup_right
      exact hne' (h1.trans h2.symm)
    exact (hcop1.pow_left).pow_right
  let eRing : (O ⧸ ⨅ v : S, v.1.asIdeal ^ e v.1) ≃+*
      ((v : S) → O ⧸ v.1.asIdeal ^ e v.1) :=
    Ideal.quotientInfRingEquivPiQuotient (fun v : S => v.1.asIdeal ^ e v.1) hpair_cop
  let eLin : (O ⧸ ⨅ v : S, v.1.asIdeal ^ e v.1) ≃ₗ[K]
      ((v : S) → O ⧸ v.1.asIdeal ^ e v.1) :=
    { toFun := eRing
      invFun := eRing.symm
      left_inv := eRing.left_inv
      right_inv := eRing.right_inv
      map_add' := eRing.map_add
      map_smul' := fun c x => by
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
        ext v
        simp only [RingHom.id_apply, Pi.smul_apply]
        have hsmul : c • Ideal.Quotient.mk (⨅ w : S, w.1.asIdeal ^ e w.1) r =
            Ideal.Quotient.mk (⨅ w : S, w.1.asIdeal ^ e w.1) (algebraMap K O c * r) := by
          rw [Algebra.smul_def]; rfl
        rw [hsmul]
        change Ideal.Quotient.mk (v.1.asIdeal ^ e v.1) (algebraMap K O c * r) =
          c • Ideal.Quotient.mk (v.1.asIdeal ^ e v.1) r
        rw [Algebra.smul_def, map_mul]; rfl }
  haveI : ∀ v : S, Module.Finite K (O ⧸ v.1.asIdeal ^ e v.1) :=
    fun v => (finite_and_finrank_quotient_heightOne_pow v.1 (e v.1)).1
  rw [eLin.finrank_eq, Module.finrank_pi_fintype]
  calc (∑ v : S, Module.finrank K (O ⧸ v.1.asIdeal ^ e v.1))
      = ∑ v : S, e v.1 :=
        Finset.sum_congr rfl fun v _ => (finite_and_finrank_quotient_heightOne_pow v.1 (e v.1)).2
    _ = ∑ v ∈ S, e v := Finset.sum_coe_sort S e

/-- Indicator `intOrdV v u` for places `v` lying over `(X) ⊂ K[T]`. -/
noncomputable def intOrdVOverX {O : Type*} [CommRing O] [IsDedekindDomain O]
    [Algebra (Polynomial K) O] (v : IsDedekindDomain.HeightOneSpectrum O) (u : O) : ℕ := by
  classical
  exact if algebraMap (Polynomial K) O X ∈ v.asIdeal then intOrdV v u else 0

/-- Indicator `ordV L v x` for places `v` lying over `(X) ⊂ K[T]`. -/
noncomputable def ordVOverX {O : Type*} [CommRing O] [IsDedekindDomain O]
    [Algebra (Polynomial K) O]
    (L : Type*) [Field L] [Algebra O L] [IsFractionRing O L]
    (v : IsDedekindDomain.HeightOneSpectrum O) (x : L) : ℤ := by
  classical
  exact if algebraMap (Polynomial K) O X ∈ v.asIdeal then ordV L v x else 0

/-- CRT dimension formulas for a nonzero principal ideal `(u)` in a Dedekind domain `O` integral
over `K[T]` (`K` algebraically closed). -/
lemma crt_finrank_span_and_sup [IsAlgClosed K] {O : Type*} [CommRing O] [IsDedekindDomain O]
    [Algebra K O] [Algebra (Polynomial K) O] [IsScalarTower K (Polynomial K) O]
    [Algebra.IsIntegral (Polynomial K) O]
    {u : O} (hu : u ≠ 0) (N : ℕ) (hN : ∀ v : IsDedekindDomain.HeightOneSpectrum O, intOrdV v u ≤ N) :
    Module.finrank K (O ⧸ Ideal.span ({u} : Set O)) =
      ∑ᶠ v : IsDedekindDomain.HeightOneSpectrum O, intOrdV v u ∧
    Module.finrank K (O ⧸ (Ideal.span ({u} : Set O) ⊔
      Ideal.span ({(algebraMap (Polynomial K) O X) ^ N} : Set O))) =
      ∑ᶠ v : IsDedekindDomain.HeightOneSpectrum O, intOrdVOverX (K := K) v u := by
  classical
  let S : Finset (IsDedekindDomain.HeightOneSpectrum O) := (intOrdV_finite_support hu).toFinset
  have hS_mem : ∀ v, v ∈ S ↔ intOrdV v u ≠ 0 := fun v => by simp [S]
  have hspan_ne : Ideal.span ({u} : Set O) ≠ 0 := Ideal.span_singleton_eq_bot.not.mpr hu
  have hfact_prod : Ideal.span ({u} : Set O) = ∏ v ∈ S, v.asIdeal ^ intOrdV v u := by
    have hfp := (Ideal.finprod_heightOneSpectrum_factorization hspan_ne).symm
    rw [hfp]
    have hmax_eq : ∀ v : IsDedekindDomain.HeightOneSpectrum O,
        v.maxPowDividing (Ideal.span ({u} : Set O)) = v.asIdeal ^ intOrdV v u := by
      intro v
      simp [IsDedekindDomain.HeightOneSpectrum.maxPowDividing, intOrdV, hu]
    simp_rw [hmax_eq]
    rw [finprod_eq_prod_of_mulSupport_subset _ (s := S)]
    intro v hv
    rw [Function.mem_mulSupport] at hv
    rw [Finset.mem_coe, hS_mem]
    intro h0; exact hv (by rw [h0, pow_zero, Ideal.one_eq_top])
  have hcop_S : ∀ v1 ∈ S, ∀ v2 ∈ S, v1 ≠ v2 →
      IsCoprime (v1.asIdeal ^ intOrdV v1 u) (v2.asIdeal ^ intOrdV v2 u) := by
    intro v1 _ v2 _ hne
    have hne' : v1.asIdeal ≠ v2.asIdeal := fun h => hne (IsDedekindDomain.HeightOneSpectrum.ext h)
    have hcop1 : IsCoprime v1.asIdeal v2.asIdeal := by
      rw [Ideal.isCoprime_iff_sup_eq]
      by_contra hnt
      have h1 := v1.isMaximal.eq_of_le hnt le_sup_left
      have h2 := v2.isMaximal.eq_of_le hnt le_sup_right
      exact hne' (h1.trans h2.symm)
    exact (hcop1.pow_left).pow_right
  have hspan_inf : Ideal.span ({u} : Set O) = ⨅ v : S, v.1.asIdeal ^ intOrdV v.1 u := by
    rw [hfact_prod, ideal_prod_eq_iInf S (fun v => v.asIdeal ^ intOrdV v u) hcop_S, iInf_subtype']
  set T : O := algebraMap (Polynomial K) O X
  let ST : Finset (IsDedekindDomain.HeightOneSpectrum O) := S.filter fun v => T ∈ v.asIdeal
  have hsup_inf : Ideal.span ({u} : Set O) ⊔ Ideal.span ({T ^ N} : Set O) =
      ⨅ v : ST, v.1.asIdeal ^ intOrdV v.1 u := by
    rw [hfact_prod, ideal_prod_eq_iInf S (fun v => v.asIdeal ^ intOrdV v u) hcop_S,
      ideal_iInf_sup_distrib S (fun v => v.asIdeal ^ intOrdV v u) (Ideal.span ({T ^ N} : Set O)) hcop_S]
    have hterm : ∀ v ∈ S, v.asIdeal ^ intOrdV v u ⊔ Ideal.span ({T ^ N} : Set O) =
        if T ∈ v.asIdeal then v.asIdeal ^ intOrdV v u else ⊤ := by
      intro v _
      split_ifs with hTv
      · refine sup_eq_left.mpr ((Ideal.span_singleton_le_iff_mem _).mpr ?_)
        exact Ideal.pow_le_pow_right (hN v) (Ideal.pow_mem_pow hTv N)
      · have hcop1 : IsCoprime v.asIdeal (Ideal.span ({T} : Set O)) := by
          rw [Ideal.isCoprime_iff_sup_eq]
          by_contra hnt
          have hEq := v.isMaximal.eq_of_le hnt le_sup_left
          exact hTv (by rw [hEq]; exact Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton T)))
        have hcop2 : IsCoprime (v.asIdeal ^ intOrdV v u) (Ideal.span ({T} : Set O) ^ N) :=
          (hcop1.pow_left).pow_right
        rw [Ideal.span_singleton_pow] at hcop2
        exact Ideal.isCoprime_iff_sup_eq.mp hcop2
    apply le_antisymm
    · refine le_iInf fun v => ?_
      have hvS : v.1 ∈ S := (Finset.mem_filter.mp v.2).1
      have hvT : T ∈ v.1.asIdeal := (Finset.mem_filter.mp v.2).2
      have hle : (⨅ w ∈ S, w.asIdeal ^ intOrdV w u ⊔ Ideal.span ({T ^ N} : Set O)) ≤
          v.1.asIdeal ^ intOrdV v.1 u ⊔ Ideal.span ({T ^ N} : Set O) := iInf₂_le v.1 hvS
      rw [hterm v.1 hvS, if_pos hvT] at hle
      exact hle
    · refine le_iInf₂ fun v hvS => ?_
      rw [hterm v hvS]
      split_ifs with hTv
      · exact iInf_le (fun w : ST => w.1.asIdeal ^ intOrdV w.1 u) ⟨v, Finset.mem_filter.mpr ⟨hvS, hTv⟩⟩
      · exact le_top
  refine ⟨?_, ?_⟩
  · rw [hspan_inf, finrank_quotient_iInf_heightOne S (fun v => intOrdV v u),
      finsum_eq_sum_of_support_subset _ (s := S) fun v hv => by
        rw [Function.mem_support] at hv; exact Finset.mem_coe.mpr ((hS_mem v).mpr hv)]
  · rw [hsup_inf, finrank_quotient_iInf_heightOne ST (fun v => intOrdV v u),
      finsum_eq_sum_of_support_subset _ (s := ST)]
    · refine Finset.sum_congr rfl fun v hv => ?_
      have hTv : algebraMap (Polynomial K) O X ∈ v.asIdeal := (Finset.mem_filter.mp hv).2
      simp [intOrdVOverX, hTv]
    · intro v hv
      rw [Function.mem_support] at hv
      rw [Finset.mem_coe, Finset.mem_filter]
      by_cases hTv : algebraMap (Polynomial K) O X ∈ v.asIdeal
      · simp only [intOrdVOverX, if_pos hTv] at hv
        exact ⟨(hS_mem v).mpr hv, hTv⟩
      · simp only [intOrdVOverX, if_neg hTv] at hv
        exact absurd rfl hv

/-- Smith Normal Form dimension formulas for a nonzero `u ∈ O` where `O` is a finite free
`K[T]`-module (and domain): relates `finrank K (O ⧸ (u))` to `deg(norm u)` and
`finrank K (O ⧸ ((u) ⊔ (T^N)))` to `ord_T(norm u)`. -/
lemma snf_finrank_span_and_sup {O : Type*} [CommRing O] [IsDomain O]
    [Algebra K O] [Algebra (Polynomial K) O] [IsScalarTower K (Polynomial K) O]
    [Module.Finite (Polynomial K) O] [Module.Free (Polynomial K) O]
    {u : O} (hu : u ≠ 0) (N : ℕ) (hN : (Algebra.norm (Polynomial K) u).natDegree ≤ N) :
    Module.finrank K (O ⧸ Ideal.span ({u} : Set O)) = (Algebra.norm (Polynomial K) u).natDegree ∧
    Module.finrank K (O ⧸ (Ideal.span ({u} : Set O) ⊔
      Ideal.span ({(algebraMap (Polynomial K) O X) ^ N} : Set O))) =
      polyOrdX (Algebra.norm (Polynomial K) u) := by
  classical
  -- Choose a finite `K[T]`-basis of `O`.
  let ι := Module.Free.ChooseBasisIndex (Polynomial K) O
  haveI : Fintype ι := Fintype.ofFinite ι
  let bO : Module.Basis ι (Polynomial K) O := Module.Free.chooseBasis (Polynomial K) O
  let N_u : Submodule (Polynomial K) O := (Ideal.span ({u} : Set O)).restrictScalars (Polynomial K)
  -- Multiplication by `u` gives a `K[T]`-linear equivalence `O ≃ₗ[K[T]] N_u`.
  let mulU : O ≃ₗ[Polynomial K] N_u :=
    { toFun := fun x => ⟨u * x, Ideal.mul_mem_right x _ (Ideal.subset_span (Set.mem_singleton u))⟩
      invFun := fun y => (Ideal.mem_span_singleton.mp y.2).choose
      left_inv := fun x => by
        have hspec := (Ideal.mem_span_singleton.mp
          (Ideal.mul_mem_right x (Ideal.span ({u} : Set O)) (Ideal.subset_span (Set.mem_singleton u)))).choose_spec
        exact mul_left_cancel₀ hu hspec.symm
      right_inv := fun y => by
        ext
        exact (Ideal.mem_span_singleton.mp y.2).choose_spec.symm
      map_add' := fun x y => by ext; simp [mul_add]
      map_smul' := fun p x => by
        ext
        simp only [RingHom.id_apply, SetLike.val_smul, Algebra.smul_def]
        ring }
  obtain ⟨m, snf⟩ := Submodule.smithNormalForm bO N_u
  have hm_eq : m = Fintype.card ι := by
    have h1 := Module.finrank_eq_card_basis bO
    have h2 := Module.finrank_eq_card_basis snf.bN
    rw [Fintype.card_fin] at h2
    rw [← h2, ← h1, ← mulU.finrank_eq]
  -- `snf.f : Fin m ↪ ι` is a bijection.
  have hf_bij : Function.Bijective snf.f :=
    (Fintype.bijective_iff_injective_and_card snf.f).mpr ⟨snf.f.injective, by rw [Fintype.card_fin, hm_eq]⟩
  let fEquiv : Fin m ≃ ι := Equiv.ofBijective snf.f hf_bij
  let bM' : Module.Basis (Fin m) (Polynomial K) O := snf.bM.reindex fEquiv.symm
  have hbM'_apply : ∀ i : Fin m, bM' i = snf.bM (snf.f i) := fun i => by
    simp [bM', fEquiv]
  -- Diagonal map `eDiag : O →ₗ[K[T]] O` sending `bM' i ↦ snf.a i • bM' i = ↑(snf.bN i)`.
  let eDiagEquiv : O ≃ₗ[Polynomial K] N_u := bM'.equiv snf.bN (Equiv.refl (Fin m))
  let eDiag : O →ₗ[Polynomial K] O := N_u.subtype.comp eDiagEquiv.toLinearMap
  have heDiag_apply : ∀ i : Fin m, eDiag (bM' i) = snf.a i • bM' i := fun i => by
    have h1 : eDiagEquiv (bM' i) = snf.bN i := by
      simp [eDiagEquiv]
    change (eDiagEquiv (bM' i) : O) = snf.a i • bM' i
    rw [h1, snf.snf i, hbM'_apply i]
  let g : O ≃ₗ[Polynomial K] O := mulU.trans eDiagEquiv.symm
  have hcomp : Algebra.lmul (Polynomial K) O u = eDiag.comp g.toLinearMap := by
    ext x
    change u * x = (eDiagEquiv (eDiagEquiv.symm (mulU x)) : O)
    rw [LinearEquiv.apply_symm_apply]
    rfl
  have hdet_eDiag : LinearMap.det eDiag = ∏ i : Fin m, snf.a i := by
    rw [← LinearMap.det_toMatrix bM']
    have hmat : LinearMap.toMatrix bM' bM' eDiag = Matrix.diagonal snf.a := by
      ext i j
      rw [LinearMap.toMatrix_apply, heDiag_apply, map_smul, bM'.repr_self, Finsupp.smul_apply,
        Finsupp.single_apply, Matrix.diagonal_apply]
      by_cases h : i = j
      · subst h; simp
      · simp [h, Ne.symm h]
    rw [hmat, Matrix.det_diagonal]
  have hnorm_assoc : Associated (∏ i : Fin m, snf.a i) (Algebra.norm (Polynomial K) u) := by
    have hdet_eq : Algebra.norm (Polynomial K) u = (∏ i : Fin m, snf.a i) * LinearMap.det g.toLinearMap := by
      rw [Algebra.norm_apply, hcomp, LinearMap.det_comp, hdet_eDiag]
    have hg_unit : IsUnit (LinearMap.det g.toLinearMap) := by
      refine IsUnit.of_mul_eq_one (LinearMap.det g.symm.toLinearMap) ?_
      rw [← LinearMap.det_comp]
      have hid : g.toLinearMap.comp g.symm.toLinearMap = LinearMap.id := by
        ext x; simp
      rw [hid, LinearMap.det_id]
    rcases hg_unit with ⟨unit_g, hunit_g⟩
    exact ⟨unit_g, by rw [hunit_g, hdet_eq]⟩
  have ha_ne : ∀ i : Fin m, snf.a i ≠ 0 := by
    intro i h0
    have hzero : (snf.bN i : O) = 0 := by rw [snf.snf i, h0, zero_smul]
    exact snf.bN.ne_zero i (Subtype.ext hzero)
  have hprod_ne : (∏ i : Fin m, snf.a i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => ha_ne i
  have hnorm_deg : (Algebra.norm (Polynomial K) u).natDegree = ∑ i : Fin m, (snf.a i).natDegree := by
    have hdeg_assoc : (∏ i : Fin m, snf.a i).natDegree = (Algebra.norm (Polynomial K) u).natDegree := by
      rcases hnorm_assoc with ⟨w, hw⟩
      rw [← hw]
      rcases Polynomial.isUnit_iff.mp w.isUnit with ⟨c, hc, hwc⟩
      rw [← hwc, natDegree_mul_C (isUnit_iff_ne_zero.mp hc)]
    rw [← hdeg_assoc, Polynomial.natDegree_prod _ _ fun i _ => ha_ne i]
  have hnorm_ord : polyOrdX (Algebra.norm (Polynomial K) u) = ∑ i : Fin m, polyOrdX (snf.a i) := by
    rw [← polyOrdX_of_associated hnorm_assoc]
    have haux : ∀ (s : Finset (Fin m)), (∀ i ∈ s, snf.a i ≠ 0) →
        polyOrdX (∏ i ∈ s, snf.a i) = ∑ i ∈ s, polyOrdX (snf.a i) := by
      intro s hs
      induction s using Finset.induction_on with
      | empty => simp [polyOrdX]
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha,
          polyOrdX_mul (hs a (Finset.mem_insert_self a s))
            (Finset.prod_ne_zero_iff.mpr fun i hi => hs i (Finset.mem_insert_of_mem hi)),
          ih fun i hi => hs i (Finset.mem_insert_of_mem hi)]
    exact haux Finset.univ fun i _ => ha_ne i
  -- Use `bM'` to build `K`-linear equivalences for both quotients!
  -- Coordinate characterization of `N_u` and `N_u ⊔ (T^N)`.
  have hmem_Nu : ∀ x : O, x ∈ Ideal.span ({u} : Set O) ↔ ∀ i : Fin m, snf.a i ∣ bM'.repr x i := by
    intro x
    change x ∈ N_u ↔ ∀ i : Fin m, snf.a i ∣ bM'.repr x i
    constructor
    · intro hx i
      let y : N_u := ⟨x, hx⟩
      have hy : x = ∑ j : Fin m, (snf.bN.repr y j) • (snf.a j • bM' j) := by
        have hsum := snf.bN.sum_repr y
        have hval := congrArg Subtype.val hsum
        simp only [AddSubmonoidClass.coe_finset_sum, SetLike.val_smul] at hval
        change (y : O) = _
        rw [← hval]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [snf.snf j, hbM'_apply j]
      have hcoord : bM'.repr x i = snf.bN.repr y i * snf.a i := by
        conv_lhs => rw [hy]
        simp only [map_sum, map_smul, Finsupp.coe_finset_sum, Finset.sum_apply,
          Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, bM'.repr_self, Finsupp.single_apply]
        rw [Finset.sum_eq_single i]
        · simp [mul_comm]
        · intro j _ hji; simp [hji]
        · intro h; exact absurd (Finset.mem_univ i) h
      exact ⟨snf.bN.repr y i, by rw [hcoord, mul_comm]⟩
    · intro hdvd
      choose q hq using hdvd
      have hx_eq : x = ∑ i : Fin m, q i • (snf.bN i : O) := by
        conv_lhs => rw [← bM'.sum_repr x]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hq i, mul_comm, mul_smul, snf.snf i, hbM'_apply i]
      rw [hx_eq]
      exact N_u.sum_mem fun i _ => N_u.smul_mem (q i) (snf.bN i).2
  -- Part 1: `O ⧸ (u) ≃ₗ[K] (i : Fin m) → K[T] ⧸ (snf.a i)`.
  let proj1 : O →ₗ[K] ((i : Fin m) → Polynomial K ⧸ Ideal.span ({snf.a i} : Set (Polynomial K))) :=
    { toFun := fun x i => Ideal.Quotient.mk (Ideal.span ({snf.a i} : Set (Polynomial K))) (bM'.repr x i)
      map_add' := fun x y => by ext i; simp [map_add]
      map_smul' := fun c x => by
        ext i
        simp only [RingHom.id_apply, Pi.smul_apply]
        have hrepr : bM'.repr (c • x) i = C c * bM'.repr x i := by
          have : c • x = (C c : Polynomial K) • x := by
            rw [Algebra.smul_def, Algebra.smul_def, IsScalarTower.algebraMap_apply K (Polynomial K) O]; rfl
          rw [this, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
        rw [hrepr, ← Polynomial.smul_eq_C_mul]
        rfl }
  have hproj1_surj : Function.Surjective proj1 := by
    intro y
    choose r hr using fun i => Ideal.Quotient.mk_surjective (y i)
    refine ⟨∑ i : Fin m, r i • bM' i, ?_⟩
    ext i
    simp only [proj1, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul,
      Finset.sum_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, bM'.repr_self,
      Finsupp.single_apply]
    rw [Finset.sum_eq_single i]
    · simp [hr i]
    · intro j _ hji; simp [hji]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hproj1_ker : LinearMap.ker proj1 = (Ideal.span ({u} : Set O)).restrictScalars K := by
    ext x
    rw [LinearMap.mem_ker, funext_iff]
    change (∀ i : Fin m, Ideal.Quotient.mk (Ideal.span ({snf.a i} : Set (Polynomial K))) (bM'.repr x i) = 0) ↔
      x ∈ Ideal.span ({u} : Set O)
    rw [hmem_Nu x]
    simp_rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  have hfin1 : Module.finrank K (O ⧸ Ideal.span ({u} : Set O)) =
      (Algebra.norm (Polynomial K) u).natDegree := by
    let e1 : (O ⧸ Ideal.span ({u} : Set O)) ≃ₗ[K]
        ((i : Fin m) → Polynomial K ⧸ Ideal.span ({snf.a i} : Set (Polynomial K))) :=
      (Submodule.quotEquivOfEq _ _ hproj1_ker.symm).trans (proj1.quotKerEquivOfSurjective hproj1_surj)
    haveI : ∀ i : Fin m, Module.Finite K (Polynomial K ⧸ Ideal.span ({snf.a i} : Set (Polynomial K))) :=
      fun i => Module.Finite.of_basis (AdjoinRoot.powerBasis (ha_ne i)).basis
    rw [e1.finrank_eq, Module.finrank_pi_fintype, hnorm_deg]
    refine Finset.sum_congr rfl fun i _ => finrank_quotient_span_poly (ha_ne i)
  -- Part 2: `O ⧸ ((u) ⊔ (T^N)) ≃ₗ[K] (i : Fin m) → K[T] ⧸ ((snf.a i) ⊔ (X^N))`.
  set T : O := algebraMap (Polynomial K) O X
  let I2 (i : Fin m) : Ideal (Polynomial K) :=
    Ideal.span ({snf.a i} : Set (Polynomial K)) ⊔ Ideal.span ({X ^ N} : Set (Polynomial K))
  have hmem_sup : ∀ x : O, x ∈ Ideal.span ({u} : Set O) ⊔ Ideal.span ({T ^ N} : Set O) ↔
      ∀ i : Fin m, bM'.repr x i ∈ I2 i := by
    intro x
    constructor
    · intro hx i
      rcases Submodule.mem_sup.mp hx with ⟨a, ha, b, hb, rfl⟩
      rw [map_add, Finsupp.coe_add, Pi.add_apply]
      refine Submodule.add_mem_sup ?_ ?_
      · exact Ideal.mem_span_singleton.mpr ((hmem_Nu a).mp ha i)
      · rcases Ideal.mem_span_singleton.mp hb with ⟨c, rfl⟩
        have hTN : T ^ N * c = (X ^ N : Polynomial K) • c := by
          rw [Algebra.smul_def, map_pow]
        rw [hTN, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
        exact Ideal.mem_span_singleton.mpr ⟨bM'.repr c i, rfl⟩
    · intro hcoord
      have hdecomp : ∀ i : Fin m, ∃ q1 q2 : Polynomial K,
          bM'.repr x i = snf.a i * q1 + X ^ N * q2 := by
        intro i
        rcases Submodule.mem_sup.mp (hcoord i) with ⟨p1, hp1, p2, hp2, heq⟩
        rcases Ideal.mem_span_singleton.mp hp1 with ⟨q1, rfl⟩
        rcases Ideal.mem_span_singleton.mp hp2 with ⟨q2, rfl⟩
        exact ⟨q1, q2, heq.symm⟩
      choose q1 q2 hq using hdecomp
      let a : O := ∑ i : Fin m, (snf.a i * q1 i) • bM' i
      let b : O := ∑ i : Fin m, (X ^ N * q2 i) • bM' i
      have hx_eq : x = a + b := by
        conv_lhs => rw [← bM'.sum_repr x]
        simp only [a, b, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => by rw [hq i, add_smul]
      rw [hx_eq]
      refine Submodule.add_mem_sup ?_ ?_
      · rw [hmem_Nu]
        intro i
        simp only [a, map_sum, map_smul, Finsupp.coe_finset_sum, Finset.sum_apply,
          Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, bM'.repr_self, Finsupp.single_apply]
        rw [Finset.sum_eq_single i]
        · simp only [ite_true, mul_one]; exact ⟨q1 i, rfl⟩
        · intro j _ hji; simp [hji]
        · intro h; exact absurd (Finset.mem_univ i) h
      · have hb_eq : b = T ^ N * ∑ i : Fin m, q2 i • bM' i := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [mul_smul, Algebra.smul_def, map_pow]
        rw [hb_eq]
        exact Ideal.mem_span_singleton.mpr ⟨_, rfl⟩
  let proj2 : O →ₗ[K] ((i : Fin m) → Polynomial K ⧸ I2 i) :=
    { toFun := fun x i => Ideal.Quotient.mk (I2 i) (bM'.repr x i)
      map_add' := fun x y => by ext i; simp [map_add]
      map_smul' := fun c x => by
        ext i
        simp only [RingHom.id_apply, Pi.smul_apply]
        have hrepr : bM'.repr (c • x) i = C c * bM'.repr x i := by
          have : c • x = (C c : Polynomial K) • x := by
            rw [Algebra.smul_def, Algebra.smul_def, IsScalarTower.algebraMap_apply K (Polynomial K) O]; rfl
          rw [this, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
        rw [hrepr, ← Polynomial.smul_eq_C_mul]
        rfl }
  have hproj2_surj : Function.Surjective proj2 := by
    intro y
    choose r hr using fun i => Ideal.Quotient.mk_surjective (y i)
    refine ⟨∑ i : Fin m, r i • bM' i, ?_⟩
    ext i
    simp only [proj2, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul,
      Finset.sum_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, bM'.repr_self,
      Finsupp.single_apply]
    rw [Finset.sum_eq_single i]
    · simp [hr i]
    · intro j _ hji; simp [hji]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hproj2_ker : LinearMap.ker proj2 =
      (Ideal.span ({u} : Set O) ⊔ Ideal.span ({T ^ N} : Set O)).restrictScalars K := by
    ext x
    rw [LinearMap.mem_ker, funext_iff]
    change (∀ i : Fin m, Ideal.Quotient.mk (I2 i) (bM'.repr x i) = 0) ↔
      x ∈ Ideal.span ({u} : Set O) ⊔ Ideal.span ({T ^ N} : Set O)
    simp_rw [Ideal.Quotient.eq_zero_iff_mem]
    exact (hmem_sup x).symm
  have hfin2 : Module.finrank K (O ⧸ (Ideal.span ({u} : Set O) ⊔ Ideal.span ({T ^ N} : Set O))) =
      polyOrdX (Algebra.norm (Polynomial K) u) := by
    let e2 : (O ⧸ (Ideal.span ({u} : Set O) ⊔ Ideal.span ({T ^ N} : Set O))) ≃ₗ[K]
        ((i : Fin m) → Polynomial K ⧸ I2 i) :=
      (Submodule.quotEquivOfEq _ _ hproj2_ker.symm).trans (proj2.quotKerEquivOfSurjective hproj2_surj)
    have hI2_eq : ∀ i : Fin m, I2 i = Ideal.span ({X ^ polyOrdX (snf.a i)} : Set (Polynomial K)) := by
      intro i
      have hord_le : polyOrdX (snf.a i) ≤ N := by
        have h1 : polyOrdX (snf.a i) ≤ (snf.a i).natDegree := by
          have hdvd : X ^ polyOrdX (snf.a i) ∣ snf.a i := by
            simpa [polyOrdX] using Polynomial.pow_rootMultiplicity_dvd (snf.a i) 0
          have hle := Polynomial.natDegree_le_of_dvd hdvd (ha_ne i)
          simpa using hle
        have h2 : (snf.a i).natDegree ≤ ∑ j : Fin m, (snf.a j).natDegree :=
          Finset.single_le_sum (f := fun j => (snf.a j).natDegree) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        omega
      change Ideal.span ({snf.a i} : Set (Polynomial K)) ⊔ Ideal.span ({X ^ N} : Set (Polynomial K)) = _
      rw [span_sup_X_pow_eq (snf.a i) (ha_ne i) N, min_eq_left hord_le]
    haveI : ∀ i : Fin m, Module.Finite K (Polynomial K ⧸ I2 i) := fun i => by
      rw [hI2_eq i]
      exact Module.Finite.of_basis (AdjoinRoot.powerBasis (pow_ne_zero _ Polynomial.X_ne_zero)).basis
    rw [e2.finrank_eq, Module.finrank_pi_fintype, hnorm_ord]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hI2_eq i, finrank_quotient_span_poly (pow_ne_zero _ Polynomial.X_ne_zero), natDegree_X_pow]
  exact ⟨hfin1, hfin2⟩

/-- The `T`-adic order of a rational function `f ∈ RatFunc K`: `polyOrdX f.num - polyOrdX f.denom`. -/
noncomputable def ratOrdX (f : RatFunc K) : ℤ :=
  (polyOrdX f.num : ℤ) - (polyOrdX f.denom : ℤ)

lemma ratOrdX_algebraMap (p : Polynomial K) :
    ratOrdX (algebraMap (Polynomial K) (RatFunc K) p) = (polyOrdX p : ℤ) := by
  have h1 : (algebraMap (Polynomial K) (RatFunc K) p).num = p := RatFunc.num_algebraMap p
  have h2 : (algebraMap (Polynomial K) (RatFunc K) p).denom = 1 := RatFunc.denom_algebraMap p
  simp [ratOrdX, h1, h2, polyOrdX]

lemma ratOrdX_div {p q : Polynomial K} (hp : p ≠ 0) (hq : q ≠ 0) :
    ratOrdX (algebraMap (Polynomial K) (RatFunc K) p /
      algebraMap (Polynomial K) (RatFunc K) q) = (polyOrdX p : ℤ) - (polyOrdX q : ℤ) := by
  set f := algebraMap (Polynomial K) (RatFunc K) p / algebraMap (Polynomial K) (RatFunc K) q
  have hcross : f.num * q = f.denom * p := by
    have h1 : algebraMap (Polynomial K) (RatFunc K) f.num /
        algebraMap (Polynomial K) (RatFunc K) f.denom =
        algebraMap (Polynomial K) (RatFunc K) p /
        algebraMap (Polynomial K) (RatFunc K) q := RatFunc.num_div_denom f
    have hd1 : algebraMap (Polynomial K) (RatFunc K) f.denom ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (RatFunc.denom_ne_zero f)
    have hd2 : algebraMap (Polynomial K) (RatFunc K) q ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hq
    have hmul : algebraMap (Polynomial K) (RatFunc K) (f.num * q) =
        algebraMap (Polynomial K) (RatFunc K) (f.denom * p) := by
      rw [map_mul, map_mul, mul_comm (algebraMap (Polynomial K) (RatFunc K) f.denom)]
      exact (div_eq_div_iff hd1 hd2).mp h1
    exact IsFractionRing.injective (Polynomial K) (RatFunc K) hmul
  have hfnum_ne : f.num ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hcross
    exact mul_ne_zero (RatFunc.denom_ne_zero f) hp hcross.symm
  have hord := congrArg polyOrdX hcross
  rw [polyOrdX_mul hfnum_ne hq, polyOrdX_mul (RatFunc.denom_ne_zero f) hp] at hord
  simp only [ratOrdX]
  omega

/-- Master valuation-sum identities for the integral closure `O` of `K[T]` in a finite separable
extension `L / RatFunc K` over an algebraically closed field `K`:
1. `∑' v, ordV L v x = RatFunc.intDegree (Algebra.norm (RatFunc K) x)`
2. `∑' v, (if T ∈ v then ordV L v x else 0) = ratOrdX (Algebra.norm (RatFunc K) x)`. -/
theorem sum_ordV_eq_norm_bounds [IsAlgClosed K]
    (L : Type*) [Field L]
    [Algebra (RatFunc K) L] [Algebra (Polynomial K) L] [IsScalarTower (Polynomial K) (RatFunc K) L]
    [Algebra K L] [IsScalarTower K (Polynomial K) L]
    [FiniteDimensional (RatFunc K) L] [Algebra.IsSeparable (RatFunc K) L]
    (x : L) (hx : x ≠ 0) :
    let O := integralClosure (Polynomial K) L
    haveI : IsDedekindDomain O :=
      IsIntegralClosure.isDedekindDomain (Polynomial K) (RatFunc K) L O
    haveI : IsFractionRing O L :=
      IsIntegralClosure.isFractionRing_of_finite_extension (Polynomial K) (RatFunc K) L O
    (∑ᶠ v : IsDedekindDomain.HeightOneSpectrum O, ordV L v x =
      RatFunc.intDegree (Algebra.norm (RatFunc K) x)) ∧
    (∑ᶠ v : IsDedekindDomain.HeightOneSpectrum O, ordVOverX (K := K) L v x =
      ratOrdX (Algebra.norm (RatFunc K) x)) := by
  classical
  let O := integralClosure (Polynomial K) L
  haveI : IsDedekindDomain O :=
    IsIntegralClosure.isDedekindDomain (Polynomial K) (RatFunc K) L O
  haveI : IsFractionRing O L :=
    IsIntegralClosure.isFractionRing_of_finite_extension (Polynomial K) (RatFunc K) L O
  haveI : IsNoetherian (Polynomial K) O :=
    IsIntegralClosure.isNoetherian (Polynomial K) (RatFunc K) L O
  haveI : Module.Finite (Polynomial K) O := Module.IsNoetherian.finite (Polynomial K) O
  have hpoly_inj : Function.Injective (algebraMap (Polynomial K) O) := by
    intro p q hpq
    have hL : algebraMap (Polynomial K) L p = algebraMap (Polynomial K) L q := by
      rw [IsScalarTower.algebraMap_apply (Polynomial K) O L p,
        IsScalarTower.algebraMap_apply (Polynomial K) O L q, hpq]
    rw [IsScalarTower.algebraMap_apply (Polynomial K) (RatFunc K) L p,
      IsScalarTower.algebraMap_apply (Polynomial K) (RatFunc K) L q] at hL
    exact IsFractionRing.injective (Polynomial K) (RatFunc K)
      ((algebraMap (RatFunc K) L).injective hL)
  haveI : FaithfulSMul (Polynomial K) O :=
    (faithfulSMul_iff_algebraMap_injective (Polynomial K) O).mpr hpoly_inj
  haveI : Module.IsTorsionFree (Polynomial K) O :=
    ⟨fun r hr x y hxy => by
      have hmul : algebraMap (Polynomial K) O r * x = algebraMap (Polynomial K) O r * y := by
        simpa [Algebra.smul_def] using hxy
      have hr0 : algebraMap (Polynomial K) O r ≠ 0 :=
        (map_ne_zero_iff _ hpoly_inj).mpr hr.ne_zero
      exact mul_left_cancel₀ hr0 hmul⟩
  haveI : Module.Free (Polynomial K) O := Module.free_of_finite_type_torsion_free'
  haveI : Algebra.IsIntegral (Polynomial K) O := ⟨fun y =>
    IsIntegral.tower_bot (R := Polynomial K) (A := O) (B := L)
      (Subtype.val_injective) y.2⟩
  have hint_case : ∀ u : O, u ≠ 0 →
      (∑ᶠ v : IsDedekindDomain.HeightOneSpectrum O, (intOrdV v u : ℤ)) =
        ((Algebra.norm (Polynomial K) u).natDegree : ℤ) ∧
      (∑ᶠ v : IsDedekindDomain.HeightOneSpectrum O, (intOrdVOverX (K := K) v u : ℤ)) =
        (polyOrdX (Algebra.norm (Polynomial K) u) : ℤ) := by
    intro u hu
    set N := max (Algebra.norm (Polynomial K) u).natDegree
      (∑ᶠ v : IsDedekindDomain.HeightOneSpectrum O, intOrdV v u)
    let S := (intOrdV_finite_support hu).toFinset
    have hS_supp : Function.support (fun v : IsDedekindDomain.HeightOneSpectrum O => intOrdV v u) ⊆ S := by
      intro v hv
      rw [Function.mem_support] at hv
      exact Finset.mem_coe.mpr (by simp [S, hv])
    have hN_ord : ∀ v : IsDedekindDomain.HeightOneSpectrum O, intOrdV v u ≤ N := by
      intro v
      refine le_trans ?_ (le_max_right _ _)
      rw [finsum_eq_sum_of_support_subset _ hS_supp]
      by_cases hv : v ∈ S
      · exact Finset.single_le_sum (f := fun w => intOrdV w u) (fun _ _ => Nat.zero_le _) hv
      · have h0 : intOrdV v u = 0 := by_contra fun hne => hv (by simp [S, hne])
        omega
    have ⟨hcrt1, hcrt2⟩ := crt_finrank_span_and_sup (K := K) hu N hN_ord
    have ⟨hsnf1, hsnf2⟩ := snf_finrank_span_and_sup (K := K) hu N (le_max_left _ _)
    have h1N : (∑ᶠ v : IsDedekindDomain.HeightOneSpectrum O, intOrdV v u) =
        (Algebra.norm (Polynomial K) u).natDegree := hcrt1.symm.trans hsnf1
    have h2N : (∑ᶠ v : IsDedekindDomain.HeightOneSpectrum O, intOrdVOverX (K := K) v u) =
        polyOrdX (Algebra.norm (Polynomial K) u) := hcrt2.symm.trans hsnf2
    have hcast1 : (∑ᶠ v : IsDedekindDomain.HeightOneSpectrum O, (intOrdV v u : ℤ)) =
        ((∑ᶠ v : IsDedekindDomain.HeightOneSpectrum O, intOrdV v u : ℕ) : ℤ) := by
      rw [finsum_eq_sum_of_support_subset _ (s := S) (fun v hv => by
            rw [Function.mem_support] at hv; exact Finset.mem_coe.mpr (by simp [S, Nat.cast_ne_zero.mp hv])),
          finsum_eq_sum_of_support_subset _ hS_supp, Nat.cast_sum]
    have hS_supp2 : Function.support (fun v : IsDedekindDomain.HeightOneSpectrum O =>
        intOrdVOverX (K := K) v u) ⊆ S := by
      intro v hv
      rw [Function.mem_support] at hv
      have hne : intOrdV v u ≠ 0 := by intro h0; simp [intOrdVOverX, h0] at hv
      exact Finset.mem_coe.mpr (by simp [S, hne])
    have hcast2 : (∑ᶠ v : IsDedekindDomain.HeightOneSpectrum O, (intOrdVOverX (K := K) v u : ℤ)) =
        ((∑ᶠ v : IsDedekindDomain.HeightOneSpectrum O, intOrdVOverX (K := K) v u : ℕ) : ℤ) := by
      rw [finsum_eq_sum_of_support_subset _ (s := S) (fun v hv => by
            rw [Function.mem_support] at hv
            exact hS_supp2 (Function.mem_support.mpr (Nat.cast_ne_zero.mp hv))),
          finsum_eq_sum_of_support_subset _ hS_supp2, Nat.cast_sum]
    exact ⟨by rw [hcast1, h1N], by rw [hcast2, h2N]⟩
  have hnorm_loc : ∀ u : O, Algebra.norm (RatFunc K) (algebraMap O L u) =
      algebraMap (Polynomial K) (RatFunc K) (Algebra.norm (Polynomial K) u) := by
    intro u
    haveI : IsLocalization (Algebra.algebraMapSubmonoid O (nonZeroDivisors (Polynomial K))) L :=
      IsIntegralClosure.isLocalization (Polynomial K) (RatFunc K) L O
    exact Algebra.norm_localization (Polynomial K) (nonZeroDivisors (Polynomial K)) u
  obtain ⟨a, b, hb_mem, hx_eq⟩ := IsFractionRing.div_surjective (A := O) x
  have hb_ne : b ≠ 0 := nonZeroDivisors.ne_zero hb_mem
  have ha_ne : a ≠ 0 := by
    intro h0; rw [h0, map_zero, zero_div] at hx_eq; exact hx hx_eq.symm
  have haL : algebraMap O L a ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective O L)).mpr ha_ne
  have hbL : algebraMap O L b ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective O L)).mpr hb_ne
  have hna_ne : Algebra.norm (Polynomial K) a ≠ 0 := by
    intro h0
    have h1 := hnorm_loc a
    rw [h0, map_zero] at h1
    exact (Algebra.norm_ne_zero_iff.mpr haL) h1
  have hnb_ne : Algebra.norm (Polynomial K) b ≠ 0 := by
    intro h0
    have h1 := hnorm_loc b
    rw [h0, map_zero] at h1
    exact (Algebra.norm_ne_zero_iff.mpr hbL) h1
  have hnorm_x : Algebra.norm (RatFunc K) x =
      algebraMap (Polynomial K) (RatFunc K) (Algebra.norm (Polynomial K) a) /
      algebraMap (Polynomial K) (RatFunc K) (Algebra.norm (Polynomial K) b) := by
    have hmul_eq : x * algebraMap O L b = algebraMap O L a := by
      rw [← hx_eq, div_mul_cancel₀ _ hbL]
    have hnm := congrArg (Algebra.norm (RatFunc K)) hmul_eq
    rw [map_mul, hnorm_loc a, hnorm_loc b] at hnm
    have hnb_rf : algebraMap (Polynomial K) (RatFunc K) (Algebra.norm (Polynomial K) b) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hnb_ne
    exact eq_div_iff hnb_rf |>.mpr hnm
  let Sa := (intOrdV_finite_support ha_ne).toFinset
  let Sb := (intOrdV_finite_support hb_ne).toFinset
  let S := Sa ∪ Sb
  have hord_x : ∀ v : IsDedekindDomain.HeightOneSpectrum O,
      ordV L v x = (intOrdV v a : ℤ) - (intOrdV v b : ℤ) := fun v => by
    rw [← hx_eq, ordV_div L v haL hbL, ordV_coe_eq_intOrdV L v ha_ne, ordV_coe_eq_intOrdV L v hb_ne]
  have hordX_x : ∀ v : IsDedekindDomain.HeightOneSpectrum O,
      ordVOverX (K := K) L v x = (intOrdVOverX (K := K) v a : ℤ) - (intOrdVOverX (K := K) v b : ℤ) := by
    intro v
    simp only [ordVOverX, intOrdVOverX, hord_x v]
    split_ifs <;> ring
  have hzero_outside : ∀ v, v ∉ S → intOrdV v a = 0 ∧ intOrdV v b = 0 := by
    intro v hv
    rw [Finset.mem_union, not_or] at hv
    exact ⟨by_contra fun h => hv.1 (by simp [Sa, h]), by_contra fun h => hv.2 (by simp [Sb, h])⟩
  have ⟨ha1, ha2⟩ := hint_case a ha_ne
  have ⟨hb1, hb2⟩ := hint_case b hb_ne
  refine ⟨?_, ?_⟩
  · rw [finsum_eq_sum_of_support_subset _ (s := S) (fun v hv => by
      rw [Function.mem_support] at hv
      by_contra hnot
      exact hv (by rw [hord_x, (hzero_outside v hnot).1, (hzero_outside v hnot).2]; simp))]
    simp_rw [hord_x]
    rw [Finset.sum_sub_distrib,
      ← finsum_eq_sum_of_support_subset (f := fun v => (intOrdV v a : ℤ)) (s := S)
        (fun v hv => by
          rw [Function.mem_support] at hv
          by_contra hnot; exact hv (by simp [(hzero_outside v hnot).1])),
      ← finsum_eq_sum_of_support_subset (f := fun v => (intOrdV v b : ℤ)) (s := S)
        (fun v hv => by
          rw [Function.mem_support] at hv
          by_contra hnot; exact hv (by simp [(hzero_outside v hnot).2])),
      ha1, hb1, hnorm_x,
      RatFunc.intDegree_div ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hna_ne)
        ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hnb_ne),
      RatFunc.intDegree_polynomial, RatFunc.intDegree_polynomial]
  · rw [finsum_eq_sum_of_support_subset _ (s := S) (fun v hv => by
      rw [Function.mem_support] at hv
      by_contra hnot
      have hz := hzero_outside v hnot
      exact hv (by simp [hordX_x, intOrdVOverX, hz.1, hz.2]))]
    simp_rw [hordX_x]
    rw [Finset.sum_sub_distrib,
      ← finsum_eq_sum_of_support_subset (f := fun v => (intOrdVOverX (K := K) v a : ℤ)) (s := S)
        (fun v hv => by
          rw [Function.mem_support] at hv
          by_contra hnot; exact hv (by simp [intOrdVOverX, (hzero_outside v hnot).1])),
      ← finsum_eq_sum_of_support_subset (f := fun v => (intOrdVOverX (K := K) v b : ℤ)) (s := S)
        (fun v hv => by
          rw [Function.mem_support] at hv
          by_contra hnot; exact hv (by simp [intOrdVOverX, (hzero_outside v hnot).2])),
      ha2, hb2, hnorm_x, ratOrdX_div hna_ne hnb_ne]

end DedekindNormValuation

-- ============================================================================
-- Section 3: Infinity involution, Product Formula, Curve Height, Infinity Bound
-- ============================================================================

section CurveProductFormula

variable {K : Type*} [Field K]

/-- For `p ∈ K[X]`, `X ^ p.natDegree * eval₂ RatFunc.C (RatFunc.X⁻¹) p = algebraMap p.reverse`. -/
lemma X_pow_mul_eval₂_inv_eq_reverse (p : Polynomial K) :
    (RatFunc.X : RatFunc K) ^ p.natDegree *
      Polynomial.eval₂ (algebraMap K (RatFunc K)) (RatFunc.X : RatFunc K)⁻¹ p =
    algebraMap (Polynomial K) (RatFunc K) p.reverse := by
  have hXne : (RatFunc.X : RatFunc K) ≠ 0 := RatFunc.X_ne_zero
  rw [Polynomial.eval₂_eq_sum_range, Finset.mul_sum]
  have hrhs : p.reverse = ∑ i ∈ Finset.range (p.natDegree + 1),
      C (p.coeff i) * X ^ (p.natDegree - i) := by
    ext k
    rw [finset_sum_coeff]
    by_cases hk : k ≤ p.natDegree
    · rw [Finset.sum_eq_single (p.natDegree - k)]
      · rw [coeff_C_mul_X_pow, if_pos (by omega), Polynomial.coeff_reverse,
          Polynomial.revAt_le hk]
      · intro i hi hne
        rw [coeff_C_mul_X_pow, if_neg]
        intro hEq
        have hi' := Finset.mem_range.mp hi
        omega
      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
    · rw [Finset.sum_eq_zero]
      · rw [coeff_eq_zero_of_natDegree_lt]
        exact lt_of_le_of_lt (Polynomial.reverse_natDegree_le p) (by omega)
      · intro i hi
        have hi' := Finset.mem_range.mp hi
        rw [coeff_C_mul_X_pow, if_neg (by omega)]
  rw [hrhs, map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ p.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  simp only [map_mul, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
  have hpow : (RatFunc.X : RatFunc K) ^ p.natDegree * ((RatFunc.X : RatFunc K)⁻¹) ^ i =
      (RatFunc.X : RatFunc K) ^ (p.natDegree - i) := by
    have hsplit : (RatFunc.X : RatFunc K) ^ p.natDegree =
        (RatFunc.X : RatFunc K) ^ (p.natDegree - i) * (RatFunc.X : RatFunc K) ^ i := by
      rw [← pow_add, Nat.sub_add_cancel hi']
    rw [hsplit, mul_assoc, ← mul_pow, mul_inv_cancel₀ hXne, one_pow, mul_one]
  calc (RatFunc.X : RatFunc K) ^ p.natDegree * (RatFunc.C (p.coeff i) * (RatFunc.X⁻¹) ^ i)
      = RatFunc.C (p.coeff i) * ((RatFunc.X : RatFunc K) ^ p.natDegree * (RatFunc.X⁻¹) ^ i) := by ring
    _ = RatFunc.C (p.coeff i) * RatFunc.X ^ (p.natDegree - i) := by rw [hpow]

/-- The `K`-algebra involution `RatFunc K →+* RatFunc K` sending `X ↦ X⁻¹`. -/
noncomputable def ratInvHom : RatFunc K →+* RatFunc K :=
  IsLocalization.lift (M := nonZeroDivisors (Polynomial K))
    (g := Polynomial.eval₂RingHom (algebraMap K (RatFunc K)) (RatFunc.X : RatFunc K)⁻¹)
    (by
      intro ⟨p, hp⟩
      have hp0 : p ≠ 0 := nonZeroDivisors.ne_zero hp
      rw [isUnit_iff_ne_zero]
      intro h0
      have hrev := X_pow_mul_eval₂_inv_eq_reverse p
      change (RatFunc.X : RatFunc K) ^ p.natDegree *
        Polynomial.eval₂RingHom (algebraMap K (RatFunc K)) (RatFunc.X : RatFunc K)⁻¹ p = _ at hrev
      rw [h0, mul_zero] at hrev
      have hrev0 : p.reverse = 0 :=
        IsFractionRing.injective (Polynomial K) (RatFunc K) (hrev.symm.trans (map_zero _).symm)
      have hlc : p.reverse.coeff 0 = p.leadingCoeff := by
        rw [Polynomial.coeff_reverse, Polynomial.revAt_le (Nat.zero_le _), Nat.sub_zero]
        rfl
      rw [hrev0, coeff_zero] at hlc
      exact leadingCoeff_ne_zero.mpr hp0 hlc.symm)

lemma ratInvHom_algebraMap (p : Polynomial K) :
    ratInvHom (algebraMap (Polynomial K) (RatFunc K) p) =
      Polynomial.eval₂ (algebraMap K (RatFunc K)) (RatFunc.X : RatFunc K)⁻¹ p := by
  exact IsLocalization.lift_eq _ p

lemma ratInvHom_C (c : K) : ratInvHom (RatFunc.C c) = RatFunc.C c := by
  rw [← RatFunc.algebraMap_C, ratInvHom_algebraMap, Polynomial.eval₂_C]
  rfl

lemma ratInvHom_X : ratInvHom (RatFunc.X : RatFunc K) = (RatFunc.X : RatFunc K)⁻¹ := by
  have h := ratInvHom_algebraMap (K := K) X
  rw [RatFunc.algebraMap_X, Polynomial.eval₂_X] at h
  exact h

lemma ratInvHom_comp_self : ratInvHom.comp (ratInvHom (K := K)) = RingHom.id (RatFunc K) := by
  apply IsLocalization.ringHom_ext (nonZeroDivisors (Polynomial K))
  apply Polynomial.ringHom_ext'
  · ext c
    simp only [RingHom.comp_apply, RingHom.id_apply, RatFunc.algebraMap_C, ratInvHom_C]
  · change ratInvHom (ratInvHom (algebraMap (Polynomial K) (RatFunc K) X)) =
      algebraMap (Polynomial K) (RatFunc K) X
    rw [RatFunc.algebraMap_X, ratInvHom_X, map_inv₀, ratInvHom_X, inv_inv]

/-- The `K`-algebra involution `RatFunc K ≃+* RatFunc K` sending `X ↦ X⁻¹`. -/
noncomputable def ratInvEquiv : RatFunc K ≃+* RatFunc K :=
  RingEquiv.ofRingHom (ratInvHom (K := K)) (ratInvHom (K := K))
    ratInvHom_comp_self ratInvHom_comp_self

@[simp]
lemma ratInvEquiv_apply (f : RatFunc K) : ratInvEquiv f = ratInvHom f := rfl

@[simp]
lemma ratInvEquiv_symm : (ratInvEquiv (K := K)).symm = ratInvEquiv := rfl

lemma ratInvEquiv_algebraMap_eq_div (p : Polynomial K) :
    ratInvEquiv (algebraMap (Polynomial K) (RatFunc K) p) =
      algebraMap (Polynomial K) (RatFunc K) p.reverse /
        algebraMap (Polynomial K) (RatFunc K) (X ^ p.natDegree) := by
  rw [ratInvEquiv_apply, ratInvHom_algebraMap, map_pow, RatFunc.algebraMap_X]
  have hXne : (RatFunc.X : RatFunc K) ^ p.natDegree ≠ 0 := pow_ne_zero _ RatFunc.X_ne_zero
  exact eq_div_iff hXne |>.mpr (by rw [mul_comm]; exact X_pow_mul_eval₂_inv_eq_reverse p)

/-- Key identity connecting infinity order to degree:
`ratOrdX (ratInvEquiv f) = -RatFunc.intDegree f` for every nonzero `f ∈ RatFunc K`. -/
lemma ratOrdX_ratInvEquiv {f : RatFunc K} (hf : f ≠ 0) :
    ratOrdX (ratInvEquiv f) = -RatFunc.intDegree f := by
  have hfnum : f.num ≠ 0 := RatFunc.num_ne_zero hf
  have hfden : f.denom ≠ 0 := RatFunc.denom_ne_zero f
  have hrf : f = algebraMap (Polynomial K) (RatFunc K) f.num /
      algebraMap (Polynomial K) (RatFunc K) f.denom := (RatFunc.num_div_denom f).symm
  have hinv_eq : ratInvEquiv f =
      algebraMap (Polynomial K) (RatFunc K) (f.num.reverse * X ^ f.denom.natDegree) /
      algebraMap (Polynomial K) (RatFunc K) (f.denom.reverse * X ^ f.num.natDegree) := by
    conv_lhs => rw [hrf]
    rw [map_div₀, ratInvEquiv_algebraMap_eq_div, ratInvEquiv_algebraMap_eq_div, map_mul, map_mul]
    have h1 : algebraMap (Polynomial K) (RatFunc K) (X ^ f.num.natDegree) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (pow_ne_zero _ Polynomial.X_ne_zero)
    have h2 : algebraMap (Polynomial K) (RatFunc K) (X ^ f.denom.natDegree) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (pow_ne_zero _ Polynomial.X_ne_zero)
    field_simp [h1, h2]
  have hrev_ne : ∀ p : Polynomial K, p ≠ 0 → p.reverse ≠ 0 := fun p hp h0 => by
    have hlc : p.reverse.coeff 0 = p.leadingCoeff := by
      rw [Polynomial.coeff_reverse, Polynomial.revAt_le (Nat.zero_le _), Nat.sub_zero]; rfl
    rw [h0, coeff_zero] at hlc
    exact leadingCoeff_ne_zero.mpr hp hlc.symm
  have hrev_ord0 : ∀ p : Polynomial K, p ≠ 0 → polyOrdX p.reverse = 0 := fun p hp => by
    rw [polyOrdX, Polynomial.rootMultiplicity_eq_zero_iff]
    intro hroot
    exfalso
    rw [Polynomial.IsRoot.def, ← Polynomial.coeff_zero_eq_eval_zero,
      Polynomial.coeff_reverse, Polynomial.revAt_le (Nat.zero_le _), Nat.sub_zero] at hroot
    exact leadingCoeff_ne_zero.mpr hp hroot
  rw [hinv_eq,
    ratOrdX_div (mul_ne_zero (hrev_ne _ hfnum) (pow_ne_zero _ Polynomial.X_ne_zero))
      (mul_ne_zero (hrev_ne _ hfden) (pow_ne_zero _ Polynomial.X_ne_zero)),
    polyOrdX_mul (hrev_ne _ hfnum) (pow_ne_zero _ Polynomial.X_ne_zero),
    polyOrdX_mul (hrev_ne _ hfden) (pow_ne_zero _ Polynomial.X_ne_zero),
    hrev_ord0 _ hfnum, hrev_ord0 _ hfden]
  have hX1 : polyOrdX (X ^ f.denom.natDegree : Polynomial K) = f.denom.natDegree := by
    rw [polyOrdX]; simpa using Polynomial.rootMultiplicity_X_sub_C_pow (a := (0 : K)) (n := f.denom.natDegree)
  have hX2 : polyOrdX (X ^ f.num.natDegree : Polynomial K) = f.num.natDegree := by
    rw [polyOrdX]; simpa using Polynomial.rootMultiplicity_X_sub_C_pow (a := (0 : K)) (n := f.num.natDegree)
  have hint_deg : f.intDegree = (f.num.natDegree : ℤ) - (f.denom.natDegree : ℤ) := by
    conv_lhs => rw [hrf]
    rw [RatFunc.intDegree_div ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hfnum)
        ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hfden),
      RatFunc.intDegree_polynomial, RatFunc.intDegree_polynomial]
  rw [hX1, hX2, hint_deg]
  omega

/-- Bundled curve data: a monic irreducible separable polynomial `P(W, Z) ∈ K[W][Z]` of
`Z`-degree `h0 ≥ 1` and total `(W, Z)`-degree `≤ h0`. -/
structure PlaneCurveData (K : Type*) [Field K] where
  P : BiWZ K
  hP_mon : P.Monic
  hP_irr : Irreducible P
  hP_degZ : 1 ≤ P.natDegree
  hP_deriv : P.derivative ≠ 0
  hP_degWZ : degWZ P ≤ P.natDegree

namespace PlaneCurveData

variable {K : Type*} [Field K] (C : PlaneCurveData K)

/-- `P` viewed in `(RatFunc K)[Z]`. -/
noncomputable def PRat : Polynomial (RatFunc K) :=
  C.P.map (algebraMap (Polynomial K) (RatFunc K))

/-- The infinity polynomial `P_∞(U, Z') ∈ K[U][Z']` obtained via `U = 1 / W, Z' = Z / W`:
`P_∞(U, Z') = ∑_{j=0}^{h0} (U^{h0 - j - deg(P_j)} * (P_j).reverse) * Z'^j`. -/
noncomputable def PInf : BiWZ K :=
  ∑ j ∈ Finset.range (C.P.natDegree + 1),
    Polynomial.C (X ^ (C.P.natDegree - j - (C.P.coeff j).natDegree) * (C.P.coeff j).reverse) * X ^ j

/-- `P_∞` viewed in `(RatFunc K)[Z']`. -/
noncomputable def PInfRat : Polynomial (RatFunc K) :=
  C.PInf.map (algebraMap (Polynomial K) (RatFunc K))

lemma PRat_monic : C.PRat.Monic := C.hP_mon.map _

lemma PRat_ne_zero : C.PRat ≠ 0 := C.PRat_monic.ne_zero

lemma PRat_natDegree : C.PRat.natDegree = C.P.natDegree :=
  Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective _ _) C.P

lemma PRat_irreducible : Irreducible C.PRat := by
  have hprim : C.P.IsPrimitive := C.hP_mon.isPrimitive
  exact (Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map hprim).mp C.hP_irr

lemma PRat_separable : C.PRat.Separable := by
  rw [Polynomial.separable_iff_derivative_ne_zero C.PRat_irreducible]
  intro h0
  have hderiv : C.P.derivative.map (algebraMap (Polynomial K) (RatFunc K)) = 0 := by
    simpa [PRat, Polynomial.derivative_map] using h0
  exact C.hP_deriv (Polynomial.map_injective _ (IsFractionRing.injective _ _)
    (by simpa using hderiv))

lemma PInf_coeff (j : ℕ) :
    C.PInf.coeff j =
      if j ≤ C.P.natDegree then
        X ^ (C.P.natDegree - j - (C.P.coeff j).natDegree) * (C.P.coeff j).reverse
      else 0 := by
  simp only [PInf, finset_sum_coeff]
  by_cases hj : j ≤ C.P.natDegree
  · rw [if_pos hj, Finset.sum_eq_single j]
    · rw [coeff_C_mul_X_pow, if_pos rfl]
    · intro k _ hne; rw [coeff_C_mul_X_pow, if_neg hne.symm]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  · rw [if_neg hj, Finset.sum_eq_zero]
    intro k hk
    have hk' := Finset.mem_range.mp hk
    rw [coeff_C_mul_X_pow, if_neg (by omega)]

lemma PInf_monic : C.PInf.Monic := by
  have hrev1 : (1 : Polynomial K).reverse = 1 := by
    have : (1 : Polynomial K) = Polynomial.C 1 := (map_one Polynomial.C).symm
    rw [this, Polynomial.reverse_C]
  have hdeg : C.PInf.natDegree = C.P.natDegree := by
    apply le_antisymm
    · rw [natDegree_le_iff_coeff_eq_zero]
      intro j hj; rw [C.PInf_coeff, if_neg (by omega)]
    · apply le_natDegree_of_ne_zero
      rw [C.PInf_coeff, if_pos le_rfl]
      have hlc : C.P.coeff C.P.natDegree = 1 := C.hP_mon.leadingCoeff
      simp [hlc, hrev1]
  rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg, C.PInf_coeff, if_pos le_rfl]
  have hlc : C.P.coeff C.P.natDegree = 1 := C.hP_mon.leadingCoeff
  simp [hlc, hrev1]

lemma PInf_natDegree : C.PInf.natDegree = C.P.natDegree := by
  have hrev1 : (1 : Polynomial K).reverse = 1 := by
    have : (1 : Polynomial K) = Polynomial.C 1 := (map_one Polynomial.C).symm
    rw [this, Polynomial.reverse_C]
  apply le_antisymm
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro j hj; rw [C.PInf_coeff, if_neg (by omega)]
  · apply le_natDegree_of_ne_zero
    rw [C.PInf_coeff, if_pos le_rfl]
    have hlc : C.P.coeff C.P.natDegree = 1 := C.hP_mon.leadingCoeff
    simp [hlc, hrev1]

lemma PInfRat_monic : C.PInfRat.Monic := C.PInf_monic.map _

lemma PInfRat_natDegree : C.PInfRat.natDegree = C.P.natDegree := by
  rw [PInfRat, Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective _ _),
    C.PInf_natDegree]

/-- Exact relation between `PInfRat` and `PRat`:
`PInfRat.coeff j = RatFunc.X ^ (h0 - j) * ratInvEquiv (PRat.coeff j)` for all `j ≤ h0`. -/
lemma PInfRat_coeff_eq (j : ℕ) :
    C.PInfRat.coeff j =
      (RatFunc.X : RatFunc K) ^ (C.P.natDegree - j) * ratInvEquiv (C.PRat.coeff j) := by
  rw [PInfRat, coeff_map, C.PInf_coeff, PRat, coeff_map]
  by_cases hj : j ≤ C.P.natDegree
  · rw [if_pos hj]
    by_cases hc0 : C.P.coeff j = 0
    · simp [hc0]
    · have hdeg := (degWZ_le_iff C.P C.P.natDegree).mp C.hP_degWZ j hc0
      rw [map_mul, map_pow, RatFunc.algebraMap_X, ratInvEquiv_algebraMap_eq_div, map_pow,
        RatFunc.algebraMap_X]
      have hXne : (RatFunc.X : RatFunc K) ≠ 0 := RatFunc.X_ne_zero
      have hsplit : (RatFunc.X : RatFunc K) ^ (C.P.natDegree - j) =
          (RatFunc.X : RatFunc K) ^ (C.P.natDegree - j - (C.P.coeff j).natDegree) *
          (RatFunc.X : RatFunc K) ^ (C.P.coeff j).natDegree := by
        rw [← pow_add, Nat.sub_add_cancel (by omega)]
      rw [hsplit]
      field_simp [pow_ne_zero _ hXne]
  · rw [if_neg hj, map_zero, coeff_eq_zero_of_natDegree_lt (by omega), map_zero, map_zero, mul_zero]

/-- Evaluating `P_∞(U, Z')` at `Z' = U * Z` (after `ratInvEquiv`) recovers `U^{h0} * P(1/U, Z)`. -/
lemma eval₂_PInfRat_eq {R : Type*} [CommRing R] (φ : RatFunc K →+* R) (z : R) :
    Polynomial.eval₂ φ (φ RatFunc.X * z) C.PInfRat =
      (φ RatFunc.X) ^ C.P.natDegree * Polynomial.eval₂ (φ.comp ratInvEquiv.toRingHom) z C.PRat := by
  rw [Polynomial.eval₂_eq_sum_range' (f := φ) (x := φ RatFunc.X * z) (p := C.PInfRat)
      (n := C.P.natDegree + 1) (by rw [C.PInfRat_natDegree]; omega),
    Polynomial.eval₂_eq_sum_range' (f := φ.comp ratInvEquiv.toRingHom) (x := z) (p := C.PRat)
      (n := C.P.natDegree + 1) (by rw [C.PRat_natDegree]; omega), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j ≤ C.P.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [C.PInfRat_coeff_eq j, map_mul, map_pow, mul_pow, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe]
  have hpow : (φ RatFunc.X) ^ (C.P.natDegree - j) * (φ RatFunc.X) ^ j =
      (φ RatFunc.X) ^ C.P.natDegree := by
    rw [← pow_add, Nat.sub_add_cancel hj']
  calc φ RatFunc.X ^ (C.P.natDegree - j) * φ (ratInvEquiv (C.PRat.coeff j)) *
        (φ RatFunc.X ^ j * z ^ j)
      = (φ RatFunc.X ^ (C.P.natDegree - j) * φ RatFunc.X ^ j) *
        (φ (ratInvEquiv (C.PRat.coeff j)) * z ^ j) := by ring
    _ = φ RatFunc.X ^ C.P.natDegree * (φ (ratInvEquiv (C.PRat.coeff j)) * z ^ j) := by rw [hpow]

private lemma adjoinRootInfEquiv_fwd_root :
    Polynomial.eval₂ ((AdjoinRoot.of C.PInfRat).comp ratInvEquiv.toRingHom)
      (AdjoinRoot.of C.PInfRat (RatFunc.X : RatFunc K)⁻¹ * AdjoinRoot.root C.PInfRat) C.PRat = 0 := by
  let ιInf : RatFunc K →+* AdjoinRoot C.PInfRat := AdjoinRoot.of C.PInfRat
  let Uinv : AdjoinRoot C.PInfRat := ιInf (RatFunc.X : RatFunc K)⁻¹
  have hU_mul : ιInf RatFunc.X * Uinv = 1 := by
    rw [← map_mul, mul_inv_cancel₀ RatFunc.X_ne_zero, map_one]
  have h := C.eval₂_PInfRat_eq ιInf (Uinv * AdjoinRoot.root C.PInfRat)
  rw [← mul_assoc, hU_mul, one_mul, AdjoinRoot.eval₂_root] at h
  have hmul := congrArg (Uinv ^ C.P.natDegree * ·) h
  simp only [mul_zero] at hmul
  rw [← mul_assoc, ← mul_pow, mul_comm Uinv, hU_mul, one_pow, one_mul] at hmul
  exact hmul.symm

/-- Ring equivalence `AdjoinRoot C.PRat ≃+* AdjoinRoot C.PInfRat` over `ratInvEquiv`
sending `Z ↦ U⁻¹ * Z'`. -/
noncomputable def adjoinRootInfEquiv :
    AdjoinRoot C.PRat ≃+* AdjoinRoot C.PInfRat :=
  let ιInf : RatFunc K →+* AdjoinRoot C.PInfRat := AdjoinRoot.of C.PInfRat
  let ιFin : RatFunc K →+* AdjoinRoot C.PRat := AdjoinRoot.of C.PRat
  let Uinv : AdjoinRoot C.PInfRat := ιInf (RatFunc.X : RatFunc K)⁻¹
  let Winv : AdjoinRoot C.PRat := ιFin (RatFunc.X : RatFunc K)⁻¹
  have hU_mul : ιInf RatFunc.X * Uinv = 1 := by
    rw [← map_mul, mul_inv_cancel₀ RatFunc.X_ne_zero, map_one]
  have hW_mul : ιFin RatFunc.X * Winv = 1 := by
    rw [← map_mul, mul_inv_cancel₀ RatFunc.X_ne_zero, map_one]
  have hinv_self : ∀ f : RatFunc K, ratInvEquiv (ratInvEquiv f) = f := fun f => by
    simpa using congrFun (congrArg DFunLike.coe (ratInvHom_comp_self (K := K))) f
  let fwd : AdjoinRoot C.PRat →+* AdjoinRoot C.PInfRat :=
    AdjoinRoot.lift (ιInf.comp ratInvEquiv.toRingHom) (Uinv * AdjoinRoot.root C.PInfRat)
      C.adjoinRootInfEquiv_fwd_root
  have hbwd_root : Polynomial.eval₂ (ιFin.comp ratInvEquiv.toRingHom)
      (Winv * AdjoinRoot.root C.PRat) C.PInfRat = 0 := by
    have h := C.eval₂_PInfRat_eq (ιFin.comp ratInvEquiv.toRingHom) (AdjoinRoot.root C.PRat)
    have hX_inv : (ιFin.comp ratInvEquiv.toRingHom) RatFunc.X = Winv := by
      simp [RingHom.comp_apply, ratInvHom_X, Winv]
    have hcomp_id : (ιFin.comp ratInvEquiv.toRingHom).comp ratInvEquiv.toRingHom = ιFin := by
      ext f; exact congrArg ιFin (hinv_self f)
    rw [hX_inv, hcomp_id, AdjoinRoot.eval₂_root, mul_zero] at h
    exact h
  let bwd : AdjoinRoot C.PInfRat →+* AdjoinRoot C.PRat :=
    AdjoinRoot.lift (ιFin.comp ratInvEquiv.toRingHom) (Winv * AdjoinRoot.root C.PRat) hbwd_root
  RingEquiv.ofRingHom fwd bwd
    (by
      apply AdjoinRoot.ringHom_ext
      · ext f
        simp only [RingHom.comp_apply, RingHom.id_apply, fwd, bwd]
        rw [AdjoinRoot.lift_of, RingHom.comp_apply, AdjoinRoot.lift_of, RingHom.comp_apply]
        exact congrArg ιInf (hinv_self f)
      · simp only [RingHom.comp_apply, RingHom.id_apply, fwd, bwd, AdjoinRoot.lift_root, map_mul]
        change fwd (ιFin (RatFunc.X : RatFunc K)⁻¹) * (Uinv * AdjoinRoot.root C.PInfRat) =
          AdjoinRoot.root C.PInfRat
        rw [show fwd (ιFin (RatFunc.X : RatFunc K)⁻¹) = ιInf (ratInvEquiv (RatFunc.X : RatFunc K)⁻¹)
          from AdjoinRoot.lift_of _, map_inv₀, ratInvEquiv_apply, ratInvHom_X, inv_inv,
          ← mul_assoc, hU_mul, one_mul])
    (by
      apply AdjoinRoot.ringHom_ext
      · ext f
        simp only [RingHom.comp_apply, RingHom.id_apply, fwd, bwd]
        rw [AdjoinRoot.lift_of, RingHom.comp_apply, AdjoinRoot.lift_of, RingHom.comp_apply]
        exact congrArg ιFin (hinv_self f)
      · simp only [RingHom.comp_apply, RingHom.id_apply, fwd, bwd, AdjoinRoot.lift_root, map_mul]
        change bwd (ιInf (RatFunc.X : RatFunc K)⁻¹) * (Winv * AdjoinRoot.root C.PRat) =
          AdjoinRoot.root C.PRat
        rw [show bwd (ιInf (RatFunc.X : RatFunc K)⁻¹) = ιFin (ratInvEquiv (RatFunc.X : RatFunc K)⁻¹)
          from AdjoinRoot.lift_of _, map_inv₀, ratInvEquiv_apply, ratInvHom_X, inv_inv,
          ← mul_assoc, hW_mul, one_mul])

lemma PInfRat_irreducible : Irreducible C.PInfRat := by
  haveI : Fact (Irreducible C.PRat) := ⟨C.PRat_irreducible⟩
  have hfield : IsField (AdjoinRoot C.PInfRat) :=
    C.adjoinRootInfEquiv.symm.toMulEquiv.isField (Field.toIsField (AdjoinRoot C.PRat))
  have hmax : (Ideal.span ({C.PInfRat} : Set (Polynomial (RatFunc K)))).IsMaximal :=
    Ideal.Quotient.maximal_ideal_iff_isField_quotient _ |>.mpr hfield
  exact ((Ideal.span_singleton_prime C.PInfRat_monic.ne_zero).mp hmax.isPrime).irreducible

/-- Function field `K(C) := AdjoinRoot C.PRat`. -/
abbrev KC : Type _ := AdjoinRoot C.PRat

/-- Infinity model of the function field `L_∞ := AdjoinRoot C.PInfRat`. -/
abbrev LInf : Type _ := AdjoinRoot C.PInfRat

noncomputable instance instFieldKC : Field C.KC := by
  haveI : Fact (Irreducible C.PRat) := ⟨C.PRat_irreducible⟩
  exact AdjoinRoot.instField

noncomputable instance instFieldLInf : Field C.LInf := by
  haveI : Fact (Irreducible C.PInfRat) := ⟨C.PInfRat_irreducible⟩
  exact AdjoinRoot.instField

instance instFiniteDimKC : FiniteDimensional (RatFunc K) C.KC :=
  (AdjoinRoot.powerBasis C.PRat_ne_zero).finite

instance instFiniteDimLInf : FiniteDimensional (RatFunc K) C.LInf :=
  (AdjoinRoot.powerBasis C.PInfRat_monic.ne_zero).finite

lemma finrank_KC : Module.finrank (RatFunc K) C.KC = C.P.natDegree := by
  let pb := AdjoinRoot.powerBasis C.PRat_ne_zero
  rw [Module.finrank_eq_card_basis pb.basis, Fintype.card_fin]
  dsimp only [pb]
  rw [AdjoinRoot.powerBasis_dim, C.PRat_natDegree]

lemma finrank_LInf : Module.finrank (RatFunc K) C.LInf = C.P.natDegree := by
  let pb := AdjoinRoot.powerBasis C.PInfRat_monic.ne_zero
  rw [Module.finrank_eq_card_basis pb.basis, Fintype.card_fin]
  dsimp only [pb]
  rw [AdjoinRoot.powerBasis_dim, C.PInfRat_natDegree]

instance instIsSeparableKC : Algebra.IsSeparable (RatFunc K) C.KC := by
  haveI : Fact (Irreducible C.PRat) := ⟨C.PRat_irreducible⟩
  have hroot_sep : IsSeparable (RatFunc K) (AdjoinRoot.root C.PRat : C.KC) := by
    have hmp : minpoly (RatFunc K) (AdjoinRoot.root C.PRat : C.KC) = C.PRat := by
      have h1 := AdjoinRoot.minpoly_root C.PRat_ne_zero
      rw [C.PRat_monic.leadingCoeff, inv_one, map_one, mul_one] at h1
      exact h1
    rw [IsSeparable, hmp]
    exact C.PRat_separable
  have htop : IntermediateField.adjoin (RatFunc K) ({AdjoinRoot.root C.PRat} : Set C.KC) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective x
    clear ‹_ ∈ ⊤›
    change AdjoinRoot.mk C.PRat p ∈ IntermediateField.adjoin (RatFunc K) ({AdjoinRoot.root C.PRat} : Set C.KC)
    induction p using Polynomial.induction_on' with
    | add a b ha hb => rw [map_add]; exact add_mem ha hb
    | monomial n c =>
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow]
      exact mul_mem (IntermediateField.algebraMap_mem _ c)
        (pow_mem (IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)) n)
  haveI : Algebra.IsSeparable (RatFunc K)
      (IntermediateField.adjoin (RatFunc K) ({AdjoinRoot.root C.PRat} : Set C.KC)) :=
    (IntermediateField.isSeparable_adjoin_simple_iff_isSeparable (RatFunc K) C.KC).mpr hroot_sep
  let e : (IntermediateField.adjoin (RatFunc K) ({AdjoinRoot.root C.PRat} : Set C.KC)) ≃ₐ[RatFunc K] C.KC :=
    IntermediateField.equivOfEq htop |>.trans IntermediateField.topEquiv
  exact AlgEquiv.Algebra.isSeparable e

/-- Ring equivalence `C.KC ≃+* C.LInf` over `ratInvEquiv`. -/
noncomputable def isoInf : C.KC ≃+* C.LInf := C.adjoinRootInfEquiv

lemma isoInf_algebraMap (f : RatFunc K) :
    C.isoInf (algebraMap (RatFunc K) C.KC f) = algebraMap (RatFunc K) C.LInf (ratInvEquiv f) := by
  change AdjoinRoot.lift ((AdjoinRoot.of C.PInfRat).comp ratInvEquiv.toRingHom)
    (AdjoinRoot.of C.PInfRat (RatFunc.X : RatFunc K)⁻¹ * AdjoinRoot.root C.PInfRat)
    C.adjoinRootInfEquiv_fwd_root (AdjoinRoot.of C.PRat f) = AdjoinRoot.of C.PInfRat (ratInvEquiv f)
  exact AdjoinRoot.lift_of C.adjoinRootInfEquiv_fwd_root

lemma isoInf_root :
    C.isoInf (AdjoinRoot.root C.PRat : C.KC) =
      algebraMap (RatFunc K) C.LInf (RatFunc.X : RatFunc K)⁻¹ *
        (AdjoinRoot.root C.PInfRat : C.LInf) := by
  change AdjoinRoot.lift ((AdjoinRoot.of C.PInfRat).comp ratInvEquiv.toRingHom)
    (AdjoinRoot.of C.PInfRat (RatFunc.X : RatFunc K)⁻¹ * AdjoinRoot.root C.PInfRat)
    C.adjoinRootInfEquiv_fwd_root (AdjoinRoot.root C.PRat) = _
  exact AdjoinRoot.lift_root C.adjoinRootInfEquiv_fwd_root

instance instIsSeparableLInf : Algebra.IsSeparable (RatFunc K) C.LInf :=
  Algebra.IsSeparable.of_equiv_equiv (ratInvEquiv (K := K)) C.isoInf
    (RingHom.ext fun f => (C.isoInf_algebraMap f).symm)

/-- Norm compatibility across `isoInf`: `norm (isoInf x) = ratInvEquiv (norm x)`. -/
lemma norm_isoInf (x : C.KC) :
    Algebra.norm (RatFunc K) (C.isoInf x) = ratInvEquiv (Algebra.norm (RatFunc K) x) := by
  let b : Module.Basis (Fin C.PRat.natDegree) (RatFunc K) C.KC :=
    (AdjoinRoot.powerBasis C.PRat_ne_zero).basis.reindex
      (finCongr (AdjoinRoot.powerBasis_dim C.PRat_ne_zero))
  have hb'_lin : LinearIndependent (RatFunc K) (fun i => C.isoInf (b i)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hpre : C.isoInf (∑ j, (ratInvEquiv (g j)) • b j) = 0 := by
      rw [map_sum]
      convert hg using 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Algebra.smul_def, map_mul, C.isoInf_algebraMap]
      have hinv : ratInvEquiv (ratInvEquiv (g j)) = g j := by
        simpa using congrFun (congrArg DFunLike.coe (ratInvHom_comp_self (K := K))) (g j)
      rw [hinv, ← Algebra.smul_def]
    have hsum0 : ∑ j, (ratInvEquiv (g j)) • b j = 0 :=
      C.isoInf.injective (hpre.trans (map_zero _).symm)
    have hcoeff0 : ratInvEquiv (g i) = 0 := (Fintype.linearIndependent_iff.mp b.linearIndependent) _ hsum0 i
    exact ratInvEquiv.injective (hcoeff0.trans (map_zero _).symm)
  have hb'_span : Submodule.span (RatFunc K) (Set.range (fun i => C.isoInf (b i))) = ⊤ := by
    rw [eq_top_iff]
    intro y _
    let x0 : C.KC := C.isoInf.symm y
    have hx0 : y = ∑ i, (ratInvEquiv (b.repr x0 i)) • C.isoInf (b i) := by
      have hsum := congrArg C.isoInf (b.sum_repr x0)
      rw [C.isoInf.apply_symm_apply, map_sum] at hsum
      rw [← hsum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Algebra.smul_def, map_mul, C.isoInf_algebraMap, ← Algebra.smul_def]
    rw [hx0]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let b' : Module.Basis (Fin C.PRat.natDegree) (RatFunc K) C.LInf :=
    Module.Basis.mk hb'_lin hb'_span.ge
  have hb'_apply : ∀ i, b' i = C.isoInf (b i) := fun i => Module.Basis.mk_apply hb'_lin hb'_span.ge i
  rw [Algebra.norm_eq_matrix_det b', Algebra.norm_eq_matrix_det b]
  change _ = ratInvEquiv.toRingHom ((Algebra.leftMulMatrix b x).det)
  rw [RingHom.map_det]
  congr 1
  ext i j
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, Algebra.leftMulMatrix_eq_repr_mul,
    Algebra.leftMulMatrix_eq_repr_mul]
  have hmul : C.isoInf x * b' j = ∑ k, (ratInvEquiv (b.repr (x * b j) k)) • b' k := by
    rw [hb'_apply j, ← map_mul]
    have hsum := congrArg C.isoInf (b.sum_repr (x * b j))
    rw [map_sum] at hsum
    rw [← hsum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Algebra.smul_def, map_mul, C.isoInf_algebraMap, ← Algebra.smul_def, hb'_apply k]
  rw [hmul, map_sum]
  simp only [map_smul, Finsupp.coe_finset_sum, Finset.sum_apply, Finsupp.coe_smul,
    Pi.smul_apply, smul_eq_mul, b'.repr_self, Finsupp.single_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ hki; simp [hki]
  · intro h; exact absurd (Finset.mem_univ i) h

/-- Integral closure `O_C := integralClosure K[W] K(C)`. -/
noncomputable abbrev OC := integralClosure (Polynomial K) C.KC

/-- Infinity integral closure `O_∞ := integralClosure K[U] L_∞`. -/
noncomputable abbrev OInf := integralClosure (Polynomial K) C.LInf

noncomputable instance instDedekindOC : IsDedekindDomain C.OC :=
  IsIntegralClosure.isDedekindDomain (Polynomial K) (RatFunc K) C.KC C.OC

noncomputable instance instDedekindOInf : IsDedekindDomain C.OInf :=
  IsIntegralClosure.isDedekindDomain (Polynomial K) (RatFunc K) C.LInf C.OInf

noncomputable instance instFracOC : IsFractionRing C.OC C.KC :=
  IsIntegralClosure.isFractionRing_of_finite_extension (Polynomial K) (RatFunc K) C.KC C.OC

noncomputable instance instFracOInf : IsFractionRing C.OInf C.LInf :=
  IsIntegralClosure.isFractionRing_of_finite_extension (Polynomial K) (RatFunc K) C.LInf C.OInf

/-- **Product Formula on the curve `C`:** for every nonzero `x ∈ K(C)`,
`∑_{v finite} ord_v(x) + ∑_{v | ∞} ord_v(isoInf x) = 0`. -/
theorem product_formula [IsAlgClosed K] {x : C.KC} (hx : x ≠ 0) :
    (∑ᶠ v : IsDedekindDomain.HeightOneSpectrum C.OC, ordV C.KC v x) +
      (∑ᶠ v : IsDedekindDomain.HeightOneSpectrum C.OInf,
        ordVOverX (K := K) C.LInf v (C.isoInf x)) = 0 := by
  have hfin := (sum_ordV_eq_norm_bounds (K := K) C.KC x hx).1
  have hinf := (sum_ordV_eq_norm_bounds (K := K) C.LInf (C.isoInf x)
    ((map_ne_zero_iff C.isoInf C.isoInf.injective).mpr hx)).2
  have hnx : Algebra.norm (RatFunc K) x ≠ 0 :=
    Algebra.norm_ne_zero_iff (R := RatFunc K).mpr hx
  rw [hfin, hinf, C.norm_isoInf x, ratOrdX_ratInvEquiv hnx]
  ring

/-- The canonical evaluation ring hom `K[W][Z] →+* O_C` sending `W ↦ W` and `Z ↦ root P`. -/
noncomputable def biWZToOC : BiWZ K →+* C.OC :=
  Polynomial.eval₂RingHom (algebraMap (Polynomial K) C.OC)
    ⟨AdjoinRoot.root C.PRat, by
      refine ⟨C.P, C.hP_mon, ?_⟩
      have h := AdjoinRoot.eval₂_root C.PRat
      rw [PRat, Polynomial.eval₂_map] at h
      simpa [IsScalarTower.algebraMap_apply (Polynomial K) (RatFunc K) C.KC] using h⟩

/-- The canonical evaluation ring hom `K[W][Z] →+* K(C)` (`O_C ↪ K(C)` composed with `biWZToOC`). -/
noncomputable def biWZToKC : BiWZ K →+* C.KC :=
  (algebraMap C.OC C.KC).comp C.biWZToOC

lemma biWZToKC_C (p : Polynomial K) :
    C.biWZToKC (Polynomial.C p) = algebraMap (Polynomial K) C.KC p := by
  rw [biWZToKC, RingHom.comp_apply, biWZToOC, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
  exact (IsScalarTower.algebraMap_apply (Polynomial K) C.OC C.KC p).symm

lemma biWZToKC_X : C.biWZToKC X = (AdjoinRoot.root C.PRat : C.KC) := by
  change algebraMap C.OC C.KC (C.biWZToOC X) = _
  simp [biWZToOC]

lemma biWZToKC_eq_zero_iff_dvd (A : BiWZ K) : C.biWZToKC A = 0 ↔ C.P ∣ A := by
  have heq : C.biWZToKC A = AdjoinRoot.mk C.PRat (A.map (algebraMap (Polynomial K) (RatFunc K))) := by
    induction A using Polynomial.induction_on' with
    | add a b ha hb => rw [map_add, Polynomial.map_add, map_add, ha, hb]
    | monomial n p =>
      rw [← C_mul_X_pow_eq_monomial]
      simp only [map_mul, map_pow, biWZToKC_C, biWZToKC_X, Polynomial.map_mul, Polynomial.map_C,
        Polynomial.map_pow, Polynomial.map_X, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
      rfl
  rw [heq]
  have hmk0 : AdjoinRoot.mk C.PRat (A.map (algebraMap (Polynomial K) (RatFunc K))) = 0 ↔
      C.PRat ∣ A.map (algebraMap (Polynomial K) (RatFunc K)) := AdjoinRoot.mk_eq_zero
  rw [hmk0]
  constructor
  · intro hdvd
    have hdiv := Polynomial.modByMonic_add_div A C.P
    have hmod_zero : (A %ₘ C.P).map (algebraMap (Polynomial K) (RatFunc K)) = 0 := by
      have hmap := congrArg (Polynomial.map (algebraMap (Polynomial K) (RatFunc K))) hdiv
      rw [Polynomial.map_add, Polynomial.map_mul] at hmap
      have hdvd_mod : C.PRat ∣ (A %ₘ C.P).map (algebraMap (Polynomial K) (RatFunc K)) := by
        rcases hdvd with ⟨q, hq⟩
        refine ⟨q - (A /ₘ C.P).map (algebraMap (Polynomial K) (RatFunc K)), ?_⟩
        change _ = C.PRat * _
        have hmap' : (A %ₘ C.P).map (algebraMap (Polynomial K) (RatFunc K)) +
            C.PRat * (A /ₘ C.P).map (algebraMap (Polynomial K) (RatFunc K)) =
            A.map (algebraMap (Polynomial K) (RatFunc K)) := hmap
        linear_combination hmap' + hq
      by_contra hne
      have hdeg1 := Polynomial.natDegree_le_of_dvd hdvd_mod hne
      have hdeg2 : ((A %ₘ C.P).map (algebraMap (Polynomial K) (RatFunc K))).natDegree < C.PRat.natDegree := by
        rw [Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective _ _), C.PRat_natDegree]
        have hlt := Polynomial.degree_modByMonic_lt A C.hP_mon
        have hmod_ne : A %ₘ C.P ≠ 0 := fun h0 => hne (by rw [h0, Polynomial.map_zero])
        rw [Polynomial.degree_eq_natDegree hmod_ne, Polynomial.degree_eq_natDegree C.hP_mon.ne_zero] at hlt
        exact WithBot.coe_lt_coe.mp hlt
      omega
    have hmod0 : A %ₘ C.P = 0 :=
      Polynomial.map_injective _ (IsFractionRing.injective _ _) (by simpa using hmod_zero)
    rw [hmod0, zero_add] at hdiv
    exact ⟨A /ₘ C.P, hdiv.symm⟩
  · rintro ⟨q, rfl⟩
    exact ⟨q.map (algebraMap (Polynomial K) (RatFunc K)), by rw [Polynomial.map_mul]; rfl⟩

/-- The `Z'`-generator `AdjoinRoot.root C.PInfRat` is integral over `K[U]`, hence lies in `C.OInf`. -/
lemma root_PInfRat_mem_OInf : (AdjoinRoot.root C.PInfRat : C.LInf) ∈ C.OInf := by
  refine ⟨C.PInf, C.PInf_monic, ?_⟩
  have h := AdjoinRoot.eval₂_root C.PInfRat
  rw [PInfRat, Polynomial.eval₂_map] at h
  simpa [IsScalarTower.algebraMap_apply (Polynomial K) (RatFunc K) C.LInf] using h

/-- For any `A ∈ K[W][Z]` with `degWZ A ≤ b`, `U ^ b * isoInf (biWZToKC A)` is integral over `K[U]`,
i.e. lies in `C.OInf`. -/
lemma U_pow_mul_isoInf_biWZToKC_mem_OInf (A : BiWZ K) (b : ℕ) (hA_deg : degWZ A ≤ b) :
    (algebraMap (Polynomial K) C.LInf X) ^ b * C.isoInf (C.biWZToKC A) ∈ C.OInf := by
  set U : C.LInf := algebraMap (Polynomial K) C.LInf X with hU_def
  have hU_eq : U = algebraMap (RatFunc K) C.LInf RatFunc.X := by
    rw [hU_def, IsScalarTower.algebraMap_apply (Polynomial K) (RatFunc K) C.LInf, RatFunc.algebraMap_X]
  have hU_ne : U ≠ 0 := by
    rw [hU_eq]
    exact (map_ne_zero_iff _ (algebraMap (RatFunc K) C.LInf).injective).mpr RatFunc.X_ne_zero
  have hU_mem : U ∈ C.OInf := algebraMap_mem (integralClosure (Polynomial K) C.LInf) X
  have hA_decomp : A = ∑ j ∈ A.support, ∑ i ∈ (A.coeff j).support,
      Polynomial.C (Polynomial.C ((A.coeff j).coeff i) * X ^ i) * X ^ j := by
    conv_lhs => rw [A.as_sum_support_C_mul_X_pow]
    refine Finset.sum_congr rfl fun j _ => ?_
    conv_lhs => rw [(A.coeff j).as_sum_support_C_mul_X_pow]
    rw [map_sum, Finset.sum_mul]
  rw [hA_decomp, map_sum, map_sum, Finset.mul_sum]
  refine Subalgebra.sum_mem _ fun j hj => ?_
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Subalgebra.sum_mem _ fun i hi => ?_
  have hj_ne : A.coeff j ≠ 0 := mem_support_iff.mp hj
  have hi_ne : (A.coeff j).coeff i ≠ 0 := mem_support_iff.mp hi
  have hij : i + j ≤ b := by
    have h1 := (degWZ_le_iff A b).mp hA_deg j hj_ne
    have h2 : i ≤ (A.coeff j).natDegree := le_natDegree_of_ne_zero hi_ne
    omega
  have hC_eq : C.isoInf (algebraMap (Polynomial K) C.KC (Polynomial.C ((A.coeff j).coeff i))) =
      algebraMap (Polynomial K) C.LInf (Polynomial.C ((A.coeff j).coeff i)) := by
    rw [IsScalarTower.algebraMap_apply (Polynomial K) (RatFunc K) C.KC, RatFunc.algebraMap_C,
      C.isoInf_algebraMap, ratInvEquiv_apply, ratInvHom_C, ← RatFunc.algebraMap_C,
      ← IsScalarTower.algebraMap_apply (Polynomial K) (RatFunc K) C.LInf]
  have hX_eq : C.isoInf (algebraMap (Polynomial K) C.KC X) = U⁻¹ := by
    rw [IsScalarTower.algebraMap_apply (Polynomial K) (RatFunc K) C.KC, RatFunc.algebraMap_X,
      C.isoInf_algebraMap, ratInvEquiv_apply, ratInvHom_X, map_inv₀, ← hU_eq]
  have hX_eq2 : algebraMap (RatFunc K) C.LInf (RatFunc.X : RatFunc K)⁻¹ = U⁻¹ := by
    rw [map_inv₀, ← hU_eq]
  have hterm : U ^ b * C.isoInf (C.biWZToKC
        (Polynomial.C (Polynomial.C ((A.coeff j).coeff i) * X ^ i) * X ^ j)) =
      algebraMap (Polynomial K) C.LInf (Polynomial.C ((A.coeff j).coeff i)) *
        (AdjoinRoot.root C.PInfRat : C.LInf) ^ j * U ^ (b - (i + j)) := by
    simp only [map_mul, map_pow, biWZToKC_C, biWZToKC_X, C.isoInf_root, hC_eq, hX_eq, hX_eq2,
      mul_pow, inv_pow]
    have hUsplit : U ^ b = U ^ (b - (i + j)) * U ^ (i + j) := by
      rw [← pow_add, Nat.sub_add_cancel hij]
    rw [hUsplit, pow_add]
    field_simp [hU_ne]
  rw [hterm]
  exact Subalgebra.mul_mem _ (Subalgebra.mul_mem _
    (algebraMap_mem _ _) (Subalgebra.pow_mem _ C.root_PInfRat_mem_OInf j))
    (Subalgebra.pow_mem _ hU_mem _)

/-- At every place `v` of `O_∞`, any `A ∈ K[W][Z]` with `degWZ A ≤ b` and `biWZToKC A ≠ 0`
satisfies `ordV LInf v (isoInf (biWZToKC A)) ≥ -b * ordV LInf v U`. -/
lemma ordV_isoInf_biWZToKC_ge (v : IsDedekindDomain.HeightOneSpectrum C.OInf)
    (A : BiWZ K) (b : ℕ) (hA_deg : degWZ A ≤ b) (hA_ne : C.biWZToKC A ≠ 0) :
    -(b : ℤ) * ordV C.LInf v (algebraMap (Polynomial K) C.LInf X) ≤
      ordV C.LInf v (C.isoInf (C.biWZToKC A)) := by
  set U : C.LInf := algebraMap (Polynomial K) C.LInf X with hU_def
  have hU_ne : U ≠ 0 := by
    have : U = algebraMap (RatFunc K) C.LInf RatFunc.X := by
      rw [hU_def, IsScalarTower.algebraMap_apply (Polynomial K) (RatFunc K) C.LInf, RatFunc.algebraMap_X]
    rw [this]
    exact (map_ne_zero_iff _ (algebraMap (RatFunc K) C.LInf).injective).mpr RatFunc.X_ne_zero
  have hmem := C.U_pow_mul_isoInf_biWZToKC_mem_OInf A b hA_deg
  have hnn : 0 ≤ ordV C.LInf v (U ^ b * C.isoInf (C.biWZToKC A)) :=
    ordV_coe_nonneg C.LInf v ⟨_, hmem⟩
  have hiso_ne : C.isoInf (C.biWZToKC A) ≠ 0 :=
    (map_ne_zero_iff C.isoInf C.isoInf.injective).mpr hA_ne
  rw [ordV_mul C.LInf v (pow_ne_zero b hU_ne) hiso_ne, ordV_pow C.LInf v hU_ne] at hnn
  linarith

/-- Sum of infinity orders of `U`: `∑_{v | ∞} ordV LInf v U = h0 = C.P.natDegree`. -/
lemma sum_ordVOverX_U [IsAlgClosed K] :
    (∑ᶠ v : IsDedekindDomain.HeightOneSpectrum C.OInf,
      ordVOverX (K := K) C.LInf v (algebraMap (Polynomial K) C.LInf X)) = (C.P.natDegree : ℤ) := by
  have hU_eq : algebraMap (Polynomial K) C.LInf X = algebraMap (RatFunc K) C.LInf RatFunc.X := by
    rw [IsScalarTower.algebraMap_apply (Polynomial K) (RatFunc K) C.LInf, RatFunc.algebraMap_X]
  have hU_ne : algebraMap (Polynomial K) C.LInf X ≠ 0 := by
    rw [hU_eq]
    exact (map_ne_zero_iff _ (algebraMap (RatFunc K) C.LInf).injective).mpr RatFunc.X_ne_zero
  have hsum := (sum_ordV_eq_norm_bounds (K := K) C.LInf (algebraMap (Polynomial K) C.LInf X) hU_ne).2
  rw [hsum, hU_eq, Algebra.norm_algebraMap, C.finrank_LInf, ← RatFunc.algebraMap_X, ← map_pow,
    ratOrdX_algebraMap]
  have hord : polyOrdX (X ^ C.P.natDegree : Polynomial K) = C.P.natDegree := by
    rw [polyOrdX]; simpa using Polynomial.rootMultiplicity_X_sub_C_pow (a := (0 : K)) (n := C.P.natDegree)
  rw [hord]

/-- Minimum `v`-adic order of the nonzero coefficients of a polynomial `G ∈ L[V]` (`0` if `G = 0`). -/
noncomputable def polyMinOrdV {O : Type*} [CommRing O] [IsDedekindDomain O]
    (L : Type*) [Field L] [Algebra O L] [IsFractionRing O L]
    (v : IsDedekindDomain.HeightOneSpectrum O) (G : Polynomial L) : ℤ :=
  if h : G.support.Nonempty then
    G.support.inf' h (fun k => ordV L v (G.coeff k))
  else 0

lemma polyMinOrdV_le_coeff {O : Type*} [CommRing O] [IsDedekindDomain O]
    (L : Type*) [Field L] [Algebra O L] [IsFractionRing O L]
    (v : IsDedekindDomain.HeightOneSpectrum O) {G : Polynomial L} {k : ℕ} (hk : G.coeff k ≠ 0) :
    polyMinOrdV L v G ≤ ordV L v (G.coeff k) := by
  have hmem : k ∈ G.support := mem_support_iff.mpr hk
  have hne : G.support.Nonempty := ⟨k, hmem⟩
  simp only [polyMinOrdV, dif_pos hne]
  exact Finset.inf'_le _ hmem

lemma le_polyMinOrdV_iff {O : Type*} [CommRing O] [IsDedekindDomain O]
    (L : Type*) [Field L] [Algebra O L] [IsFractionRing O L]
    (v : IsDedekindDomain.HeightOneSpectrum O) {G : Polynomial L} (hG : G ≠ 0) (m : ℤ) :
    m ≤ polyMinOrdV L v G ↔ ∀ k, G.coeff k ≠ 0 → m ≤ ordV L v (G.coeff k) := by
  have hne : G.support.Nonempty := support_nonempty.mpr hG
  simp only [polyMinOrdV, dif_pos hne, Finset.le_inf'_iff, mem_support_iff]

lemma polyMinOrdV_C {O : Type*} [CommRing O] [IsDedekindDomain O]
    (L : Type*) [Field L] [Algebra O L] [IsFractionRing O L]
    (v : IsDedekindDomain.HeightOneSpectrum O) {c : L} (hc : c ≠ 0) :
    polyMinOrdV L v (Polynomial.C c) = ordV L v c := by
  have hsup : (Polynomial.C c).support = {0} := support_C hc
  have hne : (Polynomial.C c).support.Nonempty := ⟨0, by rw [hsup]; simp⟩
  simp only [polyMinOrdV, dif_pos hne]
  apply le_antisymm
  · have h := Finset.inf'_le (fun k => ordV L v ((Polynomial.C c).coeff k)) (by rw [hsup]; simp : 0 ∈ (Polynomial.C c).support)
    simpa only [coeff_C_zero] using h
  · rw [Finset.le_inf'_iff]
    intro k hk
    rw [hsup, Finset.mem_singleton] at hk
    subst hk
    simp only [coeff_C_zero, le_rfl]

lemma polyMinOrdV_C_mul {O : Type*} [CommRing O] [IsDedekindDomain O]
    (L : Type*) [Field L] [Algebra O L] [IsFractionRing O L]
    (v : IsDedekindDomain.HeightOneSpectrum O) {c : L} (hc : c ≠ 0) {G : Polynomial L} (hG : G ≠ 0) :
    polyMinOrdV L v (Polynomial.C c * G) = ordV L v c + polyMinOrdV L v G := by
  have hcG : Polynomial.C c * G ≠ 0 := mul_ne_zero (C_ne_zero.mpr hc) hG
  apply le_antisymm
  · obtain ⟨k0, hk0_mem, hk0_eq⟩ := Finset.exists_mem_eq_inf' (support_nonempty.mpr hG)
      (fun k => ordV L v (G.coeff k))
    have hk0_ne : G.coeff k0 ≠ 0 := mem_support_iff.mp hk0_mem
    have hle := polyMinOrdV_le_coeff L v (G := Polynomial.C c * G) (k := k0)
      (by rw [coeff_C_mul]; exact mul_ne_zero hc hk0_ne)
    rw [coeff_C_mul, ordV_mul L v hc hk0_ne] at hle
    have hmin_eq : polyMinOrdV L v G = ordV L v (G.coeff k0) := by
      simp only [polyMinOrdV, dif_pos (support_nonempty.mpr hG)]; exact hk0_eq
    linarith
  · rw [le_polyMinOrdV_iff L v hcG]
    intro k hk
    rw [coeff_C_mul] at hk ⊢
    have hGk : G.coeff k ≠ 0 := right_ne_zero_of_mul hk
    rw [ordV_mul L v hc hGk]
    linarith [polyMinOrdV_le_coeff L v hGk]

/-- Primitive scaling in a Dedekind domain `O` at a height-one prime `v`:
for any nonzero `G ∈ L[V]`, there exists `c ∈ L \ {0}` such that `C c * G` has all coefficients
in `O` (`G_v ∈ O[V]`) and `polyMinOrdV L v (C c * G) = 0`. -/
lemma exists_primitive_scaling {O : Type*} [CommRing O] [IsDedekindDomain O]
    (L : Type*) [Field L] [Algebra O L] [IsFractionRing O L]
    (v : IsDedekindDomain.HeightOneSpectrum O) {G : Polynomial L} (hG : G ≠ 0) :
    ∃ (c : L) (Gv : Polynomial O),
      c ≠ 0 ∧ Gv.map (algebraMap O L) = Polynomial.C c * G ∧
      polyMinOrdV L v (Polynomial.C c * G) = 0 := by
  classical
  -- Step 1: clear all denominators of `G` with a single `d0 ∈ O \ {0}`.
  have hden : ∀ k : ℕ, ∃ a d : O, d ≠ 0 ∧ algebraMap O L d * G.coeff k = algebraMap O L a := by
    intro k
    obtain ⟨a, d, hd_mem, hEq⟩ := IsFractionRing.div_surjective (A := O) (G.coeff k)
    have hd0 : d ≠ 0 := nonZeroDivisors.ne_zero hd_mem
    have hdL : algebraMap O L d ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective O L)).mpr hd0
    exact ⟨a, d, hd0, by rw [← hEq, mul_div_cancel₀ _ hdL]⟩
  choose numOf denOf hden0 hden_eq using hden
  let d0 : O := ∏ k ∈ G.support, denOf k
  have hd0_ne : d0 ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ => hden0 k
  have hd0_mem : ∀ k : ℕ, ∃ a : O, algebraMap O L d0 * G.coeff k = algebraMap O L a := by
    intro k
    by_cases hk : k ∈ G.support
    · let rest := ∏ j ∈ G.support.erase k, denOf j
      have hd0_eq : d0 = rest * denOf k := (Finset.prod_erase_mul G.support denOf hk).symm
      refine ⟨rest * numOf k, ?_⟩
      rw [hd0_eq, map_mul, mul_assoc, hden_eq k, map_mul]
    · have h0 : G.coeff k = 0 := by simpa using hk
      exact ⟨0, by simp [h0]⟩
  choose aOf haOf using hd0_mem
  let G0 : Polynomial O := ∑ k ∈ G.support, Polynomial.C (aOf k) * X ^ k
  have hG0_map : G0.map (algebraMap O L) = Polynomial.C (algebraMap O L d0) * G := by
    ext k
    simp only [G0, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
      Polynomial.map_X, finset_sum_coeff, coeff_C_mul]
    by_cases hk : k ∈ G.support
    · rw [Finset.sum_eq_single k]
      · rw [coeff_X_pow, if_pos rfl, mul_one, haOf k]
      · intro j _ hj; rw [coeff_X_pow, if_neg hj.symm, mul_zero]
      · intro h; exact absurd hk h
    · rw [Finset.sum_eq_zero]
      · have h0 : G.coeff k = 0 := by simpa using hk
        simp [h0]
      · intro j hj; have hne : k ≠ j := fun h => hk (h ▸ hj); rw [coeff_X_pow, if_neg hne, mul_zero]
  have hG0_ne : G0 ≠ 0 := by
    intro h0
    have hmul0 : Polynomial.C (algebraMap O L d0) * G = 0 := by rw [← hG0_map, h0, Polynomial.map_zero]
    have hd0L : algebraMap O L d0 ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective O L)).mpr hd0_ne
    exact hG ((mul_eq_zero.mp hmul0).resolve_left (C_ne_zero.mpr hd0L))
  -- Step 2: let `e := min_k intOrdV v (G0.coeff k) ∈ ℕ`.
  have hG0_map_ne : G0.map (algebraMap O L) ≠ 0 := by
    rw [hG0_map]
    exact mul_ne_zero (C_ne_zero.mpr ((map_ne_zero_iff _ (IsFractionRing.injective O L)).mpr hd0_ne)) hG
  have hG0_min_nn : 0 ≤ polyMinOrdV L v (G0.map (algebraMap O L)) := by
    rw [le_polyMinOrdV_iff L v hG0_map_ne]
    intro k _
    rw [coeff_map]
    exact ordV_coe_nonneg L v _
  set e : ℕ := (polyMinOrdV L v (G0.map (algebraMap O L))).toNat
  have he_eq : (e : ℤ) = polyMinOrdV L v (G0.map (algebraMap O L)) := Int.toNat_of_nonneg hG0_min_nn
  -- Step 3: pick `π ∈ v \ v^2` and `s0 ∈ J \ v` where `(π) = v * J`, set `s = s0 ^ e ∉ v`.
  have hlt : v.asIdeal ^ 2 < v.asIdeal := by
    refine lt_of_le_of_ne (by simpa [pow_one] using Ideal.pow_le_pow_right (I := v.asIdeal) (by omega : 1 ≤ 2)) ?_
    intro hEq
    have h1 : v.asIdeal * v.asIdeal = v.asIdeal * ⊤ := by rw [← sq, hEq, Ideal.mul_top]
    exact v.isPrime.ne_top (mul_left_cancel₀ v.ne_bot h1)
  obtain ⟨π, hπ_mem, hπ_nmem⟩ := SetLike.exists_of_lt hlt
  have hπ_ne : π ≠ 0 := fun h0 => hπ_nmem (by rw [h0]; exact (v.asIdeal ^ 2).zero_mem)
  have hv_dvd_π : v.asIdeal ∣ Ideal.span ({π} : Set O) :=
    Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hπ_mem)
  rcases hv_dvd_π with ⟨J, hJ⟩
  have hJ_nle : ¬ (J ≤ v.asIdeal) := by
    intro hle
    apply hπ_nmem
    have h1 : Ideal.span ({π} : Set O) ≤ v.asIdeal ^ 2 := by
      rw [hJ, sq]; exact Ideal.mul_mono_right hle
    exact h1 (Ideal.subset_span (Set.mem_singleton π))
  obtain ⟨s0, hs0_mem, hs0_nmem⟩ := SetLike.not_le_iff_exists.mp hJ_nle
  let s : O := s0 ^ e
  have hs_nmem : s ∉ v.asIdeal := fun h => hs0_nmem (v.isPrime.mem_of_pow_mem e h)
  have hs_ne : s ≠ 0 := fun h0 => hs_nmem (by rw [h0]; exact v.asIdeal.zero_mem)
  -- For every `k`, `π ^ e ∣ s * G0.coeff k` in `O`.
  have hdvd_coeff : ∀ k : ℕ, π ^ e ∣ s * G0.coeff k := by
    intro k
    by_cases hk0 : G0.coeff k = 0
    · simp [hk0]
    · have hord_ge : e ≤ intOrdV v (G0.coeff k) := by
        have h1 := polyMinOrdV_le_coeff L v (G := G0.map (algebraMap O L)) (k := k)
          (by rw [coeff_map]; exact (map_ne_zero_iff _ (IsFractionRing.injective O L)).mpr hk0)
        rw [coeff_map, ordV_coe_eq_intOrdV L v hk0, ← he_eq] at h1
        exact Int.ofNat_le.mp h1
      have hmem_ve : G0.coeff k ∈ v.asIdeal ^ e := (intOrdV_ge_iff_mem_pow v hk0 e).mp hord_ge
      have hmem_Je : s ∈ J ^ e := Ideal.pow_mem_pow hs0_mem e
      have hmem_prod : s * G0.coeff k ∈ (v.asIdeal * J) ^ e := by
        rw [mul_pow, mul_comm (v.asIdeal ^ e) (J ^ e)]
        exact Ideal.mul_mem_mul hmem_Je hmem_ve
      rw [← hJ, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hmem_prod
      exact hmem_prod
  choose qOf hqOf using hdvd_coeff
  let Gv : Polynomial O := ∑ k ∈ G0.support, Polynomial.C (qOf k) * X ^ k
  let c : L := algebraMap O L (s * d0) / algebraMap O L (π ^ e)
  have hπeL : algebraMap O L (π ^ e) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective O L)).mpr (pow_ne_zero e hπ_ne)
  have hsd0L : algebraMap O L (s * d0) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective O L)).mpr (mul_ne_zero hs_ne hd0_ne)
  have hc_ne : c ≠ 0 := div_ne_zero hsd0L hπeL
  have hGv_map : Gv.map (algebraMap O L) = Polynomial.C c * G := by
    have hmul : Polynomial.C (algebraMap O L (π ^ e)) * Gv.map (algebraMap O L) =
        Polynomial.C (algebraMap O L s) * G0.map (algebraMap O L) := by
      ext k
      simp only [Gv, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
        Polynomial.map_X, coeff_C_mul, finset_sum_coeff, coeff_map]
      by_cases hk : k ∈ G0.support
      · rw [Finset.sum_eq_single k]
        · rw [coeff_X_pow, if_pos rfl, mul_one, ← map_mul, ← hqOf k, map_mul]
        · intro j _ hj; rw [coeff_X_pow, if_neg hj.symm, mul_zero]
        · intro h; exact absurd hk h
      · rw [Finset.sum_eq_zero]
        · have h0 : G0.coeff k = 0 := by simpa using hk
          simp [h0]
        · intro j hj; have hne : k ≠ j := fun h => hk (h ▸ hj); rw [coeff_X_pow, if_neg hne, mul_zero]
    rw [hG0_map, ← mul_assoc, ← map_mul, ← map_mul] at hmul
    have hmul2 : Polynomial.C (algebraMap O L (π ^ e)) * Gv.map (algebraMap O L) =
        Polynomial.C (algebraMap O L (π ^ e)) * (Polynomial.C c * G) := by
      rw [hmul, ← mul_assoc, ← map_mul]
      congr 2
      simp only [c]
      rw [mul_div_cancel₀ _ hπeL]
    exact mul_left_cancel₀ (C_ne_zero.mpr hπeL) hmul2
  -- Compute `polyMinOrdV L v (C c * G) = 0`.
  have hord_s : ordV L v (algebraMap O L s) = 0 := by
    rw [ordV_coe_eq_intOrdV L v hs_ne]
    have h0 : intOrdV v s = 0 := by
      by_contra hne
      exact hs_nmem ((intOrdV_pos_iff_mem v hs_ne).mp (Nat.pos_of_ne_zero hne))
    simp [h0]
  have hord_π : ordV L v (algebraMap O L π) = 1 := by
    rw [ordV_coe_eq_intOrdV L v hπ_ne]
    have hge1 : 1 ≤ intOrdV v π := (intOrdV_ge_iff_mem_pow v hπ_ne 1).mpr (by simpa using hπ_mem)
    have hlt2 : ¬ (2 ≤ intOrdV v π) := fun h => hπ_nmem ((intOrdV_ge_iff_mem_pow v hπ_ne 2).mp h)
    omega
  have hmin0 : polyMinOrdV L v (Polynomial.C c * G) = 0 := by
    have hc_eq : Polynomial.C c * G =
        Polynomial.C (algebraMap O L s / algebraMap O L (π ^ e)) * G0.map (algebraMap O L) := by
      rw [hG0_map, ← mul_assoc, ← map_mul]
      congr 2
      simp only [c, map_mul]
      ring
    have hG0map_ne : G0.map (algebraMap O L) ≠ 0 := by
      rw [hG0_map]; exact mul_ne_zero
        (C_ne_zero.mpr ((map_ne_zero_iff _ (IsFractionRing.injective O L)).mpr hd0_ne)) hG
    have hsL : algebraMap O L s ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective O L)).mpr hs_ne
    rw [hc_eq, polyMinOrdV_C_mul L v (div_ne_zero hsL hπeL) hG0map_ne,
      ordV_div L v hsL hπeL, hord_s, map_pow,
      ordV_pow L v ((map_ne_zero_iff _ (IsFractionRing.injective O L)).mpr hπ_ne), hord_π, ← he_eq]
    ring
  exact ⟨c, Gv, hc_ne, hGv_map, hmin0⟩

/-- **Gauss's Lemma at every place `v` of a Dedekind domain `O`:**
`polyMinOrdV L v (A * B) = polyMinOrdV L v A + polyMinOrdV L v B` for nonzero `A, B ∈ L[V]`. -/
lemma polyMinOrdV_mul {O : Type*} [CommRing O] [IsDedekindDomain O]
    (L : Type*) [Field L] [Algebra O L] [IsFractionRing O L]
    (v : IsDedekindDomain.HeightOneSpectrum O) {A B : Polynomial L} (hA : A ≠ 0) (hB : B ≠ 0) :
    polyMinOrdV L v (A * B) = polyMinOrdV L v A + polyMinOrdV L v B := by
  obtain ⟨cA, Av, hcA, hAv_map, hAv_min⟩ := exists_primitive_scaling L v hA
  obtain ⟨cB, Bv, hcB, hBv_map, hBv_min⟩ := exists_primitive_scaling L v hB
  -- Reduce `Av` and `Bv` mod `v.asIdeal` into the polynomial ring over the field `O ⧸ v.asIdeal`.
  haveI : v.asIdeal.IsMaximal := v.isMaximal
  letI : Field (O ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
  let red : Polynomial O →+* Polynomial (O ⧸ v.asIdeal) :=
    Polynomial.mapRingHom (Ideal.Quotient.mk v.asIdeal)
  have hred_ne : ∀ (Gv : Polynomial O) (c : L) (G : Polynomial L),
      c ≠ 0 → G ≠ 0 → Gv.map (algebraMap O L) = Polynomial.C c * G →
      polyMinOrdV L v (Polynomial.C c * G) = 0 → red Gv ≠ 0 := by
    intro Gv c G hc hG hmap hmin h0
    have hall : ∀ k, Gv.coeff k ∈ v.asIdeal := by
      intro k
      have hk := congrArg (fun p : Polynomial (O ⧸ v.asIdeal) => p.coeff k) h0
      simp only [red, coe_mapRingHom, coeff_map, coeff_zero, Ideal.Quotient.eq_zero_iff_mem] at hk
      exact hk
    have hge1 : (1 : ℤ) ≤ polyMinOrdV L v (Polynomial.C c * G) := by
      rw [le_polyMinOrdV_iff L v (mul_ne_zero (C_ne_zero.mpr hc) hG)]
      intro k hk
      have hcoeff : (Polynomial.C c * G).coeff k = algebraMap O L (Gv.coeff k) := by
        rw [← hmap, coeff_map]
      rw [hcoeff] at hk ⊢
      have hneO : Gv.coeff k ≠ 0 := fun h => hk (by rw [h, map_zero])
      rw [ordV_coe_eq_intOrdV L v hneO]
      exact_mod_cast (intOrdV_pos_iff_mem v hneO).mpr (hall k)
    omega
  have hAv_red_ne : red Av ≠ 0 := hred_ne Av cA A hcA hA hAv_map hAv_min
  have hBv_red_ne : red Bv ≠ 0 := hred_ne Bv cB B hcB hB hBv_map hBv_min
  have hAB_red_ne : red (Av * Bv) ≠ 0 := by rw [map_mul]; exact mul_ne_zero hAv_red_ne hBv_red_ne
  -- Therefore some coefficient of `Av * Bv` is outside `v.asIdeal`, so `polyMinOrdV (Av * Bv) = 0`.
  have hABv_map : (Av * Bv).map (algebraMap O L) = Polynomial.C (cA * cB) * (A * B) := by
    rw [Polynomial.map_mul, hAv_map, hBv_map, map_mul]; ring
  have hABv_min : polyMinOrdV L v (Polynomial.C (cA * cB) * (A * B)) = 0 := by
    apply le_antisymm
    · obtain ⟨k0, hk0⟩ : ∃ k0, (red (Av * Bv)).coeff k0 ≠ 0 := by
        by_contra hall; push Not at hall; exact hAB_red_ne (Polynomial.ext hall)
      simp only [red, coe_mapRingHom, coeff_map, ne_eq, Ideal.Quotient.eq_zero_iff_mem] at hk0
      have hneO : (Av * Bv).coeff k0 ≠ 0 := fun h => hk0 (by rw [h]; exact v.asIdeal.zero_mem)
      have hcoeff : (Polynomial.C (cA * cB) * (A * B)).coeff k0 = algebraMap O L ((Av * Bv).coeff k0) := by
        rw [← hABv_map, coeff_map]
      have hle := polyMinOrdV_le_coeff L v (G := Polynomial.C (cA * cB) * (A * B)) (k := k0)
        (by rw [hcoeff]; exact (map_ne_zero_iff _ (IsFractionRing.injective O L)).mpr hneO)
      rw [hcoeff, ordV_coe_eq_intOrdV L v hneO] at hle
      have hord0 : intOrdV v ((Av * Bv).coeff k0) = 0 := by
        by_contra hpos; exact hk0 ((intOrdV_pos_iff_mem v hneO).mp (Nat.pos_of_ne_zero hpos))
      simpa [hord0] using hle
    · rw [le_polyMinOrdV_iff L v (mul_ne_zero (C_ne_zero.mpr (mul_ne_zero hcA hcB)) (mul_ne_zero hA hB))]
      intro k _
      rw [← hABv_map, coeff_map]
      exact ordV_coe_nonneg L v _
  rw [polyMinOrdV_C_mul L v (mul_ne_zero hcA hcB) (mul_ne_zero hA hB), ordV_mul L v hcA hcB] at hABv_min
  rw [polyMinOrdV_C_mul L v hcA hA] at hAv_min
  rw [polyMinOrdV_C_mul L v hcB hB] at hBv_min
  linarith

/-- Indicator `polyMinOrdV L v G` for places `v` lying over `(X) ⊂ K[T]`. -/
noncomputable def polyMinOrdVOverX {O : Type*} [CommRing O] [IsDedekindDomain O]
    [Algebra (Polynomial K) O]
    (L : Type*) [Field L] [Algebra O L] [IsFractionRing O L]
    (v : IsDedekindDomain.HeightOneSpectrum O) (G : Polynomial L) : ℤ := by
  classical
  exact if algebraMap (Polynomial K) O X ∈ v.asIdeal then polyMinOrdV L v G else 0

/-- **Curve Height `H_C(G)`** of a nonzero polynomial `G ∈ K(C)[V]`:
`H_C(G) := -∑_{v finite} min_k ord_v(G_k) - ∑_{v | ∞} min_k ord_v(isoInf G_k)`. -/
noncomputable def curveHeight (G : Polynomial C.KC) : ℤ :=
  -(∑ᶠ v : IsDedekindDomain.HeightOneSpectrum C.OC, polyMinOrdV C.KC v G) -
    (∑ᶠ v : IsDedekindDomain.HeightOneSpectrum C.OInf,
      polyMinOrdVOverX (K := K) C.LInf v (G.map C.isoInf.toRingHom))

/-- Finite support of `v ↦ polyMinOrdV L v G` for any nonzero `G ∈ L[V]`. -/
lemma polyMinOrdV_finite_support {O : Type*} [CommRing O] [IsDedekindDomain O]
    (L : Type*) [Field L] [Algebra O L] [IsFractionRing O L]
    {G : Polynomial L} (hG : G ≠ 0) :
    (Function.support fun v : IsDedekindDomain.HeightOneSpectrum O => polyMinOrdV L v G).Finite := by
  classical
  have hcoeff_fin : ∀ k ∈ G.support,
      {v : IsDedekindDomain.HeightOneSpectrum O | ordV L v (G.coeff k) ≠ 0}.Finite := by
    intro k hk
    have hk0 : G.coeff k ≠ 0 := mem_support_iff.mp hk
    obtain ⟨a, b, hb_mem, hEq⟩ := IsFractionRing.div_surjective (A := O) (G.coeff k)
    have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb_mem
    have ha0 : a ≠ 0 := fun h => hk0 (by rw [← hEq, h, map_zero, zero_div])
    have haL : algebraMap O L a ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective O L)).mpr ha0
    have hbL : algebraMap O L b ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective O L)).mpr hb0
    refine ((intOrdV_finite_support ha0).union (intOrdV_finite_support hb0)).subset ?_
    intro v hv
    rw [Set.mem_setOf_eq, ← hEq, ordV_div L v haL hbL, ordV_coe_eq_intOrdV L v ha0,
      ordV_coe_eq_intOrdV L v hb0] at hv
    by_contra hnot
    rw [Set.mem_union, not_or] at hnot
    have h1 : intOrdV v a = 0 := by_contra fun h => hnot.1 h
    have h2 : intOrdV v b = 0 := by_contra fun h => hnot.2 h
    exact hv (by simp [h1, h2])
  refine (G.support.finite_toSet.biUnion hcoeff_fin).subset ?_
  intro v hv
  rw [Function.mem_support] at hv
  obtain ⟨k0, hk0_mem, hk0_eq⟩ := Finset.exists_mem_eq_inf' (support_nonempty.mpr hG)
    (fun k => ordV L v (G.coeff k))
  have hmin : polyMinOrdV L v G = ordV L v (G.coeff k0) := by
    simp only [polyMinOrdV, dif_pos (support_nonempty.mpr hG)]; exact hk0_eq
  rw [Set.mem_iUnion₂]
  refine ⟨k0, hk0_mem, ?_⟩
  rw [Set.mem_setOf_eq, ← hmin]
  exact hv

lemma curveHeight_C [IsAlgClosed K] {c : C.KC} (hc : c ≠ 0) :
    C.curveHeight (Polynomial.C c) = 0 := by
  have hcInf : C.isoInf c ≠ 0 := (map_ne_zero_iff C.isoInf C.isoInf.injective).mpr hc
  have hmapC : (Polynomial.C c).map C.isoInf.toRingHom = Polynomial.C (C.isoInf c) := by
    rw [Polynomial.map_C]; rfl
  simp only [curveHeight, hmapC]
  have h1 : (fun v : IsDedekindDomain.HeightOneSpectrum C.OC => polyMinOrdV C.KC v (Polynomial.C c)) =
      fun v => ordV C.KC v c := funext fun v => polyMinOrdV_C C.KC v hc
  have h2 : (fun v : IsDedekindDomain.HeightOneSpectrum C.OInf =>
      polyMinOrdVOverX (K := K) C.LInf v (Polynomial.C (C.isoInf c))) =
      fun v => ordVOverX (K := K) C.LInf v (C.isoInf c) := funext fun v => by
    simp only [polyMinOrdVOverX, ordVOverX, polyMinOrdV_C C.LInf v hcInf]
  rw [h1, h2]
  linarith [C.product_formula hc]

private lemma finsum_le_finsum_of_finite {α : Type*} {f g : α → ℤ}
    (hf : (Function.support f).Finite) (hg : (Function.support g).Finite)
    (hle : ∀ x, f x ≤ g x) : (∑ᶠ x, f x) ≤ ∑ᶠ x, g x := by
  classical
  let s : Finset α := hf.toFinset ∪ hg.toFinset
  rw [finsum_eq_sum_of_support_subset f (s := s) (fun x hx => Finset.mem_coe.mpr (Finset.mem_union_left _ (hf.mem_toFinset.mpr hx))),
    finsum_eq_sum_of_support_subset g (s := s) (fun x hx => Finset.mem_coe.mpr (Finset.mem_union_right _ (hg.mem_toFinset.mpr hx)))]
  exact Finset.sum_le_sum fun x _ => hle x

lemma curveHeight_mul {A B : Polynomial C.KC} (hA : A ≠ 0) (hB : B ≠ 0) :
    C.curveHeight (A * B) = C.curveHeight A + C.curveHeight B := by
  classical
  have hAinf : A.map C.isoInf.toRingHom ≠ 0 := fun h =>
    hA (Polynomial.map_injective C.isoInf.toRingHom C.isoInf.injective (by simpa using h))
  have hBinf : B.map C.isoInf.toRingHom ≠ 0 := fun h =>
    hB (Polynomial.map_injective C.isoInf.toRingHom C.isoInf.injective (by simpa using h))
  have hfin1 := polyMinOrdV_finite_support (O := C.OC) C.KC hA
  have hfin2 := polyMinOrdV_finite_support (O := C.OC) C.KC hB
  have hinf1 : (Function.support fun v : IsDedekindDomain.HeightOneSpectrum C.OInf =>
      polyMinOrdVOverX (K := K) C.LInf v (A.map C.isoInf.toRingHom)).Finite :=
    (polyMinOrdV_finite_support (O := C.OInf) C.LInf hAinf).subset fun v hv => by
      rw [Function.mem_support] at hv ⊢
      intro h0; apply hv
      simp only [polyMinOrdVOverX, h0, ite_self]
  have hinf2 : (Function.support fun v : IsDedekindDomain.HeightOneSpectrum C.OInf =>
      polyMinOrdVOverX (K := K) C.LInf v (B.map C.isoInf.toRingHom)).Finite :=
    (polyMinOrdV_finite_support (O := C.OInf) C.LInf hBinf).subset fun v hv => by
      rw [Function.mem_support] at hv ⊢
      intro h0; apply hv
      simp only [polyMinOrdVOverX, h0, ite_self]
  simp only [curveHeight, Polynomial.map_mul]
  have hsum1 : (∑ᶠ v : IsDedekindDomain.HeightOneSpectrum C.OC, polyMinOrdV C.KC v (A * B)) =
      (∑ᶠ v : IsDedekindDomain.HeightOneSpectrum C.OC, polyMinOrdV C.KC v A) +
      (∑ᶠ v : IsDedekindDomain.HeightOneSpectrum C.OC, polyMinOrdV C.KC v B) := by
    simp_rw [polyMinOrdV_mul C.KC _ hA hB]
    exact finsum_add_distrib hfin1 hfin2
  have hsum2 : (∑ᶠ v : IsDedekindDomain.HeightOneSpectrum C.OInf,
        polyMinOrdVOverX (K := K) C.LInf v (A.map C.isoInf.toRingHom * B.map C.isoInf.toRingHom)) =
      (∑ᶠ v : IsDedekindDomain.HeightOneSpectrum C.OInf,
        polyMinOrdVOverX (K := K) C.LInf v (A.map C.isoInf.toRingHom)) +
      (∑ᶠ v : IsDedekindDomain.HeightOneSpectrum C.OInf,
        polyMinOrdVOverX (K := K) C.LInf v (B.map C.isoInf.toRingHom)) := by
    have hpt : ∀ v : IsDedekindDomain.HeightOneSpectrum C.OInf,
        polyMinOrdVOverX (K := K) C.LInf v (A.map C.isoInf.toRingHom * B.map C.isoInf.toRingHom) =
        polyMinOrdVOverX (K := K) C.LInf v (A.map C.isoInf.toRingHom) +
        polyMinOrdVOverX (K := K) C.LInf v (B.map C.isoInf.toRingHom) := by
      intro v
      simp only [polyMinOrdVOverX, polyMinOrdV_mul C.LInf v hAinf hBinf]
      split_ifs <;> ring
    simp_rw [hpt]
    exact finsum_add_distrib hinf1 hinf2
  rw [hsum1, hsum2]; ring

lemma curveHeight_nonneg [IsAlgClosed K] {G : Polynomial C.KC} (hG : G ≠ 0) :
    0 ≤ C.curveHeight G := by
  classical
  have hlc : G.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hG
  have h1 : ∀ v : IsDedekindDomain.HeightOneSpectrum C.OC,
      polyMinOrdV C.KC v G ≤ ordV C.KC v G.leadingCoeff :=
    fun v => polyMinOrdV_le_coeff C.KC v hlc
  have h2 : ∀ v : IsDedekindDomain.HeightOneSpectrum C.OInf,
      polyMinOrdVOverX (K := K) C.LInf v (G.map C.isoInf.toRingHom) ≤
        ordVOverX (K := K) C.LInf v (C.isoInf G.leadingCoeff) := by
    intro v
    simp only [polyMinOrdVOverX, ordVOverX]
    split_ifs
    · have hne : (G.map C.isoInf.toRingHom).coeff G.natDegree ≠ 0 := by
        rw [coeff_map]; exact (map_ne_zero_iff C.isoInf.toRingHom C.isoInf.injective).mpr hlc
      simpa [coeff_map] using polyMinOrdV_le_coeff C.LInf v hne
    · exact le_rfl
  have hlc_fin : (Function.support fun v : IsDedekindDomain.HeightOneSpectrum C.OC =>
      ordV C.KC v G.leadingCoeff).Finite := by
    have hfun : (fun v : IsDedekindDomain.HeightOneSpectrum C.OC => ordV C.KC v G.leadingCoeff) =
        fun v => polyMinOrdV C.KC v (Polynomial.C G.leadingCoeff) :=
      funext fun v => (polyMinOrdV_C C.KC v hlc).symm
    rw [hfun]
    exact polyMinOrdV_finite_support (O := C.OC) C.KC (C_ne_zero.mpr hlc)
  have hlc_inf : (Function.support fun v : IsDedekindDomain.HeightOneSpectrum C.OInf =>
      ordVOverX (K := K) C.LInf v (C.isoInf G.leadingCoeff)).Finite := by
    have hlcI : C.isoInf G.leadingCoeff ≠ 0 := (map_ne_zero_iff C.isoInf C.isoInf.injective).mpr hlc
    refine (polyMinOrdV_finite_support (O := C.OInf) C.LInf (C_ne_zero.mpr hlcI)).subset fun v hv => ?_
    rw [Function.mem_support] at hv ⊢
    rw [polyMinOrdV_C C.LInf v hlcI]
    intro h0; apply hv
    simp only [ordVOverX, h0, ite_self]
  have hGinf : G.map C.isoInf.toRingHom ≠ 0 := fun h =>
    hG (Polynomial.map_injective C.isoInf.toRingHom C.isoInf.injective (by simpa using h))
  have hGinf_fin : (Function.support fun v : IsDedekindDomain.HeightOneSpectrum C.OInf =>
      polyMinOrdVOverX (K := K) C.LInf v (G.map C.isoInf.toRingHom)).Finite :=
    (polyMinOrdV_finite_support (O := C.OInf) C.LInf hGinf).subset fun v hv => by
      rw [Function.mem_support] at hv ⊢
      intro h0; apply hv
      simp only [polyMinOrdVOverX, h0, ite_self]
  have hs1 := finsum_le_finsum_of_finite (polyMinOrdV_finite_support (O := C.OC) C.KC hG) hlc_fin h1
  have hs2 := finsum_le_finsum_of_finite hGinf_fin hlc_inf h2
  have hpf := C.product_formula hlc
  simp only [curveHeight]
  linarith

/-- Infinity degree bound for any `F ∈ K[W][Z][V]` with `degWVZ F ≤ b` whose image
`F_C := F.map biWZToKC ∈ K(C)[V]` is nonzero:
`-∑_{v | ∞} min_k ord_v(isoInf F_{C, k}) ≤ h0 * b`. -/
theorem neg_sum_inf_polyMinOrdV_le [IsAlgClosed K]
    (F : TriWZV K) (b : ℕ) (hF_deg : degWVZ F ≤ b) (hF_ne : F.map C.biWZToKC ≠ 0) :
    -(∑ᶠ v : IsDedekindDomain.HeightOneSpectrum C.OInf,
      polyMinOrdVOverX (K := K) C.LInf v ((F.map C.biWZToKC).map C.isoInf.toRingHom)) ≤
      (C.P.natDegree : ℤ) * (b : ℤ) := by
  classical
  have hF_inf_ne : (F.map C.biWZToKC).map C.isoInf.toRingHom ≠ 0 := fun h =>
    hF_ne (Polynomial.map_injective C.isoInf.toRingHom C.isoInf.injective (by simpa using h))
  have hpt : ∀ v : IsDedekindDomain.HeightOneSpectrum C.OInf,
      -(b : ℤ) * ordVOverX (K := K) C.LInf v (algebraMap (Polynomial K) C.LInf X) ≤
        polyMinOrdVOverX (K := K) C.LInf v ((F.map C.biWZToKC).map C.isoInf.toRingHom) := by
    intro v
    simp only [polyMinOrdVOverX, ordVOverX]
    split_ifs
    · rw [le_polyMinOrdV_iff C.LInf v hF_inf_ne]
      intro k hk
      rw [coeff_map, coeff_map] at hk ⊢
      have hk_ne : C.biWZToKC (F.coeff k) ≠ 0 := fun h => hk (by rw [h, map_zero])
      have hFk_ne : F.coeff k ≠ 0 := fun h => hk_ne (by rw [h, map_zero])
      have hFk_deg : degWZ (F.coeff k) ≤ b := by
        have := (degWVZ_le_iff F b).mp hF_deg k hFk_ne
        omega
      exact C.ordV_isoInf_biWZToKC_ge v (F.coeff k) b hFk_deg hk_ne
    · simp
  have hU_fin : (Function.support fun v : IsDedekindDomain.HeightOneSpectrum C.OInf =>
      -(b : ℤ) * ordVOverX (K := K) C.LInf v (algebraMap (Polynomial K) C.LInf X)).Finite := by
    have hU_ne : algebraMap (Polynomial K) C.OInf X ≠ 0 := by
      intro h0
      have h1 : algebraMap (Polynomial K) C.LInf X = 0 := by
        rw [IsScalarTower.algebraMap_apply (Polynomial K) C.OInf C.LInf, h0, map_zero]
      rw [IsScalarTower.algebraMap_apply (Polynomial K) (RatFunc K) C.LInf, RatFunc.algebraMap_X] at h1
      exact RatFunc.X_ne_zero ((algebraMap (RatFunc K) C.LInf).injective (h1.trans (map_zero _).symm))
    refine (intOrdV_finite_support hU_ne).subset fun v hv => ?_
    rw [Function.mem_support] at hv
    intro h0
    apply hv
    have hUeq : ordV C.LInf v (algebraMap (Polynomial K) C.LInf X) = 0 := by
      rw [IsScalarTower.algebraMap_apply (Polynomial K) C.OInf C.LInf,
        ordV_coe_eq_intOrdV C.LInf v hU_ne, h0, Nat.cast_zero]
    simp [ordVOverX, hUeq]
  have hF_fin : (Function.support fun v : IsDedekindDomain.HeightOneSpectrum C.OInf =>
      polyMinOrdVOverX (K := K) C.LInf v ((F.map C.biWZToKC).map C.isoInf.toRingHom)).Finite :=
    (polyMinOrdV_finite_support (O := C.OInf) C.LInf hF_inf_ne).subset fun v hv => by
      rw [Function.mem_support] at hv ⊢
      intro h0; apply hv
      simp only [polyMinOrdVOverX, h0, ite_self]
  have hle := finsum_le_finsum_of_finite hU_fin hF_fin hpt
  rw [← mul_finsum, C.sum_ordVOverX_U] at hle
  linarith

-- ============================================================================
-- Section 4: Point lifting, DVR Sylvester nullity bound, and curve counting
-- ============================================================================

/-- Residue evaluation homomorphism `O_C →+* K` at a height-one prime `v` of `O_C`. -/
noncomputable def resMap [IsAlgClosed K]
    (v : IsDedekindDomain.HeightOneSpectrum C.OC) : C.OC →+* K :=
  haveI : Algebra.IsIntegral (Polynomial K) C.OC :=
    ⟨fun y => IsIntegral.tower_bot (R := Polynomial K) (A := C.OC) (B := C.KC)
      Subtype.val_injective y.2⟩
  (residueAlgEquiv (K := K) v).toRingHom.comp (Ideal.Quotient.mk v.asIdeal)

lemma resMap_surjective [IsAlgClosed K]
    (v : IsDedekindDomain.HeightOneSpectrum C.OC) : Function.Surjective (C.resMap v) := by
  haveI : Algebra.IsIntegral (Polynomial K) C.OC :=
    ⟨fun y => IsIntegral.tower_bot (R := Polynomial K) (A := C.OC) (B := C.KC)
      Subtype.val_injective y.2⟩
  exact (residueAlgEquiv (K := K) v).surjective.comp Ideal.Quotient.mk_surjective

lemma resMap_ker [IsAlgClosed K]
    (v : IsDedekindDomain.HeightOneSpectrum C.OC) : RingHom.ker (C.resMap v) = v.asIdeal := by
  haveI : Algebra.IsIntegral (Polynomial K) C.OC :=
    ⟨fun y => IsIntegral.tower_bot (R := Polynomial K) (A := C.OC) (B := C.KC)
      Subtype.val_injective y.2⟩
  ext x
  rw [RingHom.mem_ker]
  change (residueAlgEquiv (K := K) v) (Ideal.Quotient.mk v.asIdeal x) = 0 ↔ x ∈ v.asIdeal
  rw [map_eq_zero_iff _ (residueAlgEquiv (K := K) v).injective, Ideal.Quotient.eq_zero_iff_mem]

lemma resMap_algebraMap_K [IsAlgClosed K]
    (v : IsDedekindDomain.HeightOneSpectrum C.OC) (c : K) :
    C.resMap v (algebraMap K C.OC c) = c := by
  haveI : Algebra.IsIntegral (Polynomial K) C.OC :=
    ⟨fun y => IsIntegral.tower_bot (R := Polynomial K) (A := C.OC) (B := C.KC)
      Subtype.val_injective y.2⟩
  change (residueAlgEquiv (K := K) v) (algebraMap K (C.OC ⧸ v.asIdeal) c) = c
  exact (residueAlgEquiv (K := K) v).commutes c

/-- Point-lifting on the curve `C`: every finite point `(w, z0) ∈ K × K` with `P(w, z0) = 0`
lifts to a height-one prime `v` of `O_C` whose residue map `resMap v` agrees with `evalWZ w z0`
on `K[W][Z]`. -/
lemma exists_place_over_point [IsAlgClosed K] (w z0 : K) (hPz : evalWZ w z0 C.P = 0) :
    ∃ v : IsDedekindDomain.HeightOneSpectrum C.OC,
      ∀ A : BiWZ K, C.resMap v (C.biWZToOC A) = evalWZ w z0 A := by
  let AC : Subring C.OC := C.biWZToOC.range
  have hwell : ∀ A1 A2 : BiWZ K, C.biWZToOC A1 = C.biWZToOC A2 → evalWZ w z0 A1 = evalWZ w z0 A2 := by
    intro A1 A2 hEq
    have hdiff0 : C.biWZToKC (A1 - A2) = 0 := by
      rw [biWZToKC, RingHom.comp_apply, map_sub, hEq, sub_self, map_zero]
    rcases (C.biWZToKC_eq_zero_iff_dvd (A1 - A2)).mp hdiff0 with ⟨Q, hQ⟩
    have hev : evalWZ w z0 (A1 - A2) = 0 := by rw [hQ, map_mul, hPz, zero_mul]
    rw [map_sub, sub_eq_zero] at hev
    exact hev
  let evalAC : AC →+* K :=
    { toFun := fun x => evalWZ w z0 x.2.choose
      map_one' := by
        have h1 : C.biWZToOC (1 : AC).2.choose = C.biWZToOC 1 := by
          rw [map_one]; exact (1 : AC).2.choose_spec
        rw [hwell _ 1 h1, map_one]
      map_mul' := fun x y => by
        have hxy : C.biWZToOC (x * y).2.choose = C.biWZToOC (x.2.choose * y.2.choose) := by
          rw [map_mul, x.2.choose_spec, y.2.choose_spec]
          exact (x * y).2.choose_spec
        rw [hwell _ _ hxy, map_mul]
      map_zero' := by
        have h0 : C.biWZToOC (0 : AC).2.choose = C.biWZToOC 0 := by
          rw [map_zero]; exact (0 : AC).2.choose_spec
        rw [hwell _ 0 h0, map_zero]
      map_add' := fun x y => by
        have hxy : C.biWZToOC (x + y).2.choose = C.biWZToOC (x.2.choose + y.2.choose) := by
          rw [map_add, x.2.choose_spec, y.2.choose_spec]
          exact (x + y).2.choose_spec
        rw [hwell _ _ hxy, map_add] }
  have hevalAC_biWZ : ∀ A : BiWZ K, evalAC ⟨C.biWZToOC A, ⟨A, rfl⟩⟩ = evalWZ w z0 A := by
    intro A
    exact hwell _ A (show C.biWZToOC (⟨C.biWZToOC A, ⟨A, rfl⟩⟩ : AC).2.choose = C.biWZToOC A from
      (⟨C.biWZToOC A, ⟨A, rfl⟩⟩ : AC).2.choose_spec)
  have hevalAC_surj : Function.Surjective evalAC := by
    intro c
    refine ⟨⟨C.biWZToOC (Polynomial.C (Polynomial.C c)), ⟨_, rfl⟩⟩, ?_⟩
    rw [hevalAC_biWZ]; simp
  let m : Ideal AC := RingHom.ker evalAC
  have hm_prime : m.IsPrime := (RingHom.ker_isMaximal_of_surjective evalAC hevalAC_surj).isPrime
  letI : Algebra AC C.OC := RingHom.toAlgebra AC.subtype
  haveI : Algebra.IsIntegral AC C.OC := by
    refine ⟨fun x => ?_⟩
    have hx_int : IsIntegral (Polynomial K) x :=
      IsIntegral.tower_bot (R := Polynomial K) (A := C.OC) (B := C.KC) Subtype.val_injective x.2
    rcases hx_int with ⟨f, hmon, hf⟩
    let φ : Polynomial K →+* AC :=
      { toFun := fun p => ⟨algebraMap (Polynomial K) C.OC p, ⟨Polynomial.C p, by simp [biWZToOC]⟩⟩
        map_one' := by ext; simp
        map_mul' := fun a b => by ext; simp
        map_zero' := by ext; simp
        map_add' := fun a b => by ext; simp }
    refine ⟨f.map φ, hmon.map φ, ?_⟩
    rw [Polynomial.eval₂_map]
    have hcomp : (algebraMap AC C.OC).comp φ = algebraMap (Polynomial K) C.OC := by
      refine RingHom.ext fun p => rfl
    rw [hcomp]
    exact hf
  haveI : Module.IsTorsionFree AC C.OC :=
    ⟨fun r hr x y hxy => by
      change (r : C.OC) * x = (r : C.OC) * y at hxy
      exact mul_left_cancel₀ (fun h => hr.ne_zero (Subtype.ext h)) hxy⟩
  obtain ⟨Q, _, hQ_prime, hQ_over⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral (R := AC) (S := C.OC) m ⊥ (by simp)
  have hQ_ne_bot : Q ≠ ⊥ := by
    intro hbot
    let t : AC := ⟨C.biWZToOC (Polynomial.C (X - Polynomial.C w)), ⟨_, rfl⟩⟩
    have ht_mem : t ∈ m := by
      rw [RingHom.mem_ker, hevalAC_biWZ]; simp
    have ht_Q : C.biWZToOC (Polynomial.C (X - Polynomial.C w)) ∈ Q := by
      rw [← hQ_over] at ht_mem
      exact Ideal.mem_comap.mp ht_mem
    rw [hbot, Ideal.mem_bot] at ht_Q
    have hKC0 : C.biWZToKC (Polynomial.C (X - Polynomial.C w)) = 0 := by
      rw [biWZToKC, RingHom.comp_apply, ht_Q, map_zero]
    rw [C.biWZToKC_C] at hKC0
    have hX0 : (X - Polynomial.C w : Polynomial K) = 0 := by
      rw [IsScalarTower.algebraMap_apply (Polynomial K) (RatFunc K) C.KC] at hKC0
      have hrf0 : algebraMap (Polynomial K) (RatFunc K) (X - Polynomial.C w) = 0 :=
        (algebraMap (RatFunc K) C.KC).injective (hKC0.trans (map_zero (algebraMap (RatFunc K) C.KC)).symm)
      exact IsFractionRing.injective (Polynomial K) (RatFunc K)
        (hrf0.trans (map_zero (algebraMap (Polynomial K) (RatFunc K))).symm)
    exact Polynomial.X_sub_C_ne_zero w hX0
  let v : IsDedekindDomain.HeightOneSpectrum C.OC := ⟨Q, hQ_prime, hQ_ne_bot⟩
  refine ⟨v, fun A => ?_⟩
  have hdiff_m : (⟨C.biWZToOC (A - Polynomial.C (Polynomial.C (evalWZ w z0 A))), ⟨_, rfl⟩⟩ : AC) ∈ m := by
    rw [RingHom.mem_ker, hevalAC_biWZ, map_sub]; simp
  have hdiff_v : C.biWZToOC (A - Polynomial.C (Polynomial.C (evalWZ w z0 A))) ∈ v.asIdeal := by
    rw [← hQ_over] at hdiff_m
    exact Ideal.mem_comap.mp hdiff_m
  have hres0 : C.resMap v (C.biWZToOC (A - Polynomial.C (Polynomial.C (evalWZ w z0 A)))) = 0 := by
    rw [← RingHom.mem_ker, C.resMap_ker]; exact hdiff_v
  have hC_eq : C.biWZToOC (Polynomial.C (Polynomial.C (evalWZ w z0 A))) =
      algebraMap K C.OC (evalWZ w z0 A) := by
    simp only [biWZToOC, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
    rw [IsScalarTower.algebraMap_apply K (Polynomial K) C.OC]
    rfl
  rw [map_sub, hC_eq, map_sub, C.resMap_algebraMap_K, sub_eq_zero] at hres0
  exact hres0

/-- Distinct points on the curve `C` cannot lift to the same place `v`. -/
lemma eq_of_place_over_points [IsAlgClosed K]
    (v : IsDedekindDomain.HeightOneSpectrum C.OC) (w1 z1 w2 z2 : K)
    (h1 : ∀ A : BiWZ K, C.resMap v (C.biWZToOC A) = evalWZ w1 z1 A)
    (h2 : ∀ A : BiWZ K, C.resMap v (C.biWZToOC A) = evalWZ w2 z2 A) :
    w1 = w2 ∧ z1 = z2 := by
  have hw := (h1 (Polynomial.C X)).symm.trans (h2 (Polynomial.C X))
  have hz := (h1 X).symm.trans (h2 X)
  simp at hw hz
  exact ⟨hw, hz⟩

/-- Reduction of `F.map biWZToOC` along `resMap v` agrees with `evalWZV_V w z0 F`. -/
lemma map_resMap_biWZToOC_eq_evalWZV_V [IsAlgClosed K]
    (v : IsDedekindDomain.HeightOneSpectrum C.OC) (w z0 : K)
    (hv : ∀ A : BiWZ K, C.resMap v (C.biWZToOC A) = evalWZ w z0 A) (F : TriWZV K) :
    (F.map C.biWZToOC).map (C.resMap v) = evalWZV_V w z0 F := by
  rw [Polynomial.map_map]
  change F.map ((C.resMap v).comp C.biWZToOC) = F.map (evalWZ w z0)
  congr 1
  exact RingHom.ext hv

/-- Helper: if `x ∈ L` has `ordV L v x ≥ 0`, we can write `x = a / b` with `a, b ∈ O` and
`b ∉ v.asIdeal`. -/
lemma exists_frac_denom_not_mem {O : Type*} [CommRing O] [IsDedekindDomain O]
    (L : Type*) [Field L] [Algebra O L] [IsFractionRing O L]
    (v : IsDedekindDomain.HeightOneSpectrum O) {x : L} (hx : 0 ≤ ordV L v x) :
    ∃ a b : O, b ∉ v.asIdeal ∧ algebraMap O L b * x = algebraMap O L a := by
  by_cases hx0 : x = 0
  · refine ⟨0, 1, fun h => v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h isUnit_one), by simp [hx0]⟩
  obtain ⟨a, b, hb_mem, hx_eq⟩ := IsFractionRing.div_surjective (A := O) x
  have hb_ne : b ≠ 0 := nonZeroDivisors.ne_zero hb_mem
  have ha_ne : a ≠ 0 := fun h => hx0 (by rw [← hx_eq, h, map_zero, zero_div])
  have haL : algebraMap O L a ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective O L)).mpr ha_ne
  have hbL : algebraMap O L b ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective O L)).mpr hb_ne
  rw [← hx_eq, ordV_div L v haL hbL, ordV_coe_eq_intOrdV L v ha_ne, ordV_coe_eq_intOrdV L v hb_ne] at hx
  have hba : intOrdV v b ≤ intOrdV v a := by omega
  set e := intOrdV v b
  have hlt : v.asIdeal ^ 2 < v.asIdeal := by
    refine lt_of_le_of_ne (by simpa [pow_one] using Ideal.pow_le_pow_right (I := v.asIdeal) (by omega : 1 ≤ 2)) ?_
    intro hEq
    have h1 : v.asIdeal * v.asIdeal = v.asIdeal * ⊤ := by rw [← sq, hEq, Ideal.mul_top]
    exact v.isPrime.ne_top (mul_left_cancel₀ v.ne_bot h1)
  obtain ⟨π, hπ_mem, hπ_nmem⟩ := SetLike.exists_of_lt hlt
  have hπ_ne : π ≠ 0 := fun h0 => hπ_nmem (by rw [h0]; exact (v.asIdeal ^ 2).zero_mem)
  rcases Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hπ_mem) with ⟨J, hJ⟩
  have hJ_nle : ¬ (J ≤ v.asIdeal) := by
    intro hle
    apply hπ_nmem
    have h1 : Ideal.span ({π} : Set O) ≤ v.asIdeal ^ 2 := by rw [hJ, sq]; exact Ideal.mul_mono_right hle
    exact h1 (Ideal.subset_span (Set.mem_singleton π))
  obtain ⟨s0, hs0_mem, hs0_nmem⟩ := SetLike.not_le_iff_exists.mp hJ_nle
  let s : O := s0 ^ e
  have hs_nmem : s ∉ v.asIdeal := fun h => hs0_nmem (v.isPrime.mem_of_pow_mem e h)
  have hs_ne : s ≠ 0 := fun h0 => hs_nmem (by rw [h0]; exact v.asIdeal.zero_mem)
  have hdvd_elem : ∀ u : O, u ∈ v.asIdeal ^ e → π ^ e ∣ s * u := by
    intro u hu
    have hmem : s * u ∈ (v.asIdeal * J) ^ e := by
      rw [mul_pow, mul_comm (v.asIdeal ^ e) (J ^ e)]
      exact Ideal.mul_mem_mul (Ideal.pow_mem_pow hs0_mem e) hu
    rw [← hJ, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hmem
    exact hmem
  obtain ⟨a', ha'⟩ := hdvd_elem a ((intOrdV_ge_iff_mem_pow v ha_ne e).mp hba)
  obtain ⟨b', hb'⟩ := hdvd_elem b ((intOrdV_ge_iff_mem_pow v hb_ne e).mp le_rfl)
  have hb'_nmem : b' ∉ v.asIdeal := by
    intro hb'v
    have hord_π : intOrdV v π = 1 := by
      have h1 := (intOrdV_ge_iff_mem_pow v hπ_ne 1).mpr (by simpa using hπ_mem)
      have h2 : ¬ (2 ≤ intOrdV v π) := fun h => hπ_nmem ((intOrdV_ge_iff_mem_pow v hπ_ne 2).mp h)
      omega
    have hord_s : intOrdV v s = 0 := by
      by_contra hpos; exact hs_nmem ((intOrdV_pos_iff_mem v hs_ne).mp (Nat.pos_of_ne_zero hpos))
    have hb'_ne : b' ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hb'; exact mul_ne_zero hs_ne hb_ne hb'
    have hord_eq : ordV L v (algebraMap O L (s * b)) = ordV L v (algebraMap O L (π ^ e * b')) := by
      rw [hb']
    have hπe_map : algebraMap O L (π ^ e) = (algebraMap O L π) ^ e := map_pow _ _ _
    rw [map_mul, map_mul, hπe_map,
      ordV_mul L v ((map_ne_zero_iff _ (IsFractionRing.injective O L)).mpr hs_ne) hbL,
      ordV_mul L v (pow_ne_zero e ((map_ne_zero_iff _ (IsFractionRing.injective O L)).mpr hπ_ne))
        ((map_ne_zero_iff _ (IsFractionRing.injective O L)).mpr hb'_ne),
      ordV_pow L v ((map_ne_zero_iff _ (IsFractionRing.injective O L)).mpr hπ_ne),
      ordV_coe_eq_intOrdV L v hs_ne, ordV_coe_eq_intOrdV L v hb_ne,
      ordV_coe_eq_intOrdV L v hπ_ne, ordV_coe_eq_intOrdV L v hb'_ne, hord_s, hord_π] at hord_eq
    have hb'_pos : 0 < intOrdV v b' := (intOrdV_pos_iff_mem v hb'_ne).mpr hb'v
    omega
  refine ⟨a', b', hb'_nmem, ?_⟩
  have hπeL : algebraMap O L (π ^ e) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective O L)).mpr (pow_ne_zero e hπ_ne)
  apply mul_left_cancel₀ hπeL
  rw [← mul_assoc, ← map_mul, ← hb', ← map_mul, ← ha', map_mul, map_mul, mul_assoc, ← hx_eq,
    mul_div_cancel₀ _ hbL]

/-- If `G ∈ K(C)[V]` divides `F.map biWZToKC` in `K(C)[V]`, and at a lifted place `v` over `(w, z0)`
a primitive scaling `G_v ∈ O_C[V]` of `G` vanishes at `v0` mod `v`, then `evalWVZ w v0 z0 F = 0`. -/
lemma evalWVZ_eq_zero_of_dvd_and_prim_root [IsAlgClosed K]
    (v : IsDedekindDomain.HeightOneSpectrum C.OC) (w v0 z0 : K)
    (hv : ∀ A : BiWZ K, C.resMap v (C.biWZToOC A) = evalWZ w z0 A)
    {G : Polynomial C.KC} {c : C.KC} {Gv : Polynomial C.OC}
    (hc : c ≠ 0) (hGv_map : Gv.map (algebraMap C.OC C.KC) = Polynomial.C c * G)
    (hGv_min : polyMinOrdV C.KC v (Polynomial.C c * G) = 0)
    (hroot : (Gv.map (C.resMap v)).eval v0 = 0)
    (F : TriWZV K) (hdvd : G ∣ F.map C.biWZToKC) :
    evalWVZ w v0 z0 F = 0 := by
  by_cases hF0 : F.map C.biWZToKC = 0
  · have hFO0 : F.map C.biWZToOC = 0 := by
      apply Polynomial.map_injective (algebraMap C.OC C.KC) (IsFractionRing.injective C.OC C.KC)
      rw [Polynomial.map_map, Polynomial.map_zero]
      exact hF0
    have hev : evalWZV_V w z0 F = 0 := by
      rw [← C.map_resMap_biWZToOC_eq_evalWZV_V v w z0 hv F, hFO0, Polynomial.map_zero]
    simp [evalWVZ, hev]
  · rcases hdvd with ⟨Q0, hQ0⟩
    have hG_ne : G ≠ 0 := fun h0 => hF0 (by rw [hQ0, h0, zero_mul])
    let Q : Polynomial C.KC := Polynomial.C c⁻¹ * Q0
    have hQ_ne : Q ≠ 0 := by
      intro h0
      apply hF0
      rw [hQ0]
      have hQ00 : Q0 = 0 := by
        have h1 : Polynomial.C c * Q = Polynomial.C c * 0 := congrArg (Polynomial.C c * ·) h0
        simp only [Q, mul_zero, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hc, map_one, one_mul] at h1
        exact h1
      rw [hQ00, mul_zero]
    have hfact : F.map C.biWZToKC = (Polynomial.C c * G) * Q := by
      rw [hQ0]
      simp only [Q]
      calc G * Q0 = (Polynomial.C c * Polynomial.C c⁻¹) * (G * Q0) := by
            rw [← map_mul, mul_inv_cancel₀ hc, map_one, one_mul]
        _ = Polynomial.C c * G * (Polynomial.C c⁻¹ * Q0) := by ring
    -- By Gauss's lemma, `polyMinOrdV C.KC v Q ≥ 0`.
    have hF_min_nn : 0 ≤ polyMinOrdV C.KC v (F.map C.biWZToKC) := by
      rw [le_polyMinOrdV_iff C.KC v hF0]
      intro k _
      rw [coeff_map, biWZToKC, RingHom.comp_apply]
      exact ordV_coe_nonneg C.KC v _
    have hQ_min_nn : 0 ≤ polyMinOrdV C.KC v Q := by
      have hmul := polyMinOrdV_mul C.KC v (mul_ne_zero (C_ne_zero.mpr hc) hG_ne) hQ_ne
      rw [← hfact, hGv_min, zero_add] at hmul
      linarith
    -- Write every coefficient `Q.coeff k = a_k / b_k` with `b_k ∉ v.asIdeal`, take `b := ∏ b_k ∉ v`.
    have hcoeff_frac : ∀ k : ℕ, ∃ a b : C.OC, b ∉ v.asIdeal ∧
        algebraMap C.OC C.KC b * Q.coeff k = algebraMap C.OC C.KC a := by
      intro k
      by_cases hk : Q.coeff k = 0
      · exact ⟨0, 1, fun h => v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h isUnit_one), by simp [hk]⟩
      · exact exists_frac_denom_not_mem C.KC v (hQ_min_nn.trans (polyMinOrdV_le_coeff C.KC v hk))
    choose aOf bOf hb_nmem hfrac using hcoeff_frac
    let b : C.OC := ∏ k ∈ Q.support, bOf k
    have hb_not_v : b ∉ v.asIdeal := by
      classical
      have hprod_nmem : ∀ (s : Finset ℕ), (∀ k ∈ s, bOf k ∉ v.asIdeal) →
          (∏ k ∈ s, bOf k) ∉ v.asIdeal := by
        intro s hs
        induction s using Finset.induction_on with
        | empty => simp; exact fun h => v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h isUnit_one)
        | insert a s ha ih =>
          rw [Finset.prod_insert ha]
          intro hmem
          rcases v.isPrime.mem_or_mem hmem with h1 | h2
          · exact hs a (Finset.mem_insert_self a s) h1
          · exact ih (fun k hk => hs k (Finset.mem_insert_of_mem hk)) h2
      exact hprod_nmem Q.support fun k _ => hb_nmem k
    have hQ_int : ∃ QO : Polynomial C.OC,
        QO.map (algebraMap C.OC C.KC) = Polynomial.C (algebraMap C.OC C.KC b) * Q := by
      have hcoef : ∀ k : ℕ, ∃ ak : C.OC, algebraMap C.OC C.KC b * Q.coeff k = algebraMap C.OC C.KC ak := by
        intro k
        by_cases hk : k ∈ Q.support
        · let rest := ∏ j ∈ Q.support.erase k, bOf j
          have hb_eq : b = rest * bOf k := (Finset.prod_erase_mul Q.support bOf hk).symm
          refine ⟨rest * aOf k, ?_⟩
          rw [hb_eq, map_mul, mul_assoc, hfrac k, map_mul]
        · have h0 : Q.coeff k = 0 := by simpa using hk
          exact ⟨0, by simp [h0]⟩
      choose ak hak using hcoef
      refine ⟨∑ k ∈ Q.support, Polynomial.C (ak k) * X ^ k, ?_⟩
      ext k
      simp only [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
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
    rcases hQ_int with ⟨QO, hQO⟩
    -- Lift `C b * (F.map biWZToOC) = Gv * QO` to `O_C[V]`.
    have hOC_eq : Polynomial.C b * F.map C.biWZToOC = Gv * QO := by
      apply Polynomial.map_injective (algebraMap C.OC C.KC) (IsFractionRing.injective C.OC C.KC)
      rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_map, Polynomial.map_mul,
        hGv_map, hQO]
      change Polynomial.C (algebraMap C.OC C.KC b) * F.map C.biWZToKC = _
      rw [hfact]; ring
    have hres_eq := congrArg (fun p : Polynomial C.OC => (p.map (C.resMap v)).eval v0) hOC_eq
    simp only [Polynomial.map_mul, Polynomial.map_C, eval_mul, eval_C, hroot, zero_mul] at hres_eq
    have hrb_ne : C.resMap v b ≠ 0 := by
      intro h0; exact hb_not_v ((C.resMap_ker v) ▸ h0)
    have hF_eval0 : ((F.map C.biWZToOC).map (C.resMap v)).eval v0 = 0 :=
      (mul_eq_zero.mp hres_eq).resolve_left hrb_ne
    rw [C.map_resMap_biWZToOC_eq_evalWZV_V v w z0 hv F] at hF_eval0
    exact hF_eval0

/-- **DVR / Dedekind Sylvester Nullity Bound at a single place `v`:**
If `G, F ∈ O[V]` have `natDegree G ≤ m`, `natDegree F ≤ n`, `1 ≤ m + n`, and `roots : Finset K`
is a set of common roots of `G.map res` and `F.map res` with `roots.card ≤ m + n`, then
`Polynomial.resultant G F m n ∈ v.asIdeal ^ roots.card`. -/
lemma resultant_mem_pow_of_common_roots {O : Type*} [CommRing O] [IsDedekindDomain O]
    (v : IsDedekindDomain.HeightOneSpectrum O)
    (res : O →+* K) (hres_surj : Function.Surjective res) (hres_ker : RingHom.ker res = v.asIdeal)
    (G F : Polynomial O) (m n : ℕ)
    (hG : G.natDegree ≤ m) (hF : F.natDegree ≤ n)
    (roots : Finset K) (hcard_le : roots.card ≤ m + n)
    (hroots : ∀ a ∈ roots, (G.map res).eval a = 0 ∧ (F.map res).eval a = 0) :
    Polynomial.resultant G F m n ∈ v.asIdeal ^ roots.card := by
  classical
  set r := roots.card
  set N := m + n
  by_cases hr0 : r = 0
  · rw [hr0, pow_zero, Ideal.one_eq_top]; trivial
  by_cases hdet0 : Polynomial.resultant G F m n = 0
  · rw [hdet0]; exact (v.asIdeal ^ r).zero_mem
  -- Enumerate `roots` as an injection `a : Fin r ↪ K`.
  let eRoots : Fin r ≃ {x // x ∈ roots} := (Fintype.equivFinOfCardEq (Fintype.card_coe roots)).symm
  let a : Fin r → K := fun i => (eRoots i).1
  have ha_inj : Function.Injective a := fun i j h => eRoots.injective (Subtype.ext h)
  -- Vandermonde row vectors `vRow i : Fin N → K := fun j => (a i) ^ j`.
  let vRow : Fin r → (Fin N → K) := fun i j => (a i) ^ (j : ℕ)
  -- Each `vRow i` lies in the left kernel of `(sylvester G F m n).map res`.
  let M : Matrix (Fin N) (Fin N) O := Polynomial.sylvester G F m n
  have hvRow_ker : ∀ i : Fin r, Matrix.vecMul (vRow i) (M.map res) = 0 := by
    intro i
    have ha_mem : a i ∈ roots := (eRoots i).2
    have ⟨hGa, hFa⟩ := hroots (a i) ha_mem
    ext j
    simp only [Matrix.vecMul, dotProduct, Pi.zero_apply, Matrix.map_apply, M, Polynomial.sylvester,
      Matrix.of_apply]
    have hcol : ∀ (p : Polynomial O) (d shift : ℕ),
        p.natDegree ≤ d → shift + d < N → (p.map res).eval (a i) = 0 →
        (∑ k : Fin N, vRow i k *
          res (if shift ≤ (k : ℕ) ∧ (k : ℕ) ≤ shift + d then p.coeff ((k : ℕ) - shift) else 0)) = 0 := by
      intro p d shift hp hbound hpa
      have h1 : (∑ k : Fin N, vRow i k *
          res (if shift ≤ (k : ℕ) ∧ (k : ℕ) ≤ shift + d then p.coeff ((k : ℕ) - shift) else 0)) =
          ∑ k ∈ Finset.univ.filter (fun k : Fin N => shift ≤ (k : ℕ) ∧ (k : ℕ) ≤ shift + d),
            vRow i k * (p.map res).coeff ((k : ℕ) - shift) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun k _ => ?_
        split_ifs <;> simp [coeff_map]
      rw [h1]
      have h2 : (∑ k ∈ Finset.univ.filter (fun k : Fin N => shift ≤ (k : ℕ) ∧ (k : ℕ) ≤ shift + d),
          vRow i k * (p.map res).coeff ((k : ℕ) - shift)) =
          ∑ t ∈ Finset.range (d + 1), (a i) ^ shift * ((p.map res).coeff t * (a i) ^ t) := by
        rw [← Fin.sum_univ_eq_sum_range (fun t => (a i) ^ shift * ((p.map res).coeff t * (a i) ^ t)) (d + 1)]
        symm
        refine Finset.sum_nbij (fun t : Fin (d + 1) => (⟨shift + (t : ℕ), by omega⟩ : Fin N)) ?_ ?_ ?_ ?_
        · intro t _; rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_, ?_⟩ <;> dsimp only <;> omega
        · intro t1 _ t2 _ h; ext; have := congrArg Fin.val h; dsimp only at this; omega
        · intro k hk
          rw [Finset.mem_coe, Finset.mem_filter] at hk
          refine ⟨⟨(k : ℕ) - shift, by omega⟩, Finset.mem_coe.mpr (Finset.mem_univ _), ?_⟩
          ext; dsimp only; omega
        · intro t _; simp only [vRow, Nat.add_sub_cancel_left, pow_add]; ring
      rw [h2, ← Finset.mul_sum,
        ← Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (Polynomial.natDegree_map_le.trans hp)),
        hpa, mul_zero]
    refine Fin.addCases (m := m) (n := n) (fun j₁ => ?_) (fun j₂ => ?_) j
    · simp only [Fin.addCases_left, Set.mem_Icc]
      exact hcol F n j₁ hF (by omega) hFa
    · simp only [Fin.addCases_right, Set.mem_Icc]
      exact hcol G m j₂ hG (by omega) hGa
  -- `vRow` is linearly independent over `K` (its first `r` columns form a Vandermonde matrix).
  have hvRow_lin : LinearIndependent K vRow := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hvm : Matrix.vecMul c (Matrix.vandermonde a) = 0 := by
      ext j
      have hcoord := congrFun hc ⟨(j : ℕ), by omega⟩
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, vRow] at hcoord
      simpa [Matrix.vecMul, dotProduct, Matrix.vandermonde_apply] using hcoord
    have hdet_ne : (Matrix.vandermonde a).det ≠ 0 := by
      rw [Matrix.det_vandermonde]
      refine Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j hj => ?_
      rw [Finset.mem_Ioi] at hj
      exact sub_ne_zero.mpr (fun h => ne_of_gt hj (ha_inj h))
    have hmul : Matrix.vecMul (Matrix.vecMul c (Matrix.vandermonde a)) (Matrix.vandermonde a).adjugate = 0 := by
      rw [hvm, Matrix.zero_vecMul]
    rw [Matrix.vecMul_vecMul, Matrix.mul_adjugate, Matrix.vecMul_smul, Matrix.vecMul_one] at hmul
    intro i
    have hi := congrFun hmul i
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
    exact (mul_eq_zero.mp hi).resolve_left hdet_ne
  -- Extend `vRow` to a full basis of `Fin N → K` so we get an invertible matrix `BK` whose first
  -- `r` rows are `vRow 0, ..., vRow (r - 1)`.
  let W : Submodule K (Fin N → K) := Submodule.span K (Set.range vRow)
  obtain ⟨W', hW'⟩ := Submodule.exists_isCompl W
  let bW : Module.Basis (Fin r) K W := Module.Basis.span hvRow_lin
  let bW' : Module.Basis (Fin (Module.finrank K W')) K W' := Module.finBasis K W'
  have hdim_sum : r + Module.finrank K W' = N := by
    have h1 := Submodule.finrank_add_eq_of_isCompl hW'
    have h2 : Module.finrank K W = r := by rw [Module.finrank_eq_card_basis bW, Fintype.card_fin]
    have h3 : Module.finrank K (Fin N → K) = N := by rw [Module.finrank_pi, Fintype.card_fin]
    omega
  -- Build a basis `bFull : Fin N → (Fin N → K)` whose first `r` vectors are `vRow`.
  let bSum : Module.Basis (Fin r ⊕ Fin (Module.finrank K W')) K (Fin N → K) :=
    (bW.prod bW').map (Submodule.prodEquivOfIsCompl W W' hW')
  let eIdx : Fin r ⊕ Fin (Module.finrank K W') ≃ Fin N :=
    (finSumFinEquiv).trans (finCongr hdim_sum)
  let bFull : Module.Basis (Fin N) K (Fin N → K) := bSum.reindex eIdx
  have hbFull_first : ∀ i : Fin r, bFull ⟨(i : ℕ), by omega⟩ = vRow i := by
    intro i
    have heq : eIdx (Sum.inl i) = ⟨(i : ℕ), by omega⟩ := by
      ext; simp [eIdx, finSumFinEquiv]
    rw [← heq]
    simp only [bFull, Module.Basis.reindex_apply, Equiv.symm_apply_apply, bSum,
      Module.Basis.map_apply, Module.Basis.prod_apply, LinearMap.coe_inl, Sum.elim_inl,
      Function.comp_apply, bW]
    change (Module.Basis.span hvRow_lin i : Fin N → K) + 0 = vRow i
    rw [add_zero, Module.Basis.span_apply]
  let BK : Matrix (Fin N) (Fin N) K := Matrix.of fun i j => bFull i j
  have hBK_det_ne : BK.det ≠ 0 := by
    have htr : BK.transpose = (Pi.basisFun K (Fin N)).toMatrix bFull := by
      ext i j; simp [BK, Matrix.transpose_apply, Module.Basis.toMatrix_apply]
    rw [← Matrix.det_transpose, htr]
    have hmul : ((Pi.basisFun K (Fin N)).toMatrix bFull *
        bFull.toMatrix (Pi.basisFun K (Fin N))).det = 1 := by
      rw [Module.Basis.toMatrix_mul_toMatrix_flip, Matrix.det_one]
    rw [Matrix.det_mul] at hmul
    exact left_ne_zero_of_mul_eq_one hmul
  -- Lift `BK` entrywise along surjective `res : O →+* K` to `B : Matrix (Fin N) (Fin N) O`.
  choose liftEntry hliftEntry using fun i j => hres_surj (BK i j)
  let B : Matrix (Fin N) (Fin N) O := Matrix.of liftEntry
  have hB_map : B.map res = BK := by
    ext i j; exact hliftEntry i j
  have hBdet_nmem : B.det ∉ v.asIdeal := by
    rw [← hres_ker, RingHom.mem_ker]
    have hdet_res : res B.det = (B.map res).det := RingHom.map_det res B
    rw [hdet_res, hB_map]
    exact hBK_det_ne
  -- Every entry in the first `r` rows of `B * M` lies in `v.asIdeal`.
  have hBM_mem : ∀ (i : Fin N) (j : Fin N), (i : ℕ) < r → (B * M) i j ∈ v.asIdeal := by
    intro i j hi
    rw [← hres_ker, RingHom.mem_ker]
    have hmap_entry : res ((B * M) i j) = (BK * M.map res) i j := by
      rw [← hB_map, ← Matrix.map_mul]; rfl
    rw [hmap_entry]
    have hrow : BK i = vRow ⟨(i : ℕ), hi⟩ := by
      ext k; simp only [BK, Matrix.of_apply]; exact congrFun (hbFull_first ⟨(i : ℕ), hi⟩) k
    have hker := congrFun (hvRow_ker ⟨(i : ℕ), hi⟩) j
    simpa [Matrix.mul_apply, Matrix.vecMul, dotProduct, hrow] using hker
  -- By Leibniz formula, `(B * M).det ∈ v.asIdeal ^ r`.
  have hprod_mem_pow : ∀ (s : Finset (Fin N)) (f : Fin N → O),
      (∀ i ∈ s, f i ∈ v.asIdeal) → (∏ i ∈ s, f i) ∈ v.asIdeal ^ s.card := by
    intro s f hf
    induction s using Finset.induction_on with
    | empty => simp [Ideal.one_eq_top]
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
      exact Ideal.mul_mem_mul (hf a (Finset.mem_insert_self a s))
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
  have hBM_det_mem : (B * M).det ∈ v.asIdeal ^ r := by
    rw [Matrix.det_apply]
    refine Submodule.sum_mem _ fun σ _ => ?_
    have hsmul_mem : ∀ x : O, x ∈ v.asIdeal ^ r → (Equiv.Perm.sign σ • x) ∈ v.asIdeal ^ r := by
      intro x hx
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1
      · simpa [h1] using hx
      · simpa [h1] using (v.asIdeal ^ r).neg_mem hx
    refine hsmul_mem _ ?_
    let S_top : Finset (Fin N) := Finset.univ.filter fun i : Fin N => (i : ℕ) < r
    have hS_top_card : S_top.card = r := by
      rw [← Fintype.card_fin r]
      symm
      refine Finset.card_nbij (fun i : Fin r => (⟨(i : ℕ), by omega⟩ : Fin N)) ?_ ?_ ?_
      · intro i _; rw [Finset.mem_coe, Finset.mem_filter]; exact ⟨Finset.mem_univ _, i.2⟩
      · intro i1 _ i2 _ h
        ext
        have hval := congrArg Fin.val h
        exact hval
      · intro i hi
        rw [Finset.mem_coe, Finset.mem_filter] at hi
        exact ⟨⟨(i : ℕ), hi.2⟩, Finset.mem_coe.mpr (Finset.mem_univ _), by ext; rfl⟩
    have hprod_split : (∏ i : Fin N, (B * M) (σ i) i) =
        (∏ i ∈ Finset.univ.filter (fun i : Fin N => (σ i : ℕ) < r), (B * M) (σ i) i) *
        (∏ i ∈ Finset.univ.filter (fun i : Fin N => ¬ (σ i : ℕ) < r), (B * M) (σ i) i) :=
      (Finset.prod_filter_mul_prod_filter_not Finset.univ _ _).symm
    rw [hprod_split]
    refine Ideal.mul_mem_right _ _ ?_
    have hcard_eq_top : (Finset.univ.filter (fun i : Fin N => (σ i : ℕ) < r)).card = S_top.card := by
      refine Finset.card_nbij (fun i => σ i) ?_ ?_ ?_
      · intro i hi; rw [Finset.mem_coe, Finset.mem_filter] at hi ⊢; exact ⟨Finset.mem_univ _, hi.2⟩
      · intro i1 _ i2 _ h; exact σ.injective h
      · intro j hj
        rw [Finset.mem_coe, Finset.mem_filter] at hj
        refine ⟨σ.symm j, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩),
          σ.apply_symm_apply j⟩
        rw [σ.apply_symm_apply]; exact hj.2
    have hcard_pre : (Finset.univ.filter (fun i : Fin N => (σ i : ℕ) < r)).card = r :=
      hcard_eq_top.trans hS_top_card
    have hmem_s := hprod_mem_pow (Finset.univ.filter fun i : Fin N => (σ i : ℕ) < r)
      (fun i => (B * M) (σ i) i) fun i hi => hBM_mem (σ i) i (Finset.mem_filter.mp hi).2
    rwa [hcard_pre] at hmem_s
  -- Cancel `B.det ∉ v.asIdeal` in the Dedekind domain `O` using `intOrdV` additivity!
  rw [Matrix.det_mul] at hBM_det_mem
  have hBdet_ne : B.det ≠ 0 := fun h0 => hBdet_nmem (by rw [h0]; exact v.asIdeal.zero_mem)
  have hMdet_ne : M.det ≠ 0 := hdet0
  have hprod_ne : B.det * M.det ≠ 0 := mul_ne_zero hBdet_ne hMdet_ne
  have hge_prod : r ≤ intOrdV v (B.det * M.det) :=
    (intOrdV_ge_iff_mem_pow v hprod_ne r).mpr hBM_det_mem
  have hBdet_ord0 : intOrdV v B.det = 0 := by
    by_contra hpos
    exact hBdet_nmem ((intOrdV_pos_iff_mem v hBdet_ne).mp (Nat.pos_of_ne_zero hpos))
  let L := FractionRing O
  have hord_add : intOrdV v (B.det * M.det) = intOrdV v B.det + intOrdV v M.det := by
    have h1 := ordV_mul (O := O) L v
      ((map_ne_zero_iff _ (IsFractionRing.injective O L)).mpr hBdet_ne)
      ((map_ne_zero_iff _ (IsFractionRing.injective O L)).mpr hMdet_ne)
    rw [← map_mul, ordV_coe_eq_intOrdV L v hprod_ne, ordV_coe_eq_intOrdV L v hBdet_ne,
      ordV_coe_eq_intOrdV L v hMdet_ne] at h1
    exact_mod_cast h1
  have hge_M : r ≤ intOrdV v M.det := by omega
  exact (intOrdV_ge_iff_mem_pow v hMdet_ne r).mp hge_M

/-- Ultrametric lower bound for a finite sum in `L`. -/
private lemma ordV_sum_ge {O : Type*} [CommRing O] [IsDedekindDomain O]
    (L : Type*) [Field L] [Algebra O L] [IsFractionRing O L]
    (v : IsDedekindDomain.HeightOneSpectrum O) {ι : Type*} (s : Finset ι) (t : ι → L) (B : ℤ)
    (ht : ∀ i ∈ s, t i ≠ 0 → B ≤ ordV L v (t i)) (hne : (∑ i ∈ s, t i) ≠ 0) :
    B ≤ ordV L v (∑ i ∈ s, t i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hne
  | insert a s ha ih =>
    rw [Finset.sum_insert ha] at hne ⊢
    by_cases ha0 : t a = 0
    · rw [ha0, zero_add] at hne ⊢
      exact ih (fun i hi => ht i (Finset.mem_insert_of_mem hi)) hne
    · by_cases hs0 : (∑ i ∈ s, t i) = 0
      · rw [hs0, add_zero]
        exact ht a (Finset.mem_insert_self a s) ha0
      · exact (le_min (ht a (Finset.mem_insert_self a s) ha0)
          (ih (fun i hi => ht i (Finset.mem_insert_of_mem hi)) hs0)).trans
          (ordV_add_ge_min L v ha0 hs0 hne)

/-- Additivity of `ordV` on a finite product of nonzero elements in `L`. -/
private lemma ordV_prod {O : Type*} [CommRing O] [IsDedekindDomain O]
    (L : Type*) [Field L] [Algebra O L] [IsFractionRing O L]
    (v : IsDedekindDomain.HeightOneSpectrum O) {ι : Type*} (s : Finset ι) (t : ι → L)
    (ht : ∀ i ∈ s, t i ≠ 0) :
    ordV L v (∏ i ∈ s, t i) = ∑ i ∈ s, ordV L v (t i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ordV_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      ordV_mul L v (ht a (Finset.mem_insert_self a s))
        (Finset.prod_ne_zero_iff.mpr fun j hj => ht j (Finset.mem_insert_of_mem hj)),
      ih fun j hj => ht j (Finset.mem_insert_of_mem hj)]

/-- Non-Archimedean determinant bound on `ordV L v (Polynomial.resultant G F m n)` at ANY
place `v` (finite or infinite) of a Dedekind domain `O`:
`m * polyMinOrdV L v F + n * polyMinOrdV L v G ≤ ordV L v (resultant G F m n)`. -/
lemma ordV_resultant_ge {O : Type*} [CommRing O] [IsDedekindDomain O]
    (L : Type*) [Field L] [Algebra O L] [IsFractionRing O L]
    (v : IsDedekindDomain.HeightOneSpectrum O)
    (G F : Polynomial L) (m n : ℕ)
    (hres : Polynomial.resultant G F m n ≠ 0) :
    (m : ℤ) * polyMinOrdV L v F + (n : ℤ) * polyMinOrdV L v G ≤
      ordV L v (Polynomial.resultant G F m n) := by
  rw [Polynomial.resultant, Matrix.det_apply] at hres ⊢
  refine ordV_sum_ge L v Finset.univ _ _ (fun σ _ hterm_ne => ?_) hres
  have hsign : ordV L v (Equiv.Perm.sign σ • ∏ j : Fin (m + n), Polynomial.sylvester G F m n (σ j) j) =
      ordV L v (∏ j : Fin (m + n), Polynomial.sylvester G F m n (σ j) j) := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1
    · simp [h1]
    · simp [h1, ordV_neg]
  rw [hsign]
  have hprod_ne : (∏ j : Fin (m + n), Polynomial.sylvester G F m n (σ j) j) ≠ 0 :=
    fun h0 => hterm_ne (by rw [h0, smul_zero])
  have hentry_ne : ∀ j : Fin (m + n), Polynomial.sylvester G F m n (σ j) j ≠ 0 :=
    fun j hj => hprod_ne (Finset.prod_eq_zero (Finset.mem_univ j) hj)
  rw [ordV_prod L v Finset.univ _ (fun j _ => hentry_ne j), Fin.sum_univ_add]
  have hleft : (m : ℤ) * polyMinOrdV L v F ≤
      ∑ j₁ : Fin m, ordV L v (Polynomial.sylvester G F m n (σ (Fin.castAdd n j₁)) (Fin.castAdd n j₁)) := by
    have hconst : (m : ℤ) * polyMinOrdV L v F = ∑ _j₁ : Fin m, polyMinOrdV L v F := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hconst]
    refine Finset.sum_le_sum fun j₁ _ => ?_
    have hne := hentry_ne (Fin.castAdd n j₁)
    simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left, Set.mem_Icc] at hne ⊢
    split_ifs at hne with hr
    · rw [if_pos hr]; exact polyMinOrdV_le_coeff L v hne
    · exact absurd rfl hne
  have hright : (n : ℤ) * polyMinOrdV L v G ≤
      ∑ j₂ : Fin n, ordV L v (Polynomial.sylvester G F m n (σ (Fin.natAdd m j₂)) (Fin.natAdd m j₂)) := by
    have hconst : (n : ℤ) * polyMinOrdV L v G = ∑ _j₂ : Fin n, polyMinOrdV L v G := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hconst]
    refine Finset.sum_le_sum fun j₂ _ => ?_
    have hne := hentry_ne (Fin.natAdd m j₂)
    simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right, Set.mem_Icc] at hne ⊢
    split_ifs at hne with hr
    · rw [if_pos hr]; exact polyMinOrdV_le_coeff L v hne
    · exact absurd rfl hne
  exact add_le_add hleft hright

/-- **Global Common-Zero Bound on `C` via Product Formula + DVR Sylvester Nullity:**
If `G ∈ K(C)[V]` (`G ≠ 0`, `deg G ≥ 1`) and `F ∈ K[W][Z][V]` (`degWVZ F ≤ b`, `F_C := F.map biWZToKC ≠ 0`)
are coprime in `K(C)[V]`, then for any finite set `Pts` of finite places `v : HeightOneSpectrum O_C`
and any choice of common-root sets `rootsOf v : Finset K` of `G_v.map (resMap v)` and `(F.map biWZToOC).map (resMap v)`
(where `G_v` is a primitive scaling of `G` at `v` with `G_v.natDegree ≤ G.natDegree`), we have:
`∑ v ∈ Pts, (rootsOf v).card ≤ F_C.natDegree * H_C(G) + G.natDegree * (h0 * b)`. -/
theorem sum_common_roots_le_of_coprime [IsAlgClosed K]
    (G : Polynomial C.KC) (hG_ne : G ≠ 0)
    (F : TriWZV K) (b : ℕ) (hF_deg : degWVZ F ≤ b)
    (hFC_ne : F.map C.biWZToKC ≠ 0) (hcop : IsCoprime G (F.map C.biWZToKC))
    (Pts : Finset (IsDedekindDomain.HeightOneSpectrum C.OC))
    (cOf : IsDedekindDomain.HeightOneSpectrum C.OC → C.KC)
    (GvOf : IsDedekindDomain.HeightOneSpectrum C.OC → Polynomial C.OC)
    (hc_ne : ∀ v ∈ Pts, cOf v ≠ 0)
    (hGv_map : ∀ v ∈ Pts, (GvOf v).map (algebraMap C.OC C.KC) = Polynomial.C (cOf v) * G)
    (hGv_min : ∀ v ∈ Pts, polyMinOrdV C.KC v (Polynomial.C (cOf v) * G) = 0)
    (rootsOf : IsDedekindDomain.HeightOneSpectrum C.OC → Finset K)
    (hroots : ∀ v ∈ Pts, ∀ a ∈ rootsOf v,
      ((GvOf v).map (C.resMap v)).eval a = 0 ∧
      ((F.map C.biWZToOC).map (C.resMap v)).eval a = 0) :
    (∑ v ∈ Pts, ((rootsOf v).card : ℤ)) ≤
      ((F.map C.biWZToKC).natDegree : ℤ) * C.curveHeight G +
      (G.natDegree : ℤ) * ((C.P.natDegree : ℤ) * (b : ℤ)) := by
  classical
  set FC := F.map C.biWZToKC
  set m := G.natDegree
  set n := FC.natDegree
  set Res : C.KC := Polynomial.resultant G FC m n
  have hRes_ne : Res ≠ 0 := by
    intro h0
    exact ((Polynomial.resultant_eq_zero_iff).mp h0).2 hcop
  -- Scaling property of `Polynomial.resultant`: `resultant (C c * G) FC m n = c ^ n * resultant G FC m n`.
  have hres_scale : ∀ c : C.KC,
      Polynomial.resultant (Polynomial.C c * G) FC m n = c ^ n * Res := by
    intro c
    -- Column scaling on the right `n` columns of `sylvester (C c * G) FC m n`.
    let D : Matrix (Fin (m + n)) (Fin (m + n)) C.KC :=
      Matrix.diagonal (Fin.addCases (m := m) (n := n) (fun _ => (1 : C.KC)) (fun _ => c))
    have hmat : Polynomial.sylvester (Polynomial.C c * G) FC m n =
        Polynomial.sylvester G FC m n * D := by
      ext i j
      rw [Matrix.mul_diagonal]
      refine Fin.addCases (m := m) (n := n) (fun j₁ => ?_) (fun j₂ => ?_) j
      · simp [Polynomial.sylvester]
      · simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right, Set.mem_Icc,
          coeff_C_mul]
        split_ifs <;> ring
    rw [Polynomial.resultant, hmat, Matrix.det_mul, Matrix.det_diagonal]
    have hD : (∏ j : Fin (m + n), Fin.addCases (m := m) (n := n) (fun _ => (1 : C.KC)) (fun _ => c) j) = c ^ n := by
      rw [Fin.prod_univ_add]; simp [Finset.prod_const]
    rw [hD, mul_comm]; rfl
  -- Local bound at every finite place `v`:
  --   `ordV C.KC v Res ≥ (if v ∈ Pts then (rootsOf v).card else 0) + n * polyMinOrdV C.KC v G`.
  have hfin_bound : ∀ v : IsDedekindDomain.HeightOneSpectrum C.OC,
      (if v ∈ Pts then ((rootsOf v).card : ℤ) else 0) + (n : ℤ) * polyMinOrdV C.KC v G ≤
        ordV C.KC v Res := by
    intro v
    by_cases hv : v ∈ Pts
    · rw [if_pos hv]
      -- `GvOf v` has `natDegree ≤ m` and `F.map biWZToOC` has `natDegree ≤ n`?
      -- Wait: `F.map biWZToOC` has `natDegree = (F.map biWZToKC).natDegree = n` because `O_C ↪ K(C)` is injective!
      have hGv_deg : (GvOf v).natDegree ≤ m := by
        have h1 : ((GvOf v).map (algebraMap C.OC C.KC)).natDegree = (GvOf v).natDegree :=
          Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective C.OC C.KC) _
        rw [← h1, hGv_map v hv, natDegree_C_mul (hc_ne v hv)]
      have hFO_deg : (F.map C.biWZToOC).natDegree ≤ n := by
        have h1 : ((F.map C.biWZToOC).map (algebraMap C.OC C.KC)).natDegree = (F.map C.biWZToOC).natDegree :=
          Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective C.OC C.KC) _
        rw [← h1, Polynomial.map_map]; exact le_rfl
      -- Also `(rootsOf v).card ≤ m ≤ m + n` because `(GvOf v).map (resMap v) ≠ 0`!
      have hGv_red_ne : (GvOf v).map (C.resMap v) ≠ 0 := by
        intro h0
        have hall : ∀ k, (GvOf v).coeff k ∈ v.asIdeal := by
          intro k
          have hk : ((GvOf v).map (C.resMap v)).coeff k = (0 : Polynomial K).coeff k :=
            congrArg (fun p : Polynomial K => p.coeff k) h0
          rw [coeff_map, coeff_zero] at hk
          rw [← C.resMap_ker v, RingHom.mem_ker]; exact hk
        have hge1 : (1 : ℤ) ≤ polyMinOrdV C.KC v (Polynomial.C (cOf v) * G) := by
          rw [le_polyMinOrdV_iff C.KC v (mul_ne_zero (C_ne_zero.mpr (hc_ne v hv)) hG_ne)]
          intro k hk
          have hcEq : (Polynomial.C (cOf v) * G).coeff k = algebraMap C.OC C.KC ((GvOf v).coeff k) := by
            rw [← hGv_map v hv, coeff_map]
          rw [hcEq] at hk ⊢
          have hneO : (GvOf v).coeff k ≠ 0 := fun h => hk (by rw [h, map_zero])
          rw [ordV_coe_eq_intOrdV C.KC v hneO]
          exact_mod_cast (intOrdV_pos_iff_mem v hneO).mpr (hall k)
        linarith [hGv_min v hv]
      have hroots_card_le : (rootsOf v).card ≤ m + n := by
        have hsub : rootsOf v ⊆ ((GvOf v).map (C.resMap v)).roots.toFinset := by
          intro a ha
          rw [Multiset.mem_toFinset, mem_roots hGv_red_ne, IsRoot.def]
          exact (hroots v hv a ha).1
        have h1 : (rootsOf v).card ≤ ((GvOf v).map (C.resMap v)).natDegree :=
          (Finset.card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans (card_roots' _))
        have h2 : ((GvOf v).map (C.resMap v)).natDegree ≤ m :=
          Polynomial.natDegree_map_le.trans hGv_deg
        omega
      have hmem := resultant_mem_pow_of_common_roots v (C.resMap v) (C.resMap_surjective v)
        (C.resMap_ker v) (GvOf v) (F.map C.biWZToOC) m n hGv_deg hFO_deg
        (rootsOf v) hroots_card_le (hroots v hv)
      -- Push `resultant (GvOf v) (F.map biWZToOC) m n` into `K(C)`: it equals `(cOf v) ^ n * Res`!
      have hres_map : algebraMap C.OC C.KC (Polynomial.resultant (GvOf v) (F.map C.biWZToOC) m n) =
          (cOf v) ^ n * Res := by
        rw [← Polynomial.resultant_map_map, hGv_map v hv, Polynomial.map_map]
        exact hres_scale (cOf v)
      have hresO_ne : Polynomial.resultant (GvOf v) (F.map C.biWZToOC) m n ≠ 0 := by
        intro h0
        rw [h0, map_zero] at hres_map
        exact mul_ne_zero (pow_ne_zero n (hc_ne v hv)) hRes_ne hres_map.symm
      have hord_ge : ((rootsOf v).card : ℤ) ≤
          ordV C.KC v (algebraMap C.OC C.KC (Polynomial.resultant (GvOf v) (F.map C.biWZToOC) m n)) := by
        rw [ordV_coe_eq_intOrdV C.KC v hresO_ne]
        exact_mod_cast (intOrdV_ge_iff_mem_pow v hresO_ne (rootsOf v).card).mpr hmem
      rw [hres_map, ordV_mul C.KC v (pow_ne_zero n (hc_ne v hv)) hRes_ne,
        ordV_pow C.KC v (hc_ne v hv)] at hord_ge
      have hc_ord : ordV C.KC v (cOf v) = -polyMinOrdV C.KC v G := by
        have h1 := polyMinOrdV_C_mul C.KC v (hc_ne v hv) hG_ne
        linarith [hGv_min v hv]
      rw [hc_ord] at hord_ge
      linarith
    · rw [if_neg hv, zero_add]
      have hF_nn : 0 ≤ polyMinOrdV C.KC v FC := by
        rw [le_polyMinOrdV_iff C.KC v hFC_ne]
        intro k _; rw [coeff_map, biWZToKC, RingHom.comp_apply]; exact ordV_coe_nonneg C.KC v _
      have hge := ordV_resultant_ge C.KC v G FC m n hRes_ne
      nlinarith
  -- Local bound at every infinite place `v | ∞`:
  have hinf_bound : ∀ v : IsDedekindDomain.HeightOneSpectrum C.OInf,
      (m : ℤ) * polyMinOrdVOverX (K := K) C.LInf v (FC.map C.isoInf.toRingHom) +
        (n : ℤ) * polyMinOrdVOverX (K := K) C.LInf v (G.map C.isoInf.toRingHom) ≤
        ordVOverX (K := K) C.LInf v (C.isoInf Res) := by
    intro v
    simp only [polyMinOrdVOverX, ordVOverX]
    split_ifs
    · have hres_inf : C.isoInf Res =
          Polynomial.resultant (G.map C.isoInf.toRingHom) (FC.map C.isoInf.toRingHom) m n :=
        (Polynomial.resultant_map_map G FC m n C.isoInf.toRingHom).symm
      rw [hres_inf]
      exact ordV_resultant_ge C.LInf v _ _ m n
        (by rw [← hres_inf]; exact (map_ne_zero_iff C.isoInf C.isoInf.injective).mpr hRes_ne)
    · simp
  -- Sum finite and infinite bounds and apply the Product Formula!
  have hPts_fin : (Function.support fun v : IsDedekindDomain.HeightOneSpectrum C.OC =>
      if v ∈ Pts then ((rootsOf v).card : ℤ) else 0).Finite :=
    Pts.finite_toSet.subset fun v hv => by
      rw [Function.mem_support] at hv
      by_contra hnot; exact hv (if_neg hnot)
  have hG_fin : (Function.support fun v : IsDedekindDomain.HeightOneSpectrum C.OC =>
      (n : ℤ) * polyMinOrdV C.KC v G).Finite :=
    (polyMinOrdV_finite_support (O := C.OC) C.KC hG_ne).subset fun v hv => by
      rw [Function.mem_support] at hv ⊢
      intro h0; exact hv (by simp [h0])
  have hRes_fin : (Function.support fun v : IsDedekindDomain.HeightOneSpectrum C.OC =>
      ordV C.KC v Res).Finite := by
    have hfun : (fun v : IsDedekindDomain.HeightOneSpectrum C.OC => ordV C.KC v Res) =
        fun v => polyMinOrdV C.KC v (Polynomial.C Res) :=
      funext fun v => (polyMinOrdV_C C.KC v hRes_ne).symm
    rw [hfun]
    exact polyMinOrdV_finite_support (O := C.OC) C.KC (C_ne_zero.mpr hRes_ne)
  have hGinf_ne : G.map C.isoInf.toRingHom ≠ 0 := fun h =>
    hG_ne (Polynomial.map_injective C.isoInf.toRingHom C.isoInf.injective (by simpa using h))
  have hFinf_ne : FC.map C.isoInf.toRingHom ≠ 0 := fun h =>
    hFC_ne (Polynomial.map_injective C.isoInf.toRingHom C.isoInf.injective (by simpa using h))
  have hFinf_supp : (Function.support fun v : IsDedekindDomain.HeightOneSpectrum C.OInf =>
      (m : ℤ) * polyMinOrdVOverX (K := K) C.LInf v (FC.map C.isoInf.toRingHom)).Finite :=
    (polyMinOrdV_finite_support (O := C.OInf) C.LInf hFinf_ne).subset fun v hv => by
      rw [Function.mem_support] at hv ⊢
      intro h0; apply hv; simp only [polyMinOrdVOverX, h0, ite_self, mul_zero]
  have hGinf_supp : (Function.support fun v : IsDedekindDomain.HeightOneSpectrum C.OInf =>
      (n : ℤ) * polyMinOrdVOverX (K := K) C.LInf v (G.map C.isoInf.toRingHom)).Finite :=
    (polyMinOrdV_finite_support (O := C.OInf) C.LInf hGinf_ne).subset fun v hv => by
      rw [Function.mem_support] at hv ⊢
      intro h0; apply hv; simp only [polyMinOrdVOverX, h0, ite_self, mul_zero]
  have hResinf_supp : (Function.support fun v : IsDedekindDomain.HeightOneSpectrum C.OInf =>
      ordVOverX (K := K) C.LInf v (C.isoInf Res)).Finite := by
    have hResI : C.isoInf Res ≠ 0 := (map_ne_zero_iff C.isoInf C.isoInf.injective).mpr hRes_ne
    refine (polyMinOrdV_finite_support (O := C.OInf) C.LInf (C_ne_zero.mpr hResI)).subset fun v hv => ?_
    rw [Function.mem_support] at hv ⊢
    rw [polyMinOrdV_C C.LInf v hResI]
    intro h0; apply hv; simp only [ordVOverX, h0, ite_self]
  have hsum_fin := finsum_le_finsum_of_finite (hPts_fin.union hG_fin |>.subset fun v hv => by
    rw [Function.mem_support] at hv
    by_contra hnot; rw [Set.mem_union, not_or] at hnot
    have h1 : (if v ∈ Pts then ((rootsOf v).card : ℤ) else 0) = 0 := by
      by_contra h; exact hnot.1 h
    have h2 : (n : ℤ) * polyMinOrdV C.KC v G = 0 := by
      by_contra h; exact hnot.2 h
    exact hv (by simp [h1, h2])) hRes_fin hfin_bound
  rw [finsum_add_distrib hPts_fin hG_fin, ← mul_finsum] at hsum_fin
  have hPts_sum : (∑ᶠ v : IsDedekindDomain.HeightOneSpectrum C.OC,
      if v ∈ Pts then ((rootsOf v).card : ℤ) else 0) = ∑ v ∈ Pts, ((rootsOf v).card : ℤ) := by
    rw [finsum_eq_sum_of_support_subset _ (s := Pts) (fun v hv => by
      rw [Function.mem_support] at hv; by_contra hnot; exact hv (if_neg hnot))]
    refine Finset.sum_congr rfl fun v hv => if_pos hv
  rw [hPts_sum] at hsum_fin
  have hsum_inf := finsum_le_finsum_of_finite (hFinf_supp.union hGinf_supp |>.subset fun v hv => by
    rw [Function.mem_support] at hv
    by_contra hnot; rw [Set.mem_union, not_or] at hnot
    have h1 : (m : ℤ) * polyMinOrdVOverX (K := K) C.LInf v (FC.map C.isoInf.toRingHom) = 0 := by
      by_contra h; exact hnot.1 h
    have h2 : (n : ℤ) * polyMinOrdVOverX (K := K) C.LInf v (G.map C.isoInf.toRingHom) = 0 := by
      by_contra h; exact hnot.2 h
    exact hv (by rw [h1, h2, add_zero])) hResinf_supp hinf_bound
  rw [finsum_add_distrib hFinf_supp hGinf_supp, ← mul_finsum, ← mul_finsum] at hsum_inf
  have hpf := C.product_formula hRes_ne
  have hinf_ub := C.neg_sum_inf_polyMinOrdV_le F b hF_deg hFC_ne
  have hm_nn : (0 : ℤ) ≤ (m : ℤ) := Nat.cast_nonneg m
  have hm_mul : (m : ℤ) * (-(∑ᶠ v : IsDedekindDomain.HeightOneSpectrum C.OInf,
      polyMinOrdVOverX (K := K) C.LInf v (FC.map C.isoInf.toRingHom))) ≤
      (m : ℤ) * ((C.P.natDegree : ℤ) * (b : ℤ)) :=
    mul_le_mul_of_nonneg_left hinf_ub hm_nn
  simp only [curveHeight]
  linarith

/-- **Infinite-point lemma on `C`:** if `K` is algebraically closed and infinite, `S ∈ K[W][Z]`
is not divisible by `C.P`, `G ∈ K(C)[V]` has `1 ≤ G.natDegree`, and `G` divides `F.map biWZToKC`
for all `F ∈ Fs`, then the common-zero locus
`{(w, v0, z0) : P(w, z0) = 0 ∧ S(w, z0) ≠ 0 ∧ ∀ F ∈ Fs, F(w, v0, z0) = 0}` is infinite. -/
theorem infinite_zeros_of_dvd_curve [IsAlgClosed K] [Infinite K]
    (S : BiWZ K) (hS_ndvd : ¬ C.P ∣ S)
    (G : Polynomial C.KC) (hG_pos : 1 ≤ G.natDegree)
    (Fs : Finset (TriWZV K)) (hdvd : ∀ F ∈ Fs, G ∣ F.map C.biWZToKC) :
    Set.Infinite {p : K × K × K |
      evalWZ p.1 p.2.2 C.P = 0 ∧ evalWZ p.1 p.2.2 S ≠ 0 ∧
      ∀ F ∈ Fs, evalWVZ p.1 p.2.1 p.2.2 F = 0} := by
  classical
  -- Step 1: every element `x ∈ C.KC` is `biWZToKC A / algebraMap d` for some `A ∈ K[W][Z]`, `d ∈ K[W] \ {0}`!
  have hrep : ∀ x : C.KC, ∃ (A : BiWZ K) (d : Polynomial K), d ≠ 0 ∧
      algebraMap (Polynomial K) C.KC d * x = C.biWZToKC A := by
    intro x
    obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective x
    -- Clear denominators of `p ∈ (RatFunc K)[Z]`:
    let d : Polynomial K := ∏ j ∈ p.support, (p.coeff j).denom
    have hd_ne : d ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => RatFunc.denom_ne_zero _
    have hcoeff : ∀ j : ℕ, ∃ a : Polynomial K,
        algebraMap (Polynomial K) (RatFunc K) d * p.coeff j =
          algebraMap (Polynomial K) (RatFunc K) a := by
      intro j
      by_cases hj : j ∈ p.support
      · let rest := ∏ i ∈ p.support.erase j, (p.coeff i).denom
        have hd_eq : d = rest * (p.coeff j).denom := (Finset.prod_erase_mul p.support _ hj).symm
        refine ⟨rest * (p.coeff j).num, ?_⟩
        rw [hd_eq, map_mul, mul_assoc]
        have hd_j : algebraMap (Polynomial K) (RatFunc K) (p.coeff j).denom ≠ 0 :=
          (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (RatFunc.denom_ne_zero _)
        have h1 : algebraMap (Polynomial K) (RatFunc K) (p.coeff j).denom * p.coeff j =
            algebraMap (Polynomial K) (RatFunc K) (p.coeff j).num := by
          have hEq := RatFunc.num_div_denom (p.coeff j)
          have hmul : algebraMap (Polynomial K) (RatFunc K) (p.coeff j).denom *
              (algebraMap (Polynomial K) (RatFunc K) (p.coeff j).num /
                algebraMap (Polynomial K) (RatFunc K) (p.coeff j).denom) =
              algebraMap (Polynomial K) (RatFunc K) (p.coeff j).denom * p.coeff j :=
            congrArg (algebraMap (Polynomial K) (RatFunc K) (p.coeff j).denom * ·) hEq
          rw [mul_div_cancel₀ _ hd_j] at hmul
          exact hmul.symm
        rw [h1, map_mul]
      · have h0 : p.coeff j = 0 := by simpa using hj
        exact ⟨0, by simp [h0]⟩
    choose aOf haOf using hcoeff
    let A : BiWZ K := ∑ j ∈ p.support, Polynomial.C (aOf j) * X ^ j
    refine ⟨A, d, hd_ne, ?_⟩
    have hA_map : A.map (algebraMap (Polynomial K) (RatFunc K)) =
        Polynomial.C (algebraMap (Polynomial K) (RatFunc K) d) * p := by
      ext j
      simp only [A, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
        Polynomial.map_X, finset_sum_coeff, coeff_C_mul]
      by_cases hj : j ∈ p.support
      · rw [Finset.sum_eq_single j]
        · rw [coeff_X_pow, if_pos rfl, mul_one, haOf j]
        · intro i _ hi; rw [coeff_X_pow, if_neg hi.symm, mul_zero]
        · intro h; exact absurd hj h
      · rw [Finset.sum_eq_zero]
        · have h0 : p.coeff j = 0 := by simpa using hj
          simp [h0]
        · intro i hi; have hne : j ≠ i := fun h => hj (h ▸ hi); rw [coeff_X_pow, if_neg hne, mul_zero]
    have hbiWZ_mk : C.biWZToKC A = AdjoinRoot.mk C.PRat (A.map (algebraMap (Polynomial K) (RatFunc K))) := by
      induction A using Polynomial.induction_on' with
      | add u v hu hv => rw [map_add, Polynomial.map_add, map_add, hu, hv]
      | monomial n q =>
        rw [← C_mul_X_pow_eq_monomial]
        simp only [map_mul, map_pow, biWZToKC_C, biWZToKC_X, Polynomial.map_mul, Polynomial.map_C,
          Polynomial.map_pow, Polynomial.map_X, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
        rfl
    rw [hbiWZ_mk, hA_map, map_mul, AdjoinRoot.mk_C]
    rfl
  -- Step 2: lift any `H ∈ K(C)[V]` to `(d, Hlift)` with `d ∈ K[W] \ {0}`, `Hlift ∈ K[W][Z][V]`,
  -- `C (algebraMap d) * H = Hlift.map biWZToKC`.
  have hrep_poly : ∀ H : Polynomial C.KC, ∃ (Hlift : TriWZV K) (d : Polynomial K), d ≠ 0 ∧
      Polynomial.C (algebraMap (Polynomial K) C.KC d) * H = Hlift.map C.biWZToKC := by
    intro H
    choose AOf dOf hdOf hEqOf using fun k => hrep (H.coeff k)
    let d : Polynomial K := ∏ k ∈ H.support, dOf k
    have hd_ne : d ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ => hdOf k
    have hcoef : ∀ k : ℕ, ∃ Ak : BiWZ K,
        algebraMap (Polynomial K) C.KC d * H.coeff k = C.biWZToKC Ak := by
      intro k
      by_cases hk : k ∈ H.support
      · let rest := ∏ j ∈ H.support.erase k, dOf j
        have hd_eq : d = rest * dOf k := (Finset.prod_erase_mul H.support dOf hk).symm
        refine ⟨Polynomial.C rest * AOf k, ?_⟩
        rw [hd_eq, map_mul, mul_assoc, hEqOf k, map_mul, C.biWZToKC_C]
      · have h0 : H.coeff k = 0 := by simpa using hk
        exact ⟨0, by simp [h0]⟩
    choose Ak hAk using hcoef
    refine ⟨∑ k ∈ H.support, Polynomial.C (Ak k) * X ^ k, d, hd_ne, ?_⟩
    ext k
    simp only [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
      Polynomial.map_X, finset_sum_coeff, coeff_C_mul]
    by_cases hk : k ∈ H.support
    · rw [Finset.sum_eq_single k]
      · rw [coeff_X_pow, if_pos rfl, mul_one, hAk k]
      · intro j _ hj; rw [coeff_X_pow, if_neg hj.symm, mul_zero]
      · intro h; exact absurd hk h
    · rw [Finset.sum_eq_zero]
      · have h0 : H.coeff k = 0 := by simpa using hk
        simp [h0]
      · intro j hj; have hne : k ≠ j := fun h => hk (h ▸ hj); rw [coeff_X_pow, if_neg hne, mul_zero]
  -- Step 3: for any nonzero `A ∈ K[W][Z]` not divisible by `C.P`, `Res_Z(P, A) ∈ K[W]` is nonzero
  -- and its roots contain all `w ∈ K` where `P(w, z0) = 0 ∧ A(w, z0) = 0` for some `z0`.
  have hbiWZ_mk : ∀ A : BiWZ K,
      C.biWZToKC A = AdjoinRoot.mk C.PRat (A.map (algebraMap (Polynomial K) (RatFunc K))) := by
    intro A
    induction A using Polynomial.induction_on' with
    | add u v hu hv => rw [map_add, Polynomial.map_add, map_add, hu, hv]
    | monomial n q =>
      rw [← C_mul_X_pow_eq_monomial]
      simp only [map_mul, map_pow, biWZToKC_C, biWZToKC_X, Polynomial.map_mul,
        Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
      rfl
  have hbad_W : ∀ A : BiWZ K, ¬ C.P ∣ A →
      ∃ bad : Polynomial K, bad ≠ 0 ∧ ∀ w z0 : K, evalWZ w z0 C.P = 0 → evalWZ w z0 A = 0 → bad.eval w = 0 := by
    intro A hAndvd
    let bad : Polynomial K := Polynomial.resultant C.P A C.P.natDegree A.natDegree
    have hbad_ne : bad ≠ 0 := by
      have hA_rat_ndvd : ¬ C.PRat ∣ A.map (algebraMap (Polynomial K) (RatFunc K)) := by
        intro h
        exact hAndvd ((C.biWZToKC_eq_zero_iff_dvd A).mp (by rw [hbiWZ_mk A]; exact AdjoinRoot.mk_eq_zero.mpr h))
      have hcopA : IsCoprime C.PRat (A.map (algebraMap (Polynomial K) (RatFunc K))) :=
        C.PRat_irreducible.coprime_iff_not_dvd.mpr hA_rat_ndvd
      intro h0
      have hmap0 : Polynomial.resultant C.PRat (A.map (algebraMap (Polynomial K) (RatFunc K)))
          C.PRat.natDegree (A.map (algebraMap (Polynomial K) (RatFunc K))).natDegree = 0 := by
        rw [C.PRat_natDegree, Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective _ _)]
        have hres := Polynomial.resultant_map_map C.P A C.P.natDegree A.natDegree
          (algebraMap (Polynomial K) (RatFunc K))
        change Polynomial.resultant (C.P.map _) (A.map _) C.P.natDegree A.natDegree = 0
        rw [hres]
        change algebraMap (Polynomial K) (RatFunc K) bad = 0
        rw [h0, map_zero]
      exact ((Polynomial.resultant_eq_zero_iff).mp hmap0).2 hcopA
    refine ⟨bad, hbad_ne, fun w z0 hPz hAz => ?_⟩
    have heval : bad.eval w = Polynomial.resultant
        (C.P.map (Polynomial.evalRingHom w)) (A.map (Polynomial.evalRingHom w)) C.P.natDegree A.natDegree := by
      exact (Polynomial.resultant_map_map C.P A C.P.natDegree A.natDegree
        (Polynomial.evalRingHom w)).symm
    rw [heval]
    set m := C.P.natDegree
    set n := A.natDegree
    let M : Matrix (Fin (m + n)) (Fin (m + n)) K :=
      Polynomial.sylvester (C.P.map (Polynomial.evalRingHom w)) (A.map (Polynomial.evalRingHom w)) m n
    let vec : Fin (m + n) → K := fun i => z0 ^ (i : ℕ)
    have hvecM : Matrix.vecMul vec M = 0 := by
      ext j
      simp only [Matrix.vecMul, dotProduct, Pi.zero_apply, M, Polynomial.sylvester, Matrix.of_apply]
      have hcol : ∀ (p : BiWZ K) (d shift : ℕ), p.natDegree ≤ d → shift + d < m + n →
          evalWZ w z0 p = 0 →
          (∑ i : Fin (m + n), vec i *
            (if shift ≤ (i : ℕ) ∧ (i : ℕ) ≤ shift + d then
              (p.map (Polynomial.evalRingHom w)).coeff ((i : ℕ) - shift) else 0)) = 0 := by
        intro p d shift hp hbound hp0
        have h1 : (∑ i : Fin (m + n), vec i *
            (if shift ≤ (i : ℕ) ∧ (i : ℕ) ≤ shift + d then
              (p.map (Polynomial.evalRingHom w)).coeff ((i : ℕ) - shift) else 0)) =
            ∑ i ∈ Finset.univ.filter (fun i : Fin (m + n) => shift ≤ (i : ℕ) ∧ (i : ℕ) ≤ shift + d),
              vec i * (p.map (Polynomial.evalRingHom w)).coeff ((i : ℕ) - shift) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
        rw [h1]
        have h2 : (∑ i ∈ Finset.univ.filter (fun i : Fin (m + n) => shift ≤ (i : ℕ) ∧ (i : ℕ) ≤ shift + d),
            vec i * (p.map (Polynomial.evalRingHom w)).coeff ((i : ℕ) - shift)) =
            ∑ k ∈ Finset.range (d + 1), z0 ^ shift * ((p.map (Polynomial.evalRingHom w)).coeff k * z0 ^ k) := by
          rw [← Fin.sum_univ_eq_sum_range _ (d + 1)]
          symm
          refine Finset.sum_nbij (fun k : Fin (d + 1) => (⟨shift + (k : ℕ), by omega⟩ : Fin (m + n))) ?_ ?_ ?_ ?_
          · intro k _; rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_, ?_⟩ <;> dsimp only <;> omega
          · intro k1 _ k2 _ h; ext; have := congrArg Fin.val h; dsimp only at this; omega
          · intro i hi
            rw [Finset.mem_coe, Finset.mem_filter] at hi
            refine ⟨⟨(i : ℕ) - shift, by omega⟩, Finset.mem_coe.mpr (Finset.mem_univ _), ?_⟩
            ext; dsimp only; omega
          · intro k _; simp only [vec, Nat.add_sub_cancel_left, pow_add]; ring
        have hev_eq : (p.map (Polynomial.evalRingHom w)).eval z0 = evalWZ w z0 p := by
          rw [Polynomial.eval_map]; rfl
        rw [h2, ← Finset.mul_sum,
          ← Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (Polynomial.natDegree_map_le.trans hp)),
          hev_eq, hp0, mul_zero]
      refine Fin.addCases (m := m) (n := n) (fun j₁ => ?_) (fun j₂ => ?_) j
      · simp only [Fin.addCases_left, Set.mem_Icc]
        exact hcol A n j₁ le_rfl (by omega) hAz
      · simp only [Fin.addCases_right, Set.mem_Icc]
        exact hcol C.P m j₂ le_rfl (by omega) hPz
    have hadj : Matrix.vecMul (Matrix.vecMul vec M) M.adjugate = 0 := by rw [hvecM, Matrix.zero_vecMul]
    rw [Matrix.vecMul_vecMul, Matrix.mul_adjugate, Matrix.vecMul_smul, Matrix.vecMul_one] at hadj
    have h0 := congrFun hadj ⟨0, by have := C.hP_degZ; omega⟩
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, vec, pow_zero, mul_one] at h0
    exact h0
  -- Step 4: collect the finite bad `W`-polynomial (avoiding `S = 0`, `d_G = 0`, `lc(Glift) = 0`,
  -- and `d_{Q_F} = 0` for each `F ∈ Fs`).
  obtain ⟨Glift, dG, hdG_ne, hGlift_eq⟩ := hrep_poly G
  have hG_ne : G ≠ 0 := by intro h0; rw [h0, natDegree_zero] at hG_pos; omega
  have hGlift_lc_ndvd : ¬ C.P ∣ Glift.coeff G.natDegree := by
    rw [← C.biWZToKC_eq_zero_iff_dvd]
    have hcoeff := congrArg (fun p : Polynomial C.KC => p.coeff G.natDegree) hGlift_eq
    dsimp only at hcoeff
    rw [coeff_C_mul, coeff_map] at hcoeff
    rw [← hcoeff]
    have hdG_KC : algebraMap (Polynomial K) C.KC dG ≠ 0 := by
      rw [IsScalarTower.algebraMap_apply (Polynomial K) (RatFunc K) C.KC]
      exact (map_ne_zero_iff _ (algebraMap (RatFunc K) C.KC).injective).mpr
        ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hdG_ne)
    exact mul_ne_zero hdG_KC (leadingCoeff_ne_zero.mpr hG_ne)
  obtain ⟨badS, hbadS_ne, hbadS⟩ := hbad_W S hS_ndvd
  obtain ⟨badLc, hbadLc_ne, hbadLc⟩ := hbad_W (Glift.coeff G.natDegree) hGlift_lc_ndvd
  have hQF_lift : ∀ F : {F // F ∈ Fs}, ∃ (Qlift : TriWZV K) (dF : Polynomial K), dF ≠ 0 ∧
      Polynomial.C (algebraMap (Polynomial K) C.KC (dG * dF)) * F.1.map C.biWZToKC =
        Glift.map C.biWZToKC * Qlift.map C.biWZToKC := by
    intro ⟨F, hF⟩
    rcases hdvd F hF with ⟨QF, hQF⟩
    obtain ⟨Qlift, dF, hdF_ne, hQlift_eq⟩ := hrep_poly QF
    refine ⟨Qlift, dF, hdF_ne, ?_⟩
    rw [hQF, ← hGlift_eq, ← hQlift_eq, map_mul, map_mul]; ring
  choose QliftOf dFOf hdF_ne hQlift_eq using hQF_lift
  let badPoly : Polynomial K :=
    badS * badLc * dG * ∏ F : {F // F ∈ Fs}, dFOf F
  have hbadPoly_ne : badPoly ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hbadS_ne hbadLc_ne) hdG_ne)
      (Finset.prod_ne_zero_iff.mpr fun F _ => hdF_ne F)
  have hexists_pt : ∀ w : K, badPoly.eval w ≠ 0 →
      ∃ v0 z0 : K, evalWZ w z0 C.P = 0 ∧ evalWZ w z0 S ≠ 0 ∧
        ∀ F ∈ Fs, evalWVZ w v0 z0 F = 0 := by
    intro w hw
    have hbadS_w : badS.eval w ≠ 0 := fun h => hw (by simp [badPoly, h])
    have hbadLc_w : badLc.eval w ≠ 0 := fun h => hw (by simp [badPoly, h])
    have hdG_w : dG.eval w ≠ 0 := fun h => hw (by simp [badPoly, h])
    have hdF_w : ∀ F : {F // F ∈ Fs}, (dFOf F).eval w ≠ 0 := fun F h => hw (by
      simp only [badPoly, eval_mul, eval_prod]
      rw [Finset.prod_eq_zero (Finset.mem_univ F) h, mul_zero])
    have hPw_mon : (C.P.map (Polynomial.evalRingHom w)).Monic := C.hP_mon.map _
    have hPw_deg : (C.P.map (Polynomial.evalRingHom w)).degree ≠ 0 := by
      rw [Polynomial.degree_eq_natDegree hPw_mon.ne_zero, C.hP_mon.natDegree_map]
      exact_mod_cast (by have := C.hP_degZ; omega : C.P.natDegree ≠ 0)
    obtain ⟨z0, hz0⟩ := IsAlgClosed.exists_root (C.P.map (Polynomial.evalRingHom w)) hPw_deg
    have hPz0 : evalWZ w z0 C.P = 0 := by
      have : (C.P.map (Polynomial.evalRingHom w)).eval z0 = evalWZ w z0 C.P := by
        rw [Polynomial.eval_map]; rfl
      rw [← this]; exact hz0
    have hSz0 : evalWZ w z0 S ≠ 0 := fun h => hbadS_w (hbadS w z0 hPz0 h)
    have hGliftw_deg_pos : 1 ≤ (evalWZV_V w z0 Glift).natDegree := by
      have hlc_ne : (evalWZV_V w z0 Glift).coeff G.natDegree ≠ 0 := by
        rw [evalWZV_V, coe_mapRingHom, coeff_map]
        exact fun h => hbadLc_w (hbadLc w z0 hPz0 h)
      exact hG_pos.trans (le_natDegree_of_ne_zero hlc_ne)
    have hGliftw_deg_ne0 : (evalWZV_V w z0 Glift).degree ≠ 0 := by
      have hne : evalWZV_V w z0 Glift ≠ 0 := fun h => by rw [h, natDegree_zero] at hGliftw_deg_pos; omega
      rw [Polynomial.degree_eq_natDegree hne]
      exact_mod_cast (by omega : (evalWZV_V w z0 Glift).natDegree ≠ 0)
    obtain ⟨v0, hv0⟩ := IsAlgClosed.exists_root (evalWZV_V w z0 Glift) hGliftw_deg_ne0
    refine ⟨v0, z0, hPz0, hSz0, fun F hF => ?_⟩
    let Diff : TriWZV K := Polynomial.C (Polynomial.C (dG * dFOf ⟨F, hF⟩)) * F - Glift * QliftOf ⟨F, hF⟩
    have hDiff_KC : Diff.map C.biWZToKC = 0 := by
      simp only [Diff, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, C.biWZToKC_C]
      rw [hQlift_eq ⟨F, hF⟩, sub_self]
    have hDiff_eval : evalWVZ w v0 z0 Diff = 0 := by
      have hV0 : evalWZV_V w z0 Diff = 0 := by
        ext k
        rw [evalWZV_V, coe_mapRingHom, coeff_map, coeff_zero]
        have hk0 : C.biWZToKC (Diff.coeff k) = 0 := by
          have hk := congrArg (fun p : Polynomial C.KC => p.coeff k) hDiff_KC
          dsimp only at hk
          rwa [coeff_map, coeff_zero] at hk
        rcases (C.biWZToKC_eq_zero_iff_dvd (Diff.coeff k)).mp hk0 with ⟨Q, hQ⟩
        rw [hQ, map_mul, hPz0, zero_mul]
      simp [evalWVZ, hV0]
    have hDiff_expand : evalWVZ w v0 z0 Diff =
        (dG.eval w * (dFOf ⟨F, hF⟩).eval w) * evalWVZ w v0 z0 F -
        evalWVZ w v0 z0 Glift * evalWVZ w v0 z0 (QliftOf ⟨F, hF⟩) := by
      have h1 := (evalWVZ w v0 z0).map_sub
        (Polynomial.C (Polynomial.C (dG * dFOf ⟨F, hF⟩)) * F) (Glift * QliftOf ⟨F, hF⟩)
      have h2 := (evalWVZ w v0 z0).map_mul (Polynomial.C (Polynomial.C (dG * dFOf ⟨F, hF⟩))) F
      have h3 := (evalWVZ w v0 z0).map_mul Glift (QliftOf ⟨F, hF⟩)
      change (evalWVZ w v0 z0) (Polynomial.C (Polynomial.C (dG * dFOf ⟨F, hF⟩)) * F - Glift * QliftOf ⟨F, hF⟩) = _
      rw [h1, h2, h3, evalWVZ_C, evalWZ_C, eval_mul]
    rw [hDiff_expand] at hDiff_eval
    have hGlift_v0 : evalWVZ w v0 z0 Glift = 0 := hv0
    rw [hGlift_v0, zero_mul, sub_zero] at hDiff_eval
    exact (mul_eq_zero.mp hDiff_eval).resolve_left (mul_ne_zero hdG_w (hdF_w ⟨F, hF⟩))
  -- Since `K` is infinite and `badPoly ≠ 0` has finitely many roots, `{w | badPoly.eval w ≠ 0}` is infinite.
  have hW_inf : Set.Infinite {w : K | badPoly.eval w ≠ 0} := by
    have hfin : {w : K | badPoly.eval w = 0}.Finite := by
      refine (badPoly.roots.toFinset.finite_toSet).subset fun w hw => ?_
      rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hbadPoly_ne, IsRoot.def]
      exact hw
    exact Set.Infinite.diff Set.infinite_univ hfin |>.mono fun w hw => hw.2
  -- Map `w ↦ (w, v0(w), z0(w))` injectively into the zero locus.
  choose v0Of z0Of hptSpec using hexists_pt
  let φ : {w : K // badPoly.eval w ≠ 0} → K × K × K := fun w => (w.1, v0Of w.1 w.2, z0Of w.1 w.2)
  have hφ_inj : Function.Injective φ := fun w1 w2 h => Subtype.ext (congrArg Prod.fst h)
  haveI : Infinite {w : K // badPoly.eval w ≠ 0} := hW_inf.to_subtype
  exact (Set.infinite_range_of_injective hφ_inj).mono fun p hp => by
    rcases hp with ⟨w, rfl⟩
    exact hptSpec w.1 w.2

end PlaneCurveData

end CurveProductFormula

end RsProximity
