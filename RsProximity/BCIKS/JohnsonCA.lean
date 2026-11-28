import RsProximity.BCIKS.HenselWeight
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.RingTheory.Polynomial.Content

-- ============================================================================
-- Johnson-regime correlated agreement (BCIKS Theorems 5.1, 5.2, and 1.4)
-- ============================================================================
--
-- Completes the Guruswami-Sudan + Hensel-lifting proof of correlated agreement
-- for Reed-Solomon codes up to the Johnson radius `1 - √ρ`:
--   1. Trivariate factorization, separable reduction (`q0 = 1` or `q0 = p^f`),
--      BCIKS Claim 5.6 (good starting point `x0 ∈ F`), and Claim 5.7
--      (pigeonhole onto a factor pair `(R, H)`).
--   2. Steps 5, 7, 8 (BCIKS Claims 5.9–5.11 & Appendix C unified for any
--      characteristic power `q0`): lifting to `P(X, Z) = v0(X) + Z * v1(X)`
--      and double-counting shared agreement.
--   3. BCIKS Theorem 5.1, Theorem 5.2, and `lineCorrelatedAgreement_upTo_johnsonRadius`
--      (Theorem 1.4 / Eq. 1.2).
--
-- Dependencies: BCIKS.HenselWeight -> BCIKS.JohnsonCA.
-- Consumer: RsProximity (root module).
--
-- Part of the RsProximity library.

namespace RsProximity

open Polynomial

section TrivariateFactorization

variable {F : Type*} [Field F]

/-- Maximum `X`-degree of all `Y`-coefficients of `Q ∈ F[Z][X][Y]`. -/
noncomputable def degX_Y (Q : Polynomial (Polynomial (Polynomial F))) : ℕ :=
  Q.support.sup fun j => (Q.coeff j).natDegree

@[simp]
lemma degX_Y_zero : degX_Y (0 : Polynomial (Polynomial (Polynomial F))) = 0 := by
  simp [degX_Y]

lemma degX_Y_le_iff {d : ℕ} {Q : Polynomial (Polynomial (Polynomial F))} :
    degX_Y Q ≤ d ↔ ∀ j, Q.coeff j ≠ 0 → (Q.coeff j).natDegree ≤ d := by
  simp only [degX_Y, Finset.sup_le_iff, mem_support_iff]

lemma le_degX_Y_of_coeff_ne_zero {Q : Polynomial (Polynomial (Polynomial F))} {j : ℕ}
    (hj : Q.coeff j ≠ 0) :
    (Q.coeff j).natDegree ≤ degX_Y Q :=
  degX_Y_le_iff.mp le_rfl j hj

lemma degX_Y_mul_le (A B : Polynomial (Polynomial (Polynomial F))) :
    degX_Y (A * B) ≤ degX_Y A + degX_Y B := by
  rw [degX_Y_le_iff]
  intro k _
  rw [coeff_mul]
  refine natDegree_sum_le_of_forall_le _ _ fun x _ => ?_
  by_cases h0 : A.coeff x.1 * B.coeff x.2 = 0
  · simp [h0]
  · exact natDegree_mul_le.trans (Nat.add_le_add
      (le_degX_Y_of_coeff_ne_zero (left_ne_zero_of_mul h0))
      (le_degX_Y_of_coeff_ne_zero (right_ne_zero_of_mul h0)))

/-- Exact additivity of `degX_Y` on nonzero trivariate polynomials. -/
lemma degX_Y_mul {A B : Polynomial (Polynomial (Polynomial F))} (hA : A ≠ 0) (hB : B ≠ 0) :
    degX_Y (A * B) = degX_Y A + degX_Y B := by
  classical
  refine le_antisymm (degX_Y_mul_le A B) ?_
  have hAsup : A.support.Nonempty := support_nonempty.mpr hA
  have hBsup : B.support.Nonempty := support_nonempty.mpr hB
  obtain ⟨j1, hj1_mem, hj1_eq⟩ :=
    Finset.exists_mem_eq_sup A.support hAsup (fun j => (A.coeff j).natDegree)
  obtain ⟨j2, hj2_mem, hj2_eq⟩ :=
    Finset.exists_mem_eq_sup B.support hBsup (fun j => (B.coeff j).natDegree)
  let topA := A.support.filter fun j => (A.coeff j).natDegree = degX_Y A
  let topB := B.support.filter fun j => (B.coeff j).natDegree = degX_Y B
  have htopA : topA.Nonempty := ⟨j1, Finset.mem_filter.mpr ⟨hj1_mem, hj1_eq.symm⟩⟩
  have htopB : topB.Nonempty := ⟨j2, Finset.mem_filter.mpr ⟨hj2_mem, hj2_eq.symm⟩⟩
  let jA := topA.max' htopA
  let jB := topB.max' htopB
  have hjA_mem := Finset.max'_mem topA htopA
  have hjB_mem := Finset.max'_mem topB htopB
  have hjA_ne : A.coeff jA ≠ 0 := mem_support_iff.mp (Finset.mem_filter.mp hjA_mem).1
  have hjB_ne : B.coeff jB ≠ 0 := mem_support_iff.mp (Finset.mem_filter.mp hjB_mem).1
  have hjA_deg : (A.coeff jA).natDegree = degX_Y A := (Finset.mem_filter.mp hjA_mem).2
  have hjB_deg : (B.coeff jB).natDegree = degX_Y B := (Finset.mem_filter.mp hjB_mem).2
  have hmain_ne : A.coeff jA * B.coeff jB ≠ 0 := mul_ne_zero hjA_ne hjB_ne
  have hmain_deg : (A.coeff jA * B.coeff jB).natDegree = degX_Y A + degX_Y B := by
    rw [natDegree_mul hjA_ne hjB_ne, hjA_deg, hjB_deg]
  let k := jA + jB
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
        have hAx : A.coeff x.1 ≠ 0 := left_ne_zero_of_mul hne
        have hBx : B.coeff x.2 ≠ 0 := right_ne_zero_of_mul hne
        have h1 : (A.coeff x.1).natDegree ≤ degX_Y A := le_degX_Y_of_coeff_ne_zero hAx
        have h2 : (B.coeff x.2).natDegree ≤ degX_Y B := le_degX_Y_of_coeff_ne_zero hBx
        have hstrict : (A.coeff x.1).natDegree < degX_Y A ∨ (B.coeff x.2).natDegree < degX_Y B := by
          by_cases hgt : jA < x.1
          · left
            refine lt_of_le_of_ne h1 fun heq => ?_
            have hmem : x.1 ∈ topA := Finset.mem_filter.mpr ⟨mem_support_iff.mpr hAx, heq⟩
            exact absurd (Finset.le_max' topA x.1 hmem) (not_le.mpr hgt)
          · right
            have hgt2 : jB < x.2 := by
              by_contra hle
              exact hxne (Prod.ext (by omega) (by omega))
            refine lt_of_le_of_ne h2 fun heq => ?_
            have hmem : x.2 ∈ topB := Finset.mem_filter.mpr ⟨mem_support_iff.mpr hBx, heq⟩
            exact absurd (Finset.le_max' topB x.2 hmem) (not_le.mpr hgt2)
        rw [natDegree_mul hAx hBx, hmain_deg]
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
  have hk_deg : ((A * B).coeff k).natDegree = degX_Y A + degX_Y B := by
    rw [hsplit]
    rcases hrest_lt with hr | hlt
    · simpa [hr] using hmain_deg
    · rw [natDegree_add_eq_left_of_natDegree_lt hlt, hmain_deg]
  rw [← hk_deg]
  exact le_degX_Y_of_coeff_ne_zero hk_ne

lemma degX_Y_dvd_le {A B : Polynomial (Polynomial (Polynomial F))} (hdvd : A ∣ B) (hB : B ≠ 0) :
    degX_Y A ≤ degX_Y B := by
  rcases hdvd with ⟨C, rfl⟩
  rw [degX_Y_mul (left_ne_zero_of_mul hB) (right_ne_zero_of_mul hB)]
  exact Nat.le_add_right _ _

lemma le_degYZ_of_coeff_ne_zero {Q : Polynomial (Polynomial (Polynomial F))} {j i : ℕ}
    (hij : (Q.coeff j).coeff i ≠ 0) :
    ((Q.coeff j).coeff i).natDegree + j ≤ degYZ Q := by
  have h := (degYZ_le_iff Q (degYZ Q)).mp le_rfl j i hij
  omega

/-- Exact additivity of `degYZ` on nonzero trivariate polynomials `F[Z][X][Y]`. -/
lemma degYZ_mul_le (A B : Polynomial (Polynomial (Polynomial F))) :
    degYZ (A * B) ≤ degYZ A + degYZ B := by
  rw [degYZ_le_iff]
  intro j i hij
  rw [coeff_mul, finset_sum_coeff] at hij ⊢
  obtain ⟨x0, hx0, hx0_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hij
  have hx0_sum : x0.1 + x0.2 = j := Finset.mem_antidiagonal.mp hx0
  rw [coeff_mul] at hx0_ne
  obtain ⟨y0, hy0, hy0_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx0_ne
  have h1 := le_degYZ_of_coeff_ne_zero (left_ne_zero_of_mul hy0_ne)
  have h2 := le_degYZ_of_coeff_ne_zero (right_ne_zero_of_mul hy0_ne)
  have hj_le : j ≤ degYZ A + degYZ B := by omega
  have hdeg : (∑ x ∈ Finset.antidiagonal j, (A.coeff x.1 * B.coeff x.2).coeff i).natDegree ≤
      degYZ A + degYZ B - j := by
    refine natDegree_sum_le_of_forall_le _ _ fun x hx => ?_
    rw [coeff_mul]
    refine natDegree_sum_le_of_forall_le _ _ fun y _ => ?_
    by_cases h0 : (A.coeff x.1).coeff y.1 * (B.coeff x.2).coeff y.2 = 0
    · simp [h0]
    · have hA1 := le_degYZ_of_coeff_ne_zero (left_ne_zero_of_mul h0)
      have hB1 := le_degYZ_of_coeff_ne_zero (right_ne_zero_of_mul h0)
      have hxs : x.1 + x.2 = j := Finset.mem_antidiagonal.mp hx
      have hmul := natDegree_mul (left_ne_zero_of_mul h0) (right_ne_zero_of_mul h0)
      omega
  omega

/-- Exact additivity of `degYZ` on nonzero trivariate polynomials `F[Z][X][Y]`. -/
lemma degYZ_mul {A B : Polynomial (Polynomial (Polynomial F))} (hA : A ≠ 0) (hB : B ≠ 0) :
    degYZ (A * B) = degYZ A + degYZ B := by
  classical
  refine le_antisymm (degYZ_mul_le A B) ?_
  have lex_max : ∀ P : Polynomial (Polynomial (Polynomial F)), P ≠ 0 →
      ∃ j0 i0 : ℕ, (P.coeff j0).coeff i0 ≠ 0 ∧
        ((P.coeff j0).coeff i0).natDegree + j0 = degYZ P ∧
        (∀ j i, (P.coeff j).coeff i ≠ 0 → j > j0 →
          ((P.coeff j).coeff i).natDegree + j < degYZ P) ∧
        (∀ i, (P.coeff j0).coeff i ≠ 0 → i > i0 →
          ((P.coeff j0).coeff i).natDegree + j0 < degYZ P) := by
    intro P hP
    have hPsup : P.support.Nonempty := support_nonempty.mpr hP
    let pairs := P.support.biUnion fun j => (P.coeff j).support.image fun i => (j, i)
    have hpairs_ne : pairs.Nonempty := by
      obtain ⟨j, hj⟩ := hPsup
      have hne : P.coeff j ≠ 0 := mem_support_iff.mp hj
      obtain ⟨i, hi⟩ := support_nonempty.mpr hne
      exact ⟨(j, i), Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_image.mpr ⟨i, hi, rfl⟩⟩⟩
    have hsup_eq : pairs.sup (fun p => ((P.coeff p.1).coeff p.2).natDegree + p.1) = degYZ P := by
      refine le_antisymm ?_ ?_
      · refine Finset.sup_le fun p hp => ?_
        rcases Finset.mem_biUnion.mp hp with ⟨j, _, hi⟩
        rcases Finset.mem_image.mp hi with ⟨i, hi', rfl⟩
        exact le_degYZ_of_coeff_ne_zero (mem_support_iff.mp hi')
      · rw [degYZ_le_iff]
        intro j i hij
        have hj : j ∈ P.support := mem_support_iff.mpr fun h0 => hij (by simp [h0])
        have hmem : (j, i) ∈ pairs :=
          Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_image.mpr ⟨i, mem_support_iff.mpr hij, rfl⟩⟩
        have hle := Finset.le_sup (f := fun p : ℕ × ℕ => ((P.coeff p.1).coeff p.2).natDegree + p.1) hmem
        dsimp only at hle; omega
    obtain ⟨p1, hp1_mem, hp1_eq⟩ := Finset.exists_mem_eq_sup pairs hpairs_ne
      (fun p => ((P.coeff p.1).coeff p.2).natDegree + p.1)
    let topPairs := pairs.filter fun p => ((P.coeff p.1).coeff p.2).natDegree + p.1 = degYZ P
    have htop_ne : topPairs.Nonempty := ⟨p1, Finset.mem_filter.mpr ⟨hp1_mem, hp1_eq.symm.trans hsup_eq⟩⟩
    let j0 := (topPairs.image Prod.fst).max' (htop_ne.image _)
    have hj0_mem : j0 ∈ topPairs.image Prod.fst := Finset.max'_mem _ _
    let topI := (topPairs.filter fun p => p.1 = j0).image Prod.snd
    have htopI_ne : topI.Nonempty := by
      rcases Finset.mem_image.mp hj0_mem with ⟨p, hp, hp1⟩
      exact ⟨p.2, Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, hp1⟩, rfl⟩⟩
    let i0 := topI.max' htopI_ne
    have hi0_mem : (j0, i0) ∈ topPairs := by
      have h1 := Finset.max'_mem topI htopI_ne
      rcases Finset.mem_image.mp h1 with ⟨p, hp, hpeq⟩
      rcases Finset.mem_filter.mp hp with ⟨hp_top, hp1⟩
      have : p = (j0, i0) := Prod.ext hp1 hpeq
      rwa [← this]
    rcases Finset.mem_filter.mp hi0_mem with ⟨hp_mem, hdeg_eq⟩
    have hne : (P.coeff j0).coeff i0 ≠ 0 := by
      rcases Finset.mem_biUnion.mp hp_mem with ⟨j, _, hi⟩
      rcases Finset.mem_image.mp hi with ⟨i, hi', heq⟩
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      exact mem_support_iff.mp hi'
    refine ⟨j0, i0, hne, hdeg_eq, ?_, ?_⟩
    · intro j i hij hgt
      have hle := le_degYZ_of_coeff_ne_zero hij
      refine lt_of_le_of_ne hle fun heq => ?_
      have hj : j ∈ P.support := mem_support_iff.mpr fun h0 => hij (by simp [h0])
      have hmem : (j, i) ∈ topPairs := Finset.mem_filter.mpr
        ⟨Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_image.mpr ⟨i, mem_support_iff.mpr hij, rfl⟩⟩, heq⟩
      have hle_j : j ≤ j0 := Finset.le_max' (topPairs.image Prod.fst) j
        (Finset.mem_image.mpr ⟨(j, i), hmem, rfl⟩)
      omega
    · intro i hij hgt
      have hle := le_degYZ_of_coeff_ne_zero hij
      refine lt_of_le_of_ne hle fun heq => ?_
      have hj : j0 ∈ P.support := mem_support_iff.mpr fun h0 => hij (by simp [h0])
      have hmem : (j0, i) ∈ topPairs := Finset.mem_filter.mpr
        ⟨Finset.mem_biUnion.mpr ⟨j0, hj, Finset.mem_image.mpr ⟨i, mem_support_iff.mpr hij, rfl⟩⟩, heq⟩
      have hle_i : i ≤ i0 := Finset.le_max' topI i
        (Finset.mem_image.mpr ⟨(j0, i), Finset.mem_filter.mpr ⟨hmem, rfl⟩, rfl⟩)
      omega
  obtain ⟨jA, iA, hA_ne, hA_eq, hA_gtj, hA_gti⟩ := lex_max A hA
  obtain ⟨jB, iB, hB_ne, hB_eq, hB_gtj, hB_gti⟩ := lex_max B hB
  let jS := jA + jB
  let iS := iA + iB
  have hmain_ne : (A.coeff jA).coeff iA * (B.coeff jB).coeff iB ≠ 0 := mul_ne_zero hA_ne hB_ne
  have hmain_deg : ((A.coeff jA).coeff iA * (B.coeff jB).coeff iB).natDegree =
      ((A.coeff jA).coeff iA).natDegree + ((B.coeff jB).coeff iB).natDegree :=
    natDegree_mul hA_ne hB_ne
  let Sprod := Finset.antidiagonal jS ×ˢ Finset.antidiagonal iS
  let f : (ℕ × ℕ) × (ℕ × ℕ) → Polynomial F :=
    fun p => (A.coeff p.1.1).coeff p.2.1 * (B.coeff p.1.2).coeff p.2.2
  have hexpand : ((A * B).coeff jS).coeff iS = ∑ p ∈ Sprod, f p := by
    rw [coeff_mul, finset_sum_coeff, Finset.sum_product]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [coeff_mul]
  let p0 : (ℕ × ℕ) × (ℕ × ℕ) := ((jA, jB), (iA, iB))
  have hp0_mem : p0 ∈ Sprod :=
    Finset.mem_product.mpr ⟨Finset.mem_antidiagonal.mpr rfl, Finset.mem_antidiagonal.mpr rfl⟩
  let rest := ∑ p ∈ Sprod.erase p0, f p
  have hsplit : ((A * B).coeff jS).coeff iS = f p0 + rest := by
    rw [hexpand]
    exact (Finset.add_sum_erase Sprod f hp0_mem).symm
  have hrest_lt : rest = 0 ∨ rest.natDegree < (f p0).natDegree := by
    by_cases hr : rest = 0
    · exact Or.inl hr
    · right
      have hlt_each : ∀ p ∈ Sprod.erase p0, f p ≠ 0 → (f p).natDegree < (f p0).natDegree := by
        intro p hp hfne
        have hp_mem := Finset.mem_of_mem_erase hp
        have hp_ne : p ≠ p0 := Finset.ne_of_mem_erase hp
        have hj_sum : p.1.1 + p.1.2 = jA + jB :=
          Finset.mem_antidiagonal.mp (Finset.mem_product.mp hp_mem).1
        have hi_sum : p.2.1 + p.2.2 = iA + iB :=
          Finset.mem_antidiagonal.mp (Finset.mem_product.mp hp_mem).2
        have h1ne : (A.coeff p.1.1).coeff p.2.1 ≠ 0 := left_ne_zero_of_mul hfne
        have h2ne : (B.coeff p.1.2).coeff p.2.2 ≠ 0 := right_ne_zero_of_mul hfne
        have h1le := le_degYZ_of_coeff_ne_zero h1ne
        have h2le := le_degYZ_of_coeff_ne_zero h2ne
        have hstrict :
            ((A.coeff p.1.1).coeff p.2.1).natDegree + p.1.1 < degYZ A ∨
            ((B.coeff p.1.2).coeff p.2.2).natDegree + p.1.2 < degYZ B := by
          by_cases hj1 : jA < p.1.1
          · exact Or.inl (hA_gtj p.1.1 p.2.1 h1ne hj1)
          · by_cases hj2 : jB < p.1.2
            · exact Or.inr (hB_gtj p.1.2 p.2.2 h2ne hj2)
            · have hjeq1 : p.1.1 = jA := by omega
              have hjeq2 : p.1.2 = jB := by omega
              by_cases hi1 : iA < p.2.1
              · left; rw [hjeq1]; exact hA_gti p.2.1 (hjeq1 ▸ h1ne) hi1
              · right
                have hi2 : iB < p.2.2 := by
                  by_contra hle
                  have hieq1 : p.2.1 = iA := by omega
                  have hieq2 : p.2.2 = iB := by omega
                  exact hp_ne (Prod.ext (Prod.ext hjeq1 hjeq2) (Prod.ext hieq1 hieq2))
                rw [hjeq2]; exact hB_gti p.2.2 (hjeq2 ▸ h2ne) hi2
        rw [show (f p).natDegree = ((A.coeff p.1.1).coeff p.2.1).natDegree +
            ((B.coeff p.1.2).coeff p.2.2).natDegree from natDegree_mul h1ne h2ne,
          show (f p0).natDegree = ((A.coeff jA).coeff iA).natDegree +
            ((B.coeff jB).coeff iB).natDegree from hmain_deg]
        omega
      obtain ⟨p1, hp1, hp1_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hr
      have hpos : 0 < (f p0).natDegree := lt_of_le_of_lt (Nat.zero_le _) (hlt_each p1 hp1 hp1_ne)
      have hle : rest.natDegree ≤ (f p0).natDegree - 1 := by
        refine natDegree_sum_le_of_forall_le _ _ fun p hp => ?_
        by_cases h0 : f p = 0
        · simp [h0]
        · have := hlt_each p hp h0; omega
      omega
  have hij_ne : ((A * B).coeff jS).coeff iS ≠ 0 := by
    rw [hsplit]
    rcases hrest_lt with hr | hlt
    · rw [hr, add_zero]; exact hmain_ne
    · intro h0
      have heq : f p0 = -rest := eq_neg_of_add_eq_zero_left h0
      rw [heq, natDegree_neg] at hlt
      exact lt_irrefl _ hlt
  have hij_deg : (((A * B).coeff jS).coeff iS).natDegree = (f p0).natDegree := by
    rw [hsplit]
    rcases hrest_lt with hr | hlt
    · simp [hr]
    · exact natDegree_add_eq_left_of_natDegree_lt hlt
  have hle := le_degYZ_of_coeff_ne_zero hij_ne
  rw [hij_deg, show (f p0).natDegree = ((A.coeff jA).coeff iA).natDegree +
    ((B.coeff jB).coeff iB).natDegree from hmain_deg] at hle
  omega

lemma degYZ_dvd_le {A B : Polynomial (Polynomial (Polynomial F))} (hdvd : A ∣ B) (hB : B ≠ 0) :
    degYZ A ≤ degYZ B := by
  rcases hdvd with ⟨C, rfl⟩
  rw [degYZ_mul (left_ne_zero_of_mul hB) (right_ne_zero_of_mul hB)]
  exact Nat.le_add_right _ _

/-- `isCharPow F q` means `q = 1` or `q = p ^ f` where `p = char F` is prime.
Unifies separable (`q = 1`) and inseparable (`q = p ^ f`) exponents cleanly. -/
def isCharPow (F : Type*) [Field F] (q : ℕ) : Prop :=
  q = 1 ∨ ∃ p f : ℕ, CharP F p ∧ p.Prime ∧ q = p ^ f

lemma isCharPow.pos {q : ℕ} (hq : isCharPow F q) : 1 ≤ q := by
  rcases hq with rfl | ⟨p, f, _, hp, rfl⟩
  · exact le_rfl
  · exact Nat.one_le_pow f p hp.pos

lemma isCharPow.add_pow_field {q : ℕ} (hq : isCharPow F q) (a b : F) :
    (a + b) ^ q = a ^ q + b ^ q := by
  rcases hq with rfl | ⟨p, f, hchar, hp, rfl⟩
  · simp
  · haveI : Fact p.Prime := ⟨hp⟩
    exact add_pow_char_pow a b p f

lemma isCharPow.add_pow_poly {q : ℕ} (hq : isCharPow F q) (a b : Polynomial F) :
    (a + b) ^ q = a ^ q + b ^ q := by
  rcases hq with rfl | ⟨p, f, hchar, hp, rfl⟩
  · simp
  · haveI : Fact p.Prime := ⟨hp⟩
    exact add_pow_char_pow a b p f

lemma isCharPow.sum_pow_poly {ι : Type*} {q : ℕ} (hq : isCharPow F q)
    (s : Finset ι) (g : ι → Polynomial F) :
    (∑ i ∈ s, g i) ^ q = ∑ i ∈ s, (g i) ^ q := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hq1 : q ≠ 0 := by have := hq.pos; omega
    simp [zero_pow hq1]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, hq.add_pow_poly, ih]

lemma isCharPow.pow_injective {q : ℕ} (hq : isCharPow F q) :
    Function.Injective (fun a : F => a ^ q) := by
  intro a b hab
  dsimp only at hab
  have h1 : a ^ q = (a - b) ^ q + b ^ q := by
    have : a = (a - b) + b := by ring
    conv_lhs => rw [this]
    exact hq.add_pow_field (a - b) b
  have h2 : (a - b) ^ q = 0 := by
    have : (a - b) ^ q + b ^ q = 0 + b ^ q := by rw [← h1, hab, zero_add]
    exact add_right_cancel this
  exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero h2)

lemma isCharPow.poly_pow_eq_sum {q : ℕ} (hq : isCharPow F q) (P : Polynomial F) :
    P ^ q = ∑ t ∈ Finset.range (P.natDegree + 1), C (P.coeff t ^ q) * X ^ (q * t) := by
  conv_lhs => rw [as_sum_range_C_mul_X_pow P]
  rw [hq.sum_pow_poly]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [mul_pow, ← C_pow, ← pow_mul, mul_comm t q]

lemma isCharPow.mul {q1 q2 : ℕ} (h1 : isCharPow F q1) (h2 : isCharPow F q2) :
    isCharPow F (q1 * q2) := by
  rcases h1 with rfl | ⟨p1, f1, hc1, hp1, rfl⟩
  · simpa using h2
  · rcases h2 with rfl | ⟨p2, f2, hc2, hp2, rfl⟩
    · right; exact ⟨p1, f1, hc1, hp1, by simp⟩
    · have hp : p1 = p2 := CharP.eq F hc1 hc2
      subst hp
      right; exact ⟨p1, f1 + f2, hc1, hp1, (pow_add p1 f1 f2).symm⟩

/-- Separable reduction of an irreducible trivariate polynomial `P ∈ F[Z][X][Y]` with
`1 ≤ P.natDegree`: writes `P = R(X, Y^q0, Z)` with `isCharPow F q0`, `Irreducible R`,
`1 ≤ R.natDegree`, and `R.derivative ≠ 0`. -/
lemma exists_separable_reduction (P : Polynomial (Polynomial (Polynomial F)))
    (hPirr : Irreducible P) (hPdeg : 1 ≤ P.natDegree) :
    ∃ (q0 : ℕ) (R : Polynomial (Polynomial (Polynomial F))),
      isCharPow F q0 ∧
      Irreducible R ∧
      1 ≤ R.natDegree ∧
      R.derivative ≠ 0 ∧
      P = R.comp (X ^ q0) ∧
      P.natDegree = q0 * R.natDegree ∧
      (∀ j, R.coeff j = P.coeff (q0 * j)) := by
  induction hn : P.natDegree using Nat.strong_induction_on generalizing P with
  | h n ih =>
    by_cases hderiv : P.derivative ≠ 0
    · refine ⟨1, P, Or.inl rfl, hPirr, hPdeg, hderiv, by simp, by simp [hn], fun j => by simp⟩
    · push Not at hderiv
      -- Since `1 ≤ P.natDegree` and `P.derivative = 0`, `ringChar F` must be a prime `p`.
      set p := ringChar F
      have hPne : P ≠ 0 := hPirr.ne_zero
      have hlc_ne : P.coeff P.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr hPne
      have hchar_zero_false : p ≠ 0 := by
        intro hp0
        haveI : CharP F 0 := by simpa [p, hp0] using ringChar.charP F
        haveI : CharZero F := CharP.charP_to_charZero F
        have hderiv_top : (P.derivative).coeff (P.natDegree - 1) =
            (P.natDegree : Polynomial (Polynomial F)) * P.coeff P.natDegree := by
          rw [coeff_derivative]
          have hsub : P.natDegree - 1 + 1 = P.natDegree := by omega
          rw [hsub, mul_comm]
          congr 1
          exact_mod_cast hsub
        rw [hderiv, coeff_zero] at hderiv_top
        have hnat_ne : (P.natDegree : Polynomial (Polynomial F)) ≠ 0 := by
          have hFne : (P.natDegree : F) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          intro h0
          have h1 : (((P.natDegree : Polynomial (Polynomial F)).coeff 0).coeff 0) = (P.natDegree : F) := by
            simp
          rw [h0, coeff_zero, coeff_zero] at h1
          exact hFne h1.symm
        exact (mul_ne_zero hnat_ne hlc_ne) hderiv_top.symm
      have hp_char : CharP F p := ringChar.charP F
      have hp_prime : p.Prime := (CharP.char_is_prime_or_zero F p).resolve_right hchar_zero_false
      have hp_ge2 : 2 ≤ p := hp_prime.two_le
      -- Every nonzero coefficient index `j` of `P` is divisible by `p`.
      have hp_dvd_idx : ∀ j, P.coeff j ≠ 0 → p ∣ j := by
        intro j hj
        by_cases hj0 : j = 0
        · subst hj0; exact dvd_zero p
        have hd0 : (P.derivative).coeff (j - 1) = 0 := by rw [hderiv, coeff_zero]
        rw [coeff_derivative] at hd0
        have hsub : j - 1 + 1 = j := by omega
        rw [hsub] at hd0
        have hcast_eq : ((j - 1 : ℕ) : Polynomial (Polynomial F)) + 1 =
            (j : Polynomial (Polynomial F)) := by
          rw [← Nat.cast_add_one, hsub]
        rw [hcast_eq] at hd0
        have hcast0 : (j : Polynomial (Polynomial F)) = 0 :=
          (mul_eq_zero.mp hd0).resolve_left hj
        have hcastF0 : (j : F) = 0 := by
          have h1 : (((j : Polynomial (Polynomial F)).coeff 0).coeff 0) = (j : F) := by simp
          rw [hcast0, coeff_zero, coeff_zero] at h1
          exact h1.symm
        exact (CharP.cast_eq_zero_iff F p j).mp hcastF0
      -- Define `P1 = ∑ j ∈ range (P.natDegree / p + 1), C (P.coeff (p * j)) * X ^ j`.
      let P1 : Polynomial (Polynomial (Polynomial F)) :=
        ∑ j ∈ Finset.range (P.natDegree / p + 1), C (P.coeff (p * j)) * X ^ j
      have hP1_coeff : ∀ j, P1.coeff j = P.coeff (p * j) := by
        intro j
        simp only [P1, finset_sum_coeff]
        by_cases hle : j ≤ P.natDegree / p
        · rw [Finset.sum_eq_single j]
          · rw [coeff_C_mul_X_pow, if_pos rfl]
          · intro j' _ hne; rw [coeff_C_mul_X_pow, if_neg hne.symm]
          · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
        · have hgt : P.natDegree < p * j := by
            have h1 : P.natDegree / p + 1 ≤ j := by omega
            have h2 := Nat.lt_mul_div_succ P.natDegree hp_prime.pos
            have h3 : p * (P.natDegree / p + 1) ≤ p * j := Nat.mul_le_mul_left p h1
            omega
          rw [coeff_eq_zero_of_natDegree_lt hgt]
          refine Finset.sum_eq_zero fun j' hj' => ?_
          have hj'_lt : j' < P.natDegree / p + 1 := Finset.mem_range.mp hj'
          rw [coeff_C_mul_X_pow, if_neg (by omega)]
      have hP_comp : P = P1.comp (X ^ p) := by
        apply Polynomial.ext
        intro k
        simp only [P1, sum_comp, mul_comp, C_comp, pow_comp, X_comp, ← pow_mul, finset_sum_coeff]
        by_cases hk : P.coeff k = 0
        · rw [hk]
          symm
          refine Finset.sum_eq_zero fun j _ => ?_
          rw [coeff_C_mul_X_pow]
          split_ifs with heq
          · rw [← heq]; exact hk
          · rfl
        · obtain ⟨j0, hj0⟩ := hp_dvd_idx k hk
          have hj0_le : j0 ≤ P.natDegree / p := by
            have hk_le : k ≤ P.natDegree := le_natDegree_of_ne_zero hk
            have : p * j0 ≤ P.natDegree := by omega
            exact (Nat.le_div_iff_mul_le hp_prime.pos).mpr (by rwa [mul_comm])
          symm
          rw [Finset.sum_eq_single j0]
          · rw [coeff_C_mul_X_pow, if_pos (by rw [hj0, mul_comm])]
            rw [hj0]
          · intro j' _ hne
            rw [coeff_C_mul_X_pow, if_neg]
            intro heq
            have : p * j0 = p * j' := by rw [← hj0, heq, mul_comm]
            exact hne (Nat.eq_of_mul_eq_mul_left hp_prime.pos this).symm
          · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
      have hP1_deg_mul : P.natDegree = p * P1.natDegree := by
        have h1 : (P1.comp (X ^ p)).natDegree = P1.natDegree * (X ^ p : Polynomial (Polynomial (Polynomial F))).natDegree :=
          natDegree_comp
        rw [← hP_comp, natDegree_X_pow, mul_comm] at h1
        exact h1
      have hP1_deg_pos : 1 ≤ P1.natDegree := by
        by_contra h0; push Not at h0
        have : P1.natDegree = 0 := by omega
        rw [this, mul_zero] at hP1_deg_mul; omega
      have hP1_deg_lt : P1.natDegree < n := by
        have : 2 * P1.natDegree ≤ p * P1.natDegree := Nat.mul_le_mul_right _ hp_ge2
        omega
      -- `P1` is irreducible since `P = P1.comp (X ^ p)` is irreducible.
      have hP1_irr : Irreducible P1 := by
        constructor
        · intro hu
          have h0 := natDegree_eq_zero_of_isUnit hu
          omega
        · intro A B hAB
          have hcomp : P = A.comp (X ^ p) * B.comp (X ^ p) := by
            rw [hP_comp, hAB, mul_comp]
          have isUnit_of_comp : ∀ U : Polynomial (Polynomial (Polynomial F)),
              IsUnit (U.comp (X ^ p)) → IsUnit U := by
            intro U hU
            have hdeg0 : (U.comp (X ^ p)).natDegree = 0 := natDegree_eq_zero_of_isUnit hU
            rw [natDegree_comp, natDegree_X_pow] at hdeg0
            have hUdeg0 : U.natDegree = 0 := (mul_eq_zero.mp hdeg0).resolve_right (by omega)
            rw [eq_C_of_natDegree_eq_zero hUdeg0] at hU ⊢
            simpa [C_comp] using hU
          rcases hPirr.isUnit_or_isUnit hcomp with hA | hB
          · exact Or.inl (isUnit_of_comp A hA)
          · exact Or.inr (isUnit_of_comp B hB)
      obtain ⟨q1, R, hq1, hRirr, hRdeg, hRderiv, hP1_eq, hP1_deg_eq, hR_coeff⟩ :=
        ih P1.natDegree hP1_deg_lt P1 hP1_irr hP1_deg_pos rfl
      have hqp : isCharPow F p := Or.inr ⟨p, 1, hp_char, hp_prime, by simp⟩
      refine ⟨p * q1, R, hqp.mul hq1,
        hRirr, hRdeg, hRderiv, ?_, ?_, ?_⟩
      · rw [hP_comp, hP1_eq, comp_assoc, pow_comp, X_comp, ← pow_mul]
      · rw [← hn, hP1_deg_mul, hP1_deg_eq, mul_assoc]
      · intro j
        rw [hR_coeff j, hP1_coeff (q1 * j), mul_assoc]

/-- Nonvanishing and `X`-degree bound of `R.leadingCoeff * R.resultant R.derivative d m'`
for an irreducible separable polynomial `R ∈ F[Z][X][Y]`. -/
lemma resultant_derivative_ne_zero (R : Polynomial (Polynomial (Polynomial F)))
    (hRirr : Irreducible R) (hRdeg : 1 ≤ R.natDegree) (hRderiv : R.derivative ≠ 0) :
    let d := R.natDegree
    let m' := R.derivative.natDegree
    let D_R : Polynomial (Polynomial F) := R.leadingCoeff * R.resultant R.derivative d m'
    D_R ≠ 0 ∧ D_R.natDegree ≤ 2 * d * degX_Y R := by
  classical
  intro d m' D_R
  have hRne : R ≠ 0 := hRirr.ne_zero
  have hlc_ne : R.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hRne
  have hm'_lt : m' < d := natDegree_derivative_lt (by omega)
  -- Step 1: Prove `R.resultant R.derivative d m' ≠ 0` by mapping to `FractionRing (F[Z][X])`.
  have hres_ne : R.resultant R.derivative d m' ≠ 0 := by
    let A := Polynomial (Polynomial F)
    let K := FractionRing A
    let ι : A →+* K := algebraMap A K
    have hι_inj : Function.Injective ι := IsFractionRing.injective A K
    -- `R` is primitive in `A[Y]` since `R` is irreducible with `1 ≤ R.natDegree`.
    have hRprim : R.IsPrimitive := by
      have hfac := R.eq_C_content_mul_primPart
      rcases hRirr.isUnit_or_isUnit hfac with hu | hu
      · rw [Polynomial.isUnit_C] at hu
        rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd]
        intro r hr
        exact isUnit_of_dvd_unit (Polynomial.dvd_content_iff_C_dvd.mpr hr) hu
      · exfalso
        have h1 : R.primPart.natDegree = R.natDegree := R.natDegree_primPart
        have h2 : R.primPart.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
        omega
    have hRK_irr : Irreducible (R.map ι) :=
      (hRprim.irreducible_iff_irreducible_map_fraction_map).mp hRirr
    have hRK_deg : (R.map ι).natDegree = d :=
      Polynomial.natDegree_map_eq_of_injective hι_inj R
    have hR'K_ne : R.derivative.map ι ≠ 0 :=
      fun h0 => hRderiv (Polynomial.map_injective ι hι_inj (by simpa using h0))
    have hR'K_deg : (R.derivative.map ι).natDegree = m' :=
      Polynomial.natDegree_map_eq_of_injective hι_inj R.derivative
    have hcop : IsCoprime (R.map ι) (R.derivative.map ι) := by
      refine hRK_irr.coprime_iff_not_dvd.mpr fun hdvd => ?_
      have hle := Polynomial.natDegree_le_of_dvd hdvd hR'K_ne
      omega
    have hresK_ne : (R.map ι).resultant (R.derivative.map ι) d m' ≠ 0 := by
      rw [← hRK_deg, ← hR'K_deg]
      exact Polynomial.resultant_ne_zero (R.map ι) (R.derivative.map ι) hcop
    intro h0
    apply hresK_ne
    rw [Polynomial.resultant_map_map ι (f := R) (g := R.derivative) (m := d) (n := m'),
      h0, map_zero]
  refine ⟨mul_ne_zero hlc_ne hres_ne, ?_⟩
  -- Step 2: Bound `D_R.natDegree ≤ 2 * d * degX_Y R`.
  have hlc_deg : R.leadingCoeff.natDegree ≤ degX_Y R :=
    le_degX_Y_of_coeff_ne_zero hlc_ne
  have hR'_degX : degX_Y R.derivative ≤ degX_Y R := by
    rw [degX_Y_le_iff]
    intro j hj
    rw [coeff_derivative] at hj ⊢
    have hne : R.coeff (j + 1) ≠ 0 := left_ne_zero_of_mul hj
    have h1 : (R.coeff (j + 1) * ((j : Polynomial (Polynomial F)) + 1)).natDegree ≤
        (R.coeff (j + 1)).natDegree := by
      have hC : ((j : Polynomial (Polynomial F)) + 1) = C ((j : Polynomial F) + 1) := by simp
      rw [hC, mul_comm]
      exact natDegree_C_mul_le _ _
    exact h1.trans (le_degX_Y_of_coeff_ne_zero hne)
  have hres_deg : (R.resultant R.derivative d m').natDegree ≤ (d + m') * degX_Y R := by
    rw [Polynomial.resultant, Matrix.det_apply]
    refine natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
    have hsmul :
        (Equiv.Perm.sign σ • ∏ i : Fin (d + m'), R.sylvester R.derivative d m' (σ i) i).natDegree ≤
          (∏ i : Fin (d + m'), R.sylvester R.derivative d m' (σ i) i).natDegree := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1
      · rw [h1, one_smul]
      · rw [h1, Units.neg_smul, one_smul, natDegree_neg]
    refine hsmul.trans ((natDegree_prod_le _ _).trans ?_)
    have hentry : ∀ i j : Fin (d + m'),
        (R.sylvester R.derivative d m' i j).natDegree ≤ degX_Y R := by
      intro i j
      simp only [Polynomial.sylvester, Matrix.of_apply]
      refine Fin.addCases (fun j1 => ?_) (fun j1 => ?_) j
      · rw [Fin.addCases_left]
        split_ifs
        · by_cases h0 : R.derivative.coeff ((i : ℕ) - (j1 : ℕ)) = 0
          · simp [h0]
          · exact (le_degX_Y_of_coeff_ne_zero h0).trans hR'_degX
        · simp
      · rw [Fin.addCases_right]
        split_ifs
        · by_cases h0 : R.coeff ((i : ℕ) - (j1 : ℕ)) = 0
          · simp [h0]
          · exact le_degX_Y_of_coeff_ne_zero h0
        · simp
    calc ∑ i : Fin (d + m'), (R.sylvester R.derivative d m' (σ i) i).natDegree
        ≤ ∑ _i : Fin (d + m'), degX_Y R := Finset.sum_le_sum fun i _ => hentry (σ i) i
      _ = (d + m') * degX_Y R := by simp
  have htot : D_R.natDegree ≤ degX_Y R + (d + m') * degX_Y R :=
    natDegree_mul_le.trans (Nat.add_le_add hlc_deg hres_deg)
  have hmul_le : degX_Y R + (d + m') * degX_Y R ≤ 2 * d * degX_Y R := by
    calc degX_Y R + (d + m') * degX_Y R
        = (1 + d + m') * degX_Y R := by ring
      _ ≤ (2 * d) * degX_Y R := Nat.mul_le_mul_right _ (by omega)
  exact htot.trans hmul_le

private lemma multiset_prod_ne_zero_of_forall {R : Type*} [CommRing R] [IsDomain R]
    {s : Multiset R} (hs : ∀ a ∈ s, a ≠ 0) : s.prod ≠ 0 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.prod_cons]
    exact mul_ne_zero (hs a (Multiset.mem_cons_self a s))
      (ih fun b hb => hs b (Multiset.mem_cons_of_mem hb))

/-- **BCIKS Steps 3 & 4 (Claims 5.6 and 5.7, unified with Appendix C)**:
Given nonzero `Q ∈ F[Z][X][Y]` vanishing at `Pz z` for all `z ∈ S`, with `degYZ Q < |S|`
and `2 * Q.natDegree * degX_Y Q < |F|`, produces a good starting point `x0 ∈ F`,
a characteristic power `q0`, a separable irreducible factor `R` (with `R(Y^q0) ∣ Q`),
an irreducible factor `H ∣ evalX_Y x0 R`, and a large subset `S_RH ⊆ S`. -/
theorem exists_good_x0_and_factor [Fintype F] [DecidableEq F]
    (Q : Polynomial (Polynomial (Polynomial F))) (hQ_ne : Q ≠ 0)
    (S : Finset F) (Pz : F → Polynomial F)
    (hQ_vanish : ∀ z ∈ S, evalY (Pz z) (evalZ_Y z Q) = 0)
    (hS_degYZ : degYZ Q < S.card)
    (hcard_F : 2 * Q.natDegree * degX_Y Q < Fintype.card F) :
    1 ≤ Q.natDegree ∧
    ∃ (x0 : F) (q0 : ℕ) (R : Polynomial (Polynomial (Polynomial F)))
      (H : Polynomial (Polynomial F)) (S_RH : Finset F),
      isCharPow F q0 ∧
      1 ≤ R.natDegree ∧
      q0 * R.natDegree ≤ Q.natDegree ∧
      (∀ j i, (R.coeff j).coeff i ≠ 0 → ((R.coeff j).coeff i).natDegree + q0 * j ≤ degYZ Q) ∧
      R.derivative.natDegree < R.natDegree ∧
      (evalX_Y x0 R).natDegree = R.natDegree ∧
      (evalX_Y x0 R).resultant (evalX_Y x0 R).derivative R.natDegree R.derivative.natDegree ≠ 0 ∧
      Irreducible H ∧
      1 ≤ H.natDegree ∧
      H ∣ evalX_Y x0 R ∧
      S_RH ⊆ S ∧
      S.card - degYZ Q ≤ Q.natDegree * S_RH.card ∧
      (∀ z ∈ S_RH,
        evalY ((Pz z) ^ q0) (evalZ_Y z R) = 0 ∧
        (evalZ z H).eval ((Pz z).eval x0 ^ q0) = 0) := by
  classical
  -- Step 1: Factor `Q` in the UFD `F[Z][X][Y]` into `C cQ * ∏ P ∈ yFactors`.
  let facs := UniqueFactorizationMonoid.factors Q
  have hfacs_irr : ∀ P ∈ facs, Irreducible P :=
    fun P hP => UniqueFactorizationMonoid.irreducible_of_factor P hP
  have hfacs_assoc : Associated facs.prod Q :=
    UniqueFactorizationMonoid.factors_prod hQ_ne
  rcases hfacs_assoc with ⟨u, hu⟩
  let constFacs := facs.filter fun P => P.natDegree = 0
  let yFacs := facs.filter fun P => 1 ≤ P.natDegree
  have hfacs_split : facs = constFacs + yFacs := by
    have h1 := (Multiset.filter_add_not (fun P : Polynomial (Polynomial (Polynomial F)) =>
      P.natDegree = 0) facs).symm
    convert h1 using 2
    ext P; simp only [yFacs, Multiset.count_filter]
    by_cases h0 : P.natDegree = 0
    · simp [h0]
    · have h1' : 1 ≤ P.natDegree := by omega
      simp [h0, h1']
  have hconst_prod_deg : (constFacs.prod * (u : Polynomial (Polynomial (Polynomial F)))).natDegree = 0 := by
    have hu_deg : ((u : Polynomial (Polynomial (Polynomial F)))).natDegree = 0 :=
      natDegree_eq_zero_of_isUnit u.isUnit
    have hcp_deg : constFacs.prod.natDegree = 0 := by
      have h0 : ∀ s : Multiset (Polynomial (Polynomial (Polynomial F))),
          (∀ P ∈ s, P.natDegree = 0) → s.prod.natDegree = 0 := by
        intro s
        induction s using Multiset.induction_on with
        | empty => intro _; simp
        | cons a s ih =>
          intro h
          rw [Multiset.prod_cons]
          have h1 : a.natDegree = 0 := h a (Multiset.mem_cons_self a s)
          have h2 : s.prod.natDegree = 0 := ih fun P hP => h P (Multiset.mem_cons_of_mem hP)
          exact le_antisymm (natDegree_mul_le.trans (by omega)) (Nat.zero_le _)
      exact h0 constFacs fun P hP => (Multiset.mem_filter.mp hP).2
    exact le_antisymm (natDegree_mul_le.trans (by omega)) (Nat.zero_le _)
  set cQ : Polynomial (Polynomial F) := (constFacs.prod * (u : Polynomial (Polynomial (Polynomial F)))).coeff 0
  have hQ_eq : Q = C cQ * yFacs.prod := by
    have hcQ_eq : C cQ = constFacs.prod * (u : Polynomial (Polynomial (Polynomial F))) :=
      (eq_C_of_natDegree_eq_zero hconst_prod_deg).symm
    rw [← hu, hfacs_split, Multiset.prod_add, hcQ_eq]
    ring
  have hcQ_ne : cQ ≠ 0 := by
    intro h0; apply hQ_ne; rw [hQ_eq, h0, map_zero, zero_mul]
  have hyFacs_prod_ne : yFacs.prod ≠ 0 := by
    intro h0; apply hQ_ne; rw [hQ_eq, h0, mul_zero]
  have hyFacs_ne : ∀ P ∈ yFacs, P ≠ 0 :=
    fun P hP => (hfacs_irr P (Multiset.mem_filter.mp hP).1).ne_zero
  -- Degree sums over `yFacs`.
  have hyFacs_deg_sum : (yFacs.map Polynomial.natDegree).sum = Q.natDegree := by
    have hprod_deg : ∀ s : Multiset (Polynomial (Polynomial (Polynomial F))),
        (∀ P ∈ s, P ≠ 0) → s.prod.natDegree = (s.map Polynomial.natDegree).sum := by
      intro s
      induction s using Multiset.induction_on with
      | empty => intro _; simp
      | cons a s ih =>
        intro h
        have ha : a ≠ 0 := h a (Multiset.mem_cons_self a s)
        have hs : s.prod ≠ 0 :=
          multiset_prod_ne_zero_of_forall fun b hb => h b (Multiset.mem_cons_of_mem hb)
        rw [Multiset.prod_cons, natDegree_mul ha hs, Multiset.map_cons, Multiset.sum_cons,
          ih fun P hP => h P (Multiset.mem_cons_of_mem hP)]
    rw [← hprod_deg yFacs hyFacs_ne, hQ_eq, natDegree_mul (by simpa using hcQ_ne) hyFacs_prod_ne,
      natDegree_C, zero_add]
  have hyFacs_degYZ_sum : degZ cQ + (yFacs.map degYZ).sum = degYZ Q := by
    have hprod_YZ : ∀ s : Multiset (Polynomial (Polynomial (Polynomial F))),
        (∀ P ∈ s, P ≠ 0) → degYZ s.prod = (s.map degYZ).sum := by
      intro s
      induction s using Multiset.induction_on with
      | empty =>
        intro _
        rw [Multiset.prod_zero, Multiset.map_zero, Multiset.sum_zero]
        refine Nat.eq_zero_of_le_zero ((degYZ_le_iff 1 0).mpr fun j i hij => ?_)
        by_cases hj0 : j = 0
        · subst hj0
          rw [coeff_one_zero] at hij ⊢
          by_cases hi0 : i = 0
          · subst hi0; simp
          · rw [coeff_one, if_neg hi0] at hij; exact absurd rfl hij
        · rw [coeff_one, if_neg hj0, coeff_zero] at hij; exact absurd rfl hij
      | cons a s ih =>
        intro h
        have ha : a ≠ 0 := h a (Multiset.mem_cons_self a s)
        have hs : s.prod ≠ 0 :=
          multiset_prod_ne_zero_of_forall fun b hb => h b (Multiset.mem_cons_of_mem hb)
        rw [Multiset.prod_cons, degYZ_mul ha hs, Multiset.map_cons, Multiset.sum_cons,
          ih fun P hP => h P (Multiset.mem_cons_of_mem hP)]
    have hcQ_YZ : degYZ (C cQ) = degZ cQ := by
      refine le_antisymm ?_ ?_
      · rw [degYZ_le_iff]
        intro j i hij
        by_cases hj0 : j = 0
        · subst hj0
          simp only [coeff_C_zero, zero_add] at hij ⊢
          exact (degZ_le_iff cQ (degZ cQ)).mp le_rfl i
        · rw [coeff_C_ne_zero hj0, coeff_zero] at hij; exact absurd rfl hij
      · rw [degZ_le_iff]
        intro i
        by_cases hi : cQ.coeff i = 0
        · simp [hi]
        · have := le_degYZ_of_coeff_ne_zero (Q := C cQ) (j := 0) (i := i) (by simpa using hi)
          simpa using this
    rw [hQ_eq, degYZ_mul (by simpa using hcQ_ne) hyFacs_prod_ne, hcQ_YZ, hprod_YZ yFacs hyFacs_ne]
  -- Deduce `1 ≤ Q.natDegree`: if `yFacs = 0`, then `cQ` vanishes at all `z ∈ S`, contradicting `degZ cQ < |S|`.
  have hQ_deg_pos : 1 ≤ Q.natDegree := by
    by_contra h0; push Not at h0
    have hy0 : yFacs = 0 := by
      rw [Multiset.eq_zero_iff_forall_notMem]
      intro P hP
      have h1 : 1 ≤ P.natDegree := (Multiset.mem_filter.mp hP).2
      have hle : P.natDegree ≤ (yFacs.map Polynomial.natDegree).sum :=
        Multiset.single_le_sum (fun _ _ => Nat.zero_le _) P.natDegree
          (Multiset.mem_map.mpr ⟨P, hP, rfl⟩)
      omega
    have hQc : Q = C cQ := by rw [hQ_eq, hy0, Multiset.prod_zero, mul_one]
    have hvan : ∀ z ∈ S, evalZ z cQ = 0 := by
      intro z hz
      have h1 := hQ_vanish z hz
      rw [hQc, evalZ_Y, coe_mapRingHom, Polynomial.map_C, evalY_C] at h1
      exact h1
    have hcard_le := card_evalZ_eq_zero_le cQ hcQ_ne S
    have hfilt : (S.filter fun z => evalZ z cQ = 0) = S :=
      Finset.filter_true_of_mem fun z hz => hvan z hz
    rw [hfilt] at hcard_le
    omega
  -- Step 2: For each `P ∈ yFacs.toFinset`, pick its separable reduction `(qP P, RP P)`.
  let ySet : Finset (Polynomial (Polynomial (Polynomial F))) := yFacs.toFinset
  have hchoose : ∀ P ∈ ySet, ∃ (q0 : ℕ) (R : Polynomial (Polynomial (Polynomial F))),
      isCharPow F q0 ∧ Irreducible R ∧ 1 ≤ R.natDegree ∧ R.derivative ≠ 0 ∧
      P = R.comp (X ^ q0) ∧ P.natDegree = q0 * R.natDegree ∧ (∀ j, R.coeff j = P.coeff (q0 * j)) := by
    intro P hP
    have hmem := Multiset.mem_toFinset.mp hP
    exact exists_separable_reduction P
      (hfacs_irr P (Multiset.mem_filter.mp hmem).1)
      (Multiset.mem_filter.mp hmem).2
  choose qP RP hqP hRP_irr hRP_deg hRP_deriv hP_comp hP_deg_eq hRP_coeff using hchoose
  -- Step 3 (Claim 5.6): Pick `x0 ∈ F` where `D_P = RP.leadingCoeff * resultant RP RP'` does not vanish for any `P ∈ ySet`.
  let D_all : Polynomial (Polynomial F) :=
    ∏ P ∈ ySet.attach,
      (RP P.1 P.2).leadingCoeff *
        (RP P.1 P.2).resultant (RP P.1 P.2).derivative
          (RP P.1 P.2).natDegree (RP P.1 P.2).derivative.natDegree
  have hD_all_ne : D_all ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun P _ => ?_
    exact (resultant_derivative_ne_zero (RP P.1 P.2) (hRP_irr P.1 P.2)
      (hRP_deg P.1 P.2) (hRP_deriv P.1 P.2)).1
  have hD_all_deg : D_all.natDegree ≤ 2 * Q.natDegree * degX_Y Q := by
    refine (natDegree_prod_le _ _).trans ?_
    have hterm : ∀ P ∈ ySet.attach,
        ((RP P.1 P.2).leadingCoeff *
          (RP P.1 P.2).resultant (RP P.1 P.2).derivative
            (RP P.1 P.2).natDegree (RP P.1 P.2).derivative.natDegree).natDegree ≤
          2 * P.1.natDegree * degX_Y Q := by
      intro P _
      have h1 := (resultant_derivative_ne_zero (RP P.1 P.2) (hRP_irr P.1 P.2)
        (hRP_deg P.1 P.2) (hRP_deriv P.1 P.2)).2
      have hRP_deg_le : (RP P.1 P.2).natDegree ≤ P.1.natDegree := by
        rw [hP_deg_eq P.1 P.2]
        exact Nat.le_mul_of_pos_left _ (hqP P.1 P.2).pos
      have hRP_degX : degX_Y (RP P.1 P.2) ≤ degX_Y P.1 := by
        rw [degX_Y_le_iff]
        intro j hj
        rw [hRP_coeff P.1 P.2 j] at hj ⊢
        exact le_degX_Y_of_coeff_ne_zero hj
      have hP_dvd_Q : P.1 ∣ Q := by
        obtain ⟨T, hT⟩ := Multiset.dvd_prod (Multiset.mem_toFinset.mp P.2)
        exact ⟨C cQ * T, by rw [hQ_eq, hT]; ring⟩
      have hP_degX : degX_Y P.1 ≤ degX_Y Q := degX_Y_dvd_le hP_dvd_Q hQ_ne
      calc _ ≤ 2 * (RP P.1 P.2).natDegree * degX_Y (RP P.1 P.2) := h1
        _ ≤ 2 * P.1.natDegree * degX_Y Q :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 2 hRP_deg_le) (hRP_degX.trans hP_degX)
    calc ∑ P ∈ ySet.attach, _
        ≤ ∑ P ∈ ySet.attach, 2 * P.1.natDegree * degX_Y Q := Finset.sum_le_sum hterm
      _ = 2 * (∑ P ∈ ySet, P.natDegree) * degX_Y Q := by
          rw [Finset.sum_attach ySet (fun P => 2 * P.natDegree * degX_Y Q)]
          rw [← Finset.sum_mul, ← Finset.mul_sum]
      _ ≤ 2 * Q.natDegree * degX_Y Q := by
          refine Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 ?_)
          rw [← hyFacs_deg_sum]
          have hsub : ySet.val ≤ yFacs := Multiset.dedup_le yFacs
          rcases Multiset.le_iff_exists_add.mp (Multiset.map_le_map (f := Polynomial.natDegree) hsub) with ⟨t, ht⟩
          change (ySet.val.map Polynomial.natDegree).sum ≤ (yFacs.map Polynomial.natDegree).sum
          rw [ht, Multiset.sum_add]
          exact Nat.le_add_right _ _
  -- Since `D_all.natDegree < |F|`, there exists `x0 ∈ F` with `evalX x0 D_all ≠ 0`.
  have hexists_x0 : ∃ x0 : F, evalX x0 D_all ≠ 0 := by
    by_contra hall
    push Not at hall
    have hcard := card_evalX_eq_zero_le D_all hD_all_ne Finset.univ
    have hfilt : (Finset.univ.filter fun x : F => evalX x D_all = 0) = Finset.univ := by
      ext x; simp [hall x]
    rw [hfilt, Finset.card_univ] at hcard
    change Fintype.card F ≤ D_all.natDegree at hcard
    omega
  obtain ⟨x0, hx0⟩ := hexists_x0
  have hx0_each : ∀ P (hP : P ∈ ySet),
      evalX x0 (RP P hP).leadingCoeff ≠ 0 ∧
      evalX x0 ((RP P hP).resultant (RP P hP).derivative
        (RP P hP).natDegree (RP P hP).derivative.natDegree) ≠ 0 := by
    intro P hP
    have hmem : (⟨P, hP⟩ : { x // x ∈ ySet }) ∈ ySet.attach := Finset.mem_attach _ _
    have hprod_ne : ∏ p ∈ ySet.attach, evalX x0 ((RP p.1 p.2).leadingCoeff *
        (RP p.1 p.2).resultant (RP p.1 p.2).derivative
          (RP p.1 p.2).natDegree (RP p.1 p.2).derivative.natDegree) ≠ 0 := by
      rwa [← map_prod]
    have h1 := Finset.prod_ne_zero_iff.mp hprod_ne ⟨P, hP⟩ hmem
    rw [map_mul] at h1
    exact ⟨left_ne_zero_of_mul h1, right_ne_zero_of_mul h1⟩
  -- Step 4 (Claim 5.7): Factor each `evalX_Y x0 (RP P hP)` in the UFD `F[Z][Y]`.
  let R0_of : ∀ P ∈ ySet, Polynomial (Polynomial F) := fun P hP => evalX_Y x0 (RP P hP)
  have hR0_deg : ∀ P (hP : P ∈ ySet), (R0_of P hP).natDegree = (RP P hP).natDegree := by
    intro P hP
    have hlc := (hx0_each P hP).1
    refine le_antisymm ?_ ?_
    · refine natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_
      simp only [R0_of, evalX_Y, coe_mapRingHom, coeff_map]
      rw [coeff_eq_zero_of_natDegree_lt hj, map_zero]
    · refine le_natDegree_of_ne_zero ?_
      simp only [R0_of, evalX_Y, coe_mapRingHom, coeff_map]
      exact hlc
  have hR0_ne : ∀ P (hP : P ∈ ySet), R0_of P hP ≠ 0 := by
    intro P hP h0
    have h1 := hR0_deg P hP
    have h2 := hRP_deg P hP
    rw [h0, natDegree_zero] at h1
    omega
  have hR0_res : ∀ P (hP : P ∈ ySet),
      (R0_of P hP).resultant (R0_of P hP).derivative
        (RP P hP).natDegree (RP P hP).derivative.natDegree ≠ 0 := by
    intro P hP
    have h1 := (hx0_each P hP).2
    have hmap_deriv : (R0_of P hP).derivative = evalX_Y x0 (RP P hP).derivative := by
      simp only [R0_of, evalX_Y, coe_mapRingHom, Polynomial.derivative_map]
    rw [hmap_deriv]
    have hmap_res := Polynomial.resultant_map_map (evalX x0)
      (f := RP P hP) (g := (RP P hP).derivative)
      (m := (RP P hP).natDegree) (n := (RP P hP).derivative.natDegree)
    exact hmap_res ▸ h1
  -- For each `P ∈ ySet`, decompose `R0_of P hP = C (c0 P) * (yFacs0 P).prod` in `F[Z][Y]`.
  have hR0_fac : ∀ P (hP : P ∈ ySet),
      ∃ (c0 : Polynomial F) (hs : Finset (Polynomial (Polynomial F))),
        c0 ≠ 0 ∧
        (∀ H ∈ hs, Irreducible H ∧ 1 ≤ H.natDegree ∧ H ∣ R0_of P hP) ∧
        hs.card ≤ (RP P hP).natDegree ∧
        c0.natDegree ≤ degYZ P ∧
        (∀ z y : F, c0.eval z ≠ 0 → (evalZ z (R0_of P hP)).eval y = 0 →
          ∃ H ∈ hs, (evalZ z H).eval y = 0) := by
    intro P hP
    set f0 := UniqueFactorizationMonoid.factors (R0_of P hP)
    rcases UniqueFactorizationMonoid.factors_prod (hR0_ne P hP) with ⟨u0, hu0⟩
    let cf0 := f0.filter fun H => H.natDegree = 0
    let yf0 := f0.filter fun H => 1 ≤ H.natDegree
    have hf0_split : f0 = cf0 + yf0 := by
      have h1 := (Multiset.filter_add_not (fun H : Polynomial (Polynomial F) =>
        H.natDegree = 0) f0).symm
      convert h1 using 2
      ext H; simp only [yf0, Multiset.count_filter]
      by_cases h0 : H.natDegree = 0
      · simp [h0]
      · have h1' : 1 ≤ H.natDegree := by omega
        simp [h0, h1']
    have hcf0_deg : (cf0.prod * (u0 : Polynomial (Polynomial F))).natDegree = 0 := by
      have hu_deg : ((u0 : Polynomial (Polynomial F))).natDegree = 0 :=
        natDegree_eq_zero_of_isUnit u0.isUnit
      have hcp_deg : cf0.prod.natDegree = 0 := by
        have h0 : ∀ s : Multiset (Polynomial (Polynomial F)),
            (∀ H ∈ s, H.natDegree = 0) → s.prod.natDegree = 0 := by
          intro s
          induction s using Multiset.induction_on with
          | empty => intro _; simp
          | cons a s ih =>
            intro h
            rw [Multiset.prod_cons]
            have h1 := h a (Multiset.mem_cons_self a s)
            have h2 := ih fun H hH => h H (Multiset.mem_cons_of_mem hH)
            exact le_antisymm (natDegree_mul_le.trans (by omega)) (Nat.zero_le _)
        exact h0 cf0 fun H hH => (Multiset.mem_filter.mp hH).2
      exact le_antisymm (natDegree_mul_le.trans (by omega)) (Nat.zero_le _)
    set c0 : Polynomial F := (cf0.prod * (u0 : Polynomial (Polynomial F))).coeff 0
    have hR0_eq : R0_of P hP = C c0 * yf0.prod := by
      have hc0_eq : C c0 = cf0.prod * (u0 : Polynomial (Polynomial F)) :=
        (eq_C_of_natDegree_eq_zero hcf0_deg).symm
      rw [← hu0]
      change f0.prod * (u0 : Polynomial (Polynomial F)) = C c0 * yf0.prod
      rw [hf0_split, Multiset.prod_add, hc0_eq]; ring
    have hc0_ne : c0 ≠ 0 := by
      intro h0; apply hR0_ne P hP; rw [hR0_eq, h0, map_zero, zero_mul]
    have hyf0_prod_ne : yf0.prod ≠ 0 := by
      intro h0; apply hR0_ne P hP; rw [hR0_eq, h0, mul_zero]
    have hcard_le : yf0.toFinset.card ≤ (RP P hP).natDegree := by
      have hsum_deg : ∀ s : Multiset (Polynomial (Polynomial F)),
          (∀ H ∈ s, 1 ≤ H.natDegree) → s.card ≤ s.prod.natDegree := by
        intro s
        induction s using Multiset.induction_on with
        | empty => intro _; simp
        | cons a s ih =>
          intro h
          have ha1 := h a (Multiset.mem_cons_self a s)
          have ha0 : a ≠ 0 := by intro h0; rw [h0, natDegree_zero] at ha1; omega
          have hs0 : s.prod ≠ 0 := by
            intro h0
            have hm : (0 : Polynomial (Polynomial F)) ∈ s := Multiset.prod_eq_zero_iff.mp h0
            have := h 0 (Multiset.mem_cons_of_mem hm)
            simp at this
          rw [Multiset.card_cons, Multiset.prod_cons, natDegree_mul ha0 hs0]
          have := ih fun H hH => h H (Multiset.mem_cons_of_mem hH)
          omega
      have h1 : yf0.toFinset.card ≤ yf0.card := Multiset.toFinset_card_le yf0
      have h2 := hsum_deg yf0 fun H hH => (Multiset.mem_filter.mp hH).2
      have h3 : yf0.prod.natDegree = (R0_of P hP).natDegree := by
        rw [hR0_eq, natDegree_mul (by simpa using hc0_ne) hyf0_prod_ne, natDegree_C, zero_add]
      rw [hR0_deg P hP] at h3
      omega
    have hc0_deg : c0.natDegree ≤ degYZ P := by
      have hc0_dvd : C c0 ∣ R0_of P hP := ⟨yf0.prod, hR0_eq⟩
      have h1 : wdeg (qP P hP) (C c0) ≤ wdeg (qP P hP) (R0_of P hP) :=
        wdeg_dvd_le (qP P hP) hc0_dvd (hR0_ne P hP)
      rw [wdeg_C] at h1
      refine h1.trans ?_
      rw [wdeg_le_iff]
      intro j hj
      simp only [R0_of, evalX_Y, coe_mapRingHom, coeff_map] at hj ⊢
      have hdeg_evalX : (evalX x0 ((RP P hP).coeff j)).natDegree ≤ degZ ((RP P hP).coeff j) := by
        rw [evalX, coe_eval₂RingHom, eval₂_eq_sum]
        refine natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
        have h1' : (((RP P hP).coeff j).coeff i * (C x0) ^ i).natDegree ≤
            (((RP P hP).coeff j).coeff i).natDegree := by
          rw [← C_pow, mul_comm]; exact natDegree_C_mul_le _ _
        exact h1'.trans ((degZ_le_iff ((RP P hP).coeff j) (degZ ((RP P hP).coeff j))).mp le_rfl i)
      have hRP_j_ne : (RP P hP).coeff j ≠ 0 := fun h0 => hj (by rw [h0, map_zero])
      have hdegZ_le : degZ ((RP P hP).coeff j) + qP P hP * j ≤ degYZ P := by
        obtain ⟨i1, hi1⟩ := support_nonempty.mpr hRP_j_ne
        have h1' : ∀ i, ((RP P hP).coeff j).coeff i ≠ 0 →
            (((RP P hP).coeff j).coeff i).natDegree + qP P hP * j ≤ degYZ P := by
          intro i hi
          rw [hRP_coeff P hP j] at hi ⊢
          exact le_degYZ_of_coeff_ne_zero hi
        have hqle : qP P hP * j ≤ degYZ P := by
          have := h1' i1 (mem_support_iff.mp hi1); omega
        have hsup_le : degZ ((RP P hP).coeff j) ≤ degYZ P - qP P hP * j := by
          rw [degZ_le_iff]
          intro i
          by_cases hi : ((RP P hP).coeff j).coeff i = 0
          · simp [hi]
          · have := h1' i hi; omega
        omega
      omega
    refine ⟨c0, yf0.toFinset, hc0_ne, ?_, hcard_le, hc0_deg, ?_⟩
    · intro H hH
      have hmem := Multiset.mem_toFinset.mp hH
      refine ⟨UniqueFactorizationMonoid.irreducible_of_factor H (Multiset.mem_filter.mp hmem).1,
        (Multiset.mem_filter.mp hmem).2, ?_⟩
      obtain ⟨T, hT⟩ := Multiset.dvd_prod hmem
      exact ⟨C c0 * T, by rw [hR0_eq, hT]; ring⟩
    · intro z y hc0z hR0z
      rw [hR0_eq, map_mul, evalZ_C, eval_mul, eval_C] at hR0z
      have hprod0 : (evalZ z yf0.prod).eval y = 0 := (mul_eq_zero.mp hR0z).resolve_left hc0z
      rw [map_multiset_prod, eval_multiset_prod] at hprod0
      rcases Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp hprod0) with ⟨H1, hH1, hH10⟩
      rcases Multiset.mem_map.mp hH1 with ⟨H, hH, rfl⟩
      exact ⟨H, Multiset.mem_toFinset.mpr hH, hH10⟩
  choose c0_of hs_of hc0_ne hhs_prop hhs_card hc0_deg hhs_cover using hR0_fac
  -- Step 5: Remove bad `z ∈ S` where `evalZ z cQ = 0` or `∃ P ∈ ySet, (c0_of P).eval z = 0`.
  let badZ : Finset F :=
    (Finset.univ.filter fun z => evalZ z cQ = 0) ∪
      ySet.attach.biUnion fun P => Finset.univ.filter fun z => (c0_of P.1 P.2).eval z = 0
  have hbadZ_card : badZ.card ≤ degYZ Q := by
    have h1 : (Finset.univ.filter fun z => evalZ z cQ = 0).card ≤ degZ cQ :=
      card_evalZ_eq_zero_le cQ hcQ_ne Finset.univ
    have h2 : (ySet.attach.biUnion fun P =>
        Finset.univ.filter fun z => (c0_of P.1 P.2).eval z = 0).card ≤ (yFacs.map degYZ).sum := by
      refine (Finset.card_biUnion_le).trans ?_
      have hterm : ∀ P ∈ ySet.attach,
          (Finset.univ.filter fun z => (c0_of P.1 P.2).eval z = 0).card ≤ degYZ P.1 := by
        intro P _
        have hsub : (Finset.univ.filter fun z => (c0_of P.1 P.2).eval z = 0).val ⊆
            (c0_of P.1 P.2).roots := by
          intro z hz
          rw [mem_roots (hc0_ne P.1 P.2)]
          exact (Finset.mem_filter.mp hz).2
        have hc : (Finset.univ.filter fun z => (c0_of P.1 P.2).eval z = 0).card ≤
            (c0_of P.1 P.2).natDegree := by
          calc _ ≤ (c0_of P.1 P.2).roots.card :=
                Multiset.card_le_card (Finset.val_le_iff_val_subset.mpr hsub)
            _ ≤ (c0_of P.1 P.2).natDegree := card_roots' _
        exact hc.trans (hc0_deg P.1 P.2)
      calc _ ≤ ∑ P ∈ ySet.attach, degYZ P.1 := Finset.sum_le_sum hterm
        _ = ∑ P ∈ ySet, degYZ P := Finset.sum_attach ySet degYZ
        _ ≤ (yFacs.map degYZ).sum := by
            have hsub : ySet.val ≤ yFacs := Multiset.dedup_le yFacs
            rcases Multiset.le_iff_exists_add.mp (Multiset.map_le_map (f := degYZ) hsub) with ⟨t, ht⟩
            change (ySet.val.map degYZ).sum ≤ (yFacs.map degYZ).sum
            rw [ht, Multiset.sum_add]
            exact Nat.le_add_right _ _
    exact (Finset.card_union_le _ _).trans (by omega)
  set S_good := S \ badZ
  have hS_good_card : S.card - degYZ Q ≤ S_good.card := by
    have hsplit_S := Finset.card_sdiff_add_card_inter S badZ
    have hle : (S ∩ badZ).card ≤ badZ.card := Finset.card_le_card Finset.inter_subset_right
    have hsg : S_good.card = (S \ badZ).card := rfl
    omega
  -- Every `z ∈ S_good` belongs to some pair `(P, H)` with `P ∈ ySet, H ∈ hs_of P`.
  let pairs : Finset (Σ P : { x // x ∈ ySet }, Polynomial (Polynomial F)) :=
    ySet.attach.sigma fun P => hs_of P.1 P.2
  have hpairs_card : pairs.card ≤ Q.natDegree := by
    rw [Finset.card_sigma]
    calc ∑ P ∈ ySet.attach, (hs_of P.1 P.2).card
        ≤ ∑ P ∈ ySet.attach, P.1.natDegree := by
          refine Finset.sum_le_sum fun P _ => ?_
          exact (hhs_card P.1 P.2).trans (by
            rw [hP_deg_eq P.1 P.2]; exact Nat.le_mul_of_pos_left _ (hqP P.1 P.2).pos)
      _ = ∑ P ∈ ySet, P.natDegree := Finset.sum_attach ySet Polynomial.natDegree
      _ ≤ Q.natDegree := by
          rw [← hyFacs_deg_sum]
          have hsub : ySet.val ≤ yFacs := Multiset.dedup_le yFacs
          rcases Multiset.le_iff_exists_add.mp (Multiset.map_le_map (f := Polynomial.natDegree) hsub) with ⟨t, ht⟩
          change (ySet.val.map Polynomial.natDegree).sum ≤ (yFacs.map Polynomial.natDegree).sum
          rw [ht, Multiset.sum_add]
          exact Nat.le_add_right _ _
  let S_of : (Σ P : { x // x ∈ ySet }, Polynomial (Polynomial F)) → Finset F := fun ph =>
    S_good.filter fun z =>
      evalY ((Pz z) ^ qP ph.1.1 ph.1.2) (evalZ_Y z (RP ph.1.1 ph.1.2)) = 0 ∧
      (evalZ z ph.2).eval ((Pz z).eval x0 ^ qP ph.1.1 ph.1.2) = 0
  have hcover : S_good ⊆ pairs.biUnion S_of := by
    intro z hz
    have hzS : z ∈ S := (Finset.mem_sdiff.mp hz).1
    have hz_notbad : z ∉ badZ := (Finset.mem_sdiff.mp hz).2
    have hcQz : evalZ z cQ ≠ 0 := by
      intro h0
      exact hz_notbad (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ z, h0⟩))
    have hQz := hQ_vanish z hzS
    rw [hQ_eq, map_mul, evalZ_Y, coe_mapRingHom, Polynomial.map_C, map_mul, evalY_C] at hQz
    have hprod0 : evalY (Pz z) (evalZ_Y z yFacs.prod) = 0 :=
      (mul_eq_zero.mp hQz).resolve_left hcQz
    rw [map_multiset_prod, map_multiset_prod] at hprod0
    rcases Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp hprod0) with ⟨P1, hP1, hv0⟩
    rcases Multiset.mem_map.mp hP1 with ⟨P, hP_mem, rfl⟩
    have hP_ySet : P ∈ ySet := Multiset.mem_toFinset.mpr hP_mem
    -- Rewrite `evalY (Pz z) (evalZ_Y z P)` via `P = (RP P).comp (X ^ qP P)`.
    have hRPz : evalY ((Pz z) ^ qP P hP_ySet) (evalZ_Y z (RP P hP_ySet)) = 0 := by
      have hcomp := congrArg (fun T => evalY (Pz z) (evalZ_Y z T)) (hP_comp P hP_ySet)
      dsimp only at hcomp
      rw [hv0] at hcomp
      have h1 : evalZ_Y z ((RP P hP_ySet).comp (X ^ qP P hP_ySet)) =
          (evalZ_Y z (RP P hP_ySet)).comp (X ^ qP P hP_ySet) := by
        simp only [evalZ_Y, coe_mapRingHom, Polynomial.map_comp, Polynomial.map_pow, Polynomial.map_X]
      rw [h1] at hcomp
      -- `evalY f (G.comp (X ^ q)) = evalY (f ^ q) G`.
      have h2 : evalY (Pz z) ((evalZ_Y z (RP P hP_ySet)).comp (X ^ qP P hP_ySet)) =
          evalY ((Pz z) ^ qP P hP_ySet) (evalZ_Y z (RP P hP_ySet)) := by
        induction evalZ_Y z (RP P hP_ySet) using Polynomial.induction_on' with
        | add A B hA hB => simp [add_comp, map_add, hA, hB]
        | monomial n a =>
          rw [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, pow_comp, X_comp,
            map_mul, map_pow, map_pow, evalY_C, evalY_X, map_mul, map_pow, evalY_C, evalY_X]
      rw [h2] at hcomp
      exact hcomp.symm
    -- Evaluate `hRPz` at `x0` to get `(evalZ z (R0_of P)).eval ((Pz z).eval x0 ^ qP P) = 0`.
    have hR0z : (evalZ z (R0_of P hP_ySet)).eval ((Pz z).eval x0 ^ qP P hP_ySet) = 0 := by
      have hx0_eval := congrArg (Polynomial.eval x0) hRPz
      rw [eval_zero] at hx0_eval
      -- Show `(evalY f (evalZ_Y z G)).eval x0 = (evalZ z (evalX_Y x0 G)).eval (f.eval x0)`.
      have hcomm : ∀ (G : Polynomial (Polynomial (Polynomial F))) (f : Polynomial F),
          (evalY f (evalZ_Y z G)).eval x0 = (evalZ z (evalX_Y x0 G)).eval (f.eval x0) := by
        intro G f
        induction G using Polynomial.induction_on' with
        | add A B hA hB => simp [map_add, eval_add, hA, hB]
        | monomial n a =>
          rw [← C_mul_X_pow_eq_monomial]
          simp only [evalZ_Y, evalX_Y, coe_mapRingHom, Polynomial.map_C,
            Polynomial.map_X, map_mul, map_pow, evalY_C, evalY_X,
            eval_mul, eval_pow, evalZ_C, evalZ_X, eval_C, eval_X]
          congr 1
          induction a using Polynomial.induction_on' with
          | add p q hp hq => simp [map_add, eval_add, hp, hq]
          | monomial m c =>
            rw [← C_mul_X_pow_eq_monomial]
            simp [evalZ, evalX, eval_mul, eval_pow]
      rw [hcomm (RP P hP_ySet) ((Pz z) ^ qP P hP_ySet), eval_pow] at hx0_eval
      exact hx0_eval
    have hc0z : (c0_of P hP_ySet).eval z ≠ 0 := by
      intro h0
      apply hz_notbad
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨⟨P, hP_ySet⟩, Finset.mem_attach _ _, Finset.mem_filter.mpr ⟨Finset.mem_univ z, h0⟩⟩)
    obtain ⟨H, hH_mem, hHz⟩ := hhs_cover P hP_ySet z ((Pz z).eval x0 ^ qP P hP_ySet) hc0z hR0z
    refine Finset.mem_biUnion.mpr ⟨⟨⟨P, hP_ySet⟩, H⟩, Finset.mem_sigma.mpr ⟨Finset.mem_attach _ _, hH_mem⟩, ?_⟩
    exact Finset.mem_filter.mpr ⟨hz, hRPz, hHz⟩
  -- Pigeonhole over `pairs`: find `ph ∈ pairs` maximizing `(S_of ph).card`.
  have hpairs_ne : pairs.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have h0 : S_good.card = 0 := by
      have hsub := Finset.card_le_card hcover
      rw [hempty, Finset.biUnion_empty, Finset.card_empty] at hsub
      omega
    omega
  obtain ⟨ph, hph_mem, hph_max⟩ := Finset.exists_max_image pairs (fun p => (S_of p).card) hpairs_ne
  have hpigeon : S_good.card ≤ Q.natDegree * (S_of ph).card := by
    calc S_good.card
        ≤ (pairs.biUnion S_of).card := Finset.card_le_card hcover
      _ ≤ ∑ p ∈ pairs, (S_of p).card := Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ pairs, (S_of ph).card := Finset.sum_le_sum fun p hp => hph_max p hp
      _ = pairs.card * (S_of ph).card := by simp
      _ ≤ Q.natDegree * (S_of ph).card := Nat.mul_le_mul_right _ hpairs_card
  -- Package outputs for `ph = ⟨⟨P, hP⟩, H⟩`.
  rcases ph with ⟨⟨P, hP⟩, H⟩
  have hH_mem : H ∈ hs_of P hP := (Finset.mem_sigma.mp hph_mem).2
  obtain ⟨hH_irr, hH_deg, hH_dvd⟩ := hhs_prop P hP H hH_mem
  have hP_dvd_Q : P ∣ Q := by
    obtain ⟨T, hT⟩ := Multiset.dvd_prod (Multiset.mem_toFinset.mp hP)
    exact ⟨C cQ * T, by rw [hQ_eq, hT]; ring⟩
  have hP_deg_le_Q : P.natDegree ≤ Q.natDegree := Polynomial.natDegree_le_of_dvd hP_dvd_Q hQ_ne
  have hP_YZ_le_Q : degYZ P ≤ degYZ Q := degYZ_dvd_le hP_dvd_Q hQ_ne
  refine ⟨hQ_deg_pos, x0, qP P hP, RP P hP, H, S_of ⟨⟨P, hP⟩, H⟩,
    hqP P hP, hRP_deg P hP, ?_, ?_, ?_, hR0_deg P hP, hR0_res P hP,
    hH_irr, hH_deg, hH_dvd, ?_, hS_good_card.trans hpigeon, ?_⟩
  · rw [← hP_deg_eq P hP]; exact hP_deg_le_Q
  · intro j i hij
    rw [hRP_coeff P hP j] at hij ⊢
    exact (le_degYZ_of_coeff_ne_zero hij).trans hP_YZ_le_Q
  · exact natDegree_derivative_lt (by have := hRP_deg P hP; omega)
  · exact (Finset.filter_subset _ _).trans Finset.sdiff_subset
  · intro z hz
    exact (Finset.mem_filter.mp hz).2

end TrivariateFactorization

section LiftToLinearWord

variable {F : Type*} [Field F]

/-- Shift the middle variable `X` by `x0` in `F[Z][X][Y]`, leaving `Z` and `Y` fixed:
`(shiftX_Y x0 R)(X, Y, Z) = R(X + x0, Y, Z)`. -/
noncomputable def shiftX_Y (x0 : F) :
    Polynomial (Polynomial (Polynomial F)) →+* Polynomial (Polynomial (Polynomial F)) :=
  Polynomial.mapRingHom (Polynomial.eval₂RingHom Polynomial.C (X + C (C x0)))

private lemma eval2_shiftX_inv (x0 : F) :
    (Polynomial.eval₂RingHom Polynomial.C (X + C (C (-x0)))).comp
      (Polynomial.eval₂RingHom Polynomial.C (X + C (C x0))) =
      RingHom.id (Polynomial (Polynomial F)) := by
  apply Polynomial.ringHom_ext'
  · exact RingHom.ext fun p => by simp
  · simp [add_assoc]

lemma shiftX_Y_natDegree (x0 : F) (R : Polynomial (Polynomial (Polynomial F))) :
    (shiftX_Y x0 R).natDegree = R.natDegree := by
  have hinj : Function.Injective (Polynomial.eval₂RingHom Polynomial.C (X + C (C x0)) :
      Polynomial (Polynomial F) →+* Polynomial (Polynomial F)) := by
    intro a b hab
    have h1 := congrArg (Polynomial.eval₂RingHom Polynomial.C (X + C (C (-x0)))) hab
    have hcomp := eval2_shiftX_inv x0
    have ha : (Polynomial.eval₂RingHom Polynomial.C (X + C (C (-x0))))
        ((Polynomial.eval₂RingHom Polynomial.C (X + C (C x0))) a) = a :=
      RingHom.congr_fun hcomp a
    have hb : (Polynomial.eval₂RingHom Polynomial.C (X + C (C (-x0))))
        ((Polynomial.eval₂RingHom Polynomial.C (X + C (C x0))) b) = b :=
      RingHom.congr_fun hcomp b
    rwa [ha, hb] at h1
  exact Polynomial.natDegree_map_eq_of_injective hinj R

lemma evalX_Y_zero_shiftX_Y (x0 : F) (R : Polynomial (Polynomial (Polynomial F))) :
    evalX_Y 0 (shiftX_Y x0 R) = evalX_Y x0 R := by
  have hinner : (evalX 0).comp (Polynomial.eval₂RingHom Polynomial.C (X + C (C x0))) = evalX x0 := by
    apply Polynomial.ringHom_ext'
    · exact RingHom.ext fun p => by simp [evalX]
    · simp [evalX]
  change (Polynomial.mapRingHom (evalX 0)).comp
      (Polynomial.mapRingHom (Polynomial.eval₂RingHom Polynomial.C (X + C (C x0)))) R =
    Polynomial.mapRingHom (evalX x0) R
  rw [Polynomial.mapRingHom_comp, hinner]

lemma shiftX_Y_degZ_bound (x0 : F) (R : Polynomial (Polynomial (Polynomial F)))
    {q0 D : ℕ}
    (hR : ∀ j i, (R.coeff j).coeff i ≠ 0 → ((R.coeff j).coeff i).natDegree + q0 * j ≤ D) :
    ∀ j i, ((shiftX_Y x0 R).coeff j).coeff i ≠ 0 →
      (((shiftX_Y x0 R).coeff j).coeff i).natDegree + q0 * j ≤ D := by
  intro j i hij
  simp only [shiftX_Y, coe_mapRingHom, coeff_map] at hij ⊢
  have hRj_ne : R.coeff j ≠ 0 := fun h0 => hij (by rw [h0, map_zero, coeff_zero])
  obtain ⟨i1, hi1⟩ := support_nonempty.mpr hRj_ne
  have hqj_le : q0 * j ≤ D := by
    have := hR j i1 (mem_support_iff.mp hi1); omega
  have hdegZ_Rj : degZ (R.coeff j) ≤ D - q0 * j := by
    rw [degZ_le_iff]
    intro r
    by_cases hr : (R.coeff j).coeff r = 0
    · simp [hr]
    · have := hR j r hr; omega
  -- Shifting `X ↦ X + C (C x0)` does not increase `degZ`.
  have hshift_degZ : ∀ (p : Polynomial (Polynomial F)),
      degZ (Polynomial.eval₂RingHom Polynomial.C (X + C (C x0)) p) ≤ degZ p := by
    intro p
    rw [degZ_le_iff]
    intro r
    have hexp : Polynomial.eval₂RingHom Polynomial.C (X + C (C x0)) p =
        ∑ m ∈ p.support, C (p.coeff m) * (X + C (C x0)) ^ m := by
      simp only [coe_eval₂RingHom, eval₂_eq_sum, Polynomial.sum]
    rw [hexp, finset_sum_coeff]
    refine natDegree_sum_le_of_forall_le _ _ fun m _ => ?_
    rw [coeff_C_mul]
    have hpow_const : ∀ s n : ℕ, ∃ c : F, ((X + C (C x0) : Polynomial (Polynomial F)) ^ s).coeff n = C c := by
      intro s
      induction s with
      | zero =>
        intro n
        by_cases hn : n = 0
        · subst hn; exact ⟨1, by simp⟩
        · exact ⟨0, by simp [coeff_one, hn]⟩
      | succ s ih =>
        intro n
        rw [pow_succ, mul_add, coeff_add, coeff_mul_C]
        obtain ⟨c2, hc2⟩ := ih n
        cases n with
        | zero =>
          exact ⟨c2 * x0, by rw [Polynomial.coeff_mul_X_zero, zero_add, hc2, ← C_mul]⟩
        | succ n =>
          obtain ⟨c1, hc1⟩ := ih n
          exact ⟨c1 + c2 * x0, by rw [coeff_mul_X, hc1, hc2, ← C_mul, ← C_add]⟩
    obtain ⟨c, hc⟩ := hpow_const m r
    rw [hc, mul_comm]
    exact (natDegree_C_mul_le c _).trans ((degZ_le_iff p (degZ p)).mp le_rfl m)
  have hle := (degZ_le_iff _ _).mp ((hshift_degZ (R.coeff j)).trans hdegZ_Rj) i
  omega

lemma evalY_evalZ_Y_shiftX_Y (x0 z : F) (P : Polynomial F)
    (R : Polynomial (Polynomial (Polynomial F))) :
    evalY (P.comp (X + C x0)) (evalZ_Y z (shiftX_Y x0 R)) =
      (evalY P (evalZ_Y z R)).comp (X + C x0) := by
  induction R using Polynomial.induction_on' with
  | add A B hA hB => simp [map_add, add_comp, hA, hB]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial]
    simp only [shiftX_Y, evalZ_Y, coe_mapRingHom, Polynomial.map_C,
      Polynomial.map_X, map_mul, map_pow, evalY_C, evalY_X, mul_comp, pow_comp]
    congr 1
    induction a using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [map_add, map_add, map_add, add_comp, hp, hq]
    | monomial m c =>
      rw [← C_mul_X_pow_eq_monomial]
      simp [evalZ, mul_comp, C_comp, pow_comp, X_comp]

/-- **BCIKS Claim 5.11**: Double counting guarantees at least `k` domain points `x ∈ L`
with `> B` agreeing challenges `z ∈ S'`. -/
lemma double_count_good_points [DecidableEq F]
    (L S' : Finset F) (u0 u1 : F → F) (Pz : F → Polynomial F)
    (k B : ℕ) (δ : ℝ)
    (hkL : k < L.card)
    (hagree : ∀ z ∈ S',
      ((L.filter fun x => lineWord u0 u1 z x = (Pz z).eval x).card : ℝ) ≥
        (1 - δ) * (L.card : ℝ))
    (hBS' : B < S'.card)
    (hbound : ((L.card - k : ℕ) : ℝ) * (B : ℝ) <
      ((1 - δ) * (L.card : ℝ) - (k : ℝ)) * (S'.card : ℝ)) :
    k ≤ (L.filter fun x =>
      B < (S'.filter fun z => lineWord u0 u1 z x = (Pz z).eval x).card).card := by
  by_contra hlt
  push Not at hlt
  set Lgood := L.filter fun x =>
    B < (S'.filter fun z => lineWord u0 u1 z x = (Pz z).eval x).card
  -- Double-count pairs `(x, z) ∈ L × S'` where `lineWord u0 u1 z x = (Pz z).eval x`.
  have hdouble :
      (∑ z ∈ S', (L.filter fun x => lineWord u0 u1 z x = (Pz z).eval x).card) =
        ∑ x ∈ L, (S'.filter fun z => lineWord u0 u1 z x = (Pz z).eval x).card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
  have hLHS : (1 - δ) * (L.card : ℝ) * (S'.card : ℝ) ≤
      ((∑ z ∈ S', (L.filter fun x => lineWord u0 u1 z x = (Pz z).eval x).card : ℕ) : ℝ) := by
    rw [Nat.cast_sum]
    calc (1 - δ) * (L.card : ℝ) * (S'.card : ℝ)
        = ∑ _z ∈ S', (1 - δ) * (L.card : ℝ) := by simp [mul_comm]
      _ ≤ ∑ z ∈ S', ((L.filter fun x => lineWord u0 u1 z x = (Pz z).eval x).card : ℝ) :=
          Finset.sum_le_sum fun z hz => hagree z hz
  have hRHS_nat :
      (∑ x ∈ L, (S'.filter fun z => lineWord u0 u1 z x = (Pz z).eval x).card) ≤
        Lgood.card * S'.card + (L.card - Lgood.card) * B := by
    have hsplit := Finset.sum_filter_add_sum_filter_not L
      (fun x => B < (S'.filter fun z => lineWord u0 u1 z x = (Pz z).eval x).card)
      (fun x => (S'.filter fun z => lineWord u0 u1 z x = (Pz z).eval x).card)
    rw [← hsplit]
    have h1 : (∑ x ∈ Lgood, (S'.filter fun z => lineWord u0 u1 z x = (Pz z).eval x).card) ≤
        Lgood.card * S'.card := by
      calc _ ≤ ∑ _x ∈ Lgood, S'.card :=
            Finset.sum_le_sum fun x _ => Finset.card_le_card (Finset.filter_subset _ _)
        _ = Lgood.card * S'.card := by simp
    have h2 : (∑ x ∈ L.filter (fun x => ¬B < (S'.filter fun z => lineWord u0 u1 z x = (Pz z).eval x).card),
          (S'.filter fun z => lineWord u0 u1 z x = (Pz z).eval x).card) ≤
        (L.card - Lgood.card) * B := by
      have hcompl : (L.filter (fun x => ¬B < (S'.filter fun z => lineWord u0 u1 z x = (Pz z).eval x).card)).card =
          L.card - Lgood.card := by
        have htot := Finset.card_filter_add_card_filter_not (s := L)
          (p := fun x => B < (S'.filter fun z => lineWord u0 u1 z x = (Pz z).eval x).card)
        change Lgood.card + _ = L.card at htot
        omega
      calc _ ≤ ∑ _x ∈ L.filter (fun x => ¬B < (S'.filter fun z => lineWord u0 u1 z x = (Pz z).eval x).card), B :=
            Finset.sum_le_sum fun x hx => by
              have hnot := (Finset.mem_filter.mp hx).2; omega
        _ = (L.card - Lgood.card) * B := by rw [Finset.sum_const, smul_eq_mul, hcompl]
    exact Nat.add_le_add h1 h2
  -- Since `Lgood.card < k` and `B < S'.card`, `Lgood.card * S'.card + (n - Lgood.card) * B ≤ k * S'.card + (n - k) * B`.
  have hmono : Lgood.card * S'.card + (L.card - Lgood.card) * B ≤
      k * S'.card + (L.card - k) * B := by
    have hLg_le_L : Lgood.card ≤ L.card := Finset.card_le_card (Finset.filter_subset _ _)
    have hdiff_L : L.card - Lgood.card = (L.card - k) + (k - Lgood.card) := by omega
    rw [hdiff_L, add_mul]
    have h1 : (k - Lgood.card) * B ≤ (k - Lgood.card) * S'.card :=
      Nat.mul_le_mul_left _ (le_of_lt hBS')
    have h2 : Lgood.card * S'.card + (k - Lgood.card) * S'.card = k * S'.card := by
      rw [← add_mul, Nat.add_sub_of_le (le_of_lt hlt)]
    omega
  have hRHS : ((∑ x ∈ L, (S'.filter fun z => lineWord u0 u1 z x = (Pz z).eval x).card : ℕ) : ℝ) ≤
      (k : ℝ) * (S'.card : ℝ) + ((L.card - k : ℕ) : ℝ) * (B : ℝ) := by
    have hnat := hRHS_nat.trans hmono
    exact_mod_cast hnat
  rw [hdouble] at hLHS
  linarith

/-- **BCIKS Step 8**: Once `Pz z` equals `v0 + z * v1` on `L` for all `z ∈ S'` with
`|S'| > |L| + 1`, double counting gives shared agreement on at least `(1 - δ) * |L|` points. -/
lemma double_count_shared_agreement [DecidableEq F]
    (L S' : Finset F) (u0 u1 : F → F) (Pz : F → Polynomial F)
    (v0 v1 : Polynomial F) (k : ℕ) (δ : ℝ)
    (hδ0 : 0 ≤ δ)
    (hv0_deg : v0.natDegree < k) (hv1_deg : v1.natDegree < k)
    (hS'_gt : L.card + 1 < S'.card)
    (hagree : ∀ z ∈ S',
      ((L.filter fun x => lineWord u0 u1 z x = (Pz z).eval x).card : ℝ) ≥
        (1 - δ) * (L.card : ℝ))
    (hlin : ∀ z ∈ S', ∀ x ∈ L, (Pz z).eval x = v0.eval x + z * v1.eval x) :
    pairCorrelatedAgreement L k δ u0 u1 := by
  set n := L.card
  set e : ℕ := ⌊δ * (n : ℝ)⌋₊
  set D' := L.filter fun x => u0 x = v0.eval x ∧ u1 x = v1.eval x
  refine ⟨D', v0, v1, Finset.filter_subset _ _, hv0_deg, hv1_deg, ?_, ?_⟩
  · -- Show `|L \ D'| ≤ e`, hence `|D'| ≥ n - e ≥ (1 - δ) * n`.
    have he_le_n : ∀ z ∈ S', (L.filter fun x => lineWord u0 u1 z x ≠ (Pz z).eval x).card ≤ e := by
      intro z hz
      have hcompl : (L.filter fun x => lineWord u0 u1 z x = (Pz z).eval x).card +
          (L.filter fun x => lineWord u0 u1 z x ≠ (Pz z).eval x).card = n :=
        Finset.card_filter_add_card_filter_not _
      have hcomplR : ((L.filter fun x => lineWord u0 u1 z x = (Pz z).eval x).card : ℝ) +
          ((L.filter fun x => lineWord u0 u1 z x ≠ (Pz z).eval x).card : ℝ) = (n : ℝ) := by
        exact_mod_cast hcompl
      have hge := hagree z hz
      have hdis : ((L.filter fun x => lineWord u0 u1 z x ≠ (Pz z).eval x).card : ℝ) ≤ δ * (n : ℝ) := by
        linarith
      exact Nat.le_floor hdis
    have hbad_x : ∀ x ∈ L \ D', S'.card - 1 ≤
        (S'.filter fun z => lineWord u0 u1 z x ≠ (Pz z).eval x).card := by
      intro x hx
      have hxL : x ∈ L := (Finset.mem_sdiff.mp hx).1
      have hxNot : ¬(u0 x = v0.eval x ∧ u1 x = v1.eval x) := by
        intro h; exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_filter.mpr ⟨hxL, h⟩)
      have hgood_le1 : (S'.filter fun z => lineWord u0 u1 z x = (Pz z).eval x).card ≤ 1 := by
        refine Finset.card_le_one.mpr fun z1 hz1 z2 hz2 => ?_
        have h1 := (Finset.mem_filter.mp hz1).2
        have h2 := (Finset.mem_filter.mp hz2).2
        rw [hlin z1 (Finset.mem_filter.mp hz1).1 x hxL] at h1
        rw [hlin z2 (Finset.mem_filter.mp hz2).1 x hxL] at h2
        simp only [lineWord] at h1 h2
        by_contra hne
        have hdiff : (z1 - z2) * (u1 x - v1.eval x) = 0 := by linear_combination h1 - h2
        have hu1 : u1 x = v1.eval x :=
          sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hne))
        have hu0 : u0 x = v0.eval x := by rw [hu1] at h1; linear_combination h1
        exact hxNot ⟨hu0, hu1⟩
      have hcompl := Finset.card_filter_add_card_filter_not (s := S')
        (p := fun z => lineWord u0 u1 z x = (Pz z).eval x)
      have hne_eq : (S'.filter fun z => ¬lineWord u0 u1 z x = (Pz z).eval x) =
          (S'.filter fun z => lineWord u0 u1 z x ≠ (Pz z).eval x) := rfl
      rw [hne_eq] at hcompl
      omega
    -- Double-count bad pairs `(x, z) ∈ L × S'`.
    have hdouble_bad :
        (L \ D').card * (S'.card - 1) ≤ e * S'.card := by
      calc (L \ D').card * (S'.card - 1)
          = ∑ _x ∈ L \ D', (S'.card - 1) := by simp
        _ ≤ ∑ x ∈ L \ D', (S'.filter fun z => lineWord u0 u1 z x ≠ (Pz z).eval x).card :=
            Finset.sum_le_sum hbad_x
        _ ≤ ∑ x ∈ L, (S'.filter fun z => lineWord u0 u1 z x ≠ (Pz z).eval x).card :=
            Finset.sum_le_sum_of_subset Finset.sdiff_subset
        _ = ∑ z ∈ S', (L.filter fun x => lineWord u0 u1 z x ≠ (Pz z).eval x).card := by
            simp only [Finset.card_filter]; rw [Finset.sum_comm]
        _ ≤ ∑ _z ∈ S', e := Finset.sum_le_sum he_le_n
        _ = e * S'.card := by simp [mul_comm]
    -- Also `e ≤ n`? Wait: if `δ > 1`, `(1 - δ) * n ≤ 0 ≤ D'.card` trivially!
    by_cases hδ1 : 1 ≤ δ
    · have hnonpos : (1 - δ) * (n : ℝ) ≤ 0 := by nlinarith
      exact hnonpos.trans (Nat.cast_nonneg _)
    · push Not at hδ1
      have he_le_n' : e ≤ n := by
        refine Nat.floor_le_of_le ?_
        have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        nlinarith
      have hstrict : (L \ D').card * (S'.card - 1) < (e + 1) * (S'.card - 1) := by
        have hS1 : S'.card = (S'.card - 1) + 1 := by omega
        have he_lt : e < S'.card - 1 := by omega
        calc (L \ D').card * (S'.card - 1)
            ≤ e * S'.card := hdouble_bad
          _ = e * ((S'.card - 1) + 1) := by conv_lhs => rw [hS1]
          _ = e * (S'.card - 1) + e := by rw [mul_add, mul_one]
          _ < e * (S'.card - 1) + (S'.card - 1) := Nat.add_lt_add_left he_lt _
          _ = (e + 1) * (S'.card - 1) := by rw [add_mul, one_mul]
      have hsdiff_le : (L \ D').card ≤ e := by
        have hlt := Nat.lt_of_mul_lt_mul_right hstrict
        omega
      have hcard_eq : D'.card + (L \ D').card = n := by
        have h1 := Finset.card_sdiff_add_card_inter L D'
        rw [Finset.inter_eq_right.mpr (Finset.filter_subset _ _)] at h1
        change (L \ D').card + D'.card = n at h1
        omega
      have he_real : (e : ℝ) ≤ δ * (n : ℝ) := Nat.floor_le (mul_nonneg hδ0 (Nat.cast_nonneg n))
      have hD'_ge : n - e ≤ D'.card := by omega
      have hD'_geR : (n : ℝ) - (e : ℝ) ≤ (D'.card : ℝ) := by
        have hcast : ((n - e : ℕ) : ℝ) ≤ (D'.card : ℝ) := by exact_mod_cast hD'_ge
        rwa [Nat.cast_sub he_le_n'] at hcast
      linarith
  · intro x hx
    exact (Finset.mem_filter.mp hx).2

/-- Helper: if `P : Polynomial F` has `P.natDegree < k` and `isCharPow F q0`, then evaluating
`P.comp (X + C x0)` at `x - x0` raised to `q0` equals the `q0`-th power coefficient sum. -/
private lemma eval_pow_eq_shift_sum {q0 k : ℕ} (hq0 : isCharPow F q0)
    (P : Polynomial F) (hP : P.natDegree < k) (x0 x : F) :
    (P.eval x) ^ q0 =
      ∑ t ∈ Finset.range k, ((P.comp (X + C x0)).coeff t) ^ q0 * ((x - x0) ^ q0) ^ t := by
  set Ps := P.comp (X + C x0)
  have hPs_deg : Ps.natDegree < k := by
    have h1 : Ps.natDegree ≤ P.natDegree * (X + C x0).natDegree := natDegree_comp_le
    have h2 : (X + C x0 : Polynomial F).natDegree = 1 := natDegree_X_add_C x0
    rw [h2, mul_one] at h1
    omega
  have heval_eq : P.eval x = Ps.eval (x - x0) := by
    simp [Ps, eval_comp]
  rw [heval_eq]
  have hPs_pow : Ps ^ q0 = ∑ t ∈ Finset.range k, C (Ps.coeff t ^ q0) * X ^ (q0 * t) := by
    rw [hq0.poly_pow_eq_sum Ps]
    refine Finset.sum_subset (Finset.range_mono (by omega : Ps.natDegree + 1 ≤ k)) fun t ht hnot => ?_
    have hgt : Ps.natDegree < t := by simp only [Finset.mem_range] at ht hnot; omega
    have hq1 : q0 ≠ 0 := by have := hq0.pos; omega
    simp [coeff_eq_zero_of_natDegree_lt hgt, zero_pow hq1]
  have hev := congrArg (Polynomial.eval (x - x0)) hPs_pow
  rw [eval_pow, eval_finset_sum] at hev
  rw [hev]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [eval_mul, eval_C, eval_pow, eval_X, pow_mul]

/-- Helper: when `isCharPow F q0`, the `(q0 * t)`-th coefficient of `P ^ q0` is `(P.coeff t) ^ q0`. -/
private lemma coeff_pow_mul_eq {q0 : ℕ} (hq0 : isCharPow F q0) (P : Polynomial F) (t : ℕ) :
    (P ^ q0).coeff (q0 * t) = (P.coeff t) ^ q0 := by
  rw [hq0.poly_pow_eq_sum, finset_sum_coeff]
  by_cases htdeg : t ≤ P.natDegree
  · rw [Finset.sum_eq_single t]
    · rw [coeff_C_mul_X_pow, if_pos rfl]
    · intro t' _ hne
      rw [coeff_C_mul_X_pow, if_neg]
      intro heq
      exact hne (Nat.eq_of_mul_eq_mul_left hq0.pos heq.symm)
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  · have hgt : P.natDegree < t := by omega
    have hq1 : q0 ≠ 0 := by have := hq0.pos; omega
    rw [coeff_eq_zero_of_natDegree_lt hgt, zero_pow hq1]
    refine Finset.sum_eq_zero fun t' ht' => ?_
    have ht'_lt : t' < P.natDegree + 1 := Finset.mem_range.mp ht'
    rw [coeff_C_mul_X_pow, if_neg]
    intro heq
    have := Nat.eq_of_mul_eq_mul_left hq0.pos heq
    omega

/-- Linear (`d = 1`) case of `lift_to_correlated_agreement`. -/
private theorem lift_linear_case [DecidableEq F]
    (L : Finset F) (k : ℕ) (hk : 0 < k) (hkL : k < L.card)
    (u0 u1 : F → F) (δ : ℝ) (hδ0 : 0 ≤ δ)
    (DY D : ℕ) (hDY : 1 ≤ DY)
    (x0 : F) (q0 : ℕ) (hq0 : isCharPow F q0)
    (R : Polynomial (Polynomial (Polynomial F)))
    (S_RH : Finset F) (Pz : F → Polynomial F)
    (hd1 : R.natDegree = 1)
    (hR_deg_le : q0 * R.natDegree ≤ DY)
    (hR_wdeg : ∀ j i, (R.coeff j).coeff i ≠ 0 → ((R.coeff j).coeff i).natDegree + q0 * j ≤ D)
    (hR0_deg : (evalX_Y x0 R).natDegree = R.natDegree)
    (hPz_deg : ∀ z ∈ S_RH, (Pz z).natDegree < k)
    (hPz_agree : ∀ z ∈ S_RH,
      ((L.filter fun x => lineWord u0 u1 z x = (Pz z).eval x).card : ℝ) ≥
        (1 - δ) * (L.card : ℝ))
    (hS_RH_vanish : ∀ z ∈ S_RH, evalY ((Pz z) ^ q0) (evalZ_Y z R) = 0)
    (hS_RH_big : DY ^ 2 * D + L.card + 1 < S_RH.card)
    (hS_RH_B : (2 * k - 1) * DY ^ 2 * D < S_RH.card - DY ^ 2 * D)
    (hS_RH_claim511 :
      ((L.card - k : ℕ) : ℝ) * (((2 * k - 1) * DY ^ 2 * D : ℕ) : ℝ) <
        ((1 - δ) * (L.card : ℝ) - (k : ℝ)) * ((S_RH.card - DY ^ 2 * D : ℕ) : ℝ)) :
    pairCorrelatedAgreement L k δ u0 u1 := by
  classical
  set R_sh := shiftX_Y x0 R
  have hRsh_deg : R_sh.natDegree = 1 := by rw [shiftX_Y_natDegree, hd1]
  have hRsh_0 : evalX_Y 0 R_sh = evalX_Y x0 R := evalX_Y_zero_shiftX_Y x0 R
  have hRsh_wdeg : ∀ j i, (R_sh.coeff j).coeff i ≠ 0 →
      ((R_sh.coeff j).coeff i).natDegree + q0 * j ≤ D :=
    shiftX_Y_degZ_bound x0 R hR_wdeg
  have hR0_ne : evalX_Y 0 R_sh ≠ 0 := by
    rw [hRsh_0]
    intro h0; rw [h0, natDegree_zero] at hR0_deg; omega
  have hRsh_vanish : ∀ z ∈ S_RH,
      evalY (((Pz z).comp (X + C x0)) ^ q0) (evalZ_Y z R_sh) = 0 := by
    intro z hz
    have h1 := evalY_evalZ_Y_shiftX_Y x0 z ((Pz z) ^ q0) R
    rw [hS_RH_vanish z hz, zero_comp] at h1
    rwa [pow_comp] at h1
  set N : ℕ := q0 * (k - 1)
  set B_thresh : ℕ := (2 * k - 1) * DY ^ 2 * D
  set ζ : Polynomial F := (R_sh.coeff 1).coeff 0
  have hζ_eq : ζ = (evalX_Y x0 R).coeff 1 := by
    rw [← hRsh_0]
    simp only [ζ, evalX_Y, coe_mapRingHom, coeff_map, evalX_zero]
  have hζ_ne : ζ ≠ 0 := by
    rw [hζ_eq, ← hd1, ← hR0_deg]
    exact leadingCoeff_ne_zero.mpr (by rwa [← hRsh_0])
  have hζ_deg : ζ.natDegree + q0 ≤ D := by simpa [ζ] using hRsh_wdeg 1 0 hζ_ne
  obtain ⟨β, hβ_deg, hβ_spec⟩ :=
    linear_hensel_lift R_sh (by omega : R_sh.natDegree ≤ 1) q0 D hRsh_wdeg hζ_ne
  set S' := S_RH.filter fun z => ζ.eval z ≠ 0
  have hbad_le : (S_RH.filter fun z => ζ.eval z = 0).card ≤ DY ^ 2 * D := by
    have hsub : (S_RH.filter fun z => ζ.eval z = 0).val ⊆ ζ.roots := by
      intro z hz; rw [mem_roots hζ_ne]; exact (Finset.mem_filter.mp hz).2
    have h1 : (S_RH.filter fun z => ζ.eval z = 0).card ≤ ζ.natDegree :=
      (Multiset.card_le_card (Finset.val_le_iff_val_subset.mpr hsub)).trans (card_roots' ζ)
    have h2 : 1 ≤ DY ^ 2 := by nlinarith
    have h3 : D ≤ DY ^ 2 * D := Nat.le_mul_of_pos_left D (by omega)
    omega
  have hS'_card_ge : S_RH.card - DY ^ 2 * D ≤ S'.card := by
    have hcompl := Finset.card_filter_add_card_filter_not (s := S_RH) (p := fun z => ζ.eval z = 0)
    have hS'_eq : S'.card = (S_RH.filter (fun z => ¬ζ.eval z = 0)).card := rfl
    omega
  have hS'_gt_n1 : L.card + 1 < S'.card := by omega
  have hS'_gt_B : B_thresh < S'.card := by omega
  have hS'_claim511 :
      ((L.card - k : ℕ) : ℝ) * (B_thresh : ℝ) <
        ((1 - δ) * (L.card : ℝ) - (k : ℝ)) * (S'.card : ℝ) := by
    have hcoef_pos : 0 < (1 - δ) * (L.card : ℝ) - (k : ℝ) := by
      by_contra hle; push Not at hle
      have hLHS0 : (0 : ℝ) ≤ ((L.card - k : ℕ) : ℝ) * (B_thresh : ℝ) := by positivity
      have hRHS0 : ((1 - δ) * (L.card : ℝ) - (k : ℝ)) * ((S_RH.card - DY ^ 2 * D : ℕ) : ℝ) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hle (Nat.cast_nonneg _)
      linarith
    have hgeR : ((S_RH.card - DY ^ 2 * D : ℕ) : ℝ) ≤ (S'.card : ℝ) := by exact_mod_cast hS'_card_ge
    exact hS_RH_claim511.trans_le (mul_le_mul_of_nonneg_left hgeR (le_of_lt hcoef_pos))
  have hLgood_ge : k ≤ (L.filter fun x =>
      B_thresh < (S'.filter fun z => lineWord u0 u1 z x = (Pz z).eval x).card).card :=
    double_count_good_points L S' u0 u1 Pz k B_thresh δ hkL
      (fun z hz => hPz_agree z (Finset.mem_filter.mp hz).1) hS'_gt_B hS'_claim511
  obtain ⟨Ltop, hLtop_sub, hLtop_card⟩ := Finset.exists_subset_card_eq hLgood_ge
  let v0 : Polynomial F := Lagrange.interpolate Ltop id u0
  let v1 : Polynomial F := Lagrange.interpolate Ltop id u1
  have hv0_deg : v0.natDegree < k := by
    have hdeg := Lagrange.degree_interpolate_lt u0 (Set.injOn_id (Ltop : Set F))
    rw [hLtop_card] at hdeg
    by_cases h0 : v0 = 0
    · rw [h0, natDegree_zero]; exact hk
    · rw [degree_eq_natDegree h0] at hdeg; exact WithBot.coe_lt_coe.mp hdeg
  have hv1_deg : v1.natDegree < k := by
    have hdeg := Lagrange.degree_interpolate_lt u1 (Set.injOn_id (Ltop : Set F))
    rw [hLtop_card] at hdeg
    by_cases h0 : v1 = 0
    · rw [h0, natDegree_zero]; exact hk
    · rw [degree_eq_natDegree h0] at hdeg; exact WithBot.coe_lt_coe.mp hdeg
  let v0s := v0.comp (X + C x0)
  let v1s := v1.comp (X + C x0)
  let A_poly : Polynomial (Polynomial F) :=
    ∑ t ∈ Finset.range k, C (β (q0 * t) * ζ ^ (N - q0 * t)) * X ^ t
  let B_poly : Polynomial (Polynomial F) :=
    ∑ t ∈ Finset.range k,
      C ((C (v0s.coeff t ^ q0) + C (v1s.coeff t ^ q0) * X ^ q0) * ζ ^ (N + 1)) * X ^ t
  have hAB_eval : ∀ x : F,
      (A_poly - B_poly).eval (C ((x - x0) ^ q0)) =
        (∑ t ∈ Finset.range k, β (q0 * t) * ζ ^ (N - q0 * t) * C (((x - x0) ^ q0) ^ t)) -
          (C (v0.eval x ^ q0) + C (v1.eval x ^ q0) * X ^ q0) * ζ ^ (N + 1) := by
    intro x
    rw [eval_sub, eval_finset_sum, eval_finset_sum]
    congr 1
    · refine Finset.sum_congr rfl fun t _ => by rw [eval_mul, eval_C, eval_pow, eval_X, ← C_pow]
    · simp only [eval_mul, eval_C, eval_pow, eval_X, ← C_pow]
      have hsum_eq :
          (∑ t ∈ Finset.range k,
            (C (v0s.coeff t ^ q0) + C (v1s.coeff t ^ q0) * X ^ q0) * ζ ^ (N + 1) *
              C (((x - x0) ^ q0) ^ t)) =
            (C (∑ t ∈ Finset.range k, v0s.coeff t ^ q0 * ((x - x0) ^ q0) ^ t) +
              C (∑ t ∈ Finset.range k, v1s.coeff t ^ q0 * ((x - x0) ^ q0) ^ t) * X ^ q0) *
              ζ ^ (N + 1) := by
        simp only [map_sum, add_mul, Finset.sum_mul, Finset.sum_add_distrib, map_mul]
        congr 1 <;> refine Finset.sum_congr rfl fun t _ => by ring
      rw [hsum_eq, ← eval_pow_eq_shift_sum hq0 v0 hv0_deg x0 x,
        ← eval_pow_eq_shift_sum hq0 v1 hv1_deg x0 x]
  have hA_eval_z : ∀ (z : F), z ∈ S' → ∀ (x : F),
      (∑ t ∈ Finset.range k,
        (β (q0 * t) * ζ ^ (N - q0 * t) * C (((x - x0) ^ q0) ^ t)).eval z) =
        (ζ.eval z) ^ (N + 1) * ((Pz z).eval x) ^ q0 := by
    intro z hzS' x
    have hz_RH : z ∈ S_RH := (Finset.mem_filter.mp hzS').1
    have hζz : ζ.eval z ≠ 0 := (Finset.mem_filter.mp hzS').2
    rw [eval_pow_eq_shift_sum hq0 (Pz z) (hPz_deg z hz_RH) x0 x, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t ht => ?_
    have htk : t < k := Finset.mem_range.mp ht
    have hqt_le : q0 * t ≤ N := Nat.mul_le_mul_left q0 (by omega)
    have hspec := hβ_spec z (((Pz z).comp (X + C x0)) ^ q0) N hζz (hRsh_vanish z hz_RH)
      (q0 * t) hqt_le
    rw [coeff_pow_mul_eq hq0] at hspec
    rw [eval_mul, eval_mul, eval_pow, eval_C, hspec]
    have hexp : (q0 * t + 1) + (N - q0 * t) = N + 1 := by omega
    calc (ζ.eval z) ^ (q0 * t + 1) * ((Pz z).comp (X + C x0)).coeff t ^ q0 *
          (ζ.eval z) ^ (N - q0 * t) * ((x - x0) ^ q0) ^ t
        = ((ζ.eval z) ^ (q0 * t + 1) * (ζ.eval z) ^ (N - q0 * t)) *
            (((Pz z).comp (X + C x0)).coeff t ^ q0 * ((x - x0) ^ q0) ^ t) := by ring
      _ = (ζ.eval z) ^ (N + 1) *
            (((Pz z).comp (X + C x0)).coeff t ^ q0 * ((x - x0) ^ q0) ^ t) := by
          rw [← pow_add, hexp]
  have hAB_zero_top : ∀ x ∈ Ltop, (A_poly - B_poly).eval (C ((x - x0) ^ q0)) = 0 := by
    intro x hx
    have hx_good := hLtop_sub hx
    have hSx_gt : B_thresh < (S'.filter fun z => lineWord u0 u1 z x = (Pz z).eval x).card :=
      (Finset.mem_filter.mp hx_good).2
    have hv0x : v0.eval x = u0 x := Lagrange.eval_interpolate_at_node u0 (Set.injOn_id _) hx
    have hv1x : v1.eval x = u1 x := Lagrange.eval_interpolate_at_node u1 (Set.injOn_id _) hx
    set diffZ : Polynomial F := (A_poly - B_poly).eval (C ((x - x0) ^ q0))
    have hdiff_deg : diffZ.natDegree ≤ B_thresh := by
      rw [show diffZ = _ from hAB_eval x]
      have hN_bound : (N + 1) * D - N * q0 ≤ B_thresh := by
        have h1 : N + 1 ≤ (2 * k - 1) * DY ^ 2 := by
          have hq0_le : q0 ≤ DY := by rw [hd1, mul_one] at hR_deg_le; exact hR_deg_le
          have h1' : q0 * (k - 1) + 1 ≤ q0 * (2 * k - 1) := by
            have hq1 := hq0.pos
            calc q0 * (k - 1) + 1 ≤ q0 * (k - 1) + q0 := Nat.add_le_add_left hq1 _
              _ = q0 * (k - 1 + 1) := by rw [mul_add, mul_one]
              _ ≤ q0 * (2 * k - 1) := Nat.mul_le_mul_left q0 (by omega)
          have h2' : q0 ≤ DY ^ 2 := hq0_le.trans (by nlinarith)
          calc N + 1 ≤ q0 * (2 * k - 1) := h1'
            _ ≤ DY ^ 2 * (2 * k - 1) := Nat.mul_le_mul_right _ h2'
            _ = (2 * k - 1) * DY ^ 2 := mul_comm _ _
        calc (N + 1) * D - N * q0 ≤ (N + 1) * D := Nat.sub_le _ _
          _ ≤ (2 * k - 1) * DY ^ 2 * D := Nat.mul_le_mul_right D h1
      refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · refine natDegree_sum_le_of_forall_le _ _ fun t ht => ?_
        have htk : t < k := Finset.mem_range.mp ht
        have hqt_le : q0 * t ≤ N := Nat.mul_le_mul_left q0 (by omega)
        have h1 : (β (q0 * t) * ζ ^ (N - q0 * t) * C (((x - x0) ^ q0) ^ t)).natDegree ≤
            (β (q0 * t)).natDegree + (N - q0 * t) * ζ.natDegree := by
          refine natDegree_mul_le.trans ?_
          rw [natDegree_C, add_zero]
          exact natDegree_mul_le.trans (Nat.add_le_add_left natDegree_pow_le _)
        have h2 := hβ_deg (q0 * t)
        have h3 : (N - q0 * t) * ζ.natDegree + (N - q0 * t) * q0 ≤ (N - q0 * t) * D := by
          rw [← mul_add]; exact Nat.mul_le_mul_left _ hζ_deg
        have h4 : (q0 * t + 1) * D + (N - q0 * t) * D = (N + 1) * D := by
          rw [← add_mul]; congr 1; omega
        have h5 : q0 * t * q0 + (N - q0 * t) * q0 = N * q0 := by
          rw [← add_mul, Nat.add_sub_of_le hqt_le]
        have hq0_le_D : q0 ≤ D := by omega
        have h6 : q0 * t * q0 ≤ (q0 * t + 1) * D := by
          calc q0 * t * q0 ≤ q0 * t * D := Nat.mul_le_mul_left _ hq0_le_D
            _ ≤ (q0 * t + 1) * D := Nat.mul_le_mul_right D (by omega)
        omega
      · have h1 : (C (v0.eval x ^ q0) + C (v1.eval x ^ q0) * X ^ q0).natDegree ≤ q0 := by
          refine (natDegree_add_le _ _).trans (max_le (by simp) ?_)
          exact natDegree_C_mul_X_pow_le _ q0
        have h2 : ((C (v0.eval x ^ q0) + C (v1.eval x ^ q0) * X ^ q0) * ζ ^ (N + 1)).natDegree ≤
            q0 + (N + 1) * ζ.natDegree :=
          natDegree_mul_le.trans (Nat.add_le_add h1 natDegree_pow_le)
        have h3 : (N + 1) * ζ.natDegree + (N + 1) * q0 ≤ (N + 1) * D := by
          rw [← mul_add]; exact Nat.mul_le_mul_left _ hζ_deg
        have h4 : (N + 1) * q0 = N * q0 + q0 := by rw [add_mul, one_mul]
        omega
    have hdiff_roots : ∀ z ∈ S'.filter (fun z => lineWord u0 u1 z x = (Pz z).eval x),
        diffZ.eval z = 0 := by
      intro z hz
      have hzS' : z ∈ S' := (Finset.mem_filter.mp hz).1
      have hz_agree : lineWord u0 u1 z x = (Pz z).eval x := (Finset.mem_filter.mp hz).2
      rw [show diffZ = _ from hAB_eval x, eval_sub, eval_finset_sum, hA_eval_z z hzS' x,
        eval_mul, eval_add, eval_C, eval_mul, eval_C, eval_pow, eval_X, eval_pow,
        hv0x, hv1x, ← mul_pow, mul_comm (u1 x) z, ← hq0.add_pow_field (u0 x) (z * u1 x)]
      change (ζ.eval z) ^ (N + 1) * (Pz z).eval x ^ q0 -
        (lineWord u0 u1 z x) ^ q0 * (ζ.eval z) ^ (N + 1) = 0
      rw [hz_agree]; ring
    by_contra hne
    have hsub : (S'.filter fun z => lineWord u0 u1 z x = (Pz z).eval x).val ⊆ diffZ.roots := by
      intro z hz; rw [mem_roots hne]; exact hdiff_roots z hz
    have hcard_le : (S'.filter fun z => lineWord u0 u1 z x = (Pz z).eval x).card ≤ diffZ.natDegree :=
      (Multiset.card_le_card (Finset.val_le_iff_val_subset.mpr hsub)).trans (card_roots' diffZ)
    omega
  have hAB_eq : A_poly = B_poly := by
    have hdeg_lt : (A_poly - B_poly).natDegree < k := by
      refine (natDegree_sub_le _ _).trans_lt (max_lt ?_ ?_)
      · refine (natDegree_sum_le _ _).trans_lt ?_
        rw [Finset.fold_max_lt]; refine ⟨hk, fun t ht => ?_⟩
        exact (natDegree_C_mul_X_pow_le _ t).trans_lt (Finset.mem_range.mp ht)
      · refine (natDegree_sum_le _ _).trans_lt ?_
        rw [Finset.fold_max_lt]; refine ⟨hk, fun t ht => ?_⟩
        exact (natDegree_C_mul_X_pow_le _ t).trans_lt (Finset.mem_range.mp ht)
    by_contra hne
    have hsub_ne : A_poly - B_poly ≠ 0 := sub_ne_zero.mpr hne
    let pts : Finset (Polynomial F) := Ltop.image fun x => C ((x - x0) ^ q0)
    have hpts_card : pts.card = k := by
      rw [Finset.card_image_of_injective Ltop, hLtop_card]
      intro a b hab
      exact sub_left_inj.mp (hq0.pow_injective (C_injective hab))
    have hsub_roots : pts.val ⊆ (A_poly - B_poly).roots := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨x, hx, rfl⟩
      rw [mem_roots hsub_ne, IsRoot.def]
      exact hAB_zero_top x hx
    have hle : k ≤ (A_poly - B_poly).natDegree := by
      calc k = pts.card := hpts_card.symm
        _ ≤ (A_poly - B_poly).roots.card :=
            Multiset.card_le_card (Finset.val_le_iff_val_subset.mpr hsub_roots)
        _ ≤ (A_poly - B_poly).natDegree := card_roots' _
    omega
  have hlin : ∀ z ∈ S', ∀ x ∈ L, (Pz z).eval x = v0.eval x + z * v1.eval x := by
    intro z hz x _
    have hζz : ζ.eval z ≠ 0 := (Finset.mem_filter.mp hz).2
    have h0 : ((A_poly - B_poly).eval (C ((x - x0) ^ q0))).eval z = 0 := by
      rw [hAB_eq, sub_self, eval_zero, eval_zero]
    rw [hAB_eval x, eval_sub, eval_finset_sum, hA_eval_z z hz x,
      eval_mul, eval_add, eval_C, eval_mul, eval_C, eval_pow, eval_X, eval_pow,
      ← mul_pow, mul_comm (v1.eval x) z, ← hq0.add_pow_field (v0.eval x) (z * v1.eval x)] at h0
    have hpow_eq : (Pz z).eval x ^ q0 = (v0.eval x + z * v1.eval x) ^ q0 := by
      have h1 : (ζ.eval z) ^ (N + 1) * ((Pz z).eval x ^ q0 - (v0.eval x + z * v1.eval x) ^ q0) = 0 := by
        linear_combination h0
      exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left (pow_ne_zero _ hζz))
    exact hq0.pow_injective hpow_eq
  exact double_count_shared_agreement L S' u0 u1 Pz v0 v1 k δ hδ0 hv0_deg hv1_deg hS'_gt_n1
    (fun z hz => hPz_agree z (Finset.mem_filter.mp hz).1) hlin

/-- Helper: `regEval` depends only on the value of the root `t`, not the proof `h`. -/
private lemma regEval_congr {M : Polynomial (Polynomial F)} {z t1 t2 : F}
    {h1 : (evalZ z M).eval t1 = 0} {h2 : (evalZ z M).eval t2 = 0} (ht : t1 = t2) :
    regEval M z t1 h1 = regEval M z t2 h2 := by
  subst ht; rfl

/-- Pure-arithmetic weight bound for `lift_higher_case`: bounds `dH * (q0 + (N+1)*w0 + eN*M_ξ)`
by `(2*k - 1) * DY^2 * D`. -/
private lemma higher_weight_bound {k DY D q0 d dH D_H : ℕ}
    (hk : 0 < k) (hq0 : 0 < q0) (hd2 : 2 ≤ d) (hH_deg : 1 ≤ dH) (hdH_le_d : dH ≤ d)
    (hR_deg_le : q0 * d ≤ DY) (hDH_le_D : D_H ≤ D) (hq0dH_le : dH * q0 ≤ D_H) :
    let N := q0 * (k - 1)
    let w0 := D_H - dH * q0
    let eN := if N = 0 then 0 else 2 * N - 1
    let M_ξ := (D - q0) + (d - 2) * w0
    dH * (q0 + (N + 1) * w0 + eN * M_ξ) ≤ (2 * k - 1) * DY ^ 2 * D := by
  intro N w0 eN M_ξ
  have hw0_le_D : w0 ≤ D := by omega
  have hMξ_le : M_ξ ≤ (d - 1) * D := by
    calc M_ξ = (D - q0) + (d - 2) * w0 := rfl
      _ ≤ D + (d - 2) * D := Nat.add_le_add (Nat.sub_le D q0) (Nat.mul_le_mul_left _ hw0_le_D)
      _ = (d - 1) * D := by
        have h1 : 1 + (d - 2) = d - 1 := by omega
        calc D + (d - 2) * D = (1 + (d - 2)) * D := by rw [add_mul, one_mul]
          _ = (d - 1) * D := by rw [h1]
  have hq0_w0 : q0 + w0 ≤ D := by
    have h1 : q0 ≤ dH * q0 := by simpa using Nat.mul_le_mul_right q0 hH_deg
    omega
  have hW_bound : q0 + (N + 1) * w0 + eN * M_ξ ≤ (2 * N + 1) * d * D := by
    by_cases hN0 : N = 0
    · have heN0 : eN = 0 := by simp [eN, hN0]
      rw [hN0, heN0, zero_mul, add_zero, zero_add, one_mul, mul_zero, zero_add, one_mul]
      exact hq0_w0.trans (Nat.le_mul_of_pos_left D (by omega))
    · have heN_eq : eN = 2 * N - 1 := by simp [eN, hN0]
      rw [heN_eq]
      have hstep : q0 + (N + 1) * w0 + (2 * N - 1) * M_ξ ≤
          (N + 1 + (2 * N - 1) * (d - 1)) * D := by
        have h1 : q0 + (N + 1) * w0 ≤ (N + 1) * D := by
          calc q0 + (N + 1) * w0 = (q0 + w0) + N * w0 := by rw [add_mul, one_mul]; omega
            _ ≤ D + N * D := Nat.add_le_add hq0_w0 (Nat.mul_le_mul_left N hw0_le_D)
            _ = (N + 1) * D := by rw [add_mul, one_mul, add_comm]
        have h2 : (2 * N - 1) * M_ξ ≤ (2 * N - 1) * ((d - 1) * D) :=
          Nat.mul_le_mul_left _ hMξ_le
        calc q0 + (N + 1) * w0 + (2 * N - 1) * M_ξ
            ≤ (N + 1) * D + (2 * N - 1) * ((d - 1) * D) := Nat.add_le_add h1 h2
          _ = (N + 1 + (2 * N - 1) * (d - 1)) * D := by ring
      have hcoef : N + 1 + (2 * N - 1) * (d - 1) ≤ (2 * N + 1) * d := by
        have h2N : (2 * N - 1) + 1 = 2 * N := by omega
        have hdsub : (d - 1) + 1 = d := by omega
        nlinarith
      exact hstep.trans (Nat.mul_le_mul_right D hcoef)
  have h2N_le : 2 * N + 1 ≤ q0 * (2 * k - 1) := by
    calc 2 * (q0 * (k - 1)) + 1
        ≤ 2 * (q0 * (k - 1)) + q0 := Nat.add_le_add_left hq0 _
      _ = q0 * (2 * (k - 1) + 1) := by ring
      _ = q0 * (2 * k - 1) := by congr 1; omega
  have hdH_le_DY : dH ≤ DY :=
    hdH_le_d.trans ((Nat.le_mul_of_pos_left d hq0).trans hR_deg_le)
  have hmul_DY : dH * (q0 * d) ≤ DY ^ 2 := by
    calc dH * (q0 * d) ≤ DY * DY := Nat.mul_le_mul hdH_le_DY hR_deg_le
      _ = DY ^ 2 := (sq DY).symm
  calc dH * (q0 + (N + 1) * w0 + eN * M_ξ)
      ≤ dH * ((2 * N + 1) * d * D) := Nat.mul_le_mul_left dH hW_bound
    _ ≤ dH * ((q0 * (2 * k - 1)) * d * D) :=
        Nat.mul_le_mul_left dH (Nat.mul_le_mul_right D (Nat.mul_le_mul_right d h2N_le))
    _ = (2 * k - 1) * (dH * (q0 * d)) * D := by ring
    _ ≤ (2 * k - 1) * DY ^ 2 * D :=
        Nat.mul_le_mul_right D (Nat.mul_le_mul_left (2 * k - 1) hmul_DY)

/-- Higher-degree (`2 ≤ d`) case of `lift_to_correlated_agreement`. -/
private theorem lift_higher_case [DecidableEq F]
    (L : Finset F) (k : ℕ) (hk : 0 < k) (hkL : k < L.card)
    (u0 u1 : F → F) (δ : ℝ) (hδ0 : 0 ≤ δ)
    (DY D : ℕ)
    (x0 : F) (q0 : ℕ) (hq0 : isCharPow F q0)
    (R : Polynomial (Polynomial (Polynomial F))) (H : Polynomial (Polynomial F))
    (S_RH : Finset F) (Pz : F → Polynomial F)
    (hd2_R : 2 ≤ R.natDegree)
    (hR_deg_le : q0 * R.natDegree ≤ DY)
    (hR_wdeg : ∀ j i, (R.coeff j).coeff i ≠ 0 → ((R.coeff j).coeff i).natDegree + q0 * j ≤ D)
    (hR0_deg : (evalX_Y x0 R).natDegree = R.natDegree)
    (hR0_res : (evalX_Y x0 R).resultant (evalX_Y x0 R).derivative R.natDegree R.derivative.natDegree ≠ 0)
    (hH_irr : Irreducible H) (hH_deg : 1 ≤ H.natDegree) (hH_dvd : H ∣ evalX_Y x0 R)
    (hPz_deg : ∀ z ∈ S_RH, (Pz z).natDegree < k)
    (hPz_agree : ∀ z ∈ S_RH,
      ((L.filter fun x => lineWord u0 u1 z x = (Pz z).eval x).card : ℝ) ≥
        (1 - δ) * (L.card : ℝ))
    (hS_RH_vanish : ∀ z ∈ S_RH,
      evalY ((Pz z) ^ q0) (evalZ_Y z R) = 0 ∧
      (evalZ z H).eval ((Pz z).eval x0 ^ q0) = 0)
    (hS_RH_big : DY ^ 2 * D + L.card + 1 < S_RH.card)
    (hS_RH_B : (2 * k - 1) * DY ^ 2 * D < S_RH.card - DY ^ 2 * D)
    (hS_RH_claim511 :
      ((L.card - k : ℕ) : ℝ) * (((2 * k - 1) * DY ^ 2 * D : ℕ) : ℝ) <
        ((1 - δ) * (L.card : ℝ) - (k : ℝ)) * ((S_RH.card - DY ^ 2 * D : ℕ) : ℝ)) :
    pairCorrelatedAgreement L k δ u0 u1 := by
  · classical
    set d := R.natDegree
    set R_sh := shiftX_Y x0 R
    have hRsh_deg : R_sh.natDegree = d := shiftX_Y_natDegree x0 R
    have hRsh_0 : evalX_Y 0 R_sh = evalX_Y x0 R := evalX_Y_zero_shiftX_Y x0 R
    have hRsh_wdeg : ∀ j i, (R_sh.coeff j).coeff i ≠ 0 →
        ((R_sh.coeff j).coeff i).natDegree + q0 * j ≤ D :=
      shiftX_Y_degZ_bound x0 R hR_wdeg
    have hR0_ne : evalX_Y 0 R_sh ≠ 0 := by
      rw [hRsh_0]
      intro h0; rw [h0, natDegree_zero] at hR0_deg; omega
    have hRsh_vanish : ∀ z ∈ S_RH,
        evalY (((Pz z).comp (X + C x0)) ^ q0) (evalZ_Y z R_sh) = 0 := by
      intro z hz
      have h1 := evalY_evalZ_Y_shiftX_Y x0 z ((Pz z) ^ q0) R
      rw [(hS_RH_vanish z hz).1, zero_comp] at h1
      rwa [pow_comp] at h1
    set N : ℕ := q0 * (k - 1)
    set B_thresh : ℕ := (2 * k - 1) * DY ^ 2 * D
    have hd2 : 2 ≤ R_sh.natDegree := by omega
    have hH_dvd_sh : H ∣ evalX_Y 0 R_sh := by rwa [hRsh_0]
    obtain ⟨ξ, β, hMw, hξ_ne_of_res, hξ_w, hβ_w, _, hβ_spec⟩ :=
      higher_hensel_lift R_sh hd2 H hH_deg hR0_ne hH_dvd_sh q0 D hq0.pos hRsh_wdeg
    let dH := H.natDegree
    let W := H.leadingCoeff
    let M := monicize H
    let hM := monicize_monic H
    let D_H := wdeg q0 H
    let w0 := D_H - dH * q0
    let wT := w0 + q0
    let M_ξ := (D - q0) + (d - 2) * w0
    have hM_deg : M.natDegree = dH := monicize_natDegree H
    have hMw' : wdeg wT M ≤ M.natDegree * wT := by rw [hM_deg]; exact hMw
    have hM_deg_pos : 1 ≤ M.natDegree := by rw [hM_deg]; exact hH_deg
    have hM_irr : Irreducible (M.map (algebraMap (Polynomial F) (RatFunc F))) :=
      irreducible_map_ratFunc_monicize hH_irr hH_deg
    haveI : IsDomain (RegRing M) := regIsDomain M hM hM_deg_pos hM_irr
    have hH_ne : H ≠ 0 := hH_irr.ne_zero
    have hW_ne : W ≠ 0 := leadingCoeff_ne_zero.mpr hH_ne
    have hR0_wdeg : wdeg q0 (evalX_Y 0 R_sh) ≤ D := by
      rw [wdeg_le_iff]
      intro j hj
      simp only [evalX_Y, coe_mapRingHom, coeff_map, evalX_zero] at hj ⊢
      exact hRsh_wdeg j 0 hj
    have hDH_le_D : D_H ≤ D := (wdeg_dvd_le q0 hH_dvd_sh hR0_ne).trans hR0_wdeg
    have hW_deg_le : W.natDegree ≤ w0 := by
      have h1 := le_wdeg_of_coeff_ne_zero (w := q0) (P := H) (i := dH) hW_ne
      have h2 : W = H.coeff dH := rfl
      have h3 : q0 * dH = dH * q0 := mul_comm q0 dH
      rw [h2]; omega
    have hw0_le_D : w0 ≤ D := by omega
    have hdH_le_d : dH ≤ d := by
      have h1 := Polynomial.natDegree_le_of_dvd hH_dvd_sh hR0_ne
      rw [hRsh_0, hR0_deg] at h1
      exact h1
    -- `ξ ≠ 0` by `hξ_ne_of_res` and `hR0_res`.
    have hξ_ne : ξ ≠ 0 := by
      have hR0'_deg : (evalX_Y 0 R_sh).derivative.natDegree ≤ R.derivative.natDegree := by
        rw [hRsh_0, show (evalX_Y x0 R).derivative = evalX_Y x0 R.derivative from by
          simp [evalX_Y, Polynomial.derivative_map]]
        exact natDegree_map_le
      have hres' : (evalX_Y 0 R_sh).resultant (evalX_Y 0 R_sh).derivative R_sh.natDegree
          R.derivative.natDegree ≠ 0 := by
        rw [hRsh_0, hRsh_deg]; exact hR0_res
      exact hξ_ne_of_res R.derivative.natDegree hR0'_deg hres'
    -- Helper: for `z ∈ S_RH`, `t z = W.eval z * (Pz z).eval x0 ^ q0` is a root of `evalZ z M`.
    let t_of : F → F := fun z => W.eval z * (Pz z).eval x0 ^ q0
    have hM_root : ∀ z ∈ S_RH, (evalZ z M).eval (t_of z) = 0 := by
      intro z hz
      rw [show t_of z = W.eval z * (Pz z).eval x0 ^ q0 from rfl,
        eval_monicize_eq H hH_deg z ((Pz z).eval x0 ^ q0), (hS_RH_vanish z hz).2, mul_zero]
    -- Filter `S_RH` to `S' = { z ∈ S_RH | W.eval z ≠ 0 ∧ π_z(ξ) ≠ 0 }`.
    let badW := S_RH.filter fun z => W.eval z = 0
    let badξ := S_RH.filter fun z =>
      ∃ hz : z ∈ S_RH, regEval M z (t_of z) (hM_root z hz) ξ = 0
    set S' := S_RH \ (badW ∪ badξ)
    have hbadW_card : badW.card ≤ D := by
      have hsub : badW.val ⊆ W.roots := by
        intro z hz; rw [mem_roots hW_ne]; exact (Finset.mem_filter.mp hz).2
      have h1 : badW.card ≤ W.natDegree :=
        (Multiset.card_le_card (Finset.val_le_iff_val_subset.mpr hsub)).trans (card_roots' W)
      omega
    have hbadξ_card : badξ.card ≤ dH * M_ξ := by
      by_contra hgt; push Not at hgt
      have hroot_bad : ∀ z ∈ badξ, (evalZ z M).eval (t_of z) = 0 :=
        fun z hz => hM_root z (Finset.mem_filter.mp hz).1
      have hzero_bad : ∀ z (hz : z ∈ badξ), regEval M z (t_of z) (hroot_bad z hz) ξ = 0 := by
        intro z hz
        rcases (Finset.mem_filter.mp hz).2 with ⟨hz', h0⟩
        exact h0
      have hcard_gt : M.natDegree * regWeight M hM wT ξ < badξ.card := by
        rw [hM_deg]
        have h1 : dH * regWeight M hM wT ξ ≤ dH * M_ξ :=
          Nat.mul_le_mul_left dH (by simpa [M_ξ, hRsh_deg] using hξ_w)
        omega
      exact hξ_ne (reg_eq_zero_of_card_eval_gt M hM hM_deg_pos hM_irr hMw'
        ξ badξ t_of hroot_bad hzero_bad hcard_gt)
    have hbad_tot : (badW ∪ badξ).card ≤ DY ^ 2 * D := by
      have h1 : M_ξ ≤ (d - 1) * D := by
        calc M_ξ = (D - q0) + (d - 2) * w0 := rfl
          _ ≤ D + (d - 2) * D := Nat.add_le_add (Nat.sub_le D q0) (Nat.mul_le_mul_left _ hw0_le_D)
          _ = (d - 1) * D := by
            have : 1 + (d - 2) = d - 1 := by omega
            calc D + (d - 2) * D = (1 + (d - 2)) * D := by rw [add_mul, one_mul]
              _ = (d - 1) * D := by rw [this]
      have h2 : D + dH * M_ξ ≤ dH * d * D := by
        calc D + dH * M_ξ ≤ dH * D + dH * ((d - 1) * D) :=
              Nat.add_le_add (Nat.le_mul_of_pos_left D hH_deg) (Nat.mul_le_mul_left dH h1)
          _ = dH * (1 + (d - 1)) * D := by ring
          _ = dH * d * D := by rw [show 1 + (d - 1) = d by omega]
      have h3 : dH * d ≤ DY ^ 2 := by
        have hd_le_DY : d ≤ DY := (Nat.le_mul_of_pos_left d hq0.pos).trans hR_deg_le
        have hdH_le_DY : dH ≤ DY := hdH_le_d.trans hd_le_DY
        calc dH * d ≤ DY * DY := Nat.mul_le_mul hdH_le_DY hd_le_DY
          _ = DY ^ 2 := (sq DY).symm
      exact (Finset.card_union_le badW badξ).trans
        ((Nat.add_le_add hbadW_card hbadξ_card).trans (h2.trans (Nat.mul_le_mul_right D h3)))
    have hS'_card_ge : S_RH.card - DY ^ 2 * D ≤ S'.card := by
      have hsplit := Finset.card_sdiff_add_card_inter S_RH (badW ∪ badξ)
      have hle : (S_RH ∩ (badW ∪ badξ)).card ≤ (badW ∪ badξ).card :=
        Finset.card_le_card Finset.inter_subset_right
      have hS'_eq : S'.card = (S_RH \ (badW ∪ badξ)).card := rfl
      omega
    have hS'_sub : S' ⊆ S_RH := Finset.sdiff_subset
    have hS'_good : ∀ z (hz : z ∈ S'),
        W.eval z ≠ 0 ∧ regEval M z (t_of z) (hM_root z (hS'_sub hz)) ξ ≠ 0 := by
      intro z hz
      have hnot := (Finset.mem_sdiff.mp hz).2
      refine ⟨fun hW0 => hnot (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hS'_sub hz, hW0⟩)),
        fun hξ0 => hnot (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hS'_sub hz, hS'_sub hz, hξ0⟩))⟩
    have hS'_gt_n1 : L.card + 1 < S'.card := by omega
    have hS'_gt_B : B_thresh < S'.card := by omega
    have hS'_claim511 :
        ((L.card - k : ℕ) : ℝ) * (B_thresh : ℝ) <
          ((1 - δ) * (L.card : ℝ) - (k : ℝ)) * (S'.card : ℝ) := by
      have hcoef_pos : 0 < (1 - δ) * (L.card : ℝ) - (k : ℝ) := by
        by_contra hle; push Not at hle
        have hLHS0 : (0 : ℝ) ≤ ((L.card - k : ℕ) : ℝ) * (B_thresh : ℝ) := by positivity
        have hRHS0 : ((1 - δ) * (L.card : ℝ) - (k : ℝ)) * ((S_RH.card - DY ^ 2 * D : ℕ) : ℝ) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hle (Nat.cast_nonneg _)
        linarith
      have hgeR : ((S_RH.card - DY ^ 2 * D : ℕ) : ℝ) ≤ (S'.card : ℝ) := by exact_mod_cast hS'_card_ge
      exact hS_RH_claim511.trans_le (mul_le_mul_of_nonneg_left hgeR (le_of_lt hcoef_pos))
    have hLgood_ge : k ≤ (L.filter fun x =>
        B_thresh < (S'.filter fun z => lineWord u0 u1 z x = (Pz z).eval x).card).card :=
      double_count_good_points L S' u0 u1 Pz k B_thresh δ hkL
        (fun z hz => hPz_agree z (hS'_sub hz)) hS'_gt_B hS'_claim511
    obtain ⟨Ltop, hLtop_sub, hLtop_card⟩ := Finset.exists_subset_card_eq hLgood_ge
    let v0 : Polynomial F := Lagrange.interpolate Ltop id u0
    let v1 : Polynomial F := Lagrange.interpolate Ltop id u1
    have hv0_deg : v0.natDegree < k := by
      have hdeg := Lagrange.degree_interpolate_lt u0 (Set.injOn_id (Ltop : Set F))
      rw [hLtop_card] at hdeg
      by_cases h0 : v0 = 0
      · rw [h0, natDegree_zero]; exact hk
      · rw [degree_eq_natDegree h0] at hdeg; exact WithBot.coe_lt_coe.mp hdeg
    have hv1_deg : v1.natDegree < k := by
      have hdeg := Lagrange.degree_interpolate_lt u1 (Set.injOn_id (Ltop : Set F))
      rw [hLtop_card] at hdeg
      by_cases h0 : v1 = 0
      · rw [h0, natDegree_zero]; exact hk
      · rw [degree_eq_natDegree h0] at hdeg; exact WithBot.coe_lt_coe.mp hdeg
    -- Build `A_poly, B_poly ∈ (RegRing M)[V]` of degree `< k`.
    let eFn : ℕ → ℕ := fun t => if t = 0 then 0 else 2 * t - 1
    let eN : ℕ := eFn N
    let v0s := v0.comp (X + C x0)
    let v1s := v1.comp (X + C x0)
    let A_poly : Polynomial (RegRing M) :=
      ∑ t ∈ Finset.range k,
        C (β (q0 * t) * (regOfZ M W) ^ (N - q0 * t) * ξ ^ (eN - eFn (q0 * t))) * X ^ t
    let B_poly : Polynomial (RegRing M) :=
      ∑ t ∈ Finset.range k,
        C (regOfZ M (C (v0s.coeff t ^ q0) + C (v1s.coeff t ^ q0) * X ^ q0) *
          (regOfZ M W) ^ (N + 1) * ξ ^ eN) * X ^ t
    have hAB_eval : ∀ x : F,
        (A_poly - B_poly).eval (regOfZ M (C ((x - x0) ^ q0))) =
          (∑ t ∈ Finset.range k,
            β (q0 * t) * (regOfZ M W) ^ (N - q0 * t) * ξ ^ (eN - eFn (q0 * t)) *
              regOfZ M (C (((x - x0) ^ q0) ^ t))) -
            regOfZ M (C (v0.eval x ^ q0) + C (v1.eval x ^ q0) * X ^ q0) *
              (regOfZ M W) ^ (N + 1) * ξ ^ eN := by
      intro x
      rw [eval_sub, eval_finset_sum, eval_finset_sum]
      congr 1
      · refine Finset.sum_congr rfl fun t _ => by
          rw [eval_mul, eval_C, eval_pow, eval_X]
          congr 1
          rw [← map_pow, ← C_pow]
      · have hsum_eq :
            (∑ t ∈ Finset.range k,
              (C (regOfZ M (C (v0s.coeff t ^ q0) + C (v1s.coeff t ^ q0) * X ^ q0) *
                (regOfZ M W) ^ (N + 1) * ξ ^ eN) * X ^ t).eval (regOfZ M (C ((x - x0) ^ q0)))) =
              regOfZ M (C (∑ t ∈ Finset.range k, v0s.coeff t ^ q0 * ((x - x0) ^ q0) ^ t) +
                C (∑ t ∈ Finset.range k, v1s.coeff t ^ q0 * ((x - x0) ^ q0) ^ t) * X ^ q0) *
                (regOfZ M W) ^ (N + 1) * ξ ^ eN := by
          have hlhs : ∀ t ∈ Finset.range k,
              (C (regOfZ M (C (v0s.coeff t ^ q0) + C (v1s.coeff t ^ q0) * X ^ q0) *
                (regOfZ M W) ^ (N + 1) * ξ ^ eN) * X ^ t).eval (regOfZ M (C ((x - x0) ^ q0))) =
                regOfZ M (C (v0s.coeff t ^ q0) + C (v1s.coeff t ^ q0) * X ^ q0) *
                  (regOfZ M W) ^ (N + 1) * ξ ^ eN * regOfZ M (C (((x - x0) ^ q0) ^ t)) := fun t _ => by
            rw [eval_mul, eval_C, eval_pow, eval_X]
            congr 1
            rw [← map_pow, ← C_pow]
          rw [Finset.sum_congr rfl hlhs]
          simp only [map_sum, map_add, map_mul, add_mul, Finset.sum_mul, Finset.sum_add_distrib]
          congr 1 <;> refine Finset.sum_congr rfl fun t _ => by ring
        exact hsum_eq.trans (by
          rw [← eval_pow_eq_shift_sum hq0 v0 hv0_deg x0 x,
            ← eval_pow_eq_shift_sum hq0 v1 hv1_deg x0 x])
    -- Helper: evaluate `∑ t ∈ range k, β (q0 * t) * ...` under `π_z` for any `z ∈ S'`.
    have hA_eval_z : ∀ (z : F) (hz : z ∈ S') (x : F),
        regEval M z (t_of z) (hM_root z (hS'_sub hz))
          (∑ t ∈ Finset.range k,
            β (q0 * t) * (regOfZ M W) ^ (N - q0 * t) * ξ ^ (eN - eFn (q0 * t)) *
              regOfZ M (C (((x - x0) ^ q0) ^ t))) =
          (W.eval z) ^ (N + 1) * (regEval M z (t_of z) (hM_root z (hS'_sub hz)) ξ) ^ eN *
            ((Pz z).eval x) ^ q0 := by
      intro z hz x
      have hz_RH := hS'_sub hz
      obtain ⟨hWz, hξz⟩ := hS'_good z hz
      set π := regEval M z (t_of z) (hM_root z hz_RH)
      rw [map_sum, eval_pow_eq_shift_sum hq0 (Pz z) (hPz_deg z hz_RH) x0 x, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t ht => ?_
      have htk : t < k := Finset.mem_range.mp ht
      have hqt_le : q0 * t ≤ N := Nat.mul_le_mul_left q0 (by omega)
      have he_le : eFn (q0 * t) ≤ eN := by
        dsimp only [eFn, eN]
        split_ifs with h1 h2
        · exact le_rfl
        · exact Nat.zero_le _
        · omega
        · omega
      -- Specialization of `β (q0 * t)` on `P_shift = ((Pz z).comp (X + C x0)) ^ q0`.
      set Psh : Polynomial F := ((Pz z).comp (X + C x0)) ^ q0
      have hPsh0 : Psh.coeff 0 = (Pz z).eval x0 ^ q0 := by
        simp [Psh, coeff_zero_eq_eval_zero, eval_pow, eval_comp]
      have hHz0 : (evalZ z H).eval (Psh.coeff 0) = 0 := by
        rw [hPsh0]; exact (hS_RH_vanish z hz_RH).2
      have ht_eq : W.eval z * Psh.coeff 0 = t_of z := by simp [t_of, hPsh0]
      have hπ_eq : ∀ hMz, regEval M z (W.eval z * Psh.coeff 0) hMz = π := fun _ =>
        regEval_congr ht_eq
      have hspec := hβ_spec z Psh N hHz0 hWz
        (by rw [hπ_eq]; exact hξz)
        (hRsh_vanish z hz_RH) (q0 * t) hqt_le
      rw [hπ_eq] at hspec
      have hspec' : π (β (q0 * t)) =
          (W.eval z) ^ (q0 * t + 1) * (π ξ) ^ eFn (q0 * t) * Psh.coeff (q0 * t) := hspec
      have hPsh_coeff : Psh.coeff (q0 * t) = (((Pz z).comp (X + C x0)).coeff t) ^ q0 :=
        coeff_pow_mul_eq hq0 ((Pz z).comp (X + C x0)) t
      rw [hPsh_coeff] at hspec'
      have hπW : π (regOfZ M W) = W.eval z := regEval_ofZ M z (t_of z) (hM_root z hz_RH) W
      have hπC : π (regOfZ M (C (((x - x0) ^ q0) ^ t))) = ((x - x0) ^ q0) ^ t := by
        rw [regEval_ofZ, eval_C]
      rw [map_mul, map_mul, map_mul, map_pow, map_pow, hπW, hπC, hspec']
      have hexpW : (q0 * t + 1) + (N - q0 * t) = N + 1 := by omega
      have hexpξ : eFn (q0 * t) + (eN - eFn (q0 * t)) = eN := Nat.add_sub_of_le he_le
      calc (W.eval z) ^ (q0 * t + 1) * (π ξ) ^ eFn (q0 * t) *
            ((Pz z).comp (X + C x0)).coeff t ^ q0 *
            (W.eval z) ^ (N - q0 * t) * (π ξ) ^ (eN - eFn (q0 * t)) * ((x - x0) ^ q0) ^ t
          = ((W.eval z) ^ (q0 * t + 1) * (W.eval z) ^ (N - q0 * t)) *
            ((π ξ) ^ eFn (q0 * t) * (π ξ) ^ (eN - eFn (q0 * t))) *
            (((Pz z).comp (X + C x0)).coeff t ^ q0 * ((x - x0) ^ q0) ^ t) := by ring
        _ = (W.eval z) ^ (N + 1) * (π ξ) ^ eN *
            (((Pz z).comp (X + C x0)).coeff t ^ q0 * ((x - x0) ^ q0) ^ t) := by
            rw [← pow_add, hexpW, ← pow_add, hexpξ]
    -- Step 7 (Claim 5.10): For every `x ∈ Ltop`, `(A_poly - B_poly).eval (C ((x - x0)^q0)) = 0` by Lemma A.1.
    have hAB_zero_top : ∀ x ∈ Ltop, (A_poly - B_poly).eval (regOfZ M (C ((x - x0) ^ q0))) = 0 := by
      intro x hx
      have hx_good := hLtop_sub hx
      have hSx_gt : B_thresh < (S'.filter fun z => lineWord u0 u1 z x = (Pz z).eval x).card :=
        (Finset.mem_filter.mp hx_good).2
      have hv0x : v0.eval x = u0 x := Lagrange.eval_interpolate_at_node u0 (Set.injOn_id _) hx
      have hv1x : v1.eval x = u1 x := Lagrange.eval_interpolate_at_node u1 (Set.injOn_id _) hx
      set diffO : RegRing M := (A_poly - B_poly).eval (regOfZ M (C ((x - x0) ^ q0)))
      -- Bound `dH * regWeight diffO ≤ B_thresh`.
      have hdiff_w : regWeight M hM wT diffO ≤ q0 + (N + 1) * w0 + eN * M_ξ := by
        rw [show diffO = _ from hAB_eval x]
        have hW_pow_w : ∀ n, regWeight M hM wT ((regOfZ M W) ^ n) ≤ n * w0 := fun n => by
          refine (regWeight_pow_le M hM hM_deg_pos hMw' _ n).trans ?_
          rw [regWeight_ofZ M hM hM_deg_pos]
          exact Nat.mul_le_mul_left n hW_deg_le
        have hξ_pow_w : ∀ n, regWeight M hM wT (ξ ^ n) ≤ n * M_ξ := fun n =>
          (regWeight_pow_le M hM hM_deg_pos hMw' ξ n).trans
            (Nat.mul_le_mul_left n (by simpa [M_ξ, hRsh_deg] using hξ_w))
        refine (regWeight_sub_le M hM wT _ _).trans (max_le ?_ ?_)
        · refine regWeight_sum_le M hM wT _ _ _ fun t ht => ?_
          have htk : t < k := Finset.mem_range.mp ht
          have hqt_le : q0 * t ≤ N := Nat.mul_le_mul_left q0 (by omega)
          have he_le : eFn (q0 * t) ≤ eN := by
            dsimp only [eFn, eN]; split_ifs <;> omega
          have hw1 := regWeight_mul_le M hM hMw'
            (β (q0 * t) * (regOfZ M W) ^ (N - q0 * t) * ξ ^ (eN - eFn (q0 * t)))
            (regOfZ M (C (((x - x0) ^ q0) ^ t)))
          rw [regWeight_ofZ M hM hM_deg_pos, natDegree_C, add_zero] at hw1
          have hw2 := regWeight_mul_le M hM hMw'
            (β (q0 * t) * (regOfZ M W) ^ (N - q0 * t)) (ξ ^ (eN - eFn (q0 * t)))
          have hw3 := regWeight_mul_le M hM hMw'
            (β (q0 * t)) ((regOfZ M W) ^ (N - q0 * t))
          have hwβ : regWeight M hM wT (β (q0 * t)) ≤
              q0 + (q0 * t + 1) * w0 + eFn (q0 * t) * M_ξ := by
            simpa [M_ξ, eFn, hRsh_deg] using hβ_w (q0 * t)
          have hwW := hW_pow_w (N - q0 * t)
          have hwξ := hξ_pow_w (eN - eFn (q0 * t))
          have hsumW : (q0 * t + 1) * w0 + (N - q0 * t) * w0 = (N + 1) * w0 := by
            rw [← add_mul]; congr 1; omega
          have hsumξ : eFn (q0 * t) * M_ξ + (eN - eFn (q0 * t)) * M_ξ = eN * M_ξ := by
            rw [← add_mul, Nat.add_sub_of_le he_le]
          omega
        · have hw1 := regWeight_mul_le M hM hMw'
            (regOfZ M (C (v0.eval x ^ q0) + C (v1.eval x ^ q0) * X ^ q0) * (regOfZ M W) ^ (N + 1))
            (ξ ^ eN)
          have hw2 := regWeight_mul_le M hM hMw'
            (regOfZ M (C (v0.eval x ^ q0) + C (v1.eval x ^ q0) * X ^ q0))
            ((regOfZ M W) ^ (N + 1))
          rw [regWeight_ofZ M hM hM_deg_pos] at hw2
          have hlin_deg : (C (v0.eval x ^ q0) + C (v1.eval x ^ q0) * X ^ q0).natDegree ≤ q0 := by
            refine (natDegree_add_le _ _).trans (max_le (by simp) ?_)
            exact natDegree_C_mul_X_pow_le _ q0
          have hwW := hW_pow_w (N + 1)
          have hwξ := hξ_pow_w eN
          omega
      have hcard_gt : M.natDegree * regWeight M hM wT diffO <
          (S'.filter fun z => lineWord u0 u1 z x = (Pz z).eval x).card := by
        rw [hM_deg]
        have hq0dH_le : dH * q0 ≤ D_H := by
          have h1 := le_wdeg_of_coeff_ne_zero (w := q0) (P := H) (i := dH) hW_ne
          have h2 : q0 * dH = dH * q0 := mul_comm q0 dH
          omega
        have htot_le : dH * (q0 + (N + 1) * w0 + eN * M_ξ) ≤ B_thresh :=
          higher_weight_bound hk hq0.pos hd2_R hH_deg hdH_le_d hR_deg_le hDH_le_D hq0dH_le
        have hstep1 : dH * regWeight M hM wT diffO ≤ dH * (q0 + (N + 1) * w0 + eN * M_ξ) :=
          Nat.mul_le_mul_left dH hdiff_w
        exact (hstep1.trans htot_le).trans_lt hSx_gt
      -- Apply BCIKS Lemma A.1 (`reg_eq_zero_of_card_eval_gt`) on `S'_x`.
      set S'_x := S'.filter fun z => lineWord u0 u1 z x = (Pz z).eval x
      have hroot_Sx : ∀ z ∈ S'_x, (evalZ z M).eval (t_of z) = 0 :=
        fun z hz => hM_root z (hS'_sub (Finset.mem_filter.mp hz).1)
      have hzero_Sx : ∀ z (hz : z ∈ S'_x),
          regEval M z (t_of z) (hroot_Sx z hz) diffO = 0 := by
        intro z hz
        have hzS' : z ∈ S' := (Finset.mem_filter.mp hz).1
        have hz_agree : lineWord u0 u1 z x = (Pz z).eval x := (Finset.mem_filter.mp hz).2
        rw [show diffO = _ from hAB_eval x, map_sub]
        have hA_z := hA_eval_z z hzS' x
        rw [hA_z]
        simp only [map_mul, map_pow, regEval_ofZ, eval_add, eval_mul, eval_C, eval_pow, eval_X,
          hv0x, hv1x]
        rw [← mul_pow, mul_comm (u1 x) z, ← hq0.add_pow_field (u0 x) (z * u1 x)]
        change (W.eval z) ^ (N + 1) * (regEval M z (t_of z) (hroot_Sx z hz) ξ) ^ eN *
            ((Pz z).eval x) ^ q0 -
          (lineWord u0 u1 z x) ^ q0 * (W.eval z) ^ (N + 1) *
            (regEval M z (t_of z) (hroot_Sx z hz) ξ) ^ eN = 0
        rw [hz_agree]; ring
      exact reg_eq_zero_of_card_eval_gt M hM hM_deg_pos hM_irr hMw'
        diffO S'_x t_of hroot_Sx hzero_Sx hcard_gt
    -- Since `RegRing M` is an integral domain, `deg (A_poly - B_poly) < k`, and `S'` is nonempty
    -- (so `c ↦ regOfZ M (C c)` is injective), `A_poly = B_poly`.
    have hS'_ne : S'.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨z0, hz0⟩ := hS'_ne
    have hF_inj : Function.Injective (fun c : F => regOfZ M (C c)) := by
      intro a b hab
      have h1 := congrArg (regEval M z0 (t_of z0) (hM_root z0 (hS'_sub hz0))) hab
      simpa using h1
    have hAB_eq : A_poly = B_poly := by
      have hdeg_lt : (A_poly - B_poly).natDegree < k := by
        refine (natDegree_sub_le _ _).trans_lt (max_lt ?_ ?_)
        · refine (natDegree_sum_le _ _).trans_lt ?_
          rw [Finset.fold_max_lt]; refine ⟨hk, fun t ht => ?_⟩
          exact (natDegree_C_mul_X_pow_le _ t).trans_lt (Finset.mem_range.mp ht)
        · refine (natDegree_sum_le _ _).trans_lt ?_
          rw [Finset.fold_max_lt]; refine ⟨hk, fun t ht => ?_⟩
          exact (natDegree_C_mul_X_pow_le _ t).trans_lt (Finset.mem_range.mp ht)
      by_contra hne
      have hsub_ne : A_poly - B_poly ≠ 0 := sub_ne_zero.mpr hne
      let pts : Finset (RegRing M) := Ltop.image fun x => regOfZ M (C ((x - x0) ^ q0))
      have hpts_card : pts.card = k := by
        rw [Finset.card_image_of_injective Ltop, hLtop_card]
        intro a b hab
        have h1 : (a - x0) ^ q0 = (b - x0) ^ q0 := hF_inj hab
        exact sub_left_inj.mp (hq0.pow_injective h1)
      have hsub_roots : pts.val ⊆ (A_poly - B_poly).roots := by
        intro r hr
        rcases Finset.mem_image.mp hr with ⟨x, hx, rfl⟩
        rw [mem_roots hsub_ne, IsRoot.def]
        exact hAB_zero_top x hx
      have hle : k ≤ (A_poly - B_poly).natDegree := by
        calc k = pts.card := hpts_card.symm
          _ ≤ (A_poly - B_poly).roots.card :=
              Multiset.card_le_card (Finset.val_le_iff_val_subset.mpr hsub_roots)
          _ ≤ (A_poly - B_poly).natDegree := card_roots' _
      omega
    -- Deduce `(Pz z).eval x = v0.eval x + z * v1.eval x` for all `z ∈ S'` and `x ∈ L`.
    have hlin : ∀ z ∈ S', ∀ x ∈ L, (Pz z).eval x = v0.eval x + z * v1.eval x := by
      intro z hz x _
      obtain ⟨hWz, hξz⟩ := hS'_good z hz
      let π := regEval M z (t_of z) (hM_root z (hS'_sub hz))
      have h0 : π ((A_poly - B_poly).eval (regOfZ M (C ((x - x0) ^ q0)))) = 0 := by
        rw [hAB_eq, sub_self, eval_zero, map_zero]
      rw [hAB_eval x, map_sub] at h0
      have hA_z := hA_eval_z z hz x
      dsimp only [π] at h0
      rw [hA_z] at h0
      simp only [map_mul, map_pow, regEval_ofZ, eval_add, eval_mul, eval_C, eval_pow, eval_X] at h0
      rw [← mul_pow, mul_comm (v1.eval x) z, ← hq0.add_pow_field (v0.eval x) (z * v1.eval x)] at h0
      have hden_ne : (W.eval z) ^ (N + 1) * (π ξ) ^ eN ≠ 0 :=
        mul_ne_zero (pow_ne_zero _ hWz) (pow_ne_zero _ hξz)
      have h1 : ((W.eval z) ^ (N + 1) * (π ξ) ^ eN) *
          ((Pz z).eval x ^ q0 - (v0.eval x + z * v1.eval x) ^ q0) = 0 := by
        linear_combination h0
      have hpow_eq : (Pz z).eval x ^ q0 = (v0.eval x + z * v1.eval x) ^ q0 :=
        sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hden_ne)
      exact hq0.pow_injective hpow_eq
    exact double_count_shared_agreement L S' u0 u1 Pz v0 v1 k δ hδ0 hv0_deg hv1_deg hS'_gt_n1
      (fun z hz => hPz_agree z (hS'_sub hz)) hlin

/-- **BCIKS Steps 5, 7, 8 (unified for `d = 1` and `d ≥ 2`, `q0 = 1` and `q0 = p^f`)**:
Given the good starting point `x0` and factor pair `(R, H)` with large `S_RH`, lifts `H`
via `linear_hensel_lift` (`d = 1`) or `higher_hensel_lift` (`d ≥ 2`), applies Lemma A.1
on `k` well-covered domain points, interpolates `(v0, v1)`, and concludes correlated agreement. -/
theorem lift_to_correlated_agreement [DecidableEq F]
    (L : Finset F) (k : ℕ) (hk : 0 < k) (hkL : k < L.card)
    (u0 u1 : F → F) (δ : ℝ) (hδ0 : 0 ≤ δ)
    (DY D : ℕ) (hDY : 1 ≤ DY)
    (x0 : F) (q0 : ℕ) (hq0 : isCharPow F q0)
    (R : Polynomial (Polynomial (Polynomial F))) (H : Polynomial (Polynomial F))
    (S_RH : Finset F) (Pz : F → Polynomial F)
    (hR_deg_pos : 1 ≤ R.natDegree)
    (hR_deg_le : q0 * R.natDegree ≤ DY)
    (hR_wdeg : ∀ j i, (R.coeff j).coeff i ≠ 0 → ((R.coeff j).coeff i).natDegree + q0 * j ≤ D)
    (hR0_deg : (evalX_Y x0 R).natDegree = R.natDegree)
    (hR0_res : (evalX_Y x0 R).resultant (evalX_Y x0 R).derivative R.natDegree R.derivative.natDegree ≠ 0)
    (hH_irr : Irreducible H) (hH_deg : 1 ≤ H.natDegree) (hH_dvd : H ∣ evalX_Y x0 R)
    (hPz_deg : ∀ z ∈ S_RH, (Pz z).natDegree < k)
    (hPz_agree : ∀ z ∈ S_RH,
      ((L.filter fun x => lineWord u0 u1 z x = (Pz z).eval x).card : ℝ) ≥
        (1 - δ) * (L.card : ℝ))
    (hS_RH_vanish : ∀ z ∈ S_RH,
      evalY ((Pz z) ^ q0) (evalZ_Y z R) = 0 ∧
      (evalZ z H).eval ((Pz z).eval x0 ^ q0) = 0)
    (hS_RH_big : DY ^ 2 * D + L.card + 1 < S_RH.card)
    (hS_RH_B : (2 * k - 1) * DY ^ 2 * D < S_RH.card - DY ^ 2 * D)
    (hS_RH_claim511 :
      ((L.card - k : ℕ) : ℝ) * (((2 * k - 1) * DY ^ 2 * D : ℕ) : ℝ) <
        ((1 - δ) * (L.card : ℝ) - (k : ℝ)) * ((S_RH.card - DY ^ 2 * D : ℕ) : ℝ)) :
    pairCorrelatedAgreement L k δ u0 u1 := by
  by_cases hd1 : R.natDegree = 1
  · exact lift_linear_case L k hk hkL u0 u1 δ hδ0 DY D hDY x0 q0 hq0 R S_RH Pz
      hd1 hR_deg_le hR_wdeg hR0_deg hPz_deg hPz_agree (fun z hz => (hS_RH_vanish z hz).1)
      hS_RH_big hS_RH_B hS_RH_claim511
  · exact lift_higher_case L k hk hkL u0 u1 δ hδ0 DY D x0 q0 hq0 R H S_RH Pz
      (by omega) hR_deg_le hR_wdeg hR0_deg hR0_res hH_irr hH_deg hH_dvd
      hPz_deg hPz_agree hS_RH_vanish hS_RH_big hS_RH_B hS_RH_claim511

end LiftToLinearWord

section JohnsonCorrelatedAgreement

variable {F : Type*} [Field F]

/-- When `L.card ≤ k` and `0 ≤ δ`, every pair of words on `L` has exact correlated
agreement on all of `L` via Lagrange interpolation. -/
private lemma pairCorrelatedAgreement_of_card_le [DecidableEq F]
    (L : Finset F) (k : ℕ) (hk : 0 < k) (hLk : L.card ≤ k)
    (δ : ℝ) (hδ0 : 0 ≤ δ) (u0 u1 : F → F) :
    pairCorrelatedAgreement L k δ u0 u1 := by
  let p : Polynomial F := Lagrange.interpolate L id u0
  let q : Polynomial F := Lagrange.interpolate L id u1
  have hp : p.natDegree < k := by
    by_cases h0 : p = 0
    · rw [h0, natDegree_zero]; exact hk
    · have hdeg := Lagrange.degree_interpolate_lt u0 (Set.injOn_id (L : Set F))
      rw [degree_eq_natDegree h0] at hdeg
      exact (WithBot.coe_lt_coe.mp hdeg).trans_le hLk
  have hq : q.natDegree < k := by
    by_cases h0 : q = 0
    · rw [h0, natDegree_zero]; exact hk
    · have hdeg := Lagrange.degree_interpolate_lt u1 (Set.injOn_id (L : Set F))
      rw [degree_eq_natDegree h0] at hdeg
      exact (WithBot.coe_lt_coe.mp hdeg).trans_le hLk
  refine ⟨L, p, q, Finset.Subset.rfl, hp, hq, ?_, ?_⟩
  · have hn0 : (0 : ℝ) ≤ (L.card : ℝ) := Nat.cast_nonneg _
    nlinarith
  · intro x hx
    exact ⟨(Lagrange.eval_interpolate_at_node u0 (Set.injOn_id _) hx).symm,
      (Lagrange.eval_interpolate_at_node u1 (Set.injOn_id _) hx).symm⟩

/-- When `0 < L.card` and `δ < 0`, no word is `δ`-close to `RS[L, k]`. -/
private lemma closeLineChallenges_eq_empty_of_neg [Fintype F] [DecidableEq F]
    (L : Finset F) (hL : 0 < L.card) (k : ℕ) (δ : ℝ) (hδ : δ < 0) (u0 u1 : F → F) :
    closeLineChallenges L k δ u0 u1 = ∅ := by
  classical
  rw [Finset.eq_empty_iff_forall_notMem]
  intro z hz
  simp only [closeLineChallenges, Finset.mem_filter, Finset.mem_univ, true_and, rsClose] at hz
  rcases hz with ⟨p, _, hcard⟩
  have hle : ((L.filter fun x => lineWord u0 u1 z x = p.eval x).card : ℝ) ≤ (L.card : ℝ) := by
    exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
  have hn_pos : (0 : ℝ) < (L.card : ℝ) := Nat.cast_pos.mpr hL
  nlinarith

/-- Part 1 of the numerical margins for BCIKS Theorem 5.1: shows `D < Scard`,
`2 * DY * DX_max < Scard`, and `(9 / 2) * Base < S_RH_card`. -/
private lemma bciks_thm51_margins_part1
    {n k m DY D DX_max Scard : ℕ}
    (hk : 0 < k) (hkn : k < n) (hm : 3 ≤ m)
    (hDY : (DY : ℝ) ≤ (m : ℝ) / Real.sqrt ((k : ℝ) / n))
    (hD : (D : ℝ) < ((m : ℝ) + 1 / 2) ^ 3 * (n : ℝ) / (6 * Real.sqrt ((k : ℝ) / n)))
    (hDX : (DX_max : ℝ) < ((m : ℝ) + 1 / 2) * Real.sqrt ((k : ℝ) / n) * (n : ℝ))
    (hS : ((m : ℝ) + 1 / 2) ^ 7 * (n : ℝ) ^ 2 /
        (3 * ((k : ℝ) / n) * Real.sqrt ((k : ℝ) / n)) < (Scard : ℝ)) :
    D < Scard ∧
    2 * DY * DX_max < Scard ∧
    (∀ S_RH_card : ℕ, 1 ≤ DY → Scard - D ≤ DY * S_RH_card →
      (9 / 2 : ℝ) * ((m : ℝ) ^ 2 * ((m : ℝ) + 1 / 2) ^ 3 * (n : ℝ) ^ 2 /
        (3 * ((k : ℝ) / n))) < (S_RH_card : ℝ)) := by
  set ρ : ℝ := (k : ℝ) / (n : ℝ)
  set sρ : ℝ := Real.sqrt ρ
  set M : ℝ := (m : ℝ) + 1 / 2
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
  have hk_lt_n : (k : ℝ) < (n : ℝ) := by exact_mod_cast hkn
  have hρ_pos : 0 < ρ := div_pos hk_pos hn_pos
  have hρ_lt1 : ρ < 1 := (div_lt_one hn_pos).mpr hk_lt_n
  have hsρ_pos : 0 < sρ := Real.sqrt_pos.mpr hρ_pos
  have hsρ_sq : sρ ^ 2 = ρ := Real.sq_sqrt hρ_pos.le
  have hsρ_lt1 : sρ < 1 := by nlinarith only [hsρ_sq, hsρ_pos, hρ_lt1]
  have hm_ge3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hM_ge : (7 / 2 : ℝ) ≤ M := by simp only [M]; linarith
  have hM_pos : 0 < M := by linarith
  have hm_lt_M : (m : ℝ) < M := by simp only [M]; linarith
  set T : ℝ := M ^ 7 * (n : ℝ) ^ 2 / (3 * ρ * sρ)
  have hM2 : (12 : ℝ) ≤ M ^ 2 := by nlinarith only [hM_ge]
  have hM4 : (144 : ℝ) ≤ M ^ 4 := by nlinarith only [hM2]
  have hM5 : (500 : ℝ) ≤ M ^ 5 := by nlinarith only [hM_ge, hM4]
  have hD_lt_T10 : (D : ℝ) < T / 10 := by
    have hD_le : M ^ 3 * (n : ℝ) / (6 * sρ) ≤ T / 10 := by
      simp only [T]
      rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have hpos : 0 ≤ M ^ 3 * (n : ℝ) * sρ := by positivity
      have h1 : 30 * ρ ≤ 6 * M ^ 4 * (n : ℝ) := by
        have : 30 * ρ ≤ 30 := by nlinarith only [hρ_lt1]
        have : 30 ≤ 6 * M ^ 4 * (n : ℝ) := by nlinarith only [hM4, hn_ge2]
        linarith
      calc M ^ 3 * (n : ℝ) * (3 * ρ * sρ * 10)
          = (M ^ 3 * (n : ℝ) * sρ) * (30 * ρ) := by ring
        _ ≤ (M ^ 3 * (n : ℝ) * sρ) * (6 * M ^ 4 * (n : ℝ)) :=
            mul_le_mul_of_nonneg_left h1 hpos
        _ = M ^ 7 * (n : ℝ) ^ 2 * (6 * sρ) := by ring
    exact hD.trans_le hD_le
  have hD_lt_S : D < Scard := by
    have hT_pos : 0 < T := by positivity
    have : (D : ℝ) < (Scard : ℝ) := by linarith
    exact_mod_cast this
  have h2DYDX_lt_S : 2 * DY * DX_max < Scard := by
    have h1 : (2 * (DY : ℝ) * (DX_max : ℝ)) ≤ 2 * ((m : ℝ) / sρ) * (M * sρ * (n : ℝ)) := by
      have hmul := mul_le_mul hDY hDX.le (Nat.cast_nonneg DX_max) (by positivity)
      linarith
    have h2 : 2 * ((m : ℝ) / sρ) * (M * sρ * (n : ℝ)) = 2 * (m : ℝ) * M * (n : ℝ) := by
      field_simp [hsρ_pos.ne']
    have h3 : 2 * (m : ℝ) * M * (n : ℝ) ≤ T := by
      simp only [T]
      rw [le_div_iff₀ (by positivity)]
      have hρsρ : 3 * ρ * sρ ≤ 3 := by nlinarith only [hρ_pos, hρ_lt1, hsρ_pos, hsρ_lt1]
      have hpos : 0 ≤ M ^ 2 * (n : ℝ) := by positivity
      have hmle : 2 * (m : ℝ) * M * (n : ℝ) ≤ 2 * M ^ 2 * (n : ℝ) := by
        have : 0 ≤ M * (n : ℝ) := by positivity
        nlinarith only [hm_lt_M, this]
      have h6 : 6 ≤ M ^ 5 * (n : ℝ) := by nlinarith only [hM5, hn_ge2]
      calc 2 * (m : ℝ) * M * (n : ℝ) * (3 * ρ * sρ)
          ≤ (2 * M ^ 2 * (n : ℝ)) * 3 :=
            mul_le_mul hmle hρsρ (by positivity) (by positivity)
        _ = (M ^ 2 * (n : ℝ)) * 6 := by ring
        _ ≤ (M ^ 2 * (n : ℝ)) * (M ^ 5 * (n : ℝ)) :=
            mul_le_mul_of_nonneg_left h6 hpos
        _ = M ^ 7 * (n : ℝ) ^ 2 := by ring
    have hltR : ((2 * DY * DX_max : ℕ) : ℝ) < (Scard : ℝ) := by
      push_cast; linarith
    exact_mod_cast hltR
  refine ⟨hD_lt_S, h2DYDX_lt_S, fun S_RH_card _ hSRH_mul => ?_⟩
  set Base : ℝ := (m : ℝ) ^ 2 * M ^ 3 * (n : ℝ) ^ 2 / (3 * ρ)
  have hBase_pos : 0 < Base := by positivity
  have hsubR : ((Scard - D : ℕ) : ℝ) = (Scard : ℝ) - (D : ℝ) := Nat.cast_sub hD_lt_S.le
  have hmulR : (Scard : ℝ) - (D : ℝ) ≤ (DY : ℝ) * (S_RH_card : ℝ) := by
    rw [← hsubR]; exact_mod_cast hSRH_mul
  have hSD_gt : (9 / 10 : ℝ) * T < (Scard : ℝ) - (D : ℝ) := by linarith
  have hSRH_ge : (9 / 10 : ℝ) * T / ((m : ℝ) / sρ) < (S_RH_card : ℝ) := by
    have h1 : (9 / 10 : ℝ) * T < ((m : ℝ) / sρ) * (S_RH_card : ℝ) := by
      have hmul2 := mul_le_mul_of_nonneg_right hDY (Nat.cast_nonneg S_RH_card)
      linarith
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have hM4_gt : 5 * (m : ℝ) ^ 3 < M ^ 4 := by
    have h1 : M ^ 4 = (m : ℝ) ^ 4 + 2 * (m : ℝ) ^ 3 + (3 / 2) * (m : ℝ) ^ 2 +
        (1 / 2) * (m : ℝ) + 1 / 16 := by simp only [M]; ring
    have hm2 : 0 ≤ (m : ℝ) ^ 2 := by positivity
    have hm3 : 3 * (m : ℝ) ^ 3 ≤ (m : ℝ) ^ 4 := by
      have : (m : ℝ) ^ 4 = (m : ℝ) * (m : ℝ) ^ 3 := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right hm_ge3 (by positivity)
    linarith
  have hsimp : (9 / 10 : ℝ) * T / ((m : ℝ) / sρ) = (9 / 10 : ℝ) * (M ^ 4 / (m : ℝ) ^ 3) * Base := by
    simp only [T, Base]
    field_simp [hρ_pos.ne', hsρ_pos.ne', hm_pos.ne']
  have h5lt : (5 : ℝ) < M ^ 4 / (m : ℝ) ^ 3 := (lt_div_iff₀ (pow_pos hm_pos 3)).mpr hM4_gt
  nlinarith only [hSRH_ge, hsimp, h5lt, hBase_pos]

/-- Part 2 of the numerical margins for BCIKS Theorem 5.1: deduces the three
cardinality bounds required by `lift_to_correlated_agreement` from `(9 / 2) * Base < S_RH_card`. -/
private lemma bciks_thm51_margins_part2
    {n k m DY D S_RH_card : ℕ} {δ : ℝ}
    (hk : 0 < k) (hkn : k < n) (hm : 3 ≤ m) (hDY1 : 1 ≤ DY)
    (hδ : δ ≤ 1 - Real.sqrt ((k : ℝ) / n) - Real.sqrt ((k : ℝ) / n) / (2 * (m : ℝ)))
    (hDY : (DY : ℝ) ≤ (m : ℝ) / Real.sqrt ((k : ℝ) / n))
    (hD : (D : ℝ) < ((m : ℝ) + 1 / 2) ^ 3 * (n : ℝ) / (6 * Real.sqrt ((k : ℝ) / n)))
    (hSRH_gt : (9 / 2 : ℝ) * ((m : ℝ) ^ 2 * ((m : ℝ) + 1 / 2) ^ 3 * (n : ℝ) ^ 2 /
      (3 * ((k : ℝ) / n))) < (S_RH_card : ℝ)) :
    DY ^ 2 * D + n + 1 < S_RH_card ∧
    (2 * k - 1) * DY ^ 2 * D < S_RH_card - DY ^ 2 * D ∧
    ((n - k : ℕ) : ℝ) * (((2 * k - 1) * DY ^ 2 * D : ℕ) : ℝ) <
      ((1 - δ) * (n : ℝ) - (k : ℝ)) * ((S_RH_card - DY ^ 2 * D : ℕ) : ℝ) := by
  set ρ : ℝ := (k : ℝ) / (n : ℝ)
  set sρ : ℝ := Real.sqrt ρ
  set M : ℝ := (m : ℝ) + 1 / 2
  set Base : ℝ := (m : ℝ) ^ 2 * M ^ 3 * (n : ℝ) ^ 2 / (3 * ρ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
  have hk_lt_n : (k : ℝ) < (n : ℝ) := by exact_mod_cast hkn
  have hρ_pos : 0 < ρ := div_pos hk_pos hn_pos
  have hρ_lt1 : ρ < 1 := (div_lt_one hn_pos).mpr hk_lt_n
  have hsρ_pos : 0 < sρ := Real.sqrt_pos.mpr hρ_pos
  have hsρ_sq : sρ ^ 2 = ρ := Real.sq_sqrt hρ_pos.le
  have hsρ_lt1 : sρ < 1 := by nlinarith only [hsρ_sq, hsρ_pos, hρ_lt1]
  have hm_ge3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hM_ge : (7 / 2 : ℝ) ≤ M := by simp only [M]; linarith
  have hM2 : (12 : ℝ) ≤ M ^ 2 := by nlinarith only [hM_ge]
  have hM3 : (40 : ℝ) ≤ M ^ 3 := by nlinarith only [hM_ge, hM2]
  have hk_eq : ρ * (n : ℝ) = (k : ℝ) := div_mul_cancel₀ _ hn_pos.ne'
  have hsρn_ge1 : 1 ≤ sρ * (n : ℝ) := by
    have hsq : (sρ * (n : ℝ)) ^ 2 = (k : ℝ) * (n : ℝ) := by
      rw [mul_pow, hsρ_sq, ← hk_eq]; ring
    have hkn1 : (1 : ℝ) ≤ (k : ℝ) * (n : ℝ) := by
      have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      nlinarith only [this, hn_ge2]
    nlinarith only [hsq, hkn1, mul_pos hsρ_pos hn_pos]
  have hsρn_DY2D : sρ * (n : ℝ) * ((DY ^ 2 * D : ℕ) : ℝ) < (1 / 2 : ℝ) * Base := by
    have hDY2 : ((DY : ℝ) ^ 2) ≤ (m : ℝ) ^ 2 / ρ := by
      have h1 := pow_le_pow_left₀ (Nat.cast_nonneg DY) hDY 2
      rwa [div_pow, hsρ_sq] at h1
    have hDY2_pos : 0 < (DY : ℝ) ^ 2 := by
      have : (0 : ℝ) < (DY : ℝ) := Nat.cast_pos.mpr (by omega)
      positivity
    have hmul : (DY : ℝ) ^ 2 * (D : ℝ) < ((m : ℝ) ^ 2 / ρ) * (M ^ 3 * (n : ℝ) / (6 * sρ)) :=
      (mul_lt_mul_of_pos_left hD hDY2_pos).trans_le
        (mul_le_mul_of_nonneg_right hDY2 (by positivity))
    have hstep := mul_lt_mul_of_pos_left hmul (mul_pos hsρ_pos hn_pos)
    have hrhs_eq : sρ * (n : ℝ) * (((m : ℝ) ^ 2 / ρ) * (M ^ 3 * (n : ℝ) / (6 * sρ))) =
        (1 / 2 : ℝ) * Base := by
      simp only [Base]
      field_simp [hρ_pos.ne', hsρ_pos.ne']
      ring
    have hcast : ((DY ^ 2 * D : ℕ) : ℝ) = (DY : ℝ) ^ 2 * (D : ℝ) := by push_cast; ring
    rw [hcast]
    linarith
  have hDY2D_lt : ((DY ^ 2 * D : ℕ) : ℝ) < (1 / 2 : ℝ) * Base := by
    have h0 : (0 : ℝ) ≤ ((DY ^ 2 * D : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith only [hsρn_ge1, hsρn_DY2D, h0]
  have hbig : DY ^ 2 * D + n + 1 < S_RH_card := by
    have hn1_lt_Base : (n : ℝ) + 1 < Base := by
      simp only [Base]
      rw [lt_div_iff₀ (by positivity)]
      have hm2 : (9 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith only [hm_ge3]
      have hm2M3 : (300 : ℝ) ≤ (m : ℝ) ^ 2 * M ^ 3 := by nlinarith only [hm2, hM3]
      have h1 : ((n : ℝ) + 1) * (3 * ρ) ≤ (2 * (n : ℝ)) * 3 :=
        mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
      have h2 : (2 * (n : ℝ)) * 3 < 300 * (n : ℝ) ^ 2 := by nlinarith only [hn_ge2]
      have h3 : 300 * (n : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 * M ^ 3 * (n : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right hm2M3 (by positivity)
      linarith
    have hltR : ((DY ^ 2 * D + n + 1 : ℕ) : ℝ) < (S_RH_card : ℝ) := by
      have hcast : ((DY ^ 2 * D + n + 1 : ℕ) : ℝ) = ((DY ^ 2 * D : ℕ) : ℝ) + (n : ℝ) + 1 := by
        push_cast; ring
      rw [hcast]; linarith
    exact_mod_cast hltR
  have hB : (2 * k - 1) * DY ^ 2 * D < S_RH_card - DY ^ 2 * D := by
    have h2k_le : ((2 * k - 1 : ℕ) : ℝ) * ((DY ^ 2 * D : ℕ) : ℝ) + ((DY ^ 2 * D : ℕ) : ℝ) ≤
        2 * sρ * (n : ℝ) * ((DY ^ 2 * D : ℕ) : ℝ) := by
      have h2k_eq : ((2 * k - 1 : ℕ) : ℝ) + 1 = 2 * (k : ℝ) := by
        have : 2 * k - 1 + 1 = 2 * k := by omega
        exact_mod_cast this
      have hk_lt_sρn : (k : ℝ) ≤ sρ * (n : ℝ) := by
        have hρ_le_sρ : ρ ≤ sρ := by nlinarith only [hsρ_sq, hsρ_pos, hsρ_lt1]
        rw [← hk_eq]
        exact mul_le_mul_of_nonneg_right hρ_le_sρ hn_pos.le
      have h0 : (0 : ℝ) ≤ ((DY ^ 2 * D : ℕ) : ℝ) := Nat.cast_nonneg _
      nlinarith only [h2k_eq, hk_lt_sρn, h0]
    have hsum_lt : (((2 * k - 1) * DY ^ 2 * D + DY ^ 2 * D : ℕ) : ℝ) < (S_RH_card : ℝ) := by
      have hcast : (((2 * k - 1) * DY ^ 2 * D + DY ^ 2 * D : ℕ) : ℝ) =
          ((2 * k - 1 : ℕ) : ℝ) * ((DY ^ 2 * D : ℕ) : ℝ) + ((DY ^ 2 * D : ℕ) : ℝ) := by
        push_cast; ring
      rw [hcast]; linarith
    have hsum_nat : (2 * k - 1) * DY ^ 2 * D + DY ^ 2 * D < S_RH_card := by exact_mod_cast hsum_lt
    omega
  have h511 : ((n - k : ℕ) : ℝ) * (((2 * k - 1) * DY ^ 2 * D : ℕ) : ℝ) <
      ((1 - δ) * (n : ℝ) - (k : ℝ)) * ((S_RH_card - DY ^ 2 * D : ℕ) : ℝ) := by
    have h1δ_ge : (sρ / 2) * ((n - k : ℕ) : ℝ) ≤ (1 - δ) * (n : ℝ) - (k : ℝ) := by
      rw [Nat.cast_sub hkn.le]
      have hsub_eq : (n : ℝ) - (k : ℝ) = (1 - ρ) * (n : ℝ) := by linarith
      have h1ρ : 1 - ρ = (1 - sρ) * (1 + sρ) := by rw [← hsρ_sq]; ring
      have hhalf : (1 - ρ) / 2 ≤ 1 - sρ := by nlinarith only [h1ρ, hsρ_lt1, hsρ_pos]
      have hδ' : sρ - ρ ≤ 1 - δ - ρ := by
        have hpos : 0 ≤ sρ / (2 * (m : ℝ)) := by positivity
        linarith
      have hkey : (sρ / 2) * (1 - ρ) ≤ 1 - δ - ρ := by
        have h1 : (sρ / 2) * (1 - ρ) ≤ sρ * (1 - sρ) := by nlinarith only [hhalf, hsρ_pos]
        have h2 : sρ * (1 - sρ) = sρ - ρ := by nlinarith only [hsρ_sq]
        linarith
      have hmul := mul_le_mul_of_nonneg_right hkey hn_pos.le
      rw [hsub_eq]
      calc (sρ / 2) * ((1 - ρ) * (n : ℝ)) = (sρ / 2) * (1 - ρ) * (n : ℝ) := by ring
        _ ≤ (1 - δ - ρ) * (n : ℝ) := hmul
        _ = (1 - δ) * (n : ℝ) - ρ * (n : ℝ) := by ring
        _ = (1 - δ) * (n : ℝ) - (k : ℝ) := by rw [hk_eq]
    have hnk_pos : (0 : ℝ) < ((n - k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hSsub_eq : ((S_RH_card - DY ^ 2 * D : ℕ) : ℝ) = (S_RH_card : ℝ) - ((DY ^ 2 * D : ℕ) : ℝ) :=
      Nat.cast_sub (by omega)
    have hSsub_gt : 4 * Base < ((S_RH_card - DY ^ 2 * D : ℕ) : ℝ) := by
      rw [hSsub_eq]; linarith
    have hLHS_lt : (((2 * k - 1) * DY ^ 2 * D : ℕ) : ℝ) < 2 * sρ * Base := by
      have h2k_le : ((2 * k - 1 : ℕ) : ℝ) ≤ 2 * (k : ℝ) := by
        have : 2 * k - 1 ≤ 2 * k := Nat.sub_le _ _
        exact_mod_cast this
      have hk_sρ : (k : ℝ) = sρ * (sρ * (n : ℝ)) := by
        rw [← hk_eq, ← hsρ_sq]; ring
      have h0 : (0 : ℝ) ≤ ((DY ^ 2 * D : ℕ) : ℝ) := Nat.cast_nonneg _
      have hstep : ((2 * k - 1 : ℕ) : ℝ) * ((DY ^ 2 * D : ℕ) : ℝ) ≤
          2 * sρ * (sρ * (n : ℝ) * ((DY ^ 2 * D : ℕ) : ℝ)) := by
        calc ((2 * k - 1 : ℕ) : ℝ) * ((DY ^ 2 * D : ℕ) : ℝ)
            ≤ 2 * (k : ℝ) * ((DY ^ 2 * D : ℕ) : ℝ) := mul_le_mul_of_nonneg_right h2k_le h0
          _ = 2 * sρ * (sρ * (n : ℝ) * ((DY ^ 2 * D : ℕ) : ℝ)) := by rw [hk_sρ]; ring
      have hcast : (((2 * k - 1) * DY ^ 2 * D : ℕ) : ℝ) =
          ((2 * k - 1 : ℕ) : ℝ) * ((DY ^ 2 * D : ℕ) : ℝ) := by push_cast; ring
      rw [hcast]
      have h2sρ := mul_lt_mul_of_pos_left hsρn_DY2D (by positivity : (0 : ℝ) < 2 * sρ)
      linarith
    have h1 : ((n - k : ℕ) : ℝ) * (((2 * k - 1) * DY ^ 2 * D : ℕ) : ℝ) <
        ((n - k : ℕ) : ℝ) * (2 * sρ * Base) :=
      mul_lt_mul_of_pos_left hLHS_lt hnk_pos
    have h2 : ((n - k : ℕ) : ℝ) * (2 * sρ * Base) =
        ((sρ / 2) * ((n - k : ℕ) : ℝ)) * (4 * Base) := by ring
    have h3 : ((sρ / 2) * ((n - k : ℕ) : ℝ)) * (4 * Base) <
        ((sρ / 2) * ((n - k : ℕ) : ℝ)) * ((S_RH_card - DY ^ 2 * D : ℕ) : ℝ) :=
      mul_lt_mul_of_pos_left hSsub_gt (by positivity)
    have h4 : ((sρ / 2) * ((n - k : ℕ) : ℝ)) * ((S_RH_card - DY ^ 2 * D : ℕ) : ℝ) ≤
        ((1 - δ) * (n : ℝ) - (k : ℝ)) * ((S_RH_card - DY ^ 2 * D : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_right h1δ_ge (Nat.cast_nonneg _)
    linarith
  exact ⟨hbig, hB, h511⟩

/-- **BCIKS Theorem 5.1** (correlated agreement over lines in the list-decoding regime,
parameterized by Guruswami–Sudan multiplicity `m ≥ 3`). -/
theorem bciks_theorem_5_1 [Fintype F] [DecidableEq F]
    (L : Finset F) (hL : 0 < L.card) (k : ℕ) (hk : 0 < k) (m : ℕ) (hm : 3 ≤ m)
    (δ : ℝ)
    (hδ : δ ≤ 1 - Real.sqrt ((k : ℝ) / L.card) -
      Real.sqrt ((k : ℝ) / L.card) / (2 * (m : ℝ)))
    (u0 u1 : F → F)
    (hS : ((1 + 1 / (2 * (m : ℝ))) ^ 7 * (m : ℝ) ^ 7 * (L.card : ℝ) ^ 2) /
        (3 * ((k : ℝ) / L.card) * Real.sqrt ((k : ℝ) / L.card)) <
      ((closeLineChallenges L k δ u0 u1).card : ℝ)) :
    pairCorrelatedAgreement L k δ u0 u1 := by
  classical
  set n : ℕ := L.card
  set ρ : ℝ := (k : ℝ) / (n : ℝ)
  set sρ : ℝ := Real.sqrt ρ
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hL
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hρ_pos : 0 < ρ := div_pos hk_pos hn_pos
  have hsρ_pos : 0 < sρ := Real.sqrt_pos.mpr hρ_pos
  -- Handle `δ < 0` (vacuous: no close challenges) and `n ≤ k` (trivial via Lagrange interpolation).
  by_cases hδ0 : δ < 0
  · exfalso
    have hemp := closeLineChallenges_eq_empty_of_neg L hL k δ hδ0 u0 u1
    rw [hemp, Finset.card_empty, Nat.cast_zero] at hS
    have hpos : 0 < ((1 + 1 / (2 * (m : ℝ))) ^ 7 * (m : ℝ) ^ 7 * (n : ℝ) ^ 2) / (3 * ρ * sρ) := by
      positivity
    linarith
  push Not at hδ0
  by_cases hLk : n ≤ k
  · exact pairCorrelatedAgreement_of_card_le L k hk hLk δ hδ0 u0 u1
  have hkn : k < n := by omega
  -- Rewrite the Theorem 5.1 threshold using `(1 + 1/(2m))^7 * m^7 = (m + 1/2)^7`.
  have hS_rew : ((m : ℝ) + 1 / 2) ^ 7 * (n : ℝ) ^ 2 / (3 * ρ * sρ) <
      ((closeLineChallenges L k δ u0 u1).card : ℝ) := by
    have heq : (1 + 1 / (2 * (m : ℝ))) ^ 7 * (m : ℝ) ^ 7 = ((m : ℝ) + 1 / 2) ^ 7 := by
      rw [← mul_pow]
      congr 1
      field_simp [hm_pos.ne']
    rwa [heq] at hS
  -- Step 1 (Guruswami–Sudan interpolation, Claim 5.4).
  set DX_real : ℝ := ((m : ℝ) + 1 / 2) * sρ * (n : ℝ)
  set DX_c : ℕ := Nat.ceil DX_real
  obtain ⟨Q, hQ_ne, hQ_mon, hQ_mult, hQ_Ydeg, hQ_YZdeg⟩ :=
    exists_gs_interpolant L hL k hk m hm u0 u1
  -- Choose a witness polynomial `Pz z` for each `z ∈ S`.
  set S : Finset F := closeLineChallenges L k δ u0 u1
  have hS_close : ∀ z ∈ S, rsClose L k δ (lineWord u0 u1 z) := fun z hz => by
    simpa only [S, closeLineChallenges, Finset.mem_filter, Finset.mem_univ, true_and] using hz
  let Pz : F → Polynomial F := fun z =>
    if hz : z ∈ S then Classical.choose (hS_close z hz) else 0
  have hPz_deg : ∀ z ∈ S, (Pz z).natDegree < k := fun z hz => by
    simp only [Pz, dif_pos hz]
    exact (Classical.choose_spec (hS_close z hz)).1
  have hPz_agree : ∀ z ∈ S,
      ((L.filter fun x => lineWord u0 u1 z x = (Pz z).eval x).card : ℝ) ≥
        (1 - δ) * (L.card : ℝ) := fun z hz => by
    simp only [Pz, dif_pos hz]
    exact (Classical.choose_spec (hS_close z hz)).2
  -- Step 2: `Q(X, P_z(X), z) = 0` for all `z ∈ S`.
  have hDX_le : DX_real ≤ (m : ℝ) * (1 - δ) * (n : ℝ) := by
    have h1 : ((m : ℝ) + 1 / 2) * sρ ≤ (m : ℝ) * (1 - δ) := by
      have hmul := mul_le_mul_of_nonneg_left hδ hm_pos.le
      have hrew : (m : ℝ) * (sρ / (2 * (m : ℝ))) = sρ / 2 := by field_simp [hm_pos.ne']
      linarith
    calc DX_real = ((m : ℝ) + 1 / 2) * sρ * (n : ℝ) := rfl
      _ ≤ (m : ℝ) * (1 - δ) * (n : ℝ) := mul_le_mul_of_nonneg_right h1 hn_pos.le
  have hQ_vanish : ∀ z ∈ S, evalY (Pz z) (evalZ_Y z Q) = 0 := fun z hz =>
    evalY_evalZ_eq_zero_of_mult L k m δ DX_real u0 u1 z (Pz z)
      (hPz_deg z hz) (hPz_agree z hz) hDX_le Q hQ_mon hQ_mult
  -- Bound `degX_Y Q < DX_real` from `hQ_mon`.
  have hdegX_lt : (degX_Y Q : ℝ) < DX_real := by
    have hDX_pos : 0 < DX_real := by positivity
    by_cases h0 : degX_Y Q = 0
    · rw [h0, Nat.cast_zero]; exact hDX_pos
    · have hQsupp : Q.support.Nonempty := support_nonempty.mpr hQ_ne
      obtain ⟨j, hj_mem, hj_eq⟩ :=
        Finset.exists_mem_eq_sup Q.support hQsupp (fun j => (Q.coeff j).natDegree)
      have hj_ne : Q.coeff j ≠ 0 := mem_support_iff.mp hj_mem
      have hi_ne : (Q.coeff j).coeff (Q.coeff j).natDegree ≠ 0 := leadingCoeff_ne_zero.mpr hj_ne
      have hlt_c : (Q.coeff j).natDegree + k * j < DX_c := hQ_mon j _ hi_ne
      have hlt_degX : degX_Y Q < DX_c := by
        change Q.support.sup (fun j => (Q.coeff j).natDegree) < DX_c
        rw [hj_eq]; omega
      exact (Nat.lt_ceil).mp hlt_degX
  -- Apply Part 1 of the numerical margin lemma.
  obtain ⟨hS_degYZ, h2DYDX_lt_S, hSRH_base⟩ :=
    bciks_thm51_margins_part1 hk hkn hm hQ_Ydeg hQ_YZdeg hdegX_lt hS_rew
  have hcard_F : 2 * Q.natDegree * degX_Y Q < Fintype.card F :=
    h2DYDX_lt_S.trans_le (Finset.card_le_univ S)
  -- Steps 3 & 4: Good starting point `x0` and irreducible factor pair `(R, H)` with large `S_RH`.
  obtain ⟨hDY1, x0, q0, R, H, S_RH, hq0, hR_deg_pos, hR_deg_le, hR_wdeg, _,
      hR0_deg, hR0_res, hH_irr, hH_deg, hH_dvd, hSRH_sub, hSRH_card, hSRH_vanish⟩ :=
    exists_good_x0_and_factor Q hQ_ne S Pz hQ_vanish hS_degYZ hcard_F
  -- Apply Part 2 of the numerical margin lemma.
  obtain ⟨hSRH_big, hSRH_B, hSRH_511⟩ :=
    bciks_thm51_margins_part2 hk hkn hm hDY1 hδ hQ_Ydeg hQ_YZdeg
      (hSRH_base S_RH.card hDY1 hSRH_card)
  -- Steps 5, 7, 8: Lift to correlated agreement.
  exact lift_to_correlated_agreement L k hk hkn u0 u1 δ hδ0 Q.natDegree (degYZ Q) hDY1
    x0 q0 hq0 R H S_RH Pz hR_deg_pos hR_deg_le hR_wdeg hR0_deg hR0_res hH_irr hH_deg hH_dvd
    (fun z hz => hPz_deg z (hSRH_sub hz))
    (fun z hz => hPz_agree z (hSRH_sub hz))
    hSRH_vanish hSRH_big hSRH_B hSRH_511

/-- **BCIKS Theorem 5.2** (correlated agreement over lines up to Johnson radius with slack `η`):
for `0 < η ≤ √ρ / 20` and `δ ≤ 1 - √ρ - η`, the proximity error is at most `k^2 / ((2η)^7 * |F|)`. -/
theorem bciks_theorem_5_2 [Fintype F] [DecidableEq F]
    (L : Finset F) (hL : 0 < L.card) (k : ℕ) (hk : 0 < k)
    (δ η : ℝ)
    (hη_pos : 0 < η)
    (hη_le : η ≤ Real.sqrt ((k : ℝ) / L.card) / 20)
    (hδ : δ ≤ johnsonRadius ((k : ℝ) / L.card) - η) :
    lineCorrelatedAgreement L k δ
      ((k : ℝ) ^ 2 / ((2 * η) ^ 7 * Fintype.card F)) := by
  rw [lineCorrelatedAgreement_iff_count]
  intro u0 u1 hcount
  set n : ℕ := L.card
  set ρ : ℝ := (k : ℝ) / (n : ℝ)
  set sρ : ℝ := Real.sqrt ρ
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hL
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hq_pos : (0 : ℝ) < (Fintype.card F : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hρ_pos : 0 < ρ := div_pos hk_pos hn_pos
  have hsρ_pos : 0 < sρ := Real.sqrt_pos.mpr hρ_pos
  have hsρ_sq : sρ ^ 2 = ρ := Real.sq_sqrt hρ_pos.le
  -- Simplify the hypothesis to `k^2 / (2η)^7 < |S|`.
  have hS_gt : (k : ℝ) ^ 2 / (2 * η) ^ 7 < ((closeLineChallenges L k δ u0 u1).card : ℝ) := by
    have hrew : (k : ℝ) ^ 2 / ((2 * η) ^ 7 * (Fintype.card F : ℝ)) * (Fintype.card F : ℝ) =
        (k : ℝ) ^ 2 / (2 * η) ^ 7 := by
      field_simp [hq_pos.ne']
    rwa [hrew] at hcount
  -- Set `m = ⌈√ρ / (2η)⌉ ≥ 10`.
  set m : ℕ := Nat.ceil (sρ / (2 * η))
  have hm_ge10_R : (10 : ℝ) ≤ sρ / (2 * η) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hm_ge10 : 10 ≤ m := by
    have : (10 : ℝ) ≤ (m : ℝ) := hm_ge10_R.trans (Nat.le_ceil _)
    exact_mod_cast this
  have hm_ge3 : 3 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hδ_m : δ ≤ 1 - sρ - sρ / (2 * (m : ℝ)) := by
    have hceil : sρ / (2 * η) ≤ (m : ℝ) := Nat.le_ceil _
    have hη_ge : sρ / (2 * (m : ℝ)) ≤ η := by
      rw [div_le_iff₀ (by positivity)]
      have h1 := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * η)).mp hceil
      linarith
    simp only [johnsonRadius] at hδ
    linarith
  -- Show the Theorem 5.1 threshold is `< k^2 / (2η)^7`.
  have h51_lt : ((1 + 1 / (2 * (m : ℝ))) ^ 7 * (m : ℝ) ^ 7 * (n : ℝ) ^ 2) / (3 * ρ * sρ) <
      (k : ℝ) ^ 2 / (2 * η) ^ 7 := by
    -- Elementary bound `(1 + 1/(2m))^7 / 3 ≤ (1 - 1/m)^7` for `m ≥ 10` via `(7/6)^7 ≤ 3`.
    have hratio : (1 + 1 / (2 * (m : ℝ))) ^ 7 / 3 ≤ (1 - 1 / (m : ℝ)) ^ 7 := by
      have hm10R : (10 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge10
      have h1m_pos : 0 < 1 - 1 / (m : ℝ) := by
        have : 1 / (m : ℝ) ≤ 1 / 10 := one_div_le_one_div_of_le (by norm_num) hm10R
        linarith
      have hquot : (1 + 1 / (2 * (m : ℝ))) / (1 - 1 / (m : ℝ)) ≤ 7 / 6 := by
        rw [div_le_iff₀ h1m_pos]
        have h1 : 1 + 1 / (2 * (m : ℝ)) = (2 * (m : ℝ) + 1) / (2 * (m : ℝ)) := by
          field_simp [hm_pos.ne']
        have h2 : 1 - 1 / (m : ℝ) = ((m : ℝ) - 1) / (m : ℝ) := by
          field_simp [hm_pos.ne']
        rw [h1, h2]
        have h3 : (2 * (m : ℝ) + 1) / (2 * (m : ℝ)) ≤ 7 / 6 * (((m : ℝ) - 1) / (m : ℝ)) := by
          rw [div_le_iff₀ (by positivity)]
          have hmul : 7 / 6 * (((m : ℝ) - 1) / (m : ℝ)) * (2 * (m : ℝ)) =
              7 / 3 * ((m : ℝ) - 1) := by field_simp [hm_pos.ne']; ring
          rw [hmul]
          linarith
        exact h3
      have hpow7 : ((1 + 1 / (2 * (m : ℝ))) / (1 - 1 / (m : ℝ))) ^ 7 ≤ 3 := by
        have h1 := pow_le_pow_left₀ (by positivity) hquot 7
        have h2 : ((7 : ℝ) / 6) ^ 7 ≤ 3 := by norm_num
        exact h1.trans h2
      rw [div_pow, div_le_iff₀ (pow_pos h1m_pos 7)] at hpow7
      rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 3)]
      linarith
    -- From `m - 1 < √ρ / (2η)` deduce `(1 - 1/m) * m / √ρ < 1 / (2η)`.
    have hceil_lt : (m : ℝ) - 1 < sρ / (2 * η) := by
      have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
        simpa using Nat.cast_sub (R := ℝ) (by omega : 1 ≤ m)
      have hlt : ((m - 1 : ℕ) : ℝ) < sρ / (2 * η) :=
        (Nat.lt_ceil).mp (by omega : m - 1 < m)
      rwa [hcast] at hlt
    have hbase_lt : (1 - 1 / (m : ℝ)) * (m : ℝ) / sρ < 1 / (2 * η) := by
      have hrew : (1 - 1 / (m : ℝ)) * (m : ℝ) = (m : ℝ) - 1 := by field_simp [hm_pos.ne']
      rw [hrew, div_lt_iff₀ hsρ_pos]
      have h1 : 1 / (2 * η) * sρ = sρ / (2 * η) := by ring
      linarith
    have h1m_pos : 0 < 1 - 1 / (m : ℝ) := by
      have hm10R : (10 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge10
      have : 1 / (m : ℝ) ≤ 1 / 10 := one_div_le_one_div_of_le (by norm_num) hm10R
      linarith
    have hpow_lt : ((1 - 1 / (m : ℝ)) * (m : ℝ) / sρ) ^ 7 < (1 / (2 * η)) ^ 7 :=
      pow_lt_pow_left₀ hbase_lt (by positivity) (by norm_num)
    have hpow_lhs : ((1 - 1 / (m : ℝ)) * (m : ℝ) / sρ) ^ 7 =
        (1 - 1 / (m : ℝ)) ^ 7 * (m : ℝ) ^ 7 / (ρ ^ 3 * sρ) := by
      rw [div_pow, mul_pow]
      congr 1
      calc sρ ^ 7 = (sρ ^ 2) ^ 3 * sρ := by ring
        _ = ρ ^ 3 * sρ := by rw [hsρ_sq]
    have hpow_rhs : (1 / (2 * η)) ^ 7 = 1 / (2 * η) ^ 7 := by rw [one_div_pow]
    rw [hpow_lhs, hpow_rhs] at hpow_lt
    have hk2_eq : (k : ℝ) ^ 2 = ρ ^ 2 * (n : ℝ) ^ 2 := by
      simp only [ρ]; field_simp [hn_pos.ne']
    calc ((1 + 1 / (2 * (m : ℝ))) ^ 7 * (m : ℝ) ^ 7 * (n : ℝ) ^ 2) / (3 * ρ * sρ)
        = ((1 + 1 / (2 * (m : ℝ))) ^ 7 / 3) * ((m : ℝ) ^ 7 * (n : ℝ) ^ 2 / (ρ * sρ)) := by ring
      _ ≤ (1 - 1 / (m : ℝ)) ^ 7 * ((m : ℝ) ^ 7 * (n : ℝ) ^ 2 / (ρ * sρ)) :=
          mul_le_mul_of_nonneg_right hratio (by positivity)
      _ = (k : ℝ) ^ 2 * ((1 - 1 / (m : ℝ)) ^ 7 * (m : ℝ) ^ 7 / (ρ ^ 3 * sρ)) := by
          rw [hk2_eq]; field_simp [hρ_pos.ne', hsρ_pos.ne']
      _ < (k : ℝ) ^ 2 * (1 / (2 * η) ^ 7) :=
          mul_lt_mul_of_pos_left hpow_lt (by positivity)
      _ = (k : ℝ) ^ 2 / (2 * η) ^ 7 := by ring
  exact bciks_theorem_5_1 L hL k hk m hm_ge3 δ hδ_m u0 u1 (h51_lt.trans hS_gt)

/-- **BCIKS Theorem 1.4 (list-decoding / Johnson regime)**:
correlated agreement over lines holds for every proximity parameter `δ < 1 - √ρ`
(where `ρ = k / |L|`), with explicit proximity error `k^2 / ((2η)^7 * |F|)` for
`η = min (1 - √ρ - δ) (√ρ / 20)`. -/
theorem lineCorrelatedAgreement_upTo_johnsonRadius [Fintype F] [DecidableEq F]
    (L : Finset F) (hL : 0 < L.card) (k : ℕ) (hk : 0 < k) (δ : ℝ)
    (hδ : δ < johnsonRadius ((k : ℝ) / L.card)) :
    lineCorrelatedAgreement L k δ
      ((k : ℝ) ^ 2 /
        ((2 * min (johnsonRadius ((k : ℝ) / L.card) - δ)
          (Real.sqrt ((k : ℝ) / L.card) / 20)) ^ 7 * Fintype.card F)) := by
  set ρ : ℝ := (k : ℝ) / (L.card : ℝ)
  set η : ℝ := min (johnsonRadius ρ - δ) (Real.sqrt ρ / 20)
  have hρ_pos : 0 < ρ := div_pos (Nat.cast_pos.mpr hk) (Nat.cast_pos.mpr hL)
  have hη_pos : 0 < η := lt_min (sub_pos.mpr hδ) (by positivity)
  have hη_le : η ≤ Real.sqrt ρ / 20 := min_le_right _ _
  have hδ_le : δ ≤ johnsonRadius ρ - η := by
    have : η ≤ johnsonRadius ρ - δ := min_le_left _ _
    linarith
  exact bciks_theorem_5_2 L hL k hk δ η hη_pos hη_le hδ_le

end JohnsonCorrelatedAgreement

end RsProximity

