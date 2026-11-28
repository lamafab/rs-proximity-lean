import RsProximity.BCIKS.GuruswamiSudan
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Ideal.Quotient.Operations

-- ============================================================================
-- Algebraic weights, regular ring O = F[Z][T]/(H̃), Lemma A.1, and Hensel lift
-- ============================================================================
--
-- Implements BCIKS Appendix A (with weight parameter `q0 ≥ 1` unifying the
-- separable case `q0 = 1` and the inseparable case `q0 = p^f` of Appendix C):
--   1. Weighted degree `wdeg w` on `F[Z][T]` and `modByMonic` weight invariance.
--   2. Monicization `monicize H` of irreducible `H ∈ F[Z][Y]` and irreducibility
--      over `RatFunc F`.
--   3. Regular ring `RegRing M = F[Z][T]/(M)`, canonical representatives,
--      subadditive weight `regWeight`, substitutions `regEval`, integral domain
--      structure, and BCIKS Lemma A.1 (`reg_eq_zero_of_card_eval_gt`).
--   4. Partition-free truncated Hensel lifting and BCIKS Claim A.2 weight bounds
--      (`linear_hensel_lift` for `deg_Y R = 1`, `higher_hensel_lift` for `deg_Y R ≥ 2`).
--
-- Dependencies: BCIKS.GuruswamiSudan -> BCIKS.HenselWeight.
-- Consumer: BCIKS.JohnsonCA uses `RegRing`, Lemma A.1, and the truncated Hensel lifts.
--
-- Part of the RsProximity library.

namespace RsProximity

open Polynomial

section WeightedDegree

variable {F : Type*} [Field F]

/-- Weighted degree on `F[Z][T]` with weight `1` for `Z` and `w` for `T`.
The zero polynomial has `wdeg w 0 = 0`. -/
noncomputable def wdeg (w : ℕ) (P : Polynomial (Polynomial F)) : ℕ :=
  P.support.sup fun i => (P.coeff i).natDegree + w * i

@[simp]
lemma wdeg_zero (w : ℕ) : wdeg w (0 : Polynomial (Polynomial F)) = 0 := by
  simp [wdeg]

@[simp]
lemma wdeg_C (w : ℕ) (p : Polynomial F) : wdeg w (C p) = p.natDegree := by
  by_cases hp : p = 0
  · simp [hp]
  · simp [wdeg, support_C hp]

@[simp]
lemma wdeg_one (w : ℕ) : wdeg w (1 : Polynomial (Polynomial F)) = 0 := by
  rw [show (1 : Polynomial (Polynomial F)) = C 1 from rfl, wdeg_C, natDegree_one]

lemma wdeg_le_iff {w d : ℕ} {P : Polynomial (Polynomial F)} :
    wdeg w P ≤ d ↔ ∀ i, P.coeff i ≠ 0 → (P.coeff i).natDegree + w * i ≤ d := by
  simp only [wdeg, Finset.sup_le_iff, mem_support_iff]

lemma le_wdeg_of_coeff_ne_zero {w : ℕ} {P : Polynomial (Polynomial F)} {i : ℕ}
    (hi : P.coeff i ≠ 0) :
    (P.coeff i).natDegree + w * i ≤ wdeg w P :=
  wdeg_le_iff.mp le_rfl i hi

lemma wdeg_add_le (w : ℕ) (P Q : Polynomial (Polynomial F)) :
    wdeg w (P + Q) ≤ max (wdeg w P) (wdeg w Q) := by
  rw [wdeg_le_iff]
  intro i hi
  rw [coeff_add] at hi
  by_cases hP : P.coeff i = 0
  · have hQ : Q.coeff i ≠ 0 := by rwa [hP, zero_add] at hi
    rw [coeff_add, hP, zero_add]
    exact (le_wdeg_of_coeff_ne_zero hQ).trans (le_max_right _ _)
  · by_cases hQ : Q.coeff i = 0
    · rw [coeff_add, hQ, add_zero]
      exact (le_wdeg_of_coeff_ne_zero hP).trans (le_max_left _ _)
    · rw [coeff_add]
      have hadd := natDegree_add_le (P.coeff i) (Q.coeff i)
      have h1 := le_wdeg_of_coeff_ne_zero (w := w) hP
      have h2 := le_wdeg_of_coeff_ne_zero (w := w) hQ
      omega

@[simp]
lemma wdeg_neg (w : ℕ) (P : Polynomial (Polynomial F)) :
    wdeg w (-P) = wdeg w P := by
  simp only [wdeg, support_neg, coeff_neg, natDegree_neg]

lemma wdeg_sub_le (w : ℕ) (P Q : Polynomial (Polynomial F)) :
    wdeg w (P - Q) ≤ max (wdeg w P) (wdeg w Q) := by
  rw [sub_eq_add_neg]
  simpa only [wdeg_neg] using wdeg_add_le w P (-Q)

lemma wdeg_sum_le {ι : Type*} (w : ℕ) (s : Finset ι) (f : ι → Polynomial (Polynomial F))
    (B : ℕ) (hB : ∀ i ∈ s, wdeg w (f i) ≤ B) :
    wdeg w (∑ i ∈ s, f i) ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine (wdeg_add_le w _ _).trans (max_le ?_ ?_)
    · exact hB a (Finset.mem_insert_self a s)
    · exact ih fun i hi => hB i (Finset.mem_insert_of_mem hi)

lemma wdeg_C_mul_X_pow_le (w : ℕ) (p : Polynomial F) (i : ℕ) :
    wdeg w (C p * X ^ i) ≤ p.natDegree + w * i := by
  rw [wdeg_le_iff]
  intro j hj
  rw [coeff_C_mul_X_pow] at hj ⊢
  by_cases h : j = i
  · subst h; simp
  · simp [h] at hj

lemma wdeg_X_le (w : ℕ) : wdeg w (X : Polynomial (Polynomial F)) ≤ w := by
  have h := wdeg_C_mul_X_pow_le (F := F) w 1 1
  simpa using h

lemma wdeg_mul_le (w : ℕ) (P Q : Polynomial (Polynomial F)) :
    wdeg w (P * Q) ≤ wdeg w P + wdeg w Q := by
  rw [wdeg_le_iff]
  intro k hk
  rw [coeff_mul] at hk ⊢
  obtain ⟨x₀, hx₀, hx₀_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
  have hx₀_sum : x₀.1 + x₀.2 = k := Finset.mem_antidiagonal.mp hx₀
  have hP0 : P.coeff x₀.1 ≠ 0 := left_ne_zero_of_mul hx₀_ne
  have hQ0 : Q.coeff x₀.2 ≠ 0 := right_ne_zero_of_mul hx₀_ne
  have hwk_le : w * k ≤ wdeg w P + wdeg w Q := by
    have h1 := le_wdeg_of_coeff_ne_zero (w := w) hP0
    have h2 := le_wdeg_of_coeff_ne_zero (w := w) hQ0
    calc w * k = w * x₀.1 + w * x₀.2 := by rw [← mul_add, hx₀_sum]
      _ ≤ ((P.coeff x₀.1).natDegree + w * x₀.1) + ((Q.coeff x₀.2).natDegree + w * x₀.2) := by omega
      _ ≤ wdeg w P + wdeg w Q := Nat.add_le_add h1 h2
  have hsum_deg : (∑ x ∈ Finset.antidiagonal k, P.coeff x.1 * Q.coeff x.2).natDegree ≤
      wdeg w P + wdeg w Q - w * k := by
    refine natDegree_sum_le_of_forall_le _ _ fun x hx => ?_
    by_cases h0 : P.coeff x.1 * Q.coeff x.2 = 0
    · simp [h0]
    · have h1 := le_wdeg_of_coeff_ne_zero (w := w) (left_ne_zero_of_mul h0)
      have h2 := le_wdeg_of_coeff_ne_zero (w := w) (right_ne_zero_of_mul h0)
      have hxs : x.1 + x.2 = k := Finset.mem_antidiagonal.mp hx
      have hmul := natDegree_mul (left_ne_zero_of_mul h0) (right_ne_zero_of_mul h0)
      have hwk : w * k = w * x.1 + w * x.2 := by rw [← mul_add, hxs]
      omega
  omega

/-- Exact additivity of `wdeg` on nonzero polynomials in `F[Z][T]`. -/
lemma wdeg_mul (w : ℕ) {P Q : Polynomial (Polynomial F)} (hP : P ≠ 0) (hQ : Q ≠ 0) :
    wdeg w (P * Q) = wdeg w P + wdeg w Q := by
  classical
  refine le_antisymm (wdeg_mul_le w P Q) ?_
  have hP_sup : P.support.Nonempty := support_nonempty.mpr hP
  have hQ_sup : Q.support.Nonempty := support_nonempty.mpr hQ
  obtain ⟨i₁, hi₁_mem, hi₁_eq⟩ :=
    Finset.exists_mem_eq_sup P.support hP_sup (fun i => (P.coeff i).natDegree + w * i)
  obtain ⟨j₁, hj₁_mem, hj₁_eq⟩ :=
    Finset.exists_mem_eq_sup Q.support hQ_sup (fun j => (Q.coeff j).natDegree + w * j)
  let topP := P.support.filter fun i => (P.coeff i).natDegree + w * i = wdeg w P
  let topQ := Q.support.filter fun j => (Q.coeff j).natDegree + w * j = wdeg w Q
  have htopP_ne : topP.Nonempty := ⟨i₁, Finset.mem_filter.mpr ⟨hi₁_mem, hi₁_eq.symm⟩⟩
  have htopQ_ne : topQ.Nonempty := ⟨j₁, Finset.mem_filter.mpr ⟨hj₁_mem, hj₁_eq.symm⟩⟩
  let i₀ := topP.max' htopP_ne
  let j₀ := topQ.max' htopQ_ne
  have hi₀_mem : i₀ ∈ topP := Finset.max'_mem topP htopP_ne
  have hj₀_mem : j₀ ∈ topQ := Finset.max'_mem topQ htopQ_ne
  have hi₀_ne : P.coeff i₀ ≠ 0 := mem_support_iff.mp (Finset.mem_filter.mp hi₀_mem).1
  have hj₀_ne : Q.coeff j₀ ≠ 0 := mem_support_iff.mp (Finset.mem_filter.mp hj₀_mem).1
  have hi₀_eq : (P.coeff i₀).natDegree + w * i₀ = wdeg w P := (Finset.mem_filter.mp hi₀_mem).2
  have hj₀_eq : (Q.coeff j₀).natDegree + w * j₀ = wdeg w Q := (Finset.mem_filter.mp hj₀_mem).2
  have hmain_ne : P.coeff i₀ * Q.coeff j₀ ≠ 0 := mul_ne_zero hi₀_ne hj₀_ne
  have hmain_deg : (P.coeff i₀ * Q.coeff j₀).natDegree =
      (P.coeff i₀).natDegree + (Q.coeff j₀).natDegree :=
    natDegree_mul hi₀_ne hj₀_ne
  let k := i₀ + j₀
  let rest := ∑ x ∈ (Finset.antidiagonal k).erase (i₀, j₀), P.coeff x.1 * Q.coeff x.2
  have hsplit : (P * Q).coeff k = P.coeff i₀ * Q.coeff j₀ + rest := by
    rw [coeff_mul]
    have hmem : (i₀, j₀) ∈ Finset.antidiagonal k := Finset.mem_antidiagonal.mpr rfl
    exact (Finset.add_sum_erase (Finset.antidiagonal k)
      (fun x => P.coeff x.1 * Q.coeff x.2) hmem).symm
  have hrest_lt : rest = 0 ∨ rest.natDegree < (P.coeff i₀ * Q.coeff j₀).natDegree := by
    by_cases hr : rest = 0
    · exact Or.inl hr
    · right
      have hlt_each : ∀ x ∈ (Finset.antidiagonal k).erase (i₀, j₀),
          P.coeff x.1 * Q.coeff x.2 ≠ 0 →
            (P.coeff x.1 * Q.coeff x.2).natDegree < (P.coeff i₀ * Q.coeff j₀).natDegree := by
        intro x hx hne
        have hxs : x.1 + x.2 = i₀ + j₀ := Finset.mem_antidiagonal.mp (Finset.mem_of_mem_erase hx)
        have hxne : x ≠ (i₀, j₀) := Finset.ne_of_mem_erase hx
        have hPx : P.coeff x.1 ≠ 0 := left_ne_zero_of_mul hne
        have hQx : Q.coeff x.2 ≠ 0 := right_ne_zero_of_mul hne
        have h1 : (P.coeff x.1).natDegree + w * x.1 ≤ wdeg w P := le_wdeg_of_coeff_ne_zero hPx
        have h2 : (Q.coeff x.2).natDegree + w * x.2 ≤ wdeg w Q := le_wdeg_of_coeff_ne_zero hQx
        have hstrict : (P.coeff x.1).natDegree + w * x.1 < wdeg w P ∨
            (Q.coeff x.2).natDegree + w * x.2 < wdeg w Q := by
          by_cases hgt : i₀ < x.1
          · left
            refine lt_of_le_of_ne h1 fun heq => ?_
            have hmem : x.1 ∈ topP := Finset.mem_filter.mpr ⟨mem_support_iff.mpr hPx, heq⟩
            exact absurd (Finset.le_max' topP x.1 hmem) (not_le.mpr hgt)
          · right
            have hgt2 : j₀ < x.2 := by
              by_contra hle
              have : x.1 = i₀ ∧ x.2 = j₀ := by omega
              exact hxne (Prod.ext this.1 this.2)
            refine lt_of_le_of_ne h2 fun heq => ?_
            have hmem : x.2 ∈ topQ := Finset.mem_filter.mpr ⟨mem_support_iff.mpr hQx, heq⟩
            exact absurd (Finset.le_max' topQ x.2 hmem) (not_le.mpr hgt2)
        rw [natDegree_mul hPx hQx, hmain_deg]
        have hwk : w * x.1 + w * x.2 = w * i₀ + w * j₀ := by rw [← mul_add, hxs, mul_add]
        omega
      obtain ⟨x₁, hx₁, hx₁_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hr
      have hmain_pos : 0 < (P.coeff i₀ * Q.coeff j₀).natDegree :=
        lt_of_le_of_lt (Nat.zero_le _) (hlt_each x₁ hx₁ hx₁_ne)
      have hle : rest.natDegree ≤ (P.coeff i₀ * Q.coeff j₀).natDegree - 1 := by
        refine natDegree_sum_le_of_forall_le _ _ fun x hx => ?_
        by_cases h0 : P.coeff x.1 * Q.coeff x.2 = 0
        · simp [h0]
        · have := hlt_each x hx h0; omega
      omega
  have hk_ne : (P * Q).coeff k ≠ 0 := by
    rw [hsplit]
    rcases hrest_lt with hr | hlt
    · simpa [hr] using hmain_ne
    · intro h0
      have heq : P.coeff i₀ * Q.coeff j₀ = -rest := eq_neg_of_add_eq_zero_left h0
      rw [heq, natDegree_neg] at hlt
      exact lt_irrefl _ hlt
  have hk_deg : ((P * Q).coeff k).natDegree = (P.coeff i₀ * Q.coeff j₀).natDegree := by
    rw [hsplit]
    rcases hrest_lt with hr | hlt
    · simp [hr]
    · exact natDegree_add_eq_left_of_natDegree_lt hlt
  have hle := le_wdeg_of_coeff_ne_zero (w := w) hk_ne
  rw [hk_deg, hmain_deg] at hle
  have hwk : w * k = w * i₀ + w * j₀ := mul_add w i₀ j₀
  omega

lemma wdeg_dvd_le (w : ℕ) {A B : Polynomial (Polynomial F)} (hdvd : A ∣ B) (hB : B ≠ 0) :
    wdeg w A ≤ wdeg w B := by
  rcases hdvd with ⟨C, rfl⟩
  have hA : A ≠ 0 := left_ne_zero_of_mul hB
  have hC : C ≠ 0 := right_ne_zero_of_mul hB
  rw [wdeg_mul w hA hC]
  exact Nat.le_add_right _ _

lemma wdeg_pow_le (w : ℕ) (P : Polynomial (Polynomial F)) (n : ℕ) :
    wdeg w (P ^ n) ≤ n * wdeg w P := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact (wdeg_mul_le w _ _).trans (Nat.add_le_add_right ih _)

/-- Reduction modulo a monic polynomial `M` whose leading term dominates its weight
never increases `wdeg w`. -/
lemma wdeg_modByMonic_le {w : ℕ} {M : Polynomial (Polynomial F)} (hM : M.Monic)
    (hMw : wdeg w M ≤ M.natDegree * w) (P : Polynomial (Polynomial F)) :
    wdeg w (P %ₘ M) ≤ wdeg w P := by
  induction hn : P.natDegree using Nat.strong_induction_on generalizing P with
  | h n ih =>
    by_cases hlt : P.natDegree < M.natDegree
    · have hself : P %ₘ M = P := by
        by_cases hP : P = 0
        · simp [hP]
        · exact (modByMonic_eq_self_iff hM).mpr (degree_lt_degree hlt)
      rw [hself]
    · by_cases hP : P = 0
      · simp [hP]
      · push Not at hlt
        set T := C P.leadingCoeff * X ^ (P.natDegree - M.natDegree) * M
        set Q := P - T
        have hQ_mod : Q %ₘ M = P %ₘ M := by
          have hTmod : T %ₘ M = 0 :=
            (modByMonic_eq_zero_iff_dvd hM).mpr (dvd_mul_left M _)
          rw [show Q = P - T from rfl, sub_modByMonic, hTmod, sub_zero]
        have hQ_lt : Q.natDegree < P.natDegree ∨ Q = 0 := by
          by_cases hQ0 : Q = 0
          · exact Or.inr hQ0
          · left
            have hdeg_term : T.natDegree = P.natDegree := by
              have h1 : (C P.leadingCoeff : Polynomial (Polynomial F)) ≠ 0 := by
                simp [leadingCoeff_ne_zero.mpr hP]
              have h2 : (X ^ (P.natDegree - M.natDegree) : Polynomial (Polynomial F)) ≠ 0 :=
                pow_ne_zero _ X_ne_zero
              change (C P.leadingCoeff * X ^ (P.natDegree - M.natDegree) * M).natDegree =
                P.natDegree
              rw [natDegree_mul (mul_ne_zero h1 h2) hM.ne_zero, natDegree_mul h1 h2,
                natDegree_C, zero_add, natDegree_X_pow]
              omega
            have hlc_term : T.leadingCoeff = P.leadingCoeff := by
              change (C P.leadingCoeff * X ^ (P.natDegree - M.natDegree) * M).leadingCoeff =
                P.leadingCoeff
              rw [leadingCoeff_mul, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_X_pow,
                hM.leadingCoeff, mul_one, mul_one]
            refine lt_of_le_of_ne (natDegree_sub_le _ _ |>.trans (by rw [hdeg_term]; simp)) ?_
            intro heq
            have hcoeff : Q.coeff P.natDegree = 0 := by
              rw [show Q = P - T from rfl, coeff_sub]
              have h1 : P.coeff P.natDegree = P.leadingCoeff := coeff_natDegree
              have h2 : T.coeff P.natDegree = P.leadingCoeff := by
                rw [← hdeg_term, coeff_natDegree, hlc_term]
              rw [h1, h2, sub_self]
            rw [← heq] at hcoeff
            exact leadingCoeff_ne_zero.mpr hQ0 hcoeff
        have hterm_wdeg : wdeg w T ≤ wdeg w P := by
          have hlc_ne : P.coeff P.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr hP
          have h1 : wdeg w (C P.leadingCoeff * X ^ (P.natDegree - M.natDegree)) ≤
              P.leadingCoeff.natDegree + w * (P.natDegree - M.natDegree) :=
            wdeg_C_mul_X_pow_le w P.leadingCoeff (P.natDegree - M.natDegree)
          have h2 : wdeg w T ≤ wdeg w (C P.leadingCoeff * X ^ (P.natDegree - M.natDegree)) +
              wdeg w M := wdeg_mul_le w _ M
          have h3 : P.leadingCoeff.natDegree + w * P.natDegree ≤ wdeg w P :=
            le_wdeg_of_coeff_ne_zero (w := w) hlc_ne
          have hmul_sub : w * (P.natDegree - M.natDegree) + M.natDegree * w = w * P.natDegree := by
            rw [mul_comm M.natDegree w, ← mul_add, Nat.sub_add_cancel hlt]
          omega
        have hQ_wdeg : wdeg w Q ≤ wdeg w P :=
          (wdeg_sub_le w P T).trans (max_le le_rfl hterm_wdeg)
        rw [← hQ_mod]
        rcases hQ_lt with hQ_deg | hQ0
        · exact (ih Q.natDegree (hn ▸ hQ_deg) Q rfl).trans hQ_wdeg
        · simp [hQ0]

end WeightedDegree

section Monicization

variable {F : Type*} [Field F]

/-- Monicization `H̃(Z, T) = W(Z)^(d - 1) H(Z, T / W(Z))` of `H ∈ F[Z][Y]` with `W = H.leadingCoeff`. -/
noncomputable def monicize (H : Polynomial (Polynomial F)) : Polynomial (Polynomial F) :=
  (∑ i ∈ Finset.range H.natDegree,
    C (H.leadingCoeff ^ (H.natDegree - 1 - i) * H.coeff i) * X ^ i) + X ^ H.natDegree

lemma monicize_coeff_lt (H : Polynomial (Polynomial F)) {i : ℕ} (hi : i < H.natDegree) :
    (monicize H).coeff i = H.leadingCoeff ^ (H.natDegree - 1 - i) * H.coeff i := by
  unfold monicize
  rw [coeff_add, finset_sum_coeff, coeff_X_pow, if_neg (ne_of_lt hi), add_zero]
  rw [Finset.sum_eq_single i]
  · rw [coeff_C_mul_X_pow, if_pos rfl]
  · intro j _ hji
    rw [coeff_C_mul_X_pow, if_neg hji.symm]
  · intro h; exact absurd (Finset.mem_range.mpr hi) h

lemma monicize_coeff_self (H : Polynomial (Polynomial F)) :
    (monicize H).coeff H.natDegree = 1 := by
  unfold monicize
  rw [coeff_add, finset_sum_coeff, coeff_X_pow, if_pos rfl]
  have hsum : (∑ j ∈ Finset.range H.natDegree,
      (C (H.leadingCoeff ^ (H.natDegree - 1 - j) * H.coeff j) * X ^ j).coeff H.natDegree) = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    have hlt : j < H.natDegree := Finset.mem_range.mp hj
    rw [coeff_C_mul_X_pow, if_neg (ne_of_gt hlt)]
  rw [hsum, zero_add]

lemma monicize_coeff_gt (H : Polynomial (Polynomial F)) {i : ℕ} (hi : H.natDegree < i) :
    (monicize H).coeff i = 0 := by
  unfold monicize
  rw [coeff_add, finset_sum_coeff, coeff_X_pow, if_neg (ne_of_gt hi), add_zero]
  refine Finset.sum_eq_zero fun j hj => ?_
  have hlt : j < H.natDegree := Finset.mem_range.mp hj
  rw [coeff_C_mul_X_pow, if_neg (ne_of_gt (lt_trans hlt hi))]

lemma monicize_natDegree (H : Polynomial (Polynomial F)) :
    (monicize H).natDegree = H.natDegree := by
  refine le_antisymm ?_ ?_
  · exact natDegree_le_iff_coeff_eq_zero.mpr fun i hi => monicize_coeff_gt H hi
  · refine le_natDegree_of_ne_zero ?_
    rw [monicize_coeff_self]
    exact one_ne_zero

lemma monicize_monic (H : Polynomial (Polynomial F)) : (monicize H).Monic := by
  rw [Monic, leadingCoeff, monicize_natDegree, monicize_coeff_self]

/-- Scaling identity `H̃(Z, W(Z) * Y) = W(Z)^(d - 1) * H(Z, Y)`. -/
lemma monicize_comp_mul (H : Polynomial (Polynomial F)) (hd : 1 ≤ H.natDegree) :
    (monicize H).comp (C H.leadingCoeff * X) = C (H.leadingCoeff ^ (H.natDegree - 1)) * H := by
  set d := H.natDegree
  set W := H.leadingCoeff
  unfold monicize
  rw [add_comp, sum_comp]
  have h1 : ∀ i ∈ Finset.range d,
      (C (W ^ (d - 1 - i) * H.coeff i) * X ^ i).comp (C W * X) =
        C (W ^ (d - 1)) * (C (H.coeff i) * X ^ i) := by
    intro i hi
    have hlt : i < d := Finset.mem_range.mp hi
    rw [mul_comp, C_comp, pow_comp, X_comp, mul_pow, ← C_pow]
    rw [← mul_assoc, ← C_mul, ← mul_assoc, ← C_mul]
    congr 2
    have hexp : d - 1 - i + i = d - 1 := by omega
    calc W ^ (d - 1 - i) * H.coeff i * W ^ i
        = W ^ (d - 1 - i) * W ^ i * H.coeff i := by ring
      _ = W ^ (d - 1) * H.coeff i := by rw [← pow_add, hexp]
  rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
  rw [pow_comp, X_comp, mul_pow, ← C_pow]
  have htop : C (W ^ d) * X ^ d = C (W ^ (d - 1)) * (C (H.coeff d) * X ^ d) := by
    rw [← mul_assoc, ← C_mul]
    congr 2
    have hexp : d - 1 + 1 = d := by omega
    have hlc : H.coeff d = W := rfl
    rw [hlc, ← pow_succ, hexp]
  rw [htop, ← mul_add]
  congr 1
  rw [← Finset.sum_range_succ, ← as_sum_range_C_mul_X_pow H]

/-- Specialization of `monicize H` at `(z, W(z) * y)`. -/
lemma eval_monicize_eq (H : Polynomial (Polynomial F)) (hd : 1 ≤ H.natDegree) (z y : F) :
    (evalZ z (monicize H)).eval (H.leadingCoeff.eval z * y) =
      (H.leadingCoeff.eval z) ^ (H.natDegree - 1) * (evalZ z H).eval y := by
  have hcomp := congrArg (fun P => (evalZ z P).eval y) (monicize_comp_mul H hd)
  dsimp only at hcomp
  have hmap_comp : evalZ z ((monicize H).comp (C H.leadingCoeff * X)) =
      (evalZ z (monicize H)).comp (evalZ z (C H.leadingCoeff * X)) := by
    simp only [evalZ, coe_mapRingHom, Polynomial.map_comp]
  rw [hmap_comp, eval_comp, map_mul, evalZ_C, evalZ_X, eval_mul, eval_C, eval_X] at hcomp
  rw [map_mul, evalZ_C, eval_mul, eval_C, eval_pow] at hcomp
  exact hcomp

/-- Weighted degree of `monicize H` with `T`-weight `wT = D - (dH - 1) * q0` is at most `dH * wT`. -/
lemma wdeg_monicize_le (H : Polynomial (Polynomial F)) (hd : 1 ≤ H.natDegree)
    (q0 D : ℕ) (hD : wdeg q0 H ≤ D) :
    wdeg (D - (H.natDegree - 1) * q0) (monicize H) ≤
      H.natDegree * (D - (H.natDegree - 1) * q0) := by
  set d := H.natDegree
  set W := H.leadingCoeff
  set wT := D - (d - 1) * q0
  have hHne : H ≠ 0 := by
    intro h0; have : d = 0 := by simp [d, h0]
    omega
  have hWne : W ≠ 0 := leadingCoeff_ne_zero.mpr hHne
  have hWd : W.natDegree + q0 * d ≤ D := by
    have h1 : (H.coeff d).natDegree + q0 * d ≤ wdeg q0 H :=
      le_wdeg_of_coeff_ne_zero (w := q0) (P := H) (i := d) hWne
    have h2 : W = H.coeff d := rfl
    rw [h2]
    omega
  have hwT_eq : wT + (d - 1) * q0 = D := by
    have hmul : (d - 1) * q0 ≤ q0 * d := by
      rw [mul_comm]; exact Nat.mul_le_mul_left q0 (Nat.sub_le d 1)
    omega
  have hW_le : W.natDegree + q0 ≤ wT := by
    have : d * q0 = (d - 1) * q0 + q0 := by
      have := Nat.sub_add_cancel hd
      nlinarith
    have : q0 * d = d * q0 := mul_comm q0 d
    omega
  rw [wdeg_le_iff]
  intro i hi
  by_cases hlt : i < d
  · rw [monicize_coeff_lt H hlt] at hi ⊢
    have hHi : H.coeff i ≠ 0 := right_ne_zero_of_mul hi
    have hWpow : W ^ (d - 1 - i) ≠ 0 := pow_ne_zero _ hWne
    have hHi_deg : (H.coeff i).natDegree + q0 * i ≤ D :=
      (le_wdeg_of_coeff_ne_zero (w := q0) hHi).trans hD
    rw [natDegree_mul hWpow hHi, natDegree_pow]
    have hbound1 : (d - 1 - i) * (W.natDegree + q0) ≤ (d - 1 - i) * wT :=
      Nat.mul_le_mul_left _ hW_le
    have hmul_sub : (d - 1 - i) * q0 + q0 * i = (d - 1) * q0 := by
      rw [mul_comm q0 i, ← add_mul, Nat.sub_add_cancel (by omega)]
    have hmul_wT : (d - 1 - i) * wT + wT * i = (d - 1) * wT := by
      rw [mul_comm wT i, ← add_mul, Nat.sub_add_cancel (by omega)]
    have hd_wT : d * wT = (d - 1) * wT + wT := by
      have := Nat.sub_add_cancel hd
      nlinarith
    nlinarith
  · by_cases heq : i = d
    · subst heq
      rw [monicize_coeff_self]
      simp [mul_comm]
    · rw [monicize_coeff_gt H (by omega)] at hi
      exact absurd rfl hi

/-- If `H ∈ F[Z][Y]` is irreducible with `1 ≤ H.natDegree`, then `H` is primitive in `F[Z][Y]`. -/
lemma isPrimitive_of_irreducible {H : Polynomial (Polynomial F)}
    (hirr : Irreducible H) (hd : 1 ≤ H.natDegree) :
    H.IsPrimitive := by
  classical
  have hfac := H.eq_C_content_mul_primPart
  have hunit : IsUnit (C H.content) ∨ IsUnit H.primPart :=
    hirr.isUnit_or_isUnit hfac
  rcases hunit with hu | hu
  · rw [Polynomial.isUnit_C] at hu
    rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd]
    intro r hr
    have hrc : r ∣ H.content := Polynomial.dvd_content_iff_C_dvd.mpr hr
    exact isUnit_of_dvd_unit hrc hu
  · exfalso
    have hdeg_prim : H.primPart.natDegree = H.natDegree := H.natDegree_primPart
    have hdeg0 : H.primPart.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega

/-- If `H ∈ F[Z][Y]` is irreducible with `1 ≤ H.natDegree`, then `(monicize H).map ι` is
irreducible in `(RatFunc F)[T]`. -/
lemma irreducible_map_ratFunc_monicize {H : Polynomial (Polynomial F)}
    (hirr : Irreducible H) (hd : 1 ≤ H.natDegree) :
    Irreducible ((monicize H).map (algebraMap (Polynomial F) (RatFunc F))) := by
  let ι := algebraMap (Polynomial F) (RatFunc F)
  have hι_inj : Function.Injective ι := FaithfulSMul.algebraMap_injective _ _
  have hHprim : H.IsPrimitive := isPrimitive_of_irreducible hirr hd
  have hHmap_irr : Irreducible (H.map ι) :=
    (hHprim.irreducible_iff_irreducible_map_fraction_map).mp hirr
  set W := H.leadingCoeff
  have hW_ne : W ≠ 0 := leadingCoeff_ne_zero.mpr hirr.ne_zero
  have hWK_ne : ι W ≠ 0 := fun h0 => hW_ne (hι_inj (by simpa using h0))
  let φ : Polynomial (RatFunc F) →+* Polynomial (RatFunc F) :=
    Polynomial.eval₂RingHom Polynomial.C (C (ι W) * X)
  let ψ : Polynomial (RatFunc F) →+* Polynomial (RatFunc F) :=
    Polynomial.eval₂RingHom Polynomial.C (C (ι W)⁻¹ * X)
  have hφψ : φ.comp ψ = RingHom.id _ := by
    apply Polynomial.ringHom_ext'
    · ext a; simp [φ, ψ]
    · simp [φ, ψ, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hWK_ne]
  have hψφ : ψ.comp φ = RingHom.id _ := by
    apply Polynomial.ringHom_ext'
    · ext a; simp [φ, ψ]
    · simp [φ, ψ, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hWK_ne]
  let e : Polynomial (RatFunc F) ≃+* Polynomial (RatFunc F) :=
    RingEquiv.ofRingHom φ ψ hφψ hψφ
  have he_apply : e ((monicize H).map ι) =
      C ((ι W) ^ (H.natDegree - 1)) * (H.map ι) := by
    have hcomp := congrArg (Polynomial.map ι) (monicize_comp_mul H hd)
    rw [Polynomial.map_comp, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X] at hcomp
    rw [Polynomial.map_mul, Polynomial.map_C, map_pow] at hcomp
    change φ ((monicize H).map ι) = _
    have hφ_eq : φ ((monicize H).map ι) =
        ((monicize H).map ι).comp (C (ι W) * X) := by
      simp [φ, Polynomial.comp]
    rw [hφ_eq, hcomp]
  have hu : IsUnit (C ((ι W) ^ (H.natDegree - 1)) : Polynomial (RatFunc F)) :=
    Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (pow_ne_zero _ hWK_ne))
  have hirr_e : Irreducible (e ((monicize H).map ι)) := by
    rw [he_apply]
    exact (associated_unit_mul_left (H.map ι) _ hu).symm.irreducible hHmap_irr
  constructor
  · intro hunit
    exact hirr_e.not_isUnit (hunit.map e.toMonoidHom)
  · intro a b hab
    have hab' : e ((monicize H).map ι) = e a * e b := by rw [hab, map_mul]
    rcases hirr_e.isUnit_or_isUnit hab' with ha | hb
    · left; simpa using ha.map e.symm.toMonoidHom
    · right; simpa using hb.map e.symm.toMonoidHom

end Monicization

section RegularRing

variable {F : Type*} [Field F]

/-- The regular ring `O = F[Z][T] / (M)` for a monic polynomial `M ∈ F[Z][T]`. -/
def RegRing (M : Polynomial (Polynomial F)) :=
  Polynomial (Polynomial F) ⧸ Ideal.span ({M} : Set (Polynomial (Polynomial F)))

noncomputable instance (M : Polynomial (Polynomial F)) : CommRing (RegRing M) :=
  Ideal.Quotient.commRing _

/-- Fraction-field quotient `(RatFunc F)[T] / (M.map ι)` used to prove `IsDomain` and `det ≠ 0`. -/
def RatFuncQuot (M : Polynomial (Polynomial F)) :=
  Polynomial (RatFunc F) ⧸
    Ideal.span ({M.map (algebraMap (Polynomial F) (RatFunc F))} : Set (Polynomial (RatFunc F)))

noncomputable instance (M : Polynomial (Polynomial F)) : CommRing (RatFuncQuot M) :=
  Ideal.Quotient.commRing _

/-- Canonical quotient map `F[Z][T] →+* RegRing M`. -/
noncomputable def regMk (M : Polynomial (Polynomial F)) :
    Polynomial (Polynomial F) →+* RegRing M :=
  Ideal.Quotient.mk (Ideal.span {M})

/-- Natural embedding `F[Z] →+* RegRing M`. -/
noncomputable def regOfZ (M : Polynomial (Polynomial F)) :
    Polynomial F →+* RegRing M :=
  (regMk M).comp Polynomial.C

/-- The distinguished generator `T mod M ∈ RegRing M`. -/
noncomputable def regT (M : Polynomial (Polynomial F)) : RegRing M :=
  regMk M X

lemma regMk_eq_zero_iff (M P : Polynomial (Polynomial F)) :
    regMk M P = 0 ↔ M ∣ P := by
  change Ideal.Quotient.mk (Ideal.span {M}) P = 0 ↔ M ∣ P
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]

lemma regMk_eq_iff (M P Q : Polynomial (Polynomial F)) :
    regMk M P = regMk M Q ↔ M ∣ P - Q := by
  rw [← sub_eq_zero, ← map_sub, regMk_eq_zero_iff]

/-- Canonical degree-`< deg M` representative in `F[Z][T]` of an element of `RegRing M`. -/
noncomputable def regRep (M : Polynomial (Polynomial F)) (hM : M.Monic) (a : RegRing M) :
    Polynomial (Polynomial F) :=
  Quotient.liftOn' a (fun P => P %ₘ M) fun P Q hrel => by
    have hmk : regMk M P = regMk M Q := Quotient.sound' hrel
    have hdvd : M ∣ P - Q := (regMk_eq_iff M P Q).mp hmk
    have h0 : (P - Q) %ₘ M = 0 := (modByMonic_eq_zero_iff_dvd hM).mpr hdvd
    rw [sub_modByMonic] at h0
    exact sub_eq_zero.mp h0

@[simp]
lemma regRep_mk (M : Polynomial (Polynomial F)) (hM : M.Monic) (P : Polynomial (Polynomial F)) :
    regRep M hM (regMk M P) = P %ₘ M := rfl

@[simp]
lemma regMk_regRep (M : Polynomial (Polynomial F)) (hM : M.Monic) (a : RegRing M) :
    regMk M (regRep M hM a) = a := by
  refine Quotient.inductionOn' a fun P => ?_
  change regMk M (P %ₘ M) = regMk M P
  rw [regMk_eq_iff]
  have hdiv := modByMonic_add_div P M
  refine ⟨-(P /ₘ M), ?_⟩
  linear_combination hdiv

lemma regRep_natDegree_lt (M : Polynomial (Polynomial F)) (hM : M.Monic) (hd : 1 ≤ M.natDegree)
    (a : RegRing M) :
    (regRep M hM a).natDegree < M.natDegree := by
  refine Quotient.inductionOn' a fun P => ?_
  change (P %ₘ M).natDegree < M.natDegree
  have hlt := degree_modByMonic_lt P hM
  by_cases h0 : P %ₘ M = 0
  · rw [h0, natDegree_zero]; omega
  · rw [degree_eq_natDegree h0, degree_eq_natDegree hM.ne_zero] at hlt
    exact WithBot.coe_lt_coe.mp hlt

lemma regRep_mk_of_natDegree_lt (M : Polynomial (Polynomial F)) (hM : M.Monic)
    {P : Polynomial (Polynomial F)} (hP : P.natDegree < M.natDegree) :
    regRep M hM (regMk M P) = P := by
  rw [regRep_mk]
  by_cases h0 : P = 0
  · simp [h0]
  · exact (modByMonic_eq_self_iff hM).mpr (degree_lt_degree hP)

@[simp]
lemma regRep_zero (M : Polynomial (Polynomial F)) (hM : M.Monic) :
    regRep M hM 0 = 0 := by
  change (0 : Polynomial (Polynomial F)) %ₘ M = 0
  simp

@[simp]
lemma regRep_one (M : Polynomial (Polynomial F)) (hM : M.Monic) (hd : 1 ≤ M.natDegree) :
    regRep M hM 1 = 1 := by
  change regRep M hM (regMk M 1) = 1
  exact regRep_mk_of_natDegree_lt M hM (by simp; omega)

lemma regRep_add (M : Polynomial (Polynomial F)) (hM : M.Monic) (a b : RegRing M) :
    regRep M hM (a + b) = regRep M hM a + regRep M hM b := by
  refine Quotient.inductionOn₂' a b fun P Q => ?_
  change (P + Q) %ₘ M = P %ₘ M + Q %ₘ M
  exact add_modByMonic P Q

lemma regRep_neg (M : Polynomial (Polynomial F)) (hM : M.Monic) (a : RegRing M) :
    regRep M hM (-a) = -regRep M hM a := by
  refine Quotient.inductionOn' a fun P => ?_
  change (-P) %ₘ M = -(P %ₘ M)
  have h0 : (-P) %ₘ M + P %ₘ M = 0 := by
    rw [← add_modByMonic, neg_add_cancel, zero_modByMonic]
  exact eq_neg_of_add_eq_zero_left h0

lemma regRep_sub (M : Polynomial (Polynomial F)) (hM : M.Monic) (a b : RegRing M) :
    regRep M hM (a - b) = regRep M hM a - regRep M hM b := by
  rw [sub_eq_add_neg, regRep_add, regRep_neg, ← sub_eq_add_neg]

lemma regRep_mul (M : Polynomial (Polynomial F)) (hM : M.Monic) (a b : RegRing M) :
    regRep M hM (a * b) = (regRep M hM a * regRep M hM b) %ₘ M := by
  have hmk : a * b = regMk M (regRep M hM a * regRep M hM b) := by
    rw [map_mul, regMk_regRep, regMk_regRep]
  conv_lhs => rw [hmk]
  exact regRep_mk M hM _

@[simp]
lemma regRep_ofZ (M : Polynomial (Polynomial F)) (hM : M.Monic) (hd : 1 ≤ M.natDegree)
    (p : Polynomial F) :
    regRep M hM (regOfZ M p) = C p := by
  change regRep M hM (regMk M (C p)) = C p
  exact regRep_mk_of_natDegree_lt M hM (by simp; omega)

lemma regRep_eq_zero_iff (M : Polynomial (Polynomial F)) (hM : M.Monic) (a : RegRing M) :
    regRep M hM a = 0 ↔ a = 0 := by
  constructor
  · intro h
    rw [← regMk_regRep M hM a, h, map_zero]
  · intro h; subst h; exact regRep_zero M hM

/-- Algebraic weight `Λ(a) = wdeg wT (regRep a)` on `RegRing M` (BCIKS Appendix A.2). -/
noncomputable def regWeight (M : Polynomial (Polynomial F)) (hM : M.Monic) (wT : ℕ)
    (a : RegRing M) : ℕ :=
  wdeg wT (regRep M hM a)

@[simp]
lemma regWeight_zero (M : Polynomial (Polynomial F)) (hM : M.Monic) (wT : ℕ) :
    regWeight M hM wT 0 = 0 := by
  rw [regWeight, regRep_zero, wdeg_zero]

@[simp]
lemma regWeight_one (M : Polynomial (Polynomial F)) (hM : M.Monic) (hd : 1 ≤ M.natDegree)
    (wT : ℕ) :
    regWeight M hM wT 1 = 0 := by
  rw [regWeight, regRep_one M hM hd, wdeg_one]

lemma regWeight_add_le (M : Polynomial (Polynomial F)) (hM : M.Monic) (wT : ℕ)
    (a b : RegRing M) :
    regWeight M hM wT (a + b) ≤ max (regWeight M hM wT a) (regWeight M hM wT b) := by
  simp only [regWeight, regRep_add]
  exact wdeg_add_le wT _ _

@[simp]
lemma regWeight_neg (M : Polynomial (Polynomial F)) (hM : M.Monic) (wT : ℕ)
    (a : RegRing M) :
    regWeight M hM wT (-a) = regWeight M hM wT a := by
  simp only [regWeight, regRep_neg, wdeg_neg]

lemma regWeight_sub_le (M : Polynomial (Polynomial F)) (hM : M.Monic) (wT : ℕ)
    (a b : RegRing M) :
    regWeight M hM wT (a - b) ≤ max (regWeight M hM wT a) (regWeight M hM wT b) := by
  simp only [regWeight, regRep_sub]
  exact wdeg_sub_le wT _ _

lemma regWeight_sum_le {ι : Type*} (M : Polynomial (Polynomial F)) (hM : M.Monic) (wT : ℕ)
    (s : Finset ι) (f : ι → RegRing M) (B : ℕ)
    (hB : ∀ i ∈ s, regWeight M hM wT (f i) ≤ B) :
    regWeight M hM wT (∑ i ∈ s, f i) ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine (regWeight_add_le M hM wT _ _).trans (max_le ?_ ?_)
    · exact hB a (Finset.mem_insert_self a s)
    · exact ih fun i hi => hB i (Finset.mem_insert_of_mem hi)

@[simp]
lemma regWeight_ofZ (M : Polynomial (Polynomial F)) (hM : M.Monic) (hd : 1 ≤ M.natDegree)
    (wT : ℕ) (p : Polynomial F) :
    regWeight M hM wT (regOfZ M p) = p.natDegree := by
  rw [regWeight, regRep_ofZ M hM hd, wdeg_C]

lemma regWeight_mk_le (M : Polynomial (Polynomial F)) (hM : M.Monic) {wT : ℕ}
    (hMw : wdeg wT M ≤ M.natDegree * wT) (P : Polynomial (Polynomial F)) :
    regWeight M hM wT (regMk M P) ≤ wdeg wT P := by
  simp only [regWeight, regRep_mk]
  exact wdeg_modByMonic_le hM hMw P

lemma regWeight_T_le (M : Polynomial (Polynomial F)) (hM : M.Monic) {wT : ℕ}
    (hMw : wdeg wT M ≤ M.natDegree * wT) :
    regWeight M hM wT (regT M) ≤ wT :=
  (regWeight_mk_le M hM hMw X).trans (wdeg_X_le wT)

lemma regWeight_mul_le (M : Polynomial (Polynomial F)) (hM : M.Monic) {wT : ℕ}
    (hMw : wdeg wT M ≤ M.natDegree * wT) (a b : RegRing M) :
    regWeight M hM wT (a * b) ≤ regWeight M hM wT a + regWeight M hM wT b := by
  simp only [regWeight, regRep_mul]
  exact (wdeg_modByMonic_le hM hMw _).trans (wdeg_mul_le wT _ _)

lemma regWeight_pow_le (M : Polynomial (Polynomial F)) (hM : M.Monic) (hd : 1 ≤ M.natDegree)
    {wT : ℕ} (hMw : wdeg wT M ≤ M.natDegree * wT) (a : RegRing M) (n : ℕ) :
    regWeight M hM wT (a ^ n) ≤ n * regWeight M hM wT a := by
  induction n with
  | zero => simp [regWeight_one M hM hd]
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact (regWeight_mul_le M hM hMw _ _).trans (Nat.add_le_add_right ih _)

/-- Evaluation homomorphism `π_z : RegRing M →+* F` sending `Z ↦ z` and `T ↦ t`,
defined whenever `(evalZ z M).eval t = 0` (BCIKS Appendix A.3). -/
noncomputable def regEval (M : Polynomial (Polynomial F)) (z t : F)
    (hroot : (evalZ z M).eval t = 0) : RegRing M →+* F :=
  Ideal.Quotient.lift (Ideal.span {M})
    ((Polynomial.evalRingHom t).comp (evalZ z)) fun P hP => by
      rcases Ideal.mem_span_singleton.mp hP with ⟨Q, rfl⟩
      simp [hroot]

@[simp]
lemma regEval_mk (M : Polynomial (Polynomial F)) (z t : F)
    (hroot : (evalZ z M).eval t = 0) (P : Polynomial (Polynomial F)) :
    regEval M z t hroot (regMk M P) = (evalZ z P).eval t := rfl

@[simp]
lemma regEval_ofZ (M : Polynomial (Polynomial F)) (z t : F)
    (hroot : (evalZ z M).eval t = 0) (p : Polynomial F) :
    regEval M z t hroot (regOfZ M p) = p.eval z := by
  change (evalZ z (C p)).eval t = p.eval z
  simp

@[simp]
lemma regEval_T (M : Polynomial (Polynomial F)) (z t : F)
    (hroot : (evalZ z M).eval t = 0) :
    regEval M z t hroot (regT M) = t := by
  change (evalZ z X).eval t = t
  simp

/-- Embedding of `RegRing M` into the fraction-field quotient `(RatFunc F)[T] / (M.map ι)`. -/
noncomputable def regToRatFuncQuot (M : Polynomial (Polynomial F)) :
    RegRing M →+* RatFuncQuot M :=
  Ideal.Quotient.lift (Ideal.span {M})
    ((Ideal.Quotient.mk _).comp (Polynomial.mapRingHom (algebraMap (Polynomial F) (RatFunc F))))
    fun P hP => by
      rcases Ideal.mem_span_singleton.mp hP with ⟨Q, rfl⟩
      change Ideal.Quotient.mk _ ((M * Q).map (algebraMap (Polynomial F) (RatFunc F))) = 0
      rw [Polynomial.map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      exact dvd_mul_right _ _

lemma regToRatFuncQuot_injective (M : Polynomial (Polynomial F)) (hM : M.Monic)
    (hd : 1 ≤ M.natDegree) :
    Function.Injective (regToRatFuncQuot M) := by
  let ι := algebraMap (Polynomial F) (RatFunc F)
  have hι_inj : Function.Injective ι := FaithfulSMul.algebraMap_injective _ _
  intro a b hab
  have hzero : regToRatFuncQuot M (a - b) = 0 := by rw [map_sub, hab, sub_self]
  suffices hsub : a - b = 0 from sub_eq_zero.mp hsub
  set c := a - b
  rw [← regMk_regRep M hM c] at hzero ⊢
  set P := regRep M hM c
  have hPdeg : P.natDegree < M.natDegree := regRep_natDegree_lt M hM hd c
  change Ideal.Quotient.mk _ (P.map ι) = 0 at hzero
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hzero
  have hMmap_deg : (M.map ι).natDegree = M.natDegree :=
    Polynomial.natDegree_map_eq_of_injective hι_inj M
  have hPmap_deg : (P.map ι).natDegree = P.natDegree :=
    Polynomial.natDegree_map_eq_of_injective hι_inj P
  have hPmap_zero : P.map ι = 0 := by
    by_contra hne
    have hle : (M.map ι).natDegree ≤ (P.map ι).natDegree :=
      Polynomial.natDegree_le_of_dvd hzero hne
    omega
  have hP0 : P = 0 := Polynomial.map_injective ι hι_inj (by simpa using hPmap_zero)
  rw [hP0, map_zero]

/-- If `M` is monic of degree `≥ 1` and `M.map ι` is irreducible over `RatFunc F`,
then `RatFuncQuot M` is an integral domain. -/
lemma ratFuncQuot_isDomain (M : Polynomial (Polynomial F))
    (hirr : Irreducible (M.map (algebraMap (Polynomial F) (RatFunc F)))) :
    IsDomain (RatFuncQuot M) := by
  haveI : (Ideal.span ({M.map (algebraMap (Polynomial F) (RatFunc F))} :
      Set (Polynomial (RatFunc F)))).IsPrime :=
    (PrincipalIdealRing.isMaximal_of_irreducible hirr).isPrime
  exact Ideal.Quotient.isDomain _

/-- If `M` is monic of degree `≥ 1` and `M.map ι` is irreducible over `RatFunc F`,
then `RegRing M` is an integral domain. -/
lemma regIsDomain (M : Polynomial (Polynomial F)) (hM : M.Monic) (hd : 1 ≤ M.natDegree)
    (hirr : Irreducible (M.map (algebraMap (Polynomial F) (RatFunc F)))) :
    IsDomain (RegRing M) := by
  haveI : IsDomain (RatFuncQuot M) := ratFuncQuot_isDomain M hirr
  exact Function.Injective.isDomain (regToRatFuncQuot M) (regToRatFuncQuot_injective M hM hd)

/-- Norm-and-cofactor lemma for `RegRing M`: every nonzero `a ∈ RegRing M` divides a
nonzero `r ∈ F[Z]` with `r.natDegree ≤ M.natDegree * regWeight a`. -/
lemma reg_norm_exists (M : Polynomial (Polynomial F)) (hM : M.Monic) (hd : 1 ≤ M.natDegree)
    (hirr : Irreducible (M.map (algebraMap (Polynomial F) (RatFunc F))))
    {wT : ℕ} (hMw : wdeg wT M ≤ M.natDegree * wT)
    {a : RegRing M} (ha : a ≠ 0) :
    ∃ (b : RegRing M) (r : Polynomial F),
      r ≠ 0 ∧ a * b = regOfZ M r ∧ r.natDegree ≤ M.natDegree * regWeight M hM wT a := by
  set d := M.natDegree
  -- Multiplication matrix of `a` in the `F[Z]`-basis `1, T, ..., T^(d-1)` of `RegRing M`.
  let A : Matrix (Fin d) (Fin d) (Polynomial F) :=
    Matrix.of fun i j => (regRep M hM (a * regMk M (X ^ (j : ℕ)))).coeff (i : ℕ)
  have hbasis_rep : ∀ x : RegRing M,
      x = ∑ i : Fin d, regOfZ M ((regRep M hM x).coeff (i : ℕ)) * regMk M (X ^ (i : ℕ)) := by
    intro x
    have hlt : (regRep M hM x).natDegree < d := regRep_natDegree_lt M hM hd x
    have hsum : regRep M hM x =
        ∑ i ∈ Finset.range d, C ((regRep M hM x).coeff i) * X ^ i := by
      have h1 := as_sum_range_C_mul_X_pow (regRep M hM x)
      conv_lhs => rw [h1]
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun i hi hnot => ?_
      have hgt : (regRep M hM x).natDegree < i := by
        simp only [Finset.mem_range] at hi hnot; omega
      simp [coeff_eq_zero_of_natDegree_lt hgt]
    calc x = regMk M (regRep M hM x) := (regMk_regRep M hM x).symm
      _ = regMk M (∑ i ∈ Finset.range d, C ((regRep M hM x).coeff i) * X ^ i) := by
          conv_lhs => rw [hsum]
      _ = ∑ i ∈ Finset.range d, regOfZ M ((regRep M hM x).coeff i) * regMk M (X ^ i) := by
          simp [regOfZ, map_sum, map_mul]
      _ = ∑ i : Fin d, regOfZ M ((regRep M hM x).coeff (i : ℕ)) * regMk M (X ^ (i : ℕ)) := by
          rw [← Fin.sum_univ_eq_sum_range]
  -- Define cofactor `b` from column `0` of `A.adjugate`, and norm `r = A.det`.
  let idx0 : Fin d := ⟨0, hd⟩
  let b : RegRing M := ∑ j : Fin d, regOfZ M (A.adjugate j idx0) * regMk M (X ^ (j : ℕ))
  let r : Polynomial F := A.det
  have hab : a * b = regOfZ M r := by
    calc a * b
        = ∑ j : Fin d, regOfZ M (A.adjugate j idx0) * (a * regMk M (X ^ (j : ℕ))) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ j : Fin d, regOfZ M (A.adjugate j idx0) *
            (∑ i : Fin d, regOfZ M (A i j) * regMk M (X ^ (i : ℕ))) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          conv_lhs => rw [hbasis_rep (a * regMk M (X ^ (j : ℕ)))]
          rfl
      _ = ∑ i : Fin d, regOfZ M ((A * A.adjugate) i idx0) * regMk M (X ^ (i : ℕ)) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Matrix.mul_apply, map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [map_mul]; ring
      _ = ∑ i : Fin d, regOfZ M (if i = idx0 then r else 0) * regMk M (X ^ (i : ℕ)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Matrix.mul_adjugate, Matrix.smul_apply, Matrix.one_apply]
          split_ifs <;> simp [r]
      _ = regOfZ M r := by
          rw [Finset.sum_eq_single idx0]
          · simp [idx0]
          · intro i _ hi
            rw [if_neg hi, map_zero, zero_mul]
          · intro h; exact absurd (Finset.mem_univ idx0) h
  -- Step 1: Show `r = A.det ≠ 0` by passing to the integral domain `RatFuncQuot M`.
  have hr_ne : r ≠ 0 := by
    intro hr0
    let ι := algebraMap (Polynomial F) (RatFunc F)
    have hι_inj : Function.Injective ι := FaithfulSMul.algebraMap_injective _ _
    haveI : IsDomain (RatFuncQuot M) := ratFuncQuot_isDomain M hirr
    let AK : Matrix (Fin d) (Fin d) (RatFunc F) := A.map ι
    have hdet0 : AK.det = 0 := by
      have hmap : AK.det = ι A.det := (RingHom.map_det ι A).symm
      rw [hmap]
      change ι r = 0
      rw [hr0, map_zero]
    obtain ⟨v, hv_ne, hAv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    let qK : Polynomial (RatFunc F) →+* RatFuncQuot M :=
      Ideal.Quotient.mk (Ideal.span ({M.map ι} : Set (Polynomial (RatFunc F))))
    let P_v : Polynomial (RatFunc F) := ∑ j : Fin d, C (v j) * X ^ (j : ℕ)
    have hPv_coeff : ∀ j : Fin d, P_v.coeff (j : ℕ) = v j := by
      intro j
      simp only [P_v, finset_sum_coeff]
      rw [Finset.sum_eq_single j]
      · rw [coeff_C_mul_X_pow, if_pos rfl]
      · intro j' _ hj'
        have hne : (j : ℕ) ≠ (j' : ℕ) := fun h => hj' (Fin.ext h.symm)
        rw [coeff_C_mul_X_pow, if_neg hne]
      · intro h; exact absurd (Finset.mem_univ j) h
    have hPv_ne : P_v ≠ 0 := by
      intro h0
      apply hv_ne
      funext j
      rw [← hPv_coeff j, h0, coeff_zero]
      rfl
    have hPv_deg : P_v.natDegree < d := by
      refine lt_of_le_of_lt (natDegree_sum_le _ _) ?_
      rw [Finset.fold_max_lt]
      refine ⟨hd, fun j _ => ?_⟩
      exact lt_of_le_of_lt (natDegree_C_mul_X_pow_le (v j) (j : ℕ)) j.isLt
    have hxK_ne : qK P_v ≠ 0 := by
      intro h0
      change Ideal.Quotient.mk _ P_v = 0 at h0
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h0
      have hle : (M.map ι).natDegree ≤ P_v.natDegree := Polynomial.natDegree_le_of_dvd h0 hPv_ne
      have hMdeg : (M.map ι).natDegree = d := Polynomial.natDegree_map_eq_of_injective hι_inj M
      omega
    have hmul0 : regToRatFuncQuot M a * qK P_v = 0 := by
      have hstep : ∀ j : Fin d,
          regToRatFuncQuot M a * qK (X ^ (j : ℕ)) =
            ∑ i : Fin d, qK (C (AK i j)) * qK (X ^ (i : ℕ)) := by
        intro j
        have h1 : regToRatFuncQuot M (a * regMk M (X ^ (j : ℕ))) =
            regToRatFuncQuot M a * qK (X ^ (j : ℕ)) := by
          rw [map_mul]
          congr 1
          change qK ((X ^ (j : ℕ)).map ι) = qK (X ^ (j : ℕ))
          rw [Polynomial.map_pow, Polynomial.map_X]
        rw [← h1]
        conv_lhs => rw [hbasis_rep (a * regMk M (X ^ (j : ℕ)))]
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_mul]
        congr 1
        · change qK ((C (A i j)).map ι) = qK (C (AK i j))
          rw [Polynomial.map_C]
          rfl
        · change qK ((X ^ (i : ℕ)).map ι) = qK (X ^ (i : ℕ))
          rw [Polynomial.map_pow, Polynomial.map_X]
      calc regToRatFuncQuot M a * qK P_v
          = ∑ j : Fin d, qK (C (v j)) * (regToRatFuncQuot M a * qK (X ^ (j : ℕ))) := by
            simp only [P_v, map_sum, map_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
        _ = ∑ j : Fin d, qK (C (v j)) *
              (∑ i : Fin d, qK (C (AK i j)) * qK (X ^ (i : ℕ))) := by
            refine Finset.sum_congr rfl fun j _ => by rw [hstep j]
        _ = ∑ i : Fin d, qK (C (AK.mulVec v i)) * qK (X ^ (i : ℕ)) := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            simp only [Matrix.mulVec, dotProduct, map_sum, Finset.sum_mul, map_mul]
            refine Finset.sum_congr rfl fun j _ => by ring
        _ = 0 := by
            refine Finset.sum_eq_zero fun i _ => ?_
            rw [congrFun hAv i, Pi.zero_apply, map_zero, map_zero, zero_mul]
    have haK0 : regToRatFuncQuot M a = 0 :=
      (mul_eq_zero.mp hmul0).resolve_right hxK_ne
    exact ha (regToRatFuncQuot_injective M hM hd (by simpa using haK0))
  -- Step 2: Bound `r.natDegree = A.det.natDegree ≤ d * regWeight a`.
  have hA_entry : ∀ i j : Fin d, A i j ≠ 0 →
      (A i j).natDegree + wT * (i : ℕ) ≤ regWeight M hM wT a + wT * (j : ℕ) := by
    intro i j hij
    have hw : regWeight M hM wT (a * regMk M (X ^ (j : ℕ))) ≤
        regWeight M hM wT a + wT * (j : ℕ) := by
      calc regWeight M hM wT (a * regMk M (X ^ (j : ℕ)))
          ≤ regWeight M hM wT a + regWeight M hM wT (regMk M (X ^ (j : ℕ))) :=
            regWeight_mul_le M hM hMw _ _
        _ ≤ regWeight M hM wT a + wdeg wT (X ^ (j : ℕ)) :=
            Nat.add_le_add_left (regWeight_mk_le M hM hMw _) _
        _ ≤ regWeight M hM wT a + (j : ℕ) * wdeg wT X :=
            Nat.add_le_add_left (wdeg_pow_le wT X (j : ℕ)) _
        _ ≤ regWeight M hM wT a + (j : ℕ) * wT :=
            Nat.add_le_add_left (Nat.mul_le_mul_left _ (wdeg_X_le wT)) _
        _ = regWeight M hM wT a + wT * (j : ℕ) := by rw [mul_comm]
    exact (le_wdeg_of_coeff_ne_zero (w := wT) hij).trans hw
  have hr_deg : r.natDegree ≤ d * regWeight M hM wT a := by
    change A.det.natDegree ≤ d * regWeight M hM wT a
    rw [Matrix.det_apply]
    refine natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
    have hsmul : (Equiv.Perm.sign σ • ∏ j : Fin d, A (σ j) j).natDegree ≤
        (∏ j : Fin d, A (σ j) j).natDegree := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1
      · rw [h1, one_smul]
      · rw [h1, Units.neg_smul, one_smul, natDegree_neg]
    refine hsmul.trans ?_
    by_cases hprod0 : (∏ j : Fin d, A (σ j) j) = 0
    · simp [hprod0]
    · have hne : ∀ j : Fin d, A (σ j) j ≠ 0 := by
        intro j h0
        exact hprod0 (Finset.prod_eq_zero (Finset.mem_univ j) h0)
      have hdeg_prod : (∏ j : Fin d, A (σ j) j).natDegree ≤
          ∑ j : Fin d, (A (σ j) j).natDegree := natDegree_prod_le _ _
      have hsum_le :
          (∑ j : Fin d, (A (σ j) j).natDegree) + wT * (∑ j : Fin d, (σ j : ℕ)) ≤
            d * regWeight M hM wT a + wT * (∑ j : Fin d, (j : ℕ)) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        have hconst : d * regWeight M hM wT a = ∑ _j : Fin d, regWeight M hM wT a := by
          simp
        rw [hconst, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun j _ => hA_entry (σ j) j (hne j)
      have hperm_sum : (∑ j : Fin d, (σ j : ℕ)) = ∑ j : Fin d, (j : ℕ) :=
        Equiv.sum_comp σ (fun j : Fin d => (j : ℕ))
      rw [hperm_sum] at hsum_le
      omega
  exact ⟨b, r, hr_ne, hab, hr_deg⟩

/-- **BCIKS Lemma A.1**: If `a ∈ RegRing M` vanishes under `regEval M z (t z)` for more
than `M.natDegree * regWeight M hM wT a` values of `z ∈ S`, then `a = 0`. -/
theorem reg_eq_zero_of_card_eval_gt [DecidableEq F]
    (M : Polynomial (Polynomial F)) (hM : M.Monic) (hd : 1 ≤ M.natDegree)
    (hirr : Irreducible (M.map (algebraMap (Polynomial F) (RatFunc F))))
    {wT : ℕ} (hMw : wdeg wT M ≤ M.natDegree * wT)
    (a : RegRing M) (S : Finset F) (t : F → F)
    (hroot : ∀ z ∈ S, (evalZ z M).eval (t z) = 0)
    (hzero : ∀ z (hz : z ∈ S), regEval M z (t z) (hroot z hz) a = 0)
    (hcard : M.natDegree * regWeight M hM wT a < S.card) :
    a = 0 := by
  by_contra ha
  obtain ⟨b, r, hr_ne, hab, hr_deg⟩ := reg_norm_exists M hM hd hirr hMw ha
  have hroots : ∀ z ∈ S, r.eval z = 0 := by
    intro z hz
    have h1 := congrArg (regEval M z (t z) (hroot z hz)) hab
    rw [map_mul, hzero z hz, zero_mul, regEval_ofZ] at h1
    exact h1.symm
  have hsub : S.val ⊆ r.roots := by
    intro z hz
    rw [mem_roots hr_ne]
    exact hroots z hz
  have hScard : S.card ≤ r.natDegree := by
    calc S.card = S.val.card := rfl
      _ ≤ r.roots.card := Multiset.card_le_card (Finset.val_le_iff_val_subset.mpr hsub)
      _ ≤ r.natDegree := card_roots' r
  omega

end RegularRing

section TruncatedHensel

variable {F : Type*} [Field F]

/-- If `f.coeff m = 0` for all `m < l` (`1 ≤ l`), then `(f ^ s).coeff m = 0` for all `m < s * l`. -/
private lemma coeff_pow_eq_zero_of_lt {R : Type*} [CommRing R] {f : Polynomial R} {l : ℕ}
    (hf : ∀ m < l, f.coeff m = 0) (s : ℕ) :
    ∀ m < s * l, (f ^ s).coeff m = 0 := by
  induction s with
  | zero => intro m hm; omega
  | succ s ih =>
    intro m hm
    rw [pow_succ, coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    have hsum : x.1 + x.2 = m := Finset.mem_antidiagonal.mp hx
    by_cases h1 : x.1 < s * l
    · rw [ih x.1 h1, zero_mul]
    · have h2 : x.2 < l := by
        have : (s + 1) * l = s * l + l := Nat.succ_mul s l
        omega
      rw [hf x.2 h2, mul_zero]

/-- If `δ.coeff m = 0` for all `m < l`, then `(g * δ).coeff l = g.coeff 0 * δ.coeff l`. -/
private lemma coeff_mul_eq_coeff_zero_mul {R : Type*} [CommRing R] {g δ : Polynomial R} {l : ℕ}
    (hδ : ∀ m < l, δ.coeff m = 0) :
    (g * δ).coeff l = g.coeff 0 * δ.coeff l := by
  rw [coeff_mul]
  rw [Finset.sum_eq_single (0, l)]
  · intro x hx hne
    have hsum : x.1 + x.2 = l := Finset.mem_antidiagonal.mp hx
    have hlt : x.2 < l := by
      by_contra hge
      have h1 : x.1 = 0 := by omega
      have h2 : x.2 = l := by omega
      exact hne (Prod.ext h1 h2)
    rw [hδ x.2 hlt, mul_zero]
  · intro h; exact absurd (Finset.mem_antidiagonal.mpr (zero_add l)) h

/-- Uniqueness of truncated Hensel lifts over a field `F`. -/
lemma hensel_unique_over_field (R : Polynomial (Polynomial F)) (p q : Polynomial F) (N : ℕ)
    (h0 : p.coeff 0 = q.coeff 0)
    (hderiv : (evalZ 0 R.derivative).eval (q.coeff 0) ≠ 0)
    (hp : ∀ l ≤ N, (evalY p R).coeff l = 0)
    (hq : ∀ l ≤ N, (evalY q R).coeff l = 0) :
    ∀ l ≤ N, p.coeff l = q.coeff l := by
  intro l
  induction l using Nat.strong_induction_on with
  | h l ih =>
    intro hlN
    by_cases hl0 : l = 0
    · subst hl0; exact h0
    have hl_pos : 1 ≤ l := by omega
    set δ := p - q
    have hδ_lt : ∀ m < l, δ.coeff m = 0 := by
      intro m hm
      rw [show δ = p - q from rfl, coeff_sub, ih m hm (by omega), sub_self]
    have hpq : p = q + δ := by ring
    have hdiff0 : (evalY p R - evalY q R).coeff l = 0 := by
      rw [coeff_sub, hp l hlN, hq l hlN, sub_self]
    have hRsum : R = ∑ j ∈ Finset.range (R.natDegree + 1), C (R.coeff j) * X ^ j :=
      as_sum_range_C_mul_X_pow R
    have heval_diff :
        (evalY p R - evalY q R).coeff l =
          (evalZ 0 R.derivative).eval (q.coeff 0) * δ.coeff l := by
      conv_lhs => rw [hRsum, map_sum, map_sum, ← Finset.sum_sub_distrib, finset_sum_coeff]
      have hterm : ∀ j ∈ Finset.range (R.natDegree + 1),
          (evalY p (C (R.coeff j) * X ^ j) - evalY q (C (R.coeff j) * X ^ j)).coeff l =
            ((R.coeff j).eval 0 * (j : F) * (q.coeff 0) ^ (j - 1)) * δ.coeff l := by
        intro j _
        simp only [map_mul, map_pow, evalY_C, evalY_X, ← mul_sub]
        rw [hpq, add_pow]
        by_cases hj0 : j = 0
        · subst hj0; simp
        have hsplit :
            (∑ s ∈ Finset.range (j + 1), q ^ s * δ ^ (j - s) * (j.choose s : Polynomial F)) - q ^ j =
              ∑ s ∈ Finset.range j, q ^ s * δ ^ (j - s) * (j.choose s : Polynomial F) := by
          rw [Finset.sum_range_succ]; simp
        rw [hsplit, Finset.mul_sum, finset_sum_coeff]
        have hj1 : j - 1 < j := by omega
        rw [Finset.sum_eq_single (j - 1)]
        · have hsub1 : j - (j - 1) = 1 := by omega
          have hch : j.choose (j - 1) = j := by
            rw [← Nat.choose_symm (by omega : j - 1 ≤ j), hsub1, Nat.choose_one_right]
          rw [hsub1, pow_one, hch]
          have hrw : R.coeff j * (q ^ (j - 1) * δ * (j : Polynomial F)) =
              (R.coeff j * (j : Polynomial F) * q ^ (j - 1)) * δ := by ring
          rw [hrw, coeff_mul_eq_coeff_zero_mul hδ_lt]
          congr 1
          simp only [coeff_zero_eq_eval_zero, eval_mul, eval_natCast, eval_pow]
        · intro s hs hne
          have hs_lt : s < j := Finset.mem_range.mp hs
          have hge2 : 2 ≤ j - s := by omega
          have hpow0 : ∀ m ≤ l, (δ ^ (j - s)).coeff m = 0 := by
            intro m hm
            apply coeff_pow_eq_zero_of_lt hδ_lt (j - s) m
            have : 2 * l ≤ (j - s) * l := Nat.mul_le_mul_right l hge2
            omega
          have hrw : R.coeff j * (q ^ s * δ ^ (j - s) * (j.choose s : Polynomial F)) =
              (R.coeff j * q ^ s * (j.choose s : Polynomial F)) * δ ^ (j - s) := by ring
          rw [hrw, coeff_mul]
          refine Finset.sum_eq_zero fun x hx => ?_
          have hle : x.2 ≤ l := by
            have := Finset.mem_antidiagonal.mp hx; omega
          rw [hpow0 x.2 hle, mul_zero]
        · intro h; exact absurd (Finset.mem_range.mpr hj1) h
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
      congr 1
      have hderiv_eval :
          (evalZ 0 R.derivative).eval (q.coeff 0) =
            ∑ j ∈ Finset.range (R.natDegree + 1),
              (R.coeff j).eval 0 * (j : F) * (q.coeff 0) ^ (j - 1) := by
        conv_lhs => rw [hRsum, derivative_sum]
        rw [map_sum, eval_finset_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [derivative_C_mul_X_pow]
        by_cases hj0 : j = 0
        · subst hj0; simp
        · rw [map_mul, map_pow, evalZ_C, evalZ_X, eval_mul, eval_C, eval_pow, eval_X]
          simp [eval_mul, eval_natCast, mul_comm, mul_left_comm]
      exact hderiv_eval.symm
    rw [heval_diff] at hdiff0
    have hδ0 : δ.coeff l = 0 := (mul_eq_zero.mp hdiff0).resolve_left hderiv
    rw [show δ = p - q from rfl, coeff_sub] at hδ0
    exact sub_eq_zero.mp hδ0

/-- Evaluating `X = 0` in `F[Z][X]` extracts the constant coefficient in `F[Z]`. -/
lemma evalX_zero (p : Polynomial (Polynomial F)) : evalX 0 p = p.coeff 0 := by
  rw [evalX, coe_eval₂RingHom, map_zero, eval₂_at_zero, RingHom.id_apply]

/-- Commutation between `evalZ 0 ∘ derivative ∘ evalZ_Y z` and `evalZ z ∘ derivative ∘ evalX_Y 0`. -/
lemma evalZ_zero_derivative_evalZ_Y (R : Polynomial (Polynomial (Polynomial F))) (z : F) :
    evalZ 0 (evalZ_Y z R).derivative = evalZ z (evalX_Y 0 R).derivative := by
  ext j
  simp only [evalZ, evalZ_Y, evalX_Y, coe_mapRingHom, coeff_map, coeff_derivative]
  simp only [coe_evalRingHom, evalX_zero, eval_mul, eval_natCast, eval_add, eval_one,
    ← coeff_zero_eq_eval_zero, coeff_map]

/-- Recursive sequence `β_t ∈ F[Z]` for the linear (`deg_Y R ≤ 1`) truncated Hensel lift. -/
private noncomputable def linearLiftSeq (R : Polynomial (Polynomial (Polynomial F))) :
    ℕ → Polynomial F
  | 0 => -((R.coeff 0).coeff 0)
  | t + 1 =>
    -(((R.coeff 1).coeff 0) ^ (t + 1) * ((R.coeff 0).coeff (t + 1))) -
      ∑ i ∈ (Finset.Icc 1 (t + 1)).attach,
        ((R.coeff 1).coeff 0) ^ (i.1 - 1) * ((R.coeff 1).coeff i.1) *
          linearLiftSeq R (t + 1 - i.1)
termination_by t => t
decreasing_by
  have hi := Finset.mem_Icc.mp i.2
  omega

private lemma linearLiftSeq_zero (R : Polynomial (Polynomial (Polynomial F))) :
    linearLiftSeq R 0 = -((R.coeff 0).coeff 0) := by
  rw [linearLiftSeq]

private lemma linearLiftSeq_succ (R : Polynomial (Polynomial (Polynomial F))) (t : ℕ) (ht : 1 ≤ t) :
    linearLiftSeq R t =
      -(((R.coeff 1).coeff 0) ^ t * ((R.coeff 0).coeff t)) -
        ∑ i ∈ Finset.Icc 1 t,
          ((R.coeff 1).coeff 0) ^ (i - 1) * ((R.coeff 1).coeff i) * linearLiftSeq R (t - i) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  rw [linearLiftSeq]
  congr 1
  exact Finset.sum_attach (Finset.Icc 1 (m + 1)) fun i =>
    ((R.coeff 1).coeff 0) ^ (i - 1) * ((R.coeff 1).coeff i) * linearLiftSeq R (m + 1 - i)

/-- **Linear (`deg_Y R ≤ 1`) truncated Hensel lift** directly in `F[Z]`, with denominator
`ζ ^ (t + 1)` where `ζ = (R.coeff 1).coeff 0`. -/
theorem linear_hensel_lift (R : Polynomial (Polynomial (Polynomial F)))
    (hRdeg : R.natDegree ≤ 1) (q0 D : ℕ)
    (hR : ∀ j i, ((R.coeff j).coeff i) ≠ 0 → ((R.coeff j).coeff i).natDegree + q0 * j ≤ D)
    (hζ_ne : (R.coeff 1).coeff 0 ≠ 0) :
    ∃ β : ℕ → Polynomial F,
      (∀ t, (β t).natDegree ≤ (t + 1) * D - t * q0) ∧
      (∀ (z : F) (P : Polynomial F) (N : ℕ),
        ((R.coeff 1).coeff 0).eval z ≠ 0 →
        evalY P (evalZ_Y z R) = 0 →
        ∀ t ≤ N, (β t).eval z = (((R.coeff 1).coeff 0).eval z) ^ (t + 1) * P.coeff t) := by
  set ζ : Polynomial F := (R.coeff 1).coeff 0
  have hζ_deg : ζ.natDegree + q0 ≤ D := by
    simpa [ζ] using hR 1 0 hζ_ne
  have hq0_le_D : q0 ≤ D := by omega
  let β := linearLiftSeq R
  have hβ0 : β 0 = -((R.coeff 0).coeff 0) := linearLiftSeq_zero R
  have hβ_succ : ∀ t, 1 ≤ t →
      β t = -(ζ ^ t * ((R.coeff 0).coeff t)) -
        ∑ i ∈ Finset.Icc 1 t, ζ ^ (i - 1) * ((R.coeff 1).coeff i) * β (t - i) :=
    linearLiftSeq_succ R
  refine ⟨β, ?_, ?_⟩
  · -- Degree bound: `(β t).natDegree ≤ (t + 1) * D - t * q0`.
    intro t
    induction t using Nat.strong_induction_on with
    | h t ih =>
      by_cases ht : t = 0
      · subst ht
        rw [hβ0, natDegree_neg]
        by_cases h0 : (R.coeff 0).coeff 0 = 0
        · simp [h0]
        · simpa using hR 0 0 h0
      · have ht1 : 1 ≤ t := by omega
        rw [hβ_succ t ht1]
        refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
        · rw [natDegree_neg]
          by_cases h0 : (R.coeff 0).coeff t = 0
          · simp [h0]
          · have h0_deg : ((R.coeff 0).coeff t).natDegree ≤ D := by simpa using hR 0 t h0
            have h1 := (natDegree_mul_le (p := ζ ^ t) (q := (R.coeff 0).coeff t)).trans
              (Nat.add_le_add (natDegree_pow_le) h0_deg)
            have hmul : t * ζ.natDegree + t * q0 ≤ t * D := by
              rw [← mul_add]; exact Nat.mul_le_mul_left t hζ_deg
            have htd : (t + 1) * D = t * D + D := Nat.succ_mul t D
            omega
        · refine natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
          have hi' := Finset.mem_Icc.mp hi
          by_cases h1 : (R.coeff 1).coeff i = 0
          · simp [h1]
          · have h1_deg : ((R.coeff 1).coeff i).natDegree + q0 ≤ D := by
              simpa using hR 1 i h1
            have hih := ih (t - i) (by omega)
            have hmul1 : (ζ ^ (i - 1) * (R.coeff 1).coeff i * β (t - i)).natDegree ≤
                (i - 1) * ζ.natDegree + ((R.coeff 1).coeff i).natDegree + (β (t - i)).natDegree := by
              refine (natDegree_mul_le).trans (Nat.add_le_add_right ?_ _)
              exact (natDegree_mul_le).trans (Nat.add_le_add_right natDegree_pow_le _)
            have hle_i : (i - 1) * ζ.natDegree + (i - 1) * q0 ≤ (i - 1) * D := by
              rw [← mul_add]; exact Nat.mul_le_mul_left (i - 1) hζ_deg
            have hsub_q : (t - i) * q0 ≤ (t - i + 1) * D := by
              calc (t - i) * q0 ≤ (t - i) * D := Nat.mul_le_mul_left _ hq0_le_D
                _ ≤ (t - i + 1) * D := Nat.mul_le_mul_right D (by omega)
            have hsum_d : (i - 1) * D + D + (t - i + 1) * D = (t + 1) * D := by
              have : (i - 1) + 1 + (t - i + 1) = t + 1 := by omega
              nlinarith
            have hsum_q : (i - 1) * q0 + q0 + (t - i) * q0 = t * q0 := by
              have : (i - 1) + 1 + (t - i) = t := by omega
              nlinarith
            omega
  · -- Specialization identity: `(β t).eval z = (ζ.eval z) ^ (t + 1) * P.coeff t`.
    intro z P N hζz hRP t htN
    have hR_eq : R = C (R.coeff 0) + C (R.coeff 1) * X := by
      have h1 := as_sum_range_C_mul_X_pow R
      rw [h1]
      have hsub : Finset.range (R.natDegree + 1) ⊆ Finset.range 2 :=
        Finset.range_mono (by omega)
      rw [Finset.sum_subset hsub]
      · simp [Finset.sum_range_succ]
      · intro j hj hnot
        have hgt : R.natDegree < j := by
          simp only [Finset.mem_range] at hj hnot; omega
        simp [coeff_eq_zero_of_natDegree_lt hgt]
    have hlin : evalZ z (R.coeff 0) + evalZ z (R.coeff 1) * P = 0 := by
      rw [hR_eq, map_add, map_mul, evalZ_Y, coe_mapRingHom, Polynomial.map_C,
        Polynomial.map_C, Polynomial.map_X, map_add, map_mul, evalY_C, evalY_C, evalY_X] at hRP
      exact hRP
    induction t using Nat.strong_induction_on with
    | h t ih =>
      have hct : (evalZ z (R.coeff 0) + evalZ z (R.coeff 1) * P).coeff t = 0 := by
        rw [hlin, coeff_zero]
      rw [coeff_add, coeff_mul] at hct
      have heval_c : ∀ j i, (evalZ z (R.coeff j)).coeff i = ((R.coeff j).coeff i).eval z := by
        intro j i; simp [evalZ]
      by_cases ht0 : t = 0
      · subst ht0
        simp only [Finset.antidiagonal_zero, Finset.sum_singleton, heval_c] at hct
        rw [hβ0, eval_neg, pow_one]
        change -((R.coeff 0).coeff 0).eval z = ((R.coeff 1).coeff 0).eval z * P.coeff 0
        linear_combination -hct
      · have ht1 : 1 ≤ t := by omega
        -- Split the antidiagonal sum into `i = 0` and `1 ≤ i ≤ t`.
        have hsum_anti :
            (∑ x ∈ Finset.antidiagonal t, (evalZ z (R.coeff 1)).coeff x.1 * P.coeff x.2) =
              ζ.eval z * P.coeff t +
                ∑ i ∈ Finset.Icc 1 t, ((R.coeff 1).coeff i).eval z * P.coeff (t - i) := by
          rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
            (fun a b => (evalZ z (R.coeff 1)).coeff a * P.coeff b) t]
          rw [Finset.sum_range_eq_add_Ico _ (by omega : 0 < t + 1)]
          congr 1
          · simp [heval_c, ζ]
          · have hIco : Finset.Ico 1 (t + 1) = Finset.Icc 1 t := rfl
            rw [hIco]
            refine Finset.sum_congr rfl fun i _ => by rw [heval_c]
        rw [hsum_anti, heval_c] at hct
        rw [hβ_succ t ht1, eval_sub, eval_neg, eval_mul, eval_pow, eval_finset_sum]
        have hsum_eval :
            (∑ i ∈ Finset.Icc 1 t,
              (ζ ^ (i - 1) * (R.coeff 1).coeff i * β (t - i)).eval z) =
              (ζ.eval z) ^ t *
                (∑ i ∈ Finset.Icc 1 t, ((R.coeff 1).coeff i).eval z * P.coeff (t - i)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i hi => ?_
          have hi' := Finset.mem_Icc.mp hi
          rw [eval_mul, eval_mul, eval_pow, ih (t - i) (by omega) (by omega)]
          have hexp : i - 1 + (t - i + 1) = t := by omega
          calc (ζ.eval z) ^ (i - 1) * ((R.coeff 1).coeff i).eval z *
                ((ζ.eval z) ^ (t - i + 1) * P.coeff (t - i))
              = ((ζ.eval z) ^ (i - 1) * (ζ.eval z) ^ (t - i + 1)) *
                  (((R.coeff 1).coeff i).eval z * P.coeff (t - i)) := by ring
            _ = (ζ.eval z) ^ t * (((R.coeff 1).coeff i).eval z * P.coeff (t - i)) := by
                rw [← pow_add, hexp]
        rw [hsum_eval]
        have hmul_eq : (ζ.eval z) ^ t *
            (((R.coeff 0).coeff t).eval z +
              (ζ.eval z * P.coeff t +
                ∑ i ∈ Finset.Icc 1 t, ((R.coeff 1).coeff i).eval z * P.coeff (t - i))) = 0 := by
          rw [hct, mul_zero]
        have hpow : (ζ.eval z) ^ (t + 1) = (ζ.eval z) ^ t * ζ.eval z := pow_succ _ _
        rw [hpow]
        linear_combination -hmul_eq

/-- Weight bound on coefficients of powers `B ^ s` in `(RegRing M)[V]`. -/
private lemma regWeight_pow_coeff_le (M : Polynomial (Polynomial F)) (hM : M.Monic)
    (hd : 1 ≤ M.natDegree) {wT : ℕ} (hMw : wdeg wT M ≤ M.natDegree * wT)
    (A_base B_slope M_ξ : ℕ) (B : Polynomial (RegRing M))
    (hB : ∀ l, B.coeff l ≠ 0 → regWeight M hM wT (B.coeff l) + M_ξ ≤ A_base + l * B_slope)
    (s : ℕ) :
    ∀ m, (B ^ s).coeff m ≠ 0 →
      regWeight M hM wT ((B ^ s).coeff m) + s * M_ξ ≤ s * A_base + m * B_slope := by
  induction s with
  | zero =>
    intro m hm
    rw [pow_zero, coeff_one] at hm ⊢
    by_cases hm0 : m = 0
    · subst hm0; simp [regWeight_one M hM hd]
    · simp [hm0] at hm
  | succ s ih =>
    intro m hm
    rw [pow_succ, coeff_mul] at hm ⊢
    have hterm : ∀ x ∈ Finset.antidiagonal m,
        ((B ^ s).coeff x.1 * B.coeff x.2) ≠ 0 →
          regWeight M hM wT ((B ^ s).coeff x.1 * B.coeff x.2) + (s + 1) * M_ξ ≤
            (s + 1) * A_base + m * B_slope := by
      intro x hx hne
      have h1 := ih x.1 (left_ne_zero_of_mul hne)
      have h2 := hB x.2 (right_ne_zero_of_mul hne)
      have hmul := regWeight_mul_le M hM hMw ((B ^ s).coeff x.1) (B.coeff x.2)
      have hsum : x.1 + x.2 = m := Finset.mem_antidiagonal.mp hx
      have hsm1 : (s + 1) * M_ξ = s * M_ξ + M_ξ := Nat.succ_mul s M_ξ
      have hsm2 : (s + 1) * A_base = s * A_base + A_base := Nat.succ_mul s A_base
      have hsm3 : m * B_slope = x.1 * B_slope + x.2 * B_slope := by rw [← add_mul, hsum]
      omega
    -- Wait: sum_le needs a bound on every summand, including zero summands!
    -- Since the total sum is nonzero, `(s + 1) * M_ξ ≤ (s + 1) * A_base + m * B_slope`!
    obtain ⟨x₀, hx₀, hx₀_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
    have hM_le : (s + 1) * M_ξ ≤ (s + 1) * A_base + m * B_slope := by
      have := hterm x₀ hx₀ hx₀_ne; omega
    have hsum_le : regWeight M hM wT (∑ x ∈ Finset.antidiagonal m, (B ^ s).coeff x.1 * B.coeff x.2) ≤
        (s + 1) * A_base + m * B_slope - (s + 1) * M_ξ := by
      refine regWeight_sum_le M hM wT _ _ _ fun x hx => ?_
      by_cases h0 : (B ^ s).coeff x.1 * B.coeff x.2 = 0
      · simp [h0]
      · have := hterm x hx h0; omega
    exact Nat.add_le_of_le_sub hM_le hsum_le

/-- If `B₁` and `B₂` agree on `coeff m` for all `m < t` and have `coeff 0 = 0`, then:
1. `(B₁ ^ s).coeff m = (B₂ ^ s).coeff m` for all `s` and all `m < t`.
2. For `s ≥ 2`, `(B₁ ^ s).coeff t = (B₂ ^ s).coeff t` as well. -/
private lemma coeff_pow_eq_of_coeff_eq_lt {R : Type*} [CommRing R]
    (B₁ B₂ : Polynomial R) (t : ℕ)
    (h0₁ : B₁.coeff 0 = 0) (h0₂ : B₂.coeff 0 = 0)
    (hlt : ∀ m < t, B₁.coeff m = B₂.coeff m) :
    (∀ s m, m < t → (B₁ ^ s).coeff m = (B₂ ^ s).coeff m) ∧
    (∀ s, 2 ≤ s → (B₁ ^ s).coeff t = (B₂ ^ s).coeff t) := by
  have hpart1 : ∀ s m, m < t → (B₁ ^ s).coeff m = (B₂ ^ s).coeff m := by
    intro s
    induction s with
    | zero => intro m _; rfl
    | succ s ih =>
      intro m hm
      rw [pow_succ, pow_succ, coeff_mul, coeff_mul]
      refine Finset.sum_congr rfl fun x hx => ?_
      have hsum : x.1 + x.2 = m := Finset.mem_antidiagonal.mp hx
      rw [ih x.1 (by omega), hlt x.2 (by omega)]
  refine ⟨hpart1, ?_⟩
  intro s hs
  cases s with
  | zero => omega
  | succ s =>
    have hs1 : 1 ≤ s := by omega
    rw [pow_succ, pow_succ, coeff_mul, coeff_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hsum : x.1 + x.2 = t := Finset.mem_antidiagonal.mp hx
    by_cases hx2 : x.2 = 0
    · rw [hx2, h0₁, h0₂, mul_zero, mul_zero]
    · by_cases hx1 : x.1 = 0
      · have hp1 : (B₁ ^ s).coeff 0 = 0 := by
          cases s with
          | zero => omega
          | succ s' => rw [pow_succ, mul_coeff_zero, h0₁, mul_zero]
        have hp2 : (B₂ ^ s).coeff 0 = 0 := by
          cases s with
          | zero => omega
          | succ s' => rw [pow_succ, mul_coeff_zero, h0₂, mul_zero]
        rw [hx1, hp1, hp2, zero_mul, zero_mul]
      · rw [hpart1 s x.1 (by omega), hlt x.2 (by omega)]

/-- Recursive sequence `β_t ∈ RegRing M` driven by an operator `Φ : (RegRing M)[V] → (RegRing M)[V]`. -/
private noncomputable def higherLiftSeq {M : Polynomial (Polynomial F)}
    (Φ : Polynomial (RegRing M) → Polynomial (RegRing M)) : ℕ → RegRing M
  | 0 => regT M
  | t + 1 =>
    -(Φ (∑ l ∈ (Finset.Ico 1 (t + 1)).attach,
      C (higherLiftSeq Φ l.1) * X ^ l.1)).coeff (t + 1)
termination_by t => t
decreasing_by
  have hl := Finset.mem_Ico.mp l.2
  omega

private lemma higherLiftSeq_zero {M : Polynomial (Polynomial F)}
    (Φ : Polynomial (RegRing M) → Polynomial (RegRing M)) :
    higherLiftSeq Φ 0 = regT M := by
  rw [higherLiftSeq]

private lemma higherLiftSeq_succ {M : Polynomial (Polynomial F)}
    (Φ : Polynomial (RegRing M) → Polynomial (RegRing M)) (t : ℕ) (ht : 1 ≤ t) :
    higherLiftSeq Φ t = -(Φ (∑ l ∈ Finset.Ico 1 t, C (higherLiftSeq Φ l) * X ^ l)).coeff t := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  rw [higherLiftSeq]
  congr 3
  exact Finset.sum_attach (Finset.Ico 1 (m + 1)) fun l => C (higherLiftSeq Φ l) * X ^ l

/-- Nonvanishing criterion for the derivative element `ξ`: if `Pξ ∈ F[Z][T]` satisfies
`C W * Pξ(W * Y) = C (W^(d - 1)) * R0.derivative` and `H ∣ R0`, then `resultant R0 R0' d m' ≠ 0`
forces `regMk (monicize H) Pξ ≠ 0`. -/
private lemma regMk_ne_zero_of_resultant_ne_zero
    {H R0 Pξ : Polynomial (Polynomial F)} (hdH : 1 ≤ H.natDegree)
    {d m' : ℕ} (hd1 : 1 ≤ d)
    (hR0_deg : R0.natDegree ≤ d) (hR0'_deg : R0.derivative.natDegree ≤ m')
    (hHdvd : H ∣ R0)
    (hPξ_comp : C H.leadingCoeff * Pξ.comp (C H.leadingCoeff * X) =
      C (H.leadingCoeff ^ (d - 1)) * R0.derivative)
    (hres : R0.resultant R0.derivative d m' ≠ 0) :
    regMk (monicize H) Pξ ≠ 0 := by
  intro hξ0
  set W := H.leadingCoeff
  set dH := H.natDegree
  have hH_ne : H ≠ 0 := by
    intro h0; have : dH = 0 := by simp [dH, h0]
    omega
  have hW_ne : W ≠ 0 := leadingCoeff_ne_zero.mpr hH_ne
  have hM_dvd_Pξ : monicize H ∣ Pξ := (regMk_eq_zero_iff (monicize H) Pξ).mp hξ0
  have hH_dvd_comp : H ∣ C (W ^ (d - 1)) * R0.derivative := by
    rcases hM_dvd_Pξ with ⟨Qξ, hQξ⟩
    have hc := congrArg (fun P => P.comp (C W * X)) hQξ
    dsimp only at hc
    rw [mul_comp, monicize_comp_mul H hdH] at hc
    refine ⟨C W * C (W ^ (dH - 1)) * Qξ.comp (C W * X), ?_⟩
    rw [← hPξ_comp, hc]
    ring
  let ι := algebraMap (Polynomial F) (RatFunc F)
  have hι_inj : Function.Injective ι := FaithfulSMul.algebraMap_injective _ _
  have hWK_ne : ι W ≠ 0 := fun h0 => hW_ne (hι_inj (by simpa using h0))
  have hH_dvd_derivK : H.map ι ∣ R0.derivative.map ι := by
    rcases hH_dvd_comp with ⟨Q1, hQ1⟩
    have hmap := congrArg (Polynomial.map ι) hQ1
    rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, map_pow] at hmap
    refine ⟨C ((ι W) ^ (d - 1))⁻¹ * Q1.map ι, ?_⟩
    have hinv : C ((ι W) ^ (d - 1))⁻¹ * C ((ι W) ^ (d - 1)) = 1 := by
      rw [← C_mul, inv_mul_cancel₀ (pow_ne_zero _ hWK_ne), map_one]
    calc R0.derivative.map ι
        = (C ((ι W) ^ (d - 1))⁻¹ * C ((ι W) ^ (d - 1))) * R0.derivative.map ι := by
          rw [hinv, one_mul]
      _ = C ((ι W) ^ (d - 1))⁻¹ * (H.map ι * Q1.map ι) := by rw [mul_assoc, hmap]
      _ = H.map ι * (C ((ι W) ^ (d - 1))⁻¹ * Q1.map ι) := by ring
  have hH_dvd_R0K : H.map ι ∣ R0.map ι := by
    rcases hHdvd with ⟨K, rfl⟩
    rw [Polynomial.map_mul]; exact dvd_mul_right _ _
  have hR0K_deg : (R0.map ι).natDegree ≤ d := by
    rw [Polynomial.natDegree_map_eq_of_injective hι_inj]; exact hR0_deg
  have hR0'K_deg : (R0.derivative.map ι).natDegree ≤ m' := by
    rw [Polynomial.natDegree_map_eq_of_injective hι_inj]; exact hR0'_deg
  obtain ⟨p, q, _, _, hbez⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant
    (R0.map ι) (R0.derivative.map ι) hR0K_deg hR0'K_deg (Or.inl (by omega))
  have hH_dvd_C : H.map ι ∣ C ((R0.map ι).resultant (R0.derivative.map ι) d m') := by
    rw [← hbez]
    exact dvd_add (dvd_mul_of_dvd_left hH_dvd_R0K p) (dvd_mul_of_dvd_left hH_dvd_derivK q)
  have hresK0 : (R0.map ι).resultant (R0.derivative.map ι) d m' = 0 := by
    by_contra hne
    have hC_ne : C ((R0.map ι).resultant (R0.derivative.map ι) d m') ≠ 0 := by
      simpa using hne
    have hle := Polynomial.natDegree_le_of_dvd hH_dvd_C hC_ne
    rw [Polynomial.natDegree_C, Polynomial.natDegree_map_eq_of_injective hι_inj] at hle
    omega
  have hmap_res : ι (R0.resultant R0.derivative d m') =
      (R0.map ι).resultant (R0.derivative.map ι) d m' :=
    (Polynomial.resultant_map_map ι (f := R0) (g := R0.derivative) (m := d) (n := m')).symm
  rw [hresK0] at hmap_res
  exact hres (hι_inj (by simpa using hmap_res))

set_option maxHeartbeats 400000 in
/-- **Higher-degree (`deg_Y R ≥ 2`) truncated Hensel lift and BCIKS Claim A.2** (unified
for any `q0 ≥ 1`, covering both Appendix A `q0 = 1` and Appendix C `q0 = p^f`). -/
theorem higher_hensel_lift (R : Polynomial (Polynomial (Polynomial F)))
    (hd2 : 2 ≤ R.natDegree)
    (H : Polynomial (Polynomial F)) (hdH : 1 ≤ H.natDegree)
    (hR0 : evalX_Y 0 R ≠ 0) (hHdvd : H ∣ evalX_Y 0 R)
    (q0 D : ℕ) (hq0 : 1 ≤ q0)
    (hR : ∀ j i, ((R.coeff j).coeff i) ≠ 0 → ((R.coeff j).coeff i).natDegree + q0 * j ≤ D) :
    let d := R.natDegree
    let dH := H.natDegree
    let W := H.leadingCoeff
    let M := monicize H
    let hM := monicize_monic H
    let D_H := wdeg q0 H
    let w0 := D_H - dH * q0
    let wT := w0 + q0
    ∃ (ξ : RegRing M) (β : ℕ → RegRing M),
      wdeg wT M ≤ dH * wT ∧
      (∀ m', (evalX_Y 0 R).derivative.natDegree ≤ m' →
        (evalX_Y 0 R).resultant (evalX_Y 0 R).derivative d m' ≠ 0 → ξ ≠ 0) ∧
      regWeight M hM wT ξ ≤ (D - q0) + (d - 2) * w0 ∧
      (∀ t, regWeight M hM wT (β t) ≤
        q0 + (t + 1) * w0 + (if t = 0 then 0 else 2 * t - 1) * ((D - q0) + (d - 2) * w0)) ∧
      (∀ (z y0 : F) (hHz : (evalZ z H).eval y0 = 0),
        have hMz : (evalZ z M).eval (W.eval z * y0) = 0 := by
          rw [eval_monicize_eq H hdH z y0, hHz, mul_zero]
        regEval M z (W.eval z * y0) hMz ξ * W.eval z =
          (W.eval z) ^ (d - 1) * (evalZ z (evalX_Y 0 R).derivative).eval y0) ∧
      (∀ (z : F) (P : Polynomial F) (N : ℕ)
        (hHz : (evalZ z H).eval (P.coeff 0) = 0),
        have hMz : (evalZ z M).eval (W.eval z * P.coeff 0) = 0 := by
          rw [eval_monicize_eq H hdH z (P.coeff 0), hHz, mul_zero]
        W.eval z ≠ 0 →
        regEval M z (W.eval z * P.coeff 0) hMz ξ ≠ 0 →
        evalY P (evalZ_Y z R) = 0 →
        ∀ t ≤ N,
          regEval M z (W.eval z * P.coeff 0) hMz (β t) =
            (W.eval z) ^ (t + 1) *
              (regEval M z (W.eval z * P.coeff 0) hMz ξ) ^ (if t = 0 then 0 else 2 * t - 1) *
              P.coeff t) := by
  intro d dH W M hM D_H w0 wT
  have hH_ne : H ≠ 0 := by
    intro h0; have : dH = 0 := by simp [dH, h0]
    omega
  have hW_ne : W ≠ 0 := leadingCoeff_ne_zero.mpr hH_ne
  -- Basic weight inequalities for `R_0 = evalX_Y 0 R`, `H`, `K`, and `W`.
  set R0 := evalX_Y 0 R
  have hR0_coeff : ∀ j, R0.coeff j = (R.coeff j).coeff 0 := by
    intro j
    simp only [R0, evalX_Y, coe_mapRingHom, coeff_map, evalX_zero]
  have hR0_wdeg : wdeg q0 R0 ≤ D := by
    rw [wdeg_le_iff]
    intro j hj
    rw [hR0_coeff] at hj ⊢
    exact hR j 0 hj
  have hDH_le_D : D_H ≤ D := (wdeg_dvd_le q0 hHdvd hR0).trans hR0_wdeg
  have hW_deg_DH : W.natDegree + dH * q0 ≤ D_H := by
    have h1 := le_wdeg_of_coeff_ne_zero (w := q0) (P := H) (i := dH) hW_ne
    have h2 : W = H.coeff dH := rfl
    have h3 : q0 * dH = dH * q0 := mul_comm q0 dH
    rw [h2]; omega
  have hW_le_w0 : W.natDegree ≤ w0 := by omega
  have hw0_add : w0 + dH * q0 = D_H := by omega
  have hwT_eq : wT = D_H - (dH - 1) * q0 := by
    have : dH * q0 = (dH - 1) * q0 + q0 := by
      calc dH * q0 = (dH - 1 + 1) * q0 := by rw [Nat.sub_add_cancel hdH]
        _ = (dH - 1) * q0 + q0 := by rw [add_mul, one_mul]
    omega
  have hMw : wdeg wT M ≤ dH * wT := by
    rw [hwT_eq]
    exact wdeg_monicize_le H hdH q0 D_H le_rfl
  have hMdeg : M.natDegree = dH := monicize_natDegree H
  have hMd1 : 1 ≤ M.natDegree := by rw [hMdeg]; exact hdH
  -- Factor `R0 = H * K` to extract `c_d = K.coeff (d - dH)` with `R0.coeff d = W * c_d`.
  rcases hHdvd with ⟨K, hR0_eq⟩
  have hK_ne : K ≠ 0 := right_ne_zero_of_mul (hR0_eq ▸ hR0)
  have hR0_deg_le : R0.natDegree ≤ d := by
    refine natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_
    rw [hR0_coeff, coeff_eq_zero_of_natDegree_lt hj, coeff_zero]
  have hdeg_HK : dH + K.natDegree = R0.natDegree := by
    rw [hR0_eq, natDegree_mul hH_ne hK_ne]
  have hdH_le_d : dH ≤ d := by omega
  have hK_deg_le : K.natDegree ≤ d - dH := by omega
  set cd : Polynomial F := K.coeff (d - dH)
  have hR0_top : (R.coeff d).coeff 0 = W * cd := by
    rw [← hR0_coeff d, hR0_eq, coeff_mul]
    rw [Finset.sum_eq_single (dH, d - dH)]
    · rfl
    · intro x hx hne
      have hsum : x.1 + x.2 = d := Finset.mem_antidiagonal.mp hx
      by_cases h1 : dH < x.1
      · rw [coeff_eq_zero_of_natDegree_lt h1, zero_mul]
      · have h2 : K.natDegree < x.2 := by
          by_contra hle
          have hx1 : x.1 = dH := by omega
          have hx2 : x.2 = d - dH := by omega
          exact hne (Prod.ext hx1 hx2)
        rw [coeff_eq_zero_of_natDegree_lt h2, mul_zero]
    · intro h
      exact absurd (Finset.mem_antidiagonal.mpr (Nat.add_sub_of_le hdH_le_d)) h
  have hcd_deg : cd ≠ 0 → cd.natDegree + q0 * d + w0 ≤ D := by
    intro hcd
    have hKw : D_H + wdeg q0 K ≤ D := by
      rw [← wdeg_mul q0 hH_ne hK_ne, ← hR0_eq]; exact hR0_wdeg
    have h1 : cd.natDegree + q0 * (d - dH) ≤ wdeg q0 K :=
      le_wdeg_of_coeff_ne_zero (w := q0) hcd
    have hq_split : q0 * (d - dH) + dH * q0 = q0 * d := by
      rw [mul_comm dH q0, ← mul_add, Nat.sub_add_cancel hdH_le_d]
    omega
  -- Define `B0 s` (`1 ≤ s ≤ d`) and `Bi i s` (`1 ≤ i`, `0 ≤ s ≤ d`) in `RegRing M`.
  let B0 : ℕ → RegRing M := fun s =>
    regOfZ M (C (d.choose s : F) * cd) * (regT M) ^ (d - s) +
      ∑ j ∈ Finset.Ico s d,
        regOfZ M (C (j.choose s : F) * (R.coeff j).coeff 0 * W ^ (d - 1 - j)) * (regT M) ^ (j - s)
  let Bi : ℕ → ℕ → RegRing M := fun i s =>
    ∑ j ∈ Finset.Icc s d,
      regOfZ M (C (j.choose s : F) * (R.coeff j).coeff i * W ^ (d - j)) * (regT M) ^ (j - s)
  set ξ : RegRing M := B0 1
  -- Weight bounds on `B0 s` and `Bi i s`.
  have hT_pow : ∀ n, regWeight M hM wT ((regT M) ^ n) ≤ n * wT := by
    intro n
    exact (regWeight_pow_le M hM hMd1 (hMdeg ▸ hMw) (regT M) n).trans
      (Nat.mul_le_mul_left n (regWeight_T_le M hM (hMdeg ▸ hMw)))
  have hW_pow : ∀ n, (W ^ n).natDegree ≤ n * w0 := by
    intro n
    exact natDegree_pow_le.trans (Nat.mul_le_mul_left n hW_le_w0)
  have hqd_le_D : q0 * d ≤ D := by
    have hRd : R.coeff d ≠ 0 := leadingCoeff_ne_zero.mpr (by
      intro h0; have : d = 0 := by simp [d, h0]
      omega)
    obtain ⟨i0, hi0⟩ : ∃ i0, (R.coeff d).coeff i0 ≠ 0 := by
      by_contra hall; push Not at hall
      exact hRd (Polynomial.ext fun i => by simp [hall i])
    have := hR d i0 hi0; omega
  have hB0_w : ∀ s, 1 ≤ s → s ≤ d → B0 s ≠ 0 →
      regWeight M hM wT (B0 s) + s * (q0 + w0) ≤ D + (d - 1) * w0 := by
    intro s hs1 hsd hne
    have htop_bound : regOfZ M (C (d.choose s : F) * cd) * (regT M) ^ (d - s) ≠ 0 →
        regWeight M hM wT (regOfZ M (C (d.choose s : F) * cd) * (regT M) ^ (d - s)) +
          s * (q0 + w0) ≤ D + (d - 1) * w0 := by
      intro htne
      have hcd_ne : cd ≠ 0 := by
        intro h0; simp [h0] at htne
      have h1 := regWeight_mul_le M hM (hMdeg ▸ hMw)
        (regOfZ M (C (d.choose s : F) * cd)) ((regT M) ^ (d - s))
      rw [regWeight_ofZ M hM hMd1] at h1
      have h2 : (C (d.choose s : F) * cd).natDegree ≤ cd.natDegree := natDegree_C_mul_le _ _
      have h3 : regWeight M hM wT ((regT M) ^ (d - s)) ≤ (d - s) * (w0 + q0) := hT_pow (d - s)
      have h4 := hcd_deg hcd_ne
      have hds : (d - s) * (w0 + q0) + s * (q0 + w0) = d * w0 + q0 * d := by
        rw [add_comm q0 w0, ← add_mul, Nat.sub_add_cancel hsd, mul_add, mul_comm d q0]
      have hdw : d * w0 = (d - 1) * w0 + w0 := by
        calc d * w0 = (d - 1 + 1) * w0 := by rw [Nat.sub_add_cancel (by omega)]
          _ = (d - 1) * w0 + w0 := by rw [add_mul, one_mul]
      omega
    have hsum_term : ∀ j ∈ Finset.Ico s d,
        regOfZ M (C (j.choose s : F) * (R.coeff j).coeff 0 * W ^ (d - 1 - j)) *
          (regT M) ^ (j - s) ≠ 0 →
        regWeight M hM wT
          (regOfZ M (C (j.choose s : F) * (R.coeff j).coeff 0 * W ^ (d - 1 - j)) *
            (regT M) ^ (j - s)) + s * (q0 + w0) ≤ D + (d - 1) * w0 := by
      intro j hj hjne
      have hj' := Finset.mem_Ico.mp hj
      have hRj_ne : (R.coeff j).coeff 0 ≠ 0 := by
        intro h0; simp [h0] at hjne
      have h1 := regWeight_mul_le M hM (hMdeg ▸ hMw)
        (regOfZ M (C (j.choose s : F) * (R.coeff j).coeff 0 * W ^ (d - 1 - j)))
        ((regT M) ^ (j - s))
      rw [regWeight_ofZ M hM hMd1] at h1
      have h2 : (C (j.choose s : F) * (R.coeff j).coeff 0 * W ^ (d - 1 - j)).natDegree ≤
          ((R.coeff j).coeff 0).natDegree + (d - 1 - j) * w0 := by
        refine natDegree_mul_le.trans (Nat.add_le_add ?_ (hW_pow (d - 1 - j)))
        exact natDegree_C_mul_le _ _
      have h3 : regWeight M hM wT ((regT M) ^ (j - s)) ≤ (j - s) * (w0 + q0) := hT_pow (j - s)
      have h4 := hR j 0 hRj_ne
      have hjs : (j - s) * (w0 + q0) + s * (q0 + w0) = j * w0 + q0 * j := by
        rw [add_comm q0 w0, ← add_mul, Nat.sub_add_cancel hj'.1, mul_add, mul_comm j q0]
      have hjd : (d - 1 - j) * w0 + j * w0 = (d - 1) * w0 := by
        rw [← add_mul, Nat.sub_add_cancel (by omega)]
      omega
    -- Since `B0 s ≠ 0`, at least one summand is nonzero, giving `s * (q0 + w0) ≤ D + (d - 1) * w0`.
    have hs_le : s * (q0 + w0) ≤ D + (d - 1) * w0 := by
      by_cases ht : regOfZ M (C (d.choose s : F) * cd) * (regT M) ^ (d - s) ≠ 0
      · have := htop_bound ht; omega
      · push Not at ht
        have hsum_ne :
            (∑ j ∈ Finset.Ico s d,
              regOfZ M (C (j.choose s : F) * (R.coeff j).coeff 0 * W ^ (d - 1 - j)) *
                (regT M) ^ (j - s)) ≠ 0 := by
          intro h0; apply hne
          change regOfZ M (C (d.choose s : F) * cd) * (regT M) ^ (d - s) + _ = 0
          rw [ht, h0, add_zero]
        obtain ⟨j₀, hj₀, hj₀_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
        have := hsum_term j₀ hj₀ hj₀_ne; omega
    have hle_sub : regWeight M hM wT (B0 s) ≤ D + (d - 1) * w0 - s * (q0 + w0) := by
      refine (regWeight_add_le M hM wT _ _).trans (max_le ?_ ?_)
      · by_cases ht : regOfZ M (C (d.choose s : F) * cd) * (regT M) ^ (d - s) = 0
        · rw [ht, regWeight_zero]; exact Nat.zero_le _
        · have := htop_bound ht; omega
      · refine regWeight_sum_le M hM wT _ _ _ fun j hj => ?_
        by_cases hj0 : regOfZ M (C (j.choose s : F) * (R.coeff j).coeff 0 * W ^ (d - 1 - j)) *
            (regT M) ^ (j - s) = 0
        · rw [hj0, regWeight_zero]; exact Nat.zero_le _
        · have := hsum_term j hj hj0; omega
    omega
  have hBi_w : ∀ i s, s ≤ d → Bi i s ≠ 0 →
      regWeight M hM wT (Bi i s) + s * (q0 + w0) ≤ D + d * w0 := by
    intro i s hsd hne
    have hterm : ∀ j ∈ Finset.Icc s d,
        regOfZ M (C (j.choose s : F) * (R.coeff j).coeff i * W ^ (d - j)) *
          (regT M) ^ (j - s) ≠ 0 →
        regWeight M hM wT
          (regOfZ M (C (j.choose s : F) * (R.coeff j).coeff i * W ^ (d - j)) *
            (regT M) ^ (j - s)) + s * (q0 + w0) ≤ D + d * w0 := by
      intro j hj hjne
      have hj' := Finset.mem_Icc.mp hj
      have hRj_ne : (R.coeff j).coeff i ≠ 0 := by
        intro h0; simp [h0] at hjne
      have h1 := regWeight_mul_le M hM (hMdeg ▸ hMw)
        (regOfZ M (C (j.choose s : F) * (R.coeff j).coeff i * W ^ (d - j)))
        ((regT M) ^ (j - s))
      rw [regWeight_ofZ M hM hMd1] at h1
      have h2 : (C (j.choose s : F) * (R.coeff j).coeff i * W ^ (d - j)).natDegree ≤
          ((R.coeff j).coeff i).natDegree + (d - j) * w0 := by
        refine natDegree_mul_le.trans (Nat.add_le_add ?_ (hW_pow (d - j)))
        exact natDegree_C_mul_le _ _
      have h3 : regWeight M hM wT ((regT M) ^ (j - s)) ≤ (j - s) * (w0 + q0) := hT_pow (j - s)
      have h4 := hR j i hRj_ne
      have hjs : (j - s) * (w0 + q0) + s * (q0 + w0) = j * w0 + q0 * j := by
        rw [add_comm q0 w0, ← add_mul, Nat.sub_add_cancel hj'.1, mul_add, mul_comm j q0]
      have hjd : (d - j) * w0 + j * w0 = d * w0 := by
        rw [← add_mul, Nat.sub_add_cancel hj'.2]
      omega
    obtain ⟨j₀, hj₀, hj₀_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have hs_le : s * (q0 + w0) ≤ D + d * w0 := by
      have := hterm j₀ hj₀ hj₀_ne; omega
    have hle_sub : regWeight M hM wT (Bi i s) ≤ D + d * w0 - s * (q0 + w0) := by
      refine regWeight_sum_le M hM wT _ _ _ fun j hj => ?_
      by_cases hj0 : regOfZ M (C (j.choose s : F) * (R.coeff j).coeff i * W ^ (d - j)) *
          (regT M) ^ (j - s) = 0
      · rw [hj0, regWeight_zero]; exact Nat.zero_le _
      · have := hterm j hj hj0; omega
    omega
  set M_ξ : ℕ := (D - q0) + (d - 2) * w0
  have hq0_le_D : q0 ≤ D := by
    calc q0 = q0 * 1 := (mul_one q0).symm
      _ ≤ q0 * d := Nat.mul_le_mul_left q0 (by omega)
      _ ≤ D := hqd_le_D
  have hM_ξ_add : q0 + w0 + M_ξ = D + (d - 1) * w0 := by
    have hdw : (d - 1) * w0 = (d - 2) * w0 + w0 := by
      calc (d - 1) * w0 = (d - 2 + 1) * w0 := by congr 1; omega
        _ = (d - 2) * w0 + w0 := by rw [add_mul, one_mul]
    omega
  have hξ_w : regWeight M hM wT ξ ≤ M_ξ := by
    by_cases hξ0 : ξ = 0
    · simp [hξ0]
    · have h1 := hB0_w 1 le_rfl (by omega) hξ0
      rw [show B0 1 = ξ from rfl, one_mul] at h1
      omega
  -- Define the polynomial operator `Φ : (RegRing M)[V] → (RegRing M)[V]`.
  let uDeg : ℕ := (Finset.range (d + 1)).sup fun j => (R.coeff j).natDegree
  have huDeg_zero : ∀ j ≤ d, ∀ i > uDeg, (R.coeff j).coeff i = 0 := by
    intro j hjd i hi
    have hle : (R.coeff j).natDegree ≤ uDeg :=
      Finset.le_sup (f := fun j => (R.coeff j).natDegree) (Finset.mem_range.mpr (by omega))
    exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hle hi)
  let Φ : Polynomial (RegRing M) → Polynomial (RegRing M) := fun B =>
    (∑ s ∈ Finset.Icc 2 d, C (ξ ^ (s - 2) * B0 s) * B ^ s) +
      ∑ i ∈ Finset.Icc 1 uDeg, ∑ s ∈ Finset.range (d + 1),
        C (regOfZ M (W ^ (i - 1)) * ξ ^ (2 * i + s - 2) * Bi i s) * X ^ i * B ^ s
  let β : ℕ → RegRing M := higherLiftSeq Φ
  have hβ0 : β 0 = regT M := higherLiftSeq_zero Φ
  have hβ_succ : ∀ t, 1 ≤ t →
      β t = -(Φ (∑ l ∈ Finset.Ico 1 t, C (β l) * X ^ l)).coeff t :=
    higherLiftSeq_succ Φ
  -- Prove the weight bound (BCIKS Claim A.2) by strong induction on `t`.
  have hβ_w : ∀ t, regWeight M hM wT (β t) ≤
      q0 + (t + 1) * w0 + (if t = 0 then 0 else 2 * t - 1) * M_ξ := by
    intro t
    induction t using Nat.strong_induction_on with
    | h t ih =>
      by_cases ht0 : t = 0
      · subst ht0
        rw [hβ0, if_pos rfl, zero_mul, add_zero, zero_add, one_mul]
        exact (regWeight_T_le M hM (hMdeg ▸ hMw)).trans (by omega)
      · have ht1 : 1 ≤ t := by omega
        rw [if_neg ht0, hβ_succ t ht1, regWeight_neg]
        set Bt : Polynomial (RegRing M) := ∑ l ∈ Finset.Ico 1 t, C (β l) * X ^ l
        have hBt_coeff : ∀ l, Bt.coeff l = if 1 ≤ l ∧ l < t then β l else 0 := by
          intro l
          simp only [Bt, finset_sum_coeff]
          by_cases hl : 1 ≤ l ∧ l < t
          · rw [if_pos hl, Finset.sum_eq_single l]
            · rw [coeff_C_mul_X_pow, if_pos rfl]
            · intro l' _ hne; rw [coeff_C_mul_X_pow, if_neg hne.symm]
            · intro h; exact absurd (Finset.mem_Ico.mpr hl) h
          · rw [if_neg hl]
            refine Finset.sum_eq_zero fun l' hl' => ?_
            have hne : l ≠ l' := fun h => hl (h ▸ Finset.mem_Ico.mp hl')
            rw [coeff_C_mul_X_pow, if_neg hne]
        have hBt0 : Bt.coeff 0 = 0 := by rw [hBt_coeff]; simp
        have hBt_w : ∀ l, Bt.coeff l ≠ 0 →
            regWeight M hM wT (Bt.coeff l) + M_ξ ≤ (q0 + w0) + l * (w0 + 2 * M_ξ) := by
          intro l hl
          rw [hBt_coeff] at hl ⊢
          by_cases hmem : 1 ≤ l ∧ l < t
          · rw [if_pos hmem]
            have hih := ih l hmem.2
            have hl0 : l ≠ 0 := by omega
            rw [if_neg hl0] at hih
            have h2l : (2 * l - 1) * M_ξ + M_ξ = l * (2 * M_ξ) := by
              calc (2 * l - 1) * M_ξ + M_ξ = (2 * l - 1 + 1) * M_ξ := by rw [add_mul, one_mul]
                _ = (2 * l) * M_ξ := by congr 1; omega
                _ = l * (2 * M_ξ) := by ring
            have hlw : (l + 1) * w0 = w0 + l * w0 := by rw [add_mul, one_mul, add_comm]
            have hl_mul : l * (w0 + 2 * M_ξ) = l * w0 + l * (2 * M_ξ) := mul_add l w0 (2 * M_ξ)
            omega
          · rw [if_neg hmem] at hl; exact absurd rfl hl
        have hBt_pow := regWeight_pow_coeff_le M hM hMd1 (hMdeg ▸ hMw)
          (q0 + w0) (w0 + 2 * M_ξ) M_ξ Bt hBt_w
        have hξ_pow : ∀ n, regWeight M hM wT (ξ ^ n) ≤ n * M_ξ := fun n =>
          (regWeight_pow_le M hM hMd1 (hMdeg ▸ hMw) ξ n).trans (Nat.mul_le_mul_left n hξ_w)
        simp only [Φ, coeff_add, finset_sum_coeff]
        refine (regWeight_add_le M hM wT _ _).trans (max_le ?_ ?_)
        · -- First sum: `i = 0, 2 ≤ s ≤ d`.
          refine regWeight_sum_le M hM wT _ _ _ fun s hs => ?_
          have hs' := Finset.mem_Icc.mp hs
          rw [coeff_C_mul]
          by_cases h0 : ξ ^ (s - 2) * B0 s * (Bt ^ s).coeff t = 0
          · rw [h0, regWeight_zero]; exact Nat.zero_le _
          · have hB0_ne : B0 s ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul h0)
            have hBt_ne : (Bt ^ s).coeff t ≠ 0 := right_ne_zero_of_mul h0
            have hw1 := regWeight_mul_le M hM (hMdeg ▸ hMw) (ξ ^ (s - 2) * B0 s) ((Bt ^ s).coeff t)
            have hw2 := regWeight_mul_le M hM (hMdeg ▸ hMw) (ξ ^ (s - 2)) (B0 s)
            have hw3 := hξ_pow (s - 2)
            have hw4 := hB0_w s (by omega) hs'.2 hB0_ne
            have hw5 := hBt_pow s t hBt_ne
            have h2s : (s - 2) * M_ξ + 2 * M_ξ = s * M_ξ := by
              rw [← add_mul, Nat.sub_add_cancel hs'.1]
            have h2t : (2 * t - 1) * M_ξ + M_ξ = 2 * t * M_ξ := by
              calc (2 * t - 1) * M_ξ + M_ξ = (2 * t - 1 + 1) * M_ξ := by rw [add_mul, one_mul]
                _ = 2 * t * M_ξ := by congr 1; omega
            have htw : (t + 1) * w0 = t * w0 + w0 := by rw [add_mul, one_mul]
            have ht_mul : t * (w0 + 2 * M_ξ) = t * w0 + 2 * t * M_ξ := by
              rw [mul_add]; congr 1; ring
            omega
        · -- Second sum: `1 ≤ i ≤ uDeg, 0 ≤ s ≤ d`.
          refine regWeight_sum_le M hM wT _ _ _ fun i hi => ?_
          have hi' := Finset.mem_Icc.mp hi
          refine regWeight_sum_le M hM wT _ _ _ fun s hs => ?_
          have hs' : s ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
          rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul']
          by_cases hit : i ≤ t
          · rw [if_pos hit]
            by_cases h0 : regOfZ M (W ^ (i - 1)) * ξ ^ (2 * i + s - 2) * Bi i s *
                (Bt ^ s).coeff (t - i) = 0
            · rw [h0, regWeight_zero]; exact Nat.zero_le _
            · have hBi_ne : Bi i s ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul h0)
              have hBt_ne : (Bt ^ s).coeff (t - i) ≠ 0 := right_ne_zero_of_mul h0
              have hw1 := regWeight_mul_le M hM (hMdeg ▸ hMw)
                (regOfZ M (W ^ (i - 1)) * ξ ^ (2 * i + s - 2) * Bi i s) ((Bt ^ s).coeff (t - i))
              have hw2 := regWeight_mul_le M hM (hMdeg ▸ hMw)
                (regOfZ M (W ^ (i - 1)) * ξ ^ (2 * i + s - 2)) (Bi i s)
              have hw3 := regWeight_mul_le M hM (hMdeg ▸ hMw)
                (regOfZ M (W ^ (i - 1))) (ξ ^ (2 * i + s - 2))
              rw [regWeight_ofZ M hM hMd1] at hw3
              have hwW := hW_pow (i - 1)
              have hwξ := hξ_pow (2 * i + s - 2)
              have hwBi := hBi_w i s hs' hBi_ne
              have hwBt := hBt_pow s (t - i) hBt_ne
              have hsub_ti : (t - i) * (w0 + 2 * M_ξ) + i * (w0 + 2 * M_ξ) = t * (w0 + 2 * M_ξ) := by
                rw [← add_mul, Nat.sub_add_cancel hit]
              have hsub_i1 : (i - 1) * w0 + w0 = i * w0 := by
                calc (i - 1) * w0 + w0 = (i - 1 + 1) * w0 := by rw [add_mul, one_mul]
                  _ = i * w0 := by rw [Nat.sub_add_cancel hi'.1]
              have hsub_d1 : (d - 1) * w0 + w0 = d * w0 := by
                calc (d - 1) * w0 + w0 = (d - 1 + 1) * w0 := by rw [add_mul, one_mul]
                  _ = d * w0 := by congr 1; omega
              have hsub_xi : (2 * i + s - 2) * M_ξ + 2 * M_ξ = 2 * i * M_ξ + s * M_ξ := by
                rw [← add_mul, Nat.sub_add_cancel (by omega), add_mul]
              have h2t : (2 * t - 1) * M_ξ + M_ξ = 2 * t * M_ξ := by
                calc (2 * t - 1) * M_ξ + M_ξ = (2 * t - 1 + 1) * M_ξ := by rw [add_mul, one_mul]
                  _ = 2 * t * M_ξ := by congr 1; omega
              have htw : (t + 1) * w0 = t * w0 + w0 := by rw [add_mul, one_mul]
              have ht_mul : t * (w0 + 2 * M_ξ) = t * w0 + 2 * t * M_ξ := by
                rw [mul_add]; congr 1; ring
              have hi_mul : i * (w0 + 2 * M_ξ) = i * w0 + 2 * i * M_ξ := by
                rw [mul_add]; congr 1; ring
              omega
          · rw [if_neg hit, mul_zero, regWeight_zero]; exact Nat.zero_le _
  -- Helper: evaluation of `B0 s` and `Bi i s` under `π = regEval M z (W.eval z * y0)`.
  have hB0_eval : ∀ (z y0 : F) (hHz : (evalZ z H).eval y0 = 0)
      (hMz : (evalZ z M).eval (W.eval z * y0) = 0) (s : ℕ), 1 ≤ s → s ≤ d →
      regEval M z (W.eval z * y0) hMz (B0 s) * W.eval z =
        (W.eval z) ^ (d - s) *
          ∑ j ∈ Finset.Icc s d,
            (j.choose s : F) * ((R.coeff j).coeff 0).eval z * y0 ^ (j - s) := by
    intro z y0 hHz hMz s hs1 hsd
    set wz := W.eval z
    simp only [B0, map_add, map_mul, map_pow, map_sum, regEval_ofZ, regEval_T, eval_C]
    have hcd_z : ((R.coeff d).coeff 0).eval z = wz * cd.eval z := by
      rw [hR0_top, eval_mul]
    have hIco : Finset.Icc s d = insert d (Finset.Ico s d) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hIco, Finset.sum_insert (by simp)]
    rw [add_mul, mul_add]
    congr 1
    · rw [hcd_z, mul_pow]
      ring
    · rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' := Finset.mem_Ico.mp hj
      rw [mul_pow]
      have hexp : d - 1 - j + (j - s) + 1 = d - s := by omega
      calc (j.choose s : F) * ((R.coeff j).coeff 0).eval z * wz ^ (d - 1 - j) *
            (wz ^ (j - s) * y0 ^ (j - s)) * wz
          = (wz ^ (d - 1 - j) * wz ^ (j - s) * wz) *
              ((j.choose s : F) * ((R.coeff j).coeff 0).eval z * y0 ^ (j - s)) := by ring
        _ = wz ^ (d - s) *
              ((j.choose s : F) * ((R.coeff j).coeff 0).eval z * y0 ^ (j - s)) := by
            rw [← pow_add, ← pow_succ, hexp]
  have hBi_eval : ∀ (z y0 : F) (hHz : (evalZ z H).eval y0 = 0)
      (hMz : (evalZ z M).eval (W.eval z * y0) = 0) (i s : ℕ), s ≤ d →
      regEval M z (W.eval z * y0) hMz (Bi i s) =
        (W.eval z) ^ (d - s) *
          ∑ j ∈ Finset.Icc s d,
            (j.choose s : F) * ((R.coeff j).coeff i).eval z * y0 ^ (j - s) := by
    intro z y0 hHz hMz i s hsd
    set wz := W.eval z
    simp only [Bi, map_sum, map_mul, map_pow, regEval_ofZ, regEval_T, eval_C]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := Finset.mem_Icc.mp hj
    rw [mul_pow]
    have hexp : d - j + (j - s) = d - s := by omega
    calc (j.choose s : F) * ((R.coeff j).coeff i).eval z * wz ^ (d - j) *
          (wz ^ (j - s) * y0 ^ (j - s))
        = (wz ^ (d - j) * wz ^ (j - s)) *
            ((j.choose s : F) * ((R.coeff j).coeff i).eval z * y0 ^ (j - s)) := by ring
      _ = wz ^ (d - s) *
            ((j.choose s : F) * ((R.coeff j).coeff i).eval z * y0 ^ (j - s)) := by
          rw [← pow_add, hexp]
  -- Derivative specialization for `ξ = B0 1`.
  have hξ_deriv : ∀ (z y0 : F) (hHz : (evalZ z H).eval y0 = 0),
      have hMz : (evalZ z M).eval (W.eval z * y0) = 0 := by
        rw [eval_monicize_eq H hdH z y0, hHz, mul_zero]
      regEval M z (W.eval z * y0) hMz ξ * W.eval z =
        (W.eval z) ^ (d - 1) * (evalZ z R0.derivative).eval y0 := by
    intro z y0 hHz hMz
    rw [show ξ = B0 1 from rfl, hB0_eval z y0 hHz hMz 1 le_rfl (by omega)]
    congr 1
    have hR0_sum : R0 = ∑ j ∈ Finset.range (d + 1), C (R0.coeff j) * X ^ j := by
      have h1 := as_sum_range_C_mul_X_pow R0
      conv_lhs => rw [h1]
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun j hj hnot => ?_
      have hgt : R0.natDegree < j := by simp only [Finset.mem_range] at hj hnot; omega
      simp [coeff_eq_zero_of_natDegree_lt hgt]
    have hR0_sum' : R0 = ∑ j ∈ Finset.range (d + 1), C ((R.coeff j).coeff 0) * X ^ j := by
      conv_lhs => rw [hR0_sum]
      refine Finset.sum_congr rfl fun j _ => by rw [hR0_coeff j]
    conv_rhs => rw [hR0_sum', derivative_sum, map_sum, eval_finset_sum]
    rw [Finset.sum_range_eq_add_Ico _ (by omega : 0 < d + 1)]
    have h0term : (evalZ z (C ((R.coeff 0).coeff 0) * X ^ 0).derivative).eval y0 = 0 := by
      simp
    rw [h0term, zero_add]
    have hIco_eq : Finset.Ico 1 (d + 1) = Finset.Icc 1 d := rfl
    rw [hIco_eq]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := Finset.mem_Icc.mp hj
    rw [derivative_C_mul_X_pow, map_mul, map_pow, evalZ_C, evalZ_X,
      eval_mul, eval_C, eval_pow, eval_X, eval_mul, eval_natCast, Nat.choose_one_right]
    ring
  -- Nonvanishing of `ξ` whenever `resultant R0 R0.derivative d m' ≠ 0`.
  have hξ_ne_of_res : ∀ m', R0.derivative.natDegree ≤ m' →
      R0.resultant R0.derivative d m' ≠ 0 → ξ ≠ 0 := by
    intro m' hm' hres
    let Pξ : Polynomial (Polynomial F) :=
      C (C (d.choose 1 : F) * cd) * X ^ (d - 1) +
        ∑ j ∈ Finset.Ico 1 d,
          C (C (j.choose 1 : F) * (R.coeff j).coeff 0 * W ^ (d - 1 - j)) * X ^ (j - 1)
    have hPξ_mk : regMk M Pξ = ξ := by
      simp only [Pξ, ξ, B0, regOfZ, regT, map_add, map_sum, map_mul, map_pow, RingHom.comp_apply]
    have hPξ_comp : C W * Pξ.comp (C W * X) = C (W ^ (d - 1)) * R0.derivative := by
      have hR0_sum : R0 = ∑ j ∈ Finset.range (d + 1), C (R0.coeff j) * X ^ j := by
        have h1 := as_sum_range_C_mul_X_pow R0
        conv_lhs => rw [h1]
        refine Finset.sum_subset (Finset.range_mono (by omega)) fun j hj hnot => ?_
        have hgt : R0.natDegree < j := by simp only [Finset.mem_range] at hj hnot; omega
        simp [coeff_eq_zero_of_natDegree_lt hgt]
      have hR0_deriv : R0.derivative =
          C (C (d : F) * (R.coeff d).coeff 0) * X ^ (d - 1) +
            ∑ j ∈ Finset.Ico 1 d, C (C (j : F) * (R.coeff j).coeff 0) * X ^ (j - 1) := by
        conv_lhs => rw [hR0_sum, derivative_sum]
        rw [Finset.sum_range_eq_add_Ico _ (by omega : 0 < d + 1)]
        have h0t : (C (R0.coeff 0) * X ^ 0).derivative = 0 := by simp
        rw [h0t, zero_add]
        have hIco : Finset.Ico 1 (d + 1) = insert d (Finset.Ico 1 d) := by
          ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hIco, Finset.sum_insert (by simp)]
        congr 1
        · rw [derivative_C_mul_X_pow, hR0_coeff d, C_mul, ← map_natCast C, map_mul]
          ring
        · refine Finset.sum_congr rfl fun j _ => ?_
          rw [derivative_C_mul_X_pow, hR0_coeff j, C_mul, ← map_natCast C, map_mul]
          ring
      rw [hR0_deriv, mul_add]
      simp only [Pξ, add_comp, sum_comp, mul_comp, C_comp, pow_comp, X_comp, mul_add,
        Finset.mul_sum, Nat.choose_one_right]
      congr 1
      · rw [mul_pow, ← C_pow, hR0_top]
        simp only [map_mul]; ring
      · refine Finset.sum_congr rfl fun j hj => ?_
        have hj' := Finset.mem_Ico.mp hj
        rw [mul_pow, ← C_pow]
        have hexp : 1 + (d - 1 - j) + (j - 1) = d - 1 := by omega
        calc C W * (C (C (j : F) * (R.coeff j).coeff 0 * W ^ (d - 1 - j)) *
              (C (W ^ (j - 1)) * X ^ (j - 1)))
            = C (W ^ (1 + (d - 1 - j) + (j - 1))) *
                (C (C (j : F) * (R.coeff j).coeff 0) * X ^ (j - 1)) := by
              simp only [pow_add, pow_one, map_mul]; ring
          _ = C (W ^ (d - 1)) * (C (C (j : F) * (R.coeff j).coeff 0) * X ^ (j - 1)) := by
              rw [hexp]
    rw [← hPξ_mk]
    exact regMk_ne_zero_of_resultant_ne_zero hdH (by omega) hR0_deg_le hm'
      ⟨K, hR0_eq⟩ hPξ_comp hres
  refine ⟨ξ, β, hMw, hξ_ne_of_res, hξ_w, hβ_w, hξ_deriv, ?_⟩
  -- Finally, prove specialization of `β t` for `t ≤ N`.
  intro z P N hHz hMz hWz hξz hRP t htN
  set y0 := P.coeff 0
  set wz := W.eval z
  set π := regEval M z (wz * y0) hMz
  set ξz := π ξ
  -- Build the truncated polynomial `q_N(U) ∈ F[U]`.
  let qN : Polynomial F :=
    C y0 + ∑ l ∈ Finset.Icc 1 N, C (π (β l) / (wz ^ (l + 1) * ξz ^ (2 * l - 1))) * X ^ l
  have hqN_coeff : ∀ l ≤ N,
      qN.coeff l = if l = 0 then y0 else π (β l) / (wz ^ (l + 1) * ξz ^ (2 * l - 1)) := by
    intro l hlN
    simp only [qN, coeff_add, coeff_C, finset_sum_coeff]
    by_cases hl0 : l = 0
    · subst hl0
      simp only [↓reduceIte]
      have h0 : (∑ l' ∈ Finset.Icc 1 N,
          (C (π (β l') / (wz ^ (l' + 1) * ξz ^ (2 * l' - 1))) * X ^ l').coeff 0) = 0 := by
        refine Finset.sum_eq_zero fun l' hl' => ?_
        have := Finset.mem_Icc.mp hl'
        rw [coeff_C_mul_X_pow, if_neg (by omega)]
      rw [h0, add_zero]
    · simp only [hl0, ↓reduceIte, zero_add]
      rw [Finset.sum_eq_single l]
      · rw [coeff_C_mul_X_pow, if_pos rfl]
      · intro l' _ hne; rw [coeff_C_mul_X_pow, if_neg hne.symm]
      · intro h; exact absurd (Finset.mem_Icc.mpr ⟨by omega, hlN⟩) h
  have hqN0 : qN.coeff 0 = y0 := by simpa using hqN_coeff 0 (Nat.zero_le N)
  have hderiv_ne : (evalZ 0 (evalZ_Y z R).derivative).eval (qN.coeff 0) ≠ 0 := by
    rw [hqN0, evalZ_zero_derivative_evalZ_Y]
    intro h0
    have h1 := hξ_deriv z y0 hHz
    dsimp only at h1
    change π ξ * wz = wz ^ (d - 1) * (evalZ z R0.derivative).eval y0 at h1
    rw [h0, mul_zero] at h1
    exact (mul_ne_zero hξz hWz) h1
  -- Show `(evalY qN (evalZ_Y z R)).coeff l = 0` for all `l ≤ N`.
  have hqN_vanish : ∀ l ≤ N, (evalY qN (evalZ_Y z R)).coeff l = 0 := by
    -- Let `B_N(V) = ∑_{l=1}^N β_l V^l ∈ (RegRing M)[V]` and `b(V) = B_N.map π ∈ F[V]`.
    let BN : Polynomial (RegRing M) := ∑ l ∈ Finset.Icc 1 N, C (β l) * X ^ l
    have hBN_coeff : ∀ l, BN.coeff l = if 1 ≤ l ∧ l ≤ N then β l else 0 := by
      intro l
      simp only [BN, finset_sum_coeff]
      by_cases hl : 1 ≤ l ∧ l ≤ N
      · rw [if_pos hl, Finset.sum_eq_single l]
        · rw [coeff_C_mul_X_pow, if_pos rfl]
        · intro l' _ hne; rw [coeff_C_mul_X_pow, if_neg hne.symm]
        · intro h; exact absurd (Finset.mem_Icc.mpr hl) h
      · rw [if_neg hl]
        refine Finset.sum_eq_zero fun l' hl' => ?_
        have hne : l ≠ l' := fun h => hl (h ▸ Finset.mem_Icc.mp hl')
        rw [coeff_C_mul_X_pow, if_neg hne]
    have hBN0 : BN.coeff 0 = 0 := by rw [hBN_coeff]; simp
    -- Step A: `(BN + Φ BN).coeff l = 0` for all `l ≤ N`.
    have hBN_eq0 : ∀ l ≤ N, (BN + Φ BN).coeff l = 0 := by
      intro l hlN
      by_cases hl0 : l = 0
      · subst hl0
        rw [coeff_add, hBN0, zero_add]
        simp only [Φ, coeff_add, finset_sum_coeff]
        have hsum1 : (∑ s ∈ Finset.Icc 2 d, (C (ξ ^ (s - 2) * B0 s) * BN ^ s).coeff 0) = 0 := by
          refine Finset.sum_eq_zero fun s hs => ?_
          have hs' := Finset.mem_Icc.mp hs
          rw [coeff_C_mul]
          cases s with
          | zero => omega
          | succ s => rw [pow_succ, mul_coeff_zero, hBN0, mul_zero, mul_zero]
        have hsum2 : (∑ i ∈ Finset.Icc 1 uDeg, ∑ s ∈ Finset.range (d + 1),
            (C (regOfZ M (W ^ (i - 1)) * ξ ^ (2 * i + s - 2) * Bi i s) * X ^ i * BN ^ s).coeff 0) = 0 := by
          refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun s _ => ?_
          have hi' := Finset.mem_Icc.mp hi
          rw [mul_assoc (C _), coeff_C_mul, coeff_X_pow_mul', if_neg (by omega), mul_zero]
        exact (congrArg₂ (· + ·) hsum1 hsum2).trans (add_zero 0)
      · have hl1 : 1 ≤ l := by omega
        set Bl : Polynomial (RegRing M) := ∑ r ∈ Finset.Ico 1 l, C (β r) * X ^ r
        have hBl_coeff : ∀ r, Bl.coeff r = if 1 ≤ r ∧ r < l then β r else 0 := by
          intro r
          simp only [Bl, finset_sum_coeff]
          by_cases hr : 1 ≤ r ∧ r < l
          · rw [if_pos hr, Finset.sum_eq_single r]
            · rw [coeff_C_mul_X_pow, if_pos rfl]
            · intro r' _ hne; rw [coeff_C_mul_X_pow, if_neg hne.symm]
            · intro h; exact absurd (Finset.mem_Ico.mpr hr) h
          · rw [if_neg hr]
            refine Finset.sum_eq_zero fun r' hr' => ?_
            have hne : r ≠ r' := fun h => hr (h ▸ Finset.mem_Ico.mp hr')
            rw [coeff_C_mul_X_pow, if_neg hne]
        have hBl0 : Bl.coeff 0 = 0 := by rw [hBl_coeff]; simp
        have hagree : ∀ r < l, BN.coeff r = Bl.coeff r := by
          intro r hr
          rw [hBN_coeff, hBl_coeff]
          by_cases hr1 : 1 ≤ r
          · rw [if_pos ⟨hr1, by omega⟩, if_pos ⟨hr1, hr⟩]
          · rw [if_neg (by omega), if_neg (by omega)]
        have hpow_agree := coeff_pow_eq_of_coeff_eq_lt BN Bl l hBN0 hBl0 hagree
        have hΦ_eq : (Φ BN).coeff l = (Φ Bl).coeff l := by
          simp only [Φ, coeff_add, finset_sum_coeff]
          congr 1
          · refine Finset.sum_congr rfl fun s hs => ?_
            have hs' := Finset.mem_Icc.mp hs
            rw [coeff_C_mul, coeff_C_mul, hpow_agree.2 s hs'.1]
          · refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun s _ => ?_
            have hi' := Finset.mem_Icc.mp hi
            rw [mul_assoc (C _), mul_assoc (C _), coeff_C_mul, coeff_C_mul,
              coeff_X_pow_mul', coeff_X_pow_mul']
            split_ifs with hit
            · rw [hpow_agree.1 s (l - i) (by omega)]
            · rfl
        rw [coeff_add, hBN_coeff, if_pos ⟨hl1, hlN⟩, hΦ_eq, hβ_succ l hl1, neg_add_cancel]
    -- Step B: Scaling identity in `F[V]` relating `evalY qN (evalZ_Y z R)` and `BN + Φ BN`.
    set c_scale : F := wz * ξz ^ 2
    have hc_ne : c_scale ≠ 0 := mul_ne_zero hWz (pow_ne_zero 2 hξz)
    set bV : Polynomial F := BN.map π
    have hqN_comp : qN.comp (C c_scale * X) = C y0 + C (ξz / wz) * bV := by
      simp only [qN, bV, BN, add_comp, sum_comp, C_comp, mul_comp, pow_comp, X_comp,
        Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
        Polynomial.map_X, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun l hl => ?_
      have hl' := Finset.mem_Icc.mp hl
      rw [mul_pow, ← C_pow, ← mul_assoc, ← C_mul, ← mul_assoc, ← C_mul]
      congr 2
      have hpow_ξ : (ξz ^ 2) ^ l = ξz ^ (2 * l - 1) * ξz := by
        calc (ξz ^ 2) ^ l = ξz ^ (2 * l) := (pow_mul ξz 2 l).symm
          _ = ξz ^ (2 * l - 1 + 1) := by congr 1; omega
          _ = ξz ^ (2 * l - 1) * ξz := pow_succ _ _
      have hpow_w : wz ^ (l + 1) = wz ^ l * wz := pow_succ _ _
      field_simp [hWz, hξz]
      rw [show (wz * ξz ^ 2) ^ l = wz ^ l * (ξz ^ 2) ^ l from mul_pow _ _ _, hpow_ξ, hpow_w]
      ring
    -- Evaluate `C (wz ^ (d - 1)) * (evalY qN (evalZ_Y z R)).comp (C c_scale * X)`.
    have hpoly_id :
        C (wz ^ (d - 1)) * (evalY qN (evalZ_Y z R)).comp (C c_scale * X) =
          C (ξz ^ 2) * (bV + (Φ BN).map π) := by
      have hRsum : evalZ_Y z R = ∑ j ∈ Finset.range (d + 1), C (evalZ z (R.coeff j)) * X ^ j := by
        have h1 := as_sum_range_C_mul_X_pow R
        conv_lhs => rw [h1, map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [evalZ_Y]
      have hRcoeff_sum : ∀ j ∈ Finset.range (d + 1),
          evalZ z (R.coeff j) = ∑ i ∈ Finset.range (uDeg + 1),
            C ((evalZ z (R.coeff j)).coeff i) * X ^ i := by
        intro j hj
        have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hdeg : (evalZ z (R.coeff j)).natDegree ≤ uDeg := by
          refine natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_
          simp only [evalZ, coe_mapRingHom, coeff_map, coe_evalRingHom]
          rw [huDeg_zero j hjd i hi, eval_zero]
        have h1 := as_sum_range_C_mul_X_pow (evalZ z (R.coeff j))
        conv_lhs => rw [h1]
        refine Finset.sum_subset (Finset.range_mono (by omega)) fun i hi hnot => ?_
        have hgt : (evalZ z (R.coeff j)).natDegree < i := by
          simp only [Finset.mem_range] at hi hnot; omega
        simp [coeff_eq_zero_of_natDegree_lt hgt]
      have hRcoeff_sum' : ∀ j ∈ Finset.range (d + 1),
          evalZ z (R.coeff j) = ∑ i ∈ Finset.range (uDeg + 1),
            C (((R.coeff j).coeff i).eval z) * X ^ i := by
        intro j hj
        conv_lhs => rw [hRcoeff_sum j hj]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [evalZ]
      have hLHS_expand :
          (evalY qN (evalZ_Y z R)).comp (C c_scale * X) =
            ∑ i ∈ Finset.range (uDeg + 1), ∑ s ∈ Finset.range (d + 1),
              C ((∑ j ∈ Finset.Icc s d,
                  (j.choose s : F) * ((R.coeff j).coeff i).eval z * y0 ^ (j - s)) *
                c_scale ^ i * (ξz / wz) ^ s) * X ^ i * bV ^ s := by
        rw [hRsum, map_sum, sum_comp]
        have hstep1 : ∀ j ∈ Finset.range (d + 1),
            (evalY qN (C (evalZ z (R.coeff j)) * X ^ j)).comp (C c_scale * X) =
              ∑ i ∈ Finset.range (uDeg + 1), ∑ s ∈ Finset.range (d + 1),
                (if s ≤ j then
                  C ((j.choose s : F) * ((R.coeff j).coeff i).eval z * y0 ^ (j - s) *
                    c_scale ^ i * (ξz / wz) ^ s) * X ^ i * bV ^ s
                else 0) := by
          intro j hj
          have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          rw [map_mul, map_pow, evalY_C, evalY_X, mul_comp, pow_comp, hqN_comp]
          rw [hRcoeff_sum' j hj, sum_comp]
          have hpow_bV : (C y0 + C (ξz / wz) * bV) ^ j =
              ∑ s ∈ Finset.range (d + 1),
                if s ≤ j then C ((j.choose s : F) * y0 ^ (j - s) * (ξz / wz) ^ s) * bV ^ s else 0 := by
            rw [add_comm, add_pow]
            rw [← Finset.sum_filter]
            have hfilt : (Finset.range (d + 1)).filter (fun s => s ≤ j) = Finset.range (j + 1) := by
              ext s; simp only [Finset.mem_filter, Finset.mem_range]; omega
            rw [hfilt]
            refine Finset.sum_congr rfl fun s hs => ?_
            rw [mul_pow, ← C_pow, ← C_pow, ← map_natCast C]
            simp only [map_mul]
            ring
          rw [hpow_bV, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [mul_comp, C_comp, pow_comp, X_comp, mul_pow, ← C_pow, Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ => ?_
          split_ifs
          · simp only [map_mul]
            ring
          · simp
        rw [Finset.sum_congr rfl hstep1]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s hs => ?_
        have hsd : s ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
        rw [← Finset.sum_filter]
        have hfilt : (Finset.range (d + 1)).filter (fun j => s ≤ j) = Finset.Icc s d := by
          ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega
        rw [hfilt]
        conv_rhs => rw [Finset.sum_mul, Finset.sum_mul, map_sum, Finset.sum_mul, Finset.sum_mul]
      rw [hLHS_expand, Finset.mul_sum]
      -- Split `i ∈ range (uDeg + 1)` into `i = 0` and `i ∈ Icc 1 uDeg`.
      rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos uDeg)]
      have hIco_u : Finset.Ico 1 (uDeg + 1) = Finset.Icc 1 uDeg := rfl
      rw [hIco_u]
      simp only [Φ, Polynomial.map_add, Polynomial.map_sum, Polynomial.map_mul,
        Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X, mul_add]
      -- Match the `i = 0` piece with `C (ξz ^ 2) * bV + C (ξz ^ 2) * ∑_{s=2}^d ...`,
      -- and the `i ≥ 1` piece with `C (ξz ^ 2) * ∑_{i=1}^{uDeg} ∑_{s=0}^d ...`.
      rw [← add_assoc]
      congr 1
      · -- `i = 0` piece: split `s ∈ range (d + 1)` into `s = 0`, `s = 1`, and `2 ≤ s ≤ d`.
        rw [Finset.mul_sum]
        rw [Finset.sum_range_eq_add_Ico _ (by omega : 0 < d + 1)]
        have hIco1 : Finset.Ico 1 (d + 1) = insert 1 (Finset.Icc 2 d) := by
          ext s; simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_Icc]; omega
        rw [hIco1, Finset.sum_insert (by simp)]
        -- `s = 0` vanishes because `H ∣ R0` and `(evalZ z H).eval y0 = 0`.
        have hs0_zero : (∑ j ∈ Finset.Icc 0 d,
            (j.choose 0 : F) * ((R.coeff j).coeff 0).eval z * y0 ^ (j - 0)) = 0 := by
          have hR0z : (evalZ z R0).eval y0 = 0 := by
            rw [hR0_eq, map_mul, eval_mul, hHz, zero_mul]
          have hsum_R0 : (evalZ z R0).eval y0 =
              ∑ j ∈ Finset.Icc 0 d, ((R.coeff j).coeff 0).eval z * y0 ^ j := by
            have h1 := as_sum_range_C_mul_X_pow R0
            have hR0_sum : R0 = ∑ j ∈ Finset.range (d + 1), C ((R.coeff j).coeff 0) * X ^ j := by
              conv_lhs => rw [h1]
              have hsub := Finset.sum_subset (Finset.range_mono (by omega : R0.natDegree + 1 ≤ d + 1))
                (f := fun j => C (R0.coeff j) * X ^ j) (fun j hj hnot => by
                  have hgt : R0.natDegree < j := by simp only [Finset.mem_range] at hj hnot; omega
                  simp [coeff_eq_zero_of_natDegree_lt hgt])
              rw [hsub]
              refine Finset.sum_congr rfl fun j _ => by dsimp only; rw [hR0_coeff j]
            conv_lhs => rw [hR0_sum, map_sum, eval_finset_sum]
            have hrange_eq : Finset.range (d + 1) = Finset.Icc 0 d := by
              ext j; simp only [Finset.mem_range, Finset.mem_Icc]; omega
            rw [hrange_eq]
            refine Finset.sum_congr rfl fun j _ => by simp
          rw [← hR0z, hsum_R0]
          refine Finset.sum_congr rfl fun j _ => by simp
        simp only [hs0_zero, zero_mul, map_zero, mul_zero, zero_add]
        -- `s = 1` matches `C (ξz ^ 2) * bV`, and `2 ≤ s ≤ d` matches `C (ξz ^ 2) * ∑_{s=2}^d ...`.
        rw [Finset.mul_sum]
        congr 1
        · have hB01 := hB0_eval z y0 hHz hMz 1 le_rfl (by omega)
          simp only [pow_zero, pow_one, mul_one]
          rw [← mul_assoc, ← C_mul]
          congr 1
          congr 1
          have h1 : wz ^ (d - 1) *
              (∑ j ∈ Finset.Icc 1 d, (j.choose 1 : F) * ((R.coeff j).coeff 0).eval z * y0 ^ (j - 1)) =
              ξz * wz := hB01.symm
          calc wz ^ (d - 1) *
                ((∑ j ∈ Finset.Icc 1 d, (j.choose 1 : F) * ((R.coeff j).coeff 0).eval z * y0 ^ (j - 1)) *
                  (ξz / wz))
              = (wz ^ (d - 1) *
                  ∑ j ∈ Finset.Icc 1 d, (j.choose 1 : F) * ((R.coeff j).coeff 0).eval z * y0 ^ (j - 1)) *
                  (ξz / wz) := by ring
            _ = (ξz * wz) * (ξz / wz) := by rw [h1]
            _ = ξz ^ 2 := by field_simp [hWz]
        · refine Finset.sum_congr rfl fun s hs => ?_
          have hs' := Finset.mem_Icc.mp hs
          have hB0s := hB0_eval z y0 hHz hMz s (by omega) hs'.2
          simp only [pow_zero, mul_one]
          rw [← mul_assoc (C (wz ^ (d - 1))), ← C_mul, ← mul_assoc (C (ξz ^ 2)), ← C_mul]
          congr 1
          congr 1
          rw [map_mul, map_pow]
          have hpow_w : wz ^ (d - 1) = wz ^ (d - s) * wz ^ (s - 1) := by
            rw [← pow_add]; congr 1; omega
          have hpow_ws : wz ^ s = wz ^ (s - 1) * wz := by
            rw [← pow_succ]; congr 1; omega
          have hpow_ξ : ξz ^ s = ξz ^ 2 * ξz ^ (s - 2) := by
            rw [← pow_add]; congr 1; omega
          have hcalc : wz ^ (d - 1) *
              ((∑ j ∈ Finset.Icc s d, (j.choose s : F) * ((R.coeff j).coeff 0).eval z * y0 ^ (j - s)) *
                (ξz / wz) ^ s) = ξz ^ 2 * (ξz ^ (s - 2) * π (B0 s)) := by
            rw [div_pow, hpow_w, hpow_ws, hpow_ξ]
            have hterm : wz ^ (d - s) *
                (∑ j ∈ Finset.Icc s d, (j.choose s : F) * ((R.coeff j).coeff 0).eval z * y0 ^ (j - s)) =
                π (B0 s) * wz := hB0s.symm
            field_simp [hWz, hξz]
            rw [hterm, mul_comm]
          exact hcalc
      · -- `i ≥ 1` piece.
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi' := Finset.mem_Icc.mp hi
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s hs => ?_
        have hsd : s ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
        have hBis := hBi_eval z y0 hHz hMz i s hsd
        rw [← mul_assoc (C (wz ^ (d - 1))), ← mul_assoc (C (wz ^ (d - 1))), ← C_mul,
          ← mul_assoc (C (ξz ^ 2)), ← mul_assoc (C (ξz ^ 2)), ← C_mul]
        congr 2
        congr 1
        rw [map_mul, map_mul, map_pow, map_pow, map_pow, regEval_ofZ]
        have hpow_c : c_scale ^ i = wz ^ i * ξz ^ (2 * i) := by
          dsimp only [c_scale]; rw [mul_pow, ← pow_mul]
        have hpow_w1 : wz ^ (d - 1) * wz ^ i = wz ^ (d - s) * wz ^ (i - 1) * wz ^ s := by
          rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
        have hpow_ξ1 : ξz ^ (2 * i) * ξz ^ s = ξz ^ 2 * ξz ^ (2 * i + s - 2) := by
          rw [← pow_add, ← pow_add]; congr 1; omega
        rw [hpow_c, div_pow, hBis]
        change wz ^ (d - 1) *
            ((∑ j ∈ Finset.Icc s d, (j.choose s : F) * ((R.coeff j).coeff i).eval z * y0 ^ (j - s)) *
              (wz ^ i * ξz ^ (2 * i)) * (ξz ^ s / wz ^ s)) =
          ξz ^ 2 * (wz ^ (i - 1) * ξz ^ (2 * i + s - 2) *
            (wz ^ (d - s) *
              ∑ j ∈ Finset.Icc s d, (j.choose s : F) * ((R.coeff j).coeff i).eval z * y0 ^ (j - s)))
        field_simp [hWz]
        calc (wz ^ (d - 1) *
                ∑ j ∈ Finset.Icc s d, (j.choose s : F) * ((R.coeff j).coeff i).eval z * y0 ^ (j - s)) *
              wz ^ i * ξz ^ (2 * i) * ξz ^ s
            = (wz ^ (d - 1) * wz ^ i) * (ξz ^ (2 * i) * ξz ^ s) *
                ∑ j ∈ Finset.Icc s d, (j.choose s : F) * ((R.coeff j).coeff i).eval z * y0 ^ (j - s) := by
              ring
          _ = (wz ^ (d - s) * wz ^ (i - 1) * wz ^ s) * (ξz ^ 2 * ξz ^ (2 * i + s - 2)) *
                ∑ j ∈ Finset.Icc s d, (j.choose s : F) * ((R.coeff j).coeff i).eval z * y0 ^ (j - s) := by
              rw [hpow_w1, hpow_ξ1]
          _ = (∑ j ∈ Finset.Icc s d, (j.choose s : F) * ((R.coeff j).coeff i).eval z * y0 ^ (j - s)) *
                wz ^ s * ξz ^ 2 * wz ^ (i - 1) * ξz ^ (2 * i + s - 2) * wz ^ (d - s) := by
              ring
    -- Step C: Extract `coeff l` of `evalY qN (evalZ_Y z R)` from `hpoly_id` and `hBN_eq0`.
    intro l hlN
    have hcoeff_eq := congrArg (fun p : Polynomial F => p.coeff l) hpoly_id
    dsimp only at hcoeff_eq
    have hRHS0 : (C (ξz ^ 2) * (bV + (Φ BN).map π)).coeff l = 0 := by
      rw [coeff_C_mul, show bV + (Φ BN).map π = (BN + Φ BN).map π from by simp [bV],
        coeff_map, hBN_eq0 l hlN, map_zero, mul_zero]
    rw [hRHS0, coeff_C_mul] at hcoeff_eq
    have hcomp_coeff : ∀ (f : Polynomial F) (c : F) (m : ℕ),
        (f.comp (C c * X)).coeff m = f.coeff m * c ^ m := by
      intro f c m
      induction f using Polynomial.induction_on' with
      | add p q hp hq => simp [add_comp, coeff_add, hp, hq, add_mul]
      | monomial n a =>
        rw [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, pow_comp, X_comp, mul_pow,
          ← C_pow, ← mul_assoc, ← C_mul, coeff_C_mul_X_pow, coeff_C_mul_X_pow]
        split_ifs with h
        · subst h; rfl
        · simp
    rw [hcomp_coeff] at hcoeff_eq
    have hnz : wz ^ (d - 1) ≠ 0 := pow_ne_zero _ hWz
    have hnz2 : c_scale ^ l ≠ 0 := pow_ne_zero _ hc_ne
    have h1 := (mul_eq_zero.mp hcoeff_eq).resolve_left hnz
    exact (mul_eq_zero.mp h1).resolve_right hnz2
  -- Apply `hensel_unique_over_field` to `P` and `qN`!
  have hP_vanish : ∀ l ≤ N, (evalY P (evalZ_Y z R)).coeff l = 0 := by
    intro l _; rw [hRP, coeff_zero]
  have huniq := hensel_unique_over_field (evalZ_Y z R) P qN N hqN0.symm hderiv_ne hP_vanish hqN_vanish
  have hPt := huniq t htN
  rw [hqN_coeff t htN] at hPt
  by_cases ht0 : t = 0
  · subst ht0
    rw [if_pos rfl, hβ0, regEval_T, pow_one, pow_zero, mul_one]
  · rw [if_neg ht0] at hPt ⊢
    have hden_ne : wz ^ (t + 1) * ξz ^ (2 * t - 1) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ hWz) (pow_ne_zero _ hξz)
    change π (β t) = wz ^ (t + 1) * ξz ^ (2 * t - 1) * P.coeff t
    rw [hPt]
    field_simp [hden_ne]

end TruncatedHensel

end RsProximity


