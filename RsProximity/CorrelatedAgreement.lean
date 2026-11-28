import RsProximity.Fold
import RsProximity.Distance

-- ============================================================================
-- Correlated agreement
-- ============================================================================
--
-- General correlated agreement over affine lines and the fold-specific FRI
-- kernel. Sections:
--
-- * LineCorrelatedAgreement: line words, fixed-pair agreement, close-challenge
--   probability, and the proximity-gap dichotomy.
-- * FoldCorrelatedAgreement: the characteristic-2 fold kernel and its
--   bad-challenge corollary.
--
-- Dependencies: Fold -> Distance -> CorrelatedAgreement.
-- Consumers: AffineCombiners and ListDecoding import the line API;
-- CritesStewartReduction uses it transitively through ListDecoding.
--
-- Reference: BCIKS Theorem 1.4.
--
-- Part of the RsProximity library; extracted on 2026-10-10 from the algebra
-- study repository (Crypto/ZK/BinaryFRI.lean).

namespace RsProximity

open Polynomial

section LineCorrelatedAgreement

variable {F : Type*} [Field F]

/-- The word at challenge `z` on the affine line through `u0` and `u1`. -/
def lineWord (u0 u1 : F → F) (z : F) : F → F :=
  fun x => u0 x + z * u1 x

/-- Two words agree with RS codewords on one shared, sufficiently large
subdomain of `L`. This is the conclusion of correlated agreement for a
fixed pair, before quantifying over all affine lines. -/
def pairCorrelatedAgreement (L : Finset F) (k : ℕ) (δ : ℝ)
    (u0 u1 : F → F) : Prop :=
  ∃ D' : Finset F, ∃ p q : Polynomial F,
    D' ⊆ L ∧ p.natDegree < k ∧ q.natDegree < k ∧
      (1 - δ) * (L.card : ℝ) ≤ (D'.card : ℝ) ∧
      ∀ x ∈ D', u0 x = p.eval x ∧ u1 x = q.eval x

/-- Challenges whose line words are `δ`-close to `RS[L, k]`. -/
noncomputable def closeLineChallenges [Fintype F] [DecidableEq F]
    (L : Finset F) (k : ℕ) (δ : ℝ) (u0 u1 : F → F) : Finset F := by
  classical
  exact Finset.univ.filter fun z => rsClose L k δ (lineWord u0 u1 z)

/-- The fraction of challenges whose line words are `δ`-close to
`RS[L, k]`: the finite uniform probability over the challenge field. -/
noncomputable def closeLineFraction [Fintype F] [DecidableEq F]
    (L : Finset F) (k : ℕ) (δ : ℝ) (u0 u1 : F → F) : ℝ :=
  ((closeLineChallenges L k δ u0 u1).card : ℝ) / (Fintype.card F : ℝ)

/-- Correlated agreement over lines (paper, Definition 2; BCIKS Theorem
1.4): if more than an `ε`-fraction of the line points are `δ`-close to
`RS[L, k]`, then the two original words have correlated agreement. -/
def lineCorrelatedAgreement [Fintype F] [DecidableEq F] (L : Finset F) (k : ℕ)
    (δ ε : ℝ) : Prop :=
  ∀ u0 u1 : F → F,
    ε < closeLineFraction L k δ u0 u1 →
      pairCorrelatedAgreement L k δ u0 u1

/-- The probability formulation of the close-challenge hypothesis is
equivalent to the count-based formulation used by the list-decoding
reduction. -/
theorem lt_closeLineFraction_iff [Fintype F] [DecidableEq F]
    (L : Finset F) (k : ℕ) (δ : ℝ) (u0 u1 : F → F) (ε : ℝ) :
    ε < closeLineFraction L k δ u0 u1 ↔
      ε * (Fintype.card F : ℝ) <
        ((closeLineChallenges L k δ u0 u1).card : ℝ) := by
  have hq : (0 : ℝ) < (Fintype.card F : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card F)
  rw [closeLineFraction, lt_div_iff₀ hq]

/-- The count-based presentation of `lineCorrelatedAgreement`. -/
theorem lineCorrelatedAgreement_iff_count [Fintype F] [DecidableEq F]
    (L : Finset F) (k : ℕ) (δ ε : ℝ) :
    lineCorrelatedAgreement L k δ ε ↔
      ∀ u0 u1 : F → F,
        ε * (Fintype.card F : ℝ) <
            ((closeLineChallenges L k δ u0 u1).card : ℝ) →
          pairCorrelatedAgreement L k δ u0 u1 := by
  constructor
  · intro h u0 u1 hε
    exact h u0 u1 ((lt_closeLineFraction_iff L k δ u0 u1 ε).2 hε)
  · intro h u0 u1 hε
    exact h u0 u1 ((lt_closeLineFraction_iff L k δ u0 u1 ε).1 hε)

/-- The forward reading of `lineCorrelatedAgreement`: sufficiently many
close line points give correlated agreement for the original pair. -/
theorem pairCorrelatedAgreement_of_closeLineFraction
    [Fintype F] [DecidableEq F]
    (L : Finset F) (k : ℕ) (δ ε : ℝ)
    (h : lineCorrelatedAgreement L k δ ε)
    (u0 u1 : F → F)
    (hP : ε < closeLineFraction L k δ u0 u1) :
    pairCorrelatedAgreement L k δ u0 u1 :=
  h u0 u1 hP

/-- The contrapositive, soundness reading: without correlated agreement,
at most an `ε`-fraction of challenges can produce close line words. -/
theorem closeLineFraction_le_of_not_pairCorrelatedAgreement
    [Fintype F] [DecidableEq F]
    (L : Finset F) (k : ℕ) (δ ε : ℝ)
    (h : lineCorrelatedAgreement L k δ ε)
    (u0 u1 : F → F)
    (hca : ¬ pairCorrelatedAgreement L k δ u0 u1) :
    closeLineFraction L k δ u0 u1 ≤ ε := by
  by_contra hP
  exact hca (h u0 u1 (lt_of_not_ge hP))

/-- Correlated agreement is preserved by every affine combination: the
shared codewords `p` and `q` give the line codeword `p + z • q`. -/
theorem rsClose_lineWord_of_pairCorrelatedAgreement
    [DecidableEq F]
    (L : Finset F) (k : ℕ) (δ : ℝ)
    (u0 u1 : F → F)
    (hca : pairCorrelatedAgreement L k δ u0 u1)
    (z : F) :
    rsClose L k δ (lineWord u0 u1 z) := by
  rcases hca with ⟨D', p, q, hD', hp, hq, hcard, hagree⟩
  have hsmul : (z • q).natDegree < k :=
    (natDegree_smul_le z q).trans_lt hq
  have hdeg : (p + z • q).natDegree < k :=
    (natDegree_add_le p (z • q)).trans_lt (max_lt hp hsmul)
  refine ⟨p + z • q, hdeg, ?_⟩
  have hsub : D' ⊆ L.filter fun x =>
      lineWord u0 u1 z x = (p + z • q).eval x := by
    intro x hx
    rw [Finset.mem_filter]
    refine ⟨hD' hx, ?_⟩
    have hx' := hagree x hx
    simp [lineWord, hx'.1, hx'.2, eval_add, eval_smul, smul_eq_mul]
  exact le_trans hcard (by exact_mod_cast Finset.card_le_card hsub)

/-- Once a pair has correlated agreement, every challenge produces a
close line word. -/
theorem closeLineChallenges_eq_univ_of_pairCorrelatedAgreement
    [Fintype F] [DecidableEq F]
    (L : Finset F) (k : ℕ) (δ : ℝ)
    (u0 u1 : F → F)
    (hca : pairCorrelatedAgreement L k δ u0 u1) :
    closeLineChallenges L k δ u0 u1 = Finset.univ := by
  classical
  rw [Finset.eq_univ_iff_forall]
  intro z
  rw [closeLineChallenges, Finset.mem_filter]
  exact ⟨Finset.mem_univ z,
    rsClose_lineWord_of_pairCorrelatedAgreement L k δ u0 u1 hca z⟩

/-- Correlated agreement makes the close-challenge probability one. -/
theorem closeLineFraction_eq_one_of_pairCorrelatedAgreement
    [Fintype F] [DecidableEq F]
    (L : Finset F) (k : ℕ) (δ : ℝ)
    (u0 u1 : F → F)
    (hca : pairCorrelatedAgreement L k δ u0 u1) :
    closeLineFraction L k δ u0 u1 = 1 := by
  have hq : (Fintype.card F : ℝ) ≠ 0 := by
    exact_mod_cast ((Fintype.card_pos : 0 < Fintype.card F).ne')
  rw [closeLineFraction,
    closeLineChallenges_eq_univ_of_pairCorrelatedAgreement L k δ u0 u1 hca]
  simp [hq]

/-- The proximity-gap behavior of a line: either few challenges are close,
or every challenge is close. -/
theorem closeLineFraction_le_or_eq_one
    [Fintype F] [DecidableEq F]
    (L : Finset F) (k : ℕ) (δ ε : ℝ)
    (h : lineCorrelatedAgreement L k δ ε)
    (u0 u1 : F → F) :
    closeLineFraction L k δ u0 u1 ≤ ε ∨
      closeLineFraction L k δ u0 u1 = 1 := by
  by_cases hca : pairCorrelatedAgreement L k δ u0 u1
  · exact Or.inr (closeLineFraction_eq_one_of_pairCorrelatedAgreement
      L k δ u0 u1 hca)
  · exact Or.inl (closeLineFraction_le_of_not_pairCorrelatedAgreement
      L k δ ε h u0 u1 hca)

end LineCorrelatedAgreement

section FoldCorrelatedAgreement

variable {F : Type*} [Field F] [CharP F 2]

/-- Fold-specific two-challenge kernel: if two distinct folds are `δ`-close
on the folded domain, then the original word is `2δ`-close on `L`. The two
agreement sets determine the fiber components on a large common subdomain.

This elementary, regime-free statement is separate from the tight-radius
probabilistic amplification used by FRI. For that amplification and its
current limitations, see BCIKS20, ePrint 2025/2055, and Crites–Stewart
(ePrint 2025/2046). -/
theorem fold_correlated_agreement
    [DecidableEq F]
    (β : F) (hβ : β ≠ 0) (L : Finset F) (hL : ∀ x ∈ L, x + β ∈ L)
    (k : ℕ) (δ : ℝ) (w : F → F) (c c' : F) (hcc : c ≠ c')
    (hc : rsCloseImage L k δ β (foldWord β c w))
    (hc' : rsCloseImage L k δ β (foldWord β c' w)) :
    rsClose L (2 * k) (2 * δ) w := by
  have _ := hβ
  have _ := hL
  rcases hc with ⟨g, hgdeg, hgcard⟩
  rcases hc' with ⟨g', hg'deg, hg'card⟩
  have hcc' : c + c' ≠ 0 := by
    intro h
    exact hcc (by linear_combination h - CharTwo.add_self_eq_zero c')
  let p1 : Polynomial F := C (c + c')⁻¹ * (g + g')
  let p0 : Polynomial F := g + C c * p1
  let f : Polynomial F := p0.comp (foldQ β) + X * p1.comp (foldQ β)
  have hp1deg : p1.natDegree < k := by
    have hsum : (g + g').natDegree < k :=
      (natDegree_add_le g g').trans_lt (max_lt hgdeg hg'deg)
    exact (natDegree_C_mul_le (c + c')⁻¹ (g + g')).trans_lt hsum
  have hp0deg : p0.natDegree < k := by
    have hmul : (C c * p1).natDegree < k :=
      (natDegree_C_mul_le c p1).trans_lt hp1deg
    exact (natDegree_add_le g (C c * p1)).trans_lt (max_lt hgdeg hmul)
  have hfdeg : f.natDegree < 2 * k := by
    have h0 : (p0.comp (foldQ β)).natDegree < 2 * k := by
      rw [natDegree_comp, foldQ_natDegree]
      omega
    have h1 : (X * p1.comp (foldQ β)).natDegree < 2 * k := by
      have hmul := natDegree_mul_le (p := X) (q := p1.comp (foldQ β))
      rw [natDegree_X, natDegree_comp, foldQ_natDegree] at hmul
      omega
    exact (natDegree_add_le _ _).trans_lt (max_lt h0 h1)
  refine ⟨f, hfdeg, ?_⟩
  set S : Finset F := L.filter fun x => foldWord β c w x = g.eval (foldMap β x)
  set S' : Finset F := L.filter fun x => foldWord β c' w x = g'.eval (foldMap β x)
  have hinter : (1 - 2 * δ) * (L.card : ℝ) ≤ ((S ∩ S').card : ℝ) := by
    have hcu := Finset.card_union_add_card_inter S S'
    have hunion : (S ∪ S').card ≤ L.card :=
      Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _)
        (Finset.filter_subset _ _))
    have hcuR : ((S ∪ S').card : ℝ) + ((S ∩ S').card : ℝ) =
        (S.card : ℝ) + (S'.card : ℝ) := by
      exact_mod_cast hcu
    have hunionR : ((S ∪ S').card : ℝ) ≤ L.card := by
      exact_mod_cast hunion
    linarith
  have hsub : S ∩ S' ⊆ L.filter fun x => w x = f.eval x := by
    intro x hx
    rw [Finset.mem_inter, Finset.mem_filter, Finset.mem_filter] at hx
    rw [Finset.mem_filter]
    refine ⟨hx.1.1, ?_⟩
    set b : F := (w x + w (x + β)) / β
    have hx1 : w x + (x + c) * b = g.eval (foldMap β x) := by
      simpa [foldWord, b, mul_div_assoc] using hx.1.2
    have hx2 : w x + (x + c') * b = g'.eval (foldMap β x) := by
      simpa [foldWord, b, mul_div_assoc] using hx.2.2
    have hsum : g.eval (foldMap β x) + g'.eval (foldMap β x) = (c + c') * b := by
      rw [← hx1, ← hx2]
      linear_combination CharTwo.add_self_eq_zero (w x) + CharTwo.add_self_eq_zero (x * b)
    have hp1eval : p1.eval (foldMap β x) = b := by
      simp only [p1, eval_mul, eval_C, eval_add]
      rw [hsum, inv_mul_cancel_left₀ hcc']
    have hp0eval : p0.eval (foldMap β x) = w x + x * b := by
      simp only [p0, eval_add, eval_mul, eval_C, hp1eval]
      rw [← hx1]
      linear_combination CharTwo.add_self_eq_zero (c * b)
    have hfeval : f.eval x = w x := by
      simp only [f, eval_add, eval_mul, eval_X, eval_comp, foldQ_eval, hp0eval, hp1eval]
      linear_combination CharTwo.add_self_eq_zero (x * b)
    exact hfeval.symm
  exact le_trans hinter (Nat.cast_le.mpr (Finset.card_le_card hsub))

/-- If w is not within 2δ of the code RS[L, 2k], at most one challenge brings
the fold within δ. For a uniform challenge in a finite field this bounds the
bad-event probability by 1/|F|. -/
theorem fold_bad_challenge_subsingleton
    [DecidableEq F]
    (β : F) (hβ : β ≠ 0) (L : Finset F) (hL : ∀ x ∈ L, x + β ∈ L)
    (k : ℕ) (δ : ℝ) (w : F → F)
    (hfar : ¬ rsClose L (2 * k) (2 * δ) w) :
    {c : F | rsCloseImage L k δ β (foldWord β c w)}.Subsingleton := by
  intro c hc c' hc'
  by_contra hne
  exact hfar (fold_correlated_agreement β hβ L hL k δ w c c' hne hc hc')

end FoldCorrelatedAgreement

end RsProximity
