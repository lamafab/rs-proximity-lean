import RsProximity.CorrelatedAgreement
import Mathlib.Data.Real.Sqrt

-- ============================================================================
-- List decodability of the Reed-Solomon code
-- ============================================================================
--
-- List decodability, decoding radii, and the capacity obstruction.
-- Contents: unique decoding, the Johnson radius, and the capacity obstruction.
-- (Johnson-regime correlated agreement `lineCorrelatedAgreement_upTo_johnsonRadius`
-- is proved in `BCIKS/JohnsonCA.lean`.)
--
-- CorrelatedAgreement.lean supplies the general affine-line API; Distance
-- and Fold are available transitively. CritesStewartReduction imports this
-- module for the list-decoding barrier; ResearchDirection uses it transitively.
--
-- References: Crites–Stewart (ePrint 2025/2046), Definition 1; BCI+23,
-- Theorem 1.4; Johnson 1962; Guruswami–Sudan 1998; Elias's list-decoding
-- capacity bound.
--
-- Part of the RsProximity library.

namespace RsProximity

open Polynomial

section ListDecoding

variable {F : Type*} [Field F]

/-- Around every word, at most `l` polynomials of degree `< k` agree with
it on at least `(1 - δ) * |L|` positions. A finset covers all such polynomials,
so the definition remains meaningful over arbitrary fields. -/
def rsListDecodable [DecidableEq F] (L : Finset F) (k : ℕ) (δ : ℝ) (l : ℕ) : Prop :=
  ∀ u : F → F, ∃ ps : Finset (Polynomial F), ps.card ≤ l ∧
    ∀ p : Polynomial F, p.natDegree < k →
      ((L.filter fun x => u x = p.eval x).card : ℝ) ≥ (1 - δ) * (L.card : ℝ) → p ∈ ps

/-- To prove `(δ, l)`-list decodability, it suffices to bound the cardinality
of every finite set of `δ`-close polynomials of degree `< k` by `l`. -/
theorem rsListDecodable_of_card_le [DecidableEq F]
    (L : Finset F) (k : ℕ) (δ : ℝ) (l : ℕ)
    (h : ∀ u : F → F, ∀ ps : Finset (Polynomial F),
      (∀ p ∈ ps, p.natDegree < k ∧
        ((L.filter fun x => u x = p.eval x).card : ℝ) ≥ (1 - δ) * (L.card : ℝ)) →
      ps.card ≤ l) :
    rsListDecodable L k δ l := by
  classical
  intro u
  let P : Polynomial F → Prop := fun p =>
    p.natDegree < k ∧
      ((L.filter fun x => u x = p.eval x).card : ℝ) ≥ (1 - δ) * (L.card : ℝ)
  let S : Finset ℕ := (Finset.range (l + 1)).filter fun m =>
    ∃ ps : Finset (Polynomial F), (∀ p ∈ ps, P p) ∧ ps.card = m
  have hS0 : 0 ∈ S := by
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.zero_lt_succ l, ∅, by simp, rfl⟩
  let m := S.max' ⟨0, hS0⟩
  have hmS : m ∈ S := Finset.max'_mem S ⟨0, hS0⟩
  rw [Finset.mem_filter, Finset.mem_range] at hmS
  rcases hmS with ⟨hml, ps, hpsP, hpscard⟩
  refine ⟨ps, hpscard ▸ Nat.lt_succ_iff.mp hml, ?_⟩
  intro p hp hpu
  by_contra hnot
  have hinsP : ∀ q ∈ insert p ps, P q := by
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hq
    · exact ⟨hp, hpu⟩
    · exact hpsP q hq
  have hinscard : (insert p ps).card = m + 1 := by
    rw [Finset.card_insert_of_notMem hnot, hpscard]
  have hinsle : m + 1 ≤ l := by
    rw [← hinscard]
    exact h u (insert p ps) hinsP
  have hm1S : m + 1 ∈ S := by
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.lt_succ_of_le hinsle, insert p ps, hinsP, hinscard⟩
  have hle : m + 1 ≤ m := Finset.le_max' S (m + 1) hm1S
  omega

/-- At list size 1 the close codeword is unique: two low-degree
polynomials both δ-close to the same word are equal. -/
theorem rsListDecodable_one_unique [DecidableEq F] (L : Finset F) (k : ℕ) (δ : ℝ)
    (h : rsListDecodable L k δ 1) (u : F → F) (p q : Polynomial F)
    (hp : p.natDegree < k) (hq : q.natDegree < k)
    (hpδ : ((L.filter fun x => u x = p.eval x).card : ℝ) ≥ (1 - δ) * (L.card : ℝ))
    (hqδ : ((L.filter fun x => u x = q.eval x).card : ℝ) ≥ (1 - δ) * (L.card : ℝ)) :
    p = q := by
  obtain ⟨ps, hcard, hmem⟩ := h u
  have hp' : p ∈ ps := hmem p hp hpδ
  have hq' : q ∈ ps := hmem q hq hqδ
  rw [Finset.card_le_one] at hcard
  exact hcard p hp' q hq'

-- ----------------------------------------------------------------------------
-- Unique decoding: half the minimum distance
-- ----------------------------------------------------------------------------
-- Below half the minimum distance d_min = n − k + 1, every Hamming ball
-- contains at most one codeword: two δ-close codewords agree with the
-- word on ≥ (1 − 2δ)·n points, hence with each other, and their
-- difference is a polynomial of degree ≤ k − 1 with that many roots.

/-- Pairwise form: two codewords δ-close to the same word with
2δ·|L| < |L| − k + 1 are equal. -/
theorem eq_of_close_lt_half_dist [DecidableEq F] (L : Finset F) (k : ℕ) (δ : ℝ)
    (u : F → F) (p q : Polynomial F)
    (hp : p.natDegree < k) (hq : q.natDegree < k)
    (hpδ : ((L.filter fun x => u x = p.eval x).card : ℝ) ≥ (1 - δ) * (L.card : ℝ))
    (hqδ : ((L.filter fun x => u x = q.eval x).card : ℝ) ≥ (1 - δ) * (L.card : ℝ))
    (hδ : 2 * δ * (L.card : ℝ) < (L.card : ℝ) - k + 1) :
    p = q := by
  by_contra hne
  have hsub : p - q ≠ 0 := sub_ne_zero.mpr hne
  -- The agreement counts, over ℝ.
  have hinter : (((L.filter fun x => u x = p.eval x) ∩
      (L.filter fun x => u x = q.eval x)).card : ℝ) ≥ (1 - 2 * δ) * (L.card : ℝ) := by
    have hcu := Finset.card_union_add_card_inter
      (L.filter fun x => u x = p.eval x) (L.filter fun x => u x = q.eval x)
    have hunion : ((L.filter fun x => u x = p.eval x) ∪
        (L.filter fun x => u x = q.eval x)).card ≤ L.card :=
      Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _)
        (Finset.filter_subset _ _))
    have hcuR : (((L.filter fun x => u x = p.eval x) ∪
        (L.filter fun x => u x = q.eval x)).card : ℝ) +
        ((L.filter fun x => u x = p.eval x) ∩
          (L.filter fun x => u x = q.eval x)).card =
        ((L.filter fun x => u x = p.eval x).card : ℝ) +
          (L.filter fun x => u x = q.eval x).card := by
      exact_mod_cast hcu
    have hunionR : (((L.filter fun x => u x = p.eval x) ∪
        (L.filter fun x => u x = q.eval x)).card : ℝ) ≤ L.card := by
      exact_mod_cast hunion
    linarith
  -- Points where both agree with u are points where p and q agree.
  have hincl : (L.filter fun x => u x = p.eval x) ∩
      (L.filter fun x => u x = q.eval x) ⊆
      L.filter fun x => p.eval x = q.eval x := by
    intro x hx
    rw [Finset.mem_inter, Finset.mem_filter, Finset.mem_filter] at hx
    rw [Finset.mem_filter]
    exact ⟨hx.1.1, hx.1.2.symm.trans hx.2.2⟩
  -- The pairwise agreement set of p and q has size at most k − 1.
  have hpq : (L.filter fun x => p.eval x = q.eval x).card ≤ k - 1 := by
    rcases k with _ | k'
    · exact absurd hp (Nat.not_lt_zero _)
    · have hdeg : (p - q).natDegree ≤ k' := by
        have h := natDegree_sub_le p q
        have hpk : p.natDegree ≤ k' := Nat.lt_succ_iff.mp hp
        have hqk : q.natDegree ≤ k' := Nat.lt_succ_iff.mp hq
        omega
      refine (Finset.card_le_card ?_).trans
        ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans hdeg))
      intro x hx
      rw [Finset.mem_filter] at hx
      rw [Multiset.mem_toFinset, mem_roots hsub, IsRoot.def, eval_sub]
      exact sub_eq_zero.mpr hx.2
  -- Chain: (1 − 2δ)·n ≤ |A_p ∩ A_q| ≤ |A_pq| ≤ k − 1 contradicts hδ.
  have h1 : (1 - 2 * δ) * (L.card : ℝ) ≤
      ((L.filter fun x => p.eval x = q.eval x).card : ℝ) :=
    le_trans hinter (Nat.cast_le.mpr (Finset.card_le_card hincl))
  have h2 : ((L.filter fun x => p.eval x = q.eval x).card : ℝ) ≤ (k : ℝ) - 1 := by
    rcases k with _ | k'
    · exact absurd hp (Nat.not_lt_zero _)
    · have hpq' : (L.filter fun x => p.eval x = q.eval x).card ≤ k' := by
        simpa using hpq
      have hk : ((k' + 1 : ℕ) : ℝ) - 1 = (k' : ℝ) := by push_cast; ring
      rw [hk]
      exact_mod_cast hpq'
  nlinarith [h1, h2, hδ]

/-- The unique-decoding guarantee: below half the minimum distance, RS
codes are (δ, 1)-list decodable. -/
theorem rsListDecodable_one_of_lt_half_dist [DecidableEq F] (L : Finset F) (k : ℕ)
    (δ : ℝ) (hδ : 2 * δ * (L.card : ℝ) < (L.card : ℝ) - k + 1) :
    rsListDecodable L k δ 1 := by
  classical
  intro u
  by_cases hex : ∃ p : Polynomial F, p.natDegree < k ∧
    ((L.filter fun x => u x = p.eval x).card : ℝ) ≥ (1 - δ) * (L.card : ℝ)
  · obtain ⟨p0, hp0, hp0δ⟩ := hex
    refine ⟨{p0}, by simp, ?_⟩
    intro p hp hpδ
    rw [Finset.mem_singleton]
    exact eq_of_close_lt_half_dist L k δ u p p0 hp hp0 hpδ hp0δ hδ
  · refine ⟨∅, by simp, ?_⟩
    intro p hp hpδ
    exfalso
    exact hex ⟨p, hp, hpδ⟩

/-- The (1 − ρ)/2 form: below the unique-decoding radius, list size 1
suffices. -/
theorem rsListDecodable_one_of_le_uniqueDecodingRadius [DecidableEq F]
    (L : Finset F) (hL : 0 < L.card) (k : ℕ) (δ : ℝ)
    (hδ : δ ≤ (1 - (k : ℝ) / L.card) / 2) :
    rsListDecodable L k δ 1 := by
  apply rsListDecodable_one_of_lt_half_dist
  have hn : (0 : ℝ) < L.card := by exact_mod_cast hL
  have h1 : (1 - (k : ℝ) / (L.card : ℝ)) * (L.card : ℝ) = (L.card : ℝ) - k := by
    field_simp [hn.ne']
  have h2 : 2 * δ * (L.card : ℝ) ≤ (L.card : ℝ) - k := by
    have h3 : 2 * δ ≤ 1 - (k : ℝ) / L.card := by linarith [hδ]
    calc 2 * δ * (L.card : ℝ) ≤ (1 - (k : ℝ) / L.card) * (L.card : ℝ) :=
        mul_le_mul_of_nonneg_right h3 hn.le
      _ = (L.card : ℝ) - k := h1
  linarith [h2]

-- ----------------------------------------------------------------------------
-- The Johnson bound
-- ----------------------------------------------------------------------------
-- TODO: define rate p = k/n separately.
--
-- The largest radius with a proved small-list guarantee: a code of
-- relative distance μ is list decodable up to 1 − √(1 − μ). For RS
-- codes this gives the Johnson radius 1 − √ρ.
--
-- The relative distance μ = d_min/n is the minimum distance over the block
-- length, a fixed attribute of the code, not the radius δ. For RS,
-- μ = d_min/n = (n − k + 1)/n = 1 − k/n + 1/n = 1 − ρ + 1/n.
--
-- The exact RS Johnson radius is (as n grows the 1/n evaporates):
--   1 − √(1 − μ)    with μ = 1 − ρ + 1/n
--   = 1 − √(1 − 1 + ρ − 1/n)
--   = 1 − √(ρ − 1/n)
--
-- Proved below: behavior lemmas and the Johnson list-decoding bound.
-- Correlated agreement up to the Johnson radius (BCIKS) is proved in `BCIKS/JohnsonCA.lean`.

/-- The Johnson radius 1 − √ρ as a function of the rate ρ. -/
noncomputable def johnsonRadius (ρ : ℝ) : ℝ := 1 - Real.sqrt ρ

/-- At rate 0 the radius is 1. -/
theorem johnsonRadius_zero : johnsonRadius 0 = 1 := by
  simp [johnsonRadius]

/-- At rate 1 the radius is 0. -/
theorem johnsonRadius_one : johnsonRadius 1 = 0 := by
  simp [johnsonRadius]

/-- The radius shrinks as the rate grows. -/
theorem johnsonRadius_antiOn : StrictAntiOn johnsonRadius (Set.Icc 0 1) := by
  intro x hx y hy hxy
  have hs : Real.sqrt x < Real.sqrt y := Real.sqrt_lt_sqrt hx.1 hxy
  unfold johnsonRadius
  linarith

/-- (1−ρ)/2 ≤ 1−√ρ, equivalently (1−√ρ)² ≥ 0. -/
theorem uniqueDecodingRadius_le_johnsonRadius {ρ : ℝ} (h0 : 0 ≤ ρ) :
    (1 - ρ) / 2 ≤ johnsonRadius ρ := by
  have hs := Real.sq_sqrt h0
  have h : 2 * Real.sqrt ρ ≤ 1 + ρ := by
    nlinarith [sq_nonneg (1 - Real.sqrt ρ)]
  unfold johnsonRadius
  linarith

/-- 1−√ρ ≤ 1−ρ for 0 ≤ ρ ≤ 1, equivalently √ρ·(1−√ρ) ≥ 0. -/
theorem johnsonRadius_le_capacity {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) :
    johnsonRadius ρ ≤ 1 - ρ := by
  have hs1 : Real.sqrt ρ ≤ 1 := (Real.sqrt_le_sqrt h1).trans_eq Real.sqrt_one
  have hs := Real.sq_sqrt h0
  have hprod : 0 ≤ Real.sqrt ρ * (1 - Real.sqrt ρ) :=
    mul_nonneg (Real.sqrt_nonneg ρ) (sub_nonneg.mpr hs1)
  unfold johnsonRadius
  nlinarith

/-- Rate 1/4 (a common FRI blowup): the Johnson radius is exactly 1/2. -/
theorem johnsonRadius_quarter : johnsonRadius (1/4 : ℝ) = 1/2 := by
  have h : Real.sqrt (1/4 : ℝ) = 1/2 := by
    rw [show (1/4 : ℝ) = (1/2)^2 by norm_num, Real.sqrt_sq (by norm_num)]
  unfold johnsonRadius
  rw [h]
  norm_num

/-- The Johnson bound for RS codes (Johnson 1962; Guruswami–Sudan 1998):
up to the Johnson radius `1 - √(k / |L|)`, `RS[L, k]` is `(δ, |L|²)`-list
decodable (in fact the double-counting proof yields list size `≤ |L|`). -/
theorem rsListDecodable_upTo_johnsonRadius [DecidableEq F]
    (L : Finset F) (hL : 0 < L.card) (k : ℕ) (δ : ℝ)
    (hδ : δ ≤ johnsonRadius ((k : ℝ) / L.card)) :
    rsListDecodable L k δ (L.card ^ 2) := by
  apply rsListDecodable_of_card_le
  intro u ps hps
  by_cases hM0 : ps.card = 0
  · rw [hM0]; exact Nat.zero_le _
  have hM_pos : 0 < ps.card := Nat.pos_of_ne_zero hM0
  have hps_ne : ps.Nonempty := Finset.card_pos.mp hM_pos
  obtain ⟨p0, hp0⟩ := hps_ne
  have hk_pos : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le _) (hps p0 hp0).1
  let d : F → ℕ := fun x => (ps.filter fun p => u x = p.eval x).card
  have hsum_d : ∑ x ∈ L, d x =
      ∑ p ∈ ps, (L.filter fun x => u x = p.eval x).card := by
    simp only [d, Finset.card_filter]
    exact Finset.sum_comm
  have hsum_d_ge : (ps.card : ℝ) * ((1 - δ) * (L.card : ℝ)) ≤
      ∑ x ∈ L, (d x : ℝ) := by
    have hcast : ∑ x ∈ L, (d x : ℝ) =
        ∑ p ∈ ps, ((L.filter fun x => u x = p.eval x).card : ℝ) := by
      exact_mod_cast hsum_d
    rw [hcast]
    calc
      (ps.card : ℝ) * ((1 - δ) * (L.card : ℝ))
          = ∑ _p ∈ ps, (1 - δ) * (L.card : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ ps, ((L.filter fun x => u x = p.eval x).card : ℝ) :=
            Finset.sum_le_sum fun p hp => (hps p hp).2
  have hsq_d_le : ∑ x ∈ L, (d x) ^ 2 ≤
      ps.card * (L.card + (ps.card - 1) * (k - 1)) := by
    have hsq_pt : ∀ x : F, (d x) ^ 2 =
        ∑ p ∈ ps, ∑ q ∈ ps, if u x = p.eval x ∧ u x = q.eval x then 1 else 0 := by
      intro x
      simp only [d, sq, Finset.card_filter, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
      by_cases h1 : u x = p.eval x <;> by_cases h2 : u x = q.eval x <;> simp [h1, h2]
    have hswap : ∑ x ∈ L, (d x) ^ 2 =
        ∑ p ∈ ps, ∑ q ∈ ps,
          (L.filter fun x => u x = p.eval x ∧ u x = q.eval x).card := by
      simp_rw [hsq_pt]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.card_filter]
    rw [hswap]
    calc
      ∑ p ∈ ps, ∑ q ∈ ps,
            (L.filter fun x => u x = p.eval x ∧ u x = q.eval x).card
          ≤ ∑ _p ∈ ps, (L.card + (ps.card - 1) * (k - 1)) := by
        refine Finset.sum_le_sum fun p hp => ?_
        rw [← Finset.add_sum_erase _ _ hp]
        have hdiag :
            (L.filter fun x => u x = p.eval x ∧ u x = p.eval x).card ≤ L.card :=
          Finset.card_le_card (Finset.filter_subset _ _)
        have hoff :
            ∑ q ∈ ps.erase p,
              (L.filter fun x => u x = p.eval x ∧ u x = q.eval x).card ≤
              (ps.erase p).card * (k - 1) := by
          calc
            ∑ q ∈ ps.erase p,
                (L.filter fun x => u x = p.eval x ∧ u x = q.eval x).card
                ≤ ∑ _q ∈ ps.erase p, (k - 1) := by
              refine Finset.sum_le_sum fun q hq => ?_
              have hqps : q ∈ ps := Finset.mem_of_mem_erase hq
              have hne : p - q ≠ 0 :=
                sub_ne_zero.mpr (Ne.symm (Finset.ne_of_mem_erase hq))
              have hpqdeg : (p - q).natDegree ≤ k - 1 := by
                have hsub := natDegree_sub_le p q
                have hpdeg := (hps p hp).1
                have hqdeg := (hps q hqps).1
                omega
              refine (Finset.card_le_card ?_).trans
                ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans hpqdeg))
              intro x hx
              rw [Finset.mem_filter] at hx
              rw [Multiset.mem_toFinset, mem_roots hne, IsRoot.def, eval_sub]
              exact sub_eq_zero.mpr (hx.2.1.symm.trans hx.2.2)
            _ = (ps.erase p).card * (k - 1) := by simp
        rw [Finset.card_erase_of_mem hp] at hoff
        omega
      _ = ps.card * (L.card + (ps.card - 1) * (k - 1)) := by simp
  have hcs : (∑ x ∈ L, (d x : ℝ)) ^ 2 ≤
      (L.card : ℝ) * ∑ x ∈ L, (d x : ℝ) ^ 2 := by
    have hnonneg : (0 : ℝ) ≤
        ∑ x ∈ L, ∑ y ∈ L, ((d x : ℝ) - (d y : ℝ)) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hexpand : ∑ x ∈ L, ∑ y ∈ L, ((d x : ℝ) - (d y : ℝ)) ^ 2 =
        2 * ((L.card : ℝ) * ∑ x ∈ L, (d x : ℝ) ^ 2 -
          (∑ x ∈ L, (d x : ℝ)) ^ 2) := by
      simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
      ring
    linarith
  have hn_pos : (0 : ℝ) < (L.card : ℝ) := by exact_mod_cast hL
  have hM_posR : (0 : ℝ) < (ps.card : ℝ) := by exact_mod_cast hM_pos
  have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
  have h1δ_ge : Real.sqrt ((k : ℝ) / (L.card : ℝ)) ≤ 1 - δ := by
    unfold johnsonRadius at hδ
    linarith
  have h1δ_nonneg : 0 ≤ 1 - δ := le_trans (Real.sqrt_nonneg _) h1δ_ge
  have hsq_1δ : (k : ℝ) / (L.card : ℝ) ≤ (1 - δ) ^ 2 := by
    have hkn_nonneg : 0 ≤ (k : ℝ) / (L.card : ℝ) :=
      div_nonneg (Nat.cast_nonneg k) hn_pos.le
    calc
      (k : ℝ) / (L.card : ℝ) = (Real.sqrt ((k : ℝ) / (L.card : ℝ))) ^ 2 :=
        (Real.sq_sqrt hkn_nonneg).symm
      _ ≤ (1 - δ) ^ 2 :=
        sq_le_sq' (by linarith [Real.sqrt_nonneg ((k : ℝ) / (L.card : ℝ))]) h1δ_ge
  have hkn_le : (k : ℝ) * (L.card : ℝ) ≤ ((1 - δ) * (L.card : ℝ)) ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_right hsq_1δ (sq_nonneg (L.card : ℝ))
    have h2 : (k : ℝ) / (L.card : ℝ) * (L.card : ℝ) ^ 2 = (k : ℝ) * (L.card : ℝ) := by
      field_simp [hn_pos.ne']
    rw [h2] at h1
    linarith [show ((1 - δ) * (L.card : ℝ)) ^ 2 = (1 - δ) ^ 2 * (L.card : ℝ) ^ 2 by ring]
  have hsq_d_R : ∑ x ∈ L, (d x : ℝ) ^ 2 ≤
      (ps.card : ℝ) * ((L.card : ℝ) + ((ps.card : ℝ) - 1) * ((k : ℝ) - 1)) := by
    have hcast : ((∑ x ∈ L, (d x) ^ 2 : ℕ) : ℝ) ≤
        ((ps.card * (L.card + (ps.card - 1) * (k - 1)) : ℕ) : ℝ) := by
      exact_mod_cast hsq_d_le
    push_cast [Nat.cast_sub hM_pos, Nat.cast_sub hk_pos] at hcast
    exact hcast
  have hchain : (ps.card : ℝ) ^ 2 * ((k : ℝ) * (L.card : ℝ)) ≤
      (L.card : ℝ) * ((ps.card : ℝ) *
        ((L.card : ℝ) + ((ps.card : ℝ) - 1) * ((k : ℝ) - 1))) := by
    have hsum_nonneg : 0 ≤ (ps.card : ℝ) * ((1 - δ) * (L.card : ℝ)) :=
      mul_nonneg hM_posR.le (mul_nonneg h1δ_nonneg hn_pos.le)
    calc
      (ps.card : ℝ) ^ 2 * ((k : ℝ) * (L.card : ℝ))
          ≤ (ps.card : ℝ) ^ 2 * ((1 - δ) * (L.card : ℝ)) ^ 2 :=
            mul_le_mul_of_nonneg_left hkn_le (sq_nonneg _)
      _ = ((ps.card : ℝ) * ((1 - δ) * (L.card : ℝ))) ^ 2 := by ring
      _ ≤ (∑ x ∈ L, (d x : ℝ)) ^ 2 :=
            sq_le_sq' (by linarith) hsum_d_ge
      _ ≤ (L.card : ℝ) * ∑ x ∈ L, (d x : ℝ) ^ 2 := hcs
      _ ≤ (L.card : ℝ) * ((ps.card : ℝ) *
            ((L.card : ℝ) + ((ps.card : ℝ) - 1) * ((k : ℝ) - 1))) :=
            mul_le_mul_of_nonneg_left hsq_d_R hn_pos.le
  have hlin : (ps.card : ℝ) * (k : ℝ) ≤
      (L.card : ℝ) + ((ps.card : ℝ) - 1) * ((k : ℝ) - 1) := by
    have hmul_pos : 0 < (ps.card : ℝ) * (L.card : ℝ) := mul_pos hM_posR hn_pos
    have hrew : ((ps.card : ℝ) * (L.card : ℝ)) * ((ps.card : ℝ) * (k : ℝ)) ≤
        ((ps.card : ℝ) * (L.card : ℝ)) *
          ((L.card : ℝ) + ((ps.card : ℝ) - 1) * ((k : ℝ) - 1)) := by
      linarith
    exact le_of_mul_le_mul_left hrew hmul_pos
  have hM_le_n : ps.card ≤ L.card := by
    have : (ps.card : ℝ) ≤ (L.card : ℝ) := by linarith
    exact_mod_cast this
  calc
    ps.card ≤ L.card := hM_le_n
    _ = L.card * 1 := (Nat.mul_one _).symm
    _ ≤ L.card * L.card := Nat.mul_le_mul_left L.card hL
    _ = L.card ^ 2 := (sq L.card).symm

-- ----------------------------------------------------------------------------
-- The capacity wall: beyond 1 − ρ, no small-list guarantee
-- ----------------------------------------------------------------------------
-- Unique decoding gives at most one candidate, while the Johnson bound
-- gives bounded lists in its regime. Beyond δ = 1 − ρ, the packing bound
-- forces some received word to have exponentially many nearby codewords.
-- The exact finite-field bound below also explains why the capacity
-- hypothesis in the Crites–Stewart reduction cannot simply be removed.

/-- Exact finite-field packing form of the capacity obstruction: if
`1 - k / |L| < δ` and `l` is below the displayed counting bound, then
`RS[L, k]` is not `(δ, l)`-list decodable. The bound follows by averaging
Hamming balls over all received words (Elias). -/
theorem not_rsListDecodable_above_capacity [Fintype F] [DecidableEq F]
    (L : Finset F) (hL : 0 < L.card) (k : ℕ) (hk : 0 < k) (δ : ℝ) (l : ℕ)
    (hδ0 : 0 ≤ δ)
    (hδ : 1 - (k : ℝ) / L.card < δ)
    (hl : (l : ℝ) * (Fintype.card F : ℝ) ^ L.card <
      (Fintype.card F : ℝ) ^ k * (L.card.choose ⌊δ * (L.card : ℝ)⌋₊ : ℝ) *
        ((Fintype.card F : ℝ) - 1) ^ ⌊δ * (L.card : ℝ)⌋₊) :
    ¬ rsListDecodable L k δ l := by
  classical
  have _ := hL
  have _ := hδ
  intro hld
  set r : ℕ := ⌊δ * (L.card : ℝ)⌋₊
  have hr_le : r ≤ L.card := by
    by_contra hgt
    have hch : L.card.choose r = 0 := Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hgt)
    rw [hch] at hl
    simp only [Nat.cast_zero, mul_zero, zero_mul] at hl
    have hnonneg : (0 : ℝ) ≤ (l : ℝ) * (Fintype.card F : ℝ) ^ L.card :=
      mul_nonneg (Nat.cast_nonneg l) (pow_nonneg (Nat.cast_nonneg _) _)
    linarith
  -- Construct the finset `Ps` of all `q^k` polynomials of `natDegree < k`.
  let toPoly : (Fin k → F) → Polynomial F := fun c =>
    ∑ i : Fin k, C (c i) * X ^ (i : ℕ)
  have htoPoly_coeff : ∀ (c : Fin k → F) (j : ℕ),
      (toPoly c).coeff j = if hj : j < k then c ⟨j, hj⟩ else 0 := by
    intro c j
    simp only [toPoly, finset_sum_coeff, coeff_C_mul_X_pow]
    by_cases hj : j < k
    · rw [dif_pos hj]
      rw [Finset.sum_eq_single ⟨j, hj⟩]
      · simp
      · intro i _ hi
        have hne : j ≠ (i : ℕ) := fun h => hi (Fin.ext h.symm)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [dif_neg hj]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hne : j ≠ (i : ℕ) := by omega
      simp [hne]
  have htoPoly_inj : Function.Injective toPoly := by
    intro c1 c2 h
    funext j
    have hc := congrArg (fun p : Polynomial F => p.coeff (j : ℕ)) h
    simpa [htoPoly_coeff, j.isLt] using hc
  have htoPoly_deg : ∀ c : Fin k → F, (toPoly c).natDegree < k := by
    intro c
    by_cases h0 : toPoly c = 0
    · rw [h0, natDegree_zero]; exact hk
    · by_contra hge
      have hcoeff0 : (toPoly c).coeff (toPoly c).natDegree = 0 := by
        rw [htoPoly_coeff, dif_neg hge]
      exact leadingCoeff_ne_zero.mpr h0 hcoeff0
  let Ps : Finset (Polynomial F) := Finset.univ.image toPoly
  have hPs_card : Ps.card = (Fintype.card F) ^ k := by
    rw [Finset.card_image_of_injective _ htoPoly_inj, Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin]
  have hPs_deg : ∀ p ∈ Ps, p.natDegree < k := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨c, _, rfl⟩
    exact htoPoly_deg c
  -- Extend each word on `L` to `F → F` and choose its covering list.
  let extWord : ({x // x ∈ L} → F) → (F → F) := fun w x =>
    if hx : x ∈ L then w ⟨x, hx⟩ else 0
  choose listOf hlist_card hlist_mem using fun w => hld (extWord w)
  -- Upper bound on pairs `(w, p)` with `p ∈ Ps` and `p ∈ listOf w`.
  have hupper : ∑ w : {x // x ∈ L} → F, (Ps.filter fun p => p ∈ listOf w).card ≤
      l * (Fintype.card F) ^ L.card := by
    calc
      ∑ w : {x // x ∈ L} → F, (Ps.filter fun p => p ∈ listOf w).card
          ≤ ∑ w : {x // x ∈ L} → F, (listOf w).card := by
            refine Finset.sum_le_sum fun w _ => ?_
            exact Finset.card_le_card fun p hp => (Finset.mem_filter.mp hp).2
      _ ≤ ∑ _w : {x // x ∈ L} → F, l :=
            Finset.sum_le_sum fun w _ => hlist_card w
      _ = Fintype.card ({x // x ∈ L} → F) * l := by
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
      _ = l * (Fintype.card F) ^ L.card := by
            rw [Fintype.card_fun, Fintype.card_coe, mul_comm]
  -- For each `p ∈ Ps`, count words at exact Hamming distance `r` from `p` on `L`.
  have hball : ∀ p ∈ Ps,
      L.card.choose r * (Fintype.card F - 1) ^ r ≤
        (Finset.univ.filter fun w : {x // x ∈ L} → F => p ∈ listOf w).card := by
    intro p hp
    let Idx := Σ E : {E // E ∈ L.powersetCard r},
      ({x // x ∈ E.1} → {y : F // y ≠ 0})
    let mkWord : Idx → ({x // x ∈ L} → F) := fun ⟨E, g⟩ x =>
      p.eval x.1 + if hx : x.1 ∈ E.1 then (g ⟨x.1, hx⟩).1 else 0
    have hdisagree : ∀ (E : {E // E ∈ L.powersetCard r})
        (g : {x // x ∈ E.1} → {y : F // y ≠ 0}),
        (L.filter fun x => extWord (mkWord ⟨E, g⟩) x ≠ p.eval x) = E.1 := by
      intro E g
      have hEL : E.1 ⊆ L := (Finset.mem_powersetCard.mp E.2).1
      ext x
      rw [Finset.mem_filter]
      by_cases hxL : x ∈ L
      · simp only [hxL, true_and, extWord, mkWord, dite_true]
        by_cases hxE : x ∈ E.1
        · simp only [hxE, dite_true, iff_true, ne_eq, add_eq_left]
          exact (g ⟨x, hxE⟩).2
        · simp [hxE]
      · exact ⟨fun h => absurd h.1 hxL, fun hxE => absurd (hEL hxE) hxL⟩
    have hmk_inj : Function.Injective mkWord := by
      intro ⟨E1, g1⟩ ⟨E2, g2⟩ hEq
      have hE : E1 = E2 := by
        apply Subtype.ext
        have h1 := hdisagree E1 g1
        have h2 := hdisagree E2 g2
        rw [hEq] at h1
        exact h1.symm.trans h2
      subst hE
      have hg : g1 = g2 := by
        funext x
        have hEL : E1.1 ⊆ L := (Finset.mem_powersetCard.mp E1.2).1
        have hx := congrFun hEq ⟨x.1, hEL x.2⟩
        simp only [mkWord, x.2, dite_true, add_right_inj] at hx
        exact Subtype.ext hx
      rw [hg]
    have hmk_mem : ∀ idx : Idx, p ∈ listOf (mkWord idx) := by
      intro ⟨E, g⟩
      apply hlist_mem (mkWord ⟨E, g⟩) p (hPs_deg p hp)
      have hEcard : E.1.card = r := (Finset.mem_powersetCard.mp E.2).2
      have hcompl : (L.filter fun x => extWord (mkWord ⟨E, g⟩) x = p.eval x).card +
          (L.filter fun x => extWord (mkWord ⟨E, g⟩) x ≠ p.eval x).card = L.card :=
        Finset.card_filter_add_card_filter_not _
      rw [hdisagree E g, hEcard] at hcompl
      have hagree_nat : (L.filter fun x => extWord (mkWord ⟨E, g⟩) x = p.eval x).card =
          L.card - r := by omega
      rw [hagree_nat, Nat.cast_sub hr_le]
      have hr_le_real : (r : ℝ) ≤ δ * (L.card : ℝ) :=
        Nat.floor_le (mul_nonneg hδ0 (Nat.cast_nonneg L.card))
      linarith
    have hsub : Finset.univ.image mkWord ⊆
        Finset.univ.filter fun w : {x // x ∈ L} → F => p ∈ listOf w := by
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨idx, _, rfl⟩
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hmk_mem idx⟩
    have hcard_idx : Fintype.card Idx = L.card.choose r * (Fintype.card F - 1) ^ r := by
      rw [Fintype.card_sigma]
      have hne0 : Fintype.card {y : F // y ≠ 0} = Fintype.card F - 1 := by
        rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
      calc
        ∑ E : {E // E ∈ L.powersetCard r},
              Fintype.card ({x // x ∈ E.1} → {y : F // y ≠ 0})
            = ∑ _E : {E // E ∈ L.powersetCard r}, (Fintype.card F - 1) ^ r := by
              refine Finset.sum_congr rfl fun E _ => ?_
              rw [Fintype.card_fun, Fintype.card_coe, hne0,
                (Finset.mem_powersetCard.mp E.2).2]
        _ = (L.powersetCard r).card * (Fintype.card F - 1) ^ r := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul]
        _ = L.card.choose r * (Fintype.card F - 1) ^ r := by
              rw [Finset.card_powersetCard]
    calc
      L.card.choose r * (Fintype.card F - 1) ^ r
          = (Finset.univ.image mkWord).card := by
            rw [Finset.card_image_of_injective _ hmk_inj, Finset.card_univ, hcard_idx]
      _ ≤ (Finset.univ.filter fun w : {x // x ∈ L} → F => p ∈ listOf w).card :=
            Finset.card_le_card hsub
  have hlower : (Fintype.card F) ^ k * (L.card.choose r * (Fintype.card F - 1) ^ r) ≤
      ∑ w : {x // x ∈ L} → F, (Ps.filter fun p => p ∈ listOf w).card := by
    have hswap : ∑ w : {x // x ∈ L} → F, (Ps.filter fun p => p ∈ listOf w).card =
        ∑ p ∈ Ps, (Finset.univ.filter fun w : {x // x ∈ L} → F => p ∈ listOf w).card := by
      simp only [Finset.card_filter]
      exact Finset.sum_comm
    rw [hswap]
    calc
      (Fintype.card F) ^ k * (L.card.choose r * (Fintype.card F - 1) ^ r)
          = ∑ _p ∈ Ps, (L.card.choose r * (Fintype.card F - 1) ^ r) := by
            rw [Finset.sum_const, hPs_card, smul_eq_mul]
      _ ≤ ∑ p ∈ Ps,
            (Finset.univ.filter fun w : {x // x ∈ L} → F => p ∈ listOf w).card :=
            Finset.sum_le_sum hball
  have hcomb : (Fintype.card F) ^ k * (L.card.choose r * (Fintype.card F - 1) ^ r) ≤
      l * (Fintype.card F) ^ L.card := hlower.trans hupper
  have hq1 : 1 ≤ Fintype.card F := Fintype.card_pos
  have hcombR : (Fintype.card F : ℝ) ^ k * (L.card.choose r : ℝ) *
      ((Fintype.card F : ℝ) - 1) ^ r ≤
      (l : ℝ) * (Fintype.card F : ℝ) ^ L.card := by
    have hcast : (((Fintype.card F) ^ k * (L.card.choose r * (Fintype.card F - 1) ^ r) : ℕ) : ℝ) ≤
        ((l * (Fintype.card F) ^ L.card : ℕ) : ℝ) := by
      exact_mod_cast hcomb
    push_cast [Nat.cast_sub hq1] at hcast
    linarith
  linarith

end ListDecoding

end RsProximity
