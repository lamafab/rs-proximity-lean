import RsProximity.ListDecoding

-- ============================================================================
-- The Crites–Stewart reduction
-- ============================================================================
--
-- Theorem 2: correlated agreement over lines for RS[L, k] implies
-- (δ, l)-list decodability of RS[L, k + 1]. The line construction, the
-- deep-hole bound (Claim 3), the evaluation-count bound (strengthened
-- Claim 4), and Theorem 2 itself are all proved.
--
-- Dependencies: ListDecoding -> CritesStewartReduction.
-- Consumer: ResearchDirection imports this module for the capacity-regime
-- conjectures and their list-decoding barrier.
--
-- Reference: Crites–Stewart (ePrint 2025/2046), Section 4.
--
-- Part of the RsProximity library.

namespace RsProximity

open Polynomial

section CritesStewartReduction

variable {F : Type*} [Field F]

/-- The line point at λ on the Crites–Stewart line:
w_λ(x) = (u(x) − λ)/(x − a) (paper, Section 4, proof of Claim 3).
Meaningful for a ∉ L, so no division by zero occurs. -/
def linePoint (u : F → F) (a l : F) : F → F := fun x => (u x - l) / (x - a)

/-- Claim 3, the per-codeword step: if u is δ-close to RS[L, k+1] via p
and a ∉ L, then the line point at λ = p(a) is δ-close to RS[L, k],
witnessed by the remainder quotient q(X) = (p(X) − p(a))/(X − a): the
agreement set is preserved verbatim and δ is unchanged. -/
theorem rsClose_linePoint [DecidableEq F] (L : Finset F) (k : ℕ) (hk : 0 < k)
    (δ : ℝ) (a : F) (ha : a ∉ L) (u : F → F) (p : Polynomial F)
    (hp : p.natDegree < k + 1)
    (hpδ : ((L.filter fun x => u x = p.eval x).card : ℝ) ≥ (1 - δ) * (L.card : ℝ)) :
    rsClose L k δ (linePoint u a (p.eval a)) := by
  obtain ⟨q, hq⟩ := X_sub_C_dvd_sub_C_eval (p := p) (a := a)
  have hqdeg : q.natDegree < k := by
    rcases eq_or_ne q 0 with hq0 | hq0
    · rw [hq0, natDegree_zero]
      exact hk
    · have hnm : ((X - C a) * q).natDegree = 1 + q.natDegree := by
        rw [natDegree_mul (X_sub_C_ne_zero a) hq0, natDegree_X_sub_C]
      have hle : (p - C (p.eval a)).natDegree ≤ p.natDegree :=
        (natDegree_sub_le p (C (p.eval a))).trans
          (max_le (le_refl _) ((natDegree_C _).le.trans (Nat.zero_le _)))
      have h1 : 1 + q.natDegree ≤ p.natDegree := by
        rw [← hnm, ← hq]
        exact hle
      omega
  refine ⟨q, hqdeg, le_trans hpδ ?_⟩
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro x hx
  rw [Finset.mem_filter] at hx ⊢
  obtain ⟨hxL, hxu⟩ := hx
  have hxa : x - a ≠ 0 := fun h0 => ha ((sub_eq_zero.mp h0) ▸ hxL)
  have hev : p.eval x - p.eval a = (x - a) * q.eval x := by
    have h2 := congrArg (eval x) hq
    simpa only [eval_sub, eval_C, eval_mul, eval_X] using h2
  refine ⟨hxL, ?_⟩
  show (u x - p.eval a) / (x - a) = q.eval x
  rw [hxu, hev]
  exact mul_div_cancel_left₀ (q.eval x) hxa

/-- Distinct λ give distinct line points (on a nonempty domain), so many
distinct p^(j)(a) values yield many distinct close words on the line. -/
theorem linePoint_injective (L : Finset F) (hL : L.Nonempty) (a : F) (ha : a ∉ L)
    (u : F → F) : Function.Injective (linePoint u a) := by
  intro l1 l2 h
  obtain ⟨x0, hx0⟩ := hL
  have hx0a : x0 - a ≠ 0 := fun h0 => ha ((sub_eq_zero.mp h0) ▸ hx0)
  have h2 := congrFun h x0
  simp only [linePoint] at h2
  have h3 : u x0 - l1 = u x0 - l2 := by
    rw [div_eq_iff hx0a, div_mul_cancel₀ _ hx0a] at h2
    exact h2
  exact sub_right_inj.mp h3

/-- The line direction is a deep hole (the paper's step
∆(u(1), RS(Fq, D, k)) ≥ n − k in Claim 3, there c = −1): c·(x − a)⁻¹ with
c ≠ 0 is at distance ≥ |L| − k from RS[L, k], since agreement with p at x
makes x a root of the nonzero polynomial (X − a)·p − c of degree ≤ k. -/
theorem rsClose_smul_inv_sub_bound [DecidableEq F] (L : Finset F) (k : ℕ) (δ : ℝ)
    (a : F) (c : F) (hc : c ≠ 0) (ha : a ∉ L)
    (h : rsClose L k δ (fun x => c * (x - a)⁻¹)) :
    (1 - δ) * (L.card : ℝ) ≤ k := by
  obtain ⟨p, hp, hpδ⟩ := h
  rcases eq_or_ne k 0 with hk0 | hk0
  · subst hk0
    exact absurd hp (Nat.not_lt_zero _)
  set r : Polynomial F := (X - C a) * p - C c with hrdef
  have hra : r.eval a = -c := by
    simp [hrdef]
  have hr0 : r ≠ 0 := by
    intro h0
    rw [h0, eval_zero] at hra
    exact hc (neg_eq_zero.mp hra.symm)
  have hrdeg : r.natDegree ≤ k := by
    have h1 : ((X - C a) * p).natDegree ≤ 1 + p.natDegree := by
      rcases eq_or_ne p 0 with hp0 | hp0
      · rw [hp0, mul_zero, natDegree_zero]
        omega
      · rw [natDegree_mul (X_sub_C_ne_zero a) hp0, natDegree_X_sub_C]
    have h2 : r.natDegree ≤ max ((X - C a) * p).natDegree (C c).natDegree :=
      natDegree_sub_le ((X - C a) * p) (C c)
    have h3 : (C c : Polynomial F).natDegree ≤ 1 + p.natDegree :=
      (natDegree_C _).le.trans (Nat.zero_le _)
    have h4 : r.natDegree ≤ 1 + p.natDegree := h2.trans (max_le h1 h3)
    omega
  have hroots : (L.filter fun x => r.eval x = 0).card ≤ k := by
    refine (Finset.card_le_card ?_).trans
      ((Multiset.toFinset_card_le _).trans ((card_roots' r).trans hrdeg))
    intro x hx
    rw [Finset.mem_filter] at hx
    rw [Multiset.mem_toFinset, mem_roots hr0, IsRoot.def]
    exact hx.2
  have hincl : L.filter (fun x => c * (x - a)⁻¹ = p.eval x) ⊆
      L.filter (fun x => r.eval x = 0) := by
    intro x hx
    rw [Finset.mem_filter] at hx ⊢
    obtain ⟨hxL, hxu⟩ := hx
    have hxa : x - a ≠ 0 := fun h0 => ha ((sub_eq_zero.mp h0) ▸ hxL)
    refine ⟨hxL, ?_⟩
    have hr_eval : r.eval x = (x - a) * p.eval x - c := by
      simp only [hrdef, eval_sub, eval_mul, eval_X, eval_C]
    rw [hr_eval]
    have h2 : (x - a) * p.eval x = c := by
      have h3 : (x - a) * (c * (x - a)⁻¹) = c := by
        rw [← mul_assoc, mul_comm (x - a) c, mul_assoc, mul_inv_cancel₀ hxa, mul_one]
      rw [hxu] at h3
      exact h3
    rw [h2, sub_self]
  calc (1 - δ) * (L.card : ℝ)
      ≤ ((L.filter fun x => c * (x - a)⁻¹ = p.eval x).card : ℝ) := hpδ
    _ ≤ ((L.filter fun x => r.eval x = 0).card : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card hincl)
    _ ≤ k := Nat.cast_le.mpr hroots

/-- Strengthened Claim 4 of Crites–Stewart: among any nonempty finite set `ps`
of polynomials of degree `≤ k`, there exists `a ∈ S` (for any nonempty `S`)
where the evaluation image `{p.eval a | p ∈ ps}` has cardinality at least
`|ps| * |S| / (|S| + (|ps| - 1) * k)`. -/
private lemma exists_eval_image_card_ge [DecidableEq F]
    (S : Finset F) (hS : S.Nonempty) (k : ℕ)
    (ps : Finset (Polynomial F)) (hps : ps.Nonempty)
    (hdeg : ∀ p ∈ ps, p.natDegree ≤ k) :
    ∃ a ∈ S,
      (ps.card : ℝ) * (S.card : ℝ) /
          ((S.card : ℝ) + ((ps.card : ℝ) - 1) * (k : ℝ)) ≤
        ((ps.image fun p => p.eval a).card : ℝ) := by
  let C : F → ℕ := fun a =>
    ∑ p ∈ ps, ∑ q ∈ ps, if p.eval a = q.eval a then 1 else 0
  have hsumC : ∑ a ∈ S, C a ≤ ps.card * (S.card + (ps.card - 1) * k) := by
    have hswap : ∑ a ∈ S, C a =
        ∑ p ∈ ps, ∑ q ∈ ps, (S.filter fun a => p.eval a = q.eval a).card := by
      simp only [C]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.card_filter]
    rw [hswap]
    calc
      ∑ p ∈ ps, ∑ q ∈ ps, (S.filter fun a => p.eval a = q.eval a).card
          ≤ ∑ _p ∈ ps, (S.card + (ps.card - 1) * k) := by
        refine Finset.sum_le_sum fun p hp => ?_
        rw [← Finset.add_sum_erase _ _ hp]
        have hdiag : (S.filter fun a => p.eval a = p.eval a).card = S.card := by
          simp
        rw [hdiag]
        have hoff :
            ∑ q ∈ ps.erase p, (S.filter fun a => p.eval a = q.eval a).card ≤
              (ps.erase p).card * k := by
          calc
            ∑ q ∈ ps.erase p, (S.filter fun a => p.eval a = q.eval a).card
                ≤ ∑ _q ∈ ps.erase p, k := by
              refine Finset.sum_le_sum fun q hq => ?_
              have hqps : q ∈ ps := Finset.mem_of_mem_erase hq
              have hne : p - q ≠ 0 :=
                sub_ne_zero.mpr (Ne.symm (Finset.ne_of_mem_erase hq))
              have hpqdeg : (p - q).natDegree ≤ k :=
                (natDegree_sub_le p q).trans (max_le (hdeg p hp) (hdeg q hqps))
              refine (Finset.card_le_card ?_).trans
                ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans hpqdeg))
              intro a ha
              rw [Finset.mem_filter] at ha
              rw [Multiset.mem_toFinset, mem_roots hne, IsRoot.def, eval_sub]
              exact sub_eq_zero.mpr ha.2
            _ = (ps.erase p).card * k := by simp
        rw [Finset.card_erase_of_mem hp] at hoff
        omega
      _ = ps.card * (S.card + (ps.card - 1) * k) := by simp
  obtain ⟨a, haS, hamin⟩ := Finset.exists_min_image S C hS
  refine ⟨a, haS, ?_⟩
  have hCa_le : S.card * C a ≤ ps.card * (S.card + (ps.card - 1) * k) := by
    have h1 : S.card * C a ≤ ∑ b ∈ S, C b := by
      calc
        S.card * C a = ∑ _b ∈ S, C a := by simp
        _ ≤ ∑ b ∈ S, C b := Finset.sum_le_sum fun b hb => hamin b hb
    exact h1.trans hsumC
  set V : Finset F := ps.image fun p => p.eval a
  let freq : F → ℕ := fun v => (ps.filter fun p => p.eval a = v).card
  have hsum_freq : ∑ v ∈ V, freq v = ps.card := by
    symm
    exact Finset.card_eq_sum_card_fiberwise
      (f := fun p => p.eval a) (s := ps) (t := V)
      (fun p hp => Finset.mem_image_of_mem _ hp)
  have hsum_freq_sq : ∑ v ∈ V, (freq v) ^ 2 = C a := by
    have hstep : ∀ v ∈ V,
        (freq v) ^ 2 =
          ∑ p ∈ ps.filter (fun p => p.eval a = v),
            ∑ q ∈ ps, if p.eval a = q.eval a then 1 else 0 := by
      intro v _
      calc
        (freq v) ^ 2 = (ps.filter fun p => p.eval a = v).card * freq v := by rw [sq]
        _ = ∑ _p ∈ ps.filter (fun p => p.eval a = v), freq v := by
          rw [Finset.sum_const, smul_eq_mul]
        _ = ∑ p ∈ ps.filter (fun p => p.eval a = v),
              ∑ q ∈ ps, if p.eval a = q.eval a then 1 else 0 := by
          refine Finset.sum_congr rfl fun p hp => ?_
          have hpv : p.eval a = v := (Finset.mem_filter.mp hp).2
          rw [show freq v = (ps.filter fun q => q.eval a = v).card from rfl,
            Finset.card_filter]
          refine Finset.sum_congr rfl fun q _ => ?_
          simp only [hpv, eq_comm]
    rw [Finset.sum_congr rfl hstep]
    exact Finset.sum_fiberwise_of_maps_to
      (g := fun p => p.eval a) (s := ps) (t := V)
      (fun p hp => Finset.mem_image_of_mem _ hp)
      (fun p => ∑ q ∈ ps, if p.eval a = q.eval a then 1 else 0)
  have hcs : (ps.card : ℝ) ^ 2 ≤ (V.card : ℝ) * (C a : ℝ) := by
    have hnonneg : (0 : ℝ) ≤ ∑ u ∈ V, ∑ v ∈ V, ((freq u : ℝ) - (freq v : ℝ)) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hexpand : ∑ u ∈ V, ∑ v ∈ V, ((freq u : ℝ) - (freq v : ℝ)) ^ 2 =
        2 * ((V.card : ℝ) * ∑ v ∈ V, (freq v : ℝ) ^ 2 - (∑ v ∈ V, (freq v : ℝ)) ^ 2) := by
      simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
      ring
    have h1 : ∑ v ∈ V, (freq v : ℝ) = (ps.card : ℝ) := by exact_mod_cast hsum_freq
    have h2 : ∑ v ∈ V, (freq v : ℝ) ^ 2 = (C a : ℝ) := by exact_mod_cast hsum_freq_sq
    rw [h1, h2] at hexpand
    linarith
  have hS_pos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hS.card_pos
  have hps_pos : (0 : ℝ) < (ps.card : ℝ) := by exact_mod_cast hps.card_pos
  have hps1 : (1 : ℕ) ≤ ps.card := hps.card_pos
  have hCa_R : (S.card : ℝ) * (C a : ℝ) ≤
      (ps.card : ℝ) * ((S.card : ℝ) + ((ps.card : ℝ) - 1) * (k : ℝ)) := by
    have hcast : ((S.card * C a : ℕ) : ℝ) ≤
        ((ps.card * (S.card + (ps.card - 1) * k) : ℕ) : ℝ) := by
      exact_mod_cast hCa_le
    push_cast [Nat.cast_sub hps1] at hcast
    exact hcast
  have hdenom_pos : (0 : ℝ) < (S.card : ℝ) + ((ps.card : ℝ) - 1) * (k : ℝ) := by
    have h1 : (0 : ℝ) ≤ ((ps.card : ℝ) - 1) * (k : ℝ) := by
      have : (1 : ℝ) ≤ (ps.card : ℝ) := by exact_mod_cast hps1
      exact mul_nonneg (sub_nonneg.mpr this) (Nat.cast_nonneg k)
    linarith
  rw [div_le_iff₀ hdenom_pos]
  have hmul : (ps.card : ℝ) * ((ps.card : ℝ) * (S.card : ℝ)) ≤
      (ps.card : ℝ) * ((V.card : ℝ) * ((S.card : ℝ) + ((ps.card : ℝ) - 1) * (k : ℝ))) := by
    calc
      (ps.card : ℝ) * ((ps.card : ℝ) * (S.card : ℝ))
          = (ps.card : ℝ) ^ 2 * (S.card : ℝ) := by ring
      _ ≤ ((V.card : ℝ) * (C a : ℝ)) * (S.card : ℝ) :=
          mul_le_mul_of_nonneg_right hcs hS_pos.le
      _ = (V.card : ℝ) * ((S.card : ℝ) * (C a : ℝ)) := by ring
      _ ≤ (V.card : ℝ) *
            ((ps.card : ℝ) * ((S.card : ℝ) + ((ps.card : ℝ) - 1) * (k : ℝ))) :=
          mul_le_mul_of_nonneg_left hCa_R (Nat.cast_nonneg V.card)
      _ = (ps.card : ℝ) *
            ((V.card : ℝ) * ((S.card : ℝ) + ((ps.card : ℝ) - 1) * (k : ℝ))) := by ring
  exact le_of_mul_le_mul_left hmul hps_pos

/-- Correlated agreement at `(δ, ε)` implies list decodability at degree
bound `k + 1`, with the displayed list size. For small enough `ε`, this
is at most `2 * ε * |F|`. -/
theorem rsListDecodable_of_lineCorrelatedAgreement [Fintype F] [DecidableEq F]
    (L : Finset F) (k : ℕ) (hk : 0 < k) (δ ε : ℝ)
    (hδ0 : 0 ≤ δ)
    (hδ : δ < ((L.card : ℝ) - k - 1) / L.card)
    (hqn : (L.card : ℝ) < Fintype.card F)
    (hε0 : 0 < ε)
    (hε : ε < ((Fintype.card F : ℝ) - L.card) / (k * Fintype.card F))
    (hgap : lineCorrelatedAgreement L k δ ε) :
    rsListDecodable L (k + 1) δ
      (Nat.ceil (ε * Fintype.card F * ((Fintype.card F : ℝ) - L.card) /
        ((Fintype.card F : ℝ) - L.card - k * ε * Fintype.card F))) := by
  have _ := hε0
  set l : ℕ := Nat.ceil (ε * Fintype.card F * ((Fintype.card F : ℝ) - L.card) /
    ((Fintype.card F : ℝ) - L.card - k * ε * Fintype.card F))
  apply rsListDecodable_of_card_le
  intro u ps hpsP
  by_contra hlt
  have hcard_ge : l + 1 ≤ ps.card := Nat.lt_of_not_ge hlt
  have hps_ne : ps.Nonempty := Finset.card_pos.mp (by omega)
  have hq_pos : (0 : ℝ) < (Fintype.card F : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card F)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hn_pos : (0 : ℝ) < (L.card : ℝ) := by
    by_contra h0
    have hL0 : L.card = 0 := by
      have : (L.card : ℝ) ≤ 0 := le_of_not_gt h0
      exact Nat.eq_zero_of_le_zero (by exact_mod_cast this)
    rw [hL0] at hδ
    simp at hδ
    linarith
  set S : Finset F := Finset.univ \ L
  have hLn_lt : L.card < Fintype.card F := by exact_mod_cast hqn
  have hScard_nat : S.card = Fintype.card F - L.card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hScard : (S.card : ℝ) = (Fintype.card F : ℝ) - (L.card : ℝ) := by
    rw [hScard_nat, Nat.cast_sub hLn_lt.le]
  set A : ℝ := (Fintype.card F : ℝ) - (L.card : ℝ)
  set s : ℝ := ε * (Fintype.card F : ℝ)
  set B : ℝ := A - (k : ℝ) * s
  have hA_pos : 0 < A := by linarith
  have hB_pos : 0 < B := by
    have hkq_pos : (0 : ℝ) < (k : ℝ) * (Fintype.card F : ℝ) := mul_pos hk_pos hq_pos
    have h1 : ε * ((k : ℝ) * (Fintype.card F : ℝ)) < A := (lt_div_iff₀ hkq_pos).mp hε
    have h2 : (k : ℝ) * s = ε * ((k : ℝ) * (Fintype.card F : ℝ)) := by simp only [s]; ring
    linarith
  have hdeg : ∀ p ∈ ps, p.natDegree ≤ k := fun p hp =>
    Nat.lt_succ_iff.mp (hpsP p hp).1
  obtain ⟨a, haS, hE_bound⟩ := exists_eval_image_card_ge S hS_ne k ps hps_ne hdeg
  have haL : a ∉ L := (Finset.mem_sdiff.mp haS).2
  have hl_ge : s * A / B ≤ (l : ℝ) := by
    have hrew : ε * (Fintype.card F : ℝ) * ((Fintype.card F : ℝ) - (L.card : ℝ)) /
        ((Fintype.card F : ℝ) - (L.card : ℝ) - (k : ℝ) * ε * (Fintype.card F : ℝ)) =
        s * A / B := by
      simp only [A, s, B]
      ring
    rw [← hrew]
    exact Nat.le_ceil _
  have hN1_ge : s * A / B ≤ (ps.card : ℝ) - 1 := by
    have hcard_R : (l : ℝ) + 1 ≤ (ps.card : ℝ) := by exact_mod_cast hcard_ge
    linarith
  have hs_lt_E : s < ((ps.image fun p => p.eval a).card : ℝ) := by
    have hdenom_pos : 0 < A + ((ps.card : ℝ) - 1) * (k : ℝ) := by
      have h1 : (1 : ℝ) ≤ (ps.card : ℝ) := by exact_mod_cast hps_ne.card_pos
      have h2 : 0 ≤ ((ps.card : ℝ) - 1) * (k : ℝ) :=
        mul_nonneg (sub_nonneg.mpr h1) hk_pos.le
      linarith
    have hstrict : s < (ps.card : ℝ) * A / (A + ((ps.card : ℝ) - 1) * (k : ℝ)) := by
      rw [lt_div_iff₀ hdenom_pos]
      have hmulB : s * A ≤ ((ps.card : ℝ) - 1) * B := by
        have := mul_le_mul_of_nonneg_right hN1_ge hB_pos.le
        rwa [div_mul_cancel₀ _ hB_pos.ne'] at this
      have : ((ps.card : ℝ) - 1) * B =
          ((ps.card : ℝ) - 1) * A - ((ps.card : ℝ) - 1) * (k : ℝ) * s := by
        simp only [B]; ring
      nlinarith
    rw [hScard] at hE_bound
    exact lt_of_lt_of_le hstrict hE_bound
  let u0 : F → F := fun x => u x / (x - a)
  let u1 : F → F := fun x => -(x - a)⁻¹
  have hline_eq : ∀ z : F, lineWord u0 u1 z = linePoint u a z := by
    intro z
    funext x
    simp only [lineWord, linePoint, u0, u1, div_eq_mul_inv]
    ring
  have hsub_ch : ps.image (fun p => p.eval a) ⊆ closeLineChallenges L k δ u0 u1 := by
    intro z hz
    classical
    rcases Finset.mem_image.mp hz with ⟨p, hp, rfl⟩
    rw [closeLineChallenges, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [hline_eq]
    exact rsClose_linePoint L k hk δ a haL u p (hpsP p hp).1 (hpsP p hp).2
  have hch_gt : ε * (Fintype.card F : ℝ) <
      ((closeLineChallenges L k δ u0 u1).card : ℝ) := by
    have hle : ((ps.image fun p => p.eval a).card : ℝ) ≤
        ((closeLineChallenges L k δ u0 u1).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub_ch
    exact lt_of_lt_of_le hs_lt_E hle
  have hca : pairCorrelatedAgreement L k δ u0 u1 :=
    (lineCorrelatedAgreement_iff_count L k δ ε).mp hgap u0 u1 hch_gt
  rcases hca with ⟨D', _v0, v1, hD'L, _hv0deg, hv1deg, hD'card, hagree⟩
  have hu1_close : rsClose L k δ (fun x => (-1 : F) * (x - a)⁻¹) := by
    refine ⟨v1, hv1deg, ?_⟩
    have hD'sub : D' ⊆ L.filter fun x => (-1 : F) * (x - a)⁻¹ = v1.eval x := by
      intro x hx
      rw [Finset.mem_filter]
      refine ⟨hD'L hx, ?_⟩
      simpa [u1] using (hagree x hx).2
    exact le_trans hD'card (Nat.cast_le.mpr (Finset.card_le_card hD'sub))
  have hdeep : (1 - δ) * (L.card : ℝ) ≤ (k : ℝ) :=
    rsClose_smul_inv_sub_bound L k δ a (-1) (neg_ne_zero.mpr one_ne_zero) haL hu1_close
  have hδmul : δ * (L.card : ℝ) < (L.card : ℝ) - (k : ℝ) - 1 :=
    (lt_div_iff₀ hn_pos).mp hδ
  linarith

end CritesStewartReduction

end RsProximity
