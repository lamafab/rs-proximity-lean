import RsProximity.ListDecoding
import RsProximity.BCIKS.PolishchukSpielman

-- ============================================================================
-- Correlated agreement over lines up to the unique decoding radius (BCIKS Thm 4.1)
-- ============================================================================
--
-- Proves Ben-Sasson et al. (ePrint 2020/654), Theorem 4.1: for any proximity
-- parameter `δ ≤ (1 - k / |L|) / 2`, affine lines satisfy `(δ, |L| / |F|)`-
-- correlated agreement over `RS[L, k]`.
--
-- Proof architecture:
-- 1. Homogeneous Cramer's rule over `F[Z]` (`exists_poly_kernel_deg_le`):
--    any polynomial matrix whose full-size minors vanish has a nonzero
--    polynomial kernel vector with coordinate degrees bounded by the sum
--    of the other columns' degree bounds.
-- 2. Berlekamp–Welch existence and uniqueness lemmas (BCIKS Lemma 4.2).
-- 3. Bivariate Berlekamp–Welch system over `F[Z]` combined with
--    `polishchuk_spielman` (`BCIKS/PolishchukSpielman.lean`).
--
-- Dependencies: ListDecoding, BCIKS.PolishchukSpielman -> BCIKS.UniqueDecodingCA.
-- Consumer: BCIKS.GuruswamiSudan (for `exists_poly_kernel_deg_le`) and root RsProximity.
--
-- Part of the RsProximity library.

namespace RsProximity

open Polynomial

section PolyCramer

variable {F : Type*} [Field F]

/-- Degree bound for the determinant of a square polynomial matrix whose
columns have degree bounds `colDeg`. -/
lemma natDegree_det_le_sum_colDeg {r : ℕ}
    (S : Matrix (Fin r) (Fin r) (Polynomial F))
    (colDeg : Fin r → ℕ)
    (hdeg : ∀ i j, (S i j).natDegree ≤ colDeg j) :
    S.det.natDegree ≤ ∑ j : Fin r, colDeg j := by
  classical
  rw [Matrix.det_apply]
  refine (natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun σ _ => ?_⟩
  have hsmul : (Equiv.Perm.sign σ • ∏ i : Fin r, S (σ i) i).natDegree ≤
      (∏ i : Fin r, S (σ i) i).natDegree := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1
    · rw [h1, one_smul]
    · rw [h1, Units.neg_smul, one_smul, natDegree_neg]
  exact hsmul.trans ((natDegree_prod_le _ _).trans (Finset.sum_le_sum fun j _ => hdeg (σ j) j))

/-- Homogeneous Cramer's rule over `F[Z]`: if every `m × m` minor of an `n × m`
polynomial matrix `M` vanishes, then `M` has a nonzero polynomial kernel vector
`v : Fin m → F[Z]` whose `j`-th coordinate has degree at most the sum of the
column degree bounds of all columns other than `j`. -/
theorem exists_poly_kernel_deg_le {n m : ℕ} (hm : 0 < m)
    (M : Matrix (Fin n) (Fin m) (Polynomial F))
    (colDeg : Fin m → ℕ)
    (hdeg : ∀ i j, (M i j).natDegree ≤ colDeg j)
    (hminor : ∀ rows : Fin m → Fin n, (M.submatrix rows id).det = 0) :
    ∃ v : Fin m → Polynomial F, v ≠ 0 ∧ M.mulVec v = 0 ∧
      ∀ j : Fin m, (v j).natDegree ≤ (∑ l : Fin m, colDeg l) - colDeg j := by
  classical
  -- Maximal size `r` of a nonzero square minor of `M`.
  let S_rk : Finset ℕ := (Finset.range m).filter fun r =>
    ∃ (rows : Fin r → Fin n) (cols : Fin r → Fin m),
      (M.submatrix rows cols).det ≠ 0
  have h0_mem : 0 ∈ S_rk := by
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨hm, Fin.elim0, Fin.elim0, ?_⟩
    simp
  let r := S_rk.max' ⟨0, h0_mem⟩
  have hr_mem : r ∈ S_rk := Finset.max'_mem S_rk ⟨0, h0_mem⟩
  rw [Finset.mem_filter, Finset.mem_range] at hr_mem
  rcases hr_mem with ⟨hr_lt, rows, cols, hdet_ne⟩
  -- Any `(r + 1) × (r + 1)` minor of `M` vanishes.
  have hmax : ∀ (rows' : Fin (r + 1) → Fin n) (cols' : Fin (r + 1) → Fin m),
      (M.submatrix rows' cols').det = 0 := by
    intro rows' cols'
    by_contra hne
    by_cases hlt : r + 1 < m
    · have hmem : r + 1 ∈ S_rk := by
        rw [Finset.mem_filter, Finset.mem_range]
        exact ⟨hlt, rows', cols', hne⟩
      have hle : r + 1 ≤ r := Finset.le_max' S_rk (r + 1) hmem
      omega
    · have hreq : r + 1 = m := by omega
      by_cases hinj : Function.Injective cols'
      · let e_eq : Fin (r + 1) ≃ Fin m := finCongr hreq
        let f : Fin m → Fin m := cols' ∘ e_eq.symm
        have hf_inj : Function.Injective f := hinj.comp e_eq.symm.injective
        let σ : Equiv.Perm (Fin m) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
        have hreidx : (M.submatrix rows' cols').det =
            ((M.submatrix (rows' ∘ e_eq.symm) id).submatrix id σ).det := by
          rw [← Matrix.det_reindex_self e_eq]
          congr 1
        rw [hreidx, Matrix.det_permute', hminor (rows' ∘ e_eq.symm), mul_zero] at hne
        exact hne rfl
      · unfold Function.Injective at hinj
        push Not at hinj
        rcases hinj with ⟨c1, c2, hceq, hcne⟩
        have hcol_eq : ∀ a, (M.submatrix rows' cols') a c1 = (M.submatrix rows' cols') a c2 :=
          fun a => by simp [hceq]
        exact hne (Matrix.det_zero_of_column_eq hcne hcol_eq)
  -- `cols` is injective (duplicate columns would force `det = 0`).
  have hcols_inj : Function.Injective cols := by
    intro a b hab
    by_contra hne
    exact hdet_ne (Matrix.det_zero_of_column_eq hne fun i => by simp [hab])
  -- Pick a column `j₀ ∉ range cols`.
  have hex_j0 : ∃ j0 : Fin m, ∀ a : Fin r, cols a ≠ j0 := by
    by_contra hall
    push Not at hall
    have hsurj : Function.Surjective cols := hall
    have hcard : Fintype.card (Fin m) ≤ Fintype.card (Fin r) :=
      Fintype.card_le_of_surjective cols hsurj
    simp at hcard
    omega
  obtain ⟨j0, hj0⟩ := hex_j0
  let cols' : Fin (r + 1) → Fin m := Fin.snoc cols j0
  have hcols'_inj : Function.Injective cols' := by
    intro k1 k2
    refine Fin.lastCases ?_ (fun a1 => ?_) k1
    · refine Fin.lastCases (fun _ => rfl) (fun a2 hEq => ?_) k2
      simp only [cols', Fin.snoc_last, Fin.snoc_castSucc] at hEq
      exact absurd hEq.symm (hj0 a2)
    · refine Fin.lastCases (fun hEq => ?_) (fun a2 hEq => ?_) k2
      · simp only [cols', Fin.snoc_last, Fin.snoc_castSucc] at hEq
        exact absurd hEq (hj0 a1)
      · simp only [cols', Fin.snoc_castSucc] at hEq
        exact congrArg Fin.castSucc (hcols_inj hEq)
  -- Cofactor minor `Msub k` obtained by dropping column `k` from `cols'`.
  let Msub : Fin (r + 1) → Matrix (Fin r) (Fin r) (Polynomial F) := fun k =>
    M.submatrix rows (cols' ∘ k.succAbove)
  let coef : Fin (r + 1) → Polynomial F := fun k =>
    (-1 : Polynomial F) ^ (r + (k : ℕ)) * (Msub k).det
  let v : Fin m → Polynomial F := fun j =>
    if h : ∃ k : Fin (r + 1), cols' k = j then coef h.choose else 0
  have hv_apply : ∀ k : Fin (r + 1), v (cols' k) = coef k := by
    intro k
    have hex : ∃ k', cols' k' = cols' k := ⟨k, rfl⟩
    have hch : hex.choose = k := hcols'_inj hex.choose_spec
    simp only [v, dif_pos hex, hch]
  -- Nonzero at `j0 = cols' (Fin.last r)`.
  have hv_ne : v ≠ 0 := by
    intro hv0
    have hj0_val : v j0 = coef (Fin.last r) := by
      have : cols' (Fin.last r) = j0 := by simp [cols']
      rw [← this, hv_apply]
    have hMsub_last : Msub (Fin.last r) = M.submatrix rows cols := by
      ext a b
      simp [Msub, cols', Fin.succAbove_last]
    have hsign : (-1 : Polynomial F) ^ (r + (Fin.last r : ℕ)) = 1 := by
      simp [← two_mul, pow_mul]
    rw [hv0, Pi.zero_apply] at hj0_val
    simp only [coef, hMsub_last, hsign, one_mul] at hj0_val
    exact hdet_ne hj0_val.symm
  -- Kernel condition `M.mulVec v = 0` via Laplace expansion of the bordered `(r + 1) × (r + 1)` minor.
  have hv_ker : M.mulVec v = 0 := by
    ext i
    rw [Pi.zero_apply, Matrix.mulVec, dotProduct]
    have hsum_eq : ∑ j : Fin m, M i j * v j =
        ∑ k : Fin (r + 1), M i (cols' k) * coef k := by
      have hsub_supp : ∀ j : Fin m, j ∉ Finset.univ.image cols' → M i j * v j = 0 := by
        intro j hj
        have hnot : ¬ ∃ k : Fin (r + 1), cols' k = j := by
          rintro ⟨k, rfl⟩
          exact hj (Finset.mem_image_of_mem _ (Finset.mem_univ k))
        simp [v, dif_neg hnot]
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image cols'))
        (fun j _ hj => hsub_supp j hj)]
      rw [Finset.sum_image (fun k1 _ k2 _ h => hcols'_inj h)]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hv_apply]
    rw [hsum_eq]
    let rows' : Fin (r + 1) → Fin n := Fin.snoc rows i
    let N : Matrix (Fin (r + 1)) (Fin (r + 1)) (Polynomial F) := M.submatrix rows' cols'
    have hNdet : N.det = 0 := hmax rows' cols'
    rw [Matrix.det_succ_row N (Fin.last r)] at hNdet
    have hN_eq : ∑ k : Fin (r + 1),
        (-1 : Polynomial F) ^ ((Fin.last r : ℕ) + (k : ℕ)) * N (Fin.last r) k *
          (N.submatrix (Fin.last r).succAbove k.succAbove).det =
        ∑ k : Fin (r + 1), M i (cols' k) * coef k := by
      refine Finset.sum_congr rfl fun k _ => ?_
      have hNentry : N (Fin.last r) k = M i (cols' k) := by
        simp [N, rows', Fin.snoc_last]
      have hNsub : N.submatrix (Fin.last r).succAbove k.succAbove = Msub k := by
        ext a b
        simp [N, Msub, rows', Fin.succAbove_last]
      rw [hNentry, hNsub]
      simp only [coef, Fin.val_last]
      ring
    rw [← hN_eq, hNdet]
  -- Degree bound for every coordinate `j : Fin m`.
  have hv_deg : ∀ j : Fin m, (v j).natDegree ≤ (∑ l : Fin m, colDeg l) - colDeg j := by
    intro j
    by_cases h : ∃ k : Fin (r + 1), cols' k = j
    · rcases h with ⟨k, rfl⟩
      rw [hv_apply]
      have hsign_deg : (coef k).natDegree ≤ (Msub k).det.natDegree := by
        simp only [coef]
        rcases Nat.even_or_odd (r + (k : ℕ)) with he | ho
        · rw [he.neg_one_pow, one_mul]
        · rw [ho.neg_one_pow, neg_one_mul, natDegree_neg]
      have hdet_deg : (Msub k).det.natDegree ≤ ∑ a : Fin r, colDeg (cols' (k.succAbove a)) :=
        natDegree_det_le_sum_colDeg (Msub k) (fun a => colDeg (cols' (k.succAbove a)))
          (fun a b => hdeg (rows a) (cols' (k.succAbove b)))
      have hinj_sub : Function.Injective (fun a : Fin r => cols' (k.succAbove a)) :=
        hcols'_inj.comp (Fin.succAbove_right_injective)
      have hsub_erase : Finset.univ.image (fun a : Fin r => cols' (k.succAbove a)) ⊆
          Finset.univ.erase (cols' k) := by
        intro l hl
        rcases Finset.mem_image.mp hl with ⟨a, _, rfl⟩
        rw [Finset.mem_erase]
        refine ⟨fun hEq => Fin.succAbove_ne k a (hcols'_inj hEq), Finset.mem_univ _⟩
      have hsum_le : ∑ a : Fin r, colDeg (cols' (k.succAbove a)) ≤
          ∑ l ∈ Finset.univ.erase (cols' k), colDeg l := by
        rw [← Finset.sum_image (fun a1 _ a2 _ h => hinj_sub h)]
        exact Finset.sum_le_sum_of_subset hsub_erase
      have herase : (∑ l ∈ Finset.univ.erase (cols' k), colDeg l) + colDeg (cols' k) =
          ∑ l : Fin m, colDeg l :=
        Finset.sum_erase_add Finset.univ colDeg (Finset.mem_univ (cols' k))
      omega
    · simp [v, dif_neg h]
  exact ⟨v, hv_ne, hv_ker, hv_deg⟩

end PolyCramer

section BerlekampWelch

variable {F : Type*} [Field F]

/-- Berlekamp–Welch existence (BCIKS Lemma 4.2, Item 1): if `w` agrees with a
polynomial `P` of degree `≤ d` on all but at most `e` points of `L`, then there
exist polynomials `A, B` with `A ≠ 0`, `deg A ≤ e`, `deg B ≤ d + e`, and
`A(x) * w(x) = B(x)` for all `x ∈ L`. -/
lemma berlekamp_welch_exists [DecidableEq F]
    (L : Finset F) (d e : ℕ) (w : F → F) (P : Polynomial F)
    (hPdeg : P.natDegree ≤ d)
    (hE : (L.filter fun x => w x ≠ P.eval x).card ≤ e) :
    ∃ (A B : Polynomial F), A ≠ 0 ∧ A.natDegree ≤ e ∧ B.natDegree ≤ d + e ∧
      ∀ x ∈ L, A.eval x * w x = B.eval x := by
  set E := L.filter fun x => w x ≠ P.eval x
  let A : Polynomial F := ∏ x ∈ E, (X - C x)
  let B : Polynomial F := A * P
  have hA_monic : A.Monic := Polynomial.monic_prod_of_monic E _ fun x _ => monic_X_sub_C x
  have hA_ne : A ≠ 0 := hA_monic.ne_zero
  have hA_deg : A.natDegree ≤ e := by
    rw [natDegree_prod_of_monic _ _ (fun x _ => monic_X_sub_C x)]
    simpa using hE
  have hB_deg : B.natDegree ≤ d + e := by
    have h1 := natDegree_mul_le (p := A) (q := P)
    dsimp only [B]
    omega
  refine ⟨A, B, hA_ne, hA_deg, hB_deg, ?_⟩
  intro x hxL
  by_cases hwx : w x = P.eval x
  · simp [B, eval_mul, hwx]
  · have hxE : x ∈ E := Finset.mem_filter.mpr ⟨hxL, hwx⟩
    have hAx : A.eval x = 0 := by
      simp only [A, eval_prod, eval_sub, eval_X, eval_C]
      exact Finset.prod_eq_zero hxE (sub_self x)
    simp [B, eval_mul, hAx]

/-- Berlekamp–Welch uniqueness/divisibility (BCIKS Lemma 4.2, Item 2): if `w`
agrees with `P` (degree `≤ d`) on strictly more than `d + e` points of `L`,
then any solution `(A, B)` with `deg A ≤ e`, `deg B ≤ d + e`, and
`A(x) * w(x) = B(x)` on `L` satisfies `B = P * A`. -/
lemma berlekamp_welch_eq_mul [DecidableEq F]
    (L : Finset F) (d e : ℕ) (w : F → F) (P : Polynomial F)
    (hPdeg : P.natDegree ≤ d)
    (hagree : d + e < (L.filter fun x => w x = P.eval x).card)
    (A B : Polynomial F) (hAdeg : A.natDegree ≤ e) (hBdeg : B.natDegree ≤ d + e)
    (hsys : ∀ x ∈ L, A.eval x * w x = B.eval x) :
    B = P * A := by
  set R : Polynomial F := B - P * A
  have hRdeg : R.natDegree ≤ d + e := by
    have h1 := natDegree_sub_le B (P * A)
    have h2 := natDegree_mul_le (p := P) (q := A)
    dsimp only [R]
    omega
  suffices hR0 : R = 0 by exact sub_eq_zero.mp hR0
  by_contra hRne
  have hroots : (L.filter fun x => w x = P.eval x).card ≤ R.natDegree := by
    refine (Finset.card_le_card ?_).trans
      ((Multiset.toFinset_card_le _).trans (card_roots' R))
    intro x hx
    rw [Finset.mem_filter] at hx
    rw [Multiset.mem_toFinset, mem_roots hRne, IsRoot.def]
    simp only [R, eval_sub, eval_mul]
    rw [← hsys x hx.1, hx.2]
    ring
  omega

end BerlekampWelch

section UniqueDecodingCA

variable {F : Type*} [Field F]

/-- Correlated agreement over lines up to the unique decoding radius
(Ben-Sasson et al., ePrint 2020/654, Theorem 4.1):
for any `δ ≤ (1 - k / |L|) / 2`, affine lines over `RS[L, k]` satisfy
`(δ, |L| / |F|)`-correlated agreement. -/
theorem lineCorrelatedAgreement_upTo_uniqueDecodingRadius [Fintype F] [DecidableEq F]
    (L : Finset F) (k : ℕ) (δ : ℝ)
    (hδ : δ ≤ (1 - (k : ℝ) / L.card) / 2) :
    lineCorrelatedAgreement L k δ ((L.card : ℝ) / Fintype.card F) := by
  classical
  rw [lineCorrelatedAgreement_iff_count]
  intro u0 u1 hcount
  have hq_pos : (0 : ℝ) < (Fintype.card F : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card F)
  have hS_gt : L.card < (closeLineChallenges L k δ u0 u1).card := by
    have h1 : (L.card : ℝ) < ((closeLineChallenges L k δ u0 u1).card : ℝ) := by
      have hmul : ((L.card : ℝ) / (Fintype.card F : ℝ)) * (Fintype.card F : ℝ) = (L.card : ℝ) :=
        div_mul_cancel₀ _ hq_pos.ne'
      linarith
    exact_mod_cast h1
  set S : Finset F := closeLineChallenges L k δ u0 u1
  -- Handle degenerate cases `k = 0`, `L = ∅`, and `δ < 0`.
  by_cases hk0 : k = 0
  · subst hk0
    have hS0 : S = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro z hz
      simp only [S, closeLineChallenges, Finset.mem_filter] at hz
      rcases hz.2 with ⟨p, hp, _⟩
      exact Nat.not_lt_zero _ hp
    rw [hS0, Finset.card_empty] at hS_gt
    exact absurd hS_gt (Nat.not_lt_zero _)
  have hk_pos : 0 < k := Nat.pos_of_ne_zero hk0
  by_cases hL0 : L.card = 0
  · refine ⟨∅, 0, 0, Finset.empty_subset L, by simpa using hk_pos, by simpa using hk_pos, ?_, ?_⟩
    · simp [hL0]
    · intro x hx; exact absurd hx (Finset.notMem_empty x)
  have hL_pos : 0 < L.card := Nat.pos_of_ne_zero hL0
  by_cases hδ_neg : δ < 0
  · have hS0 : S = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro z hz
      simp only [S, closeLineChallenges, Finset.mem_filter] at hz
      rcases hz.2 with ⟨p, _, hpδ⟩
      have hle : ((L.filter fun x => lineWord u0 u1 z x = p.eval x).card : ℝ) ≤ (L.card : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))
      have hL_posR : (0 : ℝ) < (L.card : ℝ) := by exact_mod_cast hL_pos
      nlinarith
    rw [hS0, Finset.card_empty] at hS_gt
    exact absurd hS_gt (Nat.not_lt_zero _)
  have hδ0 : 0 ≤ δ := le_of_not_gt hδ_neg
  -- Genuine case: `0 < k`, `0 < n`, `0 ≤ δ ≤ (1 - k / n) / 2`, `n < |S|`.
  set n : ℕ := L.card
  set d : ℕ := k - 1
  set e : ℕ := ⌊δ * (n : ℝ)⌋₊
  have he_le_real : (e : ℝ) ≤ δ * (n : ℝ) :=
    Nat.floor_le (mul_nonneg hδ0 (Nat.cast_nonneg n))
  have hbound_nat : d + 2 * e + 1 ≤ n := by
    have hn_posR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hL_pos
    have h1 : 2 * δ * (n : ℝ) ≤ (n : ℝ) - (k : ℝ) := by
      have h2 := mul_le_mul_of_nonneg_right hδ hn_posR.le
      have h3 : (1 - (k : ℝ) / (n : ℝ)) / 2 * (n : ℝ) = ((n : ℝ) - (k : ℝ)) / 2 := by
        field_simp [hn_posR.ne']
      linarith
    have h2 : (k : ℝ) + 2 * (e : ℝ) ≤ (n : ℝ) := by linarith
    have h3 : k + 2 * e ≤ n := by exact_mod_cast h2
    omega
  -- Build the `n × m` Berlekamp–Welch polynomial matrix `M` over `F[Z]`.
  set m : ℕ := (e + 1) + (d + e + 1)
  have hm_pos : 0 < m := by omega
  let eL : Fin n ≃ L := L.equivFin.symm
  let M : Matrix (Fin n) (Fin m) (Polynomial F) := Matrix.of fun i j =>
    j.addCases
      (fun a => (C (u0 (eL i).1) + C (u1 (eL i).1) * X) * C ((eL i).1 ^ (a : ℕ)))
      (fun b => -C ((eL i).1 ^ (b : ℕ)))
  let colDeg : Fin m → ℕ := fun j => j.addCases (fun _ => 1) (fun _ => 0)
  have hM_deg : ∀ i j, (M i j).natDegree ≤ colDeg j := by
    intro i j
    induction j using Fin.addCases with
    | left a =>
      simp only [M, Matrix.of_apply, colDeg, Fin.addCases_left]
      have h1 := natDegree_mul_le (p := C (u0 (eL i).1) + C (u1 (eL i).1) * X)
        (q := C ((eL i).1 ^ (a : ℕ)))
      have h2 := natDegree_add_le (C (u0 (eL i).1)) (C (u1 (eL i).1) * X)
      have h3 := natDegree_C_mul_le (u1 (eL i).1) (X : Polynomial F)
      rw [natDegree_C] at h1
      rw [natDegree_C] at h2
      rw [natDegree_X] at h3
      omega
    | right b =>
      simp only [M, Matrix.of_apply, colDeg, Fin.addCases_right, natDegree_neg, natDegree_C]
      exact le_rfl
  have hsum_colDeg : ∑ l : Fin m, colDeg l = e + 1 := by
    simp only [m, colDeg]
    rw [Fin.sum_univ_add]
    simp
  -- Every `m × m` minor of `M` vanishes in `F[Z]`.
  have hminor : ∀ rows : Fin m → Fin n, (M.submatrix rows id).det = 0 := by
    intro rows
    set R : Polynomial F := (M.submatrix rows id).det
    have hR_deg : R.natDegree ≤ e + 1 := by
      have h := natDegree_det_le_sum_colDeg (M.submatrix rows id) colDeg
        (fun i j => hM_deg (rows i) j)
      rwa [hsum_colDeg] at h
    suffices hR_roots : ∀ z ∈ S, R.eval z = 0 by
      by_contra hRne
      have hcard : S.card ≤ R.natDegree := by
        refine (Finset.card_le_card ?_).trans
          ((Multiset.toFinset_card_le _).trans (card_roots' R))
        intro z hz
        rw [Multiset.mem_toFinset, mem_roots hRne, IsRoot.def]
        exact hR_roots z hz
      omega
    intro z hz
    simp only [S, closeLineChallenges, Finset.mem_filter] at hz
    rcases hz.2 with ⟨Pz, hPz_deg, hPz_agree⟩
    have hPz_deg_d : Pz.natDegree ≤ d := by omega
    have hE_le : (L.filter fun x => lineWord u0 u1 z x ≠ Pz.eval x).card ≤ e := by
      have hcompl : (L.filter fun x => lineWord u0 u1 z x = Pz.eval x).card +
          (L.filter fun x => lineWord u0 u1 z x ≠ Pz.eval x).card = n :=
        Finset.card_filter_add_card_filter_not _
      have hge_real : (1 - δ) * (n : ℝ) ≤
          ((L.filter fun x => lineWord u0 u1 z x = Pz.eval x).card : ℝ) := hPz_agree
      have hcomplR : ((L.filter fun x => lineWord u0 u1 z x = Pz.eval x).card : ℝ) +
          ((L.filter fun x => lineWord u0 u1 z x ≠ Pz.eval x).card : ℝ) = (n : ℝ) := by
        exact_mod_cast hcompl
      have hdis_le_real : ((L.filter fun x => lineWord u0 u1 z x ≠ Pz.eval x).card : ℝ) ≤
          δ * (n : ℝ) := by linarith
      exact Nat.le_floor hdis_le_real
    obtain ⟨Az, Bz, hAz_ne, hAz_deg, hBz_deg, hABz⟩ :=
      berlekamp_welch_exists L d e (lineWord u0 u1 z) Pz hPz_deg_d hE_le
    -- Convert `(Az, Bz)` into a nonzero kernel vector of `M.map (evalRingHom z)`.
    let wz : Fin m → F := fun j =>
      j.addCases (fun a => Az.coeff (a : ℕ)) (fun b => Bz.coeff (b : ℕ))
    have hwz_ne : wz ≠ 0 := by
      intro hw0
      apply hAz_ne
      ext a
      by_cases ha : a < e + 1
      · have h := congrFun hw0 (Fin.castAdd (d + e + 1) ⟨a, ha⟩)
        dsimp only [wz] at h
        rw [Fin.addCases_left] at h
        exact h
      · exact coeff_eq_zero_of_natDegree_lt (by omega)
    have hMz_mul : ((M.map (evalRingHom z)).submatrix rows id).mulVec wz = 0 := by
      ext ridx
      rw [Pi.zero_apply, Matrix.mulVec, dotProduct]
      set x : F := (eL (rows ridx)).1
      have hxL : x ∈ L := (eL (rows ridx)).2
      simp only [Matrix.submatrix_apply, Matrix.map_apply, id_eq, m]
      rw [Fin.sum_univ_add]
      have hleft : ∑ a : Fin (e + 1),
          (evalRingHom z) (M (rows ridx) (a.castAdd (d + e + 1))) *
            wz (a.castAdd (d + e + 1)) =
          Az.eval x * lineWord u0 u1 z x := by
        have hsum_Az : Az.eval x = ∑ a : Fin (e + 1), Az.coeff (a : ℕ) * x ^ (a : ℕ) := by
          rw [eval_eq_sum_range' (Nat.lt_succ_of_le hAz_deg), ← Fin.sum_univ_eq_sum_range]
        rw [hsum_Az, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [M, Matrix.of_apply, wz, Fin.addCases_left, map_mul, map_add,
          coe_evalRingHom, eval_C, eval_X, lineWord, x]
        ring
      have hright : ∑ b : Fin (d + e + 1),
          (evalRingHom z) (M (rows ridx) (b.natAdd (e + 1))) *
            wz (b.natAdd (e + 1)) =
          -Bz.eval x := by
        have hsum_Bz : Bz.eval x = ∑ b : Fin (d + e + 1), Bz.coeff (b : ℕ) * x ^ (b : ℕ) := by
          rw [eval_eq_sum_range' (Nat.lt_succ_of_le hBz_deg), ← Fin.sum_univ_eq_sum_range]
        rw [hsum_Bz, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun b _ => ?_
        simp only [M, Matrix.of_apply, wz, Fin.addCases_right, map_neg,
          coe_evalRingHom, eval_C, x]
        ring
      rw [hleft, hright, hABz x hxL, add_neg_cancel]
    have hdet_eval : R.eval z = ((M.map (evalRingHom z)).submatrix rows id).det := by
      have hmap : ((M.submatrix rows id).map (evalRingHom z)).det =
          (evalRingHom z) (M.submatrix rows id).det :=
        (RingHom.map_det (evalRingHom z) (M.submatrix rows id)).symm
      change (evalRingHom z) (M.submatrix rows id).det = _
      rw [← hmap]
      rfl
    rw [hdet_eval]
    exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨wz, hwz_ne, hMz_mul⟩
  -- Apply homogeneous Cramer's rule to obtain a nonzero polynomial kernel vector `v`.
  obtain ⟨v, hv_ne, hv_ker, hv_deg⟩ := exists_poly_kernel_deg_le hm_pos M colDeg hM_deg hminor
  -- Assemble bivariate polynomials `A, B ∈ F[Z][X]`.
  let A : Polynomial (Polynomial F) :=
    ∑ a : Fin (e + 1), C (v (a.castAdd (d + e + 1))) * X ^ (a : ℕ)
  let B : Polynomial (Polynomial F) :=
    ∑ b : Fin (d + e + 1), C (v (b.natAdd (e + 1))) * X ^ (b : ℕ)
  have hA_coeff : ∀ i : ℕ, A.coeff i =
      if hi : i < e + 1 then v (Fin.castAdd (d + e + 1) ⟨i, hi⟩) else 0 := by
    intro i
    simp only [A, finset_sum_coeff, coeff_C_mul_X_pow]
    by_cases hi : i < e + 1
    · rw [dif_pos hi, Finset.sum_eq_single ⟨i, hi⟩]
      · simp
      · intro a _ hne
        have : i ≠ (a : ℕ) := fun h => hne (Fin.ext h.symm)
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [dif_neg hi]
      refine Finset.sum_eq_zero fun a _ => ?_
      have : i ≠ (a : ℕ) := by omega
      simp [this]
  have hB_coeff : ∀ i : ℕ, B.coeff i =
      if hi : i < d + e + 1 then v (Fin.natAdd (e + 1) ⟨i, hi⟩) else 0 := by
    intro i
    simp only [B, finset_sum_coeff, coeff_C_mul_X_pow]
    by_cases hi : i < d + e + 1
    · rw [dif_pos hi, Finset.sum_eq_single ⟨i, hi⟩]
      · simp
      · intro b _ hne
        have : i ≠ (b : ℕ) := fun h => hne (Fin.ext h.symm)
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [dif_neg hi]
      refine Finset.sum_eq_zero fun b _ => ?_
      have : i ≠ (b : ℕ) := by omega
      simp [this]
  have hdegXA : degX A ≤ e := by
    refine natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_
    rw [hA_coeff, dif_neg (by omega)]
  have hdegXB : degX B ≤ d + e := by
    refine natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_
    rw [hB_coeff, dif_neg (by omega)]
  have hdegZA : degZ A ≤ e := by
    rw [degZ_le_iff]
    intro i
    rw [hA_coeff]
    split_ifs with hi
    · have h := hv_deg (Fin.castAdd (d + e + 1) ⟨i, hi⟩)
      rw [hsum_colDeg] at h
      have hc : colDeg (Fin.castAdd (d + e + 1) ⟨i, hi⟩) = 1 := Fin.addCases_left _
      rw [hc] at h
      omega
    · simp
  have hdegZB : degZ B ≤ e + 1 := by
    rw [degZ_le_iff]
    intro i
    rw [hB_coeff]
    split_ifs with hi
    · have h := hv_deg (Fin.natAdd (e + 1) ⟨i, hi⟩)
      rw [hsum_colDeg] at h
      have hc : colDeg (Fin.natAdd (e + 1) ⟨i, hi⟩) = 0 := Fin.addCases_right _
      rw [hc] at h
      omega
    · simp
  -- Check the `X`-specialization identity `evalX x B = (u0 x + u1 x * Z) * evalX x A` on `L`.
  have hXspec_eq : ∀ x ∈ L,
      evalX x B = (C (u0 x) + C (u1 x) * X) * evalX x A := by
    intro x hxL
    set i : Fin n := eL.symm ⟨x, hxL⟩
    have hxi : (eL i).1 = x := by simp [i]
    have hrow := congrFun hv_ker i
    rw [Pi.zero_apply, Matrix.mulVec, dotProduct] at hrow
    simp only [m] at hrow
    rw [Fin.sum_univ_add] at hrow
    have hLsum : ∑ a : Fin (e + 1),
        M i (a.castAdd (d + e + 1)) * v (a.castAdd (d + e + 1)) =
        (C (u0 x) + C (u1 x) * X) * evalX x A := by
      have hAx : evalX x A = ∑ a : Fin (e + 1), v (a.castAdd (d + e + 1)) * C (x ^ (a : ℕ)) := by
        simp [A, map_sum, map_mul, map_pow]
      rw [hAx, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [M, Matrix.of_apply, Fin.addCases_left, hxi]
      ring
    have hRsum : ∑ b : Fin (d + e + 1),
        M i (b.natAdd (e + 1)) * v (b.natAdd (e + 1)) =
        -evalX x B := by
      have hBx : evalX x B = ∑ b : Fin (d + e + 1), v (b.natAdd (e + 1)) * C (x ^ (b : ℕ)) := by
        simp [B, map_sum, map_mul, map_pow]
      rw [hBx, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [M, Matrix.of_apply, Fin.addCases_right, hxi]
      ring
    rw [hLsum, hRsum] at hrow
    exact eq_of_sub_eq_zero (by linear_combination -hrow)
  have hA_ne : A ≠ 0 := by
    intro hA0
    have hB0 : B = 0 := by
      by_contra hBne
      have hall : ∀ x ∈ L, evalX x B = 0 := by
        intro x hx
        rw [hXspec_eq x hx, hA0, map_zero, mul_zero]
      have hcard : L.card ≤ degX B := by
        have hsub : L ⊆ L.filter (fun x => evalX x B = 0) := fun x hx =>
          Finset.mem_filter.mpr ⟨hx, hall x hx⟩
        exact (Finset.card_le_card hsub).trans (card_evalX_eq_zero_le B hBne L)
      omega
    apply hv_ne
    funext j
    induction j using Fin.addCases with
    | left a =>
      have h := congrArg (fun p : Polynomial (Polynomial F) => p.coeff a.1) hA0
      simpa [hA_coeff, a.isLt] using h
    | right b =>
      have h := congrArg (fun p : Polynomial (Polynomial F) => p.coeff b.1) hB0
      simpa [hB_coeff, b.isLt] using h
  -- Check `X`-specialization and `Z`-specialization hypotheses for Polishchuk–Spielman.
  have hXspec : ∀ x ∈ L, ∃ Px : Polynomial F, Px.natDegree ≤ (e + 1) - e ∧
      evalX x B = Px * evalX x A := by
    intro x hxL
    refine ⟨C (u0 x) + C (u1 x) * X, ?_, hXspec_eq x hxL⟩
    have h1 := natDegree_add_le (C (u0 x)) (C (u1 x) * X)
    have h2 := natDegree_C_mul_le (u1 x) (X : Polynomial F)
    rw [natDegree_C] at h1
    rw [natDegree_X] at h2
    omega
  have hZspec : ∀ z ∈ S, ∃ Pz : Polynomial F, Pz.natDegree ≤ (d + e) - e ∧
      evalZ z B = Pz * evalZ z A := by
    intro z hz
    simp only [S, closeLineChallenges, Finset.mem_filter] at hz
    rcases hz.2 with ⟨Pz, hPz_deg, hPz_agree⟩
    have hPz_deg_d : Pz.natDegree ≤ d := by omega
    refine ⟨Pz, by omega, ?_⟩
    have hagree_gt : d + e < (L.filter fun x => lineWord u0 u1 z x = Pz.eval x).card := by
      have hcompl : (L.filter fun x => lineWord u0 u1 z x = Pz.eval x).card +
          (L.filter fun x => lineWord u0 u1 z x ≠ Pz.eval x).card = n :=
        Finset.card_filter_add_card_filter_not _
      have hcomplR : ((L.filter fun x => lineWord u0 u1 z x = Pz.eval x).card : ℝ) +
          ((L.filter fun x => lineWord u0 u1 z x ≠ Pz.eval x).card : ℝ) = (n : ℝ) := by
        exact_mod_cast hcompl
      have hdis_le_real : ((L.filter fun x => lineWord u0 u1 z x ≠ Pz.eval x).card : ℝ) ≤
          δ * (n : ℝ) := by
        have hge : (1 - δ) * (n : ℝ) ≤
            ((L.filter fun x => lineWord u0 u1 z x = Pz.eval x).card : ℝ) := hPz_agree
        linarith
      have hdis_le : (L.filter fun x => lineWord u0 u1 z x ≠ Pz.eval x).card ≤ e :=
        Nat.le_floor hdis_le_real
      omega
    have hAz_deg : (evalZ z A).natDegree ≤ e :=
      (natDegree_map_le (f := evalRingHom z) (p := A)).trans hdegXA
    have hBz_deg : (evalZ z B).natDegree ≤ d + e :=
      (natDegree_map_le (f := evalRingHom z) (p := B)).trans hdegXB
    refine berlekamp_welch_eq_mul L d e (lineWord u0 u1 z) Pz hPz_deg_d hagree_gt
      (evalZ z A) (evalZ z B) hAz_deg hBz_deg ?_
    intro x hxL
    have hev := congrArg (eval z) (hXspec_eq x hxL)
    have heval_comm : ∀ Q : Polynomial (Polynomial F),
        (evalX x Q).eval z = (evalZ z Q).eval x := by
      intro Q
      induction Q using Polynomial.induction_on' with
      | add p q hp hq => simp [map_add, hp, hq]
      | monomial idx coeff =>
        simp [← C_mul_X_pow_eq_monomial, map_mul, map_pow, eval_mul, eval_pow, eval_C, eval_X]
    rw [heval_comm B, eval_mul, heval_comm A] at hev
    simp only [eval_add, eval_mul, eval_C, eval_X] at hev
    rw [hev]
    simp only [lineWord]
    ring
  -- Check the Polishchuk–Spielman fraction condition `(*)` .
  have hfrac : ((d + e : ℕ) : ℝ) / L.card + ((e + 1 : ℕ) : ℝ) / S.card < 1 := by
    have hn_posR : (0 : ℝ) < (L.card : ℝ) := by exact_mod_cast hL_pos
    have hS_posR : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast (lt_trans hL_pos hS_gt)
    have hS_gtR : (L.card : ℝ) < (S.card : ℝ) := by exact_mod_cast hS_gt
    have he1_pos : (0 : ℝ) < ((e + 1 : ℕ) : ℝ) := by positivity
    have hlt : ((e + 1 : ℕ) : ℝ) / (S.card : ℝ) < ((e + 1 : ℕ) : ℝ) / (L.card : ℝ) :=
      div_lt_div_of_pos_left he1_pos hn_posR hS_gtR
    have hsum_le : ((d + e : ℕ) : ℝ) / (L.card : ℝ) + ((e + 1 : ℕ) : ℝ) / (L.card : ℝ) ≤ 1 := by
      rw [← add_div, div_le_one hn_posR]
      have hcast : ((d + 2 * e + 1 : ℕ) : ℝ) ≤ (L.card : ℝ) := by exact_mod_cast hbound_nat
      push_cast at hcast ⊢
      linarith
    linarith
  -- Apply Polishchuk–Spielman!
  obtain ⟨P, _hBA, hPX, hPZ, hmatchX, _hmatchZ⟩ := polishchuk_spielman A B
    e (d + e) e (e + 1) hdegXA hdegXB (by omega) hdegZA hdegZB (by omega)
    L S hL_pos (lt_trans hL_pos hS_gt) hXspec hZspec hfrac
  -- Extract `v0, v1 ∈ RS[L, k]` from `P` (since `degZ P ≤ 1`).
  let v0 : Polynomial F := (swapVar P).coeff 0
  let v1 : Polynomial F := (swapVar P).coeff 1
  have hv0_deg : v0.natDegree < k := by
    have h := (degZ_le_iff (swapVar P) d).mp (by rw [degZ_swapVar]; omega) 0
    dsimp only [v0]
    omega
  have hv1_deg : v1.natDegree < k := by
    have h := (degZ_le_iff (swapVar P) d).mp (by rw [degZ_swapVar]; omega) 1
    dsimp only [v1]
    omega
  set D' : Finset F := L.filter fun x => evalX x A ≠ 0
  have hD'_sub : D' ⊆ L := Finset.filter_subset _ _
  have hD'_card : ((D'.card : ℝ)) ≥ (1 - δ) * (L.card : ℝ) := by
    have hcompl : (L.filter fun x => evalX x A = 0).card + D'.card = n := by
      simpa only [D', ne_eq] using
        (Finset.card_filter_add_card_filter_not (s := L) (p := fun x => evalX x A = 0))
    have hzero_le : (L.filter fun x => evalX x A = 0).card ≤ e :=
      (card_evalX_eq_zero_le A hA_ne L).trans hdegXA
    have hge : n - e ≤ D'.card := by omega
    have hgeR : (n : ℝ) - (e : ℝ) ≤ (D'.card : ℝ) := by
      have hcast : ((n - e : ℕ) : ℝ) ≤ (D'.card : ℝ) := by exact_mod_cast hge
      rwa [Nat.cast_sub (by omega : e ≤ n)] at hcast
    linarith
  have hD'_agree : ∀ x ∈ D', u0 x = v0.eval x ∧ u1 x = v1.eval x := by
    intro x hx
    rw [Finset.mem_filter] at hx
    have hPx : evalX x P = C (u0 x) + C (u1 x) * X :=
      hmatchX x hx.1 hx.2 (C (u0 x) + C (u1 x) * X) (hXspec_eq x hx.1)
    have hswap_eval : evalX x P = evalZ x (swapVar P) := (evalZ_swapVar x P).symm
    rw [hswap_eval] at hPx
    have hPx' : (swapVar P).map (evalRingHom x) = C (u0 x) + C (u1 x) * X := hPx
    have h0 := congrArg (fun q : Polynomial F => q.coeff 0) hPx'
    have h1 := congrArg (fun q : Polynomial F => q.coeff 1) hPx'
    dsimp only at h0 h1
    rw [coeff_map, coe_evalRingHom] at h0 h1
    simp only [coeff_add, coeff_C_zero, coeff_C_mul_X, coeff_C_succ] at h0 h1
    exact ⟨by simpa [v0] using h0.symm, by simpa [v1] using h1.symm⟩
  exact ⟨D', v0, v1, hD'_sub, hv0_deg, hv1_deg, hD'_card, hD'_agree⟩

end UniqueDecodingCA

end RsProximity
