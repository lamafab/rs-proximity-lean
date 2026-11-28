import RsProximity.CorrelatedAgreement
import RsProximity.AffineMCA.CurveCount
import Mathlib.Data.Real.Sqrt

-- ============================================================================
-- Affine combiners and mutual correlated agreement
-- ============================================================================
--
-- Affine and scalar MCA, exceptional challenges, the main affine error bound,
-- and the lower bounds separating the two combiners.
--
-- An affine combiner forms `f(x) + (α + β*x)g(x)`. A challenge pair is
-- exceptional when some candidate `P` of degree `< k` agrees with this word on
-- at least `A` coordinates, but no suitable witnesses satisfy the global
-- identity `P = F + (α + β*X)G` while agreeing with `f` and `g` on all but `s`
-- of those coordinates. `affineBadChallenges` collects these unexplained
-- agreements: finding a low-degree combination alone is not enough.
--
-- Dependencies: CorrelatedAgreement -> AffineMCA.Interpolation -> AffineMCA.CurveCount
--   (also ← AffineMCA.CurveField) -> AffineCombiners.
--
-- References: Chiesa, Weissenberg, Yogev, and Zheng, "Affine Combiners for
-- Reed–Solomon Proximity Gaps" (2026), Theorem 1.1 and Propositions 6.1–6.2.
-- Theorem 1.1, Propositions 6.1–6.2, the MCA definitions, and the honest-combiner
-- evaluation lemma are all proved.
--
-- Part of the RsProximity library.

namespace RsProximity

open Polynomial

section AffineCombiners

variable {F : Type*} [Field F]

/-- The affine-combiner word `f(x) + (α + βx)g(x)`. -/
def affineWord (f g : F → F) (α β : F) : F → F :=
  fun x => f x + (α + β * x) * g x

/-- Coordinates of `L` where a word agrees with a candidate polynomial. -/
def polyAgreementSet [DecidableEq F] (L : Finset F) (w : F → F)
    (P : Polynomial F) : Finset F :=
  L.filter fun x => w x = P.eval x

/-- The agreement set `S_{α,β}(P)` from the affine-combiner paper. -/
def affineAgreementSet [DecidableEq F] (L : Finset F) (f g : F → F)
    (α β : F) (P : Polynomial F) : Finset F :=
  polyAgreementSet L (affineWord f g α β) P

/-- The scalar-combiner agreement set `S_α(P)`. -/
def scalarAgreementSet [DecidableEq F] (L : Finset F) (f g : F → F)
    (α : F) (P : Polynomial F) : Finset F :=
  polyAgreementSet L (lineWord f g α) P

/-- Evaluating the polynomial behind an affine combination gives `affineWord`. -/
theorem affineWord_eval (p q : Polynomial F) (α β x : F) :
    affineWord (fun y => p.eval y) (fun y => q.eval y) α β x =
      (p + (C α + C β * X) * q).eval x := by
  simp [affineWord, eval_add, eval_mul, eval_C, eval_X]

/-- Admissible affine witnesses for a candidate `P`, with agreement loss at
most `s`. The condition on `X * q` is the strict-bound form of the paper's
`deg q ≤ d - 1`, where `d = k - 1`; it also handles `q = 0`. The identity is a
global polynomial identity, not merely agreement on `L`. -/
def affineAdmissibleWitness [DecidableEq F] (L : Finset F) (k s : ℕ)
    (f g : F → F) (α β : F) (P p q : Polynomial F) : Prop :=
  p.natDegree < k ∧ (X * q).natDegree < k ∧
    P = p + (C α + C β * X) * q ∧
      ((affineAgreementSet L f g α β P).filter fun x =>
        p.eval x ≠ f x ∨ q.eval x ≠ g x).card ≤ s

/-- Admissible scalar witnesses; both inputs have strict degree bound `k`. -/
def scalarAdmissibleWitness [DecidableEq F] (L : Finset F) (k s : ℕ)
    (f g : F → F) (α : F) (P p q : Polynomial F) : Prop :=
  p.natDegree < k ∧ q.natDegree < k ∧
    P = p + C α * q ∧
      ((scalarAgreementSet L f g α P).filter fun x =>
        p.eval x ≠ f x ∨ q.eval x ≠ g x).card ≤ s

/-- MCA for fixed words and challenges: **every** candidate with at least `A`
agreements **must have** witnesses in the original words. Correlated agreement only
gives one shared structure; it does not explain every candidate. -/
def affineMutualCorrelatedAgreement [DecidableEq F]
    (L : Finset F) (k A s : ℕ) (f g : F → F) (α β : F) : Prop :=
  ∀ P : Polynomial F, P.natDegree < k →
    A ≤ (affineAgreementSet L f g α β P).card →
    ∃ p q : Polynomial F,
      affineAdmissibleWitness L k s f g α β P p q

/-- MCA for fixed words and a fixed scalar challenge. This is likewise a
universal statement about candidates, not merely the existence of one shared
agreement domain for `f` and `g`. -/
def scalarMutualCorrelatedAgreement [DecidableEq F]
    (L : Finset F) (k A s : ℕ) (f g : F → F) (α : F) : Prop :=
  ∀ P : Polynomial F, P.natDegree < k →
    A ≤ (scalarAgreementSet L f g α P).card →
    ∃ p q : Polynomial F,
      scalarAdmissibleWitness L k s f g α P p q

/-- Affine challenges where `affineMutualCorrelatedAgreement` fails: some
candidate of degree `< k` has at least `A` agreements but no admissible
witnesses with loss at most `s`. -/
noncomputable def affineBadChallenges [Fintype F] [DecidableEq F]
    (L : Finset F) (k A s : ℕ) (f g : F → F) : Finset (F × F) := by
  classical
  exact Finset.univ.filter fun c =>
    ¬ affineMutualCorrelatedAgreement L k A s f g c.1 c.2

/-- Scalar challenges where `scalarMutualCorrelatedAgreement` fails. -/
noncomputable def scalarBadChallenges [Fintype F] [DecidableEq F]
    (L : Finset F) (k A s : ℕ) (f g : F → F) : Finset F := by
  classical
  exact Finset.univ.filter fun α =>
    ¬ scalarMutualCorrelatedAgreement L k A s f g α

/-- Finite-count form of "affine MCA error at most `ε`": the exceptional
fraction of independently uniform pairs `(α, β)` is at most `ε`. -/
noncomputable def affineMCAErrorBound [Fintype F] [DecidableEq F]
    (L : Finset F) (k A s : ℕ) (ε : ℝ) : Prop :=
  ∀ f g : F → F,
    ((affineBadChallenges L k A s f g).card : ℝ) ≤
      ε * (Fintype.card F : ℝ) ^ 2

/-- Finite-count form of "scalar MCA error at most `ε`". -/
noncomputable def scalarMCAErrorBound [Fintype F] [DecidableEq F]
    (L : Finset F) (k A s : ℕ) (ε : ℝ) : Prop :=
  ∀ f g : F → F,
    ((scalarBadChallenges L k A s f g).card : ℝ) ≤
      ε * (Fintype.card F : ℝ)

/-- Step 4 of Lemma 4.1 with opaque integer parameters `(D, M, B)` to keep elaboration instant. -/
private lemma affine_johnson_slack_combine
    (n d A B D M q : ℕ) (ρ η : ℝ)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hη0 : 0 < η) (hη1 : η < 1)
    (hn2 : 2 ≤ n) (hBA : B < A)
    (hD_le : (D : ℝ) ≤ 9 / (2 * ρ * η ^ 2))
    (hdM_le : (d : ℝ) * (M : ℝ) ≤ 3 * (n : ℝ) / η)
    (hv_le : (n : ℝ) / ((A : ℝ) - (B : ℝ)) ≤ 2 / η)
    (hℓ_le : (((n : ℝ) * ((B : ℝ) - (d : ℝ) - 1)) / ((B : ℝ) ^ 2 - (n : ℝ) * ((d : ℝ) + 1))) ≤ 4 / η) :
    (D : ℝ) ^ 2 +
      (((n : ℝ) * ((B : ℝ) - (d : ℝ) - 1)) / ((B : ℝ) ^ 2 - (n : ℝ) * ((d : ℝ) + 1))) *
        (max q (n.choose 2) : ℝ) +
      4 * (d : ℝ) ^ 2 * (M : ℝ) ^ 2 * (D : ℝ) ^ 3 * ((n : ℝ) / ((A : ℝ) - (B : ℝ))) ^ 2 ≤
      4 * (q : ℝ) / η + (2 : ℝ) ^ 14 * (n : ℝ) ^ 2 / (ρ ^ 3 * η ^ 10) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  have hAB_pos : (0 : ℝ) < (A : ℝ) - (B : ℝ) := by
    have : (B : ℝ) < (A : ℝ) := by exact_mod_cast hBA
    linarith
  set base : ℝ := (n : ℝ) ^ 2 / (ρ ^ 3 * η ^ 10)
  have hbase_pos : 0 < base := by positivity
  have hT1 : (D : ℝ) ^ 2 ≤ 21 * base := by
    have h1 : (D : ℝ) ^ 2 ≤ (9 / (2 * ρ * η ^ 2)) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg D) hD_le 2
    have h2 : (9 / (2 * ρ * η ^ 2)) ^ 2 = (81 / 4) / (ρ ^ 2 * η ^ 4) := by ring
    have hρ_pow : ρ ^ 3 ≤ ρ ^ 2 := by nlinarith [hρ0, hρ1, sq_nonneg ρ]
    have hη_pow : η ^ 10 ≤ η ^ 4 := by
      have h6 : η ^ 6 ≤ 1 := pow_le_one₀ hη0.le hη1.le
      have : η ^ 10 = η ^ 4 * η ^ 6 := by ring
      nlinarith [pow_pos hη0 4]
    have hden_le : ρ ^ 3 * η ^ 10 ≤ ρ ^ 2 * η ^ 4 :=
      mul_le_mul hρ_pow hη_pow (by positivity) (by positivity)
    have hinv_le : 1 / (ρ ^ 2 * η ^ 4) ≤ 1 / (ρ ^ 3 * η ^ 10) :=
      one_div_le_one_div_of_le (by positivity) hden_le
    have hn2_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    have h3 : (81 / 4) / (ρ ^ 2 * η ^ 4) ≤ 21 * base := by
      have h4 : (81 / 4 : ℝ) * (1 / (ρ ^ 2 * η ^ 4)) ≤ 21 * (1 / (ρ ^ 3 * η ^ 10)) := by
        nlinarith [hinv_le, show (0 : ℝ) < 1 / (ρ ^ 2 * η ^ 4) by positivity]
      have h5 : (1 : ℝ) / (ρ ^ 3 * η ^ 10) ≤ base := by
        simp only [base]; exact div_le_div_of_nonneg_right hn2_ge1 (by positivity)
      have h6 : (81 / 4 : ℝ) / (ρ ^ 2 * η ^ 4) = (81 / 4) * (1 / (ρ ^ 2 * η ^ 4)) := by ring
      linarith
    linarith
  have hT2 : (((n : ℝ) * ((B : ℝ) - (d : ℝ) - 1)) / ((B : ℝ) ^ 2 - (n : ℝ) * ((d : ℝ) + 1))) *
      (max q (n.choose 2) : ℝ) ≤ 4 * (q : ℝ) / η + 2 * base := by
    have hmax_le : (max (q : ℝ) (n.choose 2 : ℝ)) ≤ (q : ℝ) + (n : ℝ) ^ 2 / 2 := by
      have hch : (n.choose 2 : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by
        have hnat : 2 * n.choose 2 = n * (n - 1) := by
          rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd]
        have hR : 2 * (n.choose 2 : ℝ) = (n : ℝ) * ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
        have hle : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
        nlinarith
      exact max_le (by linarith [sq_nonneg (n : ℝ)]) (by linarith [Nat.cast_nonneg (α := ℝ) q])
    have h1 : (((n : ℝ) * ((B : ℝ) - (d : ℝ) - 1)) / ((B : ℝ) ^ 2 - (n : ℝ) * ((d : ℝ) + 1))) *
        (max (q : ℝ) (n.choose 2 : ℝ)) ≤ (4 / η) * ((q : ℝ) + (n : ℝ) ^ 2 / 2) :=
      mul_le_mul hℓ_le hmax_le (le_max_of_le_left (Nat.cast_nonneg q)) (by positivity)
    have h2 : (4 / η) * ((q : ℝ) + (n : ℝ) ^ 2 / 2) = 4 * (q : ℝ) / η + 2 * (n : ℝ) ^ 2 / η := by ring
    have h3 : 2 * (n : ℝ) ^ 2 / η ≤ 2 * base := by
      have hden_le : ρ ^ 3 * η ^ 10 ≤ η := by
        have hρ3 : ρ ^ 3 ≤ 1 := pow_le_one₀ hρ0.le hρ1.le
        have hη9 : η ^ 9 ≤ 1 := pow_le_one₀ hη0.le hη1.le
        have : ρ ^ 3 * η ^ 10 = (ρ ^ 3 * η ^ 9) * η := by ring
        nlinarith [mul_le_one₀ hρ3 (by positivity) hη9]
      have hinv := one_div_le_one_div_of_le (by positivity) hden_le
      have h4 : 2 * (n : ℝ) ^ 2 * (1 / η) ≤ 2 * (n : ℝ) ^ 2 * (1 / (ρ ^ 3 * η ^ 10)) :=
        mul_le_mul_of_nonneg_left hinv (by positivity)
      simp only [base]; linarith [show 2 * (n : ℝ) ^ 2 / η = 2 * (n : ℝ) ^ 2 * (1 / η) by ring,
        show 2 * ((n : ℝ) ^ 2 / (ρ ^ 3 * η ^ 10)) = 2 * (n : ℝ) ^ 2 * (1 / (ρ ^ 3 * η ^ 10)) by ring]
    linarith
  have hT3 : 4 * (d : ℝ) ^ 2 * (M : ℝ) ^ 2 * (D : ℝ) ^ 3 * ((n : ℝ) / ((A : ℝ) - (B : ℝ))) ^ 2 ≤
      13122 * base := by
    have h1 : ((d : ℝ) * (M : ℝ)) ^ 2 ≤ (3 * (n : ℝ) / η) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hdM_le 2
    have h2 : (D : ℝ) ^ 3 ≤ (9 / (2 * ρ * η ^ 2)) ^ 3 :=
      pow_le_pow_left₀ (Nat.cast_nonneg D) hD_le 3
    have h3 : ((n : ℝ) / ((A : ℝ) - (B : ℝ))) ^ 2 ≤ (2 / η) ^ 2 :=
      pow_le_pow_left₀ (div_nonneg hn_pos.le hAB_pos.le) hv_le 2
    have hprod1 : ((d : ℝ) * (M : ℝ)) ^ 2 * (D : ℝ) ^ 3 ≤
        (3 * (n : ℝ) / η) ^ 2 * (9 / (2 * ρ * η ^ 2)) ^ 3 :=
      mul_le_mul h1 h2 (by positivity) (by positivity)
    have hprod2 : ((d : ℝ) * (M : ℝ)) ^ 2 * (D : ℝ) ^ 3 * ((n : ℝ) / ((A : ℝ) - (B : ℝ))) ^ 2 ≤
        (3 * (n : ℝ) / η) ^ 2 * (9 / (2 * ρ * η ^ 2)) ^ 3 * (2 / η) ^ 2 :=
      mul_le_mul hprod1 h3 (by positivity) (by positivity)
    have hlhs_eq : 4 * (d : ℝ) ^ 2 * (M : ℝ) ^ 2 * (D : ℝ) ^ 3 * ((n : ℝ) / ((A : ℝ) - (B : ℝ))) ^ 2 =
        4 * (((d : ℝ) * (M : ℝ)) ^ 2 * (D : ℝ) ^ 3 * ((n : ℝ) / ((A : ℝ) - (B : ℝ))) ^ 2) := by ring
    have hrhs_eq : 4 * ((3 * (n : ℝ) / η) ^ 2 * (9 / (2 * ρ * η ^ 2)) ^ 3 * (2 / η) ^ 2) =
        13122 * base := by
      simp only [base]; field_simp [hρ0.ne', hη0.ne']; ring
    rw [hlhs_eq, ← hrhs_eq]
    linarith
  have h16384 : (21 + 2 + 13122 : ℝ) * base ≤ (2 : ℝ) ^ 14 * (n : ℝ) ^ 2 / (ρ ^ 3 * η ^ 10) := by
    have h1 : (21 + 2 + 13122 : ℝ) * base ≤ (2 : ℝ) ^ 14 * base :=
      mul_le_mul_of_nonneg_right (by norm_num) hbase_pos.le
    simpa only [base, mul_div_assoc] using h1
  simp only [base] at hT1 hT2 hT3 h16384 ⊢
  linarith

/-- Parameter arithmetic for Chiesa–Weissenberg–Yogev–Zheng (2026) Lemma 4.1 / Theorem 1.1:
given `n, d, A, ρ, η, q` in the Johnson-slack regime, establishes all bounds on
`m, D, M, B` and combines `|E| + |P| + |N|` into the target `4*q/η + 2^14*n^2/(ρ^3*η^10)`. -/
private lemma affine_johnson_slack_arithmetic
    (n d A q : ℕ) (ρ η : ℝ)
    (hd : 1 ≤ d) (hdn : d < n)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hρ : ρ = (d : ℝ) / (n : ℝ))
    (hη0 : 0 < η) (hη : η < 1 - Real.sqrt ρ)
    (hA : A = Nat.ceil ((Real.sqrt ρ + η) * (n : ℝ)))
    (hη2 : 4 / ρ ≤ (n : ℝ) * η ^ 2) :
    let m := Nat.ceil (2 / η)
    let D := Nat.ceil ((m + 1 / 2 : ℝ) ^ 2 / (3 * ρ)) - 1
    let M := min D ((m * A - D - 1) / d)
    let B := Nat.ceil ((Real.sqrt ρ + η / 2) * (n : ℝ)) - 1
    d ≤ B ∧ B < A ∧ B ≤ n ∧ (n : ℝ) * ((d : ℝ) + 1) < (B : ℝ) ^ 2 ∧
    (D : ℝ) ^ 2 +
      (((n : ℝ) * ((B : ℝ) - (d : ℝ) - 1)) / ((B : ℝ) ^ 2 - (n : ℝ) * ((d : ℝ) + 1))) *
        (max q (n.choose 2) : ℝ) +
      4 * (d : ℝ) ^ 2 * (M : ℝ) ^ 2 * (D : ℝ) ^ 3 * ((n : ℝ) / ((A : ℝ) - (B : ℝ))) ^ 2 ≤
      4 * (q : ℝ) / η + (2 : ℝ) ^ 14 * (n : ℝ) ^ 2 / (ρ ^ 3 * η ^ 10) := by
  intro m D M B
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hsqrt_pos : 0 < Real.sqrt ρ := Real.sqrt_pos.mpr hρ0
  have hsqrt_lt1 : Real.sqrt ρ < 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hρ0.le hρ1
  have hη_lt1 : η < 1 := by linarith only [hη, hsqrt_pos]
  have hm_lt : (m : ℝ) < 2 / η + 1 := Nat.ceil_lt_add_one (by positivity)
  have hm_lt_3 : (m : ℝ) < 3 / η := by
    have h1 : (1 : ℝ) < 1 / η := by rw [lt_div_iff₀ hη0]; linarith only [hη_lt1]
    have h2 : 2 / η + 1 / η = 3 / η := by ring
    linarith only [hm_lt, h1, h2]
  have hD_le : (D : ℝ) ≤ 9 / (2 * ρ * η ^ 2) := by
    have hceil_pos : 1 ≤ Nat.ceil ((m + 1 / 2 : ℝ) ^ 2 / (3 * ρ)) := by
      have hpos : (0 : ℝ) < (m + 1 / 2 : ℝ) ^ 2 / (3 * ρ) := by positivity
      exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hpos).ne'
    have hD_lt : (D : ℝ) < ((m : ℝ) + 1 / 2) ^ 2 / (3 * ρ) := by
      have hsub : (D : ℝ) = (Nat.ceil (((m : ℝ) + 1 / 2) ^ 2 / (3 * ρ)) : ℝ) - 1 := by
        rw [Nat.cast_sub hceil_pos, Nat.cast_one]
      have hcl : (Nat.ceil (((m : ℝ) + 1 / 2) ^ 2 / (3 * ρ)) : ℝ) <
          ((m : ℝ) + 1 / 2) ^ 2 / (3 * ρ) + 1 := Nat.ceil_lt_add_one (by positivity)
      linarith only [hsub, hcl]
    have hm_half : (m : ℝ) + 1 / 2 < 7 / (2 * η) := by
      have h1 : (3 / 2 : ℝ) < 3 / (2 * η) := by
        rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * η)]; linarith only [hη_lt1]
      have h2 : 2 / η + 3 / (2 * η) = 7 / (2 * η) := by field_simp [hη0.ne']; ring
      linarith only [hm_lt, h1, h2]
    have hsq : ((m : ℝ) + 1 / 2) ^ 2 < 49 / (4 * η ^ 2) := by
      have h1 : ((m : ℝ) + 1 / 2) ^ 2 < (7 / (2 * η)) ^ 2 :=
        pow_lt_pow_left₀ hm_half (by positivity) (by norm_num)
      have h2 : (7 / (2 * η)) ^ 2 = 49 / (4 * η ^ 2) := by ring
      linarith only [h1, h2]
    have hdiv : ((m : ℝ) + 1 / 2) ^ 2 / (3 * ρ) < 49 / (12 * ρ * η ^ 2) := by
      have h1 := div_lt_div_of_pos_right hsq (by positivity : (0 : ℝ) < 3 * ρ)
      have h2 : 49 / (4 * η ^ 2) / (3 * ρ) = 49 / (12 * ρ * η ^ 2) := by field_simp [hρ0.ne', hη0.ne']; ring
      linarith only [h1, h2]
    have h49 : 49 / (12 * ρ * η ^ 2) ≤ 9 / (2 * ρ * η ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hpos : 0 < ρ * η ^ 2 := mul_pos hρ0 (sq_pos_of_pos hη0)
      linarith only [hpos]
    linarith only [hD_lt, hdiv, h49]
  have hA_le_n : A ≤ n := by
    rw [hA]
    have h1 : (Real.sqrt ρ + η) * (n : ℝ) ≤ (n : ℝ) := by
      have : Real.sqrt ρ + η ≤ 1 := by linarith only [hη]
      nlinarith only [this, hn_pos]
    exact Nat.ceil_le.mpr h1
  have hdM_le : (d : ℝ) * (M : ℝ) ≤ 3 * (n : ℝ) / η := by
    have hM_le : M ≤ (m * A - D - 1) / d := min_le_right _ _
    have hdM_nat : d * M ≤ m * n := by
      calc d * M ≤ d * ((m * A - D - 1) / d) := Nat.mul_le_mul_left d hM_le
        _ ≤ m * A - D - 1 := Nat.mul_div_le _ d
        _ ≤ m * A := by omega
        _ ≤ m * n := Nat.mul_le_mul_left m hA_le_n
    have hdM_R : (d : ℝ) * (M : ℝ) ≤ (m : ℝ) * (n : ℝ) := by exact_mod_cast hdM_nat
    have hmn : (m : ℝ) * (n : ℝ) ≤ (3 / η) * (n : ℝ) :=
      mul_le_mul_of_nonneg_right hm_lt_3.le hn_pos.le
    linarith only [hdM_R, hmn, div_mul_eq_mul_div (3 : ℝ) η (n : ℝ)]
  have hBceil_pos : 1 ≤ Nat.ceil ((Real.sqrt ρ + η / 2) * (n : ℝ)) := by
    have hpos : (0 : ℝ) < (Real.sqrt ρ + η / 2) * (n : ℝ) := by positivity
    exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hpos).ne'
  have hB_lt : (B : ℝ) < (Real.sqrt ρ + η / 2) * (n : ℝ) := by
    have hsub : (B : ℝ) = (Nat.ceil ((Real.sqrt ρ + η / 2) * (n : ℝ)) : ℝ) - 1 := by
      rw [Nat.cast_sub hBceil_pos, Nat.cast_one]
    have hcl := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ (Real.sqrt ρ + η / 2) * (n : ℝ) by positivity)
    linarith only [hsub, hcl]
  have hB_ge : (Real.sqrt ρ + η / 2) * (n : ℝ) - 1 ≤ (B : ℝ) := by
    have hsub : (B : ℝ) = (Nat.ceil ((Real.sqrt ρ + η / 2) * (n : ℝ)) : ℝ) - 1 := by
      rw [Nat.cast_sub hBceil_pos, Nat.cast_one]
    have hcl := Nat.le_ceil ((Real.sqrt ρ + η / 2) * (n : ℝ))
    linarith only [hsub, hcl]
  have hA_ge : (Real.sqrt ρ + η) * (n : ℝ) ≤ (A : ℝ) := by
    rw [hA]; exact Nat.le_ceil _
  have hAB_ge : (η / 2) * (n : ℝ) < (A : ℝ) - (B : ℝ) := by
    have h1 : (Real.sqrt ρ + η) * (n : ℝ) - (Real.sqrt ρ + η / 2) * (n : ℝ) = (η / 2) * (n : ℝ) := by ring
    linarith only [hA_ge, hB_lt, h1]
  have hAB_pos : (0 : ℝ) < (A : ℝ) - (B : ℝ) := lt_trans (by positivity) hAB_ge
  have hBA : B < A := Nat.cast_lt.mp (sub_pos.mp hAB_pos)
  have hB_le_n : B ≤ n := hBA.le.trans hA_le_n
  have hv_le : (n : ℝ) / ((A : ℝ) - (B : ℝ)) ≤ 2 / η := by
    rw [div_le_div_iff₀ hAB_pos hη0]
    have h1 := mul_lt_mul_of_pos_right hAB_ge (by norm_num : (0 : ℝ) < 2)
    linarith only [h1]
  set b_rat : ℝ := ((d : ℝ) + 1) / (n : ℝ)
  have hb_pos : 0 < b_rat := by positivity
  have hb_le1 : b_rat ≤ 1 := by
    rw [div_le_one hn_pos]
    have : ((d + 1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hdn
    push_cast at this; exact this
  have hinvn_le : 1 / (n : ℝ) ≤ ρ * η ^ 2 / 4 := by
    have h1 : 4 ≤ ρ * (n : ℝ) * η ^ 2 := by
      have := (div_le_iff₀ hρ0).mp hη2; linarith only [this]
    rw [div_le_div_iff₀ hn_pos (by norm_num : (0 : ℝ) < 4)]
    linarith only [h1]
  have hsqrt_diff : Real.sqrt b_rat - Real.sqrt ρ ≤ 1 / (2 * (n : ℝ) * Real.sqrt ρ) := by
    have hb_eq : b_rat = ρ + 1 / (n : ℝ) := by simp only [b_rat, hρ]; ring
    have hsq_diff : (Real.sqrt b_rat - Real.sqrt ρ) * (Real.sqrt b_rat + Real.sqrt ρ) = 1 / (n : ℝ) := by
      have h1 : (Real.sqrt b_rat - Real.sqrt ρ) * (Real.sqrt b_rat + Real.sqrt ρ) =
          (Real.sqrt b_rat) ^ 2 - (Real.sqrt ρ) ^ 2 := by ring
      rw [h1, Real.sq_sqrt hb_pos.le, Real.sq_sqrt hρ0.le, hb_eq]; ring
    have hle_sqrt : Real.sqrt ρ ≤ Real.sqrt b_rat :=
      Real.sqrt_le_sqrt (by rw [hb_eq]; linarith only [show (0 : ℝ) ≤ 1 / (n : ℝ) by positivity])
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (n : ℝ) * Real.sqrt ρ)]
    have h1 : (Real.sqrt b_rat - Real.sqrt ρ) * (2 * Real.sqrt ρ) ≤ 1 / (n : ℝ) := by
      rw [← hsq_diff]
      exact mul_le_mul_of_nonneg_left (by linarith only [hle_sqrt]) (by linarith only [hle_sqrt])
    have h2 : (Real.sqrt b_rat - Real.sqrt ρ) * (2 * (n : ℝ) * Real.sqrt ρ) =
        (n : ℝ) * ((Real.sqrt b_rat - Real.sqrt ρ) * (2 * Real.sqrt ρ)) := by ring
    rw [h2]
    calc (n : ℝ) * ((Real.sqrt b_rat - Real.sqrt ρ) * (2 * Real.sqrt ρ))
        ≤ (n : ℝ) * (1 / (n : ℝ)) := mul_le_mul_of_nonneg_left h1 hn_pos.le
      _ = 1 := mul_one_div_cancel hn_pos.ne'
  have hslack_quarter : η / 4 ≤ (B : ℝ) / (n : ℝ) - Real.sqrt b_rat := by
    have hBn_ge : Real.sqrt ρ + η / 2 - 1 / (n : ℝ) ≤ (B : ℝ) / (n : ℝ) := by
      rw [le_div_iff₀ hn_pos]
      have h1 : (Real.sqrt ρ + η / 2 - 1 / (n : ℝ)) * (n : ℝ) = (Real.sqrt ρ + η / 2) * (n : ℝ) - 1 := by
        field_simp [hn_pos.ne']
      linarith only [hB_ge, h1]
    have hterm2 : 1 / (2 * (n : ℝ) * Real.sqrt ρ) ≤ Real.sqrt ρ * η ^ 2 / 8 := by
      have h1 : 1 / (2 * (n : ℝ) * Real.sqrt ρ) = (1 / (n : ℝ)) / (2 * Real.sqrt ρ) := by
        field_simp [hn_pos.ne', hsqrt_pos.ne']
      rw [h1, div_le_iff₀ (by positivity : (0 : ℝ) < 2 * Real.sqrt ρ)]
      have hsq : Real.sqrt ρ * Real.sqrt ρ = ρ := Real.mul_self_sqrt hρ0.le
      have h2 : Real.sqrt ρ * η ^ 2 / 8 * (2 * Real.sqrt ρ) = ρ * η ^ 2 / 4 := by
        calc Real.sqrt ρ * η ^ 2 / 8 * (2 * Real.sqrt ρ)
            = (Real.sqrt ρ * Real.sqrt ρ) * η ^ 2 / 4 := by ring
          _ = ρ * η ^ 2 / 4 := by rw [hsq]
      linarith only [hinvn_le, h2]
    have hsum : ρ * η ^ 2 / 4 + Real.sqrt ρ * η ^ 2 / 8 ≤ η / 4 := by
      have hsq : Real.sqrt ρ ^ 2 = ρ := Real.sq_sqrt hρ0.le
      have hquad : Real.sqrt ρ * (1 - Real.sqrt ρ) ≤ 1 / 4 := by
        nlinarith only [sq_nonneg (Real.sqrt ρ - 1 / 2)]
      have h1 : ρ + Real.sqrt ρ / 2 ≤ 3 / 2 * Real.sqrt ρ := by
        have hlt : ρ ≤ Real.sqrt ρ := by nlinarith only [hsq, hsqrt_lt1, hsqrt_pos]
        linarith only [hlt]
      have h2 : η * (ρ + Real.sqrt ρ / 2) ≤ (1 - Real.sqrt ρ) * (3 / 2 * Real.sqrt ρ) :=
        mul_le_mul hη.le h1 (by positivity) (by linarith only [hsqrt_lt1])
      have hprod : η * (ρ + Real.sqrt ρ / 2) ≤ 1 := by nlinarith only [h2, hquad]
      have h3 : (η / 4) * (η * (ρ + Real.sqrt ρ / 2)) ≤ (η / 4) * 1 :=
        mul_le_mul_of_nonneg_left hprod (by linarith only [hη0])
      have h4 : (η / 4) * (η * (ρ + Real.sqrt ρ / 2)) = ρ * η ^ 2 / 4 + Real.sqrt ρ * η ^ 2 / 8 := by ring
      linarith only [h3, h4]
    linarith only [hBn_ge, hsqrt_diff, hinvn_le, hterm2, hsum]
  have hsqrt_b_ge : b_rat ≤ Real.sqrt b_rat := by
    have h1 : b_rat ^ 2 ≤ b_rat := by nlinarith only [hb_pos, hb_le1]
    have h2 := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_sq hb_pos.le] at h2
  have hdB_real : (d : ℝ) + 1 < (B : ℝ) := by
    have h1 : b_rat < (B : ℝ) / (n : ℝ) := by linarith only [hslack_quarter, hsqrt_b_ge, hη0]
    exact (div_lt_div_iff_of_pos_right hn_pos).mp h1
  have hd_le_B : d ≤ B := Nat.cast_le.mp (show (d : ℝ) ≤ (B : ℝ) by linarith only [hdB_real])
  have hB_sq : (n : ℝ) * ((d : ℝ) + 1) < (B : ℝ) ^ 2 := by
    have h1 : Real.sqrt b_rat < (B : ℝ) / (n : ℝ) := by linarith only [hslack_quarter, hη0]
    have h2 : b_rat < ((B : ℝ) / (n : ℝ)) ^ 2 := by
      rw [← Real.sq_sqrt hb_pos.le]
      exact pow_lt_pow_left₀ h1 (Real.sqrt_nonneg _) (by norm_num)
    rw [div_pow] at h2
    have h3 := (div_lt_div_iff₀ hn_pos (sq_pos_of_pos hn_pos)).mp h2
    have h4 : (n : ℝ) * ((n : ℝ) * ((d : ℝ) + 1)) < (n : ℝ) * (B : ℝ) ^ 2 := by linarith only [h3]
    exact lt_of_mul_lt_mul_left h4 hn_pos.le
  have hℓ_le : (((n : ℝ) * ((B : ℝ) - (d : ℝ) - 1)) / ((B : ℝ) ^ 2 - (n : ℝ) * ((d : ℝ) + 1))) ≤ 4 / η := by
    set a_rat : ℝ := (B : ℝ) / (n : ℝ)
    have hrew : ((n : ℝ) * ((B : ℝ) - (d : ℝ) - 1)) / ((B : ℝ) ^ 2 - (n : ℝ) * ((d : ℝ) + 1)) =
        (a_rat - b_rat) / (a_rat ^ 2 - b_rat) := by
      simp only [a_rat, b_rat]; field_simp [hn_pos.ne']; ring
    rw [hrew]
    have hden_pos : 0 < a_rat ^ 2 - b_rat := by
      have : a_rat ^ 2 - b_rat = ((B : ℝ) ^ 2 - (n : ℝ) * ((d : ℝ) + 1)) / (n : ℝ) ^ 2 := by
        simp only [a_rat, b_rat]; field_simp [hn_pos.ne']
      rw [this]; exact div_pos (by linarith only [hB_sq]) (sq_pos_of_pos hn_pos)
    rw [div_le_div_iff₀ hden_pos hη0]
    have hfac : a_rat ^ 2 - b_rat = (a_rat - Real.sqrt b_rat) * (a_rat + Real.sqrt b_rat) := by
      have hsq : Real.sqrt b_rat ^ 2 = b_rat := Real.sq_sqrt hb_pos.le
      have hident : a_rat ^ 2 - Real.sqrt b_rat ^ 2 = (a_rat - Real.sqrt b_rat) * (a_rat + Real.sqrt b_rat) := by ring
      linarith only [hsq, hident]
    have hsum_pos : 0 ≤ a_rat + Real.sqrt b_rat := add_nonneg (by positivity) (Real.sqrt_nonneg _)
    have h1 : (η / 4) * (a_rat + Real.sqrt b_rat) ≤ a_rat ^ 2 - b_rat := by
      rw [hfac]; exact mul_le_mul_of_nonneg_right hslack_quarter hsum_pos
    have h2 : a_rat - b_rat ≤ a_rat + Real.sqrt b_rat := by linarith only [hb_pos, Real.sqrt_nonneg b_rat]
    have h3 : (a_rat - b_rat) * η ≤ (a_rat + Real.sqrt b_rat) * η := mul_le_mul_of_nonneg_right h2 hη0.le
    linarith only [h1, h3]
  refine ⟨hd_le_B, hBA, hB_le_n, hB_sq, ?_⟩
  exact affine_johnson_slack_combine n d A B D M q ρ η hρ0 hρ1 hη0 hη_lt1
    (by omega) hBA hD_le hdM_le hv_le hℓ_le

/-- Chiesa–Weissenberg–Yogev–Zheng, Theorem 1.1. With one coordinate of
agreement loss, the affine MCA error is bounded by
`4/(ηq) + 2^14 n^2/(ρ^3 η^10 q^2)` at the displayed Johnson-slack threshold.
The paper's maximum degree is `d = k - 1`, so its degree fraction is
`ρ = (k - 1)/n`, not the dimension rate `k/n`. The explicit bound needs only
`q ≥ n`; `q ≥ n²` is used only for the asymptotic `O(1/q)` consequence.

Proved via Lemma 4.2 (`exists_affine_interpolant`), Lemma 4.3
(`exists_affine_factorization`), Lemmas 3.2/4.4/4.5 (`card_persistent_exceptional_le`),
and Lemmas 3.11/4.7 (`card_nonpersistent_exceptional_le`). -/
theorem affineMCAErrorBound_of_johnson_slack [Fintype F] [DecidableEq F]
    (L : Finset F) (k A : ℕ) (ρ η : ℝ)
    (hk : 2 ≤ k) (hkn : k ≤ L.card)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hρ : ρ = ((k : ℝ) - 1) / (L.card : ℝ))
    (hη0 : 0 < η) (hη : η < 1 - Real.sqrt ρ)
    (hA : A = Nat.ceil ((Real.sqrt ρ + η) * (L.card : ℝ)))
    (hη2 : 4 / ρ ≤ (L.card : ℝ) * η ^ 2)
    (hqn : L.card ≤ Fintype.card F) :
    affineMCAErrorBound L k A 1
      (4 / (η * (Fintype.card F : ℝ)) +
        (2 : ℝ) ^ 14 * (L.card : ℝ) ^ 2 /
          (ρ ^ 3 * η ^ 10 * (Fintype.card F : ℝ) ^ 2)) := by
  classical
  intro f g
  set d := k - 1
  have hd : 1 ≤ d := by omega
  have hdn : d < L.card := by omega
  have hρ' : ρ = (d : ℝ) / (L.card : ℝ) := by
    rw [hρ, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  set m := Nat.ceil (2 / η)
  set D := Nat.ceil ((m + 1 / 2 : ℝ) ^ 2 / (3 * ρ)) - 1
  set M := min D ((m * A - D - 1) / d)
  set B := Nat.ceil ((Real.sqrt ρ + η / 2) * (L.card : ℝ)) - 1
  obtain ⟨Q, hQ_ne, hQ_degYZ, _, hQ_degZ_le, _, hQ_vanish⟩ :=
    exists_affine_interpolant L d A ρ η hd hdn hρ' hη0 hη hA hη2 f g
  obtain ⟨_, factors, E, _, hdeg_sum, hfactors_prop, hE_card, hE_root⟩ :=
    exists_affine_factorization Q D M hQ_ne hQ_degYZ hQ_degZ_le
  have ⟨hdB, hBA, hB_le_n, hB_sq, harith⟩ :=
    affine_johnson_slack_arithmetic L.card d A (Fintype.card F) ρ η hd hdn hρ0 hρ1 hρ' hη0 hη hA hη2
  have hbad_iff : ∀ α β : F,
      ¬ affineMutualCorrelatedAgreement L k A 1 f g α β ↔
        ∃ P : Polynomial F, IsExceptionalTriple L d A f g α β P := by
    intro α β
    unfold affineMutualCorrelatedAgreement
    push Not
    unfold IsExceptionalTriple
    constructor
    · rintro ⟨P, hPdeg, hPagree, hnowit⟩
      refine ⟨P, by omega, hPagree, ?_⟩
      rintro ⟨p, q, hp, hXq, hPeq, hloss⟩
      exact hnowit p q ⟨by omega, by omega, hPeq, hloss⟩
    · rintro ⟨P, hPdeg, hPagree, hnowit⟩
      refine ⟨P, by omega, hPagree, ?_⟩
      rintro p q ⟨hp, hXq, hPeq, hloss⟩
      exact hnowit ⟨p, q, by omega, by omega, hPeq, hloss⟩
  let Pset : Finset (F × F) := Finset.univ.filter fun c : F × F =>
    ∃ P : Polynomial F,
      IsExceptionalTriple L d A f g c.1 c.2 P ∧
      IsPersistentTriple L d B f g c.1 c.2 P
  let Nset : Finset (F × F) := Finset.univ.filter fun c : F × F =>
    c ∉ E ∧ ∃ P : Polynomial F,
      IsExceptionalTriple L d A f g c.1 c.2 P ∧
      ¬ IsPersistentTriple L d B f g c.1 c.2 P
  have hsub : affineBadChallenges L k A 1 f g ⊆ E ∪ Pset ∪ Nset := by
    intro c hc
    have hnotMCA : ¬ affineMutualCorrelatedAgreement L k A 1 f g c.1 c.2 := by
      unfold affineBadChallenges at hc
      exact (Finset.mem_filter.mp hc).2
    obtain ⟨P, hExc⟩ := (hbad_iff c.1 c.2).mp hnotMCA
    by_cases hcE : c ∈ E
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ hcE)
    · by_cases hPers : IsPersistentTriple L d B f g c.1 c.2 P
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, P, hExc, hPers⟩))
      · exact Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcE, P, hExc, hPers⟩)
  have hcard_split : (affineBadChallenges L k A 1 f g).card ≤ E.card + Pset.card + Nset.card :=
    (Finset.card_le_card hsub).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  have hP_bound : (Pset.card : ℝ) ≤
      (((L.card : ℝ) * ((B : ℝ) - (d : ℝ) - 1)) / ((B : ℝ) ^ 2 - (L.card : ℝ) * ((d : ℝ) + 1))) *
        (max (Fintype.card F) (L.card.choose 2) : ℝ) := by
    simpa [Pset] using card_persistent_exceptional_le L d A B f g (by omega) hB_le_n hB_sq
  have hN_bound : (Nset.card : ℝ) ≤
      4 * (d : ℝ) ^ 2 * (M : ℝ) ^ 2 * (D : ℝ) ^ 3 *
        ((L.card : ℝ) / ((A : ℝ) - (B : ℝ))) ^ 2 := by
    have hfactors_deg : (factors.map fun fac => affDegYZ fac.R).sum ≤ D := by omega
    simpa [Nset] using card_nonpersistent_exceptional_le L d A B D M f g hd hdB hBA
      factors hfactors_deg hfactors_prop E (fun α β P hnotE hExc =>
        hE_root α β P hnotE (hQ_vanish α β P hExc.1 hExc.2.1))
  have hE_R : (E.card : ℝ) ≤ (D : ℝ) ^ 2 := by exact_mod_cast hE_card
  have htotal : ((affineBadChallenges L k A 1 f g).card : ℝ) ≤
      4 * (Fintype.card F : ℝ) / η +
        (2 : ℝ) ^ 14 * (L.card : ℝ) ^ 2 / (ρ ^ 3 * η ^ 10) := by
    have hcast : ((affineBadChallenges L k A 1 f g).card : ℝ) ≤
        (E.card : ℝ) + (Pset.card : ℝ) + (Nset.card : ℝ) := by exact_mod_cast hcard_split
    linarith [harith, hE_R, hP_bound, hN_bound]
  have hq_pos : (0 : ℝ) < (Fintype.card F : ℝ) := by
    exact_mod_cast (by omega : 0 < Fintype.card F)
  have hrhs_eq :
      (4 / (η * (Fintype.card F : ℝ)) +
        (2 : ℝ) ^ 14 * (L.card : ℝ) ^ 2 /
          (ρ ^ 3 * η ^ 10 * (Fintype.card F : ℝ) ^ 2)) * (Fintype.card F : ℝ) ^ 2 =
      4 * (Fintype.card F : ℝ) / η +
        (2 : ℝ) ^ 14 * (L.card : ℝ) ^ 2 / (ρ ^ 3 * η ^ 10) := by
    field_simp [hq_pos.ne', hη0.ne', hρ0.ne']
  rw [hrhs_eq]
  exact htotal

/-- Proposition 6.1: scalar combiners have an `Ω(n/q)` worst-case barrier,
even with larger agreement loss. The numerator counts exceptional challenges;
division by `q` gives the probability lower bound in the paper. -/
theorem scalarMCAErrorBound_lower [Fintype F] [DecidableEq F]
    (L : Finset F) (k A s : ℕ) (hk : 1 ≤ k) (hA0 : 1 ≤ A) (hAn : A ≤ L.card)
    (hAs : k < A - s) (ε : ℝ)
    (herr : scalarMCAErrorBound L k A s ε) :
    (((1 + Nat.floor (((L.card : ℝ) - (A : ℝ)) / (s + 1)) : ℕ) : ℝ) /
      (Fintype.card F : ℝ)) ≤ ε := by
  classical
  have _ := hA0
  have hfloor : Nat.floor (((L.card : ℝ) - (A : ℝ)) / (s + 1)) =
      (L.card - A) / (s + 1) := by
    have hs1_pos : (0 : ℝ) < (s : ℝ) + 1 := by positivity
    rw [Nat.floor_eq_iff (div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hAn)) hs1_pos.le)]
    have hsub : (L.card : ℝ) - (A : ℝ) = ((L.card - A : ℕ) : ℝ) :=
      (Nat.cast_sub hAn).symm
    have hs1 : (s : ℝ) + 1 = ((s + 1 : ℕ) : ℝ) := by push_cast; rfl
    rw [hsub, hs1]
    constructor
    · rw [le_div_iff₀ (by exact_mod_cast Nat.succ_pos s)]
      exact_mod_cast Nat.div_mul_le_self (L.card - A) (s + 1)
    · rw [div_lt_iff₀ (by exact_mod_cast Nat.succ_pos s)]
      have hlt : L.card - A < ((L.card - A) / (s + 1) + 1) * (s + 1) := by
        have hdm := Nat.div_add_mod (L.card - A) (s + 1)
        have hmod := Nat.mod_lt (L.card - A) (Nat.succ_pos s)
        nlinarith
      have hltR : ((L.card - A : ℕ) : ℝ) <
          ((((L.card - A) / (s + 1) + 1) * (s + 1) : ℕ) : ℝ) := by
        exact_mod_cast hlt
      simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] using hltR
  rw [hfloor]
  set m : ℕ := 1 + (L.card - A) / (s + 1)
  have hAs2 : s + 2 ≤ A := by omega
  have hCsize_le : A - s - 1 ≤ L.card := by omega
  obtain ⟨C0, hCL, hCcard⟩ := Finset.exists_subset_card_eq hCsize_le
  set R : Finset F := L \ C0
  have hRcard : R.card = L.card - (A - s - 1) := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hCL, hCcard]
  have hm_mul_le : m * (s + 1) ≤ R.card := by
    have hdiv : ((L.card - A) / (s + 1)) * (s + 1) ≤ L.card - A :=
      Nat.div_mul_le_self (L.card - A) (s + 1)
    have h1 : m * (s + 1) = (s + 1) + ((L.card - A) / (s + 1)) * (s + 1) := by
      simp only [m]; ring
    omega
  have hm_le_q : m ≤ Fintype.card F := by
    have hm_le_R : m ≤ R.card := by
      calc
        m = m * 1 := (Nat.mul_one m).symm
        _ ≤ m * (s + 1) := Nat.mul_le_mul_left m (Nat.succ_pos s)
        _ ≤ R.card := hm_mul_le
    have hR_le_q : R.card ≤ Fintype.card F := Finset.card_le_univ R
    exact hm_le_R.trans hR_le_q
  -- Partition `m` disjoint blocks of size `s + 1` inside `R = L \ C0`.
  let eR : R ≃ Fin R.card := R.equivFin
  have hidx_lt : ∀ (i : Fin m) (t : Fin (s + 1)), i.1 * (s + 1) + t.1 < R.card := by
    intro i t
    have h1 : (i.1 + 1) * (s + 1) ≤ m * (s + 1) :=
      Nat.mul_le_mul_right (s + 1) i.isLt
    have h2 : i.1 * (s + 1) + t.1 < (i.1 + 1) * (s + 1) := by
      have := t.isLt
      nlinarith
    omega
  let idx : Fin m × Fin (s + 1) → F := fun p =>
    (eR.symm ⟨p.1.1 * (s + 1) + p.2.1, hidx_lt p.1 p.2⟩).1
  have hidx_mem : ∀ (i : Fin m) (t : Fin (s + 1)), idx (i, t) ∈ R := fun i t =>
    (eR.symm ⟨i.1 * (s + 1) + t.1, hidx_lt i t⟩).2
  have hidx_inj : Function.Injective idx := by
    intro ⟨i1, t1⟩ ⟨i2, t2⟩ hEq
    have hsub : eR.symm ⟨i1.1 * (s + 1) + t1.1, hidx_lt i1 t1⟩ =
        eR.symm ⟨i2.1 * (s + 1) + t2.1, hidx_lt i2 t2⟩ := Subtype.ext hEq
    have hfin : (⟨i1.1 * (s + 1) + t1.1, hidx_lt i1 t1⟩ : Fin R.card) =
        ⟨i2.1 * (s + 1) + t2.1, hidx_lt i2 t2⟩ := eR.symm.injective hsub
    have hnat : i1.1 * (s + 1) + t1.1 = i2.1 * (s + 1) + t2.1 :=
      congrArg Fin.val hfin
    have hi : i1.1 = i2.1 := by
      have h1 := t1.isLt
      have h2 := t2.isLt
      nlinarith
    have ht : t1.1 = t2.1 := by
      rw [hi] at hnat
      omega
    exact Prod.ext (Fin.ext hi) (Fin.ext ht)
  let T : Fin m → Finset F := fun i =>
    Finset.univ.image fun t : Fin (s + 1) => idx (i, t)
  have hT_sub : ∀ i : Fin m, T i ⊆ R := by
    intro i x hx
    rcases Finset.mem_image.mp hx with ⟨t, _, rfl⟩
    exact hidx_mem i t
  have hT_card : ∀ i : Fin m, (T i).card = s + 1 := by
    intro i
    have hinj : Function.Injective (fun t : Fin (s + 1) => idx (i, t)) := by
      intro t1 t2 h
      exact congrArg Prod.snd (hidx_inj h)
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hT_disj : ∀ {i j : Fin m}, i ≠ j → Disjoint (T i) (T j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro x hxi hxj
    rcases Finset.mem_image.mp hxi with ⟨t1, _, rfl⟩
    rcases Finset.mem_image.mp hxj with ⟨t2, _, hEq⟩
    exact hij (congrArg Prod.fst (hidx_inj hEq)).symm
  -- Choose `m` distinct field challenges `γ : Fin m → F`.
  let eF : F ≃ Fin (Fintype.card F) := Fintype.equivFin F
  let γ : Fin m → F := fun i => eF.symm ⟨i.1, Nat.lt_of_lt_of_le i.isLt hm_le_q⟩
  have hγ_inj : Function.Injective γ := by
    intro i j hEq
    have hfin := eF.symm.injective hEq
    exact Fin.ext (congrArg (fun x : Fin (Fintype.card F) => x.val) hfin)
  -- Vanishing polynomial `VC` on `C0`, and the words `g` and `f`.
  let VC : Polynomial F := ∏ c ∈ C0, (X - C c)
  have hVC_deg : VC.natDegree = A - s - 1 := by
    have hmonic : ∀ c ∈ C0, (X - C c : Polynomial F).Monic := fun c _ => monic_X_sub_C c
    rw [natDegree_prod_of_monic _ _ hmonic]
    simp [hCcard]
  have hVC_eval_zero : ∀ x ∈ C0, VC.eval x = 0 := by
    intro x hx
    simp only [VC, eval_prod, eval_sub, eval_X, eval_C]
    exact Finset.prod_eq_zero hx (sub_self x)
  let g : F → F := fun x => VC.eval x
  let f : F → F := fun x =>
    if h : ∃ i : Fin m, x ∈ T i then -(γ h.choose) * g x else 0
  have hbad : ∀ i : Fin m, γ i ∈ scalarBadChallenges L k A s f g := by
    intro i
    rw [scalarBadChallenges, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    intro hmca
    have hagree_sub : C0 ∪ T i ⊆ scalarAgreementSet L f g (γ i) 0 := by
      intro x hx
      rw [scalarAgreementSet, polyAgreementSet, Finset.mem_filter]
      rcases Finset.mem_union.mp hx with hxC | hxTi
      · refine ⟨hCL hxC, ?_⟩
        have hxnot : ¬ ∃ j : Fin m, x ∈ T j := by
          rintro ⟨j, hxj⟩
          exact (Finset.mem_sdiff.mp (hT_sub j hxj)).2 hxC
        simp only [lineWord, f, dif_neg hxnot, g, hVC_eval_zero x hxC,
          mul_zero, add_zero, eval_zero]
      · refine ⟨(Finset.mem_sdiff.mp (hT_sub i hxTi)).1, ?_⟩
        have hex : ∃ j : Fin m, x ∈ T j := ⟨i, hxTi⟩
        have hch : hex.choose = i := by
          by_contra hne
          exact Finset.disjoint_left.mp (hT_disj hne) hex.choose_spec hxTi
        simp only [lineWord, f, dif_pos hex, hch, eval_zero]
        ring
    have hCT_disj : Disjoint C0 (T i) := by
      rw [Finset.disjoint_left]
      intro x hxC hxTi
      exact (Finset.mem_sdiff.mp (hT_sub i hxTi)).2 hxC
    have hCT_card : (C0 ∪ T i).card = A := by
      rw [Finset.card_union_of_disjoint hCT_disj, hCcard, hT_card i]
      omega
    have hS_ge : A ≤ (scalarAgreementSet L f g (γ i) 0).card := by
      rw [← hCT_card]
      exact Finset.card_le_card hagree_sub
    have h0deg : (0 : Polynomial F).natDegree < k := by
      rw [natDegree_zero]; omega
    obtain ⟨p, q, _hpdeg, hqdeg, _hPeq, hloss⟩ := hmca 0 h0deg hS_ge
    set S := scalarAgreementSet L f g (γ i) 0
    have hdis_le : (S.filter fun x => q.eval x ≠ g x).card ≤ s := by
      refine le_trans (Finset.card_le_card ?_) hloss
      intro x hx
      rw [Finset.mem_filter] at hx ⊢
      exact ⟨hx.1, Or.inr hx.2⟩
    have hcompl : (S.filter fun x => q.eval x = g x).card +
        (S.filter fun x => q.eval x ≠ g x).card = S.card :=
      Finset.card_filter_add_card_filter_not _
    have hq_agree_ge : A - s ≤ (S.filter fun x => q.eval x = g x).card := by omega
    have hq_lt_VC : q.natDegree < VC.natDegree := by rw [hVC_deg]; omega
    have hVCq_ne : VC - q ≠ 0 := by
      intro h0
      have hEq : VC = q := sub_eq_zero.mp h0
      rw [hEq] at hq_lt_VC
      exact lt_irrefl _ hq_lt_VC
    have hVCq_deg : (VC - q).natDegree ≤ A - s - 1 := by
      have h1 := natDegree_sub_le VC q
      rw [hVC_deg] at h1 hq_lt_VC
      omega
    have hq_agree_le : (S.filter fun x => q.eval x = g x).card ≤ A - s - 1 := by
      refine (Finset.card_le_card ?_).trans
        ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans hVCq_deg))
      intro x hx
      rw [Finset.mem_filter] at hx
      rw [Multiset.mem_toFinset, mem_roots hVCq_ne, IsRoot.def, eval_sub]
      exact sub_eq_zero.mpr hx.2.symm
    omega
  have hsub_bad : Finset.univ.image γ ⊆ scalarBadChallenges L k A s f g := by
    intro α hα
    rcases Finset.mem_image.mp hα with ⟨i, _, rfl⟩
    exact hbad i
  have hm_le_bad : m ≤ (scalarBadChallenges L k A s f g).card := by
    calc
      m = (Finset.univ.image γ).card := by
        rw [Finset.card_image_of_injective _ hγ_inj, Finset.card_univ, Fintype.card_fin]
      _ ≤ (scalarBadChallenges L k A s f g).card := Finset.card_le_card hsub_bad
  have hq_pos : (0 : ℝ) < (Fintype.card F : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card F)
  have hbound : (m : ℝ) ≤ ε * (Fintype.card F : ℝ) :=
    le_trans (Nat.cast_le.mpr hm_le_bad) (herr f g)
  exact (div_le_iff₀ hq_pos).mpr hbound

/-- Proposition 6.2: without agreement loss, affine combiners still incur the
displayed worst-case error. Thus the one-coordinate relaxation in Theorem 1.1
is necessary for its small-error guarantee. -/
theorem affineMCAErrorBound_zero_loss_lower [Fintype F] [DecidableEq F]
    (L : Finset F) (k A : ℕ) (hk : 1 ≤ k) (hA0 : 1 ≤ A) (hAn : A ≤ L.card)
    (hAk : k < A) (ε : ℝ)
    (herr : affineMCAErrorBound L k A 0 ε) :
    (((L.card : ℝ) - (A : ℝ) + 1) * ((Fintype.card F : ℝ) - 1)) /
      (Fintype.card F : ℝ) ^ 2 ≤ ε := by
  classical
  have hCsize_le : A - 1 ≤ L.card := by omega
  obtain ⟨C, hCL, hCcard⟩ := Finset.exists_subset_card_eq hCsize_le
  let f : F → F := fun _ => 0
  let g : F → F := fun x => if x ∈ C then 0 else 1
  let mkPair : {z // z ∈ L \ C} × {β : F // β ≠ 0} → F × F := fun p =>
    (-(p.2.1 * p.1.1), p.2.1)
  have hmk_inj : Function.Injective mkPair := by
    intro ⟨z1, β1⟩ ⟨z2, β2⟩ hEq
    have hβ : β1.1 = β2.1 := congrArg Prod.snd hEq
    have hα : -(β1.1 * z1.1) = -(β2.1 * z2.1) := congrArg Prod.fst hEq
    rw [hβ, neg_inj] at hα
    have hz : z1.1 = z2.1 := mul_left_cancel₀ β2.2 hα
    exact Prod.ext (Subtype.ext hz) (Subtype.ext hβ)
  have hbad : ∀ p : {z // z ∈ L \ C} × {β : F // β ≠ 0},
      mkPair p ∈ affineBadChallenges L k A 0 f g := by
    intro ⟨⟨z, hz⟩, ⟨β, hβ⟩⟩
    have hzL : z ∈ L := (Finset.mem_sdiff.mp hz).1
    have hzC : z ∉ C := (Finset.mem_sdiff.mp hz).2
    rw [affineBadChallenges, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    intro hmca
    have hagree_sub : insert z C ⊆ affineAgreementSet L f g (-(β * z)) β 0 := by
      intro x hx
      rw [affineAgreementSet, polyAgreementSet, Finset.mem_filter]
      rcases Finset.mem_insert.mp hx with rfl | hxC
      · refine ⟨hzL, ?_⟩
        simp only [affineWord, f, eval_zero]
        ring
      · refine ⟨hCL hxC, ?_⟩
        simp only [affineWord, f, g, hxC, ite_true, mul_zero, add_zero, eval_zero]
    have hins_card : (insert z C).card = A := by
      rw [Finset.card_insert_of_notMem hzC, hCcard]
      omega
    have hS_ge : A ≤ (affineAgreementSet L f g (-(β * z)) β 0).card := by
      rw [← hins_card]
      exact Finset.card_le_card hagree_sub
    have h0deg : (0 : Polynomial F).natDegree < k := by
      rw [natDegree_zero]; omega
    obtain ⟨_p, q, _hpdeg, hXqdeg, _hPeq, hloss⟩ := hmca 0 h0deg hS_ge
    have hall_agree : ∀ x ∈ insert z C, q.eval x = g x := by
      intro x hx
      by_contra hne
      have hloss0 : ((affineAgreementSet L f g (-(β * z)) β 0).filter
          fun y => _p.eval y ≠ f y ∨ q.eval y ≠ g y).card ≤ 0 := by
        convert hloss
      have hmem : x ∈ (affineAgreementSet L f g (-(β * z)) β 0).filter
          fun y => _p.eval y ≠ f y ∨ q.eval y ≠ g y := by
        rw [Finset.mem_filter]
        exact ⟨hagree_sub hx, Or.inr hne⟩
      have hpos : 0 < ((affineAgreementSet L f g (-(β * z)) β 0).filter
          fun y => _p.eval y ≠ f y ∨ q.eval y ≠ g y).card :=
        Finset.card_pos.mpr ⟨x, hmem⟩
      omega
    have hq0 : q = 0 := by
      by_contra hqne
      have hqdeg : q.natDegree < A - 1 := by
        rw [natDegree_mul X_ne_zero hqne, natDegree_X] at hXqdeg
        omega
      have hC_le : C.card ≤ q.natDegree := by
        refine (Finset.card_le_card ?_).trans
          ((Multiset.toFinset_card_le _).trans (card_roots' q))
        intro x hxC
        rw [Multiset.mem_toFinset, mem_roots hqne, IsRoot.def]
        have hqx := hall_agree x (Finset.mem_insert_of_mem hxC)
        simpa [g, hxC] using hqx
      omega
    have hqz := hall_agree z (Finset.mem_insert_self z C)
    simp only [hq0, eval_zero, g, hzC, ite_false] at hqz
    exact zero_ne_one hqz
  have hsub_bad : Finset.univ.image mkPair ⊆ affineBadChallenges L k A 0 f g := by
    intro c hc
    rcases Finset.mem_image.mp hc with ⟨p, _, rfl⟩
    exact hbad p
  have hcard_image : (Finset.univ.image mkPair).card =
      (L.card - A + 1) * (Fintype.card F - 1) := by
    rw [Finset.card_image_of_injective _ hmk_inj, Finset.card_univ, Fintype.card_prod,
      Fintype.card_coe, Fintype.card_subtype_compl, Fintype.card_subtype_eq,
      Finset.card_sdiff, Finset.inter_eq_left.mpr hCL, hCcard]
    congr 1
    omega
  have hcount_le : (L.card - A + 1) * (Fintype.card F - 1) ≤
      (affineBadChallenges L k A 0 f g).card := by
    rw [← hcard_image]
    exact Finset.card_le_card hsub_bad
  have hq1 : 1 ≤ Fintype.card F := Fintype.card_pos
  have hq_pos : (0 : ℝ) < (Fintype.card F : ℝ) ^ 2 := by
    have : (0 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast hq1
    positivity
  have hbound : (((L.card : ℝ) - (A : ℝ) + 1) * ((Fintype.card F : ℝ) - 1)) ≤
      ε * (Fintype.card F : ℝ) ^ 2 := by
    have hcast : (((L.card - A + 1) * (Fintype.card F - 1) : ℕ) : ℝ) ≤
        ((affineBadChallenges L k A 0 f g).card : ℝ) :=
      Nat.cast_le.mpr hcount_le
    push_cast [Nat.cast_sub hAn, Nat.cast_sub hq1] at hcast
    exact hcast.trans (herr f g)
  exact (div_le_iff₀ hq_pos).mpr hbound

end AffineCombiners

end RsProximity
