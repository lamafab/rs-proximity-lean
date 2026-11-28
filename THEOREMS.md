# Theorems

Central index of formal results in `RsProximity`. Every declaration in the first two sections is fully proved with standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`); only the open research conjectures in the final section use `sorry`. Routine helper lemmas are documented near their Lean declarations.

## Main Theorems

- **Folding** (`RsProximity/Fold.lean`)
  - `exists_fold_decomp`: Every polynomial has a canonical base-`foldQ` decomposition into two components with appropriately halved degrees.
  - `foldWord_eval`: Folding a polynomial's evaluation table agrees with evaluating the folded polynomial `p₀ + c * p₁`.

- **Correlated agreement** (`RsProximity/CorrelatedAgreement.lean`)
  - `closeLineFraction_le_or_eq_one`: Assuming line correlated agreement, the close-challenge fraction is either at most `ε` or exactly `1`.
  - `fold_correlated_agreement`: Two distinct close folds imply that the original word is `2δ`-close to `RS[L, 2k]`.

- **List decoding** (`RsProximity/ListDecoding.lean`)
  - `rsListDecodable_one_of_le_uniqueDecodingRadius`: Reed–Solomon codes are uniquely decodable at radius at most `(1 - k/n) / 2`.
  - `rsListDecodable_upTo_johnsonRadius`: Reed–Solomon codes are `(δ, n²)`-list decodable up to the Johnson radius `1 - √(k/n)` (via combinatorial double-counting, giving list size `≤ n`).
  - `not_rsListDecodable_above_capacity`: Finite-field packing obstruction (Elias) ruling out small list sizes above the capacity radius.

- **Line correlated agreement (BCIKS)** (`RsProximity/BCIKS/UniqueDecodingCA.lean`, `RsProximity/BCIKS/JohnsonCA.lean`)
  - `lineCorrelatedAgreement_upTo_uniqueDecodingRadius` (`BCIKS/UniqueDecodingCA.lean`, BCIKS Theorem 4.1): For `δ ≤ (1 - k/n) / 2`, affine lines satisfy `(δ, n/q)`-correlated agreement.
  - `bciks_theorem_5_1` (`BCIKS/JohnsonCA.lean`, BCIKS Theorem 5.1): For `m ≥ 3` and `δ ≤ 1 - √ρ - √ρ/(2m)`, more than `(1 + 1/(2m))⁷ m⁷ n² / (3ρ^(3/2))` close line challenges imply correlated agreement.
  - `bciks_theorem_5_2` (`BCIKS/JohnsonCA.lean`, BCIKS Theorem 5.2): For `0 < η ≤ √ρ/20` and `δ ≤ 1 - √ρ - η`, affine lines satisfy `(δ, k² / ((2η)⁷ q))`-correlated agreement.
  - `lineCorrelatedAgreement_upTo_johnsonRadius` (`BCIKS/JohnsonCA.lean`, BCIKS Theorem 1.4): For any `δ < 1 - √(k/n)`, affine lines satisfy correlated agreement with explicit error `k² / ((2 min(1 - √ρ - δ, √ρ/20))⁷ q)`.

- **Crites–Stewart reduction** (`RsProximity/CritesStewartReduction.lean`)
  - `rsListDecodable_of_lineCorrelatedAgreement`: Reduces line correlated agreement at degree `k` to list decodability at degree `k + 1`, with an explicit list-size bound.

- **Affine combiners and mutual correlated agreement** (`RsProximity/AffineCombiners.lean`)
  - `affineMCAErrorBound_of_johnson_slack` (CWYZ Theorem 1.1): With `s = 1` and `ρ = (k - 1)/n`, bounds affine MCA error by `4/(ηq) + 2^14 n² / (ρ³ η¹⁰ q²)` at the Johnson-slack threshold.
  - `scalarMCAErrorBound_lower` (Proposition 6.1): Gives the scalar-combiner lower bound `(1 + floor((n - A)/(s + 1))) / q`, establishing the worst-case `Ω(n/q)` barrier.
  - `affineMCAErrorBound_zero_loss_lower` (Proposition 6.2): With `s = 0`, gives the lower bound `(n - A + 1)(q - 1) / q²`, showing why Theorem 1.1 requires one coordinate of agreement loss.

## Core Internal Theorems

These algebraic and geometric building blocks live under `RsProximity/BCIKS/` and `RsProximity/AffineMCA/`. All listed declarations are public in `namespace RsProximity` and can be imported directly via their module paths.

- **BCIKS proof engine** (`RsProximity/BCIKS/`)
  - `polishchuk_spielman` (`BCIKS/PolishchukSpielman.lean`, BCIKS Lemma 4.3 / Appendix D): Degree-bounded Polishchuk–Spielman bivariate quotient lemma in `F[Z][X]` via resultants.
  - `exists_poly_kernel_deg_le` (`BCIKS/UniqueDecodingCA.lean`): Homogeneous Cramer's rule over `F[Z]`; a polynomial matrix with vanishing full minors has a nonzero polynomial kernel vector with bounded coordinate degrees.
  - `exists_gs_interpolant` (`BCIKS/GuruswamiSudan.lean`, BCIKS Claim 5.4 / Appendix B): Nonzero trivariate interpolant `Q(X, Y, Z)` of multiplicity `m ≥ 3` with `deg_Y Q ≤ m/√ρ` and `degYZ Q < (m + 1/2)³ n / (6√ρ)`.
  - `evalY_evalZ_eq_zero_of_mult` (`BCIKS/GuruswamiSudan.lean`): Guruswami–Sudan Step 2 multiplicity-vanishing lemma along close challenge polynomials.
  - `reg_eq_zero_of_card_eval_gt` (`BCIKS/HenselWeight.lean`, BCIKS Lemma A.1): Evaluation-vanishing degree bound in the regular ring `RegRing M = F[Z][T]/(M)`.
  - `linear_hensel_lift`, `higher_hensel_lift` (`BCIKS/HenselWeight.lean`, BCIKS Claim A.2): Partition-free truncated weighted Hensel lifting unified over characteristic powers `q₀`.

- **Affine MCA proof engine** (`RsProximity/AffineMCA/`)
  - `exists_affine_interpolant` (`AffineMCA/Interpolation.lean`, CWYZ Lemma 4.2): `F`-linear trivariate `F[X][Y][Z]` interpolation with multiplicity `m`, `deg_{1,1,d} Q < mA`, and `1 ≤ deg_Z Q ≤ M`.
  - `exists_affine_factorization` (`AffineMCA/Interpolation.lean`, CWYZ Lemma 4.3): UFD factorization, finite-field Frobenius reduction `Qᵢ(X^{eᵢ}, Y^{eᵢ}, Z) = Rᵢ(X, Y, Z)^{eᵢ}`, and excluded-pair bound `|E| ≤ D²`.
  - `card_persistent_exceptional_le` (`AffineMCA/Interpolation.lean`, CWYZ Lemmas 3.2, 4.4, 4.5): Combinatorial Johnson bound and persistent-pair bound `|P| ≤ ℓ · max(q, n.choose 2)`.
  - `PlaneCurveData.product_formula` (`AffineMCA/CurveField.lean`): Product formula on the function field `K(C)` of an irreducible separable plane curve over an algebraically closed field `K`, via Smith normal form on `O_C` and the infinity involution.
  - `PlaneCurveData.sum_common_roots_le_of_coprime` (`AffineMCA/CurveField.lean`): Additive curve height `H_C`, point lifting, and DVR Sylvester nullity bound on common zeros of coprime polynomials in `K(C)[V]`.
  - `card_nonpersistent_exceptional_le` (`AffineMCA/CurveCount.lean`, CWYZ Lemmas 3.11, 4.7): Hensel pullback with `V`-degree refinement and nonpersistent-pair bound `|N| ≤ 4 d² M² D³ (n / (A - B))²`.

## Open Conjectures (`sorry`)

All declarations in `RsProximity/ResearchDirection.lean` are open prime-field conjectures intentionally left as `sorry` (their extension-field variants are not yet formalized):

- `rsListDecodable_upTo_listDecodingCapacity`: List decoding extends up to capacity with polynomially bounded lists.
- `lineCorrelatedAgreement_upTo_listDecodingCapacity`: Line correlated agreement extends up to capacity with the displayed error bound.
- `mutualCorrelatedAgreement_upTo_listDecodingCapacity`: Power-generator batching satisfies mutual correlated agreement up to capacity.
