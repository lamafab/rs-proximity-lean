# Theorems

Index of formal results in `RsProximity`. Every theorem in the first two sections is proved using only Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`); only the open conjectures in the final section use `sorry`.

## Main Theorems

### Folding ([Fold.lean](RsProximity/Fold.lean))

- **Canonical fold decomposition:** Every polynomial has a canonical base-`foldQ` decomposition into two half-degree components.<br>
  `exists_fold_decomp`

- **Fold-word evaluation consistency:** Folding a polynomial's evaluation table matches evaluating the folded polynomial $p_0 + c p_1$.<br>
  `foldWord_eval`

### Correlated Agreement ([CorrelatedAgreement.lean](RsProximity/CorrelatedAgreement.lean))

- **Proximity-gap dichotomy:** Assuming line correlated agreement, the close-challenge fraction is either at most $\varepsilon$ or exactly $1$.<br>
  `closeLineFraction_le_or_eq_one`

- **Fold correlated agreement:** Two distinct close folds imply that the original word is $2\delta$-close to $\mathrm{RS}[L, 2k]$.<br>
  `fold_correlated_agreement`

### List Decoding ([ListDecoding.lean](RsProximity/ListDecoding.lean))

- **Unique decoding:** Reed-Solomon codes are uniquely decodable at radius at most $(1 - k/n)/2$.<br>
  `rsListDecodable_one_of_le_uniqueDecodingRadius`

- **Johnson bound:** Reed-Solomon codes are $(\delta, n^2)$-list decodable up to the Johnson radius $1 - \sqrt{k/n}$ (via combinatorial double-counting, giving list size $\le n$).<br>
  `rsListDecodable_upTo_johnsonRadius`

- **Capacity obstruction (Elias):** Finite-field packing rules out small list sizes above the list-decoding capacity radius.<br>
  `not_rsListDecodable_above_capacity`

### Line Correlated Agreement (BCIKS)

- **Unique-decoding regime (Theorem 4.1):** Affine lines satisfy $(\delta, n/q)$-correlated agreement for every $\delta \le (1 - k/n)/2$.<br>
  `lineCorrelatedAgreement_upTo_uniqueDecodingRadius` in [BCIKS/UniqueDecodingCA.lean](RsProximity/BCIKS/UniqueDecodingCA.lean)

- **Johnson regime (Theorem 1.4):** Affine lines satisfy correlated agreement for every $\delta < 1 - \sqrt{k/n}$ with error $k^2 / ((2\eta)^7 q)$, where $\eta = \min(1 - \sqrt{\rho} - \delta, \sqrt{\rho}/20)$.<br>
  `lineCorrelatedAgreement_upTo_johnsonRadius` in [BCIKS/JohnsonCA.lean](RsProximity/BCIKS/JohnsonCA.lean)

### Crites-Stewart Reduction ([CritesStewartReduction.lean](RsProximity/CritesStewartReduction.lean))

- **Correlated agreement to list decodability:** Reduces line correlated agreement at degree $k$ to list decodability at degree $k + 1$, with an explicit list-size bound.<br>
  `rsListDecodable_of_lineCorrelatedAgreement`

### Affine Combiners and MCA ([AffineCombiners.lean](RsProximity/AffineCombiners.lean))

- **Affine MCA error bound (CWYZ Theorem 1.1):** With $s = 1$ coordinate of agreement loss and $\rho = (k - 1)/n$, bounds affine MCA error by $4/(\eta q) + 2^{14} n^2 / (\rho^3 \eta^{10} q^2)$ at the Johnson-slack threshold.<br>
  `affineMCAErrorBound_of_johnson_slack`

- **Scalar combiner lower bound (Proposition 6.1):** Establishes the $(1 + \lfloor (n - A)/(s + 1) \rfloor)/q$ lower bound, capturing the worst-case $\Omega(n/q)$ barrier for scalar combiners.<br>
  `scalarMCAErrorBound_lower`

- **Zero-loss affine lower bound (Proposition 6.2):** With $s = 0$, gives the lower bound $(n - A + 1)(q - 1)/q^2$, showing why Theorem 1.1 requires one coordinate of agreement loss.<br>
  `affineMCAErrorBound_zero_loss_lower`

## Core Internal Theorems

Public algebraic and geometric building blocks in `namespace RsProximity`, directly importable from `RsProximity.BCIKS.*` and `RsProximity.AffineMCA.*`.

### BCIKS Proof Engine

- **Polishchuk-Spielman bivariate quotient (Lemma 4.3 / Appendix D):** Degree-bounded bivariate division in $F[Z][X]$ via resultants.<br>
  `polishchuk_spielman` in [BCIKS/PolishchukSpielman.lean](RsProximity/BCIKS/PolishchukSpielman.lean)

- **Homogeneous Cramer's rule over $F[Z]$:** A polynomial matrix with vanishing full minors has a nonzero polynomial kernel vector with bounded coordinate degrees.<br>
  `exists_poly_kernel_deg_le` in [BCIKS/UniqueDecodingCA.lean](RsProximity/BCIKS/UniqueDecodingCA.lean)

- **Guruswami-Sudan trivariate interpolation (Claim 5.4 / Appendix B):** Constructs a nonzero multiplicity-$m$ interpolant $Q(X, Y, Z)$ with bounded $Y$- and $(Y, Z)$-degrees, and proves its vanishing along close challenge polynomials.<br>
  `exists_gs_interpolant`, `evalY_evalZ_eq_zero_of_mult` in [BCIKS/GuruswamiSudan.lean](RsProximity/BCIKS/GuruswamiSudan.lean)

- **Regular-ring evaluation bound and weighted Hensel lift (Lemma A.1, Claim A.2):** Evaluation-vanishing bound in `RegRing M = F[Z][T]/(M)` and truncated weighted Hensel lifting unified over characteristic powers $q_0$.<br>
  `reg_eq_zero_of_card_eval_gt`, `linear_hensel_lift`, `higher_hensel_lift` in [BCIKS/HenselWeight.lean](RsProximity/BCIKS/HenselWeight.lean)

- **Parameterized Johnson-regime theorems (Theorems 5.1 and 5.2):** Multiplicity-$m$ threshold bound and explicit slack-$\eta$ bound feeding directly into Theorem 1.4.<br>
  `bciks_theorem_5_1`, `bciks_theorem_5_2` in [BCIKS/JohnsonCA.lean](RsProximity/BCIKS/JohnsonCA.lean)

### Affine MCA Proof Engine

- **Trivariate interpolation, Frobenius reduction, and persistent pairs (Lemmas 3.2, 4.2-4.5):** Constructs the $F$-linear interpolant $Q(X, Y, Z)$, reduces factors via finite-field Frobenius with $|E| \le D^2$, and bounds persistent pairs by $|P| \le \ell \cdot \max(q, \binom{n}{2})$.<br>
  `exists_affine_interpolant`, `exists_affine_factorization`, `card_persistent_exceptional_le` in [AffineMCA/Interpolation.lean](RsProximity/AffineMCA/Interpolation.lean)

- **Plane-curve function field geometry:** Dedekind-domain product formula on $K(C)$ (via Smith normal form and infinity involution), additive curve height $H_C$, and DVR Sylvester nullity bound on common zeros in $K(C)[V]$.<br>
  `PlaneCurveData.product_formula`, `PlaneCurveData.sum_common_roots_le_of_coprime` in [AffineMCA/CurveField.lean](RsProximity/AffineMCA/CurveField.lean)

- **Hensel pullback and nonpersistent curve counting (Lemmas 3.11, 4.7):** Power-series Hensel pullback with $V$-degree refinement, proving $|N| \le 4 d^2 M^2 D^3 (n / (A - B))^2$.<br>
  `card_nonpersistent_exceptional_le` in [AffineMCA/CurveCount.lean](RsProximity/AffineMCA/CurveCount.lean)

## Open Conjectures (`sorry`)

Prime-field capacity-regime conjectures in [ResearchDirection.lean](RsProximity/ResearchDirection.lean), intentionally stated with `sorry` (extension-field variants are not yet formalized):

- **List decoding up to capacity:** Reed-Solomon list decoding extends up to capacity with polynomially bounded lists.<br>
  `rsListDecodable_upTo_listDecodingCapacity`

- **Line correlated agreement up to capacity:** Line correlated agreement extends up to capacity with the displayed error bound.<br>
  `lineCorrelatedAgreement_upTo_listDecodingCapacity`

- **Mutual correlated agreement up to capacity:** Power-generator batching satisfies mutual correlated agreement up to capacity.<br>
  `mutualCorrelatedAgreement_upTo_listDecodingCapacity`
