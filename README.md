# RS Proximity Research

A personal study of Reed–Solomon codes, list decoding, proximity gaps, and correlated agreement, with a focus toward their role in FRI-based proof systems. The repository contains Lean 4/Mathlib formalizations, reference papers, and visual notes.

This study is based on [*Proximity Gaps for Reed–Solomon Codes*](assets/Proximity-Gaps-for-RS-Codes.pdf) by Ben-Sasson et al., [*On Reed–Solomon Proximity Gaps Conjectures*](assets/On-RS-Proximity-Gaps-Conjectures.pdf) by Crites and Stewart, and [*Affine Combiners for Reed–Solomon Proximity Gaps*](assets/Affine-Combiners-for-RS-Proximity-Gaps.pdf) by Chiesa et al., all included in `assets/`.

All main literature theorems in the library are formally proved in Lean 4/Mathlib, and only the open capacity-regime conjectures in `RsProximity/ResearchDirection.lean` are stated with `sorry`.

## Theorems

The modules of the main literature theorems:

- `RsProximity.Fold`: Characteristic-2 folding and canonical polynomial decomposition.
- `RsProximity.CorrelatedAgreement`: Line correlated agreement framework and the FRI fold kernel.
- `RsProximity.ListDecoding`: Unique decoding, Johnson-radius list decoding, and the capacity obstruction.
- `RsProximity.BCIKS.UniqueDecodingCA`: Line correlated agreement up to the unique decoding radius.
- `RsProximity.BCIKS.JohnsonCA`: Line correlated agreement up to the Johnson radius.
- `RsProximity.CritesStewartReduction`: Reduction from line correlated agreement to list decodability.
- `RsProximity.AffineCombiners`: Affine and scalar mutual correlated agreement bounds and separations.

See [THEOREMS.md](THEOREMS.md) for full statements, publicly importable proof-engine theorems (`RsProximity.BCIKS.*`, `RsProximity.AffineMCA.*`), and the open conjectures (`RsProximity.ResearchDirection`).

## Infographs

### Reed–Solomon codes

Reed–Solomon codes represent low-degree polynomials by their evaluations on a domain. A simple root-counting argument bounds how many positions two distinct codewords can share, giving the distance guarantees used in error correction and proximity testing.

[![Reed–Solomon codes](assets/00_reed-solomon.png)](assets/00_reed-solomon.png)

### List decoding

List decoding asks how many codewords lie within a chosen proximity radius of an arbitrary received word. Below half the minimum distance there is at most one candidate; beyond that radius, the Johnson and capacity bounds describe the trade-off between error tolerance and candidate-list size.

[![List decoding](assets/01_list-decoding.png)](assets/01_list-decoding.png)

### Proximity gaps via correlated agreement

Correlated agreement explains how random affine combinations reveal shared low-degree structure in the original words. If enough combinations are close to the code, both original words must agree with codewords on one large shared subdomain; otherwise, at most an `epsilon`-fraction of challenges can produce close combinations.

[![Proximity gaps via correlated agreement](assets/02_correlated-agreement.png)](assets/02_correlated-agreement.png)
