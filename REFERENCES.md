# Attribution and prior work

## Provenance

The authors of [constantterm/gln](https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451) identify the work as anonymous. Their code is distributed under the [Apache License 2.0](gln/LICENSE), reproduced here unchanged.

* [Permutations/PermutationCode.lean](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/MaassForms/HardSubspace/Permutations/PermutationCode.lean) supplies the greedy lemma. The standalone check includes its proof in a separate namespace with a reduced set of section variables.
* [Mixing/PermutationCode.lean](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/MaassForms/HardSubspace/SeparatingFlags/Mixing/PermutationCode.lean) supplies the original comparison. The copy under `gln/` is modified by appending the new namespace. The adjacent patch records the change.
* The combined harness contains the two GLN modules with the imports narrowed and the new proof appended. The compatibility test extracts calls from three GLN modules and restates their surrounding hypotheses. The dependency lockfile reuses GLN's package pins under the standalone package name.
* The GLN license file accompanies GLN material. No publication license for the manuscript is selected here.
* The preprint refinement in [QuarterBound.lean](QuarterBound.lean) uses the same original greedy lemma. [GLNWithQuarter.lean](checks/GLNWithQuarter.lean) extends the patched upstream module for an independent compilation using its original imports. These additions are separate from the upstream pull request.

## Literature and limits of the novelty claim

1. [N. Boston et al., The proportion of fixed-point-free elements of a transitive permutation group](https://doi.org/10.1080/00927879308824728), *Communications in Algebra* 21 (1993), 3259–3275. See also [P. J. Cameron, Polynomial Aspects of Codes, Matroids and Permutation Groups, Corollary 6.3](https://maths.qmul.ac.uk/~pjc/csgnotes/cmpgpoly.pdf#page=57). The shifted fixed-point generating function counts orbits on ordered tuples of distinct points. For a symmetric group it is the truncated exponential. Multiplying one factor per block gives the polynomial used in this note.
2. [M. Tait, A. Vardy and J. Verstraëte, Asymptotic Improvement of the Gilbert-Varshamov Bound on the Size of Permutation Codes](https://arxiv.org/abs/1311.4925), Theorem 1, records the classical bound in a single symmetric group. Its asymptotic improvement for a fixed distance ratio below one half is outside the strict half-distance regime here.
3. [D. H. Smith and R. Montemanni, Permutation codes with specified packing radius](https://doi.org/10.1007/s10623-012-9623-4), *Designs, Codes and Cryptography* 69 (2013), 95–106. This is related work on packing radius. Our argument uses covering by closed neighborhoods of a maximal separated code. Those neighborhoods may overlap.
4. [M. Villegas, Finding five certifying cells in relabelled ring tables](https://github.com/Droptops/five-cell-theorem/releases/tag/search-v2), preprint v2, 15 December 2026. Independent random relabellings in the search problem motivated the present count. The Lean proof imports no result about ring tables.

The contribution is the explicit GLN parameter choice and checked implementation. Neither the fixed-point identity, the greedy method, nor the general idea of counting in a product space is claimed as new. A literature and repository search cannot establish priority over all earlier work.
