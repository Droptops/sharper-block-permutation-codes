# Sharper Block-Preserving Permutation Codes: A Lean-Checked Strengthening of the GLN Separation Lemma

**Manny Villegas** · Research draft for author review · 29 December 2026

[Read the four-page paper](paper/sharper-block-permutation-codes.pdf) · [LaTeX](paper/main.tex) · [Lean proof](BlockPermutationCode.lean) · [GLN pull request #150](https://github.com/constantterm/gln/pull/150) · [Verification record](VERIFICATION.md)

## Result

Let $m=2^{4n}$ be the alphabet size, $r$ the number of blocks, and $N=rm$ the total number of positions. Each permutation maps $(i,x)$ to $(i,p_i(x))$. Distinct codewords differ on **strictly more than half** of all positions.

| Result | Sufficient parameter | Smallest alphabet covered | Guaranteed number of codewords |
| --- | ---: | ---: | ---: |
| GLN `Mixing.exists_perms` | $n\ge 3$ | 4,096 | $2^{nN}$ |
| `Mixing.BlockPermutationCode.exists_perms_sharp` | $n\ge 2$ | 256 | $2^{(2n-2)N}$ |

The gain in the exponent on the common range is $(n-2)N$. For zero blocks the unique empty permutation forms a one-word code. These are sufficient conditions. The proof does not establish an optimal alphabet size or code size.

## What changes in GLN

The [original lemma](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/MaassForms/HardSubspace/SeparatingFlags/Mixing/PermutationCode.lean#L18-L32) bounds the neighborhood using all functions. Counting subsets on which two permutations agree gives a smaller upper bound within the product of symmetric groups. The patch then applies [the GLN authors' existing greedy lemma](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/MaassForms/HardSubspace/Permutations/PermutationCode.lean#L7-L22).

The [submitted diff](gln/gln-permutation-code.patch) appends a namespace to one file. The old statement, its proof, and its consumers are unchanged. No assertion about downstream parameter reductions or the broader Langlands program follows here. See [the patched file](gln/PermutationCode.lean) and [the exact contribution commit](https://github.com/Droptops/gln/commit/a933cfeafcd351542bb23d43627105f50fbab913).

## Reproduce the results

Python 3.9 or newer suffices for the finite checks. Run from the repository root with assertions enabled.

```sh
python experiments/verify_counts.py
python experiments/boundary.py
```

The first script enumerates 29,924 arrangements over ten configurations. The second checks every ordered pair in smaller groups, tests the strict cutoff, and computes the actual ball sizes at $m=256$ by exact integer arithmetic.

For Lean, install [elan](https://github.com/leanprover/elan) and Git. The project pins Lean 4.34.1 and all nine dependencies. Fetching Mathlib's cache needs network access and several GB of disk space.

```sh
lake exe cache get
lake env lean BlockPermutationCode.lean
lake env lean checks/GLNIntegratedCheck.lean
```

The combined harness uses narrower imports and can emit the existing unused-section-variable warning on `expect_update`. For the original GLN imports, the caller probes, and full downstream targets see [VERIFICATION.md](VERIFICATION.md).

To build the paper use TeX Live with pdfLaTeX and latexmk.

```sh
cd paper
latexmk -norc -pdf -interaction=nonstopmode -halt-on-error main.tex
```

## Credit and scope

The paper cites the anonymous authors of [constantterm/gln](https://github.com/constantterm/gln), the fixed-point identity of Boston et al. as presented by Cameron, and classical permutation-code packing. The author's [Five-Cell randomized search paper, version 2](https://github.com/Droptops/five-cell-theorem/releases/tag/search-v2) motivated the question. Its theorems are independent of this proof. See [references and attribution](REFERENCES.md) and [terms for GLN material](gln/LICENSE).

ChatGPT and Codex assisted with the derivation, formalization, literature review, testing, and drafting. Gemini Neon reviewed public GLN call sites. DeepSeek reviewed the verification plan and proof. The draft is awaiting author review. A pull request is a proposal. This repository makes no claim of peer review, upstream acceptance, or an arXiv or Zenodo identifier.
