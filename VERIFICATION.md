# Verification record

## Revisions and scope

| Component | Revision |
| --- | --- |
| GLN base | [9924a353b78b2920c20fdf585ae0e302d6206451](https://github.com/constantterm/gln/commit/9924a353b78b2920c20fdf585ae0e302d6206451) |
| Contribution | [a933cfeafcd351542bb23d43627105f50fbab913](https://github.com/Droptops/gln/commit/a933cfeafcd351542bb23d43627105f50fbab913) |
| Mathlib | [d13f23b723b8a846827a245b89c10fc7d3f11612](https://github.com/leanprover-community/mathlib4/commit/d13f23b723b8a846827a245b89c10fc7d3f11612) |
| Lean | 4.34.1, commit `5045d0056413266e57c625dcd7c365b10e377c52`, x86_64 Windows |

All 13 entries in the input SHA-256 manifest matched. The arXiv source and the source in the reproducibility package were byte-identical. The two input PDFs had different file hashes, with matching extracted text and rendered pages. The [three original hashes](provenance/originals.sha256) refer to those inputs before revision.

The [earlier draft](https://github.com/Droptops/sharper-block-permutation-codes/tree/3c9871a5942273eb7b4a68698629ff9d32df9433) documents the submitted GLN patch. Its target has the original file as an exact prefix and adds 220 lines. None of those lines introduces a proof placeholder or axiom. The current paper gives a further bound in a separate proof. The patch is unchanged.

## The preprint refinement

The [standalone proof](QuarterBound.lean) and [extension with the original upstream imports](checks/GLNWithQuarter.lean) prove the ball bound, the existence theorem, and the exact gain over PR #150. Both checks give only `propext`, `Classical.choice`, and `Quot.sound`. See the [standalone log](logs/quarter-lean.log) and [full-import log](logs/full-quarter.log).

The examples recover the size condition of the patch for all $n\ge 2$ and instantiate the new theorem at zero blocks and at one block of size 16 and 256. The [eight exact checks](logs/exact-quarters.txt) compare the new guarantee to the ratio of the group size to the closed ball size. For each ratio they check that the next integer power of two above it is too large for that ratio. Those controls say nothing about the maximum size of an arbitrary code.

After building the prerequisite as shown below, run the following within the same GLN environment.

```sh
lean -j2 -DautoImplicit=false -Dlinter.all=false "$note/checks/GLNWithQuarter.lean"
```

The optimized real-valued expression and the factorial-moment argument are paper proofs. The Lean theorem checks the integer power of two using the weight $m/2$ and the upper bound $e^2\le 8$.

## Submitted patch and baseline checks

| Check | Evidence |
| --- | --- |
| Standalone proof | [Axioms of the two public results](logs/BlockPermutationCode.log) |
| Combined, narrower-import harness | [Output](logs/GLNIntegratedCheck.log), including the existing unused section variable in `expect_update` |
| Full-import GLN prerequisite, original target and patched target | [Build record](logs/modules.txt) |
| Imported statements, old signature derived from new, zero blocks, full index bound at 256 symbols | [Compatibility source](checks/Compatibility.lean) and [compiler output](logs/compatibility.log) |
| Three isolated original uses of `exists_perms`, with GLN's actual `Bits` | Same compatibility check, with the surrounding hypotheses restated |
| Negative control | Replacing the singleton index in the zero-block theorem by `Fin 2` left the impossible size goal [False](logs/negative.log). The positive file separately proves the failure of this size condition. |
| Original finite tests | [29,924 arrangements](logs/counts.txt) |
| Independent finite checks | [348,102 ordered pairs](logs/boundary.txt), plus inclusion–exclusion and convolution for 256 symbols and 0–3 blocks |
| Paper | Four pages built with pdfLaTeX. A separate two-pass build from the single-file source archive matched all four pages in text and rendering. |

The original and both new results in the imported module use exactly `propext`, `Classical.choice`, and `Quot.sound`. These reports cover the specified declarations. The formal proof uses exponential moments. Section 2 of the paper gives an independent factorial-moment argument.

The finite experiments have different units. The first enumerates one arrangement at a time. The second varies both centers and comparison words in small groups. At 256 symbols the latter uses exact counts, with no enumeration of the full symmetric group. A pair differing in exactly two of four coordinates is rejected. A pair differing in three is accepted.

## Reproduce with upstream imports

Run in a new directory beside a checkout of this repository. These POSIX shell commands use the pinned contribution, the original GLN files, and the exact Lean options for the affected namespace. The output directory is local to this check. Set the path separator in `LEAN_PATH` to `;` on Windows.

```sh
set -eu
note="$PWD/sharper-block-permutation-codes"
git clone --depth 1 --branch sharper-block-permutation-codes https://github.com/Droptops/gln.git gln-check
cd gln-check
test "$(git rev-parse HEAD)" = a933cfeafcd351542bb23d43627105f50fbab913
lake exe cache get
out="$PWD/.lake/block-check"
export LEAN_PATH="$out:$(lake env printenv LEAN_PATH)"
build () {
    mkdir -p "$out/$(dirname "$1")"
    lean -j4 -DautoImplicit=false -Dlinter.all=false -o "$out/$1.olean" "$1.lean"
}
build GaussianModel/MaassForms/HardSubspace/Permutations/PermutationCode
build GaussianModel/MaassForms/HardSubspace/SeparatingFlags/Mixing/PermutationCode
build GaussianModel/MaassForms/HardSubspace/Letters
cp "$note/checks/Compatibility.lean" "$out/Compatibility.lean"
(cd "$out" && lean -j3 -DautoImplicit=false -Dlinter.all=false Compatibility.lean)
```

For the baseline, check out the GLN base in a separate fresh checkout and run the first two module builds there. To verify the patch independently, run `git apply --check` and `git apply` on `gln/gln-permutation-code.patch` at that base and compare the resulting file to the included `gln/PermutationCode.lean` with LF line endings.

## Downstream compilation

All three unchanged GLN files that call `exists_perms` compiled against the patch at `a933cfeaf`. Their dependency sets overlap. Together they required **1,194 distinct GLN modules**, including the patched module. This check covers those dependencies and callers only. It excludes unrelated targets and the preprint-only extension.

| GLN module | GLN modules including dependencies and self | Caller |
| --- | ---: | --- |
| `GaussianModel.Ramanujan.HardFields.Flags` | 1,133 | `Witnesses.exists_isHard` |
| `GaussianModel.AllRanks.Code.Hard` | 1,174 | `isHard_of_separating` |
| `GaussianModel.SteinbergForms.Descent.Transport.HardFlags.SeparatingFlags` | 1,164 | `frequently_wide` |

The [build log](logs/downstream.tsv) lists one row per module in dependency order. All exits were zero. We checked the LF-normalized sources against the contribution commit, checked the nine dependency revisions, and rechecked the hashes of the compiled outputs at the end. The output hashes identify this build and can vary across environments. The two [documentation warnings](logs/downstream-warnings.txt) come from unchanged upstream files.

The [combined import check](checks/DownstreamImports.lean) loaded all three modules together. The [six axiom reports](logs/imports.log) cover the old theorem, the two declarations added by the patch, and the three existing callers. Each reports only `propext`, `Classical.choice`, and `Quot.sound`.

For the local run, each source was passed to Lean with the options in the `build` function above, using `-j3` for the remaining modules. The following reproduces the check serially in the same shell and GLN checkout. Allow several hours for a cold build. The first three modules have already been built above.

```sh
tail -n +2 "$note/logs/downstream.tsv" | cut -f1 | tr . / | while read -r path
do
    case "$path" in
        GaussianModel/MaassForms/HardSubspace/Permutations/PermutationCode|\
        GaussianModel/MaassForms/HardSubspace/SeparatingFlags/Mixing/PermutationCode|\
        GaussianModel/MaassForms/HardSubspace/Letters) continue ;;
    esac
    mkdir -p "$out/$(dirname "$path")"
    lean -j3 -DautoImplicit=false -Dlinter.all=false -o "$out/$path.olean" "$path.lean"
done
cp "$note/checks/DownstreamImports.lean" "$out/DownstreamImports.lean"
(cd "$out" && lean -j3 -DautoImplicit=false -Dlinter.all=false DownstreamImports.lean)
```

Alternatively, Lake can target the three consumer modules directly.

```sh
lake build +GaussianModel.Ramanujan.HardFields.Flags \
  +GaussianModel.AllRanks.Code.Hard \
  +GaussianModel.SteinbergForms.Descent.Transport.HardFlags.SeparatingFlags
```

All three sites still invoke the old statement. For example, `Ramanujan/HardFields/Flags.lean` also uses a separate `3 ≤ n` hypothesis in `question_le`. Changing the packing lemma alone does not change this use.
