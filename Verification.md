# Verification and reproduction

[Main result](Lean/RowBoundary.lean) · [All targets](Lean/PartialResults.lean) · [Joint transcript](Verification.txt) · [Printed statements](KernelStatements.txt) · [Component records](docs/ComponentChecks.tsv)

The project is a pre-release of **partial results**. Question 4.7 remains open in this work. A successful replay checks the formal terms against the encoded definitions. It cannot establish that a definition faithfully captures a paper or that an unformalized argument is correct.

## Recorded checks on 20 December 2026

The [source index](docs/Modules.tsv) gives SHA-256 digests for the 362 original project modules and the joint audit module. All 362 source files matched their component manifests. The 17 component verification records were checked for individual module replay and acceptance of each component export by the four checkers. These earlier runs used separate build directories. The [component table](docs/ComponentChecks.tsv) records their counts and export hashes. Counts overlap between checks.

For an additional joint check we used existing compiled modules with matching source files, the 78 upstream modules from the pinned build and a fresh build of the renamed wire audit module and the new joint module. Both newly built modules were replayed using Lean's checker. All **1,178 distinct named targets** were checked together. The reported axioms were contained in `propext`, `Classical.choice` and `Quot.sound`. The target list includes definitions, imported results and local supporting lemmas.

| Check of the shared export | Result |
|---|---|
| Nanoda | All 1,178 names printed. 79,271 declarations checked with dependencies. |
| lean4lean | 76,752 declarations checked. |
| Lean 4.36.0 default kernel | Accepted using `leanchecker --from-export`. |
| con-ron | 76,751 declarations accepted in verified mode. The transcript explains its count for Lean.Syntax. |

The joint export was 736,943,288 bytes, SHA-256 `fca3a81a5a16e6b1b847e3b97be2f54664c83269480198492645007f84c5c4dd`. The checkers count generated declarations differently. The [joint transcript](Verification.txt) contains the combined axiom reports and checker output with local command paths omitted. [KernelStatements.txt](KernelStatements.txt) records Nanoda’s statement output. Both are evidence from the run. The repository distributes the sources to regenerate the export.

The [finite example](docs/Example.py) separately checked the direct restriction, the one-site coefficients at powers 2 through 6 and 65,637 radix reconstructions. Its [recorded output](docs/Example.txt) was reproduced. See the [scope of the example](docs/Example.md) for which claims are formalized.

## Check files offline

With Python 3.10 or later, from a complete checkout run

~~~sh
python CheckRelease.py
python docs/Example.py
~~~

The first command checks SHA-256 digests, the original upstream archive, declared module names, the joint target list and the recorded axiom reports. The second reproduces the example. These checks need no Lean installation. A digest manifest checks file consistency. Obtain the version from the [tagged public source](https://github.com/skippyssk/RationalTensorRestrictions/tree/v0.1.0).

## Build and replay

Install Git, Python 3.10+ and Elan with the Lean 4.36.0 toolchain. Use a short build path on Windows. Run from the repository root. The build destination and independent-export directory must be absent.

~~~sh
python Verify.py --checkout ../abc-6b1a33c1 --build ../q47-check --jobs 4
~~~

The driver obtains the specified Sernau checkout if absent, checks its revision, requests the Mathlib cache if needed and invokes Lake in that checkout. It checks the bundled upstream archive hashes, applies the recorded patch only to the build copy, verifies the resulting hashes, builds the 441 modules in dependency order, validates the axiom reports, and replays each project module in its own Lean checker process. Warnings are fatal for project sources. Ten upstream warnings appeared across five modules. The upstream port uses `autoImplicit=false` and permits upstream warnings. The run uses substantial disk space and memory. Lower the job count if necessary.

For source comparison against a separate OpenAI checkout at the pinned revision and four additional checks of the joint export, install `leanexport`, `nanoda_bin`, `lean4lean` and `con-ron` on PATH alongside `leanchecker`. Use a second fresh build directory.

~~~sh
python Verify.py --checkout ../abc-6b1a33c1 --openai ../openai-math --build ../q47-full --independent ../q47-export --jobs 4
~~~

The exporter used version 3.1.0. The independent checks take the same dependency closure as input and have an export size cap of 2,800 MiB in this script. Only the three indicated axioms are allowed. Source checks and replay used existing pinned dependencies on Windows x86-64. A cold network download was not tested.

## Inputs

* [Sernau abc-lean at 6b1a33c](https://github.com/lsernau/abc-lean/tree/6b1a33c1a32933e35fb9584b09ac00f74f4eea16), including `New.Seed.Main` and its pinned dependencies.
* [OpenAI math at 25d68c0](https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI). All 78 bundled Lean files and the license matched the Git objects before the three [compatibility edits](Compatibility.diff). The [digest list](OpenAI.json) covers both sides of the patch.
* Lean 4.36.0 at `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` and Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. See [attribution](Attribution.md).
