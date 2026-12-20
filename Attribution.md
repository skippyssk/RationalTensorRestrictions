# Attribution and provenance

David Gehring is the project lead and responsible maintainer. OpenAI Codex and delegated agents produced the comparison proofs, checks and exposition. This attribution describes the process. It does not certify a particular model build, originality or human review.

## Work used

* The pinned [Sernau repository](https://github.com/lsernau/abc-lean/tree/6b1a33c1a32933e35fb9584b09ac00f74f4eea16) supplies the weighted theory, including its existence result for a non-tree metric. It is a rewrite of the Alpöge–Anonymous–Claude development. The first part of [NOTICE](NOTICE) is the upstream attribution. Its reference to `ATTRIBUTION.md` refers to [Sernau's full source acknowledgements](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/ATTRIBUTION.md).
* The pinned [OpenAI repository](https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI) supplies the other definitions and substantial arguments. In particular, [Buy.lean](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/EllipticRank/Star/Base/Buy.lean) already proves the fixed-block purchase lemma. [ActualBuy.lean](Lean/ActualBuy.lean) adapts the context argument from [Bursa.lean](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/EllipticRank/Star/Base/Bursa.lean). [PacketStatement.lean](Lean/PacketStatement.lean) adapts its definitions of layouts and packet tests.
* [Tokuhiro Eto, *The Integers We Thought We Knew*](https://hexagonmath.org/pdf/2612.04265v1#page=18) poses the question in §4. The references and numbering in these notes use v1.
* The earlier [RationalTensorBridge](https://github.com/skippyssk/RationalTensorBridge/tree/0bed253fbf8f3e26fa6c981732eaaa0dfbd49de0) and [BlockedTensorComparison](https://github.com/skippyssk/BlockedTensorComparison/tree/v1.0.0) are part of the same project. The latter gives the B.2 implication and number-field equivalence for the two-error order.
* [OpenAI.zip](OpenAI.zip) contains the pinned, unchanged OpenAI Lean sources and upstream license. [OpenAI.json](OpenAI.json) lists original and compiled digests. [Compatibility.diff](Compatibility.diff) records changes to three modules needed with Lean 4.36.0. The verifier applies the patch in an isolated build directory. The Sernau checkout, Lean and Mathlib are obtained separately under their own licenses.

## This edition

The development combines ten groups of results. It includes a contribution from another Codex session to the concrete comparison and exact-order files, including Concrete, ExactDef, ExactForward, Amort, Bare and Ordinary. The collaborating session named Astra and delegated Codex agents developed the additional arguments. David Gehring directed the project and maintains the release.

The [module index](docs/Modules.tsv) identifies all original modules by digest. To avoid a filename collision, the wire audit module originally named Results is called WireResults here. Its contents are unchanged. The [joint module](Lean/PartialResults.lean), [build driver](Verify.py), [theorem guide](docs/Guide.md) and [verification record](Verification.md) describe or implement the combined check. Project proof sources have the same bytes as the checked component packages.

The [three-site example](docs/Example.md) distinguishes its formal identities, exposition and numerical tests. The documentation makes no assertion of priority, peer review or upstream endorsement. See [LICENSE](LICENSE) and [NOTICE](NOTICE).
