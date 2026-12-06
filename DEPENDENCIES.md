# Dependencies

The exact Lean toolchain is in `lean-toolchain`. Mathlib and its public
dependencies are fixed by full revisions in `lake-manifest.json`.

## Included companion code

`vendor/moments` contains the unitary moments and Gelfand–Tsetlin lattice-count
library, together with its required QICLean source. It is resolved by a local
Lake path. Its mathematical source files are listed and hashed in
`verification/lean-sources.json`. The companion paper is
[arXiv:1905.06072v2](https://arxiv.org/abs/1905.06072v2).

Symplectic companion proofs and their mathematical compatibility lemmas are
already included under `EhrhartPoly/SpPort`, `EhrhartPoly/SpAnalyticPort`,
`EhrhartPoly/SpPolynomialPort` and the receiving adapters. They are part of
the root library and use the same pinned toolchain.

The included modules preserve their mathematical declarations and namespaces.
No source from a companion repository is downloaded during the build.
Public Lean and Mathlib dependencies require network access on first setup,
unless already present in the local cache.

## Dependency lock

Both the root project and the local companion carry a lockfile. The external
package revisions agree. `verification/source.json` records the public
dependency URLs and full revisions; `vendor/moments/SOURCE.json` identifies
the bundled mathematical library by its source content.

Required retained source notices and the bundled licence text are described
in [THIRD_PARTY_NOTICES.md](THIRD_PARTY_NOTICES.md).
