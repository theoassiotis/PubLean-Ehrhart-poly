# Moments of moments and Ehrhart polynomials

A Lean formalisation of Theorems 1.1–1.3 of
[On the moments of moments of random matrices and Ehrhart polynomials,
arXiv:2111.07879v2](https://arxiv.org/abs/2111.07879v2).

For positive integers `k` and `q`, the unitary and symplectic moments of moments
are represented by unique complex polynomials in the positive rank `N`.
The formalisation gives their exact degrees, all their integer roots, and
their reflection identities over the complex numbers.

| Group | Degree | Integer roots | Reflection centre |
|---|---|---|---|
| `U(N)` | `k²q² − (k − 1)` | `−(2kq−1), …, −1` | `−kq` |
| `Sp(2N)` | `kq(2kq+1) − k` | `−2kq, …, −1` | `−kq − 1/2` |

At centre `c`, the reflection identity is `P(c+s) = (−1)^degree P(c−s)` for
every complex `s`. Moments use probability Haar measure and the normalized
angular integral. The statements classify integer roots without asserting
their multiplicities or classifying noninteger roots.

## Main declarations

- `EhrhartPoly.mainResults` combines Theorems 1.1–1.3.
- `EhrhartPoly.unitaryMoMPolynomial_existsUnique` and
  `EhrhartPoly.symplecticMoMPolynomial_existsUnique` construct the polynomials.
- `EhrhartPoly.unitary_theorem12` and `EhrhartPoly.symplectic_theorem13`
  give the roots and reflection identities.

[CORRESPONDENCE.md](CORRESPONDENCE.md) gives the precise mathematical scope
and paper-to-Lean mapping. [CORRECTIONS.md](CORRECTIONS.md) records printed
issues, proof changes and mathematical qualifications.
The formal theorem specifications are in
`EhrhartPoly/Draft/Statements.lean`; the exported declarations prove them.

## Build

Install [Lean using elan](https://github.com/leanprover/elan).
The toolchain is selected by `lean-toolchain` and the public dependencies
are fixed by `lake-manifest.json`.

```sh
lake exe cache get
lake build
```

The required companion library is included under `vendor/moments` as a local
Lake dependency. Symplectic companion proofs are included under
`EhrhartPoly/SpPort`, `SpAnalyticPort` and `SpPolynomialPort`. No private
repository access is needed. See [DEPENDENCIES.md](DEPENDENCIES.md).

## Verify

On Linux with Python 3.11 or later and Bubblewrap supporting user namespaces:

```sh
bash scripts/verify.sh
bash scripts/verify-comparator.sh --independent
```

The comparator covers the three main theorems. Its challenge contains three
intentional proof placeholders and is outside the default library build.
The matching solutions supply proofs. [VERIFICATION.md](VERIFICATION.md)
describes the checks and their requirements.

The [verification report](VERIFICATION_REPORT.md) records the clean build
and preserved comparator and kernel evidence.

## Licence

This project is licensed under the [Apache License 2.0](LICENSE).
Included third-party source retains its applicable licences and notices;
see [THIRD_PARTY_NOTICES.md](THIRD_PARTY_NOTICES.md).

[Citation](CITATION.cff) · [Mathematical references](REFERENCES.md) · [Third-party notices](THIRD_PARTY_NOTICES.md)
