# Verification report

This report covers the mathematical snapshot identified by
`d70183512f39be074d6210ba26ce04e9104ec0458df12e259c557039b9befb9b`.
The statement scope is Theorems 1.1–1.3 of Assiotis, Eriksson and Ni,
*On the moments of moments of random matrices and Ehrhart polynomials*.
[Paper, arXiv:2111.07879v2](https://arxiv.org/abs/2111.07879v2) ·
[Mathematical correspondence](CORRESPONDENCE.md)

## Fresh production build · 10 December 2026

Source tree `09ccfc93804399d13eb9a131d43a8197c3da8cec`, available at
commit `465cdb3b82e0d3982cbea540ad312c99654abb02`
passed the ordinary `lake build` in a fresh Linux x86-64 checkout (8,827 Lake jobs,
exit 0). The source checker also passed. The build used Lean `v4.36.0-rc1`
and the locked Mathlib revision. Build artifacts were reused only for
pinned public dependencies. The project and its bundled
`vendor/moments` dependency were compiled from the checkout.
The Mathlib cache download timed out after HTTP 403 responses. The build used the available pinned public artifacts.
The terminal wrapper reported exit 1 after Lake logged exit 0. A direct
`lake build --no-build` confirmed that all targets were up to date (exit 0).
[Commands, versions, and build evidence](verification/evidence/clean-build-2026-12-10.txt)

The [source-tree binding](verification/evidence/release-source-binding.json)
identifies these build inputs independently of commit metadata. The retained
build record and its outcomes are unchanged.

## Clean production build · 6 December 2026

The default `lake build` passed all **8,827 jobs** (exit 0) on Linux x86-64
using Lean `v4.36.0-rc1`, compiler `c9afcddf514a6772bd4d649f7cfc04eff0b9f15e`,
and Mathlib `625d8914199bc567cca9b91f90e8e5afafa5ae51`. The build started
with empty project and companion build directories. Previously built artifacts
were used only for public packages checked out at the locked revisions.
The build compiled Moments from `vendor/moments` and the Sp modules from the
root library. Both dependency manifests were checked against the actual
package revisions. The lightweight source and inventory check also passed.
[Build evidence](verification/evidence/clean-build.txt) ·
[Source and dependency pins](verification/source.json)

## Preserved Comparator evidence · 5 December 2026

Both sandboxed Comparator configurations returned exit 0 on the historical
inputs. Lean's kernel accepted the default solution export. In the extended
run, lean4lean accepted 66,541 declarations and Lean's kernel also accepted
the export. The three solution axiom reports list only `propext`,
`Classical.choice` and `Quot.sound`. The default launcher exited 0. The
extended launcher exited 2 after the successful Comparator and axiom steps.
[Default verdict](verification/evidence/default-verdict.txt) ·
[Extended verdict](verification/evidence/lean4lean-verdict.txt) ·
[Axiom reports](verification/evidence/axioms.txt) ·
[Archive hashes and exit statuses](verification/evidence/archival-hashes.json)

The source comparison for the December 6 build covered 315 root Lean inputs
and 232 companion files, including every local module in the challenge and
solution import closures. The current source has the same executable tokens
and non-comment line layout. Package resolution
uses `vendor/moments` under the original module names, with the same public
dependency pins and Lean settings. The challenge and solution signatures,
Haar definitions, proof assembly, Comparator configs and permitted axiom
policy agree with the historical inputs. The statement ledger includes the
scope of each result. [Source binding](verification/evidence/source-binding.json) ·
[Exact statements](verification/statements.json)

The December 6 and December 10 runs cover source checks and ordinary
production builds. The Comparator and kernel verdicts are the December 5
results described above.
