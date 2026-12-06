# Verification

The verification entry points use Python 3.11 or later:

```sh
python3 verification/check.py
bash scripts/verify.sh
bash scripts/verify-comparator.sh --independent
```

The source checker verifies the exact file inventory, snapshot hashes, pinned
dependency arrangement, comparator configuration and placement of proof
placeholders. The ordinary build compiles the mathematical library.

The comparator builds and exports the challenge and solution modules in its
supported Bubblewrap sandbox, compares the three theorem statements and
their defining declarations, checks the permitted axioms, and replays the
solution with Lean's kernel. The independent configuration also invokes
the pinned toolchain's Lean4Lean checker. The only permitted foundational
axioms are `propext`, `Classical.choice` and `Quot.sound`.

After comparison, `verification/Check.lean` consumes the full statement types
and the combined production theorem. It prints the axiom dependencies of
the actual solution exports and production theorem. The script checks those
reports against the same allowlist.

The three challenge proof placeholders are intentional specifications, not
proved library declarations. They are excluded from the default library
build. The solutions must not depend on them.

Run the comparator on Linux with the selected Lean release, Python 3.11 or later, Git
and Bubblewrap with working user namespaces. The checking script fails if
the sandbox cannot be established; it does not bypass the sandbox.

Each verification run writes commands, logs and exit statuses under
`.lake/release-verification`. Results apply to the source snapshot identified
in `verification/source.json`. Mathematical correspondence and the exact
coverage are described in [CORRESPONDENCE.md](CORRESPONDENCE.md).
