# Verify the public R59 edition

Use the current [English build instructions](../BUILD.en.md) or [中文构建说明](../BUILD.md). The default public entry is `PDELibNextR59.Public`; the original full `PDELibNextR59` entry retains optional dependencies which are not distributed.

The private archive's incremental verifier checks a different, complete historical source inventory. It is not installed here as a public quick-start command. Historical compiler, axiom and kernel evidence is retained under [audit/r59](../audit/r59/README.md). Run `python3 tools/verify_source.py` for this edition's source hashes and public dependency closure, and `bash scripts/verify-r59.sh` for the pinned public target.
