# Verify the public R59 edition

The default public entry is `PDELibNextR59.Public`. Run the check you need from the repository root. The build guides explain how to set up the pinned dependencies. [English](../BUILD.en.md) · [中文](../BUILD.md)

| Check | Command |
| --- | --- |
| Source hashes and local import closure | `python3 tools/verify_source.py` |
| Source integrity and compilation of the default public entry | `bash scripts/verify-r59.sh` |
| Compile the three weak-derivative modules, the spatial-potential benchmark and its client, then audit their declarations' axioms | `python3 tools/audit_spatial_pilot.py` |
| Compile the three cubic-dilation modules and their two unit-ball clients, then audit all five modules' kernel declarations | `python3 tools/audit_spatial_pilot.py --suite cubic` |

The module status table records local source availability. The original R59 archive has its own compiler, axiom and kernel records. [Current module status](../inventory/r59-module-status.tsv) · [Historical evidence](../audit/r59/README.md)
