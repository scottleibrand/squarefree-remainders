# Verifying the three theorems

Use Python 3.10 or later, Bash, sha256sum, unzip and Lean 4.35.0 via elan. Start in a fresh copy of the release. Check the contents of the scripts before running them.

~~~sh
sha256sum -c SHA256SUMS
unzip RostersCounts.zip
(cd RostersCounts && bash replay.sh)
unzip HeightCounts.zip
(cd HeightCounts && bash replay.sh)
~~~

Each script verifies its own input digests. It uses Mathlib v4.35.0 with dependencies supplied as absolute entries on LEAN_PATH, or fetches Mathlib with Lake. The two directories are independent. The roster archive suffices for Theorem 1. The height archive covers Theorems 2 and 3. The audit rejects missing, duplicate and unexpected reports and any axiom outside propext, Classical.choice and Quot.sound.

The two projects share byte-identical supporting modules. The local verification compiled the union from Lean source in a fresh output directory with warnings fatal, sharing work only after comparing the source bytes. Both complete Audit.lean files were checked separately. The release updates the readmes, checksums and the search path in audit.py. On case-insensitive filesystems the project root could cause the local lean directory to shadow the Lean standard library. The driver now uses the module directory directly.

The saved local reports are [Rosters](RostersAudit.txt) and [Height](HeightAudit.txt). A separate earlier replay of the same formal sources exported the target declarations for six additional checkers. [Rosters export log](RostersClean.txt) · [Height export log](HeightClean.txt). The optional export requires the binaries listed in each kernels.py and sufficient disk space for the export. The formal checks cover the Lean statements. This manuscript presents the proofs in conventional mathematical notation.

The first digest in each export log identifies the original archive before the documentation and driver updates. For the downloadable archives use the hashes in [SHA256SUMS](SHA256SUMS). All Lean sources, including both Audit.lean files, are byte-identical to the inputs used for those export logs.
