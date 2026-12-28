# Reproducing the PP separation evidence

Run commands at the root of an extracted copy of this package. The paper is an analytic proof. None of the numerical outputs is a hypothesis of a Lean theorem or a certificate needed to establish the main claim.

## 1. Integrity and exact examples

Use Python 3.9 or later and retain assertions. The default check is offline and uses only the standard library.

```sh
python3 verify.py
```

The checker compares the files against [SHA256SUMS](SHA256SUMS), then runs the three scripts listed below. The exact output must equal [evidence/exact.txt](evidence/exact.txt). The last line of the driver is `All requested PA1 checks passed.` A checksum detects changes relative to this manifest. It does not authenticate the publisher. Keep additional files outside the extracted copy.

| File | Reproducible checks |
|---|---|
| [algebra.py](checks/algebra.py) | All 216 factor triples in the permutation group on three elements, 7,617 interval counts, 93 Boolean basis cases, 1,344 scaled evaluations including zero and $2^{-1000}$, 29,976 signed trace terms and 21 OR moments. |
| [overlap.py](checks/overlap.py) | Six exact two-form overlaps, a signed OR example with three and four blocks, a boundary failure at two blocks and center-frequency checks. |
| [interface.py](checks/interface.py) | Sixteen mask tables, controlled phases, 20 small address layouts, both verifier margins and 100 precision budgets. |

## 2. Paper and optional synthesis examples

```sh
python3 verify.py --paper
python3 verify.py --numpy
```

The first command requires pdfLaTeX with Latin Modern, geometry, amsmath, amssymb, amsthm, mathtools, microtype, xcolor and hyperref. It rebuilds in a temporary directory with shell escape disabled until the cross-references stabilize. A byte match is reported separately because TeX versions and fonts can change the PDF. For an editable build, compile [separation.tex](paper/separation.tex) three times with pdfLaTeX in a separate working directory.

The second command requires NumPy. [synthesis.py](checks/synthesis.py) checks phase preparation, interval states and small feedback and weighted-encoding examples. The last line of the script is `Synthesis examples passed.` The [sample output](evidence/numpy.txt) includes floating-point values which can vary with the linear algebra library. Numerical tolerances are in the script.

## 3. Lean source replay

Use the Lean toolchain in [lean-toolchain](formal/lean-toolchain). The [Lake configuration](formal/lakefile.toml) selects [Mathlib v4.14.0](https://github.com/leanprover-community/mathlib4/releases/tag/v4.14.0). The [dependency manifest](formal/lake-manifest.json) pins Mathlib to `4bbdccd9c5f862bf90ff12f0a9e2c8be032b9a84` and specifies eight transitive dependencies.

### With network access

Use Git, Python and the specified Lean toolchain. Elan is optional if the matching `lean` and `lake` executables are already on your search path. Allow disk space and network access for the pinned dependencies, Mathlib cache and its helper tools. From the package root run

```sh
python3 verify.py --lean
```

This runs the default checks, copies `formal/` to a temporary directory, clears inherited Lean search paths, checks the lock file after every step and executes the following sequence there. To retain an inspection copy, run these commands manually in a separate copy of `formal/`.

```sh
lake build Cache.Main
lake env lean --run .lake/packages/mathlib/Cache/Main.lean get
lake env python3 -B -u replay.py
```

The first command builds the modules used by the cache client. The second runs that client through Lean. This avoids launching the locally linked native cache executable, which failed on one Apple Silicon installation with a loader diagnostic about `__DATA_CONST` and `SG_READ_ONLY`. A download failure may require network access to additional GitHub release assets. Keep the pinned revisions unchanged. Use `python3 verify.py --all` to include the paper and NumPy examples.

### With prebuilt dependencies

Set `MATHLIB_HOME` to the absolute path of a compatible Mathlib checkout with the required objects. Use an installed Lean 4.14.0 executable and absolute paths to the dependency roots. A POSIX example from the package root is

```sh
export LEAN="$(command -v lean)"
export PA1_DEPS="$MATHLIB_HOME/.lake/build/lib"
for dep in "$MATHLIB_HOME"/.lake/packages/*/.lake/build/lib; do
    if test -d "$dep"; then export PA1_DEPS="$PA1_DEPS:$dep"; fi
done
python3 verify.py --offline-lean
```

An Elan shim needs the specified toolchain already installed. The offline mode trusts the supplied dependencies. Check their revisions separately against the lock. The direct replay command, once `LEAN` and `PA1_DEPS` have been set, is `cd formal && python3 -B -u replay.py`. Each search root must contain the import directories directly. A partial Mathlib tree can shadow another one. Use a single complete Mathlib object tree.

### How to read the result

[replay.py](formal/replay.py) compares the project source, import and audit sets, checks for excluded keywords and skips dependency directories containing an Oracle project. Using one Lean worker, it rebuilds every project module in dependency order in a fresh object directory. It then compiles the root, checks [Audit.lean](formal/Audit.lean), runs [Statements.lean](formal/Statements.lean) and compares the Lean source digests with their initial values.

The audit checks module membership, rejects new safe axioms in these modules and collects the dependencies of every theorem including auxiliary lemmas. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. The [reference transcript](evidence/lean-audit.txt) includes the audit summary and selected axiom dependencies. The [export](evidence/statements.txt) gives the definitions and types printed after `Selected declarations`.

The direct replay ends with `PA1 source replay and axiom audit passed.` The package driver additionally compares the audit summary and the exported text to their recorded values, normalizing line endings. A mismatch is an error. Check the toolchain, dependencies, declaration types and pretty-printing if that happens. A passing run of the driver ends with `All requested PA1 checks passed.` The check trusts the Lean kernel, compiler and imported dependencies. The [coverage guide](PAPER_TO_LEAN.md) explains the remaining mathematical work on paper.

## 4. Verification record

### Reference outputs

The [reference audit](evidence/lean-audit.txt) comes from an earlier source build of 77 project modules with Lean 4.14.0 and prebuilt external libraries. Its driver reported `Missing 0` and ended with `Clean build and audit passed.` The statement export ran separately. The [source checksums](evidence/source.sha256) are relative to `formal/` and cover the modules, import root and auditor. The package [manifest](SHA256SUMS) also covers the statement printer, build configuration, drivers and evidence.

### Full replay before the manuscript revision

We ran the unmodified driver on the preceding snapshot with a fresh project directory, home directory, Python environment and cache on Apple Silicon running macOS 27.2.1.

```sh
python3 -B -u verify.py --all
```

The environment used the official Lean 4.14.0 toolchain (`410fab728470`), Lake 5.0.0, Python 3.9.6, NumPy 1.26.4 and pdfTeX 1.40.29 from TeX Live 2026. Direct GitHub connections timed out. We staged fresh Git mirrors for the nine pinned repositories and release assets including leantar 0.1.14 and the JavaScript files for ProofWidgets 0.0.47. We checked all nine revisions against the lock. The interpreted Mathlib cache client fetched 5,685 dependency archives. The run started without project objects or an existing Mathlib cache. An unaided direct download of every dependency remains untested.

The driver exited successfully. It checked the exact and numerical examples, reproduced that snapshot's PDF byte for byte and compiled all 77 project modules from source. The audit covered 1,034 theorem declarations including auxiliary lemmas and found only the three allowed axioms. The driver checked the audit summary and exported statements. A separate comparison matched the full audit body and the statement export to the reference outputs, accounting for the two driver-specific messages above. All 100 files listed in that snapshot's manifest matched before and after the run.

### Checks on this revision

The paper and reader documentation have since changed. All files under `formal/`, `checks/` and `evidence/`, as well as `verify.py`, are byte-identical to their counterparts in the full replay. We checked this directly between the two archives. On a fresh extraction of this revision, `python3 verify.py --paper --numpy` passed, including a byte-identical PDF rebuild. The current driver also accepted the recorded Lean transcript. These checks reuse the full source replay above. We did not recompile the unchanged Lean modules for the editorial revision.

The [coverage guide](PAPER_TO_LEAN.md) lists the hypotheses used in Lean and the steps in the proof of Theorem 1 established on paper.
