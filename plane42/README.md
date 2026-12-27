# Exact stretch on 42 sites and a strict lower bound for plane spanners

**Research artifact for verification.** For the integer sites in [points.csv](points.csv), the optimal all-pairs stretch of a straight-line plane graph is exactly

$$
 R=\frac{d_{2,0}+d_{0,19}+d_{19,9}+d_{9,21}}{d_{2,21}}
 =1.44537319606880949147073482061546068\ldots
$$

Here $d$ is Euclidean distance and indices start at zero. The same value holds for inclusion-maximal plane graphs and a specified relaxation of the crossing rule. At this optimum the only shortest route from 2 to 21 is $2,0,19,9,21$. A supplementary proof uses a different point set to show that every universal plane-spanner bound is **strictly greater than 1.4453731960688094917**. The general optimum remains undetermined.

Read the [proof guide](PROOF.md) for definitions, the two point sets, and the separation of the two proofs. The 40 original modules end in [RResult](RResult.lean). The three supplementary modules end in [General](General.lean). See [elaborated statements](evidence/statements.txt) and the [verification record](evidence/README.md). AI systems contributed substantially to the mathematics, implementation, checks and exposition. This package carries no claim of peer review or priority.

## 1. Integer verification without Lean

Run in the directory containing this file, with standard Python 3.11 or later and assertions enabled. The scripts use only the standard library.

~~~sh
python -I -B -S integrity.py
python -I -B -S check.py
~~~

The first command checks the distributed files listed in SHA256SUMS. The second checks the geometry, all leaves, every merge, the upper certificate, the root bounds and the supplementary comparisons. It verifies the embedded tables against the raw input and runs four negative controls. Expect the last line to start with PASS. It does not type-check Lean. See [reference output](evidence/integers.txt).

## 2. Replay exported proofs

The full archive includes exports/proof.ndjson and exports/combined.ndjson. The source archive omits those two files. For an independent replay of the full archive, install a checker supporting lean4export format 3.2.0, e.g. [con-ron](https://github.com/leanprover/con-ron) or [con-leche](https://github.com/leanprover/con-leche). Put it on PATH or set R42_TOOLS to its binary directory. A Mathlib installation is unnecessary for this step. Run one checker or list several, separated by spaces.

~~~sh
python -B replay.py exports/proof.ndjson con-ron
python -B replay.py exports/combined.ndjson con-ron
python -I -B -S graph.py exports/combined.ndjson
~~~

The first file contains 11 original roots. The second includes those roots plus four supplementary ones. The runner authenticates the expected file digest by local comparison and calls external checkers in verified mode. The graph inspector follows references in types and proof expressions and reports axiom records, leaf, pivot and merge dependencies for each root. Its counts of reachable names include constructors and eliminators occurring inside grouped records.

The full test sequence below additionally needs the local Lean default kernel wrapper named leanchecker-paranoid with the interface shown. This executable is a separate prerequisite. The ordinary Lean compiler is sufficient for the source-only build in section 3. The negative test creates a new directory and mutates only the proof expression of a price check. Success requires all three programs to reject that declaration.

~~~sh
python -B replay.py exports/combined.ndjson leanchecker-paranoid con-leche con-ron
python -B negative.py exports/proof.ndjson bad-proof
~~~

## 3. Offline source rebuild with a prepared cache

Use [Lean 4.38.0-rc1](https://github.com/leanprover/lean4/releases/tag/v4.38.0-rc1) and the exact Mathlib checkout in [packages.json](packages.json). The directory R42_BIN must contain the actual lean binary for that release. R42_PACKAGES must point to the parent of mathlib, batteries, aesop and the other packages listed there. Their compiled files should be under each package's .lake/build/lib/lean. Cli was present as source only and is excluded from the search path. The rebuild driver uses no inherited LEAN_PATH or project oleans. Set environment variables to your local absolute paths.

~~~powershell
$env:R42_BIN = 'X:\toolchain\bin'
$env:R42_PACKAGES = 'X:\project\.lake\packages'
python -B rebuild.py fresh --workers 2 --no-export
python -B supplement.py fresh --no-export
~~~

Use a new directory name on each attempt. The first step copies the raw inputs and 12 handwritten modules, regenerates 28 modules, compares source texts, and compiles all 40. The second compiles the three supplementary modules in that build directory. Warnings and unexpected axioms cause failure. Inspect fresh/General.log for the theorem statements. Tested on Windows, Python 3.13.7. For an optional online dependency setup on a new machine, the included lakefile.toml pins Mathlib. Use lake update and lake exe cache get in a disposable copy, compare package revisions against packages.json and use its .lake/packages. The recorded run used an existing cache. This bootstrap procedure was not tested here.

For export, also provide [lean4export](https://github.com/leanprover/lean4export) with the leanexport executable producing format 3.2.0. Set R42_TOOLS to the directory containing the executable or use PATH. Omit both --no-export flags and use a new build directory.

~~~sh
python -B rebuild.py exported --workers 2
python -B supplement.py exported
python -I -B -S graph.py exported/proof.ndjson
python -I -B -S graph.py exported/combined.ndjson
python -B replay.py exported/combined.ndjson con-ron
~~~

A differing digest needs investigation, including versions, root order and serialization. Only for a deliberately different local serialization, replay.py --other-export skips the reference digest comparison. The checker still receives the complete file. Reconstruction from source requires the dependencies described above. The package includes neither binaries nor compiled library caches.
