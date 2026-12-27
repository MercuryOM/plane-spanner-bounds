# Verification record

The [original build](build.txt) used Lean 4.38.0-rc1 on 64-bit Windows and Python 3.13.7. Each compilation used -j1. There were up to four concurrent module processes. Both generators ran in the new directory without input project oleans. All 40 Lean sources matched byte for byte after regeneration. The [three additional modules](supplement.txt) were compiled against these new oleans. Tool executable hashes are in the build and replay logs. [Package revisions](../packages.json) are the observed dependency checkouts. The Mathlib cache and toolchain were reused. Rebuilding the toolchain and establishing provenance of every binary are outside this check.

| Export | Bytes | SHA-256 | Records |
|---|---:|---|---:|
| proof.ndjson | 111635717 | `9e912e4f8073edfb98f680d587ae2e0ffca31c29629b1280abff55fa7e39b03a` | 46145 |
| combined.ndjson | 112866780 | `e9af5fe7e8204ec34a4fcb22740531f84c5266032b87015f1addf22375b9a839` | 46215 |

The Lean default kernel wrapper accepted both files. The two external checkers ran in verified mode. [con-ron](https://github.com/leanprover/con-ron) is a Rust port of [con-leche](https://github.com/leanprover/con-leche), so their design lineage is shared. These checks use a common export format. The original external replays used a frozen export, byte-identical to the one regenerated here. The supplementary export includes all original roots. Each external checker synthesizes one built-in prelude record in addition to the file records. The portable runner also recognizes the combined digest. The actual supplementary runs used the alternate-serialization flag before the final digest was pinned, and logged the actual input hash.

| Check | Original | Combined |
|---|---|---|
| Reference graph | [11 roots](original-graph.txt) | [15 roots](combined-graph.txt) |
| Lean default kernel | [accepted](default.txt) | [accepted](combined-default.txt) |
| con-leche and con-ron | [accepted](external.txt) | [accepted](combined-replay.txt) |

The only axiom records are propext, Classical.choice and Quot.sound. The two opaque declarations are library definitions with supplied values. The original [final module](result.txt), [empty-clause theorem](impossible.txt) and [supplement](statements.txt) report their axioms. The dependency script counts explicit references in proof and type expressions. It complements type checking and the human interpretation of the statements.

The [negative control](negative.txt) kept the type of R42.L.price_ok and replaced its proof by the expression Nat. All three executables returned status 1 with a type mismatch at that theorem. The [integer checker](integers.txt) also rejects a missing leg, a crossing edge, insufficient heights and a missing pivot. No intentionally corrupted proof is included.
