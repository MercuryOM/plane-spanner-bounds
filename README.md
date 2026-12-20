# Plane spanner bounds and the six-site extremum

MercuryOM · v1 · 20 December 2026 · Two research preprints with executable certificates

Given finitely many locations, connect them with straight edges that do not cross, adding no new sites. How small can one make the largest ratio of travel distance to direct distance? The two notes treat different quantifiers.

| Result in this release | Scope | Paper |
|---|---|---|
| Exact optimum sec(128π/499), slightly above 1.44406110935205 | One regular 499-gon. Also a **lower** bound on the worst case over arbitrary point sets | [Polygons](polygons/polygons.pdf) |
| Uniform upper bound 1.4462 and limiting upper bound 1.4461 | Regular polygons. The stability argument also treats dense nonuniform circle samples | [Construction and proof](polygons/polygons.pdf#page=4) |
| Worst-case optimum between 1.41973508956576357449 and 1.41973508956576357450, with one extremal shape up to similarities | All configurations of six distinct sites, including interior and collinear sites | [Six sites](six/six.pdf) |

**The sharp universal constant for arbitrary numbers of planar sites remains open in this work.** Neither note requires a conjectured value of the Delaunay stretch factor. The regular-polygon convergence result has prior attribution to Pilatte, as discussed in the first paper.

## Reproduce the finite checks

Extract the release archive, or clone the v1 tag. Use Python 3.10+ with the standard library. The polygon checkers also require a C++17 compiler available as g++ (or set CXX to its executable path). Run the commands at the repository root. Temporary files are written locally. No network or optimizer is needed.

```sh
python -B polygons/Continuous/Search/Exact499.py
python -B polygons/verify.py --lower-only
python -B polygons/second.py
python -B polygons/verify.py --upper-only
python -B -S six/verify.py
python -B -S six/crosscheck.py
```

For regeneration, damaged-input tests, small exhaustive tests and fan checks, use `python -B polygons/verify.py --lower-only --rebuild --tests`. For an optional check of the **abstract path lemmas only**, run Lean 4.38.0-rc1 on `polygons/Cut.lean` with autoImplicit disabled. Each paper can be typeset from its own directory with Tectonic.

Read [the review record](REVIEW.md) for outputs, limitations and references. The six-site checker requires the supplied certificate trees. This release includes their verifier, not the optimizer that discovered the weights.

## Authorship and scope of review

MercuryOM selected the questions, guided the research, gathered background materials and undertook personal mathematical reasoning. OpenAI Codex generated substantial parts of the constructions, proofs, code, checks and exposition. A separate Codex session reviewed the proof interfaces, reran the supplied checks and wrote additional checks. This is internal computational review. Neither paper has received external peer review or end-to-end formal verification.

Please report any error with the paper section, input and smallest reproducible failure. [Rights](RIGHTS.txt) · [File hashes](SHA256SUMS)

