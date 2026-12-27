# Exact plane stretch on 42 sites and a strict general lower bound

**MercuryOM · v0.3-42-lean-candidate · Research preprint · Not peer reviewed**

## Exact stretch for one 42-site set and a strict general lower bound

For the supplied integer configuration, the optimal plane stretch equals
R = 1.44537319606880949147073482061546068… .
The proof also covers maximal plane graphs and a specified crossing relaxation.
A separate Lean supplement shifts one site and proves that every universal
plane-spanner bound exceeds 1.4453731960688094917. The exact universal
constant remains open in this work.

See the [Lean statements and reproduction guide](plane42/README.md)
and [proof](plane42/PROOF.md). From the repository root run
`python -I -B -S plane42/check.py` for the standalone integer checks.
The earlier candidate and its broader computational experiments are in
[points42](points42/). Its checker is `python -I -B -S points42/verify42.py`.

These AI-assisted results are research candidates. The new checks are internal
and do not extend the scope of the v1 review. No peer review or priority claim
is implied.

AI systems assisted proof development, programming, formalization, checking and writing. Original work © MercuryOM. All rights reserved.

---

## Earlier material

# A 42-site lower bound for optimal plane spanners

**MercuryOM · Research candidate · Not peer reviewed**

The new witness gives a proposed lower bound strictly above 1.44537319606880949. Run python -B points42/verify42.py for the finite certificate. The accompanying geometric arguments need separate review.

[Proof notes and supporting materials](points42/) in Chinese. References to earlier internal experiments may point outside this snapshot. No priority claim. AI systems contributed substantially to discovery, proofs, code, drafting and checks. Original work © MercuryOM. All rights reserved.

---

## Earlier work

# Optimal plane spanners

MercuryOM · Research notes and reproducible finite bounds

How much detour can always be avoided by choosing the edges freely? We use straight, noncrossing edges on the given sites, without extra vertices. **The exact worst-case optimum remains open.**

**Reading guide.** For the two original preprints and their certificates, start with [the v1 results](#plane-spanner-bounds-and-the-six-site-extremum). The strict separation argument below is a later research draft. The finite certificates do not establish that argument.

## Can free choice beat Delaunay in the worst case?

The [strict separation manuscript](polygons/Continuous/自由平面伸展图严格分离证明.md) proposes a **uniform positive gap** between the worst optimal plane stretch and the [Delaunay constant U](https://github.com/MercuryOM/delaunay-stretch). This is an unreviewed proof proposal. It supplies no explicit numerical gap. Lean verification of the Delaunay inputs does not cover the new argument. The [finite checks](polygons/Continuous/Theory/RibbonAudit.py) only test selected cases.

## A small counterexample you can check

On eight sites, forcing a particular nearest-neighbor edge raises the optimum from about 1.413917 to 1.415204. Run `python polygons/Continuous/Theory/Nearest8.py` from this directory to enumerate maximal graphs with and without the constraint.

- [Larger nearest-neighbor constructions](polygons/Continuous/Theory/48-最优图可以舍弃几乎全部最近邻边.md) and [splitting a site](polygons/Continuous/Theory/47-一次拆点严格越过统一转角峰值.md) are further manuscript claims.
- [Minimum-angle case](polygons/Continuous/Theory/Fat30/README.md) includes a separate checker.
- [Selected technical notes](polygons/Continuous/Theory) are in Chinese. Numbering follows the working notebooks. Download the [interactive diagram](polygons/Continuous/极限轨道.html) to view locally.

These additions are AI-assisted research drafts, outside the original v1 review and citation scope. No peer review or priority claim is implied. The [original overview](README-v1.md) is preserved below. The root checksums cover the current snapshot.

---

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
