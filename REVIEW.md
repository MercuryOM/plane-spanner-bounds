# Review log for v1

Scope: computational checks on an isolated snapshot, with a separate reading of the geometric arguments. Results are reported as preprints. A passing finite computation still relies on the mathematical reduction, the implementations, the compiler and the runtime.

## Regular polygons

- The integer lower checker accepts 5,250 sectors up to symmetry, 137 binary branch points, maximum depth 31, and 5,387 leaves (2,424 direct, 566 distance, 2,397 triangulability failures). It processed 14,520,931 deletion witnesses. Rebuilding produced the identical uncompressed proof stream with SHA-256 b0d34576b234c1dd449700d3f381605374a5beb23ebb4dedbf58801b41cd9dae.
- The additional implementation in second.py and recheck.cpp uses a different identity for pi, namely pi/4 = atan(1/2) + atan(1/3), different series cutoffs, queue-based label relaxation and bit-set interval reachability. It accepts all 5,250 roots and 5,387 leaves using the same compressed tree. It checks the same mathematical reduction, so an error in that reduction could affect both.
- The upper witness has 995 noncrossing edges. Of 124,251 pair tests, only 62 to 318 through 190 has zero certified margin. All other margins are at least 122,826 at scale 10^12. Equality in the optimum uses both the lower and upper proofs.
- Five corrupted streams were rejected. Small-instance exhaustive comparisons covered 4 through 11 vertices. Direct checks of the fan drawings covered 693 sizes, including the 304 overrides. The continuous fan verification visited 50,432 rectangles and the discrete one visited 7,516,389,414 nodes for sizes 5 through 349,999. These counts include internal nodes.
- The continuous-to-discrete estimate, the center-triangle separation argument, endpoint order, the directed roundings, and the two-way projection estimate require the written proof. The comparison for dense circle samples does not identify their limit with the global worst case.
- The optional Lean file covers split, through and prune. Its use of labels adapts an idea from [MercuryOM's earlier Delaunay work](https://doi.org/10.5281/zenodo.25401596). The geometric hypotheses and the certificate stream are outside this Lean check.

## Six sites

- The exact replay enumerated 8, 62 and 908 orientation tables and reduced these to 2, 3 and 16 types. The verifier closed 38 nonconvex patterns by angular tests and 18 convex patterns by 482 weighted leaves. The last tree has 4,105 exclusion leaves and 61 local leaves, depth 112.
- The interval calculation gives a lower bound above 0.00016 for each of the eight comparison weights. Review points include lifting ray directions at a vertex, the effect of taking subsequences of bad paths, full coverage of angle splits including endpoints, and enclosing the averaged Jacobian along a segment. See Sections 2–5 of the paper.
- The separate crosscheck.py computes the reference shape by high-precision numerical maximization and bisection and tests all 14 hexagon triangulations by all-pairs shortest paths. The optimum agrees to more than 30 decimal places. It also recovers all 16 canonical types using integer samples and brute-force permutations. These two diagnostics do not establish the universal upper bound or uniqueness. Those depend on the exact verifier together with the geometric arguments.

## Prior work checked

The comparisons use [Fekete, Keldenich and Perk](https://doi.org/10.4230/LIPIcs.SoCG.2025.48), their [Zenodo materials](https://zenodo.org/records/14266122), [Sattari and Izadi](https://doi.org/10.1016/j.comgeo.2019.01.009), and the [geometric spanner problem list](https://people.scs.carleton.ca/~michiel/SpannerBook/openproblems.html). The first paper also points to Galant's presentation crediting Pilatte for convergence. The comparison to Sattari and Izadi uses the reported bound and later citations. No claim of a previously unused fan method is intended.

Searches on 20 December 2026 included combinations of minimum dilation triangulation, regular polygon, plane spanner, hexagon, ellipse, six points, the candidate decimals and circle convergence. Public web, arXiv, GitHub and Zenodo searches are incomplete, including GitHub rate limits. No claim of priority, absence of unpublished work or endorsement by a third party is made.

