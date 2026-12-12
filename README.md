# four-equal-areas

How small can the sum of the four perimeters be when a unit square is partitioned into four regions of equal area? Shared edges count twice. The minimum is

$$4+2\sqrt{2}+4\sqrt{\frac{\pi}{12}-\frac{\sqrt{3}-1}{4}} = 7.951185769563\ldots$$

![The square grid compared with the four-arc partition](docs/Square-Partitions.png)

[Read the five-page proof draft](docs/Four-Equal-Areas.pdf) · [Expanded Lean theorem](Statement.lean) · [Lean definitions](FourEqualAreas/Problem.lean) · [LaTeX source](docs/four.tex)

**Lean proof complete.** [`FourEqualAreas.minimum`](FourEqualAreas/Minimum.lean) proves that this value is the least possible sum. [`lower_bound`](FourEqualAreas/Minimum.lean) applies to every admissible competitor, and [`candidate_exact`](FourEqualAreas/Minimum.lean) proves equality for the four-arc construction. Uniqueness is outside the theorem.

The [formal statement](FourEqualAreas/Problem.lean) uses four Lebesgue measurable subsets of the unit square. Each has area $1/4$. They cover the square and are pairwise disjoint up to null sets. Each cell pays its full De Giorgi perimeter in the plane. No connectedness or boundary regularity is required.

## Proof progress

Each row records whether Lean has proved the indicated result. All intermediate hypotheses in the reduction have been discharged.

| Stage | Complete | Lean result |
| --- | ---: | --- |
| Construction and upper bound | 100% | [`candidate_admissible`](FourEqualAreas/Area.lean), [`candidate_upper_bound`](FourEqualAreas/UpperBound.lean) |
| Lower bound for all polygonal partitions | 100% | [`polygonal_lower_bound`](FourEqualAreas/AllPolygons.lean) |
| Corner and area repairs | 100% | [`polygonal.clean`](FourEqualAreas/AllPolygons.lean), [`Repair.exact_areas`](FourEqualAreas/ExactAreas.lean) |
| Boundary identity and smooth approximation | 100% | [`Admissible.total_eq`](FourEqualAreas/BoundaryIdentity.lean), [`Approx.SmoothSequence.strict`](FourEqualAreas/VariationLimit.lean) |
| Threshold selection and rounding | 100% | [`Approx.Plan.cover`](FourEqualAreas/ScalarReduction.lean), [`Approx.Cover.round`](FourEqualAreas/OrderedCover.lean) |
| Scalar approximation and polygonal density | 100% | [`scalar_approximation`, `polygonal_density`](FourEqualAreas/Minimum.lean) |
| **General lower bound and attainment** | **100%** | [`lower_bound`, `candidate_exact`, `minimum`](FourEqualAreas/Minimum.lean) |

The [proof map](docs/LowerBound.md) follows the formal argument. The five-page PDF is an earlier mathematical draft. Its approximation step cites an external density theorem. The Lean development proves the approximation it needs directly.

## How the lower bound works

[Outside.lean](FourEqualAreas/Outside.lean) and [BoundaryIdentity.lean](FourEqualAreas/BoundaryIdentity.lean) prove the following identity for **every** admissible partition, with no assumptions about polygonality, connectedness or finite perimeter.

$$4+\sum_i P(A_i;Q^\circ)=\sum_i P(A_i).$$

The proof uses a smooth field in a narrow strip along the four sides, disjoint from the interior test fields. It recovers the outer contribution by letting the strip width approach zero. The reverse inequality follows by cutting off arbitrary test fields near the sides and bounding the combined loss by four.

[The polygonal corner inequality](docs/Corner.md) has a direct, machine-checked proof in [Corner.lean](FourEqualAreas/Corner.lean). It bounds the length of two arbitrary polygonal paths in terms of their signed shoelace areas and farthest diagonal point. The proof integrates an inequality on each segment and sums. The final proof uses the angular projection estimate below for actual cells.

[`Lower.finite_lower_bound`](FourEqualAreas/Reduction.lean) combines the numerical estimates for disconnected components and all boundary cases. [The proof map](docs/LowerBound.md) explains how Lean constructs these estimates from the actual partition.

[Crossing.lean](FourEqualAreas/Crossing.lean) proves any two continuous paths joining opposite corners must meet. A [grid proof](FourEqualAreas/Miranda.lean) of the two-dimensional intermediate value theorem gives the crossing. [OppositeContacts.lean](FourEqualAreas/OppositeContacts.lean) and [Separation.lean](FourEqualAreas/Separation.lean) apply it to connected regions with specified contacts.

[Division.lean](FourEqualAreas/Division.lean) constructs finitely many open, path-connected components for each color of every polygonal partition. It verifies their areas, disjointness and coverage up to null sets, then selects a largest component of each color.

[Additivity.lean](FourEqualAreas/Additivity.lean) proves relative perimeter adds across these components. [StraightEdge.lean](FourEqualAreas/StraightEdge.lean) proves that any finite collection of disjoint open segments locally bounding a component inside the square contributes at least its total length to relative perimeter. Endpoints may touch.

[EdgeMesh.lean](FourEqualAreas/EdgeMesh.lean) constructs the finite edge lists for every polygonal partition. They cover each component's interior boundary up to finitely many points. [Matching.lean](FourEqualAreas/Matching.lean) pairs each side with its unique mate in another color.

[`polygonal.measured_contacts`](FourEqualAreas/Bridge.lean) constructs a weighted graph for every admissible polygonal partition and proves the total perimeter is at least four plus the sum of its directed contact weights. This counts each interior edge twice. [MergeCost.lean](FourEqualAreas/MergeCost.lean) proves the exact change in length after assigning every group of smaller components to a core with maximal contact.

[MergedPaths.lean](FourEqualAreas/MergedPaths.lean) proves the four merged regions are path connected. [CornerLabels.lean](FourEqualAreas/CornerLabels.lean) derives their corner counts and rules out simultaneous contacts between both opposite pairs in the one-corner case.

[NoCorners.lean](FourEqualAreas/NoCorners.lean) proves a nonseparating merged cell with no corners touches at most one side. [TwoCorners.lean](FourEqualAreas/TwoCorners.lean) proves one with exactly two corners has interior cost at least one. [OppositeGap.lean](FourEqualAreas/OppositeGap.lean) derives the diagonal gap estimate from the diagonal extents of the opposite cells. These arguments require no boundary arc counts.

[ShortCut.lean](FourEqualAreas/ShortCut.lean) proves the square isoperimetric bound $p\ge\min\{1,\sqrt{\pi a},\sqrt{\pi(1-a)}\}$ for any selection of components in the measured mesh. [AppliedCuts.lean](FourEqualAreas/AppliedCuts.lean) also proves $p\ge\sqrt{2\pi a}$ for a merged cell meeting at most one side. The proof uses weighted projections of the actual cut edges.

[SharpSector.lean](FourEqualAreas/SharpSector.lean) proves the sharp corner estimate directly for a connected patch using angular projections. [MeshCorners.lean](FourEqualAreas/MeshCorners.lean) applies it in both diagonal orientations.

[`polygonal_bound`](FourEqualAreas/Bridge.lean) proves the lower bound for every [`PolygonPartition`](FourEqualAreas/Polygons.lean), with no further hypotheses. [`polygonal_lower_bound`](FourEqualAreas/AllPolygons.lean) removes the single-color corner hypothesis by preserving all four areas while changing arbitrarily little perimeter.

[`exact_areas`](FourEqualAreas/ExactAreas.lean) corrects sufficiently small area errors at arbitrarily small cost. [`conjecture_of_interior_approximation`](FourEqualAreas/BoundaryIdentity.lean) explains why it suffices to find polygonal tilings whose areas approach $1/4$ and whose **interior** perimeter sum does not exceed the original by more than the tolerance.

[SmoothSequence.lean](FourEqualAreas/SmoothSequence.lean) proves simultaneous smooth approximation of the four indicator functions. The four weights are in $[0,1]$, sum to one throughout the square, and converge almost everywhere and in $L^1$. [VariationLimit.lean](FourEqualAreas/VariationLimit.lean) shows that the integral of each gradient norm converges to the corresponding relative perimeter.

[OrderedCover.lean](FourEqualAreas/OrderedCover.lean) turns a polygonal cover into a partition without increasing the sum of the relative perimeters. [`conjecture_of_cover`](FourEqualAreas/CoverReduction.lean) therefore only needs four possibly overlapping polygonal sets covering the square, with upper bounds on their areas and combined interior cost. The [threshold argument](FourEqualAreas/ScalarReduction.lean) reduces construction of these covers to [approximating one smooth scalar function](FourEqualAreas/ScorePlan.lean) by a score with polygonal superlevel sets and controlled gradient cost.

[ModelLines.lean](FourEqualAreas/ModelLines.lean) describes the superlevel sets using finitely many affine tests. [ResidualBound.lean](FourEqualAreas/ResidualBound.lean) bounds the Lipschitz error. [Minimum.lean](FourEqualAreas/Minimum.lean) assembles these estimates into the scalar approximation, proves density, and concludes the minimum theorem.

## Check the Lean development

Install [elan](https://github.com/leanprover/elan), then run the following from the project root. Lean and mathlib are pinned to v4.24.0.

```sh
lake exe cache get
lake --wfail build
lake env lean Statement.lean
lake env lean Audit.lean
lake env lean --run Replay.lean
```

[Statement.lean](Statement.lean) checks both the bound and attainment with the definitions of the square, admissibility, perimeter and value written out. [Audit.lean](Audit.lean) prints the statement, definitions and axiom dependencies. The final results depend only on `propext`, `Classical.choice` and `Quot.sound`. [Replay.lean](Replay.lean) sends the project's safe, nonpartial declarations through Lean's kernel in a fresh environment with only the external dependencies imported.

## Construction details

- [Problem.lean](FourEqualAreas/Problem.lean) defines admissible partitions, De Giorgi perimeter on the whole plane and the minimization problem. It proves invariance of perimeter under changes on a null set and splits the conjecture into a lower bound and attainment.
- [Constants.lean](FourEqualAreas/Constants.lean) verifies the arc integral, length formulas, positivity of the central gap and the numerical interval for the target.
- [Candidate.lean](FourEqualAreas/Candidate.lean) defines the four cells by two pairs of disk inequalities and a diagonal cut, and verifies exact coverage and disjointness.
- [Arc.lean](FourEqualAreas/Arc.lean) identifies the vertical sections of half a cap and integrates their lengths using a sine substitution.
- [Area.lean](FourEqualAreas/Area.lean) proves the four area equalities by Fubini, symmetry and additivity.
- [Field.lean](FourEqualAreas/Field.lean) and [Slices.lean](FourEqualAreas/Slices.lean) apply Fubini and the fundamental theorem of calculus to arbitrary admissible test fields.
- [Sections.lean](FourEqualAreas/Sections.lean) and [Boundary.lean](FourEqualAreas/Boundary.lean) compute the signed boundary integrals for a half-cap and a triangle.
- [ArcFlux.lean](FourEqualAreas/ArcFlux.lean) bounds the flux through one circular arc and the straight segments. [Assembly.lean](FourEqualAreas/Assembly.lean) cancels artificial cuts, and [UpperBound.lean](FourEqualAreas/UpperBound.lean) takes the supremum over test fields and sums the four estimates.

## Rebuild the paper

Run the following with a standard TeX Live installation. The vector diagrams are included in the repository.

```sh
cd docs
pdflatex -halt-on-error -jobname=Four-Equal-Areas four.tex
pdflatex -halt-on-error -jobname=Four-Equal-Areas four.tex
```

The construction appears in [Cox and Flikkema (2010)](https://doi.org/10.37236/317), Figure 1 and Table 1. Their square has side length two and their convention counts each internal interface once.
