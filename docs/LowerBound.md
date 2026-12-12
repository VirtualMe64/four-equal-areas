# Proof of the lower bound

[The polygonal theorem](../FourEqualAreas/AllPolygons.lean) proves the sharp lower bound for any admissible partition described almost everywhere by a finite arrangement of affine lines. Lean constructs all inputs to the [numerical reduction](../FourEqualAreas/Reduction.lean). [Minimum.lean](../FourEqualAreas/Minimum.lean) proves the approximation result and the lower bound for all admissible partitions. The last sections explain the passage to general sets.

Write $B$ for the sum of all interior perimeters before merging. The goal for these data is $4+B\ge P_*$. The table describes the inputs to the numerical reduction. The sections below derive several of them from more concrete path and contact data.

| Stage | Verified deduction |
| --- | --- |
| [Components](../FourEqualAreas/Components.lean) | Under a strict improvement, every largest component has square root of area greater than $0.342$. |
| [Merging](../FourEqualAreas/Accounting.lean) | Choosing a core with maximal contact saves enough to compensate for the lost areas. |
| [Merged areas](../FourEqualAreas/AppliedCuts.lean) | Single cells and pair cuts satisfy the required quantitative lower bounds. |
| [Boundary](../FourEqualAreas/BoundaryCases.lean) | A strict improvement would have no separating label and exactly one corner per merged cell. |
| [Corner cost](../FourEqualAreas/SharpSector.lean) | The interior cost minus the diagonal reach satisfies the sharp area bound. |
| [Gap](../FourEqualAreas/GapBound.lean) | The interface between the remaining cells projects across the gap. |
| [Assembly](../FourEqualAreas/Bridge.lean) | The estimates together exclude any strict improvement in this class. |

The numerical cutoffs differ from the PDF. For example, the formal proof only uses a lower bound of $0.342^2=0.116964$ on core area. This follows from a product inequality for finite sums. The subsequent bounds were checked with that weaker cutoff.

The approximation proof below uses smooth weights and their level sets. Page 5 of the [earlier draft](Four-Equal-Areas.pdf) gives an alternative approach via a density theorem.

## Constructing the components

[Polygons.lean](../FourEqualAreas/Polygons.lean) describes a polygonal partition by labels on a finite arrangement of lines. [Faces.lean](../FourEqualAreas/Faces.lean) expresses each color as a finite union of convex sets up to null sets. Take the interiors of those sets, form their union, then take the interior of its closure. This fills cracks along artificial line cuts. The difference has area zero because it lies in finitely many convex frontiers.

[Division.lean](../FourEqualAreas/Division.lean) proves every connected component of this open set meets one of the original face interiors. A convex face interior lies in one component, so there are finitely many components. Lean enumerates them, verifies path connectivity and their total area, and selects a largest one. The interior edges can also be constructed, as described below.

[Junctions.lean](../FourEqualAreas/Junctions.lean) shows that distinct components of the same color can only have finitely many common closure points inside the square. Away from intersections of nonparallel lines, both open half-balls have constant labels. The regular open representative is locally convex there, which rules out a common contact of two different components.

[Additivity.lean](../FourEqualAreas/Additivity.lean) proves exact additivity of the relative perimeter for this decomposition. The key issue is that closures of two pieces can meet. [MaskCost.lean](../FourEqualAreas/MaskCost.lean) bounds the error in cutting a fixed test field off around a point by a constant times the cutoff radius. [Avoid.lean](../FourEqualAreas/Avoid.lean) applies this to finitely many contacts. Once the fields vanish nearby, [Blend.lean](../FourEqualAreas/Blend.lean) uses a smooth interpolation to combine the fields without increasing their norm. The supremum over fields therefore recovers the sum of the component perimeters.

## Measuring straight interior edges

[StraightEdge.lean](../FourEqualAreas/StraightEdge.lean) proves that if $E\subseteq Q$ and $L_1,\ldots,L_n$ are disjoint open segments inside $Q^\circ$ along which $E$ locally agrees with one open half-plane, then

$$\sum_j |L_j| \le P(E;Q^\circ).$$

This theorem allows shared endpoints and has no assumption on the rest of the boundary. To prove it, remove a short piece at each end. The remaining compact segments admit disjoint open neighborhoods. Compactness gives a thin rectangle inside each neighborhood where the set agrees with the half-plane.

[EdgeField.lean](../FourEqualAreas/EdgeField.lean) constructs a field of norm at most one pointing along the outward normal in each rectangle. In coordinates with $E$ below the horizontal axis, its divergence is $u(x)v'(y)$ for two smooth cutoff functions. The vertical integral is one. The horizontal integral is at least the length of the shortened edge because $u$ is one there. [EdgeCost.lean](../FourEqualAreas/EdgeCost.lean) adds these fields and compares their flux with the supremum defining relative perimeter. Taking the limit as the trim goes to zero recovers the full length.

## Extracting the edges of every component

[Strata.lean](../FourEqualAreas/Strata.lean) groups points by their signs relative to every line, with equality treated as a third sign. Away from the finitely many intersections of nonparallel lines, a boundary point lies on a single geometric line, even if several equations describe it. The strict signs and the open square give an open convex set. Intersecting that set with the line gives the entire sign class.

[BoundarySides.lean](../FourEqualAreas/BoundarySides.lean) proves a component touching this class occupies precisely one side locally. Both sides occupied would put the point in the component's interior, and both sides empty would put it outside the closure. [LineSlice.lean](../FourEqualAreas/LineSlice.lean) rotates coordinates to describe the class as a straight open segment with the correct outward normal.

[EdgeMesh.lean](../FourEqualAreas/EdgeMesh.lean) constructs finite lists of these segments for all components. The lists cover the interior frontiers up to finitely many points. Edge interiors from different lists are either identical or disjoint because they come from the same sign classes. Lean proves that the sum of all listed lengths is bounded by the sum of relative perimeters.

## Counting each shared edge twice

[Neighbors.lean](../FourEqualAreas/Neighbors.lean) proves that the interior boundary of a component touches at least one other color. Otherwise a neighborhood would lie in the closure of the first color. Regularity would place the boundary point inside that color, which is impossible for a component boundary.

Choose a point on a listed edge outside all finite exceptional sets. The neighboring component must list an edge there, so the two open segments agree. [Incidence.lean](../FourEqualAreas/Incidence.lean) rules out a third component. Reflecting a nearby point of that third open component in the shared point would put its reflection inside both of the first two components. The two descriptions of the edge give the same length because each equals the diameter of the open segment.

[Matching.lean](../FourEqualAreas/Matching.lean) pairs all directed sides with their unique mates. [Weights.lean](../FourEqualAreas/Weights.lean) defines $w(c,d)$ as the total length of sides of component $c$ whose mates belong to component $d$. It proves symmetry, positivity exactly for edge contacts and equality of each row sum with the component's measured interior length.

The unconditional theorem `polygonal.measured_contacts` in [Bridge.lean](../FourEqualAreas/Bridge.lean) combines this construction with the outside estimate below. For every admissible polygonal partition it constructs a component graph satisfying

$$4+\sum_c\sum_d w(c,d)\le\sum_i P(A_i).$$

No condition on corner labels is needed for this step.

## From components to four connected regions

[Grouping.lean](../FourEqualAreas/Grouping.lean) chooses one largest component of each color as a core. Among all remaining components, positive-length contacts generate equivalence classes. Each class goes to a core maximizing its total contact. [MergeCost.lean](../FourEqualAreas/MergeCost.lean) constructs the new network, sums the areas of assigned components, and proves the exact identity

$$B=\sum_i p_i+2b+2\sum_g\max_i w(g,i).$$

Here $b$ counts contacts between non-core components once, $w(g,i)$ is the shared length between group $g$ and core $i$, and $p_i$ is the new interior perimeter measured by edge lengths. This proves the accounting inequality even in the presence of ties.

Why is each group attached by an edge? [SquareSeparation.lean](../FourEqualAreas/SquareSeparation.lean) considers two closed sets covering the open square, each containing an open piece. Choose a vertical line through one piece and a horizontal line through the other, avoiding a prescribed finite set of points. The two lines meet inside the square. Along at least one of them the two sets overlap. [ContactCut.lean](../FourEqualAreas/ContactCut.lean) uses this with the finite exceptional set of the mesh. Every nontrivial cut of the graph has positive weight, so every nonempty group has a positive contact with a core.

[CoreReach.lean](../FourEqualAreas/CoreReach.lean) proves connectivity to the chosen core in the graph. [Carriers.lean](../FourEqualAreas/Carriers.lean) labels each point by the owners of all incident components. A small ball avoids every forbidden label because the union of their closures is closed. This allows short straight paths to incident pieces. [MergedPaths.lean](../FourEqualAreas/MergedPaths.lean) combines these with paths in the original components to construct a contact map.

[CornerLabels.lean](../FourEqualAreas/CornerLabels.lean) shows a clean corner is incident to exactly one component. The four corner counts sum to four. When each count is one, the labels give a permutation and the crossing argument rules out contacts between both opposite pairs.

## The outside edges

[Outside.lean](../FourEqualAreas/Outside.lean) proves that the four exterior sides contribute at least four in addition to the relative perimeters, without a trace theorem. Choose any four compactly supported test fields in the open square. Their combined supports have positive distance from the boundary. [OuterFlux.lean](../FourEqualAreas/OuterFlux.lean) constructs a field of norm at most one supported away from those fields with flux at least $4-16d$ through the square for arbitrarily small $d>0$. Adding it to each of the four interior fields preserves the norm restriction. The outside-field terms sum to the integral over the square because the cells form a partition almost everywhere. Letting $d$ shrink and taking the four suprema gives the claimed inequality, even for infinite perimeters.

[BoundaryIdentity.lean](../FourEqualAreas/BoundaryIdentity.lean) proves the reverse inequality. [BoundaryWindow.lean](../FourEqualAreas/BoundaryWindow.lean) uses two one-dimensional rising and falling ramps in each coordinate. The sum of the four unsigned derivatives bounds the cutoff error and integrates to exactly four. [WindowField.lean](../FourEqualAreas/WindowField.lean) multiplies each test field by the cutoff. [WindowError.lean](../FourEqualAreas/WindowError.lean) shows the discarded divergence tends to zero for each fixed field. Summing the error weights over the four cells counts the integral over the square only once. Thus $\sum_i P(A_i)=4+\sum_i P(A_i;Q^\circ)$ for any admissible partition.

## Square and half-plane isoperimetry

For **any** selection of components of a measured partition, let $a$ be their total area and $p$ the sum of the edge lengths from the selection to its complement. [ShortCut.lean](../FourEqualAreas/ShortCut.lean) proves

$$p\ge\min\{1,\sqrt{\pi a},\sqrt{\pi(1-a)}\}.$$

If $p<1$, its edges cannot project over a full unit interval. We can choose a row and a column missing the cut, avoiding the finitely many exceptional levels of [PatchSet.lean](../FourEqualAreas/PatchSet.lean). They meet, so the same side of the cut avoids both. Every connected piece of that side misses at least one horizontal and one vertical wall. [SplitPatch.lean](../FourEqualAreas/SplitPatch.lean) proves that costs and areas add across disconnected pieces.

For a connected piece, choose the vertical direction toward a missing wall. Take the opposite vertical extreme of the piece as baseline. [RimExit.lean](../FourEqualAreas/RimExit.lean) finds a measured exit on the ray from an interior point toward the missing wall, apart from finitely many exceptional levels. Hence the vertical shadows of the cut edges cover the piece up to a null set. [Trapezoid.lean](../FourEqualAreas/Trapezoid.lean) bounds the area of each shadow by integrating its vertical sections.

Let $y$ be distance from the baseline, $r$ the candidate radius, and choose $k>0$ so the largest $ky$ equals $r$. With $G$ from the [corner proof](Corner.md), [EdgeShadow.lean](../FourEqualAreas/EdgeShadow.lean) bounds each edge of length $L$ and trapezoid area $A$ by

$$|G(ky_2)-G(ky_1)|+k^2 A\le rkL.$$

At almost every intermediate height there is at least one lateral exit. When both lateral walls are missed, [RimCover.lean](../FourEqualAreas/RimCover.lean) gives two distinct exits. [Multiplicity.lean](../FourEqualAreas/Multiplicity.lean) integrates this coverage in the weighted height coordinate. For $m$ exits, [ShadowBound.lean](../FourEqualAreas/ShadowBound.lean) obtains $m\pi r^2/4+k^2a\le rkp$, hence $p\ge\sqrt{m\pi a}$. This proof needs no traversal of the boundary loops.

[AppliedCuts.lean](../FourEqualAreas/AppliedCuts.lean) applies these results to single components, merged cells and pairs. For a merged region meeting at most one wall, choose the axes so it misses both lateral walls. This gives the stronger $\sqrt{2\pi a}$ estimate even for disconnected pieces.

## Separating paths

[GridIndex.lean](../FourEqualAreas/GridIndex.lean), [GridLimit.lean](../FourEqualAreas/GridLimit.lean) and [Miranda.lean](../FourEqualAreas/Miranda.lean) prove a two-dimensional intermediate value theorem. On a fine grid give vertices two signs. If the first sign is prescribed on the left and right and the second on the bottom and top, some grid cell must see both signs change. The proof sums oriented edge contributions. All internal edges cancel, and the total on the outside is one. Uniform continuity and compactness then give a common zero.

For two paths $P(s)$ and $Q(t)$ joining the two pairs of opposite corners, apply this theorem to the sum and difference of the coordinates of $P(s)-Q(t)$. [Crossing.lean](../FourEqualAreas/Crossing.lean) proves the paths meet, with no simplicity or differentiability assumption.

[OppositeContacts.lean](../FourEqualAreas/OppositeContacts.lean) rules out simultaneous positive contacts between both opposite pairs when each label owns one corner. [AvoidLabel.lean](../FourEqualAreas/AvoidLabel.lean) proves that if deleting a label leaves the graph connected, any two corners outside that label can be joined while avoiding it. Any two points incident to the deleted label can then be joined disjointly from the first path. This includes points shared with other labels.

The reduction uses this fact directly, without counting boundary arcs. In a putative strict improvement the cut estimates imply that deleting any label leaves the graph connected. Consider the number of corners owned by a label.

- **Zero.** [Across.lean](../FourEqualAreas/Across.lean) rules out contact with opposite sides. For adjacent sides, [AdjacentCross.lean](../FourEqualAreas/AdjacentCross.lean) embeds the square in one quarter of a larger square and extends both paths to opposite corners there. Crossing gives a contradiction. Thus [NoCorners.lean](../FourEqualAreas/NoCorners.lean) restricts all boundary contacts to at most one side. The two-exit estimate below then gives the half-plane bound.
- **Two.** [SliceExit.lean](../FourEqualAreas/SliceExit.lean) and [TwoCorners.lean](../FourEqualAreas/TwoCorners.lean) show the internal interfaces project across a full unit interval. This proves the required cost of at least one.
- **One each.** [Across.lean](../FourEqualAreas/Across.lean) shows that only the labels of the two endpoints may occur on a side.

## Sharp corner cost from projections

Use coordinates measured from a corner. The closed merged region contains the origin, is connected and misses the walls $x=1$ and $y=1$. Let $B$ be its area, $L$ its interior edge cost and $(p,q)$ a point maximizing $x+y$. Write $c=1/\sqrt2$.

For each interior edge let $X,Y$ be the absolute coordinate differences of its endpoints. Set

$$H(t)=\sum_{\text{edges}}\max(X\cos t,Y\sin t),\qquad 0\le t\le\pi/2.$$

[SupportProjection.lean](../FourEqualAreas/SupportProjection.lean) and [SupportIntegral.lean](../FourEqualAreas/SupportIntegral.lean) prove $x\cos t+y\sin t\le H(t)$ throughout the region. The proof projects in two reflected directions. For positive coefficients $a,b$, let $u,w$ be the largest coordinates on the horizontal and vertical axes respectively. Up to finitely many exceptional levels, the projection onto $ax+by$ counts one exit above $au$ and another above $bw$, up to the projection of the chosen point. The projection onto $ax-by$ covers $[-bw,au]$. Adding cancels the two intercepts. [Angular.lean](../FourEqualAreas/Angular.lean) integrates each maximum by splitting where the two terms agree. This gives $\int_0^{\pi/2}H=L$.

Set $k=2\,\mathrm{tip}/(p+q)$ and write $r$ for the candidate radius. At a height $0\le y\le q$, use the supporting line at $t=\arcsin(ky/r)$ to bound the horizontal coordinate by $(H(t)-y\sin t)/\cos t$. [WingArea.lean](../FourEqualAreas/WingArea.lean) uses this bound to the right of $p$, and the reflected bound for $0\le x\le p$. Maximality of $p+q$ ensures coverage. [WingIntegral.lean](../FourEqualAreas/WingIntegral.lean) integrates the graphs using $y=(r/k)\sin t$. For angles between the two ranges, the support bound at $(p,q)$ suffices. The result is

$$k^2 B+G(kp)+G(kq)-k^2pq\le rkL.$$

The [potential estimate](../FourEqualAreas/CornerPotential.lean) and rescaling now give

$$L-c(p+q)\ge 2\sqrt{vB}.$$

[SharpSector.lean](../FourEqualAreas/SharpSector.lean) and [MeshCorners.lean](../FourEqualAreas/MeshCorners.lean) carry out this argument and apply it to the actual cells. The [chain argument](Corner.md) remains a separate verified result.

## Measuring the diagonal gap

For an opposite pair with no shared edge, use the two maximal diagonal reaches proved above. At every level strictly between those bounds, [DiagonalSlice.lean](../FourEqualAreas/DiagonalSlice.lean) gives a connected line segment with endpoints on the square boundary. The side restrictions force distinct labels at its ends. [GapContact.lean](../FourEqualAreas/GapContact.lean) finds an interior point incident to both of the remaining labels by connectedness.

[ContactProjection.lean](../FourEqualAreas/ContactProjection.lean) bounds the projected measure by the contact weight, allowing finitely many exceptional points. [GapBound.lean](../FourEqualAreas/GapBound.lean) and [OppositeGap.lean](../FourEqualAreas/OppositeGap.lean) combine the estimates for either diagonal. The contact weights count the resulting length twice.

## Removing the corner condition

The graph argument uses one color near each corner. To obtain this condition, choose a small square of side $s$ at a corner, remove its contents and refill it with parallel strips. Each strip gets the area of the corresponding original color inside the square.

[TileRemoval.lean](../FourEqualAreas/TileRemoval.lean) bounds the cost of cutting out the square by testing against smooth cutoffs. [RectCost.lean](../FourEqualAreas/RectCost.lean) bounds the added perimeter of a strip, even if its width is zero. [Refill.lean](../FourEqualAreas/Refill.lean) proves the total cost increases by at most $Ks$ with a universal $K$, and tracks the four area changes exactly. [RefillLines.lean](../FourEqualAreas/RefillLines.lean) adds the finitely many new boundary lines to the arrangement.

[CleanTile.lean](../FourEqualAreas/CleanTile.lean) shows the first and last positive-width strips cover relative neighborhoods of any square corners in the tile. Corners outside the closed tile retain their previous neighborhoods after shrinking them if necessary. [AllPolygons.lean](../FourEqualAreas/AllPolygons.lean) iterates the operation at the four vertices and sends the perimeter tolerance to zero.

## Restoring the four areas

[DonorTile.lean](../FourEqualAreas/DonorTile.lean) finds a square of side $s=1/n$ in the grid where a surplus color occupies more than a quarter of the tile. If every area error is at most $s^2/4$, the tile has enough of that color for the transfer. This works even for boundary tiles.

[Transfer.lean](../FourEqualAreas/Transfer.lean) refills that square with the original amounts except for moving the smaller of one surplus and one deficit. This fixes at least one color and changes no already correct area. A single incorrect area is impossible because the sum is one. [ExactAreas.lean](../FourEqualAreas/ExactAreas.lean) therefore proves that at most three refills suffice, for an increase of at most $3Ks$. Choosing the grid scale first gives an area tolerance independent of the partition.

## Smoothing arbitrary partitions

[Inset.lean](../FourEqualAreas/Inset.lean) transports a test field through the map $z\mapsto kz+b$ when the image of the square lies in its interior. Area scales by $k^2$ and differentiation introduces a factor $1/k$. The resulting variation bound for the pulled-back function is the original bound divided by $k$.

[SmoothInside.lean](../FourEqualAreas/SmoothInside.lean) takes $k=1-2d$ and averages over a smooth probability kernel of radius $d$ at $kz+(d,d)$. Every positive sample is in the open square. [SmoothBudget.lean](../FourEqualAreas/SmoothBudget.lean) averages the transported estimates and proves the four smoothed indicators sum to one throughout the closed square.

[SmoothLimit.lean](../FourEqualAreas/SmoothLimit.lean) places the displaced kernel inside the disk of radius $3d$ centered at the original point and bounds its density by 36 divided by the area of that disk. Lebesgue differentiation yields convergence almost everywhere. [SmoothSequence.lean](../FourEqualAreas/SmoothSequence.lean) proves the simultaneous construction for arbitrary finite-cost admissible partitions and gives convergence in $L^1$ by dominated convergence.

[Parts.lean](../FourEqualAreas/Parts.lean) proves integration by parts on the square. [GradientTest.lean](../FourEqualAreas/GradientTest.lean) tests against the negative gradient divided by $\sqrt{|\nabla f|^2+d^2}$ times an interior cutoff. [Energy.lean](../FourEqualAreas/Energy.lean) recovers the integral of the gradient norm, and [VariationLimit.lean](../FourEqualAreas/VariationLimit.lean) proves convergence of the individual costs by testing one field at a time for the reverse bound.

## Resolving overlaps

For four fractional weights $u_i$, take $u_i\prod_{j<i}(1-u_j)$ in the forward order and $u_i\prod_{j>i}(1-u_j)$ in the reverse order. On indicators this assigns the point to its first or last eligible color. [Priorities.lean](../FourEqualAreas/Priorities.lean) applies the product rule and bounds the sum of all eight gradient norms by twice the sum of the original four. [OrderCost.lean](../FourEqualAreas/OrderCost.lean) integrates the estimate.

[OrderLimit.lean](../FourEqualAreas/OrderLimit.lean) applies the estimate to smoothed indicators and passes to the limit. At least one order has relative perimeter sum at most the original sum, even for coincident boundaries. [OrderedCover.lean](../FourEqualAreas/OrderedCover.lean) proves the first eligible label gives a polygonal tiling for either order. If each original set has area at most $1/4+\delta$, each resulting area is between $1/4-3\delta$ and $1/4+\delta$.

## Selecting a common threshold

[`conjecture_of_cover`](../FourEqualAreas/CoverReduction.lean) needs four polygonal sets covering the square. Each area may be at most $1/4+\varepsilon$, and their relative perimeter sum must be at most the original sum plus $\varepsilon$. Overlaps are allowed.
[LayerCost.lean](../FourEqualAreas/LayerCost.lean) replaces a hard threshold by a smooth transition. Integrating the gradient norm over all thresholds between zero and one costs at most the original gradient integral. [LayerLimit.lean](../FourEqualAreas/LayerLimit.lean) takes smooth approximations of a fixed score from below, so equality at a level causes no ambiguity. Fatou’s lemma gives a measurable upper bound for the relative perimeter of each strict superlevel set.

[LevelTests.lean](../FourEqualAreas/LevelTests.lean) tests area and interior flux against the superlevel sets. For any fixed threshold strictly between zero and one, the indicators converge almost everywhere to the original colors. [Threshold.lean](../FourEqualAreas/Threshold.lean) applies Fatou’s lemma again. The lower limit of the combined estimates is at least the original sum at each threshold, and the average of these lower limits is at most that sum. They therefore agree almost everywhere.

[ScalarReduction.lean](../FourEqualAreas/ScalarReduction.lean) selects one such threshold between $1/16$ and $1/8$. At least one original smooth weight is at least $1/4$ at every point. For sufficiently small uniform score errors the four superlevel sets cover the square. The area and cost conditions then hold simultaneously for some sufficiently fine approximation. The input to this reduction is [`ScalarApproximation`](../FourEqualAreas/ScorePlan.lean), proved next.

## Constructing the scalar approximation

Fix a twice continuously differentiable function $f$ on the plane and a tolerance $\delta>0$. On the square, the derivative of $f$ has a Lipschitz bound $L>0$ by compactness. [TangentNet.lean](../FourEqualAreas/TangentNet.lean) chooses finitely many sites such that every point of the square lies within $r$ of a site. For each site $a$ form

$$B_a(x)=-2L\|x-a\|^2,\qquad T_a(x)=f(a)+Df(a)(x-a)+B_a(x).$$

Take $v(x)=\max_a T_a(x)-\max_b B_b(x)$. The inequality $v(x)>t$ holds exactly when some $a$ satisfies $T_a(x)-B_b(x)>t$ for every $b$. Each difference is affine because the quadratic terms cancel. [ModelLines.lean](../FourEqualAreas/ModelLines.lean) converts these comparisons into a finite line arrangement.

The Taylor bound puts $f(x)-T_a(x)$ between $L\|x-a\|^2$ and $3L\|x-a\|^2$. [ActiveSites.lean](../FourEqualAreas/ActiveSites.lean) shows that any maximizing site for $T$ lies within $2r$ and one for $B$ lies within $r$. In particular $|v-f|\le 3Lr^2$ on the square.

[ResidualBound.lean](../FourEqualAreas/ResidualBound.lean) bounds the Lipschitz constant of $v-f$ by $27Lr$. For points within $r$ of each other, use a maximizing site for $T$ at one point and for $B$ at the other. Both sites are within $3r$ of both points. The Taylor remainder and two differences of squared distances give the estimate. For more distant points the uniform error bound suffices.

Choose $r=\min(1,\delta/(27L))$. Both the uniform error and its Lipschitz constant are then at most $\delta$. [ResidualEnvelope.lean](../FourEqualAreas/ResidualEnvelope.lean) extends the residual to a function $g$ on the plane with the same Lipschitz bound. [SmoothResidual.lean](../FourEqualAreas/SmoothResidual.lean) smooths $g$ by convolution at radius $d$, preserving that bound and moving its values by at most $\delta d$. Adding the smoothed residual to $f$ and subtracting $\delta d$ gives smooth functions below $v$ that converge to it. Their gradient integrals exceed that of $f$ by at most $\delta$ since the square has area one.

## Conclusion

[Minimum.lean](../FourEqualAreas/Minimum.lean) obtains the polygonal cover, resolves overlaps, restores areas and repairs corners at arbitrarily small additional cost. The polygonal lower bound passes to all finite-cost competitors. Infinite cost satisfies the inequality immediately. Combining this bound with [the construction](../FourEqualAreas/UpperBound.lean) gives the attained minimum.
