# What the lower bound needs

[The central theorem](../FourEqualAreas/Reduction.lean) proves a numerical conclusion for finite measurements satisfying geometric hypotheses. It does **not** prove that every competing partition supplies those measurements. In particular, the proof accepts inputs about the square isoperimetric inequality and planar topology.

Write $B$ for the sum of all interior perimeters before merging. The goal for these data is $4+B\ge P_*$. The following table separates inputs from deductions.

| Stage | Geometric input still needed | Verified deduction |
| --- | --- | --- |
| [Components](../FourEqualAreas/Components.lean) | Component areas summing to one quarter for each color and square isoperimetric bounds on boundary lengths | Under a strict improvement, every largest component has square root of area greater than $0.342$. |
| [Merging](../FourEqualAreas/Accounting.lean) | Group contacts, the removed edge length and the boundary estimate for all smaller components | Choosing a core with maximal contact saves enough to compensate for the lost areas. |
| [Merged areas](../FourEqualAreas/Profile.lean) | Merged areas containing the cores and relative isoperimetric inequalities for single cells and pairs | Single cells and pair cuts satisfy the quantitative lower bounds needed below. |
| [Graph](../FourEqualAreas/Network.lean) and [boundary](../FourEqualAreas/BoundaryCases.lean) | A cell with several boundary arcs separates the remaining graph. A cell with no arc, an arc missing all corners, or an arc covering two corners has the stated length bound. | The disconnected graph has an isolated vertex. Under a strict improvement each cell must have one boundary arc and one corner. |
| [Corner paths](Corner.md) | Two cells sharing no edge, with axis-based paths whose length and shoelace area bound the relevant quantities | The sharp lower bound on length minus diagonal reach holds for both pairs of paths. |
| [Gap](../FourEqualAreas/Projection.lean) | Segments of the remaining interface meet every intermediate diagonal level except finitely many. | The segment lengths sum to at least the gap, even with overlapping projections. |
| [Assembly](../FourEqualAreas/Reduction.lean) | All the preceding data for the same competitor | Combining the bounds contradicts any strict improvement. |

The numerical cutoffs differ from the PDF. For example, the formal proof only uses a lower bound of $0.342^2=0.116964$ on core area. This follows from a product inequality for finite sums. The subsequent bounds were checked with that weaker cutoff.

A separate approximation argument is needed for arbitrary finite-perimeter cells, including accurate accounting of the outer boundary. See page 5 of the [proposed proof](Four-Equal-Areas.pdf).
