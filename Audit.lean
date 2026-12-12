import FourEqualAreas

/- Main results and their logical dependencies. Run with lake env lean Audit.lean. -/
open FourEqualAreas

#print axioms candidate_admissible
#print axioms candidate_upper_bound
#print axioms candidate_beats_eight
#print axioms conjecture_iff_lower_bound
#print axioms outer_boundary
#print axioms Corner.corner_inequality
#print axioms Corner.Sweep.isoperimetric
#print axioms Grid.miranda
#print axioms diagonals_cross
#print axioms Lower.Placement.absent
#print axioms Lower.Alternating.separates
#print axioms Lower.PathData.lower_bound
#print axioms PolygonPartition.divisions
#print axioms Division.finite_contacts
#print axioms Division.relative_additive
#print axioms EdgeBox.sum_le_relative
#print axioms StraightEdge.sum_le_relative
#print axioms EdgeLength.le_relative
#print axioms Arrangement.boundary_stratum
#print axioms polygonal.mesh
#print axioms EdgeMesh.le_relativeSum
#print axioms StraightEdge.no_third
#print axioms Division.other_color
#print axioms EdgeMesh.pairing
#print axioms EdgeMesh.Pairing.symm
#print axioms EdgeMesh.Pairing.positive
#print axioms EdgeMesh.Pairing.row
#print axioms EdgeMesh.Pairing.bound
#print axioms polygonal.measured_contacts
#print axioms EdgeMesh.Pairing.small_cost
#print axioms EdgeMesh.Pairing.reassignment
#print axioms EdgeMesh.Pairing.full
#print axioms square_contact
#print axioms EdgeMesh.Pairing.cut_positive
#print axioms EdgeMesh.Pairing.touches_core
#print axioms EdgeMesh.Pairing.owner_induction
#print axioms EdgeMesh.Pairing.connected
#print axioms EdgeMesh.Pairing.contactMap
#print axioms corner_component
#print axioms EdgeMesh.Pairing.opposite_absent
#print axioms EdgeMesh.Pairing.projected_link
#print axioms EdgeMesh.Pairing.gap_bound
#print axioms Lower.ContactMap.join_away
#print axioms axes_cross
#print axioms EdgeMesh.Pairing.ordered
#print axioms EdgeMesh.Pairing.caps_opposite
#print axioms EdgeMesh.Pairing.two_corners
#print axioms adjacent_cross
#print axioms EdgeMesh.Pairing.no_corners
#print axioms shade_le
#print axioms shadow_bound
#print axioms EdgeMesh.Pairing.rim_area
#print axioms EdgeMesh.Pairing.patch_iso
#print axioms EdgeMesh.Pairing.square_profile
#print axioms EdgeMesh.Pairing.component_profile
#print axioms EdgeMesh.Pairing.single_profile
#print axioms EdgeMesh.Pairing.pair_profile
#print axioms EdgeMesh.Pairing.no_corner_cost
#print axioms Frame.Sector.support
#print axioms angular_integral
#print axioms EdgeMesh.Pairing.envelope_integral
#print axioms EdgeMesh.Pairing.support_le
#print axioms Corner.wing_integral
#print axioms Corner.wing_area
#print axioms Frame.Sector.sharp
#print axioms EdgeMesh.Pairing.actual_opposite
#print axioms EdgeMesh.Pairing.data
#print axioms polygonal_bound
#print axioms conjecture_of_density

-- Intermediate reductions, followed below by proofs of their hypotheses.
#check polygonal.measured_contacts
#check conjecture_of_density
#print PolygonalDensity
#check polygonal_bound
#print PolygonPartition

#print axioms Repair.Bands.cost
#print axioms Repair.Bands.polygon
#print axioms Repair.Bands.area
#print axioms polygonal.clean
#print axioms polygonal_lower_bound
#check polygonal_lower_bound

#print axioms Repair.Grid.donor
#print axioms Repair.Tiling.progress
#print axioms Repair.exact_areas
#print axioms density_iff_approximation
#print axioms conjecture_of_approximation
#print PolygonalApproximation
#check conjecture_of_approximation

#print axioms Collar.cost_integral
#print axioms Repair.Tiling.total_le
#print axioms Admissible.total_eq
#print axioms conjecture_of_interior_approximation
#check Admissible.total_eq
#print InteriorApproximation
#check conjecture_of_interior_approximation

#print axioms Approx.Inset.budget
#print axioms Collar.smooth_budget
#print axioms Collar.smooth_unity
#print axioms Collar.converge
#print axioms Approx.smooth_sequence
#print axioms Approx.SmoothSequence.approx
#check Approx.smooth_sequence

#print axioms Approx.parts
#print axioms Approx.budget_iff_energy_le
#print axioms Approx.Recovers.lower
#print axioms Approx.SmoothSequence.strict
#check Approx.SmoothSequence.strict

#print axioms Approx.charge_bound
#print axioms Approx.order_cost
#print axioms Approx.order_bound
#print axioms Approx.Cover.round
#print axioms conjecture_of_cover
#check Approx.Cover.round
#print CoverApproximation
#check conjecture_of_cover

#print axioms Approx.layer_cost
#print axioms Approx.Envelope.average
#print axioms Approx.threshold
#print axioms Approx.Plan.cover
#print axioms conjecture_of_scalar
#print Approx.ScalarApproximation
#check conjecture_of_scalar

-- Unconditional approximation, lower bound, attainment and minimum.
#print axioms Approx.residual_envelope
#print axioms Approx.TaylorData.residual
#print axioms Approx.TaylorData.poly
#print axioms scalar_approximation
#print axioms polygonal_density
#print axioms lower_bound
#print axioms candidate_exact
#print axioms minimum
#print axioms conjecture
#check lower_bound
#check candidate_exact
#check minimum
#print Conjecture
#print Admissible
#print perimeter
#print total
#print target
#print v
