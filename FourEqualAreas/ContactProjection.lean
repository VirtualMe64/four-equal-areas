import FourEqualAreas.CornerLabels

/-! Project the measured contacts of the actual merged cells onto a line.
Exceptional mesh points and multiple coverage do not increase the estimate. -/

noncomputable section
open Set MeasureTheory Metric
open scoped ENNReal
namespace FourEqualAreas
open Lower
variable {A : Cells} {D : ∀ i, Division (A i)} {M : EdgeMesh D}

theorem projected_length {L : StraightEdge} {E : Set Plane} (h : L.Bounds E)
    {f : Plane → ℝ} (hf : ∀ x y, dist (f x) (f y) ≤ dist x y) :
    volume (f '' L.segment) ≤ ENNReal.ofReal L.len := by
  have hb : Bornology.IsBounded L.segment :=
    square_compact.isBounded.subset fun _ hx => interior_subset (h hx).1
  refine (Real.volume_le_diam _).trans (EMetric.diam_le ?_)
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  rw [edist_dist]
  exact ENNReal.ofReal_le_ofReal ((hf x y).trans ((dist_le_diam_of_mem hb hx hy).trans_eq L.diameter))

def contactSet (c d : Piece D) := interior square ∩ (closure (piece c) ∩ closure (piece d))

namespace EdgeMesh.Pairing
variable (P : M.Pairing) {f : Plane → ℝ}

theorem projected_weight (ha : Admissible A) (hf : ∀ x y, dist (f x) (f y) ≤ dist x y)
    {c d : Piece D} (hn : c ≠ d) :
    volume (f '' contactSet c d) ≤ ENNReal.ofReal (P.weight c d) := by
  let I := Finset.univ.filter fun e : M.Side => e.1 = c ∧ (P.mate e).1 = d
  have hs : f '' contactSet c d ⊆ (⋃ e ∈ I, f '' (M.edge e).segment) ∪ f '' M.exceptional := by
    rintro _ ⟨x,⟨hx,hc,hd⟩,rfl⟩
    by_cases hv : x ∈ M.exceptional
    · exact Or.inr ⟨x,hv,rfl⟩
    obtain ⟨e,he,hxe⟩ := side_at ha hx hv hn hc hd
    obtain ⟨g,hg,hxg⟩ := side_at ha hx hv hn.symm hd hc
    have hne : e ≠ g := fun h => hn (he.symm.trans ((congrArg Sigma.fst h).trans hg))
    have hp := P.unique e g hne (M.shared_point hxe hxg)
    have hi : e ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _,he,by rw [hp,hg]⟩
    exact Or.inl (mem_iUnion₂.mpr ⟨e,hi,x,hxe,rfl⟩)
  have hu := (measure_mono (μ := volume) hs).trans (measure_union_le _ _)
  rw [(M.exceptional_finite.image f).measure_zero volume,add_zero] at hu
  have hw : P.weight c d = ∑ e ∈ I, (M.edge e).len := by unfold I; rw [weight,Finset.sum_filter]
  rw [hw, ENNReal.ofReal_sum_of_nonneg (fun e _ => (M.edge e).length_pos.le)]
  exact (hu.trans (measure_biUnion_finset_le _ _)).trans (Finset.sum_le_sum fun e _ =>
    projected_length (M.bounds e) hf)

def interfaceSet (i j : Idx) :=
  ⋃ a ∈ P.members i, ⋃ b ∈ P.members j, contactSet a b

theorem projected_link (ha : Admissible A) (hf : ∀ x y, dist (f x) (f y) ≤ dist x y)
    {i j : Idx} (hne : i ≠ j) :
    volume (f '' P.interfaceSet i j) ≤ ENNReal.ofReal (P.network.link i j) := by
  have hn (a b : Piece D) : 0 ≤ P.kept a b := ite_nonneg le_rfl (P.nonneg _ _)
  change volume (f '' P.interfaceSet i j) ≤
    ENNReal.ofReal (∑ a ∈ P.members i, ∑ b ∈ P.members j, P.kept a b)
  rw [interfaceSet,image_iUnion₂,ENNReal.ofReal_sum_of_nonneg
    (fun a _ => Finset.sum_nonneg fun b _ => hn a b)]
  refine (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun a ha' => ?_)
  rw [image_iUnion₂,ENNReal.ofReal_sum_of_nonneg (fun b _ => hn a b)]
  refine (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun b hb => ?_)
  have he := (Finset.mem_filter.mp ha').2
  have hg := (Finset.mem_filter.mp hb).2
  have h : P.owner a ≠ P.owner b := by rwa [he,hg]
  rw [kept,if_neg h]
  exact P.projected_weight ha hf (fun e => h (congrArg P.owner e))

end EdgeMesh.Pairing
end FourEqualAreas
