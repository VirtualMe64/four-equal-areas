import FourEqualAreas.SplitPatch

/-! A cut of cost less than one misses a full row and a full column.
Their intersection puts them on the same side of the cut. The other
side therefore decomposes into pieces that each miss adjacent walls. -/
noncomputable section
open Set MeasureTheory Real
open scoped ENNReal
namespace FourEqualAreas
open Lower
variable {A : Cells} {D : ∀ i, Division (A i)} {M : EdgeMesh D}
  {S T : Finset (Piece D)}

def avoidsLevel (S : Finset (Piece D)) (i : Fin 2) (t : ℝ) :=
  ∀ z ∈ body S, z i ≠ t

theorem avoidsLevel.miss {i : Fin 2} {t : ℝ} (h : avoidsLevel S i t) (ht : t ∈ Ioo 0 1)
    (hs : T ⊆ S) (hp : IsPreconnected (body T)) : ∃ w, Miss T i w := by
  by_cases h₀ : ∀ z ∈ body T, z i ≠ 0
  · exact ⟨0,Or.inl rfl,h₀⟩
  push_neg at h₀
  obtain ⟨x,hx,hx'⟩ := h₀
  refine ⟨1,Or.inr rfl,?_⟩
  intro y hy hy'
  have hh : t ∈ Icc (x i) (y i) := by rw [hx',hy']; exact Ioo_subset_Icc_self ht
  obtain ⟨z,hz,hzt⟩ := hp.intermediate_value hx hy (coord_cont i).continuousOn hh
  exact h z (body_mono hs hz) hzt

theorem mass_compl (S : Finset (Piece D)) : mass Sᶜ = 1 - mass S := by
  apply eq_sub_iff_add_eq.mpr
  rw [mass,mass,Finset.sum_compl_add_sum,Fintype.sum_sigma]
  simp only [Color.quarter]
  norm_num

namespace EdgeMesh.Pairing
variable (P : M.Pairing)

theorem clear_level (ha : Admissible A) (hp : P.cost S < 1) (i : Fin 2) :
    ∃ t ∈ Ioo (0:ℝ) 1, avoidsLevel S i t ∨ avoidsLevel Sᶜ i t := by
  let f := fun z : Plane => z i
  let E := critical D i ∪ f '' M.exceptional
  let B := ⋃ e ∈ P.rim S, f '' (M.edge e).segment
  have he : E.Finite := (critical_finite D i).union (M.exceptional_finite.image f)
  have hl : volume (E ∪ B) ≤ ENNReal.ofReal (P.cost S) := by
    apply (measure_union_le E B).trans
    rw [he.measure_zero volume,zero_add,P.cost_rim,
      ENNReal.ofReal_sum_of_nonneg (fun e _ => (M.edge e).length_pos.le)]
    exact (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun e _ =>
      projected_length (M.bounds e) (fun x y => PiLp.dist_apply_le x y i))
  have hn : ¬ Ioo (0:ℝ) 1 ⊆ E ∪ B := by
    intro h
    have hu := (measure_mono h).trans hl
    rw [volume_Ioo,sub_zero] at hu
    exact hp.not_ge ((ENNReal.ofReal_le_ofReal_iff (P.cost_nonneg S)).mp hu)
  obtain ⟨t,ht,hh⟩ := not_subset.mp hn
  refine ⟨t,ht,?_⟩
  unfold avoidsLevel
  by_contra! h
  obtain ⟨⟨x,hx,hxt⟩,⟨y,hy,hyt⟩⟩ := h
  have hv : t ∉ critical D i := fun he => hh (Or.inl (Or.inl he))
  obtain ⟨u,hu,hut⟩ := body_generic hv hx hxt
  obtain ⟨v,hv,hvt⟩ := body_generic hv hy hyt
  let L := interior square ∩ {z : Plane | z i = t}
  have hc : IsPreconnected L := (convex_square.interior.inter
    (convex_hyperplane (EuclideanSpace.proj (𝕜 := ℝ) i).isLinear t)).isPreconnected
  obtain ⟨z,⟨hz,hzt⟩,h₁,h₂⟩ := isPreconnected_closed_iff.mp hc _ _
    (body_closed S) (body_closed Sᶜ) (inter_subset_left.trans (interior_subset.trans (body_cover ha S)))
    ⟨u,⟨(bulk_inside S hu).1,hut⟩,(bulk_inside S hu).2⟩
    ⟨v,⟨(bulk_inside Sᶜ hv).1,hvt⟩,(bulk_inside Sᶜ hv).2⟩
  obtain ⟨e,he,hze⟩ := P.rim_at ha hz (fun h => hh (Or.inl (Or.inr ⟨z,h,hzt⟩))) h₁ h₂
  exact hh (Or.inr (mem_iUnion₂.mpr ⟨e,he,z,hze,hzt⟩))

theorem away_bound (ha : Admissible A) {u v : ℝ} (hu : u ∈ Ioo 0 1) (hv : v ∈ Ioo 0 1)
    (h₀ : avoidsLevel S 0 u) (h₁ : avoidsLevel S 1 v) : √(π * mass S) ≤ P.cost S := by
  apply P.from_connected pi_pos.le
  intro T hs hn hc
  obtain ⟨a,ha'⟩ := h₀.miss hu hs hc
  obtain ⟨b,hb'⟩ := h₁.miss hv hs hc
  simpa only [one_mul] using P.patch_iso ha (i := 0) (by decide) hb'
    (m := 1) (Or.inl ⟨rfl,a,ha'⟩) hn hc

/-- Square isoperimetry for any selection of the original components. -/
theorem square_profile (ha : Admissible A) (S : Finset (Piece D)) :
    profile (mass S) ≤ P.cost S := by
  unfold profile
  rcases le_or_gt 1 (P.cost S) with h|h
  · exact (min_le_left _ _).trans h
  obtain ⟨u,hu,h₀⟩ := P.clear_level ha h 0
  obtain ⟨v,hv,h₁⟩ := P.clear_level ha h 1
  have hx := (body_cover ha S ((square_iff (pt u v)).mpr
    ⟨Ioo_subset_Icc_self hu,Ioo_subset_Icc_self hv⟩))
  refine (min_le_right _ _).trans ?_
  rcases hx with hx|hx
  · have hl := P.away_bound ha hu hv (h₀.resolve_left (fun g => g _ hx rfl))
      (h₁.resolve_left (fun g => g _ hx rfl))
    rw [mass_compl,P.cost_compl] at hl
    exact (min_le_right _ _).trans hl
  · exact (min_le_left _ _).trans (P.away_bound ha hu hv (h₀.resolve_right (fun g => g _ hx rfl))
      (h₁.resolve_right (fun g => g _ hx rfl)))

end EdgeMesh.Pairing
end FourEqualAreas
