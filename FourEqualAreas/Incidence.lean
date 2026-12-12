import FourEqualAreas.EdgeMesh

/-! Open segments determine their lengths and cannot border three disjoint
open regions. The reflection argument is local, including for nonconvex cells. -/

noncomputable section
open Set Metric Real

namespace FourEqualAreas.StraightEdge

def axis (L : StraightEdge) (t : ℝ) := L.point (t,0)

theorem axis_isometry (L : StraightEdge) : Isometry L.axis := by
  apply Isometry.of_dist_eq
  intro a b
  unfold axis point
  rw [L.R.symm.isometry.dist_eq,dist_add_left]
  rw [PiLp.dist_eq_of_L2, Fin.sum_univ_two]
  simp only [pt_zero,pt_one,dist_self,zero_pow (by decide : 2 ≠ 0),add_zero,Real.sqrt_sq dist_nonneg]

theorem segment_eq (L : StraightEdge) : L.segment = L.axis '' Ioo 0 L.len := by
  ext z
  constructor
  · rintro ⟨⟨x,y⟩,⟨hx,hy⟩,rfl⟩
    change y = 0 at hy
    subst y
    exact ⟨x,hx,rfl⟩
  · rintro ⟨x,hx,rfl⟩
    exact ⟨(x,0),⟨hx,rfl⟩,rfl⟩

theorem infinite (L : StraightEdge) : L.segment.Infinite := by
  rw [L.segment_eq]
  exact (Ioo_infinite L.length_pos).image L.axis_isometry.injective.injOn

theorem diameter (L : StraightEdge) : diam L.segment = L.len := by
  rw [L.segment_eq,L.axis_isometry.diam_image,Real.diam_Ioo L.length_pos.le,sub_zero]

theorem height_eq {L : StraightEdge} {x : Plane} (hx : x ∈ L.segment) :
    L.R x 1 = L.offset 1 := by
  rw [L.segment_eq] at hx
  obtain ⟨t,_,rfl⟩ := hx
  simp [axis,point]

def patch (L : StraightEdge) (E : Set Plane) :=
  interior {z | z ∈ E ↔ L.R z 1 < L.offset 1}

theorem patch_iff {L : StraightEdge} {E : Set Plane} {x : Plane} (h : x ∈ L.patch E) :
    x ∈ E ↔ L.R x 1 < L.offset 1 := by
  have he := interior_subset h
  exact he

theorem strict_above {L : StraightEdge} {E U : Set Plane} (ho : IsOpen U)
    (hd : Disjoint E U) {x : Plane} (hx : x ∈ L.patch E) (hu : x ∈ U) :
    L.offset 1 < L.R x 1 := by
  let S := L.R '' (L.patch E ∩ U)
  have hs : IsOpen S := L.R.toHomeomorph.isOpenMap _ (isOpen_interior.inter ho)
  let M : Arrangement.Line := ⟨0,1,L.offset 1⟩
  have hf (z : Plane) : M.form z = z 1 := by simp [M,Arrangement.Line.form]
  have ha : S ⊆ Arrangement.above M := by
    apply Arrangement.strict_above (Or.inr one_ne_zero) hs
    rintro _ ⟨z,⟨hz,hz'⟩,rfl⟩
    rw [hf]
    exact le_of_not_gt fun h => disjoint_left.mp hd ((patch_iff hz).mpr h) hz'
  have h : M.d < M.form (L.R x) := ha ⟨x,⟨hx,hu⟩,rfl⟩
  rwa [hf] at h

theorem frontier_mem {E : Set Plane} {L : StraightEdge} (hb : L.Bounds E)
    {x : Plane} (hx : x ∈ L.segment) : x ∈ frontier E := by
  have h : x ∈ L.patch E := (hb hx).2
  refine ⟨?_,fun hi => (height_eq hx).not_lt ((patch_iff h).mp (interior_subset hi))⟩
  by_contra hn
  have hd : Disjoint E (closure E)ᶜ := disjoint_left.mpr fun _ he hne => hne (subset_closure he)
  exact (height_eq hx).not_gt (strict_above isClosed_closure.isOpen_compl hd h hn)

/-- A third open set avoiding both neighbors of an edge has no closure
point on the open edge. Otherwise reflect a nearby point of that set
across the common point to land strictly inside both neighbors. -/
theorem no_third {L K : StraightEdge} {E F G : Set Plane} {x : Plane}
    (he : L.Bounds E) (hf : K.Bounds F) (hx : x ∈ L.segment) (hy : x ∈ K.segment)
    (hd : Disjoint E F) (hg : IsOpen G) (h₁ : Disjoint E G) (h₂ : Disjoint F G) :
    x ∉ closure G := by
  let U := L.patch E ∩ K.patch F
  let reflect (z : Plane) := x + x - z
  have ho : IsOpen U := isOpen_interior.inter isOpen_interior
  have hr : Continuous reflect := continuous_const.sub continuous_id
  have hu : x ∈ U := ⟨(he hx).2,(hf hy).2⟩
  intro h
  obtain ⟨y,⟨hyu,hyr⟩,hyg⟩ := mem_closure_iff.mp h _ (ho.inter (ho.preimage hr))
    ⟨hu,by simpa [reflect] using hu⟩
  have hl := strict_above hg h₁ hyu.1 hyg
  have hk := strict_above hg h₂ hyu.2 hyg
  have hr' : reflect y ∈ U := hyr
  apply disjoint_left.mp hd ((patch_iff hr'.1).mpr ?_) ((patch_iff hr'.2).mpr ?_)
  · simp only [reflect,map_sub,map_add,PiLp.sub_apply,PiLp.add_apply,height_eq hx]
    linarith only [hl]
  · simp only [reflect,map_sub,map_add,PiLp.sub_apply,PiLp.add_apply,height_eq hy]
    linarith only [hk]

end FourEqualAreas.StraightEdge
