import FourEqualAreas.StraightEdge

/-! In a bounded open convex set, a nonempty slice by a proper line
is a straight open segment. Orient it by the sign of the defining form. -/

noncomputable section
open Set Metric Real

namespace FourEqualAreas.Arrangement

def Line.level (M : Line) := {z | M.form z = M.d}

/-- Rotate coordinates so the last coordinate increases along the normal. -/
theorem Line.coordinates {M : Line} (hp : M.proper) :
    ∃ (R : Plane ≃ₗᵢ[ℝ] Plane) (c : ℝ), ∀ z,
      (z ∈ M.level ↔ R z 1 = c) ∧ (z ∈ below M ↔ R z 1 < c) := by
  let r := √(M.a^2 + M.b^2)
  have hpos : 0 < M.a^2 + M.b^2 := by
    rcases hp with h | h
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h)
  have hr : 0 < r := Real.sqrt_pos.mpr hpos
  let f (z : Plane) := pt ((M.b*z 0-M.a*z 1)/r) (M.form z/r)
  have hf : IsLinearMap ℝ f := by
    constructor
    · intro x y
      ext i
      fin_cases i <;> simp [f,form] <;> ring
    · intro a x
      ext i
      fin_cases i <;> simp [f,form] <;> ring
  have hn (z : Plane) : ‖f z‖ = ‖z‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs,
      f, pt_zero, pt_one, form, div_pow, ← add_div]
    rw [div_eq_iff (pow_ne_zero 2 hr.ne'), show r^2 = _ from Real.sq_sqrt hpos.le]
    ring
  let g : Plane →ₗᵢ[ℝ] Plane := ⟨IsLinearMap.mk' f hf, hn⟩
  refine ⟨g.toLinearIsometryEquiv rfl,M.d/r,fun z => ?_⟩
  change (M.form z = M.d ↔ f z 1 = M.d/r) ∧ (M.form z < M.d ↔ f z 1 < M.d/r)
  simp only [f,pt_one,div_left_inj' hr.ne',div_lt_div_iff_of_pos_right hr,and_self]

theorem open_interval {S : Set ℝ} (ho : IsOpen S) (hc : IsConnected S)
    (hl : BddBelow S) (hu : BddAbove S) : ∃ a b, a < b ∧ S = Ioo a b := by
  have hs : S ⊆ Ioo (sInf S) (sSup S) := by
    intro x hx
    obtain ⟨l,u,⟨hlx,hxu⟩,h⟩ := mem_nhds_iff_exists_Ioo_subset.mp (ho.mem_nhds hx)
    obtain ⟨y,hy,hy'⟩ := exists_between hlx
    obtain ⟨z,hz,hz'⟩ := exists_between hxu
    exact ⟨(csInf_le hl (h ⟨hy,hy'.trans hxu⟩)).trans_lt hy',
      hz.trans_le (le_csSup hu (h ⟨hlx.trans hz,hz'⟩))⟩
  exact ⟨_,_,nonempty_Ioo.mp (hc.nonempty.mono hs),
    Subset.antisymm hs (hc.Ioo_csInf_csSup_subset hl hu)⟩

theorem line_interval {M : Line} {U : Set Plane} (ho : IsOpen U) (hc : Convex ℝ U)
    (hi : U ⊆ interior square) (hn : (U ∩ M.level).Nonempty)
    (R : Plane ≃ₗᵢ[ℝ] Plane) (c : ℝ) (hr : ∀ z, z ∈ M.level ↔ R z 1 = c) :
    ∃ a b, a < b ∧ (fun z => R z 0) '' (U ∩ M.level) = Ioo a b := by
  let f (z : Plane) := R z 0
  have hf : Continuous f := (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).comp R.continuous
  have hK := square_compact.image hf
  have hsub : f '' (U ∩ M.level) ⊆ f '' square :=
    image_mono (inter_subset_left.trans (hi.trans interior_subset))
  have hc' : Convex ℝ M.level := convex_hyperplane M.linear M.d
  refine open_interval ?_ (((hc.inter hc').isConnected hn).image f hf.continuousOn)
    (hK.bddBelow.mono hsub) (hK.bddAbove.mono hsub)
  let g (x : ℝ) := R.symm (pt x c)
  have hg : Continuous g := R.symm.continuous.comp (continuous_pt continuous_id continuous_const)
  have he : f '' (U ∩ M.level) = g ⁻¹' U := by
    ext x
    constructor
    · rintro ⟨z,⟨hz,hm⟩,rfl⟩
      have he : pt (f z) c = R z := by
        ext i
        fin_cases i <;> simp [f,(hr z).mp hm]
      simpa only [mem_preimage,g,he,R.symm_apply_apply] using hz
    · intro hx
      exact ⟨g x, ⟨hx,(hr _).mpr (by simp [g])⟩,by simp [f,g]⟩
  rw [he]
  exact ho.preimage hg

theorem line_slice {M : Line} {U E : Set Plane} (hp : M.proper) (ho : IsOpen U)
    (hc : Convex ℝ U) (hi : U ⊆ interior square) (hn : (U ∩ M.level).Nonempty)
    (h : U ∩ E = U ∩ below M) :
    ∃ L : StraightEdge, L.segment = U ∩ M.level ∧ L.Bounds E := by
  obtain ⟨R,c,hr⟩ := M.coordinates hp
  obtain ⟨a,b,hab,hs⟩ := line_interval ho hc hi hn R c (fun z => (hr z).1)
  let L : StraightEdge := ⟨R,pt a c,b-a,sub_pos.mpr hab⟩
  have he (x : ℝ) : R (L.point (x,0)) = pt (a+x) c := by
    change R (R.symm (pt a c + pt x 0)) = pt (a+x) c
    rw [R.apply_symm_apply]
    ext i
    fin_cases i <;> simp
  have eq : L.segment = U ∩ M.level := by
    ext z
    constructor
    · rintro ⟨⟨x,y⟩,⟨hx,hy⟩,rfl⟩
      change x ∈ Ioo 0 (b-a) at hx
      change y = 0 at hy
      subst y
      have hm : a+x ∈ (fun z => R z 0) '' (U ∩ M.level) := by
        rw [hs]
        exact ⟨by linarith only [hx.1],by linarith only [hx.2]⟩
      obtain ⟨z,hz,hz'⟩ := hm
      have hid : z = L.point (x,0) := by
        apply R.injective
        rw [he]
        ext i
        fin_cases i
        · exact hz'
        · exact (hr z).1.mp hz.2
      exact hid ▸ hz
    · intro hz
      have hx : R z 0 ∈ Ioo a b := hs ▸ (show R z 0 ∈ (fun z => R z 0) '' (U ∩ M.level)
        from ⟨z,hz,rfl⟩)
      refine ⟨(R z 0 - a,0),⟨?_,rfl⟩,?_⟩
      · exact ⟨sub_pos.mpr hx.1,sub_lt_sub_right hx.2 a⟩
      · apply R.injective
        rw [he]
        ext i
        fin_cases i <;> simp [(hr z).1.mp hz.2]
  refine ⟨L,eq,?_⟩
  unfold StraightEdge.Bounds
  rw [eq]
  refine subset_inter (inter_subset_left.trans hi) (inter_subset_left.trans (interior_maximal ?_ ho))
  intro z hz
  change z ∈ E ↔ R z 1 < c
  rw [← (hr z).2]
  exact ⟨fun he => (show z ∈ U ∩ below M from h ▸ (show z ∈ U ∩ E from ⟨hz,he⟩)).2,
    fun he => (show z ∈ U ∩ E from h.symm ▸ (show z ∈ U ∩ below M from ⟨hz,he⟩)).2⟩

end FourEqualAreas.Arrangement
