import FourEqualAreas.Outside

/-! A smooth unit test field supported near a straight interior edge.
Use coordinates given by a rigid motion, with the edge on the first axis. -/

noncomputable section
open MeasureTheory Real Set Metric

namespace FourEqualAreas

theorem divergence_direction {f : Plane → ℝ} {z : Plane} (hf : DifferentiableAt ℝ f z)
    (n : Plane) : divergence (fun w => f w • n) z = fderiv ℝ f z n := by
  have hn : n 0 • EuclideanSpace.single 0 (1:ℝ) + n 1 • EuclideanSpace.single 1 (1:ℝ) = n := by
    rw [← pt_eq]
    exact coords.symm_apply_apply n
  rw [divergence, fderiv_smul_const hf n, Fin.sum_univ_two]
  simp only [ContinuousLinearMap.smulRight_apply, PiLp.smul_apply, smul_eq_mul]
  have he := congrArg (fderiv ℝ f z) hn
  simp only [map_add, map_smul, smul_eq_mul] at he
  linarith only [he]

structure EdgeBox where
  R : Plane ≃ₗᵢ[ℝ] Plane
  offset : Plane
  len : ℝ
  r : ℝ
  length_pos : 0 < len
  radius_pos : 0 < r

namespace EdgeBox

def chart (B : EdgeBox) : Plane ≃ᵐ ℝ × ℝ :=
  (B.R.toMeasurableEquiv.trans (MeasurableEquiv.subRight B.offset)).trans coords

def x (B : EdgeBox) (z : Plane) := (B.R z) 0 - B.offset 0
def y (B : EdgeBox) (z : Plane) := (B.R z) 1 - B.offset 1
def rect (B : EdgeBox) := B.chart ⁻¹' (Icc (-B.r) (B.len+B.r) ×ˢ Icc (-B.r) B.r)
def normal (B : EdgeBox) := B.R.symm (EuclideanSpace.single 1 1)

theorem measure (B : EdgeBox) : MeasurePreserving B.chart volume volume :=
  coords_preserving.comp ((measurePreserving_sub_right volume B.offset).comp B.R.measurePreserving)

theorem coords_smooth (B : EdgeBox) (i : Fin 2) :
    ContDiff ℝ 1 (fun z => B.R z i - B.offset i) :=
  (((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff).comp B.R.contDiff).sub contDiff_const

theorem closed (B : EdgeBox) : IsClosed B.rect := by
  have hc : Continuous B.chart := ((B.coords_smooth 0).continuous).prodMk (B.coords_smooth 1).continuous
  exact (isClosed_Icc.prod isClosed_Icc).preimage hc

def along (B : EdgeBox) : ContDiffBump (B.len/2) :=
  ⟨B.len/2, B.len/2 + B.r, half_pos B.length_pos, lt_add_of_pos_right _ B.radius_pos⟩

def across (B : EdgeBox) : ContDiffBump (0:ℝ) :=
  ⟨B.r/2, B.r, half_pos B.radius_pos, half_lt_self B.radius_pos⟩

def w (B : EdgeBox) (z : Plane) := B.along (B.x z) * B.across (B.y z)
def field (B : EdgeBox) (z : Plane) := B.w z • B.normal

theorem smooth (B : EdgeBox) : ContDiff ℝ 1 B.w :=
  ((B.along.contDiff (n := 1)).comp (B.coords_smooth 0)).mul
    ((B.across.contDiff (n := 1)).comp (B.coords_smooth 1))

theorem support (B : EdgeBox) : tsupport B.field ⊆ B.rect := by
  refine closure_minimal ?_ B.closed
  intro z hz
  have hw : B.w z ≠ 0 := by
    intro h
    exact hz (by rw [field,h,zero_smul])
  obtain ⟨hu,hv⟩ := mul_ne_zero_iff.mp hw
  have hx : dist (B.x z) (B.len/2) < B.len/2+B.r :=
    lt_of_not_ge fun h => hu (B.along.zero_of_le_dist h)
  have hy : dist (B.y z) 0 < B.r :=
    lt_of_not_ge fun h => hv (B.across.zero_of_le_dist h)
  rw [Real.dist_eq,abs_lt] at hx
  rw [Real.dist_eq,sub_zero,abs_lt] at hy
  change B.x z ∈ Icc (-B.r) (B.len+B.r) ∧ B.y z ∈ Icc (-B.r) B.r
  exact ⟨⟨by linarith only [hx.1],by linarith only [hx.2]⟩,hy.1.le,hy.2.le⟩

def test (B : EdgeBox) (hi : B.rect ⊆ interior square) : InteriorTest := by
  refine ⟨B.field,⟨B.smooth.smul contDiff_const,?_,?_⟩,B.support.trans hi⟩
  · exact square_compact.of_isClosed_subset (isClosed_tsupport _)
      (B.support.trans (hi.trans interior_subset))
  · intro z
    have hn : ‖B.normal‖ = 1 := by simp [normal]
    rw [field, norm_smul, hn, mul_one, w, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg B.along.nonneg, abs_of_nonneg B.across.nonneg]
    exact (mul_le_of_le_one_left B.across.nonneg B.along.le_one).trans B.across.le_one

theorem slide (B : EdgeBox) (z : Plane) (t : ℝ) :
    B.w (z + t • B.normal) = B.along (B.x z) * B.across (B.y z + t) := by
  simp [w,x,y,normal,EuclideanSpace.single_apply]
  left
  congr 1
  ring

theorem div (B : EdgeBox) (z : Plane) :
    divergence B.field z = B.along (B.x z) * deriv B.across (B.y z) := by
  have hd := B.smooth.differentiable le_rfl z
  unfold field
  rw [divergence_direction hd]
  have h₁ : HasDerivAt (fun t : ℝ => z + t • B.normal) B.normal 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const B.normal).const_add z
  have h := (B.smooth.differentiable le_rfl (z + (0:ℝ) • B.normal)).hasFDerivAt.comp_hasDerivAt 0 h₁
  simp only [Function.comp_def, B.slide, zero_smul, add_zero] at h
  have h₂ := (((B.across.contDiff (n := 1)).differentiable le_rfl (B.y z + (0:ℝ))).hasDerivAt.comp
    (0:ℝ) ((hasDerivAt_id' (0:ℝ)).const_add (B.y z))).const_mul (B.along (B.x z))
  simp only [Function.comp_def, add_zero, mul_one] at h₂
  exact h.unique h₂

end EdgeBox
end FourEqualAreas
