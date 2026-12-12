import FourEqualAreas.SmoothResidual

/-! From a small Lipschitz residual to a smooth lower envelope, with
the prescribed cost tolerance at every stage. -/
noncomputable section
open Set MeasureTheory Filter
open scoped Topology NNReal
namespace FourEqualAreas.Approx

theorem residual_envelope {f v : Scalar} {δ : ℝ} (hd : 0 < δ) (hf : ContDiff ℝ 1 f)
    (he : ∀ x ∈ square, ∀ y ∈ square,
      (v x - f x) - (v y - f y) ≤ δ * dist x y) :
    Nonempty (Envelope v (energy f + δ)) := by
  let K : ℝ≥0 := ⟨δ,hd.le⟩
  have hl : LipschitzOnWith K (fun x => v x - f x) square := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro x hx y hy
    rw [Real.dist_eq,abs_le]
    refine ⟨?_,he x hx y hy⟩
    have h := he y hy x hx
    rw [dist_comm] at h
    change -(δ*dist x y) ≤ _
    linarith only [h]
  obtain ⟨g,hg,heq⟩ := hl.extend_real
  let w (m : ℕ) (z : Plane) := f z + blur (Collar.seq m) g z - δ*(Collar.seq m).d
  have hr (m : ℕ) (z : Plane) : |blur (Collar.seq m) g z - g z| ≤ δ*(Collar.seq m).d :=
    blur_close hg _ _
  refine ⟨⟨w,fun m => (hf.add (blur_smooth hg (Collar.seq m))).sub contDiff_const,
    ?_,?_,fun m => energy_perturb hf (blur_smooth hg _) (blur_lipschitz hg _) _⟩⟩
  · intro m z hz
    have he' : v z-f z = g z := heq hz
    unfold w
    linarith only [he',(abs_le.mp (hr m z)).2]
  · intro z hz
    have he' : v z-f z = g z := heq hz
    have ht : Tendsto (fun m => δ*(Collar.seq m).d) atTop (𝓝 0) := by
      simpa only [mul_zero] using Collar.seq_zero.const_mul δ
    have hu : Tendsto (fun m => blur (Collar.seq m) g z - g z) atTop (𝓝 0) :=
      squeeze_zero_norm (fun m => hr m z) ht
    have hv : Tendsto (fun m => blur (Collar.seq m) g z) atTop (𝓝 (g z)) := by
      simpa only [sub_add_cancel,zero_add] using hu.add_const (g z)
    have hx := (hv.const_add (f z)).sub ht
    rw [sub_zero,← he',add_sub_cancel] at hx
    exact hx

end FourEqualAreas.Approx
