import FourEqualAreas.BoxMask

/-! Multiply four smooth ramps to obtain the cutoff inside a tile. -/
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace FourEqualAreas.Repair

def ramp (δ : ℝ) (f : Plane → ℝ) (z : Plane) := smoothTransition (δ⁻¹ * f z)

theorem ramp_control {δ C : ℝ} (hd : 0 < δ) (hc : 0 ≤ C)
    (hb : ∀ t, ‖fderiv ℝ smoothTransition t‖ ≤ C) {f : Plane → ℝ}
    (hf : ContDiff ℝ 1 f) (hu : ∀ z, ‖fderiv ℝ f z‖ ≤ 1) : Control (ramp δ f) (C/δ) := by
  have hg : ContDiff ℝ 1 (fun z => δ⁻¹ * f z) := contDiff_const.mul hf
  have ht : ContDiff ℝ 1 smoothTransition := smoothTransition.contDiff
  refine ⟨ht.comp hg,fun _ => ⟨smoothTransition.nonneg _,smoothTransition.le_one _⟩,?_⟩
  intro z
  change ‖fderiv ℝ (smoothTransition ∘ fun z => δ⁻¹ * f z) z‖ ≤ _
  rw [fderiv_comp z (ht.differentiable le_rfl _) (hg.differentiable le_rfl z),
    fderiv_const_mul (hf.differentiable le_rfl z),div_eq_mul_inv]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul (hb _) ?_ (norm_nonneg _) hc)
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hd)]
  exact mul_le_of_le_one_right (inv_pos.mpr hd).le (hu z)

def band (δ : ℝ) (i : Fin 2) (a b : ℝ) :=
  ramp δ (fun z => z i-a) * ramp δ (fun z => b-z i)

theorem band_control {δ C : ℝ} (hd : 0 < δ) (hc : 0 ≤ C)
    (hb : ∀ t, ‖fderiv ℝ smoothTransition t‖ ≤ C) (i : Fin 2) (a b : ℝ) :
    Control (band δ i a b) (C/δ+C/δ) := by
  let f : Plane →L[ℝ] ℝ := EuclideanSpace.proj i
  have hn : ‖f‖ ≤ 1 := f.opNorm_le_bound zero_le_one (fun z => by
    rw [one_mul]; exact PiLp.norm_apply_le z i)
  have h₁ : Control (ramp δ (fun z => f z-a)) (C/δ) := by
    apply ramp_control hd hc hb (f.contDiff.sub contDiff_const)
    intro z
    rw [fderiv_sub_const,f.fderiv]
    exact hn
  have h₂ : Control (ramp δ (fun z => b-f z)) (C/δ) := by
    apply ramp_control hd hc hb (contDiff_const.sub f.contDiff)
    intro z
    rw [fderiv_const_sub,f.fderiv,norm_neg]
    exact hn
  exact h₁.mul h₂

theorem band_out {δ : ℝ} (hd : 0 < δ) {i : Fin 2} {a b : ℝ} {z : Plane}
    (hz : z i ∉ Icc a b) : band δ i a b z = 0 := by
  simp only [band,Pi.mul_apply,ramp]
  rcases lt_or_ge (z i) a with h|h
  · rw [smoothTransition.zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos
      (inv_pos.mpr hd).le (sub_nonpos.mpr h.le)),zero_mul]
  · have hv : b ≤ z i := le_of_not_gt fun he => hz ⟨h,he.le⟩
    rw [smoothTransition.zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos
      (inv_pos.mpr hd).le (sub_nonpos.mpr hv)),mul_zero]

theorem band_in {δ : ℝ} (hd : 0 < δ) {i : Fin 2} {a b : ℝ} {z : Plane}
    (hz : z i ∈ Icc (a+2*δ) (b-2*δ)) : band δ i a b =ᶠ[𝓝 z] 1 := by
  have hf : Continuous (fun x : Plane => x i) := PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) i
  have h : Ioo (a+δ) (b-δ) ∈ 𝓝 (z i) :=
    Ioo_mem_nhds (by linarith [hz.1]) (by linarith [hz.2])
  filter_upwards [hf.continuousAt (x := z) h] with x hx
  change x i ∈ Ioo _ _ at hx
  have hu (r : ℝ) (hr : δ ≤ r) : smoothTransition (δ⁻¹ * r) = 1 :=
    smoothTransition.one_of_one_le (by rw [← div_eq_inv_mul,le_div_iff₀ hd,one_mul]; exact hr)
  simp only [band,Pi.mul_apply,ramp,Pi.one_apply,hu (x i-a) (by linarith [hx.1]),
    hu (b-x i) (by linarith [hx.2]),one_mul]

namespace Tile
variable (B : Tile)
def mask (δ : ℝ) := band δ 0 B.x (B.x+B.s) * band δ 1 B.y (B.y+B.s)

theorem mask_control {δ C : ℝ} (hd : 0 < δ) (hc : 0 ≤ C)
    (hb : ∀ t, ‖fderiv ℝ smoothTransition t‖ ≤ C) : Control (B.mask δ) (4*C/δ) := by
  rw [show 4*C/δ = C/δ+C/δ+(C/δ+C/δ) by ring]
  exact (band_control hd hc hb _ _ _).mul (band_control hd hc hb _ _ _)

theorem mask_out {δ : ℝ} (hd : 0 < δ) {z : Plane} (hz : z ∉ B.region) :
    B.mask δ =ᶠ[𝓝 z] 0 := by
  have ho : IsOpen B.regionᶜ := (rect_closed _ _ _ _).isOpen_compl
  filter_upwards [ho.mem_nhds hz] with x hx
  by_cases h : x 0 ∈ Icc B.x (B.x+B.s)
  · have hn : x 1 ∉ Icc B.y (B.y+B.s) := fun g => hx ⟨h,g⟩
    simp only [mask,Pi.mul_apply,band_out hd hn,mul_zero,Pi.zero_apply]
  · simp only [mask,Pi.mul_apply,band_out hd h,zero_mul,Pi.zero_apply]

theorem mask_in {δ : ℝ} (hd : 0 < δ) {z : Plane} (hz : z ∈ B.core δ) :
    B.mask δ =ᶠ[𝓝 z] 1 := by
  simpa using (band_in hd hz.1).mul (band_in hd hz.2)

end Tile
end FourEqualAreas.Repair
