import FourEqualAreas.SmoothSequence

/-! Integration by parts for compactly supported interior tests,
derived directly from the square flux formula. -/
noncomputable section
open MeasureTheory Set
namespace FourEqualAreas.Approx

theorem outside_zero {X : Plane → Plane} (h : tsupport X ⊆ interior square)
    {z : Plane} (hz : z ∉ interior square) : X z = 0 :=
  by_contra fun hn => hz (h (subset_tsupport X hn))

theorem zero_integral {X : Plane → Plane} (hx : ContDiff ℝ 1 X)
    (hs : tsupport X ⊆ interior square) : (∫ z in square, divergence X z) = 0 := by
  have hc : HasCompactSupport X := IsCompact.of_isClosed_subset square_compact
    (isClosed_tsupport X) (hs.trans interior_subset)
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuous hx.continuous
  have hpos : 0 < C+1 := by linarith only [hC 0,norm_nonneg (X 0)]
  let c := (C+1)⁻¹
  let Y (x : Plane) := c • X x
  have hy : TestField Y := by
    refine ⟨contDiff_const.smul hx,hc.smul_left (f := fun _ => c),fun z => ?_⟩
    unfold Y
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hpos),inv_mul_le_iff₀ hpos]
    linarith only [hC z]
  have hz (z : Plane) (i : Fin 2) (he : z i = 0 ∨ z i = 1) : Y z = 0 := by
    have hn : z ∉ interior square := by
      intro h
      rcases he with h'|h'
      · exact (inside_coords h i).1.ne' h'
      · exact (inside_coords h i).2.ne h'
    unfold Y
    rw [outside_zero hs hn,smul_zero]
  have e : (∫ z in square, divergence Y z) = 0 := by
    rw [square_flux _ hy]
    simp only [hz (pt 1 _) 0 (Or.inr rfl),hz (pt 0 _) 0 (Or.inl rfl),
      hz (pt _ 1) 1 (Or.inr rfl),hz (pt _ 0) 1 (Or.inl rfl),sub_self,
      intervalIntegral.integral_zero,add_zero]
  have hd (z) : divergence Y z = c * divergence X z := by
    unfold divergence Y
    rw [fderiv_fun_const_smul (hx.differentiable le_rfl z),Finset.mul_sum]
    simp only [ContinuousLinearMap.smul_apply,PiLp.smul_apply,smul_eq_mul]
  simp_rw [hd,integral_const_mul] at e
  exact (mul_eq_zero.mp e).resolve_left (inv_pos.mpr hpos).ne'

theorem div_product {f : Plane → ℝ} (h : ContDiff ℝ 1 f) (X : InteriorTest) (z : Plane) :
    divergence (fun w => f w • X.val w) z =
      f z * divergence X.val z + fderiv ℝ f z (X.val z) := by
  have he (v : Plane) (L : Plane →L[ℝ] ℝ) : L v =
      L (EuclideanSpace.single 0 1)*v 0 + L (EuclideanSpace.single 1 1)*v 1 := by
    have ha : pt (v 0) (v 1) = v := coords.symm_apply_apply v
    rw [← ha,pt_zero,pt_one,pt_eq,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    ring
  unfold divergence
  rw [fderiv_fun_smul (h.differentiable le_rfl z) (X.property.1.1.differentiable le_rfl z),
    he (X.val z) (fderiv ℝ f z)]
  simp only [Fin.sum_univ_two,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  ring

theorem parts {f : Plane → ℝ} (h : ContDiff ℝ 1 f) (X : InteriorTest) :
    (∫ z, f z * divergence X.val z) = ∫ z in square, -fderiv ℝ f z (X.val z) := by
  have hi := inside_integrable (h.continuous.mul (continuous_div X.property.1)) (Subset.refl square)
  have hj := inside_integrable ((h.continuous_fderiv le_rfl).clm_apply X.property.1.1.continuous)
    (Subset.refl square)
  have hz (z : Plane) (h' : z ∉ square) : f z * divergence X.val z = 0 := by
    have hn : z ∉ tsupport X.val := fun hu => h' (interior_subset (X.property.2 hu))
    simp [divergence,fderiv_of_notMem_tsupport ℝ hn]
  have he := zero_integral (h.smul X.property.1.1)
    ((tsupport_smul_subset_right f X.val).trans X.property.2)
  simp_rw [div_product h X,integral_add hi hj] at he
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz,integral_neg]
  exact eq_neg_of_add_eq_zero_left he

def energy (f : Plane → ℝ) := ∫ z in square, ‖fderiv ℝ f z‖

theorem energy_budget {f : Plane → ℝ} (h : ContDiff ℝ 1 f) : Budget f (energy f) := by
  intro X
  rw [parts h X]
  have hj := inside_integrable ((h.continuous_fderiv le_rfl).clm_apply X.property.1.1.continuous)
    (Subset.refl square)
  refine integral_mono hj.neg (inside_integrable (h.continuous_fderiv le_rfl).norm
    (Subset.refl square)) (fun z => ?_)
  exact (neg_le_abs _).trans (((fderiv ℝ f z).le_opNorm (X.val z)).trans
    (mul_le_of_le_one_right (norm_nonneg _) (X.property.1.2.2 z)))

end FourEqualAreas.Approx
