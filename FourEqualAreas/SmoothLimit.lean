import FourEqualAreas.SmoothBudget

/-! Convergence of the inset averages. At a point of the unit square
the displaced kernel lies in a disk of three times the radius.
Lebesgue differentiation still applies to this family. -/
noncomputable section
open MeasureTheory Set Function Filter Metric Real MeasureTheory.Measure ContinuousLinearMap
open scoped Topology Convolution
namespace FourEqualAreas.Collar

def seq (n : ℕ) : Collar :=
  ⟨(1/8)*(1/((n:ℝ)+1)),by positivity,by
    have h : (1:ℝ)/(n+1) ≤ 1 := by rw [div_le_iff₀ (by positivity)]; simp
    linarith⟩

theorem seq_zero : Tendsto (fun n => (seq n).d) atTop (𝓝 0) := by
  simpa only [mul_zero] using
    tendsto_const_nhds (x := (1/8:ℝ)) |>.mul tendsto_one_div_add_atTop_nhds_zero_nat

theorem ratio_one : Tendsto (fun n => (seq n).ratio) atTop (𝓝 1) := by
  simpa only [mul_zero,sub_zero] using
    tendsto_const_nhds (x := (1:ℝ)) |>.sub ((tendsto_const_nhds (x := (2:ℝ))).mul seq_zero)

variable (D : Collar)

theorem kernel_near {z : Plane} (hz : z ∈ square) :
    support (fun y => D.density (D.center z - y)) ⊆ closedBall z (3*D.d) := by
  intro y hy
  have h := D.density_small (y := D.center z - y) hy
  rw [← dist_eq_norm,dist_comm] at h
  rw [mem_closedBall]
  refine (dist_triangle y (D.center z) z).trans ?_
  linarith only [D.displacement hz,h]

theorem kernel_bound (z x : Plane) :
    |D.density (D.center z - x)| ≤ 36 / volume.real (closedBall z (3*D.d)) := by
  have hd := D.pos
  rw [abs_of_nonneg (show 0 ≤ D.density _ from D.kernel.nonneg_normed _)]
  refine (D.kernel.normed_le_div_measure_closedBall_rIn volume _).trans_eq ?_
  rw [addHaar_real_closedBall _ _ D.kernel.rIn_pos.le,
    addHaar_real_closedBall _ _ (by positivity),finrank_euclideanSpace,Fintype.card_fin]
  change 1 / ((D.d/2)^2 * _) = _
  rw [show (3*D.d)^2 * volume.real (ball (0:Plane) 1) =
    36*((D.d/2)^2 * volume.real (ball (0:Plane) 1)) by ring,
    div_eq_mul_inv (36:ℝ),mul_inv_rev,div_eq_mul_inv]
  ring

theorem converge {f : Plane → ℝ} (hf : LocallyIntegrable f volume) :
    ∀ᵐ z ∂volume.restrict square,
      Tendsto (fun n => (seq n).smoothValue f z) atTop (𝓝 (f z)) := by
  have h₁ : Tendsto (fun n => 3*(seq n).d) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall
      (fun n => mul_pos (by norm_num : (0:ℝ) < 3) (seq n).pos)⟩
    simpa only [mul_zero] using (tendsto_const_nhds (x := (3:ℝ))).mul seq_zero
  filter_upwards [ae_restrict_mem square_measurable,ae_restrict_of_ae
    ((Besicovitch.vitaliFamily volume).ae_tendsto_average_norm_sub hf)] with z hz h
  have ha := (h.comp (Besicovitch.tendsto_filterAt volume z)).comp h₁
  simp only at ha
  simp only [smoothValue,convolution_eq_swap,lsmul_apply]
  apply tendsto_integral_smul_of_tendsto_average_norm_sub 36 ha
  · exact Eventually.of_forall fun _ => hf.integrableOn_isCompact (isCompact_closedBall _ _)
  · apply tendsto_const_nhds.congr
    intro n
    rw [← integral_neg_eq_self]
    simp only [sub_neg_eq_add,integral_add_left_eq_self,density,ContDiffBump.integral_normed]
  · exact Eventually.of_forall fun n => (seq n).kernel_near hz
  · exact Eventually.of_forall fun n => (seq n).kernel_bound z

end FourEqualAreas.Collar
