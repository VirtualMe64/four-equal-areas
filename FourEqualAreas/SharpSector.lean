import FourEqualAreas.WingArea

/-! Sharp corner estimate from supporting lines. The middle angular
interval is charged to the apex itself. This avoids constructing a
polygonal boundary walk or assuming a convex patch. -/
noncomputable section
open Real Set MeasureTheory
namespace FourEqualAreas
namespace Corner

theorem middle {H : ℝ → ℝ} (hc : Continuous H) {p q a b : ℝ}
    (ha : a ∈ Icc 0 (π/4)) (hb : b ∈ Icc 0 (π/4))
    (ht : ∀ t ∈ Icc (0:ℝ) (π/2), p*cos t + q*sin t ≤ H t) :
    (∫ t in (0:ℝ)..a, H t) + (∫ t in (0:ℝ)..b, swapAngle H t) +
      (p*(cos b-sin a) + q*(cos a-sin b)) ≤ ∫ t in (0:ℝ)..π/2, H t := by
  have hl : a ≤ π/2-b := by linarith [ha.2,hb.2]
  have hf : Continuous (fun t => p*cos t) := continuous_const.mul continuous_cos
  have hg : Continuous (fun t => q*sin t) := continuous_const.mul continuous_sin
  have h := intervalIntegral.integral_mono_on (μ := volume) hl ((hf.add hg).intervalIntegrable _ _)
    (hc.intervalIntegrable _ _) (fun t he => ht t
      ⟨ha.1.trans he.1,he.2.trans (sub_le_self _ hb.1)⟩)
  rw [intervalIntegral.integral_add (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,integral_cos,
    integral_sin,sin_pi_div_two_sub,cos_pi_div_two_sub] at h
  unfold swapAngle
  rw [intervalIntegral.integral_comp_sub_left,sub_zero,
    ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 (π/2-b))
      (hc.intervalIntegrable (π/2-b) (π/2)),
    ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 a)
      (hc.intervalIntegrable a (π/2-b))]
  linarith only [h]

theorem scaled_sector {H : ℝ → ℝ} (hc : Continuous H) {p q k A : ℝ}
    (hk : 0 < k) (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : k*(p+q) = 2*tip)
    (ht : ∀ t ∈ Icc (0:ℝ) (π/2), p*cos t + q*sin t ≤ H t)
    (hm : A ≤ (∫ t in (0:ℝ)..q, wing H k t) + (∫ t in (0:ℝ)..p, wing (swapAngle H) k t) - p*q) :
    1/4 + k^2 * A ≤ radius*k*((∫ t in (0:ℝ)..π/2, H t) - c*(p+q)) := by
  have hp' : k*p ∈ Icc 0 (2*tip) := ⟨mul_nonneg hk.le hp,by nlinarith⟩
  have hq' : k*q ∈ Icc 0 (2*tip) := ⟨mul_nonneg hk.le hq,by nlinarith⟩
  have hl := mul_le_mul_of_nonneg_left hm (sq_nonneg k)
  rw [mul_sub,mul_add,wing_integral hc hk hq',wing_integral (swap_cont hc) hk hp'] at hl
  have hu := mul_le_mul_of_nonneg_left (middle hc (turn_range hq') (turn_range hp') ht)
    (mul_pos radius_pos hk).le
  have hv := tip_minimum hp'.1 hq'.1 (by rw [← mul_add,hs])
  unfold offset at hv
  have he := congrArg (fun t => k*p*t) (turn_sin hq')
  have hf := congrArg (fun t => k*q*t) (turn_sin hp')
  dsimp only at he hf
  linarith only [hl,hu,hv,he,hf]

end Corner
open Corner

namespace Frame.Sector
variable {A : Cells} {D : ∀ i, Division (A i)} {M : EdgeMesh D} {S : Finset (Piece D)}
  {F : Frame} (H : F.Sector S)

include H in
theorem apex :
    ∃ z ∈ body S, 0 < F.X z + F.Y z ∧ ∀ w ∈ body S, F.X w + F.Y w ≤ F.X z + F.Y z := by
  obtain ⟨z,hz,he⟩ := (body_compact S).exists_isMaxOn ⟨_,H.origin⟩
    (F.X_cont.add F.Y_cont).continuousOn
  obtain ⟨c,hc,_⟩ := body_mem.mp H.origin
  obtain ⟨w,hw⟩ := piece_nonempty c
  have hh := F.strict (piece_inside c hw)
  exact ⟨z,hz,(add_pos hh.1.1 hh.2.1).trans_le (he (body_mem.mpr ⟨c,hc,subset_closure hw⟩)),
    fun _ hg => he hg⟩

include H in
/-- Interior edge cost minus the largest normalized diagonal coordinate
is bounded below by the sharp area term. -/
theorem sharp (P : M.Pairing) (ha : Admissible A) :
    ∃ l : ℝ, 0 ≤ l ∧ (∀ z ∈ body S, c*(F.X z + F.Y z) ≤ l) ∧
      2 * √(FourEqualAreas.v*mass S) ≤ P.cost S - l := by
  obtain ⟨z,hz,hn,hm⟩ := H.apex
  have hc : 0 ≤ c := by unfold c; positivity
  refine ⟨c*(F.X z + F.Y z),mul_nonneg hc hn.le,fun w hw => mul_le_mul_of_nonneg_left (hm w hw) hc,?_⟩
  let k := 2*tip/(F.X z + F.Y z)
  have hk : 0 < k := div_pos (mul_pos (by norm_num) tip_pos) hn
  have hs : k*(F.X z + F.Y z) = 2*tip := div_mul_cancel₀ _ hn.ne'
  obtain ⟨hp,hq⟩ := F.limits (body_square S hz)
  have ht := fun t ht => P.support_le ha H hz (θ := t) ht
  have he := wing_area ha (P.envelope_cont S) (fun _ hw _ h => P.support_le ha H hw h)
    hk hp.1 hq.1 hs hm ht
  have hh := scaled_sector (P.envelope_cont S) hk hp.1 hq.1 hs ht he
  rw [P.envelope_integral] at hh
  exact rescale (mass_nonneg S) hk hh

end Frame.Sector
end FourEqualAreas
