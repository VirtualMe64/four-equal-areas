import FourEqualAreas.WingIntegral

/-! Two graphs covering a corner region. Only the portion to the right
of the apex is counted under the first graph. -/
noncomputable section
open MeasureTheory Real Set
open scoped ENNReal
namespace FourEqualAreas.Corner

def graphBox (b q : ℝ) (f : ℝ → ℝ) :=
  {p : ℝ × ℝ | p.1 ∈ Icc 0 q ∧ p.2 ∈ Icc b (f p.1)}

theorem graph_area {Z : Plane → ℝ × ℝ} (hz : MeasurePreserving Z volume volume)
    {b q : ℝ} (hq : 0 ≤ q) {f : ℝ → ℝ} (hf : Continuous f) (hb : ∀ x ∈ Icc 0 q, b ≤ f x) :
    0 ≤ (∫ t in (0:ℝ)..q, f t) - q*b ∧
    volume (Z ⁻¹' graphBox b q f) = ENNReal.ofReal ((∫ t in (0:ℝ)..q, f t) - q*b) := by
  have hm : MeasurableSet (graphBox b q f) :=
    measurableSet_region_between_cc measurable_const hf.measurable measurableSet_Icc
  have eq : (∫ t in (0:ℝ)..q, f t) - q*b = ∫ t in (0:ℝ)..q, f t-b := by
    rw [intervalIntegral.integral_sub (hf.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _),intervalIntegral.integral_const,smul_eq_mul,sub_zero]
  rw [eq,hz.measure_preimage hm.nullMeasurableSet]
  refine ⟨intervalIntegral.integral_nonneg hq (fun t ht => sub_nonneg.mpr (hb t ht)),?_⟩
  change (volume.prod volume) _ = _
  rw [Measure.prod_apply hm]
  have slice : (fun x => volume (Prod.mk x ⁻¹' graphBox b q f)) =
      (Icc 0 q).indicator (fun x => ENNReal.ofReal (f x-b)) := by
    funext x
    by_cases hx : x ∈ Icc 0 q
    · have he : Prod.mk x ⁻¹' graphBox b q f = Icc b (f x) := by
        ext y
        exact ⟨fun h => h.2,fun h => ⟨hx,h⟩⟩
      rw [he,indicator_of_mem hx,Real.volume_Icc]
    · have he : Prod.mk x ⁻¹' graphBox b q f = ∅ := eq_empty_of_forall_notMem fun _ h => hx h.1
      rw [he,measure_empty,indicator_of_notMem hx]
  have hi : IntegrableOn (fun x => f x - b) (Icc 0 q) :=
    (hf.sub continuous_const).integrableOn_Icc
  have hn : 0 ≤ᵐ[volume.restrict (Icc 0 q)] (fun x => f x-b) :=
    (ae_restrict_iff' measurableSet_Icc).mpr
      (Filter.Eventually.of_forall fun _ hx => sub_nonneg.mpr (hb _ hx))
  rw [slice,lintegral_indicator measurableSet_Icc,← ofReal_integral_eq_lintegral_ofReal hi hn,
    integral_Icc_eq_integral_Ioc,intervalIntegral.integral_of_le hq]

def swapAngle (H : ℝ → ℝ) (t : ℝ) := H (π/2-t)

theorem swap_cont {H : ℝ → ℝ} (hc : Continuous H) : Continuous (swapAngle H) :=
  hc.comp (continuous_const.sub continuous_id)

theorem swap_upper {H : ℝ → ℝ} {p q : ℝ}
    (h : ∀ t ∈ Icc (0:ℝ) (π/2), p*cos t + q*sin t ≤ H t) :
    ∀ t ∈ Icc (0:ℝ) (π/2), q*cos t + p*sin t ≤ swapAngle H t := by
  intro t ht
  have he := h (π/2-t) ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
  rw [cos_pi_div_two_sub,sin_pi_div_two_sub,add_comm] at he
  exact he

theorem wing_floor {H : ℝ → ℝ} {k p q : ℝ} (hk : 0 < k) (hq : k*q ≤ 2*tip)
    (h : ∀ t ∈ Icc (0:ℝ) (π/2), p*cos t + q*sin t ≤ H t) :
    ∀ y ∈ Icc 0 q, p ≤ wing H k y := by
  intro y hy
  apply wing_upper ⟨mul_nonneg hk.le hy.1,(mul_le_mul_of_nonneg_left hy.2 hk.le).trans hq⟩
  intro t ht
  have hs := sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith [ht.2,pi_pos])
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right hy.2 hs)).trans (h t ht)

variable {A : Cells} {D : ∀ i, Division (A i)} {S : Finset (Piece D)} {F : Frame}

theorem wing_area (ha : Admissible A) {H : ℝ → ℝ} (hc : Continuous H)
    (hh : ∀ z ∈ body S, ∀ t ∈ Icc (0:ℝ) (π/2), F.X z*cos t + F.Y z*sin t ≤ H t)
    {k p q : ℝ} (hk : 0 < k) (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : k*(p+q) = 2*tip)
    (hm : ∀ z ∈ body S, F.X z + F.Y z ≤ p+q)
    (ht : ∀ t ∈ Icc (0:ℝ) (π/2), p*cos t + q*sin t ≤ H t) :
    mass S ≤ (∫ t in (0:ℝ)..q, wing H k t) +
      (∫ t in (0:ℝ)..p, wing (swapAngle H) k t) - p*q := by
  have hp' : k*p ≤ 2*tip := by nlinarith
  have hq' : k*q ≤ 2*tip := by nlinarith
  have hv : MeasurePreserving (fun z => (F.Y z,F.X z)) volume volume :=
    Measure.measurePreserving_swap.comp F.measure
  obtain ⟨h₁,hv₁⟩ := graph_area hv hq (wing_cont hc k) (wing_floor hk hq' ht)
  obtain ⟨h₂,hv₂⟩ := graph_area F.measure hp (wing_cont (swap_cont hc) k)
    (b := 0) (fun y hy => hq.trans (wing_floor hk hp' (swap_upper ht) y hy))
  have he : bulk S ⊆ (fun z => (F.Y z,F.X z)) ⁻¹' graphBox p q (wing H k) ∪
      (fun z => (F.X z,F.Y z)) ⁻¹' graphBox 0 p (wing (swapAngle H) k) := by
    intro z hz
    have hb := (bulk_inside S hz).2
    obtain ⟨hx,hy⟩ := F.limits (body_square _ hb)
    rcases le_total p (F.X z) with he|he
    · have hl : F.Y z ≤ q := by linarith [hm z hb]
      exact Or.inl ⟨⟨hy.1,hl⟩,he,wing_upper
        ⟨mul_nonneg hk.le hy.1,(mul_le_mul_of_nonneg_left hl hk.le).trans hq'⟩ (hh z hb)⟩
    · exact Or.inr ⟨⟨hx.1,he⟩,hy.1,wing_upper
        ⟨mul_nonneg hk.le hx.1,(mul_le_mul_of_nonneg_left he hk.le).trans hp'⟩
        (swap_upper (hh z hb))⟩
  have hl := (measure_mono (μ := volume) he).trans (measure_union_le _ _)
  rw [bulk_volume ha,hv₁,hv₂,← ENNReal.ofReal_add h₁ h₂] at hl
  linarith only [(ENNReal.ofReal_le_ofReal_iff (add_nonneg h₁ h₂)).mp hl]

end FourEqualAreas.Corner
