import FourEqualAreas.SquareCut
import FourEqualAreas.NoCorners

/-! Project a segment to a horizontal baseline. The area covered by
vertical intervals is at most the trapezoid with absolute endpoint heights. -/

noncomputable section
open MeasureTheory Set Real
open scoped ENNReal
namespace FourEqualAreas
open Corner

def shade (b u v c d : ℝ) : Set (ℝ × ℝ) :=
  {p | ∃ t ∈ Icc (0:ℝ) 1, p.1 = line u v t ∧ p.2 ∈ uIcc b (line c d t)}

private theorem under_graph (b u v : ℝ) (hu : u ≤ v) {f : ℝ → ℝ} (hf : Continuous f) :
    volume {p : ℝ × ℝ | p.1 ∈ Icc u v ∧ p.2 ∈ uIcc b (f p.1)} =
      ENNReal.ofReal (∫ x in u..v, |f x - b|) := by
  let R := {p : ℝ × ℝ | p.1 ∈ Icc u v ∧ p.2 ∈ uIcc b (f p.1)}
  have hm : MeasurableSet R := measurableSet_region_between_cc
    (measurable_const.min hf.measurable) (measurable_const.max hf.measurable) measurableSet_Icc
  change (volume.prod volume) R = _
  rw [Measure.prod_apply hm]
  have slice : (fun x => volume (Prod.mk x ⁻¹' R)) =
      (Icc u v).indicator (fun x => ENNReal.ofReal |f x - b|) := by
    funext x
    by_cases hx : x ∈ Icc u v
    · have eq : Prod.mk x ⁻¹' R = uIcc b (f x) := by
        ext y
        exact ⟨fun h => h.2,fun h => ⟨hx,h⟩⟩
      rw [eq,indicator_of_mem hx,uIcc,Real.volume_Icc,max_sub_min_eq_abs,abs_sub_comm]
    · have eq : Prod.mk x ⁻¹' R = ∅ := eq_empty_of_forall_notMem fun _ h => hx h.1
      rw [eq,measure_empty,indicator_of_notMem hx]
  have hi : IntegrableOn (fun x => |f x - b|) (Icc u v) :=
    (hf.sub continuous_const).abs.integrableOn_Icc
  rw [slice,lintegral_indicator measurableSet_Icc,← ofReal_integral_eq_lintegral_ofReal hi
    (Filter.Eventually.of_forall fun _ => abs_nonneg _),integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le hu]

private theorem shade_lt (b c d : ℝ) {u v : ℝ} (h : u < v) :
    volume (shade b u v c d) ≤ ENNReal.ofReal ((|c-b|+|d-b|)/2 * |v-u|) := by
  let f (x : ℝ) := line c d ((x-u)/(v-u))
  have hf : Continuous f := (line_continuous c d).comp (by fun_prop)
  have he (t : ℝ) : f (line u v t) = line c d t := by
    unfold f line
    rw [add_sub_cancel_left,mul_div_cancel_right₀ _ (sub_ne_zero.mpr h.ne')]
  have hs : shade b u v c d ⊆ {p : ℝ × ℝ | p.1 ∈ Icc u v ∧ p.2 ∈ uIcc b (f p.1)} := by
    rintro p ⟨t,ht,hp,hq⟩
    rw [mem_setOf_eq,hp,he]
    refine ⟨?_,hq⟩
    unfold line
    constructor <;> nlinarith [ht.1,ht.2]
  refine (measure_mono hs).trans ?_
  rw [under_graph b u v h.le hf,abs_of_pos (sub_pos.mpr h)]
  apply ENNReal.ofReal_le_ofReal
  have hi := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := 1)
    (f := line u v) (f' := fun _ => v-u) (g := fun x => |f x-b|)
    (fun t _ => by simpa only [one_mul] using (((hasDerivAt_id' t).mul_const (v-u)).const_add u))
    continuous_const.continuousOn (hf.sub continuous_const).abs
  simp only [Function.comp_apply,he,show line u v 0 = u by simp [line],
    show line u v 1 = v by simp [line],intervalIntegral.integral_mul_const] at hi
  rw [← hi,← line_integral]
  apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr h.le)
  apply intervalIntegral.integral_mono_on zero_le_one
    (((line_continuous c d).sub continuous_const).abs.intervalIntegrable _ _)
    ((line_continuous _ _).intervalIntegrable _ _)
  intro t ht
  unfold line
  apply abs_le.mpr
  constructor <;> nlinarith only [mul_le_mul_of_nonneg_left (le_abs_self (c-b)) (sub_nonneg.mpr ht.2),
    mul_le_mul_of_nonneg_left (neg_le_abs (c-b)) (sub_nonneg.mpr ht.2),
    mul_le_mul_of_nonneg_left (le_abs_self (d-b)) ht.1,
    mul_le_mul_of_nonneg_left (neg_le_abs (d-b)) ht.1]

theorem shade_le (b u v c d : ℝ) :
    volume (shade b u v c d) ≤ ENNReal.ofReal ((|c-b|+|d-b|)/2 * |v-u|) := by
  rcases lt_trichotomy u v with h|rfl|h
  · exact shade_lt b c d h
  · have hs : shade b u u c d ⊆ ({u} : Set ℝ) ×ˢ (univ : Set ℝ) := by
      rintro p ⟨t,_,he,_⟩
      exact ⟨by simpa [line] using he,mem_univ _⟩
    refine (measure_mono hs).trans ?_
    change (volume.prod volume) _ ≤ _
    rw [Measure.prod_prod,measure_singleton,zero_mul]
    exact bot_le
  · have hs : shade b u v c d ⊆ shade b v u d c := by
      rintro p ⟨t,ht,hp,hq⟩
      refine ⟨1-t,⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩,?_,?_⟩
      · rw [hp]; unfold line; ring
      · rwa [show line d c (1-t) = line c d t by unfold line; ring]
    rw [abs_sub_comm v u,add_comm |c-b|]
    exact (measure_mono hs).trans (shade_lt b d c h)

end FourEqualAreas
