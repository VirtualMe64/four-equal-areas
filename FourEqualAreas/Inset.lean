import FourEqualAreas.BoundaryIdentity
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Transport the dual variation estimate through a contraction into
the square. In dimension two the dilation of the cost is exactly 1/k. -/
noncomputable section
open Set MeasureTheory Real
open scoped ENNReal
namespace FourEqualAreas.Approx

def Budget (f : Plane → ℝ) (c : ℝ) : Prop :=
  ∀ X : InteriorTest, (∫ z, f z * divergence X.val z) ≤ c

def char (E : Set Plane) := E.indicator (fun _ => (1:ℝ))

theorem char_integral {E : Set Plane} (hm : MeasurableSet E) (f : Plane → ℝ) :
    (∫ z, char E z * f z) = ∫ z in E, f z := by
  rw [← integral_indicator hm]
  congr 1
  funext z
  by_cases hz : z ∈ E <;> simp [char,hz]

theorem char_budget {E : Set Plane} (hm : MeasurableSet E) (hf : relative E ≠ ∞) :
    Budget (char E) (relative E).toReal := by
  intro X
  rw [char_integral hm]
  exact (ENNReal.ofReal_le_iff_le_toReal hf).mp
    (le_iSup (fun Y : InteriorTest => ENNReal.ofReal (∫ z in E, divergence Y.val z)) X)

structure Inset where
  k : ℝ
  pos : 0 < k
  b : Plane
  inside : ∀ z ∈ square, k • z + b ∈ interior square

namespace Inset
variable (T : Inset)

def act (z : Plane) := T.k • z + T.b
def undo (z : Plane) := T.k⁻¹ • (z - T.b)

theorem undo_act (z : Plane) : T.undo (T.act z) = z := by
  rw [undo,act,add_sub_cancel_right,inv_smul_smul₀ T.pos.ne']

theorem act_undo (z : Plane) : T.act (T.undo z) = z := by
  rw [act,undo,smul_inv_smul₀ T.pos.ne',sub_add_cancel]

theorem smooth_undo : ContDiff ℝ 1 T.undo :=
  contDiff_const.smul (contDiff_id.sub contDiff_const)

theorem deriv_undo (z : Plane) :
    fderiv ℝ T.undo z = T.k⁻¹ • ContinuousLinearMap.id ℝ Plane := by
  unfold undo
  rw [fderiv_fun_const_smul ((differentiableAt_fun_id (𝕜 := ℝ)).sub_const _),
    fderiv_sub_const,fderiv_id']

theorem compact : IsCompact (T.act '' square) :=
  square_compact.image ((continuous_const.smul continuous_id).add continuous_const)

def transport (X : InteriorTest) : InteriorTest := by
  have hs : Function.support (X.val ∘ T.undo) ⊆ T.act '' square := by
    intro z hz
    have hm : T.undo z ∈ tsupport X.val := subset_tsupport X.val hz
    exact ⟨T.undo z,interior_subset (X.property.2 hm),T.act_undo z⟩
  refine ⟨X.val ∘ T.undo,⟨X.property.1.1.comp T.smooth_undo,
    HasCompactSupport.of_support_subset_isCompact T.compact hs,
    fun _ => X.property.1.2.2 _⟩,(closure_minimal hs T.compact.isClosed).trans ?_⟩
  rintro _ ⟨w,hw,rfl⟩
  exact T.inside w hw

theorem transport_div (X : InteriorTest) (z : Plane) :
    divergence (T.transport X).val (T.act z) = T.k⁻¹ * divergence X.val z := by
  change divergence (X.val ∘ T.undo) _ = _
  unfold divergence
  rw [fderiv_comp _ (X.property.1.1.differentiable le_rfl _) (T.smooth_undo.differentiable le_rfl _),
    T.deriv_undo,T.undo_act,Finset.mul_sum]
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.id_apply,map_smul,PiLp.smul_apply,smul_eq_mul]

theorem change (f : Plane → ℝ) :
    (∫ z, f (T.act z)) = (T.k^2)⁻¹ * ∫ z, f z := by
  have he := Measure.integral_comp_smul_of_nonneg volume (fun z => f (z+T.b)) T.k
    (hR := T.pos.le)
  rw [finrank_euclideanSpace,Fintype.card_fin,smul_eq_mul,integral_add_right_eq_self] at he
  exact he

theorem budget {f : Plane → ℝ} {c : ℝ} (h : Budget f c) :
    Budget (f ∘ T.act) (c/T.k) := by
  intro X
  have he := T.change (fun z => f z * divergence (T.transport X).val z)
  simp only [T.transport_div,mul_left_comm (f _ ) T.k⁻¹,integral_const_mul] at he
  have hk := T.pos
  change (∫ z, f (T.act z) * divergence X.val z) ≤ _
  calc
    _ = (∫ z, f z * divergence (T.transport X).val z)/T.k := by
      field_simp at he ⊢
      linarith
    _ ≤ _ := div_le_div_of_nonneg_right (h _) hk.le

end Inset
end FourEqualAreas.Approx
