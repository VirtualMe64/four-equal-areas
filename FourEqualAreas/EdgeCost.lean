import FourEqualAreas.EdgeField
import FourEqualAreas.Additivity

/-! A lower bound for relative perimeter from straight portions of the boundary.
A rectangle meeting just one edge carries a test field measuring that edge. -/

noncomputable section
open MeasureTheory Real Set Metric
open scoped ENNReal

namespace FourEqualAreas.EdgeBox

/-- In the rectangle the open set lies exactly below the edge. -/
def Fits (B : EdgeBox) (E : Set Plane) : Prop :=
  B.rect ⊆ interior square ∧ ∀ z ∈ B.rect, (z ∈ E ↔ B.y z < 0)

theorem along_integral (B : EdgeBox) :
    B.len ≤ ∫ t in Icc (-B.r) (B.len+B.r), B.along t := by
  have h₁ : -B.r ≤ 0 := neg_nonpos.mpr B.radius_pos.le
  have h₂ : B.len ≤ B.len+B.r := le_add_of_nonneg_right B.radius_pos.le
  have he : EqOn (⇑B.along) (fun _ => (1:ℝ)) (uIcc 0 B.len) := by
    rw [uIcc_of_le B.length_pos.le]
    intro t ht
    apply ContDiffBump.one_of_mem_closedBall
    rw [mem_closedBall, Real.dist_eq, abs_le]
    change -(B.len/2) ≤ t - B.len/2 ∧ t - B.len/2 ≤ B.len/2
    constructor <;> linarith only [ht.1,ht.2]
  have h := intervalIntegral.integral_mono_interval (μ := volume) (f := (B.along : ℝ → ℝ))
    h₁ B.length_pos.le h₂ (Filter.Eventually.of_forall fun _ => B.along.nonneg)
    (B.along.continuous.intervalIntegrable _ _)
  rw [intervalIntegral.integral_congr he, intervalIntegral.integral_const, smul_eq_mul,
    mul_one, sub_zero, intervalIntegral.integral_of_le (h₁.trans (B.length_pos.le.trans h₂))] at h
  rwa [integral_Icc_eq_integral_Ioc]

theorem across_integral (B : EdgeBox) :
    (∫ t in Ico (-B.r) 0, deriv B.across t) = 1 := by
  have hc := B.across.contDiff (n := 1)
  have he : B.across 0 = 1 :=
    B.across.one_of_mem_closedBall (mem_closedBall_self (half_pos B.radius_pos).le)
  have hf : B.across (-B.r) = 0 := by
    apply B.across.zero_of_le_dist
    rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos B.radius_pos]
    exact le_rfl
  rw [← integral_Icc_eq_integral_Ico, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (neg_nonpos.mpr B.radius_pos.le),
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => (hc.differentiable le_rfl t).hasDerivAt)
      ((hc.continuous_deriv le_rfl).intervalIntegrable _ _), he, hf, sub_zero]

theorem cost {B : EdgeBox} {E : Set Plane} (h : B.Fits E) :
    B.len ≤ value E (B.test h.1) := by
  have hi : B.rect ∩ E = B.chart ⁻¹' (Icc (-B.r) (B.len+B.r) ×ˢ Ico (-B.r) 0) := by
    ext z
    change z ∈ B.rect ∧ z ∈ E ↔ B.x z ∈ Icc (-B.r) (B.len+B.r) ∧ B.y z ∈ Ico (-B.r) 0
    constructor
    · rintro ⟨hz,hz'⟩
      exact ⟨hz.1,hz.2.1,(h.2 z hz).mp hz'⟩
    · rintro ⟨hx,hy⟩
      have hz : z ∈ B.rect := ⟨hx,hy.1,(hy.2.trans B.radius_pos).le⟩
      exact ⟨hz,(h.2 z hz).mpr hy.2⟩
  have hv (z : Plane) (hz : z ∉ B.rect) : divergence B.field z = 0 :=
    Mask.vanish_div fun h' => hz (B.support h')
  change B.len ≤ ∫ z in E, divergence B.field z
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume.restrict E) hv,
    Measure.restrict_restrict B.closed.measurableSet, hi]
  simp_rw [B.div]
  have hm := B.measure.setIntegral_preimage_emb B.chart.measurableEmbedding
    (fun p : ℝ × ℝ => B.along p.1 * deriv B.across p.2)
    (Icc (-B.r) (B.len+B.r) ×ˢ Ico (-B.r) 0)
  refine le_trans ?_ hm.ge
  change B.len ≤ ∫ p in Icc (-B.r) (B.len+B.r) ×ˢ Ico (-B.r) 0,
    B.along p.1 * deriv B.across p.2 ∂(volume.prod volume)
  rw [setIntegral_prod_mul, B.across_integral, mul_one]
  exact B.along_integral

/-- Disjoint rectangles allow the corresponding unit test fields to be added. -/
theorem sum_le_relative {n : ℕ} {E : Set Plane} (he : E ⊆ square)
    (B : Fin n → EdgeBox) (hf : ∀ i, (B i).Fits E)
    (hd : Pairwise (Function.onFun Disjoint (fun i => (B i).rect))) :
    ENNReal.ofReal (∑ i, (B i).len) ≤ relative E := by
  have hsum (s : Finset (Fin n)) :
      ∃ X : InteriorTest, tsupport X.val ⊆ ⋃ i ∈ s, (B i).rect ∧
        ∑ i ∈ s, (B i).len ≤ value E X := by
    induction s using Finset.induction_on with
    | empty => exact ⟨zeroTest, by simp [zeroTest,tsupport], by simp [zeroTest,value,divergence]⟩
    | @insert i s hi ih =>
      obtain ⟨X,hx,hcost⟩ := ih
      let Y := (B i).test (hf i).1
      have hdis : Disjoint (B i).rect (⋃ j ∈ s, (B j).rect) :=
        disjoint_iUnion_right.mpr fun j => disjoint_iUnion_right.mpr fun hj =>
          hd (show i ≠ j from fun h => hi (h ▸ hj))
      have hy : tsupport Y.val ⊆ (B i).rect := (B i).support
      have hzero (z : Plane) (hz : z ∈ tsupport Y.val) : X.val z = 0 := by
        by_contra hn
        exact disjoint_left.mp hdis (hy hz) (hx (subset_tsupport X.val hn))
      let Z : InteriorTest := ⟨Y.val+X.val, test_field_sum Y.property.1 X.property.1 hzero,
        (tsupport_add (f := Y.val) (g := X.val)).trans (union_subset Y.property.2 X.property.2)⟩
      refine ⟨Z,?_,?_⟩
      · rw [Finset.set_biUnion_insert]
        exact (tsupport_add (f := Y.val) (g := X.val)).trans (union_subset_union hy hx)
      · rw [Finset.sum_insert hi]
        change _ ≤ ∫ z in E, divergence (Y.val+X.val) z
        rw [div_sum Y.property.1 X.property.1,
          integral_add (inside_integrable (continuous_div Y.property.1) he)
            (inside_integrable (continuous_div X.property.1) he)]
        exact add_le_add (cost (hf i)) hcost
  obtain ⟨X,_,hx⟩ := hsum Finset.univ
  exact (ENNReal.ofReal_le_ofReal hx).trans (value_le E X)

end FourEqualAreas.EdgeBox
