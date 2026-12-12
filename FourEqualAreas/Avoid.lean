import FourEqualAreas.MaskCost

/-! The relative perimeter may be tested using fields supported away
from any prescribed finite set of junctions. -/

noncomputable section
open Set MeasureTheory Metric Filter
open scoped Topology ENNReal

namespace FourEqualAreas

namespace InteriorTest

def scale (X : InteriorTest) (f : Plane → ℝ) (hf : ContDiff ℝ 1 f)
    (hu : ∀ z, f z ∈ Icc (0:ℝ) 1) : InteriorTest :=
  ⟨fun z => f z • X.val z,
    ⟨hf.smul X.property.1.1, (X.property.1.2.1.smul_left (f := f)), by
      intro z
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hu z).1]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hu z).2).trans (X.property.1.2.2 z)⟩,
    (tsupport_smul_subset_right f X.val).trans X.property.2⟩

theorem avoid_one (X : InteriorTest) {E : Set Plane} (he : E ⊆ square) (a : Plane)
    {ε : ℝ} (hp : 0 < ε) :
    ∃ Y : InteriorTest, tsupport Y.val ⊆ tsupport X.val ∧ a ∉ tsupport Y.val ∧
      value E X ≤ value E Y + ε := by
  obtain ⟨K,hK,hc⟩ := Mask.cost X.property.1
  let r := min 1 (ε/(K+1))
  have hr : 0 < r := lt_min zero_lt_one (by positivity)
  have hk : K*r ≤ ε := by
    have e := (le_div_iff₀ (by positivity : 0 < K+1)).mp (min_le_right 1 (ε/(K+1)))
    unfold r at hr ⊢
    linarith only [hr,e]
  let w := Mask.weight a r
  have hs : ContDiff ℝ 1 w := Mask.smooth a r
  have hu : ∀ z, 1-w z ∈ Icc (0:ℝ) 1 := by
    intro z
    have h : w z ∈ Icc (0:ℝ) 1 := Mask.range a r z
    exact ⟨sub_nonneg.mpr h.2,sub_le_self _ h.1⟩
  let Y := scale X (fun z => 1-w z) (contDiff_const.sub hs) hu
  let Z := scale X w hs (Mask.range a r)
  have hev : Y.val =ᶠ[𝓝 a] 0 := by
    filter_upwards [Mask.at_center a r] with z hz
    change w z = 1 at hz
    change (1-w z) • X.val z = 0
    rw [hz,sub_self,zero_smul]
  refine ⟨Y,tsupport_smul_subset_right (fun z => 1-w z) X.val,notMem_tsupport_iff_eventuallyEq.mpr hev,?_⟩
  have hsum : X.val = Y.val + Z.val := by
    funext z
    change X.val z = (1-w z) • X.val z + w z • X.val z
    rw [← add_smul,sub_add_cancel,one_smul]
  have hv : value E X = value E Y + value E Z := by
    unfold value
    rw [hsum, div_sum Y.property.1 Z.property.1,
      integral_add (inside_integrable (continuous_div Y.property.1) he)
        (inside_integrable (continuous_div Z.property.1) he)]
  have hcost : ‖value E Z‖ ≤ ε := (hc E he a r hr (min_le_left _ _)).trans hk
  rw [hv]
  exact add_le_add_left ((le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hcost)) _

theorem avoid {S : Set Plane} (hS : S.Finite) {E : Set Plane} (he : E ⊆ square)
    (X : InteriorTest) {ε : ℝ} (hp : 0 < ε) :
    ∃ Y : InteriorTest, Disjoint (tsupport Y.val) S ∧ value E X ≤ value E Y + ε := by
  induction S, hS using Set.Finite.induction_on generalizing X ε with
  | empty => exact ⟨X, disjoint_empty _, le_add_of_nonneg_right hp.le⟩
  | @insert a S _ _ ih =>
    obtain ⟨Y,hy,he₁⟩ := ih X (half_pos hp)
    obtain ⟨Z,hz,ha,he₂⟩ := avoid_one Y he a (half_pos hp)
    refine ⟨Z,?_,by linarith only [he₁,he₂]⟩
    apply disjoint_left.mpr
    intro z hm hn
    rcases mem_insert_iff.mp hn with h | h
    · exact ha (h ▸ hm)
    · exact disjoint_left.mp hy (hz hm) h

end InteriorTest
end FourEqualAreas
