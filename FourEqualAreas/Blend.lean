import FourEqualAreas.Avoid
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! Combine two test fields by smooth interpolation, in a neighborhood of
the part of each component where either field can be nonzero. -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology Manifold ContDiff ENNReal

namespace FourEqualAreas.InteriorTest

theorem separator {S T : Set Plane} (hs : IsClosed S) (ht : IsClosed T) (hd : Disjoint S T) :
    ∃ f : Plane → ℝ, ContDiff ℝ 1 f ∧ (∀ z, f z ∈ Icc 0 1) ∧
      (∀ z ∈ S, f z = 0) ∧ (∀ z ∈ T, f z = 1) := by
  obtain ⟨f,h₀,h₁,hu⟩ := exists_smooth_zero_one_nhds_of_isClosed 𝓘(ℝ,Plane) hs ht hd
  refine ⟨f, f.contMDiff.contDiff.of_le (by norm_cast),hu,?_,?_⟩
  · exact fun _ hz => (h₀.filter_mono (nhds_le_nhdsSet hz)).self_of_nhds
  · exact fun _ hz => (h₁.filter_mono (nhds_le_nhdsSet hz)).self_of_nhds

theorem blend (X Y : InteriorTest) {f : Plane → ℝ} (hf : ContDiff ℝ 1 f)
    (hu : ∀ z, f z ∈ Icc 0 1) :
    ∃ Z : InteriorTest, ∀ z, Z.val z = (1-f z) • X.val z + f z • Y.val z := by
  have hv (z : Plane) : 1-f z ∈ Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr (hu z).2,sub_le_self _ (hu z).1⟩
  let A := scale X (fun z => 1-f z) (contDiff_const.sub hf) hv
  let B := scale Y f hf hu
  refine ⟨⟨A.val+B.val,⟨A.property.1.1.add B.property.1.1,
    A.property.1.2.1.add B.property.1.2.1,?_⟩,?_⟩,fun _ => rfl⟩
  · intro z
    change ‖(1-f z) • X.val z + f z • Y.val z‖ ≤ 1
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (hv z).1,
      abs_of_nonneg (hu z).1]
    have h₁ := mul_le_of_le_one_right (hv z).1 (X.property.1.2.2 z)
    have h₂ := mul_le_of_le_one_right (hu z).1 (Y.property.1.2.2 z)
    linarith only [h₁,h₂]
  · exact (tsupport_add (f := A.val) (g := B.val)).trans
      (union_subset A.property.2 B.property.2)

theorem stitch {E F : Set Plane} (X Y : InteriorTest)
    (hx : Disjoint (tsupport X.val) (interior square ∩ (closure E ∩ closure F)))
    (hy : Disjoint (tsupport Y.val) (interior square ∩ (closure E ∩ closure F))) :
    ∃ Z : InteriorTest, EqOn Z.val X.val E ∧ EqOn Z.val Y.val F := by
  let K := tsupport X.val ∪ tsupport Y.val
  have hk : IsClosed K := (isClosed_tsupport _).union (isClosed_tsupport _)
  have hi : K ⊆ interior square := union_subset X.property.2 Y.property.2
  have hd : Disjoint (K ∩ closure E) (K ∩ closure F) := by
    apply disjoint_left.mpr
    intro z he hf
    exact disjoint_left.mp (disjoint_union_left.mpr ⟨hx,hy⟩) he.1 ⟨hi he.1,he.2,hf.2⟩
  obtain ⟨f,hf,hu,he,hg⟩ := separator (hk.inter isClosed_closure) (hk.inter isClosed_closure) hd
  obtain ⟨Z,hZ⟩ := blend X Y hf hu
  have h₀ (z : Plane) (hz : z ∉ K) : X.val z = 0 ∧ Y.val z = 0 := by
    constructor
    · by_contra h
      exact hz (Or.inl (subset_tsupport X.val h))
    · by_contra h
      exact hz (Or.inr (subset_tsupport Y.val h))
  refine ⟨Z,?_,?_⟩
  · intro z hz
    by_cases h : z ∈ K
    · simp [hZ,he z ⟨h,subset_closure hz⟩]
    · simp [hZ,(h₀ z h).1,(h₀ z h).2]
  · intro z hz
    by_cases h : z ∈ K
    · simp [hZ,hg z ⟨h,subset_closure hz⟩]
    · simp [hZ,(h₀ z h).1,(h₀ z h).2]

theorem value_congr {E : Set Plane} (he : IsOpen E) {X Y : InteriorTest}
    (h : EqOn X.val Y.val E) : value E X = value E Y := by
  apply setIntegral_congr_fun he.measurableSet
  intro z hz
  have heq : X.val =ᶠ[𝓝 z] Y.val := (he.eventually_mem hz).mono fun _ hw => h hw
  unfold divergence
  rw [heq.fderiv_eq]

end FourEqualAreas.InteriorTest
