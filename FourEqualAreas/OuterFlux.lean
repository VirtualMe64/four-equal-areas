import FourEqualAreas.OuterField

/-! The outside test field recovers arbitrarily close to four units of flux
through the whole square. -/

noncomputable section
open Real Set MeasureTheory

namespace FourEqualAreas

theorem square_flux (X : Plane → Plane) (hX : TestField X) :
    (∫ z in square, divergence X z) =
    (∫ t in (0:ℝ)..1, X (pt 1 t) 0 - X (pt 0 t) 0) +
    (∫ t in (0:ℝ)..1, X (pt t 1) 1 - X (pt t 0) 1) := by
  let F := FluxField.ofTest X hX
  have hv := F.vertical (l := fun _ => 0) (h := fun _ => 1)
    (Subset.rfl : square ⊆ square) square_measurable zero_le_one
    (fun x y => square_iff (pt x y)) (fun _ _ => zero_le_one)
  have hh := F.horizontal (l := fun _ => 0) (h := fun _ => 1)
    (Subset.rfl : square ⊆ square) square_measurable zero_le_one
    (fun x y => (square_iff (pt y x)).trans and_comm) (fun _ _ => zero_le_one)
  rw [← FluxField.flux_test X hX, F.flux_split Subset.rfl, hv, hh]
  rfl

namespace Collar

theorem point_flux (D : Collar) (t : ℝ) (ht : t ∈ uIcc 0 1) :
    D.field (pt 1 t) 0 - D.field (pt 0 t) 0 = 2 * D.lateral t ∧
    D.field (pt t 1) 1 - D.field (pt t 0) 1 = 2 * D.lateral t := by
  rw [uIcc_of_le zero_le_one] at ht
  have h₁ : pt 1 t ∈ square := (square_iff _).mpr ⟨⟨zero_le_one, le_rfl⟩,ht⟩
  have h₂ : pt 0 t ∈ square := (square_iff _).mpr ⟨⟨le_rfl, zero_le_one⟩,ht⟩
  have h₃ : pt t 1 ∈ square := (square_iff _).mpr ⟨ht,zero_le_one,le_rfl⟩
  have h₄ : pt t 0 ∈ square := (square_iff _).mpr ⟨ht,le_rfl,zero_le_one⟩
  simp only [field, cutoff_one h₁, cutoff_one h₂, cutoff_one h₃, cutoff_one h₄, one_smul,
    pt_zero, pt_one, component, D.ends.1, D.ends.2, and_self]
  ring

theorem flux_ge (D : Collar) : 4 - 16*D.d ≤ ∫ z in square, divergence D.field z := by
  rw [square_flux D.field D.test]
  have h₁ : EqOn (fun t => D.field (pt 1 t) 0 - D.field (pt 0 t) 0)
      (fun t => 2 * D.lateral t) (uIcc 0 1) := fun t ht => (D.point_flux t ht).1
  have h₂ : EqOn (fun t => D.field (pt t 1) 1 - D.field (pt t 0) 1)
      (fun t => 2 * D.lateral t) (uIcc 0 1) := fun t ht => (D.point_flux t ht).2
  rw [intervalIntegral.integral_congr h₁, intervalIntegral.integral_congr h₂,
    intervalIntegral.integral_const_mul]
  linarith only [D.side_integral]

theorem exists_field {K : Set Plane} (hc : IsCompact K) (hs : K ⊆ interior square)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ Y : Plane → Plane, TestField Y ∧ (∀ z ∈ K, Y z = 0) ∧
      4 - ε ≤ ∫ z in square, divergence Y z := by
  obtain ⟨m,hm,hK⟩ := compact_depth hc hs
  let D : Collar := ⟨min m (min (ε/16) (1/8)), lt_min hm (lt_min (by positivity) (by norm_num)),
    lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _)) (by norm_num)⟩
  refine ⟨D.field,D.test,fun z hz => D.vanishes ((min_le_left _ _).trans (hK z hz)), ?_⟩
  have hd : D.d ≤ ε/16 := (min_le_right _ _).trans (min_le_left _ _)
  linarith only [D.flux_ge, hd]

end Collar
end FourEqualAreas
