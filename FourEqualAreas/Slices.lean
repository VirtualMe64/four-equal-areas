import FourEqualAreas.Field

/-! Reduce the divergence integral to boundary integrals along the ends of slices.
Integrability follows from continuity on the closed square. -/

noncomputable section
open MeasureTheory Real Set

namespace FourEqualAreas

theorem square_compact : IsCompact square := by
  have e : square = (fun p : ℝ × ℝ => pt p.1 p.2) '' (Icc 0 1 ×ˢ Icc 0 1) := by
    ext z
    rw [square_iff]
    constructor
    · intro h
      exact ⟨coords z, h, coords.symm_apply_apply z⟩
    · rintro ⟨⟨x,y⟩,h,rfl⟩
      exact h
  rw [e]
  exact (isCompact_Icc.prod isCompact_Icc).image (continuous_pt continuous_fst continuous_snd)

theorem inside_integrable {f : Plane → ℝ} (hf : Continuous f) {E : Set Plane}
    (hs : E ⊆ square) : IntegrableOn f E volume :=
  (hf.continuousOn.integrableOn_compact square_compact).mono_set hs

theorem mirror_square (z : Plane) : mirror z ∈ square ↔ z ∈ square := by
  rw [square_iff, square_iff, mirror_zero, mirror_one, and_comm]

namespace FluxField

theorem flux_split (F : FluxField) {E : Set Plane} (hs : E ⊆ square) :
    F.flux E = (∫ z in E, F.dx z) + ∫ z in E, F.dy z :=
  integral_add (inside_integrable F.cx hs) (inside_integrable F.cy hs)

theorem flux_union (F : FluxField) {S T : Set Plane} (hs : S ⊆ square) (ht : T ⊆ square)
    (hd : Disjoint S T) (hm : MeasurableSet T) :
    F.flux (S ∪ T) = F.flux S + F.flux T :=
  setIntegral_union hd hm (inside_integrable (F.cx.add F.cy) hs)
    (inside_integrable (F.cx.add F.cy) ht)

theorem vertical (F : FluxField) {E : Set Plane} (hs : E ⊆ square) (hm : MeasurableSet E)
    {a b : ℝ} {l h : ℝ → ℝ} (hab : a ≤ b)
    (he : ∀ x y, pt x y ∈ E ↔ x ∈ Icc a b ∧ y ∈ Icc (l x) (h x))
    (hle : ∀ x ∈ Icc a b, l x ≤ h x) :
    (∫ z in E, F.dy z) = ∫ x in a..b, F.w (pt x (h x)) - F.w (pt x (l x)) := by
  have mp := coords_preserving.symm coords
  have hi : Integrable (fun p : ℝ × ℝ => E.indicator F.dy (pt p.1 p.2)) (volume.prod volume) :=
    mp.integrable_comp_of_integrable ((inside_integrable F.cy hs).integrable_indicator hm)
  rw [← integral_indicator hm, ← mp.integral_comp' (E.indicator F.dy)]
  change (∫ p : ℝ × ℝ, E.indicator F.dy (pt p.1 p.2) ∂volume.prod volume) = _
  rw [integral_prod _ hi]
  have slice (x : ℝ) : (∫ y, E.indicator F.dy (pt x y)) =
      (Icc a b).indicator (fun t => F.w (pt t (h t)) - F.w (pt t (l t))) x := by
    by_cases hx : x ∈ Icc a b
    · have eq : (fun y => E.indicator F.dy (pt x y)) =
          (Icc (l x) (h x)).indicator (fun y => F.dy (pt x y)) := by
        funext y
        simp only [Set.indicator, he, hx, true_and]
      rw [eq, indicator_of_mem hx, integral_indicator measurableSet_Icc,
        integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (hle x hx)]
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => F.dw x y)
        ((F.cy.comp (continuous_pt continuous_const continuous_id)).intervalIntegrable _ _)
    · have hn (y : ℝ) : pt x y ∉ E := fun hy => hx ((he x y).mp hy).1
      simp only [indicator_of_notMem (hn _), integral_zero, indicator_of_notMem hx]
  simp_rw [slice]
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le hab]

theorem horizontal (F : FluxField) {E : Set Plane} (hs : E ⊆ square) (hm : MeasurableSet E)
    {a b : ℝ} {l h : ℝ → ℝ} (hab : a ≤ b)
    (he : ∀ x y, pt y x ∈ E ↔ x ∈ Icc a b ∧ y ∈ Icc (l x) (h x))
    (hle : ∀ x ∈ Icc a b, l x ≤ h x) :
    (∫ z in E, F.dx z) = ∫ x in a..b, F.u (pt (h x) x) - F.u (pt (l x) x) := by
  rw [← mirror_preserving.setIntegral_preimage_emb mirror.measurableEmbedding F.dx E]
  exact F.swap.vertical (fun z hz => (mirror_square z).mp (hs hz))
    (mirror.measurable hm) hab he hle

end FluxField
end FourEqualAreas
