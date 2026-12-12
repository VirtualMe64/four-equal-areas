import FourEqualAreas.OrderedCover

/-! Only a cover by four possibly overlapping polygonal sets is needed.
The approximation step can use independent scalar thresholds. -/
noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace FourEqualAreas
open Approx

def CoverApproximation : Prop :=
  ∀ A : Cells, Admissible A → relativeSum A ≠ ∞ → ∀ ε : ℝ, 0 < ε →
    ∃ E : Cells, Cover E ∧ (∀ i, volume.real (E i) ≤ 1/4 + ε) ∧
      relativeSum E ≤ relativeSum A + ENNReal.ofReal ε

theorem CoverApproximation.interior_bound (h : CoverApproximation) :
    InteriorApproximation := by
  intro A ha hf ε he
  have hd : 0 < ε/3 := by positivity
  obtain ⟨E,hE,hv,hc⟩ := h A ha hf _ hd
  obtain ⟨P,ht,hp,ha',hb⟩ := hE.round hd.le hv
  refine ⟨P,ht,hp,fun i => (ha' i).trans_eq (by ring),
    hb.trans (hc.trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal ?_)))⟩
  linarith

theorem conjecture_of_cover (h : CoverApproximation) : Conjecture :=
  conjecture_of_interior_approximation h.interior_bound

end FourEqualAreas
