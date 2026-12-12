import FourEqualAreas.ScorePlan

/-! The geometric problem follows from a scalar approximation lemma
for a single twice continuously differentiable function on the square. -/
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology
namespace FourEqualAreas
open Approx

theorem Approx.Plan.cover {A : Cells} (R : Plan A) (ha : Admissible A) (hf : relativeSum A ≠ ∞)
    {ε : ℝ} (he : 0 < ε) :
    ∃ E : Cells, Cover E ∧ (∀ i, volume.real (E i) ≤ 1/4 + ε) ∧
      relativeSum E ≤ relativeSum A + ENNReal.ofReal ε := by
  have hl (t) (ht : t ∈ levels) : relativeSum A ≤ liminf (fun n => R.estimate n t) atTop :=
    (sum_lower ha (fun n => R.poly n t) (R.converges ht)).trans
      (liminf_le_liminf (Eventually.of_forall fun n => R.cost_le n t))
  obtain ⟨t,ht,ht'⟩ := threshold R.measurable R.average (R.bound_limit ha hf) hf hl
  have hu : t ∈ levels := ⟨by linarith only [ht.1],by linarith only [ht.2]⟩
  have hv : ∀ᶠ n in atTop, ∀ i, volume.real (R.cells n t i) ≤ 1/4 + ε := by
    apply eventually_all.mpr
    intro i
    filter_upwards [(R.areas ha hu i).eventually_lt_const (lt_add_of_pos_right _ he)] with n hn
    exact hn.le
  have hh := ht'.trans_lt (ENNReal.lt_add_right hf (ENNReal.ofReal_pos.mpr he).ne')
  obtain ⟨n,⟨hc,ha'⟩,hb⟩ := near_liminf ((R.covers ht.2).and hv) hh
  exact ⟨_,hc,ha',(R.cost_le n t).trans hb⟩

theorem Approx.ScalarApproximation.cover (h : ScalarApproximation) : CoverApproximation := by
  intro A ha hf ε he
  obtain ⟨S⟩ := smooth_sequence ha hf
  let R : Plan A := ⟨S,fun n i =>
    Classical.choice (h _ (S.smooth n i) _ (Collar.seq n).pos)⟩
  exact R.cover ha hf he

theorem conjecture_of_scalar (h : ScalarApproximation) : Conjecture :=
  conjecture_of_cover h.cover

end FourEqualAreas
