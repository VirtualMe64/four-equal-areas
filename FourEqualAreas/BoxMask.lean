import FourEqualAreas.MaskCost
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! A cutoff for a square. Its transition strip has width δ and its
derivative is bounded by a fixed multiple of 1/δ. -/
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace FourEqualAreas.Repair

def rect (a b c d : ℝ) := {z : Plane | z 0 ∈ Icc a b ∧ z 1 ∈ Icc c d}

theorem rect_closed (a b c d : ℝ) : IsClosed (rect a b c d) :=
  (isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0)).inter
    (isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1))

theorem rect_volume (a b c d : ℝ) :
    volume (rect a b c d) = ENNReal.ofReal (b-a) * ENNReal.ofReal (d-c) := by
  change volume (coords ⁻¹' (Icc a b ×ˢ Icc c d)) = _
  rw [coords_preserving.measure_preimage_emb coords.measurableEmbedding]
  change (volume.prod volume) _ = _
  rw [Measure.prod_prod,Real.volume_Icc,Real.volume_Icc]

structure Tile where
  x : ℝ
  y : ℝ
  s : ℝ
  pos : 0 < s
  x₀ : 0 ≤ x
  y₀ : 0 ≤ y
  x₁ : x+s ≤ 1
  y₁ : y+s ≤ 1

namespace Tile
variable (B : Tile)

def region := rect B.x (B.x+B.s) B.y (B.y+B.s)
def core (δ : ℝ) := rect (B.x+2*δ) (B.x+B.s-2*δ) (B.y+2*δ) (B.y+B.s-2*δ)

theorem inside : B.region ⊆ square := by
  intro z hz
  exact (square_iff z).mpr ⟨⟨B.x₀.trans hz.1.1,hz.1.2.trans B.x₁⟩,
    B.y₀.trans hz.2.1,hz.2.2.trans B.y₁⟩

theorem area : volume.real B.region = B.s^2 := by
  rw [Measure.real_def,region,rect_volume,add_sub_cancel_left,add_sub_cancel_left,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal B.pos.le,sq]

theorem core_sub {δ : ℝ} (hd : 0 < δ) : B.core δ ⊆ B.region := by
  rintro z ⟨⟨h₁,h₂⟩,h₃,h₄⟩
  exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩

theorem strip_area {δ : ℝ} (hd : 0 < δ) (hs : 4*δ ≤ B.s) :
    volume.real (B.region \ B.core δ) ≤ 8*B.s*δ := by
  have hf := measure_ne_top_of_subset (μ := volume) B.inside square_compact.measure_lt_top.ne
  rw [measureReal_diff (B.core_sub hd) (rect_closed _ _ _ _).measurableSet hf,B.area,
    Measure.real_def,core,rect_volume,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by linarith),ENNReal.toReal_ofReal (by linarith)]
  nlinarith only [sq_nonneg δ]

end Tile

theorem transition_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t, ‖fderiv ℝ smoothTransition t‖ ≤ C := by
  have h : ContDiff ℝ 1 smoothTransition := smoothTransition.contDiff
  obtain ⟨C,hc⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    (h.continuous_fderiv le_rfl).continuousOn
  have hn : 0 ≤ C := (norm_nonneg _).trans (hc 0 (left_mem_Icc.mpr zero_le_one))
  refine ⟨C,hn,fun t => ?_⟩
  rcases lt_or_ge t 0 with ht|ht
  · have he : smoothTransition =ᶠ[𝓝 t] (fun _ => (0:ℝ)) :=
      (gt_mem_nhds ht).mono fun _ h => smoothTransition.zero_of_nonpos (le_of_lt h)
    simpa [he.fderiv_eq] using hn
  rcases le_or_gt t 1 with h'|h'
  · exact hc t ⟨ht,h'⟩
  · have he : smoothTransition =ᶠ[𝓝 t] (fun _ => (1:ℝ)) :=
      (lt_mem_nhds h').mono fun _ h => smoothTransition.one_of_one_le (le_of_lt h)
    simpa [he.fderiv_eq] using hn

structure Control (f : Plane → ℝ) (K : ℝ) : Prop where
  smooth : ContDiff ℝ 1 f
  unit : ∀ z, f z ∈ Icc (0:ℝ) 1
  bound : ∀ z, ‖fderiv ℝ f z‖ ≤ K

theorem Control.mul {f g : Plane → ℝ} {k l : ℝ} (hf : Control f k) (hg : Control g l) :
    Control (f*g) (k+l) := by
  refine ⟨hf.smooth.mul hg.smooth,fun z => ⟨mul_nonneg (hf.unit z).1 (hg.unit z).1,
    (mul_le_of_le_one_right (hf.unit z).1 (hg.unit z).2).trans (hf.unit z).2⟩,?_⟩
  intro z
  rw [fderiv_mul (hf.smooth.differentiable le_rfl z) (hg.smooth.differentiable le_rfl z),add_comm k l]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hf.unit z).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hf.unit z).2).trans (hg.bound z)
  · rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hg.unit z).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hg.unit z).2).trans (hf.bound z)

end FourEqualAreas.Repair
