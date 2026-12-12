import FourEqualAreas.LayerCost

/-! Smooth functions approaching a fixed score from below recover its
strict superlevel sets, including any levels of positive area. Fatou's
lemma gives a measurable upper bound on all the relative perimeters. -/
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology ENNReal
namespace FourEqualAreas.Approx

def level (v : Scalar) (t : ℝ) := {z | z ∈ square ∧ t < v z}

structure Envelope (v : Scalar) (c : ℝ) where
  w : ℕ → Scalar
  smooth : ∀ m, ContDiff ℝ 1 (w m)
  below : ∀ m z, z ∈ square → w m z ≤ v z
  limit : ∀ z ∈ square, Tendsto (fun m => w m z) atTop (𝓝 (v z))
  bound : ∀ m, energy (w m) ≤ c

theorem Recovers.relative_le {u : ℕ → Scalar} {E : Set Plane} (h : Recovers u E)
    (hm : NullMeasurableSet E volume) :
    relative E ≤ liminf (fun m => ENNReal.ofReal (energy (u m))) atTop := by
  refine iSup_le fun X => ?_
  have he := ENNReal.tendsto_ofReal (h.flux hm X)
  rw [← he.liminf_eq]
  exact liminf_le_liminf (Eventually.of_forall fun m =>
    ENNReal.ofReal_le_ofReal (energy_budget (h.1 m) X))

namespace Envelope
variable {v : Scalar} {c : ℝ} (P : Envelope v c)

theorem recovery (t : ℝ) :
    Recovers (fun m => layer m (P.w m) t) (level v t) := by
  have hs (m) := layer_soft m (P.smooth m) t
  refine ⟨fun m => (hs m).smooth,fun m => (hs m).unit,?_⟩
  filter_upwards [ae_restrict_mem square_measurable] with z hz
  apply tendsto_const_nhds.congr'
  rcases lt_or_ge t (v z) with ht | ht
  · have hv := (tendsto_one_div_add_atTop_nhds_zero_nat).eventually_lt
      ((P.limit z hz).sub_const t) (sub_pos.mpr ht)
    filter_upwards [hv] with m hm
    have he : 1 ≤ ((m:ℝ)+1) * (P.w m z - t) := by
      rw [mul_comm]
      exact ((div_lt_iff₀ (by positivity : (0:ℝ) < m+1)).mp hm).le
    simp only [layer,climb,smoothTransition.one_of_one_le he,char,
      indicator_of_mem (show z ∈ level v t from ⟨hz,ht⟩)]
  · filter_upwards with m
    have he : ((m:ℝ)+1) * (P.w m z-t) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr ((P.below m z hz).trans ht))
    have hn : z ∉ level v t := fun h => ht.not_gt h.2
    simp only [layer,climb,smoothTransition.zero_of_nonpos he,char,indicator_of_notMem hn]

def estimate (t : ℝ) :=
  liminf (fun m => ENNReal.ofReal (energy (layer m (P.w m) t))) atTop

theorem measurable : Measurable P.estimate :=
  Measurable.liminf fun m => layer_measurable m (P.smooth m)

theorem majorizes (t : ℝ) (hm : MeasurableSet (level v t)) :
    relative (level v t) ≤ P.estimate t :=
  (P.recovery t).relative_le hm.nullMeasurableSet

theorem average : (∫⁻ t in levels, P.estimate t) ≤ ENNReal.ofReal c := by
  refine (lintegral_liminf_le (μ := volume.restrict levels)
    (fun m => layer_measurable m (P.smooth m))).trans ?_
  have he : Tendsto (fun _ : ℕ => ENNReal.ofReal c) atTop (𝓝 (ENNReal.ofReal c)) :=
    tendsto_const_nhds
  exact (liminf_le_liminf (Eventually.of_forall fun m =>
    (layer_cost m (P.smooth m)).trans (ENNReal.ofReal_le_ofReal (P.bound m)))).trans_eq
      he.liminf_eq

end Envelope
end FourEqualAreas.Approx
