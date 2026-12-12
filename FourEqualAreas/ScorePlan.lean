import FourEqualAreas.LevelTests

/-! Assemble independent scalar approximations. One common threshold
will be used for all four colors. -/
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace FourEqualAreas.Approx

structure PolyScore (f : Scalar) (δ : ℝ) where
  v : Scalar
  sets : ∀ t, PolySet (level v t)
  close : ∀ z ∈ square, |v z - f z| ≤ δ
  envelope : Envelope v (energy f + δ)

/-- The remaining scalar approximation statement. -/
def ScalarApproximation : Prop :=
  ∀ f : Scalar, ContDiff ℝ 2 f → ∀ δ : ℝ, 0 < δ → Nonempty (PolyScore f δ)

structure Plan (A : Cells) where
  S : SmoothSequence A
  scores : ∀ n i, PolyScore (S.f n i) (Collar.seq n).d

namespace Plan

variable {A : Cells} (R : Plan A)

def cells (n : ℕ) (t : ℝ) : Cells := fun i => level (R.scores n i).v t
def estimate (n : ℕ) (t : ℝ) := ∑ i, (R.scores n i).envelope.estimate t
def bound (n : ℕ) := ∑ i, ENNReal.ofReal (energy (R.S.f n i) + (Collar.seq n).d)

theorem poly (n : ℕ) (t : ℝ) (i) : PolySet (R.cells n t i) := (R.scores n i).sets t

theorem measurable (n) : Measurable (R.estimate n) :=
  Finset.measurable_sum _ fun i _ => (R.scores n i).envelope.measurable

theorem average (n) : (∫⁻ t in levels, R.estimate n t) ≤ R.bound n := by
  unfold estimate
  rw [lintegral_finset_sum _ (fun i _ => (R.scores n i).envelope.measurable)]
  exact Finset.sum_le_sum fun i _ => (R.scores n i).envelope.average

theorem cost_le (n t) : relativeSum (R.cells n t) ≤ R.estimate n t :=
  Finset.sum_le_sum fun i _ =>
    (R.scores n i).envelope.majorizes t (R.poly n t i).measurable

theorem bound_limit (ha : Admissible A) (hf : relativeSum A ≠ ∞) :
    Tendsto R.bound atTop (𝓝 (relativeSum A)) := by
  unfold relativeSum
  refine tendsto_finset_sum Finset.univ fun i hi => ?_
  have ht := ENNReal.sum_ne_top.mp hf i hi
  simpa only [add_zero,ENNReal.ofReal_toReal ht] using
    ENNReal.tendsto_ofReal ((R.S.strict ha i).add Collar.seq_zero)

theorem converges {t : ℝ} (ht : t ∈ levels) (i) :
    ∀ᵐ z ∂volume.restrict square,
      Tendsto (fun n => char (R.cells n t i) z) atTop (𝓝 (char (A i) z)) := by
  apply indicator_limit (v := fun n => (R.scores n i).v) _ ht
  filter_upwards [R.S.limit i,ae_restrict_mem square_measurable] with z hz hs
  have he : Tendsto (fun n => (R.scores n i).v z - R.S.f n i z) atTop (𝓝 0) :=
    squeeze_zero_norm (fun n => (R.scores n i).close z hs) Collar.seq_zero
  simpa only [sub_add_cancel,zero_add] using he.add hz

theorem areas (ha : Admissible A) {t : ℝ} (ht : t ∈ levels) (i) :
    Tendsto (fun n => volume.real (R.cells n t i)) atTop (𝓝 (1/4 : ℝ)) := by
  have h := test_limit (ha.measurable i) (ha.contained i) (fun n => R.poly n t i)
    (R.converges ht i) (continuous_const (y := (1:ℝ)))
  simpa only [setIntegral_const,smul_eq_mul,mul_one,ha.quarter] using h

theorem covers {t : ℝ} (ht : t < 1/8) :
    ∀ᶠ n in atTop, Cover (R.cells n t) := by
  filter_upwards [Collar.seq_zero.eventually_lt_const (show (0:ℝ) < 1/8 by norm_num)] with n hn
  refine ⟨R.poly n t,fun z hz => ?_⟩
  have hi : ∃ i, 1/4 ≤ R.S.f n i z := by
    by_contra! h
    have e := R.S.sum n z hz
    rw [Fin.sum_univ_four] at e
    linarith only [h 0,h 1,h 2,h 3,e]
  obtain ⟨i,hi⟩ := hi
  refine mem_iUnion.mpr ⟨i,hz,?_⟩
  linarith only [ht,hn,hi,(abs_le.mp ((R.scores n i).close z hz)).1]

end Plan
end FourEqualAreas.Approx
