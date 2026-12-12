import FourEqualAreas.Collar

/-! A smooth, compactly supported test field pointing outward on the
square's sides and vanishing on a prescribed inner square. -/

noncomputable section
open Real Set Metric MeasureTheory

namespace FourEqualAreas.Collar

def cutoff : ContDiffBump (0 : Plane) := ⟨2, 3, by norm_num, by norm_num⟩

theorem cutoff_one {z : Plane} (hz : z ∈ square) : cutoff z = 1 := by
  apply ContDiffBump.one_of_mem_closedBall
  rw [mem_closedBall, dist_zero_right]
  change ‖z‖ ≤ 2
  apply le_of_sq_le_sq _ (by norm_num)
  simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  have h (i : Fin 2) := pow_le_pow_left₀ (hz i).1 (hz i).2 2
  linarith only [h 0, h 1]

def component (D : Collar) (x y : ℝ) := D.normal x * D.lateral y

def field (D : Collar) (z : Plane) := cutoff z •
  pt (D.component (z 0) (z 1)) (D.component (z 1) (z 0))

theorem smooth (D : Collar) : ContDiff ℝ 1 D.field := by
  have hn : ContDiff ℝ 1 D.normal :=
    ((D.endBump 1).contDiff (n := 1)).sub ((D.endBump 0).contDiff (n := 1))
  have hl : ContDiff ℝ 1 D.lateral := D.lateral.contDiff (n := 1)
  have he (i : Fin 2) : ContDiff ℝ 1 (fun z : Plane => z i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  have hc (i j : Fin 2) : ContDiff ℝ 1 (fun z : Plane => D.component (z i) (z j)) :=
    (hn.comp (he i)).mul (hl.comp (he j))
  apply (cutoff.contDiff (n := 1)).smul
  simp_rw [pt_eq]
  exact ((hc 0 1).smul contDiff_const).add ((hc 1 0).smul contDiff_const)

theorem component_bound (D : Collar) (x y : ℝ) : |D.component x y| ≤ 1 := by
  rw [component, abs_mul, abs_of_nonneg D.lateral.nonneg]
  exact (mul_le_of_le_one_right (abs_nonneg _) D.lateral.le_one).trans (D.normal_bound x)

theorem component_pair (D : Collar) (x y : ℝ) :
    ‖pt (D.component x y) (D.component y x)‖ ≤ 1 := by
  apply le_of_sq_le_sq _ zero_le_one
  simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, pt_zero, pt_one,
    Real.norm_eq_abs, sq_abs]
  have hs (a b : ℝ) : D.component a b ^ 2 ≤ 1 := by
    simpa only [sq_abs, one_pow] using
      pow_le_pow_left₀ (abs_nonneg _) (D.component_bound a b) 2
  by_cases hx : D.d ≤ min x (1-x)
  · have he : D.component x y = 0 := by simp [component, D.normal_middle hx]
    simpa [he] using hs y x
  · have he : D.component y x = 0 := by simp [component, D.lateral_off hx]
    simpa [he] using hs x y

theorem test (D : Collar) : TestField D.field := by
  refine ⟨D.smooth, cutoff.hasCompactSupport.smul_right, ?_⟩
  intro z
  rw [field, norm_smul, Real.norm_eq_abs, abs_of_nonneg cutoff.nonneg]
  exact (mul_le_of_le_one_left (norm_nonneg _) cutoff.le_one).trans (D.component_pair _ _)

theorem vanishes (D : Collar) {z : Plane} (hd : D.d ≤ depth z) : D.field z = 0 := by
  obtain ⟨h₀,h₁⟩ := le_min_iff.mp hd
  simp only [field, component, D.normal_middle h₀, D.normal_middle h₁, zero_mul, pt_eq,
    zero_smul, add_zero, smul_zero]

theorem side_integral (D : Collar) :
    1 - 4*D.d ≤ ∫ t in (0:ℝ)..1, D.lateral t := by
  have hn : 2*D.d ≤ 1-2*D.d := by linarith only [D.small]
  have ht : EqOn (fun x => D.lateral x) (fun _ => (1:ℝ)) (uIcc (2*D.d) (1-2*D.d)) := by
    rw [uIcc_of_le hn]
    intro x hx
    apply ContDiffBump.one_of_mem_closedBall
    rw [mem_closedBall, Real.dist_eq]
    change |x-1/2| ≤ 1/2-2*D.d
    rw [abs_le]
    constructor <;> linarith only [hx.1,hx.2]
  have h := intervalIntegral.integral_mono_interval (μ := volume) (f := (D.lateral : ℝ → ℝ))
    (by linarith only [D.pos] : 0 ≤ 2*D.d) hn (by linarith only [D.pos] : 1-2*D.d ≤ 1)
    (Filter.Eventually.of_forall fun _ => D.lateral.nonneg)
    (D.lateral.continuous.intervalIntegrable _ _)
  rw [intervalIntegral.integral_congr ht, intervalIntegral.integral_const, smul_eq_mul] at h
  linarith only [h]

end FourEqualAreas.Collar
