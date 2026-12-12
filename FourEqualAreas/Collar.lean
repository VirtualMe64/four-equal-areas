import FourEqualAreas.Slices
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! Smooth fields near the outside of the square. The four sides have
disjoint active strips so the combined field has norm at most one. -/

noncomputable section
open Real Set Metric MeasureTheory

namespace FourEqualAreas

theorem inside_coords {z : Plane} (hz : z ∈ interior square) (i : Fin 2) :
    z i ∈ Ioo (0:ℝ) 1 := by
  let g : Plane →L[ℝ] ℝ := EuclideanSpace.proj i
  have hg : Function.Surjective g := by
    intro t
    exact ⟨WithLp.toLp 2 (fun _ => t), rfl⟩
  have hs : g '' square ⊆ Icc (0:ℝ) 1 := by
    rintro _ ⟨w,hw,rfl⟩
    exact hw i
  rw [← interior_Icc]
  exact interior_mono hs ((g.isOpenMap hg).image_interior_subset square ⟨z,hz,rfl⟩)

def depth (z : Plane) := min (min (z 0) (1-z 0)) (min (z 1) (1-z 1))

theorem depth_continuous : Continuous depth := by
  have h (i : Fin 2) : Continuous (fun z : Plane => z i) :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) i
  exact ((h 0).min (continuous_const.sub (h 0))).min ((h 1).min (continuous_const.sub (h 1)))

theorem depth_pos {z : Plane} (hz : z ∈ interior square) : 0 < depth z :=
  lt_min (lt_min (inside_coords hz 0).1 (sub_pos.mpr (inside_coords hz 0).2))
    (lt_min (inside_coords hz 1).1 (sub_pos.mpr (inside_coords hz 1).2))

theorem compact_depth {K : Set Plane} (hc : IsCompact K) (hs : K ⊆ interior square) :
    ∃ d : ℝ, 0 < d ∧ ∀ z ∈ K, d ≤ depth z := by
  rcases K.eq_empty_or_nonempty with h | h
  · exact ⟨1,zero_lt_one,by simp [h]⟩
  obtain ⟨z,hz,hm⟩ := hc.exists_isMinOn h depth_continuous.continuousOn
  exact ⟨depth z, depth_pos (hs hz), fun _ hw => hm hw⟩

structure Collar where
  d : ℝ
  pos : 0 < d
  small : d < 1/4

namespace Collar

def lateral (D : Collar) : ContDiffBump (1/2 : ℝ) :=
  ⟨1/2-2*D.d, 1/2-D.d, by linarith only [D.small], by linarith only [D.pos]⟩

def endBump (D : Collar) (a : ℝ) : ContDiffBump a :=
  ⟨D.d/2, D.d, by linarith only [D.pos], by linarith only [D.pos]⟩

def normal (D : Collar) (t : ℝ) := D.endBump 1 t - D.endBump 0 t

theorem normal_bound (D : Collar) (t : ℝ) : |D.normal t| ≤ 1 := by
  have h (a : ℝ) : 0 ≤ D.endBump a t := (D.endBump a).nonneg
  have u (a : ℝ) : D.endBump a t ≤ 1 := (D.endBump a).le_one
  rw [normal, abs_le]
  constructor <;> linarith only [h 0, h 1, u 0, u 1]

theorem normal_middle (D : Collar) {x : ℝ} (h : D.d ≤ min x (1-x)) : D.normal x = 0 := by
  obtain ⟨hl,hr⟩ := le_min_iff.mp h
  have h₁ : D.endBump 1 x = 0 := by
    apply ContDiffBump.zero_of_le_dist
    rw [Real.dist_eq]
    exact hr.trans (by linarith only [neg_le_abs (x-1)])
  have h₀ : D.endBump 0 x = 0 := by
    apply ContDiffBump.zero_of_le_dist
    rw [Real.dist_eq, sub_zero]
    exact hl.trans (le_abs_self _)
  simp [normal,h₀,h₁]

theorem lateral_off (D : Collar) {x : ℝ} (h : ¬D.d ≤ min x (1-x)) : D.lateral x = 0 := by
  apply ContDiffBump.zero_of_le_dist
  rw [Real.dist_eq]
  change 1/2-D.d ≤ |x-1/2|
  rw [le_min_iff, not_and_or] at h
  rcases h with h | h
  · linarith only [h, neg_le_abs (x-1/2)]
  · linarith only [h, le_abs_self (x-1/2)]

theorem ends (D : Collar) : D.normal 0 = -1 ∧ D.normal 1 = 1 := by
  have hs (a : ℝ) : D.endBump a a = 1 :=
    (D.endBump a).one_of_mem_closedBall (mem_closedBall_self (D.endBump a).rIn_pos.le)
  have h₁ : D.endBump 1 0 = 0 := by
    apply ContDiffBump.zero_of_le_dist
    change D.d ≤ _
    norm_num
    linarith only [D.small]
  have h₀ : D.endBump 0 1 = 0 := by
    apply ContDiffBump.zero_of_le_dist
    change D.d ≤ _
    norm_num
    linarith only [D.small]
  simp [normal, hs, h₁, h₀]

end Collar
end FourEqualAreas
