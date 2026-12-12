import FourEqualAreas.Miranda
import FourEqualAreas.Area

/-! Opposite corners cannot be joined by two disjoint continuous paths
in the closed square. The argument permits contacts with the boundary. -/

noncomputable section
open Real Set

namespace FourEqualAreas

structure Route (a b : Plane) where
  path : ℝ → Plane
  continuous : ContinuousOn path (Icc 0 1)
  inside : ∀ t ∈ Icc (0:ℝ) 1, path t ∈ square
  start : path 0 = a
  finish : path 1 = b

theorem diagonals_cross (P : Route (pt 0 0) (pt 1 1)) (Q : Route (pt 1 0) (pt 0 1)) :
    ∃ s ∈ Icc (0:ℝ) 1, ∃ t ∈ Icc (0:ℝ) 1, P.path s = Q.path t := by
  let U (z : ℝ × ℝ) := P.path z.1 0 - Q.path z.2 0
  let V (z : ℝ × ℝ) := P.path z.1 1 - Q.path z.2 1
  have hc (i : Fin 2) :
      ContinuousOn (fun z : ℝ × ℝ => P.path z.1 i - Q.path z.2 i) Grid.box := by
    have he := PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) i
    exact (he.comp_continuousOn (P.continuous.comp continuous_fst.continuousOn
      (fun _ hz => hz.1))).sub (he.comp_continuousOn (Q.continuous.comp continuous_snd.continuousOn
      (fun _ hz => hz.2)))
  have hu : ContinuousOn U Grid.box := hc 0
  have hv : ContinuousOn V Grid.box := hc 1
  have h₁ (t : ℝ) (ht : t ∈ Icc 0 1) :
      U (0,t) + V (0,t) ≤ 0 ∧ 0 ≤ U (1,t) + V (1,t) := by
    obtain ⟨⟨h₀,h₁⟩,h₂,h₃⟩ := (square_iff _).mp (Q.inside t ht)
    simp only [U,V,P.start,P.finish,pt_zero,pt_one]
    constructor <;> linarith only [h₀,h₁,h₂,h₃]
  have h₂ (s : ℝ) (hs : s ∈ Icc 0 1) :
      U (s,0) - V (s,0) ≤ 0 ∧ 0 ≤ U (s,1) - V (s,1) := by
    obtain ⟨⟨h₀,h₁⟩,h₂,h₃⟩ := (square_iff _).mp (P.inside s hs)
    simp only [U,V,Q.start,Q.finish,pt_zero,pt_one]
    constructor <;> linarith only [h₀,h₁,h₂,h₃]
  obtain ⟨⟨s,t⟩,⟨hs,ht⟩,hx,hy⟩ := Grid.miranda (hu.add hv) (hu.sub hv) h₁ h₂
  refine ⟨s,hs,t,ht,?_⟩
  change U (s,t) + V (s,t) = 0 at hx
  change U (s,t) - V (s,t) = 0 at hy
  simp only [U,V] at hx hy
  ext i
  fin_cases i
  · change P.path s 0 = Q.path t 0
    linarith only [hx,hy]
  · change P.path s 1 = Q.path t 1
    linarith only [hx,hy]

end FourEqualAreas
