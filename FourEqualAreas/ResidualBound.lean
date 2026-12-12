import FourEqualAreas.ActiveSites

/-! Control the Lipschitz constant of the error in the two-maxima
model. Nearby points use their active sites, and widely separated
points only need the uniform quadratic bound. -/
noncomputable section
open Real Set Metric
namespace FourEqualAreas.Approx.TaylorData
variable {r : ℝ} {f : Scalar} (D : TaylorData f) (N : Net r)

theorem base_jump {x y a : Plane} (hx : dist x a ≤ 3*r) (hy : dist y a ≤ 3*r) :
    D.base a x - D.base a y ≤ 12*D.L*r*dist x y := by
  have h := abs_le.mp (abs_dist_sub_le x y a)
  have h₁ := mul_le_mul_of_nonneg_right (show dist y a - dist x a ≤ dist x y by
    linarith only [h.1]) (add_nonneg (dist_nonneg (x := y) (y := a)) (dist_nonneg (x := x) (y := a)))
  have h₂ := mul_le_mul_of_nonneg_left
    (show dist y a + dist x a ≤ 6*r by linarith only [hx,hy]) (dist_nonneg (x := x) (y := y))
  have he := mul_le_mul_of_nonneg_left (h₁.trans h₂) D.pos.le
  unfold base
  linarith only [he]

theorem near_residual (hr : 0 < r) {x y : Plane} (hx : x ∈ square) (hy : y ∈ square)
    (h : dist x y ≤ r) :
    (D.model N x - f x) - (D.model N y - f y) ≤ 27*D.L*r*dist x y := by
  obtain ⟨a,ha,ha',ex,ma⟩ := D.tangent_site N hx
  obtain ⟨b,hb',ey,mb⟩ := D.base_site N hy
  have hxa : dist x a ≤ 3*r := by linarith only [ha',hr]
  have hya : dist y a ≤ 3*r := by linarith only [dist_triangle y x a,ha',h,dist_comm x y]
  have hxb : dist x b ≤ 3*r := by linarith only [dist_triangle x y b,h,hb',hr]
  have hyb : dist y b ≤ 3*r := by linarith only [hb',hr]
  have et := (abs_le.mp (D.local_error hx hy ha hxa hya)).1
  have ea := D.base_jump hxa hya
  have eb := D.base_jump hyb hxb
  rw [dist_comm y x] at eb
  have low := N.le_high D.tangent y ma
  have high := N.le_high D.base x mb
  unfold model
  rw [ex,ey]
  unfold tangent at low ⊢
  rw [map_sub] at low et ⊢
  linarith only [low,high,et,ea,eb]

theorem residual (hr : 0 < r) (x : Plane) (hx : x ∈ square) (y : Plane) (hy : y ∈ square) :
    (D.model N x - f x) - (D.model N y - f y) ≤ 27*D.L*r*dist x y := by
  rcases le_total (dist x y) r with h|h
  · exact D.near_residual N hr hx hy h
  have hp := D.pos
  have hu := mul_le_mul_of_nonneg_left h (mul_pos hp hr).le
  linarith only [(abs_le.mp (D.model_error N hx)).2,(abs_le.mp (D.model_error N hy)).1,
    hu,mul_nonneg hp.le (sq_nonneg r)]

end FourEqualAreas.Approx.TaylorData
