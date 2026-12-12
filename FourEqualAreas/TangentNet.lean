import FourEqualAreas.ResidualEnvelope

/-! Choose finitely many sampling points in the square. A uniform bound
on the second derivative controls the Taylor error at each point. -/
noncomputable section
open Set Metric MeasureTheory Real
namespace FourEqualAreas.Approx

structure TaylorData (f : Scalar) where
  L : ℝ
  pos : 0 < L
  smooth : ContDiff ℝ 1 f
  control : ∀ x ∈ square, ∀ a ∈ square,
    ‖fderiv ℝ f x - fderiv ℝ f a‖ ≤ L * dist x a

variable {f : Scalar}

theorem taylor_data (h : ContDiff ℝ 2 f) : Nonempty (TaylorData f) := by
  have hd : ContDiff ℝ 1 (fderiv ℝ f) := h.fderiv_right (by norm_num)
  obtain ⟨M,hm⟩ := square_compact.exists_bound_of_continuousOn
    (hd.continuous_fderiv le_rfl).continuousOn
  refine ⟨⟨max 1 M,lt_of_lt_of_le zero_lt_one (le_max_left _ _),h.of_le (by norm_num),
    fun x hx a ha => ?_⟩⟩
  rw [dist_eq_norm]
  exact convex_square.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hd.differentiable le_rfl z) (fun z hz => (hm z hz).trans (le_max_right _ _)) ha hx

structure Net (r : ℝ) where
  pts : Finset Plane
  nonempty : pts.Nonempty
  inside : ∀ x ∈ pts, x ∈ square
  near : ∀ x ∈ square, ∃ a ∈ pts, dist x a ≤ r

theorem finite_net {r : ℝ} (hr : 0 < r) : Nonempty (Net r) := by
  classical
  obtain ⟨s,hs,hfin,h⟩ := square_compact.finite_cover_balls hr
  have hn (x) (hx : x ∈ square) : ∃ a ∈ hfin.toFinset, dist x a ≤ r := by
    obtain ⟨a,ha,h'⟩ := mem_iUnion₂.mp (h hx)
    exact ⟨a,hfin.mem_toFinset.mpr ha,(mem_ball.mp h').le⟩
  obtain ⟨a,ha,_⟩ := hn _ (corner_inside 0)
  exact ⟨⟨hfin.toFinset,⟨a,ha⟩,fun _ hu => hs (hfin.mem_toFinset.mp hu),hn⟩⟩

namespace TaylorData
variable (D : TaylorData f)

theorem local_error {x y a : Plane} {s : ℝ} (hx : x ∈ square) (hy : y ∈ square)
    (ha : a ∈ square) (hx' : dist x a ≤ s) (hy' : dist y a ≤ s) :
    |f x - f y - fderiv ℝ f a (x-y)| ≤ D.L*s*dist x y := by
  have hc := convex_square.inter (convex_closedBall a s)
  rw [← Real.norm_eq_abs,dist_eq_norm]
  exact hc.norm_image_sub_le_of_norm_fderiv_le' (fun z _ => D.smooth.differentiable le_rfl z)
    (fun z hz => (D.control _ hz.1 _ ha).trans
      (mul_le_mul_of_nonneg_left (mem_closedBall.mp hz.2) D.pos.le))
    ⟨hy,mem_closedBall.mpr hy'⟩ ⟨hx,mem_closedBall.mpr hx'⟩

def base (a z : Plane) := -2*D.L*(dist z a)^2
def tangent (a z : Plane) := f a + fderiv ℝ f a (z-a) + D.base a z

theorem sandwich {x a : Plane} (hx : x ∈ square) (ha : a ∈ square) :
    f x - 3*D.L*(dist x a)^2 ≤ D.tangent a x ∧
    D.tangent a x ≤ f x - D.L*(dist x a)^2 := by
  have h := abs_le.mp (D.local_error hx ha ha le_rfl (by rw [dist_self]; exact dist_nonneg))
  unfold tangent base
  constructor <;> linarith only [h.1,h.2]

end TaylorData
end FourEqualAreas.Approx
