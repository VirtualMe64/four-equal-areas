import FourEqualAreas.TangentNet

/-! Subtract the maxima of two families of quadratic functions with the
same quadratic part. Every maximizing site is close to the query point. -/
noncomputable section
open Set Metric Real
namespace FourEqualAreas.Approx

variable {r : ℝ} {f : Scalar}

namespace Net
variable (N : Net r)

def high (F : Plane → Scalar) (x : Plane) := N.pts.sup' N.nonempty (fun a => F a x)

theorem achieves (F : Plane → Scalar) (x : Plane) :
    ∃ a ∈ N.pts, N.high F x = F a x :=
  Finset.exists_mem_eq_sup' N.nonempty _

theorem le_high (F : Plane → Scalar) (x : Plane) {a : Plane} (ha : a ∈ N.pts) :
    F a x ≤ N.high F x := Finset.le_sup' (fun b => F b x) ha

end Net

namespace TaylorData
variable (D : TaylorData f) (N : Net r)

def model (x : Plane) := N.high D.tangent x - N.high D.base x

theorem tangent_bound {x : Plane} (hx : x ∈ square) :
    f x - 3*D.L*r^2 ≤ N.high D.tangent x ∧ N.high D.tangent x ≤ f x := by
  obtain ⟨a,ha,ha'⟩ := N.near x hx
  have he := (D.sandwich hx (N.inside a ha)).1.trans (N.le_high D.tangent x ha)
  have hL := D.pos
  constructor
  · exact le_trans (sub_le_sub_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ dist_nonneg ha' 2) (by positivity)) _) he
  · obtain ⟨b,hb,hb'⟩ := N.achieves D.tangent x
    rw [hb']
    exact (D.sandwich hx (N.inside b hb)).2.trans (sub_le_self _ (by positivity))

theorem base_bound {x : Plane} (hx : x ∈ square) :
    -(2*D.L*r^2) ≤ N.high D.base x ∧ N.high D.base x ≤ 0 := by
  have hL := D.pos
  constructor
  · obtain ⟨a,ha,ha'⟩ := N.near x hx
    refine le_trans ?_ (N.le_high D.base x ha)
    unfold base
    rw [neg_mul,neg_mul,neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg ha' 2) (by positivity)
  · obtain ⟨a,_,ha'⟩ := N.achieves D.base x
    rw [ha',base,neg_mul,neg_mul]
    exact neg_nonpos.mpr (by positivity)

theorem model_error {x : Plane} (hx : x ∈ square) :
    |D.model N x - f x| ≤ 3*D.L*r^2 := by
  have ha := D.tangent_bound N hx
  have hb := D.base_bound N hx
  have hv := mul_nonneg D.pos.le (sq_nonneg r)
  rw [model,abs_le]
  constructor <;> linarith only [ha.1,ha.2,hb.1,hb.2,hv]

theorem tangent_site {x : Plane} (hx : x ∈ square) :
    ∃ a ∈ square, dist x a ≤ 2*r ∧ N.high D.tangent x = D.tangent a x ∧ a ∈ N.pts := by
  obtain ⟨a,ha,he⟩ := N.achieves D.tangent x
  refine ⟨a,N.inside a ha,?_,he,ha⟩
  have hv := (D.tangent_bound N hx).1.trans (he.le.trans (D.sandwich hx (N.inside a ha)).2)
  have hu : dist x a ^ 2 ≤ 3*r^2 :=
    (mul_le_mul_iff_right₀ D.pos).mp (by linarith only [hv])
  obtain ⟨_,_,hr⟩ := N.near x hx
  have hn := dist_nonneg.trans hr
  nlinarith only [hu,hn,sq_nonneg r]

theorem base_site {x : Plane} (hx : x ∈ square) :
    ∃ b, dist x b ≤ r ∧ N.high D.base x = D.base b x ∧ b ∈ N.pts := by
  obtain ⟨b,hb,he⟩ := N.achieves D.base x
  refine ⟨b,?_,he,hb⟩
  have hv := (D.base_bound N hx).1.trans he.le
  unfold base at hv
  have hu : dist x b ^ 2 ≤ r^2 :=
    (mul_le_mul_iff_right₀ D.pos).mp (by linarith only [hv])
  obtain ⟨_,_,hr⟩ := N.near x hx
  have hn := dist_nonneg.trans hr
  nlinarith only [hu,hn]

end TaylorData
end FourEqualAreas.Approx
