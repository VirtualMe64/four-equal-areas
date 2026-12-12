import FourEqualAreas.Angular

/-! A continuous upper bound on the support function of a corner patch.
Its integral over a quadrant equals the interior cost. -/
noncomputable section
open Real Set MeasureTheory
namespace FourEqualAreas

theorem flip_dist (b : Bool) (x y : ℝ) :
    |Diagonal.flip b x - Diagonal.flip b y| = |x-y| := by
  cases b
  · rfl
  · change |1-x-(1-y)| = _
    rw [sub_sub_sub_cancel_left,abs_sub_comm]

variable {A : Cells} {D : ∀ i, Division (A i)} {M : EdgeMesh D} {S : Finset (Piece D)}

namespace EdgeMesh.Pairing
variable (P : M.Pairing)

def envelope (S : Finset (Piece D)) (θ : ℝ) :=
  ∑ e ∈ P.rim S, angular |(M.edge e).dst 0-(M.edge e).src 0| |(M.edge e).dst 1-(M.edge e).src 1| θ

theorem envelope_cont (S : Finset (Piece D)) : Continuous (P.envelope S) :=
  continuous_finset_sum _ (fun _ _ => angular_cont _ _)

theorem envelope_integral (S : Finset (Piece D)) :
    (∫ θ in (0:ℝ)..π/2, P.envelope S θ) = P.cost S := by
  let f (e : M.Side) := angular |(M.edge e).dst 0-(M.edge e).src 0| |(M.edge e).dst 1-(M.edge e).src 1|
  have hi (e : M.Side) (_ : e ∈ P.rim S) : IntervalIntegrable (f e) volume 0 (π/2) :=
    (angular_cont _ _).intervalIntegrable _ _
  unfold envelope
  rw [intervalIntegral.integral_finset_sum hi,P.cost_rim]
  exact Finset.sum_congr rfl fun e _ => (M.edge e).angle

theorem width_eq (F : Frame) {θ : ℝ} (h : θ ∈ Ioo (0:ℝ) (π/2)) :
    F.width P S (cos θ) (sin θ) + F.width P S (cos θ) (-sin θ) = 2 * P.envelope S θ := by
  have hc := cos_pos_of_mem_Ioo (x := θ) ⟨by linarith [h.1,pi_pos],h.2⟩
  have hs := sin_pos_of_pos_of_lt_pi h.1 (by linarith [h.2,pi_pos])
  rw [Frame.width,Frame.width,← Finset.sum_add_distrib,envelope,Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  let L := M.edge e
  have hl : F.dot (cos θ) (sin θ) L.dst - F.dot (cos θ) (sin θ) L.src =
      (F.X L.dst - F.X L.src)*cos θ + (F.Y L.dst - F.Y L.src)*sin θ := by unfold Frame.dot; ring
  have hr : F.dot (cos θ) (-sin θ) L.dst - F.dot (cos θ) (-sin θ) L.src =
      (F.X L.dst - F.X L.src)*cos θ - (F.Y L.dst - F.Y L.src)*sin θ := by unfold Frame.dot; ring
  rw [hl,hr,abs_pair,abs_mul,abs_mul,abs_of_pos hc,abs_of_pos hs]
  unfold Frame.X Frame.Y
  rw [flip_dist,flip_dist]
  rfl

theorem support_le (ha : Admissible A) {F : Frame} (H : F.Sector S) {z : Plane} (hz : z ∈ body S)
    {θ : ℝ} (ht : θ ∈ Icc (0:ℝ) (π/2)) :
    F.X z*cos θ + F.Y z*sin θ ≤ P.envelope S θ := by
  let f := fun t => F.X z*cos t + F.Y z*sin t
  have hf : Continuous f := by unfold f; fun_prop
  have he : Ioo (0:ℝ) (π/2) ⊆ {t | f t ≤ P.envelope S t} := by
    intro t h
    have hc := cos_pos_of_mem_Ioo (x := t) ⟨by linarith [h.1,pi_pos],h.2⟩
    have hs := sin_pos_of_pos_of_lt_pi h.1 (by linarith [h.2,pi_pos])
    have hu := H.support P ha hc hs hz
    rw [P.width_eq F h,Frame.dot] at hu
    change F.X z*cos t + F.Y z*sin t ≤ _
    linarith only [hu]
  have hh := closure_minimal he (isClosed_le hf (P.envelope_cont S))
  rw [closure_Ioo (by positivity : (0:ℝ) < π/2).ne] at hh
  exact hh ht

end EdgeMesh.Pairing
end FourEqualAreas
