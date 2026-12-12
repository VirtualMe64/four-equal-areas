import FourEqualAreas.ResidualBound

/-! Each comparison between the two quadratic families is affine.
A superlevel set is specified by finitely many such comparisons. -/
noncomputable section
open Real Set MeasureTheory
namespace FourEqualAreas.Approx.TaylorData
open Arrangement Repair

variable {f : Scalar} {r : ℝ} (D : TaylorData f) (N : Net r)

def coeff (a b z : Plane) :=
  fderiv ℝ f a z + 4 * D.L * (inner ℝ z a - inner ℝ z b)

def testLine (a b : Plane) (t : ℝ) : Line :=
  ⟨D.coeff a b (EuclideanSpace.single 0 1),D.coeff a b (EuclideanSpace.single 1 1),
    t - f a + fderiv ℝ f a a + 2*D.L*(‖a‖^2 - ‖b‖^2)⟩

theorem coeff_eq (a b z : Plane) (t : ℝ) :
    (D.testLine a b t).form z = D.coeff a b z := by
  have he : pt (z 0) (z 1) = z := coords.symm_apply_apply z
  rw [← he]
  simp only [Line.form,testLine,pt_zero,pt_one,coeff,pt_eq,map_add,map_smul,
    smul_eq_mul,inner_add_left,real_inner_smul_left]
  ring

theorem compare (a b z : Plane) (t : ℝ) :
    t < D.tangent a z - D.base b z ↔ ¬ (D.testLine a b t).form z ≤ (D.testLine a b t).d := by
  rw [D.coeff_eq,not_le]
  simp only [tangent,base,coeff,testLine,dist_eq_norm,norm_sub_sq_real,map_sub]
  constructor <;> intro h <;> linarith only [h]

def lines (t : ℝ) : (↥N.pts × ↥N.pts) → Line :=
  fun p => D.testLine p.1.val p.2.val t

theorem criterion (z : Plane) (t : ℝ) :
    t < D.model N z ↔ ∃ a : ↥N.pts, ∀ b : ↥N.pts, ¬ answer (D.lines N t) z (a,b) := by
  constructor
  · intro h
    obtain ⟨a,ha,e⟩ := N.achieves D.tangent z
    rw [model,e] at h
    refine ⟨⟨a,ha⟩,fun b => (D.compare a b.val z t).mp ?_⟩
    exact h.trans_le (sub_le_sub_left (N.le_high D.base z b.property) _)
  · rintro ⟨a,ha⟩
    obtain ⟨b,hb,e⟩ := N.achieves D.base z
    rw [model,e]
    exact ((D.compare a.val b z t).mpr (ha ⟨b,hb⟩)).trans_le
      (sub_le_sub (N.le_high D.tangent z a.property) le_rfl)

theorem poly (t : ℝ) : PolySet (level (D.model N) t) := by
  refine ⟨?_,fun _ h => h.1,↥N.pts × ↥N.pts,inferInstance,D.lines N t,
    fun u => ∃ a, ∀ b, ¬ u (a,b),fun z hz => ?_⟩
  · have he : level (D.model N) t = square ∩
        ⋃ a : ↥N.pts, ⋂ b : ↥N.pts, {z | ¬ answer (D.lines N t) z (a,b)} := by
      ext z
      simp only [level,mem_setOf_eq,mem_inter_iff,mem_iUnion,mem_iInter,D.criterion]
    rw [he]
    refine square_measurable.inter (MeasurableSet.iUnion fun a => MeasurableSet.iInter fun b => ?_)
    exact (isClosed_le (D.lines N t (a,b)).continuous continuous_const).measurableSet.compl
  · exact (and_iff_right hz).trans (D.criterion N z t)

end FourEqualAreas.Approx.TaylorData
