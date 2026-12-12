import FourEqualAreas.Area
import Mathlib.MeasureTheory.Integral.Prod

/-! Test fields in Cartesian coordinates. We use one-dimensional derivatives
along coordinate lines, so Fubini and the fundamental theorem of calculus
can be applied to the two coordinates separately. -/

noncomputable section
open MeasureTheory Real Set

namespace FourEqualAreas

theorem pt_eq (x y : ℝ) :
    pt x y = x • EuclideanSpace.single 0 1 + y • EuclideanSpace.single 1 1 := by
  ext i
  fin_cases i <;> simp [EuclideanSpace.single_apply]

theorem continuous_pt {D : Type*} [TopologicalSpace D] {f g : D → ℝ}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun t => pt (f t) (g t)) := by
  simp_rw [pt_eq]
  exact (hf.smul continuous_const).add (hg.smul continuous_const)

theorem pt_dx (x y : ℝ) :
    HasDerivAt (fun s => pt s y) (EuclideanSpace.single 0 1) x := by
  simp_rw [pt_eq]
  simpa using ((hasDerivAt_id' x).smul_const (EuclideanSpace.single (0 : Fin 2) (1:ℝ))).add_const
    (y • EuclideanSpace.single 1 1)

theorem pt_dy (x y : ℝ) :
    HasDerivAt (fun s => pt x s) (EuclideanSpace.single 1 1) y := by
  simp_rw [pt_eq]
  simpa using ((hasDerivAt_id' y).smul_const (EuclideanSpace.single (1 : Fin 2) (1:ℝ))).const_add
    (x • EuclideanSpace.single 0 1)

theorem continuous_turn : Continuous turn := continuous_const.sub continuous_id

theorem continuous_mirror : Continuous mirror :=
  continuous_pt (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1)
    (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0)

/-- Only the two partial derivatives occurring in the divergence are needed. -/
structure FluxField where
  u : Plane → ℝ
  w : Plane → ℝ
  dx : Plane → ℝ
  dy : Plane → ℝ
  cu : Continuous u
  cw : Continuous w
  cx : Continuous dx
  cy : Continuous dy
  du : ∀ x y, HasDerivAt (fun t => u (pt t y)) (dx (pt x y)) x
  dw : ∀ x y, HasDerivAt (fun t => w (pt x t)) (dy (pt x y)) y
  unit : ∀ z, u z ^ 2 + w z ^ 2 ≤ 1

namespace FluxField

def ofTest (X : Plane → Plane) (h : TestField X) : FluxField where
  u z := X z 0
  w z := X z 1
  dx z := (fderiv ℝ X z (EuclideanSpace.single 0 1)) 0
  dy z := (fderiv ℝ X z (EuclideanSpace.single 1 1)) 1
  cu := (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).comp h.1.continuous
  cw := (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1).comp h.1.continuous
  cx := (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).comp
    ((h.1.continuous_fderiv le_rfl).clm_apply continuous_const)
  cy := (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1).comp
    ((h.1.continuous_fderiv le_rfl).clm_apply continuous_const)
  du x y := by
    have d := ((h.1.differentiable le_rfl) (pt x y)).hasFDerivAt.comp_hasDerivAt x (pt_dx x y)
    exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivAt x d
  dw x y := by
    have d := ((h.1.differentiable le_rfl) (pt x y)).hasFDerivAt.comp_hasDerivAt y (pt_dy x y)
    exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp_hasDerivAt y d
  unit z := by
    have hs := pow_le_pow_left₀ (norm_nonneg _) (h.2.2 z) 2
    simpa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs] using hs

def swap (F : FluxField) : FluxField where
  u z := F.w (mirror z)
  w z := F.u (mirror z)
  dx z := F.dy (mirror z)
  dy z := F.dx (mirror z)
  cu := F.cw.comp continuous_mirror
  cw := F.cu.comp continuous_mirror
  cx := F.cy.comp continuous_mirror
  cy := F.cx.comp continuous_mirror
  du x y := F.dw y x
  dw x y := F.du y x
  unit z := by rw [add_comm]; exact F.unit _

def rotate (F : FluxField) : FluxField where
  u z := -F.u (turn z)
  w z := -F.w (turn z)
  dx z := F.dx (turn z)
  dy z := F.dy (turn z)
  cu := (F.cu.comp continuous_turn).neg
  cw := (F.cw.comp continuous_turn).neg
  cx := F.cx.comp continuous_turn
  cy := F.cy.comp continuous_turn
  du x y := by
    have e := ((F.du (1-x) (1-y)).comp x ((hasDerivAt_id' x).const_sub 1)).neg
    rw [mul_neg_one, neg_neg] at e
    simp only [turn_pt]
    exact e
  dw x y := by
    have e := ((F.dw (1-x) (1-y)).comp y ((hasDerivAt_id' y).const_sub 1)).neg
    rw [mul_neg_one, neg_neg] at e
    simp only [turn_pt]
    exact e
  unit z := by simpa only [neg_sq] using F.unit (turn z)

def flux (F : FluxField) (E : Set Plane) : ℝ := ∫ z in E, (F.dx z + F.dy z)

theorem flux_test (X : Plane → Plane) (h : TestField X) (E : Set Plane) :
    (ofTest X h).flux E = ∫ z in E, divergence X z := by
  simp only [flux, ofTest, divergence, Fin.sum_univ_two]

theorem flux_swap (F : FluxField) (E : Set Plane) :
    F.flux (mirror ⁻¹' E) = F.swap.flux E := by
  have h := mirror_preserving.setIntegral_preimage_emb mirror.measurableEmbedding
    (fun z => F.swap.dx z + F.swap.dy z) E
  simpa only [flux, swap, mirror_twice, add_comm] using h

theorem flux_turn (F : FluxField) (E : Set Plane) :
    F.flux (turn ⁻¹' E) = F.rotate.flux E := by
  have h := turn_preserving.setIntegral_preimage_emb turn.measurableEmbedding
    (fun z => F.rotate.dx z + F.rotate.dy z) E
  simpa only [flux, rotate, turn_twice] using h

end FluxField
end FourEqualAreas
