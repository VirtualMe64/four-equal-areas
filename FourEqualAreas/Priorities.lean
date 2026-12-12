import FourEqualAreas.VariationLimit

/-! Resolve overlapping colors by giving priority either to low or to
high indices. A scalar cost calculation controls the average of the two
orders. The estimate works for fractional weights in [0,1]. -/
noncomputable section
open Set MeasureTheory
namespace FourEqualAreas.Approx

abbrev Four (α : Type) := Fin 4 → α
abbrev Scalar := Plane → ℝ

def backward {α : Type} (a : Four α) : Four α := fun i => a i.rev

def prefer {α : Type} (op : α → α → α) (a : Four α) : Four α :=
  ![a 0,op (a 0) (a 1),op (a 0) (op (a 1) (a 2)),
    op (a 0) (op (a 1) (op (a 2) (a 3)))]

def skip (f g : Scalar) (z : Plane) := (1-f z)*g z

structure Soft (f : Scalar) : Prop where
  smooth : ContDiff ℝ 1 f
  unit : ∀ z, f z ∈ Icc (0:ℝ) 1

structure Score where
  p : ℝ
  c : ℝ

def Score.step (a b : Score) : Score :=
  ⟨(1-a.p)*b.p, (1-a.p)*b.c+b.p*a.c⟩

def score (f : Scalar) (z : Plane) : Score := ⟨f z,slope f z⟩

structure Controls (z : Plane) (a : Score) (f : Scalar) : Prop where
  soft : Soft f
  exactVal : f z = a.p
  cost : slope f z ≤ a.c

variable {f g : Scalar} {z : Plane} {a b : Score}

theorem Soft.controls (hf : Soft f) (z : Plane) : Controls z (score f z) f :=
  ⟨hf,rfl,le_rfl⟩

theorem Soft.skip (hf : Soft f) (hg : Soft g) : Soft (skip f g) := by
  refine ⟨(contDiff_const.sub hf.smooth).mul hg.smooth,fun x => ?_⟩
  have ht := sub_nonneg.mpr (hf.unit x).2
  exact ⟨mul_nonneg ht (hg.unit x).1,
    mul_le_one₀ (sub_le_self _ (hf.unit x).1) (hg.unit x).1 (hg.unit x).2⟩

theorem Controls.step (ha : Controls z a f) (hb : Controls z b g) :
    Controls z (a.step b) (skip f g) := by
  refine ⟨ha.soft.skip hb.soft,by rw [skip,ha.exactVal,hb.exactVal]; rfl,?_⟩
  have hn := sub_nonneg.mpr (ha.soft.unit z).2
  have hp := (hb.soft.unit z).1
  unfold slope skip
  rw [fderiv_fun_mul (show DifferentiableAt ℝ (fun x => 1-f x) z from
    (differentiableAt_const _).sub (ha.soft.smooth.differentiable le_rfl z))
    (hb.soft.smooth.differentiable le_rfl z),fderiv_const_sub]
  refine (norm_add_le _ _).trans ?_
  simp only [norm_smul,norm_neg,Real.norm_eq_abs,abs_of_nonneg hn,abs_of_nonneg hp]
  change _ ≤ (1-a.p)*b.c+b.p*a.c
  rw [← ha.exactVal,← hb.exactVal]
  exact add_le_add (mul_le_mul_of_nonneg_left hb.cost hn)
    (mul_le_mul_of_nonneg_left ha.cost hp)

theorem priority_controls {u : Four Scalar} (h : ∀ i, Soft (u i)) (z : Plane) (i : Fin 4) :
    Controls z (prefer Score.step (fun j => score (u j) z) i) (prefer skip u i) := by
  have hc (j) := (h j).controls z
  fin_cases i
  · exact hc 0
  · exact (hc 0).step (hc 1)
  · exact (hc 0).step ((hc 1).step (hc 2))
  · exact (hc 0).step ((hc 1).step ((hc 2).step (hc 3)))

def charge (a : Four Score) : ℝ := ∑ i, (prefer Score.step a i).c

theorem charge_bound (v : Four Score) (hp : ∀ i, (v i).p ∈ Icc (0:ℝ) 1)
    (hc : ∀ i, 0 ≤ (v i).c) :
    charge v + charge (backward v) ≤ 2*∑ i, (v i).c := by
  let a := v 0
  let b := v 1
  let c := v 2
  let d := v 3
  have h (i j) : 0 ≤ (v i).p + (1-(v i).p)*(v j).p :=
    add_nonneg (hp i).1 (mul_nonneg (sub_nonneg.mpr (hp i).2) (hp j).1)
  have h₁ : 0 ≤ a.p*(c.p+(1-c.p)*d.p)*b.c :=
    mul_nonneg (mul_nonneg (hp 0).1 (h 2 3)) (hc 1)
  have h₂ : 0 ≤ d.p*(b.p+(1-b.p)*a.p)*c.c :=
    mul_nonneg (mul_nonneg (hp 3).1 (h 1 0)) (hc 2)
  have he : charge v + charge (backward v) +
      2*(a.p*(c.p+(1-c.p)*d.p)*b.c+d.p*(b.p+(1-b.p)*a.p)*c.c) =
      2*∑ i, (v i).c := by
    unfold charge
    simp only [Fin.sum_univ_four]
    change (a.c+(a.step b).c+(a.step (b.step c)).c+(a.step (b.step (c.step d))).c) +
      (d.c+(d.step c).c+(d.step (c.step b)).c+(d.step (c.step (b.step a))).c) +
      _ = 2*(a.c+b.c+c.c+d.c)
    simp only [Score.step]
    ring
  exact (le_add_of_nonneg_right (mul_nonneg (by norm_num : (0:ℝ) ≤ 2)
    (add_nonneg h₁ h₂))).trans_eq he

end FourEqualAreas.Approx
