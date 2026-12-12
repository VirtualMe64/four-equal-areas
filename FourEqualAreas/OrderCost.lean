import FourEqualAreas.Priorities

/-! The two priority orders have combined cost at most twice the
input cost. This holds before passage to the limit. -/
noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace FourEqualAreas.Approx

def cost (u : Four Scalar) := ∑ i, energy (u i)

theorem prefer_soft {u : Four Scalar} (h : ∀ i, Soft (u i)) (i) :
    Soft (prefer skip u i) := (priority_controls h 0 i).soft

theorem order_slope {u : Four Scalar} (h : ∀ i, Soft (u i)) (z : Plane) :
    (∑ i, slope (prefer skip u i) z) + (∑ i, slope (prefer skip (backward u) i) z)
      ≤ 2*∑ i, slope (u i) z := by
  have hr : ∀ i, Soft (backward u i) := fun i => h i.rev
  have h₁ := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (priority_controls h z i).cost)
  have h₂ := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (priority_controls hr z i).cost)
  exact (add_le_add h₁ h₂).trans (charge_bound (fun i => score (u i) z) (fun i => (h i).unit z)
    (fun _ => norm_nonneg _))

theorem cost_integral {u : Four Scalar} (h : ∀ i, Soft (u i)) :
    IntegrableOn (fun z => ∑ i, slope (u i) z) square volume ∧
    (∫ z in square, ∑ i, slope (u i) z) = cost u := by
  have hi (i) (_ : i ∈ (Finset.univ : Finset (Fin 4))) :=
    inside_integrable (slope_continuous (h i).smooth) (Subset.refl square)
  exact ⟨integrable_finset_sum _ hi,integral_finset_sum _ hi⟩

theorem order_cost {u : Four Scalar} (h : ∀ i, Soft (u i)) :
    cost (prefer skip u) + cost (prefer skip (backward u)) ≤ 2*cost u := by
  have hr : ∀ i, Soft (backward u i) := fun i => h i.rev
  obtain ⟨h₁,he₁⟩ := cost_integral (prefer_soft h)
  obtain ⟨h₂,he₂⟩ := cost_integral (prefer_soft hr)
  obtain ⟨h₃,he₃⟩ := cost_integral h
  rw [← he₁,← he₂,← he₃,← integral_add h₁ h₂,← integral_const_mul]
  exact integral_mono (h₁.add h₂) (h₃.const_mul _) (order_slope h)

def exclude (s t : Set Plane) := t \ s

def resolves (u : ℕ → Four Scalar) (E : Cells) : Prop :=
  ∀ i, Recovers (fun n => u n i) (E i)

theorem Recovers.skip {u v : ℕ → Scalar} {E F : Set Plane}
    (hu : Recovers u E) (hv : Recovers v F) :
    Recovers (fun n => skip (u n) (v n)) (exclude E F) := by
  have h (n) := (Soft.skip (f := u n) ⟨hu.1 n,hu.2.1 n⟩ (g := v n) ⟨hv.1 n,hv.2.1 n⟩)
  refine ⟨fun n => (h n).smooth,fun n => (h n).unit,?_⟩
  filter_upwards [hu.2.2,hv.2.2] with z ha hb
  have he : char (exclude E F) z = (1-char E z)*char F z := by
    by_cases a : z ∈ E <;> by_cases b : z ∈ F <;> simp [char,exclude,a,b]
  rw [he]
  exact (tendsto_const_nhds.sub ha).mul hb

variable {u : ℕ → Four Scalar} {E : Cells}

theorem resolves.preferred (h : resolves u E) :
    resolves (fun n => prefer skip (u n)) (prefer exclude E) := by
  intro i
  fin_cases i
  · exact h 0
  · exact (h 0).skip (h 1)
  · exact (h 0).skip ((h 1).skip (h 2))
  · exact (h 0).skip ((h 1).skip ((h 2).skip (h 3)))

theorem resolves.reversed (h : resolves u E) :
    resolves (fun n => backward (u n)) (backward E) := fun i => h i.rev

end FourEqualAreas.Approx
