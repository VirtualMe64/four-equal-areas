import FourEqualAreas.WindowError
import FourEqualAreas.Approximation

/-! Exact identity between total and interior cost. It is enough to
approximate the interior cost from above, with small errors in areas. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal NNReal
namespace FourEqualAreas
open Repair Collar

variable {A : Cells}

theorem Repair.Tiling.test_bound (ha : Tiling A) (X : Fin 4 → FullTest) :
    (∑ i, ENNReal.ofReal (∫ z in A i, divergence (X i).val z)) ≤ 4 + relativeSum A := by
  choose C hc h using fun i => flux_estimate (ha.contained i) (X i)
  let K := ∑ i, C i
  have hk : 0 ≤ K := Finset.sum_nonneg fun i _ => hc i
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  have he : 0 < (ε:ℝ) := by exact_mod_cast hε
  let D : Collar := ⟨min (1/8) (ε/(K+1)),lt_min (by norm_num) (by positivity),
    lt_of_le_of_lt (min_le_left _ _) (by norm_num)⟩
  have hd : K*D.d ≤ ε := by
    have ht := (le_div_iff₀ (by positivity : 0 < K+1)).mp
      (show D.d ≤ ε/(K+1) from min_le_right _ _)
    nlinarith only [ht,D.pos]
  let b i := ∫ z in A i, D.cost z
  have hb (i) : 0 ≤ b i := integral_nonneg D.cost_nonneg
  have hs : ∑ i, b i = 4 := (ha.integral_sum D.continuous_cost).trans D.cost_integral
  have hu (i) : ENNReal.ofReal (∫ z in A i, divergence (X i).val z) ≤
      relative (A i) + ENNReal.ofReal (b i) + ENNReal.ofReal (C i*D.d) := by
    refine (ENNReal.ofReal_le_ofReal (h i D)).trans (ENNReal.ofReal_add_le.trans
      (add_le_add (ENNReal.ofReal_add_le.trans (add_le_add ?_ le_rfl)) le_rfl))
    exact le_iSup (fun Y : InteriorTest => ENNReal.ofReal (∫ z in A i, divergence Y.val z))
      (D.restrictField (X i))
  refine (Finset.sum_le_sum (fun i _ => hu i)).trans ?_
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,
    ← ENNReal.ofReal_sum_of_nonneg (fun i _ => hb i),
    ← ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (hc i) D.pos.le),
    ← Finset.sum_mul,hs,ENNReal.ofReal_ofNat,add_comm _ 4]
  exact add_le_add le_rfl ((ENNReal.ofReal_le_ofReal hd).trans_eq ENNReal.ofReal_coe_nnreal)

theorem Repair.Tiling.total_le (ha : Tiling A) : total A ≤ 4 + relativeSum A := by
  letI : Nonempty FullTest := ⟨⟨zeroTest.val,zeroTest.property.1⟩⟩
  rw [total,Fin.sum_univ_four]
  simp only [perimeter,ENNReal.iSup_add,ENNReal.add_iSup]
  refine iSup_le fun x₃ => iSup_le fun x₂ => iSup_le fun x₁ => iSup_le fun x₀ => ?_
  have h := ha.test_bound ![x₀,x₁,x₂,x₃]
  rw [Fin.sum_univ_four] at h
  exact h

/-- No regularity, finiteness, or trace assumption on the competitors. -/
theorem Admissible.total_eq (ha : Admissible A) : total A = 4 + relativeSum A :=
  le_antisymm ha.tiling.total_le (outer_boundary ha)

/-- It suffices to approximate only the sum of the interior costs. -/
def InteriorApproximation : Prop :=
  ∀ A : Cells, Admissible A → relativeSum A ≠ ∞ → ∀ ε : ℝ, 0 < ε →
    ∃ P : Cells, Tiling P ∧ polygonal P ∧ (∀ i, |volume.real (P i) - 1/4| ≤ ε) ∧
      relativeSum P ≤ relativeSum A + ENNReal.ofReal ε

theorem InteriorApproximation.approximation (h : InteriorApproximation) :
    PolygonalApproximation := by
  intro A ha hf ε he
  have hr : relativeSum A ≠ ∞ := fun ht => hf (by rw [ha.total_eq,ht,add_top])
  obtain ⟨P,ht,hp,hv,hc⟩ := h A ha hr ε he
  refine ⟨P,ht,hp,hv,ht.total_le.trans ?_⟩
  rw [ha.total_eq,add_assoc]
  exact add_le_add le_rfl hc

theorem conjecture_of_interior_approximation (h : InteriorApproximation) : Conjecture :=
  conjecture_of_approximation h.approximation

end FourEqualAreas
