import FourEqualAreas.BoundaryCases
import FourEqualAreas.Projection

/-! Finite lower-bound argument with explicit geometric hypotheses. In
particular, this file does not assert that the data exist for a partition. -/

noncomputable section
open Real Finset

namespace FourEqualAreas.Lower

/-- A reach and the sharp estimate for the interior cost of one corner. -/
structure CornerCost (a p : ℝ) where
  reach : ℝ
  nonneg : 0 ≤ reach
  sharp : 2 * √(v*a) ≤ p - reach

theorem CornerCost.floor {a p : ℝ} (W : CornerCost a p) (ha : 0 ≤ a) (hu : a ≤ 1/4)
    (hl : 0.342 ≤ √a) : √v ≤ p - W.reach + fee a / 2 := by
  have hq := W.sharp
  rw [Real.sqrt_mul v_pos.le] at hq
  have hs : √a ≤ 1/2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith only [hu]⟩
  have he := mul_le_mul_of_nonneg_right compensation.le (sub_nonneg.mpr hs)
  linarith only [he,hq,fee_floor ha hu hl]

/-- The two corner estimates and the remaining projected gap for
opposite cells with no shared edge. -/
structure Opposite (C : Idx → Color) (N : Network) where
  i : Idx
  j : Idx
  distinct : i ≠ j
  separate : N.link i j = 0
  left : CornerCost (C i).a (N.p i)
  right : CornerCost (C j).a (N.p j)
  gap_bound : 2 * (√2 - right.reach - left.reach) ≤ N.remaining i j

theorem Small.no_opposite {C : Idx → Color} {N : Network} (h : Small C N)
    (O : Opposite C N) : False := by
  have hl := O.left.floor (C O.i).a_nonneg (C O.i).a_le (h.big O.i).le
  have hr := O.right.floor (C O.j).a_nonneg (C O.j).a_le (h.big O.j).le
  have hb := h.cost
  unfold charge at hb
  rw [sum_add_distrib, N.accounting O.distinct O.separate] at hb
  have hf := sum_except_two (fun i => fee (C i).a) (fun i => fee_nonneg _) O.distinct
  unfold target at hb
  linarith only [hl, hr, hb, hf, O.gap_bound]

/-- The measurable and topological claims to establish for a finite
partition. B measures the doubled length of the original interior cuts. -/
structure FiniteData where
  B : ℝ
  C : Idx → Color
  D : Contacts
  N : Network
  component_iso : √π * (∑ i, (C i).weight) ≤ B
  minor_iso : √π * (∑ i, (C i).others) ≤ D.q + 2*D.b
  reassignment : (∑ i, N.p i) + 2*D.removed ≤ B
  cells : Merged C N
  boundary : BoundaryData C N
  opposite : (∀ i, ¬ N.separates i) → (∀ i, boundary.corners i = 1) →
    Nonempty (Opposite C N)

/-- The analytic estimates, counting and graph cases imply the target for
any data satisfying the listed geometric premises. -/
theorem finite_lower_bound (F : FiniteData) : target ≤ 4 + F.B := by
  by_contra! he
  have hb : F.B < target - 4 := by linarith only [he]
  have hc : large F.C := core_size F.C hb F.component_iso
  have hs : Small F.C F.N :=
    ⟨hc, F.cells.single_floor hc, fun _ _ hn => F.cells.pair_floor hc hn,
      (charge_le F.C F.D F.N.p F.minor_iso F.reassignment).trans_lt hb⟩
  obtain ⟨O⟩ := F.opposite hs.no_separator (hs.one_corner F.boundary)
  exact hs.no_opposite O

end FourEqualAreas.Lower
