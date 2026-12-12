import FourEqualAreas.TileRemoval

/-! Upper bounds for rectangles and for pasting a new piece into a tile. -/
noncomputable section
open Set MeasureTheory Real
open scoped ENNReal
namespace FourEqualAreas.Repair

private theorem interval_cost {a b : ℝ} (h : a ≤ b) (f g : ℝ → ℝ)
    (hf : ∀ x, |f x| ≤ 1) (hg : ∀ x, |g x| ≤ 1) :
    (∫ t in a..b, f t - g t) ≤ 2*(b-a) := by
  have he := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
    (f := fun x => f x - g x) (C := 2) (fun x _ => by
      rw [Real.norm_eq_abs]
      linarith only [abs_sub (f x) (g x),hf x,hg x])
  rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr h)] at he
  exact (le_abs_self _).trans he

theorem rect_perimeter {a b c d : ℝ} (hs : rect a b c d ⊆ square) (hab : a ≤ b) (hcd : c ≤ d) :
    perimeter (rect a b c d) ≤ ENNReal.ofReal (2*(b-a) + 2*(d-c)) := by
  apply iSup_le
  intro X
  apply ENNReal.ofReal_le_ofReal
  rw [← FluxField.flux_test X.val X.property]
  let F := FluxField.ofTest X.val X.property
  have hu (z : Plane) : |F.u z| ≤ 1 := by
    rw [abs_le]
    constructor <;> nlinarith only [F.unit z,sq_nonneg (F.w z)]
  have hw (z : Plane) : |F.w z| ≤ 1 := by
    rw [abs_le]
    constructor <;> nlinarith only [F.unit z,sq_nonneg (F.u z)]
  have hm := (rect_closed a b c d).measurableSet
  have hv := F.vertical hs hm (l := fun _ => c) (h := fun _ => d) hab
    (fun _ _ => Iff.rfl) (fun _ _ => hcd)
  have hh := F.horizontal hs hm (l := fun _ => a) (h := fun _ => b) hcd
    (fun _ _ => and_comm) (fun _ _ => hab)
  change F.flux _ ≤ _
  rw [F.flux_split hs,hv,hh,add_comm]
  exact add_le_add (interval_cost hab _ _ (fun _ => hw _) (fun _ => hw _))
    (interval_cost hcd _ _ (fun _ => hu _) (fun _ => hu _))

theorem perimeter_glue {S T : Set Plane} (hs : S ⊆ square) (ht : T ⊆ square)
    (hd : Disjoint S T) (hm : MeasurableSet T) :
    perimeter (S ∪ T) ≤ perimeter S + perimeter T := by
  let f (E : Set Plane) (X : {X : Plane → Plane // TestField X}) :=
    ENNReal.ofReal (∫ z in E, divergence X.val z)
  refine iSup_le fun X => ?_
  have hh := setIntegral_union hd hm (inside_integrable (continuous_div X.property) hs)
    (inside_integrable (continuous_div X.property) ht)
  rw [hh]
  exact ENNReal.ofReal_add_le.trans (add_le_add (le_iSup (f S) X) (le_iSup (f T) X))

theorem paste_cost : ∃ K : ℝ, 0 < K ∧ ∀ B : Tile, ∀ E ⊆ square, ∀ l r : ℝ,
    B.x ≤ l → l ≤ r → r ≤ B.x + B.s →
    perimeter ((E \ B.region) ∪ rect l r B.y (B.y+B.s)) ≤
      perimeter E + ENNReal.ofReal (K*B.s) := by
  obtain ⟨K,hk,h⟩ := Tile.removal
  refine ⟨K+4,by positivity,fun B E he l r hl hr hu => ?_⟩
  have hs : rect l r B.y (B.y+B.s) ⊆ B.region :=
    fun _ hz => ⟨⟨hl.trans hz.1.1,hz.1.2.trans hu⟩,hz.2⟩
  have hd : Disjoint (E \ B.region) (rect l r B.y (B.y+B.s)) :=
    disjoint_left.mpr fun _ hx hy => hx.2 (hs hy)
  refine (perimeter_glue (diff_subset.trans he) (hs.trans B.inside) hd
    (rect_closed _ _ _ _).measurableSet).trans ?_
  refine (add_le_add (h B E he) (rect_perimeter (hs.trans B.inside) hr
    (le_add_of_nonneg_right B.pos.le))).trans ?_
  rw [add_assoc]
  have hb := B.pos
  rw [← ENNReal.ofReal_add (mul_nonneg hk hb.le) (by linarith)]
  exact add_le_add le_rfl (ENNReal.ofReal_le_ofReal (by linarith))

end FourEqualAreas.Repair
