import FourEqualAreas.BoundaryWindow

/-! Multiplying a test field by the window gives an interior field.
Pointwise the new divergence loses at most the cutoff cost in addition
to the discarded fraction of the old divergence. -/
noncomputable section
open Real Set MeasureTheory
namespace FourEqualAreas.Collar
variable (D : Collar)

def weight (z : Plane) := D.window (z 0) * D.window (z 1)

theorem weight_range (z : Plane) : D.weight z ∈ Icc (0:ℝ) 1 :=
  ⟨mul_nonneg (D.window_range _).1 (D.window_range _).1,
    mul_le_one₀ (D.window_range _).2 (D.window_range _).1 (D.window_range _).2⟩

theorem weight_smooth : ContDiff ℝ 1 D.weight := by
  have h (i : Fin 2) : ContDiff ℝ 1 (fun z : Plane => z i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  exact (D.window_smooth.comp (h 0)).mul (D.window_smooth.comp (h 1))

theorem deep_interior {z : Plane} (h : 0 < depth z) : z ∈ interior square := by
  have hs : {z : Plane | 0 < depth z} ⊆ square := by
    intro w hw
    obtain ⟨h₀,h₁⟩ := lt_min_iff.mp (show 0 < depth w from hw)
    rw [lt_min_iff,sub_pos] at h₀ h₁
    exact (square_iff _).mpr ⟨⟨h₀.1.le,h₀.2.le⟩,h₁.1.le,h₁.2.le⟩
  exact interior_maximal hs (isOpen_lt continuous_const depth_continuous) h

theorem weight_support : tsupport D.weight ⊆ interior square := by
  have hs : Function.support D.weight ⊆ {z | D.d ≤ depth z} := by
    have hw (x : ℝ) (h : D.window x ≠ 0) : D.d ≤ min x (1-x) := by
      rw [window,mul_ne_zero_iff] at h
      exact le_min (le_of_not_gt fun g => h.1 (D.rise_low g.le))
        (le_of_not_gt fun g => h.2 (D.rise_low g.le))
    intro z hz
    have h := mul_ne_zero_iff.mp (show D.window (z 0)*D.window (z 1) ≠ 0 from hz)
    exact le_min (hw _ h.1) (hw _ h.2)
  have ht := closure_minimal hs (isClosed_le continuous_const depth_continuous)
  exact fun _ hz => deep_interior (D.pos.trans_le (ht hz))

abbrev FullTest := {X : Plane → Plane // TestField X}

def restrictField (X : FullTest) : InteriorTest :=
  ⟨fun z => D.weight z • X.val z,
    ⟨D.weight_smooth.smul X.property.1,X.property.2.1.smul_left (f := D.weight),fun z => by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (D.weight_range z).1]
      exact mul_le_one₀ (D.weight_range z).2 (norm_nonneg _) (X.property.2.2 z)⟩,
    (tsupport_smul_subset_left D.weight X.val).trans D.weight_support⟩

private theorem error {x y a : ℝ} (ha : |a| ≤ 1) :
    -(deriv D.window x * D.window y * a) ≤ D.variation x := by
  refine (neg_le_abs _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (D.window_range y).1]
  exact (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (D.window_range _).1) ha).trans
    ((mul_le_of_le_one_right (abs_nonneg _) (D.window_range _).2).trans (D.window_deriv x))

theorem div_loss (X : FullTest) (z : Plane) :
    D.weight z * divergence X.val z ≤
      divergence (D.restrictField X).val z + D.cost z := by
  let F := FluxField.ofTest X.val X.property
  let G := FluxField.ofTest (D.restrictField X).val (D.restrictField X).property.1
  have h (t : ℝ) := (D.window_smooth.differentiable le_rfl t).hasDerivAt
  have hx (x y : ℝ) :
      G.dx (pt x y) = deriv D.window x * D.window y * F.u (pt x y) +
        D.weight (pt x y)*F.dx (pt x y) :=
    (G.du x y).unique (((h x).mul_const (D.window y)).fun_mul (F.du x y))
  have hy (x y : ℝ) :
      G.dy (pt x y) = D.window x * deriv D.window y * F.w (pt x y) +
        D.weight (pt x y)*F.dy (pt x y) :=
    (G.dw x y).unique (((h y).const_mul (D.window x)).fun_mul (F.dw x y))
  have he : pt (z 0) (z 1) = z := coords.symm_apply_apply z
  have hx' := hx (z 0) (z 1)
  have hy' := hy (z 0) (z 1)
  rw [he] at hx' hy'
  have hu : |F.u z| ≤ 1 := by
    rw [abs_le]
    constructor <;> nlinarith only [F.unit z,sq_nonneg (F.w z)]
  have hw : |F.w z| ≤ 1 := by
    rw [abs_le]
    constructor <;> nlinarith only [F.unit z,sq_nonneg (F.u z)]
  simp only [divergence,Fin.sum_univ_two]
  change D.weight z * (F.dx z + F.dy z) ≤ G.dx z + G.dy z + D.cost z
  rw [hx',hy',cost]
  linarith only [D.error (x := z 0) (y := z 1) hu,D.error (x := z 1) (y := z 0) hw]

end FourEqualAreas.Collar
