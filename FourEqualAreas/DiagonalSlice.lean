import FourEqualAreas.ContactProjection

/-! Level sets of either diagonal coordinate inside the square. Each
nontrivial slice has endpoints on the two indicated pairs of sides. -/

noncomputable section
open Set Real
namespace FourEqualAreas.Diagonal

def flip (b : Bool) (t : ℝ) := if b then 1-t else t
def u (b : Bool) (z : Plane) := flip b (z 0)
def height (b : Bool) (z : Plane) := c * (u b z + z 1)
def level (b : Bool) (t : ℝ) := {z ∈ square | height b z = t}

theorem short (b : Bool) (x y : Plane) : dist (height b x) (height b y) ≤ dist x y := by
  rw [Real.dist_eq, PiLp.dist_eq_of_L2,Fin.sum_univ_two,Real.dist_eq,Real.dist_eq]
  apply Real.le_sqrt_of_sq_le
  have hh : c^2 = 1/2 := by
    rw [c,div_pow,Real.sq_sqrt (by norm_num)]
    norm_num
  rw [sq_abs,height,height,← mul_sub,mul_pow,hh,sq_abs,sq_abs]
  have hu : (u b x - u b y)^2 = (x 0-y 0)^2 := by
    cases b <;> simp [u,flip]
    ring
  nlinarith only [hu,sq_nonneg ((u b x - u b y) - (x 1 - y 1))]

theorem connected (b : Bool) (t : ℝ) : IsPreconnected (level b t) := by
  apply Convex.isPreconnected
  rintro x ⟨hx,he⟩ y ⟨hy,hf⟩ a d ha hd had
  refine ⟨convex_square hx hy ha hd had,?_⟩
  change height b (a • x + d • y) = t
  have hv : height b (a • x + d • y) = a * height b x + d * height b y := by
    cases b <;> simp [height,u,flip] <;> first | ring1 | linear_combination -c * had
  rw [hv,he,hf,← add_mul,had,one_mul]

theorem interior_of_strict {x : Plane} (b : Bool)
    (hu : u b x ∈ Ioo 0 1) (hv : x 1 ∈ Ioo 0 1) : x ∈ interior square := by
  have hx : x 0 ∈ Ioo 0 1 := by
    cases b
    · exact hu
    · change 1-x 0 ∈ Ioo 0 1 at hu
      constructor <;> linarith only [hu.1,hu.2]
  have hc (i : Fin 2) : Continuous (fun z : Plane => z i) :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) i
  have ho := ((isOpen_Ioo (a := (0:ℝ)) (b := 1)).preimage (hc 0)).inter
    ((isOpen_Ioo (a := (0:ℝ)) (b := 1)).preimage (hc 1))
  exact interior_maximal (fun z hz => (square_iff z).mpr
    ⟨Ioo_subset_Icc_self hz.1,Ioo_subset_Icc_self hz.2⟩) ho ⟨hx,hv⟩

theorem u_bound {x : Plane} (b : Bool) (hx : x ∈ square) : u b x ∈ Icc 0 1 := by
  cases b
  · exact hx 0
  · change 1-x 0 ∈ Icc 0 1
    constructor <;> linarith only [(hx 0).1,(hx 0).2]

theorem endpoints (b : Bool) {t : ℝ} (ht : 0 < t) (ht' : t < √2) :
    (∃ x ∈ level b t, x 1 = 0 ∨ u b x = 1) ∧
    (∃ y ∈ level b t, u b y = 0 ∨ y 1 = 1) := by
  let s := t / c
  have hc : 0 < c := by unfold c; positivity
  have hs : 0 < s := div_pos ht hc
  have hs' : s < 2 := (div_lt_iff₀ hc).mpr (by unfold c; linarith only [ht'])
  have he (a d : ℝ) (ha : a ∈ Icc 0 1) (hd : d ∈ Icc 0 1) (h : a+d=s) :
      ∃ x ∈ level b t, u b x = a ∧ x 1 = d := by
    have hu : u b (pt (flip b a) d) = a := by cases b <;> simp [u,flip]
    refine ⟨pt (flip b a) d,⟨(square_iff _).mpr ⟨?_,hd⟩,?_⟩,hu,rfl⟩
    · rw [pt_zero]
      cases b
      · exact ha
      · change 1-a ∈ Icc 0 1
        constructor <;> linarith only [ha.1,ha.2]
    · rw [height,hu,pt_one,h]
      exact mul_div_cancel₀ _ hc.ne'
  rcases le_total s 1 with h | h
  · obtain ⟨x,hx,_,hx'⟩ := he s 0 ⟨hs.le,h⟩ ⟨le_rfl,zero_le_one⟩ (add_zero _)
    obtain ⟨y,hy,hy',_⟩ := he 0 s ⟨le_rfl,zero_le_one⟩ ⟨hs.le,h⟩ (zero_add _)
    exact ⟨⟨x,hx,Or.inl hx'⟩,⟨y,hy,Or.inl hy'⟩⟩
  · have hsub : s-1 ∈ Icc 0 1 := ⟨sub_nonneg.mpr h,by linarith only [hs']⟩
    obtain ⟨x,hx,hx',_⟩ := he 1 (s-1) ⟨zero_le_one,le_rfl⟩ hsub (by ring)
    obtain ⟨y,hy,_,hy'⟩ := he (s-1) 1 hsub ⟨zero_le_one,le_rfl⟩ (by ring)
    exact ⟨⟨x,hx,Or.inr hx'⟩,⟨y,hy,Or.inr hy'⟩⟩

end FourEqualAreas.Diagonal
