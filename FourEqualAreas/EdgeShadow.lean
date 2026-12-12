import FourEqualAreas.Trapezoid

/-! Two projections of the same measured edge. The cost controls both the
area of its shadow and the variation of a weighted height coordinate. -/

noncomputable section
open Set MeasureTheory Real
open scoped ENNReal
namespace FourEqualAreas
open Corner

theorem read_volume {i j : Fin 2} (h : i ≠ j) (S : Set (ℝ × ℝ)) :
    volume ((fun z : Plane => (z i,z j)) ⁻¹' S) = volume S := by
  fin_cases i <;> fin_cases j
  · exact (h rfl).elim
  · exact coords_preserving.measure_preimage_emb coords.measurableEmbedding S
  · exact (coords_preserving.comp mirror_preserving).measure_preimage_emb
      (coords.measurableEmbedding.comp mirror.measurableEmbedding) S
  · exact (h rfl).elim

theorem G_mono : Monotone G := by
  intro x y h
  apply sub_nonneg.mp
  rw [G_diff]
  exact intervalIntegral.integral_nonneg h (fun _ _ => sqrt_nonneg _)

theorem G_cont : Continuous G :=
  intervalIntegral.continuous_primitive (fun _ _ => ordinate_continuous.intervalIntegrable _ _) 0

namespace StraightEdge
variable (L : StraightEdge)
def src := L.axis 0
def dst := L.axis L.len

theorem endpoints : L.src ∈ closure L.segment ∧ L.dst ∈ closure L.segment := by
  rw [L.segment_eq]
  have h := image_closure_subset_closure_image (s := Ioo (0:ℝ) L.len) L.axis_isometry.continuous
  rw [closure_Ioo L.length_pos.ne] at h
  exact ⟨h ⟨0,left_mem_Icc.mpr L.length_pos.le,rfl⟩,
    h ⟨L.len,right_mem_Icc.mpr L.length_pos.le,rfl⟩⟩

theorem param {x : Plane} (hx : x ∈ L.segment) :
    ∃ t ∈ Icc (0:ℝ) 1, ∀ i, x i = line (L.src i) (L.dst i) t := by
  rw [L.segment_eq] at hx
  obtain ⟨s,hs,rfl⟩ := hx
  let t := s / L.len
  have ht : t * L.len = s := div_mul_cancel₀ _ L.length_pos.ne'
  have he : L.axis s = L.src + t • (L.dst - L.src) := by
    apply L.R.injective
    simp only [src,dst,axis,point,map_add,map_smul,map_sub,LinearIsometryEquiv.apply_symm_apply]
    ext i
    fin_cases i <;> simp [ht]
  refine ⟨t,⟨div_nonneg hs.1.le L.length_pos.le,(div_le_one L.length_pos).mpr hs.2.le⟩,?_⟩
  intro i
  rw [he]
  simp [line]

def shadow (i j : Fin 2) (b : ℝ) : Set Plane :=
  (fun z : Plane => (z i,z j)) ⁻¹' shade b (L.src i) (L.dst i) (L.src j) (L.dst j)

theorem in_shadow {i j : Fin 2} {b : ℝ} {x y : Plane} (hy : y ∈ L.segment)
    (hx : x i = y i) (hb : x j ∈ uIcc b (y j)) : x ∈ L.shadow i j b := by
  obtain ⟨t,ht,he⟩ := L.param hy
  exact ⟨t,ht,hx.trans (he i),by rwa [← he j]⟩

def amount (i j : Fin 2) (b : ℝ) :=
  (|L.src j-b|+|L.dst j-b|)/2 * |L.dst i-L.src i|

theorem amount_nonneg (i j : Fin 2) (b : ℝ) : 0 ≤ L.amount i j b := by
  unfold amount
  positivity

theorem shadow_bound {i j : Fin 2} (h : i ≠ j) (b : ℝ) :
    volume (L.shadow i j b) ≤ ENNReal.ofReal (L.amount i j b) := by
  rw [shadow,read_volume h]
  exact shade_le _ _ _ _ _

theorem coord_length {i j : Fin 2} (h : i ≠ j) (b : ℝ) :
    Corner.length (L.src i,|L.src j-b|) (L.dst i,|L.dst j-b|) ≤ L.len := by
  have hd : dist L.dst L.src = L.len := by
    rw [dst,src,L.axis_isometry.dist_eq,Real.dist_eq,sub_zero,abs_of_pos L.length_pos]
  refine le_trans ?_ hd.le
  rw [PiLp.dist_eq_of_L2,Fin.sum_univ_two,Real.dist_eq,Real.dist_eq,sq_abs,sq_abs]
  apply Real.sqrt_le_sqrt
  have hh := pow_le_pow_left₀ (abs_nonneg _) (abs_abs_sub_abs_le_abs_sub (L.dst j-b) (L.src j-b)) 2
  rw [sub_sub_sub_cancel_right,sq_abs,sq_abs] at hh
  change (L.dst i - L.src i)^2 + (|L.dst j-b|-|L.src j-b|)^2 ≤ _
  fin_cases i <;> fin_cases j
  · exact (h rfl).elim
  · exact add_le_add le_rfl hh
  · rw [add_comm]
    exact add_le_add hh le_rfl
  · exact (h rfl).elim

def swing (j : Fin 2) (b k : ℝ) :=
  |G (k*|L.dst j-b|) - G (k*|L.src j-b|)|

theorem budget {i j : Fin 2} (h : i ≠ j) {b k : ℝ} (hk : 0 < k)
    (hs : k*|L.src j-b| ≤ radius) (hd : k*|L.dst j-b| ≤ radius) :
    L.swing j b k + k^2 * L.amount i j b ≤ radius*k*L.len := by
  have he := edge_abs (p := (L.src i,|L.src j-b|)) (q := (L.dst i,|L.dst j-b|))
    hk ⟨by dsimp; linarith [radius_pos,mul_nonneg hk.le (abs_nonneg (L.src j-b))],hs⟩
    ⟨by dsimp; linarith [radius_pos,mul_nonneg hk.le (abs_nonneg (L.dst j-b))],hd⟩
  have eq : |strip (L.src i,|L.src j-b|) (L.dst i,|L.dst j-b|)| = L.amount i j b := by
    simp only [strip,abs_mul,abs_div,abs_neg,abs_of_nonneg
      (add_nonneg (abs_nonneg (L.src j-b)) (abs_nonneg (L.dst j-b))),abs_of_pos (by norm_num : (0:ℝ) < 2),amount]
  rw [eq] at he
  exact he.trans (mul_le_mul_of_nonneg_left (L.coord_length h b) (mul_pos radius_pos hk).le)

end StraightEdge
end FourEqualAreas
