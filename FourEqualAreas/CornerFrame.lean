import FourEqualAreas.AppliedCuts

/-! Coordinates measured from any one of the four corners, and the linear
projections in those coordinates. -/
noncomputable section
open MeasureTheory Set Real Topology
namespace FourEqualAreas
open Diagonal Corner

structure Frame where
  h : Bool
  v : Bool

namespace Frame
variable (F : Frame)
def X (z : Plane) := Diagonal.flip F.h (z 0)
def Y (z : Plane) := Diagonal.flip F.v (z 1)
def place (x y : ℝ) := pt (Diagonal.flip F.h x) (Diagonal.flip F.v y)
def dot (a b : ℝ) (z : Plane) := a*F.X z + b*F.Y z

theorem flip_flip (b : Bool) (t : ℝ) : Diagonal.flip b (Diagonal.flip b t) = t := by
  cases b <;> simp [Diagonal.flip]

@[simp] theorem X_place (x y : ℝ) : F.X (F.place x y) = x := flip_flip _ _
@[simp] theorem Y_place (x y : ℝ) : F.Y (F.place x y) = y := flip_flip _ _

@[simp] theorem place_xy (z : Plane) : F.place (F.X z) (F.Y z) = z := by
  ext i
  fin_cases i <;> simp [place,X,Y,flip_flip]

theorem coordinates {x y : Plane} (hx : F.X x = F.X y) (hy : F.Y x = F.Y y) : x = y := by
  calc
    _ = F.place (F.X x) (F.Y x) := (F.place_xy x).symm
    _ = y := by rw [hx,hy,place_xy]

theorem X_cont : Continuous F.X := by unfold X Diagonal.flip; split <;> fun_prop
theorem Y_cont : Continuous F.Y := by unfold Y Diagonal.flip; split <;> fun_prop
theorem dot_cont (a b : ℝ) : Continuous (F.dot a b) :=
  (continuous_const.mul F.X_cont).add (continuous_const.mul F.Y_cont)

theorem flip_measure (b : Bool) : MeasurePreserving (Diagonal.flip b) volume volume := by
  cases b
  · exact MeasurePreserving.id volume
  · exact Measure.measurePreserving_sub_left volume 1

theorem measure : MeasurePreserving (fun z => (F.X z,F.Y z)) volume volume :=
  ((flip_measure F.h).prod (flip_measure F.v)).comp coords_preserving

theorem limits {z : Plane} (hz : z ∈ square) : F.X z ∈ Icc 0 1 ∧ F.Y z ∈ Icc 0 1 :=
  ⟨u_bound F.h hz,by
    have h := hz 1
    unfold Y Diagonal.flip
    split
    · exact ⟨sub_nonneg.mpr h.2,sub_le_self _ h.1⟩
    · exact h⟩

theorem strict {z : Plane} (hz : z ∈ interior square) :
    F.X z ∈ Ioo 0 1 ∧ F.Y z ∈ Ioo 0 1 := by
  have aux (i : Fin 2) (b : Bool) : Diagonal.flip b (z i) ∈ Ioo 0 1 := by
    have h := inside_coords hz i
    cases b
    · exact h
    · exact ⟨sub_pos.mpr h.2,sub_lt_self _ h.1⟩
  exact ⟨aux _ _,aux _ _⟩

theorem inside {z : Plane} (hx : F.X z ∈ Ioo 0 1) (hy : F.Y z ∈ Ioo 0 1) :
    z ∈ interior square := by
  apply interior_of_strict F.h hx
  unfold Y Diagonal.flip at hy
  split at hy
  · constructor <;> linarith [hy.1,hy.2]
  · exact hy

theorem move {U : Set Plane} {x : Plane} (hx : x ∈ interior U) (a b : ℝ) :
    ∃ t : ℝ, 0 < t ∧ F.place (F.X x + t*b) (F.Y x - t*a) ∈ U := by
  let g (t : ℝ) := F.place (F.X x + t*b) (F.Y x - t*a)
  have hc : Continuous g := by
    unfold g place
    apply continuous_pt <;> unfold Diagonal.flip <;> split <;> fun_prop
  have hg : g 0 = x := by simp [g]
  have hv : g ⁻¹' U ∈ 𝓝 (0:ℝ) :=
    hc.continuousAt (mem_interior_iff_mem_nhds.mp (hg.symm ▸ hx : g 0 ∈ interior U))
  obtain ⟨l,r,h,hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp hv
  obtain ⟨t,ht,ht'⟩ := exists_between h.2
  exact ⟨t,ht,hs ⟨h.1.trans ht,ht'⟩⟩

theorem dot_on {L : StraightEdge} {z : Plane} (hz : z ∈ L.segment) (a b : ℝ) :
    ∃ t ∈ Icc (0:ℝ) 1, F.dot a b z = line (F.dot a b L.src) (F.dot a b L.dst) t := by
  obtain ⟨t,ht,he⟩ := L.param hz
  have hu (i : Fin 2) (d : Bool) : Diagonal.flip d (z i) = line (Diagonal.flip d (L.src i)) (Diagonal.flip d (L.dst i)) t := by
    rw [he i]
    cases d <;> simp [Diagonal.flip,line]
    ring
  refine ⟨t,ht,?_⟩
  unfold dot X Y
  rw [hu 0,hu 1]
  unfold line
  ring

end Frame
end FourEqualAreas
