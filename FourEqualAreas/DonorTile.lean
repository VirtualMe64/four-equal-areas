import FourEqualAreas.Refill

/-! A cell with more than a quarter of the square has density over
a quarter in some tile of any prescribed integral grid. -/
noncomputable section
open Set MeasureTheory
namespace FourEqualAreas.Repair

structure Grid where
  n : ℕ
  s : ℝ
  pos : 0 < s
  unit : (n : ℝ)*s = 1

namespace Grid
variable (G : Grid)

theorem exists_small {δ : ℝ} (h : 0 < δ) : ∃ G : Grid, G.s ≤ δ := by
  obtain ⟨n,hn⟩ := exists_nat_gt (1/δ)
  have hn' := (div_pos one_pos h).trans hn
  refine ⟨⟨n,1/n,by positivity,by field_simp⟩,?_⟩
  change 1/(n:ℝ) ≤ δ
  rw [div_le_iff₀ hn',mul_comm]
  exact (div_lt_iff₀ h).mp hn |>.le

def start (i : Fin G.n) := (i.val:ℝ)*G.s

theorem start_nonneg (i : Fin G.n) : 0 ≤ G.start i :=
  mul_nonneg (Nat.cast_nonneg _) G.pos.le

theorem stop_le (i : Fin G.n) : G.start i + G.s ≤ 1 := by
  have h : (i.val:ℝ)+1 ≤ G.n := by exact_mod_cast i.isLt
  simpa only [start,add_mul,one_mul,G.unit] using mul_le_mul_of_nonneg_right h G.pos.le

def tile (p : Fin G.n × Fin G.n) : Tile where
  x := G.start p.1
  y := G.start p.2
  s := G.s
  pos := G.pos
  x₀ := G.start_nonneg _
  y₀ := G.start_nonneg _
  x₁ := G.stop_le _
  y₁ := G.stop_le _

theorem interval {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    ∃ i, x ∈ Icc (G.start i) (G.start i + G.s) := by
  rcases hx.2.eq_or_lt with h|h
  · have hn : 0 < G.n := by
      by_contra! ht
      have hu := G.unit
      simp [Nat.eq_zero_of_le_zero ht] at hu
    let i : Fin G.n := ⟨G.n - 1,by omega⟩
    have e : (i.val:ℝ)+1 = G.n := by exact_mod_cast Nat.sub_add_cancel hn
    have he : G.start i + G.s = x := by
      unfold start
      rw [← add_one_mul,e,G.unit,h]
    exact ⟨i,by rw [← he]; exact right_mem_Icc.mpr (le_add_of_nonneg_right G.pos.le)⟩
  · have hn := div_nonneg hx.1 G.pos.le
    have hlt : ⌊x/G.s⌋₊ < G.n := by
      rw [Nat.floor_lt hn,div_lt_iff₀ G.pos,G.unit]
      exact h
    refine ⟨⟨_,hlt⟩,(le_div_iff₀ G.pos).mp (Nat.floor_le hn),?_⟩
    simpa only [start,add_mul,one_mul] using
      ((div_lt_iff₀ G.pos).mp (Nat.lt_floor_add_one (x/G.s))).le

theorem cover : square ⊆ ⋃ p, (G.tile p).region := by
  intro z hz
  obtain ⟨i,hi⟩ := G.interval (hz 0)
  obtain ⟨j,hj⟩ := G.interval (hz 1)
  exact mem_iUnion.mpr ⟨(i,j),hi,hj⟩

theorem donor {E : Set Plane} (hs : E ⊆ square) (h : 1/4 < volume.real E) :
    ∃ B : Tile, B.s = G.s ∧ G.s^2/4 < volume.real (E ∩ B.region) := by
  by_contra! hn
  have he : E = ⋃ p, E ∩ (G.tile p).region := by
    rw [← inter_iUnion,inter_eq_self_of_subset_left (hs.trans G.cover)]
  have hu := measureReal_iUnion_fintype_le (μ := volume) (fun p => E ∩ (G.tile p).region)
  rw [← he] at hu
  have ht := hu.trans (Finset.sum_le_sum (fun p _ => hn (G.tile p) rfl))
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_mul] at ht
  apply h.not_ge
  refine ht.trans_eq ?_
  calc
    _ = ((G.n : ℝ)*G.s)^2/4 := by ring
    _ = 1/4 := by rw [G.unit]; norm_num

end Grid
end FourEqualAreas.Repair
