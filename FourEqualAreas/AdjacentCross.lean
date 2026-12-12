import FourEqualAreas.TwoCorners

/-! Opposite corners cannot be joined while avoiding a path joining the
two sides at the first corner. Put the original square in the upper-right
quarter of a larger square. Extend the paths to the larger corners. -/

noncomputable section
open Set
namespace FourEqualAreas

private def lowBox := {z : Plane | z 0 ≤ 1/2 ∧ z 1 ≤ 1/2}
private def highBox := {z : Plane | 1/2 ≤ z 0 ∧ 1/2 ≤ z 1}

private theorem extend_side {U : Set Plane} (h : U ⊆ lowBox ∪ highBox)
    {p x : Plane} (hp : p ∈ square) (hx : x ∈ square) (hn : x ∉ U)
    {i j : Fin 2} (hpi : p i = 1) (hpj : p j = 0) (hxi : 1/2 < x i) (hxj : x j = 1/2) :
    JoinedIn (square \ U) p x := by
  apply JoinedIn.of_segment_subset
  intro z hz
  refine ⟨convex_square.segment_subset hp hx hz,?_⟩
  obtain ⟨a,b,ha,hb,he,rfl⟩ := hz
  by_cases h₀ : a = 0
  · have h₁ : b = 1 := by linarith only [he,h₀]
    simpa only [h₀,h₁,zero_smul,one_smul,zero_add] using hn
  have hap := lt_of_le_of_ne ha (Ne.symm h₀)
  intro hu
  rcases h hu with hl | hh
  · have hi : (a • p + b • x) i ≤ 1/2 := by fin_cases i; exact hl.1; exact hl.2
    simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,hpi] at hi
    linarith only [hi,hap,he,mul_le_mul_of_nonneg_left hxi.le hb]
  · have hj : 1/2 ≤ (a • p + b • x) j := by fin_cases j; exact hh.1; exact hh.2
    simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,hpj,hxj] at hj
    linarith only [hj,hap,he]

private theorem quarter_cross {U V : Set Plane} {x y : Plane}
    (hu : U ⊆ square ∩ highBox) (hv : V ⊆ square ∩ highBox) (hd : Disjoint U V)
    (hp : JoinedIn U (pt (1/2) (1/2)) (pt 1 1)) (hq : JoinedIn V x y)
    (hx : x 1 = 1/2) (hy : y 0 = 1/2) : False := by
  let W := (square ∩ lowBox) ∪ U
  have hs : W ⊆ square := union_subset inter_subset_left (hu.trans inter_subset_left)
  have hw : W ⊆ lowBox ∪ highBox := union_subset_union inter_subset_right (hu.trans inter_subset_right)
  have center (z : Plane) (hz : z ∈ V) : z ≠ pt (1/2) (1/2) := by
    rintro rfl
    exact disjoint_left.mp hd hp.mem.1 hz
  have hsub : V ⊆ square \ W := by
    intro z hz
    refine ⟨(hv hz).1,?_⟩
    rintro (hl|hr)
    · apply center z hz
      ext i
      fin_cases i
      · exact le_antisymm hl.2.1 (hv hz).2.1
      · exact le_antisymm hl.2.2 (hv hz).2.2
    · exact disjoint_left.mp hd hr hz
  have he : JoinedIn W (pt 0 0) (pt (1/2) (1/2)) := by
    apply JoinedIn.of_segment_subset
    intro z hz
    left
    refine ⟨convex_square.segment_subset (corner_inside 0) (hu hp.mem.1).1 hz,?_⟩
    obtain ⟨a,b,ha,_,he,rfl⟩ := hz
    simp only [lowBox,mem_setOf_eq,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,pt_zero,pt_one]
    constructor <;> linarith only [ha,he]
  have hx' : 1/2 < x 0 := by
    refine lt_of_le_of_ne (hv hq.mem.1).2.1 ?_
    intro h
    apply center x hq.mem.1
    ext i
    fin_cases i; exact h.symm; exact hx
  have hy' : 1/2 < y 1 := by
    refine lt_of_le_of_ne (hv hq.mem.2).2.2 ?_
    intro h
    apply center y hq.mem.2
    ext i
    fin_cases i; exact hy; exact h.symm
  have h₁ := extend_side hw (p := pt 1 0) (i := 0) (j := 1) (corner_inside 1)
    (hsub hq.mem.1).1 (hsub hq.mem.1).2 rfl rfl hx' hx
  have h₂ := extend_side hw (p := pt 0 1) (i := 1) (j := 0) (corner_inside 3)
    (hsub hq.mem.2).1 (hsub hq.mem.2).2 rfl rfl hy' hy
  obtain ⟨z,hz,hz'⟩ := joined_cross hs (show square \ W ⊆ square from diff_subset)
    (he.trans (hp.mono subset_union_right)) ((h₁.trans (hq.mono hsub)).trans h₂.symm)
  exact hz'.2 hz

private def shrink (a z : Plane) := pt ((1+|z 0 - a 0|)/2) ((1+|z 1 - a 1|)/2)

theorem adjacent_cross {U V : Set Plane} {a b x y : Plane}
    (hu : U ⊆ square) (hv : V ⊆ square) (hd : Disjoint U V)
    (hp : JoinedIn U a b) (hq : JoinedIn V x y)
    (ha : ∀ i, a i = 0 ∧ b i = 1 ∨ a i = 1 ∧ b i = 0)
    (hx : x 1 = a 1) (hy : y 0 = a 0) : False := by
  have hc : Continuous (shrink a) := by
    unfold shrink
    apply continuous_pt <;> fun_prop
  have val (z : Plane) (i : Fin 2) : shrink a z i = (1+|z i-a i|)/2 := by
    fin_cases i <;> rfl
  have sub {S : Set Plane} (hs : S ⊆ square) : shrink a '' S ⊆ square ∩ highBox := by
    rintro _ ⟨z,hz,rfl⟩
    have hh (i : Fin 2) : 1/2 ≤ shrink a z i ∧ shrink a z i ≤ 1 := by
      rw [val]
      have h := hu hp.mem.1 i
      have g := hs hz i
      have ht : |z i-a i| ≤ 1 := abs_le.mpr (by constructor <;> linarith [h.1,h.2,g.1,g.2])
      constructor <;> linarith [abs_nonneg (z i-a i)]
    exact ⟨fun i => ⟨by linarith [(hh i).1],(hh i).2⟩,(hh 0).1,(hh 1).1⟩
  have dd : Disjoint (shrink a '' U) (shrink a '' V) := by
    rw [disjoint_left]
    rintro _ ⟨u,hu',rfl⟩ ⟨v,hv',he⟩
    have eq : v = u := by
      ext i
      have h := congrArg (fun w : Plane => w i) he
      change shrink a v i = shrink a u i at h
      rw [val,val] at h
      rcases ha i with h₀|h₁
      · rw [h₀.1,sub_zero,sub_zero,abs_of_nonneg (hv hv' i).1,abs_of_nonneg (hu hu' i).1] at h
        linarith
      · rw [h₁.1,abs_of_nonpos (sub_nonpos.mpr (hv hv' i).2),
          abs_of_nonpos (sub_nonpos.mpr (hu hu' i).2)] at h
        linarith
    exact disjoint_left.mp hd hu' (eq ▸ hv')
  have h₀ : shrink a a = pt (1/2) (1/2) := by simp [shrink]
  have h₁ : shrink a b = pt 1 1 := by
    ext i
    have e : pt 1 1 i = 1 := by fin_cases i <;> rfl
    rw [val,e]
    rcases ha i with ⟨h,g⟩|⟨h,g⟩ <;> norm_num [h,g]
  have hp' := hp.map hc
  rw [h₀,h₁] at hp'
  exact quarter_cross (sub hu) (sub hv) dd hp' (hq.map hc)
    (by simp [shrink,hx]) (by simp [shrink,hy])

end FourEqualAreas
