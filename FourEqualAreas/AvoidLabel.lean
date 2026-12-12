import FourEqualAreas.GapBound

/-! A nonseparating label can be avoided by a path between any two
other single-label sites. A path inside that label can reach a specified
closure point while avoiding the compact image of the first path. -/

noncomputable section
open Set Metric
namespace FourEqualAreas
open Lower

theorem Lower.ContactMap.join_away {N : Network} (T : ContactMap N)
    {k i j : Idx} (hn : ¬ N.separates k) (hi : i ≠ k) (hj : j ≠ k)
    {a b : Plane} (ha : a ∈ carrier T.tags {i}) (hb : b ∈ carrier T.tags {j}) :
    JoinedIn (carrier T.tags {k}ᶜ) a b := by
  classical
  let R (l : Idx) := ∃ z ∈ carrier T.tags {l}, JoinedIn (carrier T.tags {k}ᶜ) a z
  have sub (l : Idx) (h : l ≠ k) : carrier T.tags {l} ⊆ carrier T.tags {k}ᶜ :=
    carrier_mono (singleton_subset_iff.mpr h)
  have hr : R i := ⟨a,ha,JoinedIn.refl (sub i hi ha)⟩
  by_contra h
  have hj' : ¬ R j := by
    rintro ⟨z,hz,hp⟩
    exact h (hp.trans (((T.connected j).joinedIn z hz b hb).mono (sub j hj)))
  let U := Finset.univ.erase k
  let S := U.filter R
  have hs : S ⊆ U := Finset.filter_subset _ _
  have h₁ : i ∈ S := Finset.mem_filter.mpr ⟨by simp [U,hi],hr⟩
  have h₂ : j ∈ U \ S :=
    Finset.mem_sdiff.mpr ⟨by simp [U,hj],fun h' => hj' (Finset.mem_filter.mp h').2⟩
  apply hn
  refine ⟨S,U \ S,⟨i,h₁⟩,⟨j,h₂⟩,Finset.disjoint_sdiff,Finset.union_sdiff_of_subset hs,?_⟩
  intro l hl m hm
  obtain ⟨hl',x,hx,hp⟩ := Finset.mem_filter.mp hl
  obtain ⟨hm',hm''⟩ := Finset.mem_sdiff.mp hm
  by_contra he
  obtain ⟨y,hy,_⟩ := T.connected m
  have he' := T.along (lt_of_le_of_ne (N.nonneg l m) (Ne.symm he)) hx hy
  have ht : ({l,m} : Set Idx) ⊆ {k}ᶜ := by
    have hlk := (Finset.mem_erase.mp hl').1
    have hmk := (Finset.mem_erase.mp hm').1
    simp [hlk.symm,hmk.symm]
  exact hm'' (Finset.mem_filter.mpr ⟨hm',y,hy,hp.trans (he'.mono (carrier_mono ht))⟩)

namespace EdgeMesh.Pairing
variable {A : Cells} {D : ∀ i, Division (A i)} {M : EdgeMesh D} (P : M.Pairing)

theorem approach (ha : Admissible A) {k : Idx} {x : Plane} (hx : x ∈ square)
    (hk : k ∈ P.tags x) {V : Set Plane} (hv : IsOpen V)
    (hs : ∀ z ∈ square, k ∈ P.tags z → z ∈ V) :
    ∃ y ∈ carrier P.tags {k}, JoinedIn (square ∩ V) x y := by
  obtain ⟨r,hr,hu⟩ := Metric.isOpen_iff.mp hv x (hs x hx hk)
  obtain ⟨c,hc,he⟩ := hk
  obtain ⟨y,hy,hc'⟩ := mem_closure_iff.mp (show x ∈ closure (piece c) from hc)
    _ isOpen_ball (mem_ball_self hr)
  have hx' : x ∈ square ∩ ball x r := ⟨hx,mem_ball_self hr⟩
  have hy' : y ∈ square ∩ ball x r := ⟨interior_subset (piece_inside c hc'),hy⟩
  have h := (convex_square.inter (convex_ball x r)).isPathConnected ⟨x,hx'⟩
  exact ⟨y,P.piece_carrier ha (S := {k}) he hc',
    (h.joinedIn x hx' y hy').mono (inter_subset_inter_right _ hu)⟩

theorem disjoint_paths (ha : Admissible A) {k i j : Idx}
    (hn : ¬ P.network.separates k) (hi : i ≠ k) (hj : j ≠ k)
    {a b x y : Plane} (ha' : a ∈ carrier P.tags {i}) (hb : b ∈ carrier P.tags {j})
    (hx : x ∈ square) (hy : y ∈ square) (hxk : k ∈ P.tags x) (hyk : k ∈ P.tags y) :
    ∃ U V : Set Plane, U ⊆ square ∧ V ⊆ square ∧ Disjoint U V ∧
      JoinedIn U a b ∧ JoinedIn V x y := by
  obtain ⟨p,hp⟩ := (P.contactMap ha).join_away hn hi hj ha' hb
  let U := range p
  have hu : U ⊆ carrier P.tags {k}ᶜ := by
    rintro _ ⟨t,rfl⟩
    exact hp t
  have ho : IsOpen Uᶜ := (isCompact_range p.continuous).isClosed.isOpen_compl
  have hs (z : Plane) (_ : z ∈ square) (hz : k ∈ P.tags z) : z ∈ Uᶜ :=
    fun h => (hu h).2.2 hz rfl
  obtain ⟨w,hw,hw'⟩ := P.approach ha hx hxk ho hs
  obtain ⟨v,hv,hv'⟩ := P.approach ha hy hyk ho hs
  have hsub : carrier P.tags {k} ⊆ square ∩ Uᶜ := by
    rintro z ⟨hz,⟨l,hl⟩,ht⟩
    exact ⟨hz,hs z hz (mem_singleton_iff.mp (ht hl) ▸ hl)⟩
  have hpath := ((P.connected ha k).joinedIn w hw v hv).mono hsub
  exact ⟨U,square ∩ Uᶜ,fun _ h => (hu h).1,inter_subset_left,
    disjoint_left.mpr (fun _ h h' => h'.2 h),⟨p,fun t => ⟨t,rfl⟩⟩,
    (hw'.trans hpath).trans hv'.symm⟩

end EdgeMesh.Pairing
end FourEqualAreas
