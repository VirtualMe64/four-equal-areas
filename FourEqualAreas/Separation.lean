import FourEqualAreas.OppositeContacts

/-! Four boundary sites in cyclic order, represented at the four corners
of a square. A label at the first and third sites separates the graph of
the other labels when the second and fourth sites use different labels
from the first. Constructing this representation is a separate step. -/

noncomputable section
open Set

namespace FourEqualAreas.Lower

/-- For a repeated boundary label, use a square chart with two points of
that cell at opposite corners. The two intervening sites avoid this cell. -/
structure Alternating (N : Network) (i : Idx) extends ContactMap N where
  j : Idx
  k : Idx
  left : j ≠ i
  right : k ≠ i
  first : pt 0 0 ∈ carrier tags {i}
  third : pt 1 1 ∈ carrier tags {i}
  second : pt 1 0 ∈ carrier tags {j}
  fourth : pt 0 1 ∈ carrier tags {k}

namespace Alternating

variable {N : Network} {i : Idx}

def avoids (T : Alternating N i) := carrier T.tags {i}ᶜ

def reachable (T : Alternating N i) (a : Idx) : Prop :=
  ∃ z ∈ carrier T.tags {a}, JoinedIn T.avoids (pt 1 0) z

theorem mono (T : Alternating N i) {a : Idx} (h : a ≠ i) :
    carrier T.tags {a} ⊆ T.avoids :=
  carrier_mono (singleton_subset_iff.mpr h)

theorem start (T : Alternating N i) : T.reachable T.j :=
  ⟨_,T.second,JoinedIn.refl (T.mono T.left T.second)⟩

theorem blocked (T : Alternating N i) : ¬ T.reachable T.k := by
  rintro ⟨w,hw,hp⟩
  have hq := ((T.connected T.k).joinedIn w hw _ T.fourth).mono (T.mono T.right)
  have he := (T.connected i).joinedIn _ T.first _ T.third
  obtain ⟨z,hz,hz'⟩ := joined_cross (fun _ h => h.1) (fun _ h => h.1) he (hp.trans hq)
  obtain ⟨j,hj⟩ := hz.2.1
  exact hz'.2.2 hj (hz.2.2 hj)

theorem next (T : Alternating N i) {a b : Idx} (ha : a ≠ i) (hb : b ≠ i)
    (hr : T.reachable a) (hc : 0 < N.link a b) : T.reachable b := by
  obtain ⟨x,hx,hp⟩ := hr
  obtain ⟨y,hy,_⟩ := T.connected b
  have he := T.toContactMap.along hc hx hy
  have hs : ({a,b} : Set Idx) ⊆ {i}ᶜ := by
    simp [ha.symm,hb.symm]
  exact ⟨y,hy,hp.trans (he.mono (carrier_mono hs))⟩

theorem separates (T : Alternating N i) : N.separates i := by
  classical
  let U := Finset.univ.erase i
  let S := U.filter T.reachable
  have hs : S ⊆ U := Finset.filter_subset _ _
  have hj : T.j ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_erase_of_ne_of_mem T.left (Finset.mem_univ _),T.start⟩
  have hk : T.k ∈ U \ S := Finset.mem_sdiff.mpr
    ⟨Finset.mem_erase_of_ne_of_mem T.right (Finset.mem_univ _),
      fun h => T.blocked (Finset.mem_filter.mp h).2⟩
  refine ⟨S,U \ S,⟨_,hj⟩,⟨_,hk⟩,Finset.disjoint_sdiff,Finset.union_sdiff_of_subset hs,?_⟩
  intro a ha b hb
  obtain ⟨ha₀,har⟩ := Finset.mem_filter.mp ha
  obtain ⟨hb₀,hbr⟩ := Finset.mem_sdiff.mp hb
  by_contra hne
  have hc := lt_of_le_of_ne (N.nonneg _ _) (Ne.symm hne)
  exact hbr (Finset.mem_filter.mpr ⟨hb₀,
    T.next (Finset.mem_erase.mp ha₀).1 (Finset.mem_erase.mp hb₀).1 har hc⟩)

end Alternating
end FourEqualAreas.Lower
