import FourEqualAreas.EdgeCost

/-! Straight boundary segments may meet at their endpoints. Trim them, use
compactness to separate the shortened segments, and then let the trim vanish. -/

noncomputable section
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal

namespace FourEqualAreas

/-- A straight segment with a choice of outward normal. -/
structure StraightEdge where
  R : Plane ≃ₗᵢ[ℝ] Plane
  offset : Plane
  len : ℝ
  length_pos : 0 < len

namespace StraightEdge

def point (L : StraightEdge) (p : ℝ × ℝ) : Plane :=
  L.R.symm (L.offset + pt p.1 p.2)

theorem continuous (L : StraightEdge) : Continuous L.point :=
  L.R.symm.continuous.comp (continuous_const.add (continuous_pt continuous_fst continuous_snd))

def segment (L : StraightEdge) : Set Plane :=
  L.point '' (Ioo 0 L.len ×ˢ {(0:ℝ)})

def trim (L : StraightEdge) (d : ℝ) : Set Plane :=
  L.point '' (Icc d (L.len-d) ×ˢ {(0:ℝ)})

theorem compact (L : StraightEdge) (d : ℝ) : IsCompact (L.trim d) :=
  (isCompact_Icc.prod isCompact_singleton).image L.continuous

theorem trim_subset (L : StraightEdge) {d : ℝ} (hd : 0 < d) : L.trim d ⊆ L.segment := by
  apply image_mono
  rintro p ⟨hx,hy⟩
  exact ⟨⟨hd.trans_le hx.1,hx.2.trans_lt (sub_lt_self _ hd)⟩,hy⟩

/-- At each point of the open segment, membership agrees locally with
membership in the open half-plane on the inward side. -/
def Bounds (L : StraightEdge) (E : Set Plane) : Prop :=
  L.segment ⊆ interior square ∩ interior {z | z ∈ E ↔ L.R z 1 < L.offset 1}

theorem box {L : StraightEdge} {E U : Set Plane} {d : ℝ}
    (hb : L.Bounds E) (hd : 0 < d) (hl : 4*d < L.len) (ho : IsOpen U) (hu : L.trim d ⊆ U) :
    ∃ B : EdgeBox, B.Fits E ∧ B.rect ⊆ U ∧ B.len = L.len-4*d := by
  let V := U ∩ (interior square ∩ interior {z : Plane | z ∈ E ↔ L.R z 1 < L.offset 1})
  have hv : IsOpen V := ho.inter (isOpen_interior.inter isOpen_interior)
  have hsub : Icc d (L.len-d) ×ˢ {(0:ℝ)} ⊆ L.point ⁻¹' V :=
    image_subset_iff.mp (show L.trim d ⊆ V from subset_inter hu
       ((L.trim_subset hd).trans hb))
  obtain ⟨s,t,_,ht,hs,ht₀,hst⟩ := generalized_tube_lemma isCompact_Icc isCompact_singleton
    (hv.preimage L.continuous) hsub
  obtain ⟨r,hr,hr'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (ht.mem_nhds (ht₀ (mem_singleton (0:ℝ))))
  let B : EdgeBox := ⟨L.R,L.offset + pt (2*d) 0,L.len-4*d,min r d,
    sub_pos.mpr hl,lt_min hr hd⟩
  have hx (z : Plane) : B.x z = L.R z 0 - (L.offset 0 + 2*d) := by simp [B, EdgeBox.x]
  have hy (z : Plane) : B.y z = L.R z 1 - L.offset 1 := by simp [B, EdgeBox.y]
  have hrect : B.rect ⊆ V := by
    intro z hz
    let p := (L.R z 0 - L.offset 0,L.R z 1 - L.offset 1)
    have he : L.point p = z := by
      apply L.R.injective
      rw [point, LinearIsometryEquiv.apply_symm_apply]
      ext i
      fin_cases i <;> simp [p]
    have hz' : p ∈ s ×ˢ t := by
      change B.x z ∈ Icc (-B.r) (B.len+B.r) ∧ B.y z ∈ Icc (-B.r) B.r at hz
      rw [hx, hy] at hz
      have hbr : B.r ≤ r := min_le_left _ _
      have hbd : B.r ≤ d := min_le_right _ _
      have hbl : B.len = L.len-4*d := rfl
      constructor
      · apply hs
        change L.R z 0 - L.offset 0 ∈ Icc d (L.len-d)
        constructor <;> linarith only [hz.1.1,hz.1.2,hbd,hbl]
      · apply hr'
        rw [mem_closedBall, Real.dist_eq, sub_zero, abs_le]
        exact ⟨(neg_le_neg hbr).trans hz.2.1,hz.2.2.trans hbr⟩
    exact he ▸ (show L.point p ∈ V from hst hz')
  refine ⟨B,⟨fun z hz => (hrect hz).2.1,?_⟩,fun z hz => (hrect hz).1,rfl⟩
  intro z hz
  rw [hy,sub_neg]
  have hm := interior_subset (hrect hz).2.2
  exact hm

theorem trim_bound {n : ℕ} {E : Set Plane} (he : E ⊆ square)
    (L : Fin n → StraightEdge) (hb : ∀ i, (L i).Bounds E)
    (hs : Pairwise (Function.onFun Disjoint (fun i => (L i).segment)))
    {d : ℝ} (hd : 0 < d) (hl : ∀ i, 4*d < (L i).len) :
    ENNReal.ofReal (∑ i, ((L i).len-4*d)) ≤ relative E := by
  let K (i : Fin n) := (L i).trim d
  have hp : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ i j, i ≠ j →
      Disjoint (thickening r (K i)) (thickening r (K j)) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases h : i = j
    · exact Eventually.of_forall fun _ hn => False.elim (hn h)
    have hK : Disjoint (K i) (K j) :=
      (hs h).mono ((L i).trim_subset hd) ((L j).trim_subset hd)
    obtain ⟨δ,hδ,hsep⟩ := hK.exists_thickenings ((L i).compact d) ((L j).compact d).isClosed
    exact ((eventually_lt_nhds hδ).filter_mono nhdsWithin_le_nhds).mono fun r hr _ =>
      hsep.mono (thickening_mono hr.le _) (thickening_mono hr.le _)
  obtain ⟨r,hr,hsep⟩ := (eventually_mem_nhdsWithin.and hp).exists
  choose B hf hrect hlen using fun i =>
    box (hb i) hd (hl i) isOpen_thickening (self_subset_thickening (show 0 < r from hr) (K i))
  have hdis : Pairwise (Function.onFun Disjoint (fun i => (B i).rect)) :=
    fun i j h => (hsep i j h).mono (hrect i) (hrect j)
  simpa only [hlen] using EdgeBox.sum_le_relative he B hf hdis

/-- Full length is recovered even when the closed edges share vertices. -/
theorem sum_le_relative {n : ℕ} {E : Set Plane} (he : E ⊆ square)
    (L : Fin n → StraightEdge) (hb : ∀ i, (L i).Bounds E)
    (hs : Pairwise (Function.onFun Disjoint (fun i => (L i).segment))) :
    ENNReal.ofReal (∑ i, (L i).len) ≤ relative E := by
  let f (d : ℝ) := ENNReal.ofReal (∑ i, ((L i).len-4*d))
  have hc : Continuous f := ENNReal.continuous_ofReal.comp
    (continuous_finset_sum _ (fun i _ => continuous_const.sub (continuous_const.mul continuous_id)))
  have h0 : f 0 = ENNReal.ofReal (∑ i, (L i).len) := by simp [f]
  rw [← h0]
  apply le_of_tendsto (hc.continuousWithinAt (s := Ioi 0) (x := 0))
  have hl : ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ i, 4*d < (L i).len := by
    apply eventually_all.mpr
    intro i
    have h : 0 < (L i).len/4 := div_pos (L i).length_pos (by norm_num)
    exact ((eventually_lt_nhds h).filter_mono nhdsWithin_le_nhds).mono fun _ hd => by
      linarith only [hd]
  exact (eventually_mem_nhdsWithin.and hl).mono fun _ h => trim_bound he L hb hs h.1 h.2

end StraightEdge

/-- The required length is covered by disjoint straight boundary segments.
No estimate of a perimeter or test field occurs in this definition. -/
def EdgeLength (E : Set Plane) (p : ℝ) : Prop :=
  ∃ (n : ℕ) (L : Fin n → StraightEdge), (∀ i, (L i).Bounds E) ∧
    Pairwise (Function.onFun Disjoint (fun i => (L i).segment)) ∧ p ≤ ∑ i, (L i).len

theorem EdgeLength.le_relative {E : Set Plane} {p : ℝ} (h : EdgeLength E p) (he : E ⊆ square) :
    ENNReal.ofReal p ≤ relative E := by
  obtain ⟨_,L,hb,hs,hp⟩ := h
  exact (ENNReal.ofReal_le_ofReal hp).trans (StraightEdge.sum_le_relative he L hb hs)

end FourEqualAreas
