module

public import TopComb.PlanarSierksma.Region
import Mathlib.Tactic.LinearCombination

/-! # Edges of the depth region in arXiv:2604.18485

In a family of five-point hulls containing a common segment, assume the hulls
all extend to the same side of its line. Their interiors overlap on that side
near the midpoint. This proves the dimension assertion and bounds the number
of points outside a supporting line through two distinct vertices.
-/

@[expose] public section
noncomputable section
namespace TopComb.PlanarSierksma

open Finset Filter Topology

variable {ι : Type*} {p : ι → ℂ} {a b c : ℂ}

/-- General position for an indexed family in the plane. -/
def General (p : ι → ℂ) : Prop :=
  Function.Injective p ∧ ∀ ⦃i j k⦄, i ≠ j → i ≠ k → j ≠ k → area (p i) (p j) (p k) ≠ 0

theorem triangle_strict {K : Set ℂ} (hk : Convex ℝ K) (ha : a ∈ K) (hb : b ∈ K)
    (hc : c ∈ K) {z : ℂ} (h₁ : 0 < area a b z) (h₂ : 0 < area b c z)
    (h₃ : 0 < area c a z) : z ∈ interior K := by
  refine mem_interior_iff_mem_nhds.mpr ?_
  filter_upwards [(area_cont a b).continuousAt.eventually_const_lt h₁,
    (area_cont b c).continuousAt.eventually_const_lt h₂,
    (area_cont c a).continuousAt.eventually_const_lt h₃] with y hu hv hw
  exact triangle hk ha hb hc (by linarith [add_area a b c z]) hu.le hv.le hw.le

/-- Moving from the midpoint of a segment to a specified side. -/
private theorem overlap {F : Finset (Finset ι)}
    (ha : a ∈ ⋂ s ∈ F, keep p s) (hb : b ∈ ⋂ s ∈ F, keep p s) (h : a ≠ b)
    (hc : ∀ s ∈ F, ∃ i ∉ s, 0 < area a b (p i)) :
    ∃ z ∈ ⋂ s ∈ F, interior (keep p s), 0 < area a b z := by
  obtain ⟨y,hy⟩ := left_point h
  let m := a + (1/2:ℝ) • (b-a)
  let z (t : ℝ) := m + t • (y-m)
  have hz : Tendsto z (𝓝[>] 0) (𝓝 m) := by
    have hcont : Continuous z := by unfold z; fun_prop
    simpa [z] using ((hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))
  have hpos : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < area a b (z t) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    unfold z m
    rw [area_line,area_line]
    simpa using mul_pos (show 0 < t from ht) hy
  have hu : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ s ∈ F, z t ∈ interior (keep p s) := by
    apply (eventually_all_finset F).mpr
    intro s hs
    obtain ⟨i,hi,hc'⟩ := hc s hs
    have h₁ : 0 < area b (p i) m := by
      unfold m
      rw [area_line,rot a b,area_self]
      linarith
    have h₂ : 0 < area (p i) a m := by
      unfold m
      rw [area_line,area_self',rot b (p i) a,rot a b]
      linarith
    filter_upwards [hpos,((area_cont b (p i)).continuousAt.tendsto.comp hz).eventually_const_lt h₁,
      ((area_cont (p i) a).continuousAt.tendsto.comp hz).eventually_const_lt h₂] with t ht h₁' h₂'
    exact triangle_strict (convex_convexHull _ _) (Set.mem_iInter₂.mp ha s hs)
      (Set.mem_iInter₂.mp hb s hs) (kept hi) ht h₁' h₂'
  obtain ⟨t,ht,ht'⟩ := (hu.and hpos).exists
  exact ⟨_,Set.mem_iInter₂.mpr ht,ht'⟩

variable [Fintype ι] {F : Finset (Finset ι)}

/-- Lemma 1 of arXiv:2604.18485. The intersection of any family of
five-point hulls is full-dimensional if it contains a nontrivial segment. -/
theorem interiors (hn : Fintype.card ι = 7) (hg : General p) (hF : ∀ s ∈ F, #s = 2)
    (ha : a ∈ ⋂ s ∈ F, keep p s) (hb : b ∈ ⋂ s ∈ F, keep p s) (h : a ≠ b) :
    (⋂ s ∈ F, interior (keep p s)).Nonempty := by
  classical
  by_contra hno
  have h' {u v : ℂ} (hu : u ∈ ⋂ s ∈ F, keep p s) (hv : v ∈ ⋂ s ∈ F, keep p s)
      (huv : u ≠ v) : ∃ s ∈ F, ∀ i ∉ s, area u v (p i) ≤ 0 := by
    by_contra! hf
    obtain ⟨z,hz,_⟩ := overlap hu hv huv hf
    exact hno ⟨z,hz⟩
  obtain ⟨s,hs,hs'⟩ := h' ha hb h
  obtain ⟨t,ht,ht'⟩ := h' hb ha h.symm
  have hL (i : ι) (hi : i ∈ (s ∪ t)ᶜ) : area a b (p i) = 0 := by
    simp only [mem_compl,mem_union,not_or] at hi
    exact le_antisymm (hs' i hi.1) (by simpa [swap a b] using ht' i hi.2)
  have hl : 2 < #(s ∪ t)ᶜ := by
    rw [card_compl,hn]
    have := card_union_le s t
    rw [hF s hs,hF t ht] at this
    omega
  obtain ⟨i,j,k,hi,hj,hk,hij,hik,hjk⟩ := two_lt_card_iff.mp hl
  exact hg.2 hij hik hjk (line_through h (hL _ hi) (hL _ hj) (hL _ hk))

theorem support (ha : a ∈ core p) (hb : b ∈ core p) (h : a ≠ b)
    (hl : ∀ z ∈ core p, 0 ≤ area a b z) :
    ∃ s : Finset ι, #s = 2 ∧ ∀ i ∉ s, 0 ≤ area a b (p i) := by
  by_contra! hn
  obtain ⟨z,hz,hz'⟩ := overlap (F := univ.powersetCard 2) hb ha h.symm (by
    intro s hs
    obtain ⟨i,hi,hlt⟩ := hn s (mem_powersetCard.mp hs).2
    exact ⟨i,hi,by simpa [swap a b] using hlt⟩)
  have hmem : z ∈ core p :=
    Set.mem_iInter₂.mpr fun s hs => interior_subset (Set.mem_iInter₂.mp hz s hs)
  rw [swap a b] at hz'
  linarith [hl z hmem]

theorem compact_core (p : ι → ℂ) (hn : Fintype.card ι = 7) : IsCompact (core p) := by
  have hc (s : Finset ι) : IsCompact (keep p s) :=
    ((Set.toFinite _).image p).isCompact_convexHull ℝ
  obtain ⟨s,hs⟩ := exists_subset_card_eq (s := (univ : Finset ι)) (n := 2)
    (by simp [hn])
  exact (hc s).of_isClosed_subset
    (isClosed_iInter fun t => isClosed_iInter fun _ => (hc t).isClosed)
    (fun z hz => mem_core hz hs.2)

/-- A triangle forming the depth region has to contain an input point
(Case 1 of arXiv:2604.18485). -/
theorem triangle_point [DecidableEq ι] (hn : Fintype.card ι = 7)
    (ha : a ∈ core p) (hb : b ∈ core p) (hc : c ∈ core p) (h : 0 < area a b c)
    (ht : core p ⊆ convexHull ℝ {a,b,c}) : ∃ i, p i ∈ core p := by
  have hbc : 0 < area b c a := by rw [rot]; exact h
  have hca : 0 < area c a b := by rw [rot b c]; exact hbc
  have left {u v : ℂ} (h₁ : 0 ≤ area u v a) (h₂ : 0 ≤ area u v b)
      (h₃ : 0 ≤ area u v c) : ∀ z ∈ core p, 0 ≤ area u v z := by
    have hi : ({a,b,c} : Set ℂ) ⊆ {z | 0 ≤ area u v z} := by
      simp [Set.subset_def,h₁,h₂,h₃]
    exact fun _ hz => convexHull_min hi (convex_side u v) (ht hz)
  obtain ⟨s,hs,hs'⟩ := support ha hb (fun he => by rw [he,area_eq] at h; exact lt_irrefl _ h)
    (left (by simp) (by simp) h.le)
  obtain ⟨t,ht',ht''⟩ := support hb hc (fun he => by rw [he,area_eq] at hbc; exact lt_irrefl _ hbc)
    (left hbc.le (by simp) (by simp))
  obtain ⟨u,hu,hu'⟩ := support hc ha (fun he => by rw [he,area_eq] at hca; exact lt_irrefl _ hca)
    (left (by simp) hca.le (by simp))
  obtain ⟨i,hi⟩ := omitted hn (F := {s,t,u}) (by simp [hs,ht',hu])
    card_le_three
  exact ⟨i,triangle (convex_core _) ha hb hc h (hs' _ (hi _ (by simp)))
    (ht'' _ (hi _ (by simp))) (hu' _ (hi _ (by simp)))⟩

end TopComb.PlanarSierksma
