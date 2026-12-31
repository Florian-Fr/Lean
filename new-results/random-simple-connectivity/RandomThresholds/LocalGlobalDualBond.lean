import RandomThresholds.LocalGlobalIncidence

/-! The incidence part of planar circuit/dual-bond correspondence.
For a closed triangular incidence system, if both sides of a partition
are dual-connected, no nonempty proper subset of its boundary can itself
be a face-subset boundary. On the sphere, one further uses mod-two first
homology vanishing to identify such a boundary as a single graph cycle.
This file proves the actual dual-bond argument independently of that
geometric/homological step. -/

namespace RandomThresholds.LocalGlobal

open Finset

variable {F E : Type*} [DecidableEq F] [DecidableEq E]

namespace TriangleIncidence

variable (D : TriangleIncidence F E)

def Adj (S : Finset F) (f g : F) : Prop :=
  f ∈ S ∧ g ∈ S ∧ ∃ e ∈ D.edges, e ∈ D.sides f ∧ e ∈ D.sides g

/-- Usual dual connectivity, including the trivial empty case. -/
def DualConnected (S : Finset F) : Prop :=
  ∀ f ∈ S, ∀ g ∈ S, Relation.ReflTransGen (D.Adj S) f g

theorem degree_two_of_two_faces {S : Finset F} (hS : S ⊆ D.faces)
    {e : E} (he : e ∈ D.edges) {f g : F} (hf : f ∈ S) (hg : g ∈ S)
    (hfE : e ∈ D.sides f) (hgE : e ∈ D.sides g) (hfg : f ≠ g) : D.degree S e = 2 := by
  have hp : ({f,g} : Finset F) ⊆ S.filter (fun z => e ∈ D.sides z) := by
    rw [insert_subset_iff, singleton_subset_iff]
    exact ⟨mem_filter.mpr ⟨hf,hfE⟩, mem_filter.mpr ⟨hg,hgE⟩⟩
  have hle := card_le_card hp
  rw [card_pair hfg] at hle
  exact le_antisymm (D.degree_le_two_of_subset hS he) hle

theorem degree_one_of_split_pair {T : Finset F} (hT : T ⊆ D.faces)
    {e : E} (he : e ∈ D.edges) {f g : F} (hf : f ∈ T) (hg : g ∈ D.faces)
    (hfE : e ∈ D.sides f) (hgE : e ∈ D.sides g) (hgT : g ∉ T) : D.degree T e = 1 := by
  have hpos : 0 < D.degree T e := card_pos.mpr ⟨f,mem_filter.mpr ⟨hf,hfE⟩⟩
  have hs : T ∪ {g} ⊆ D.faces := union_subset hT (singleton_subset_iff.mpr hg)
  have hdis : Disjoint T ({g} : Finset F) := disjoint_singleton_right.mpr hgT
  have hle := D.degree_le_two_of_subset hs he
  rw [D.degree_union hdis] at hle
  have hone : D.degree {g} e = 1 := by simp [degree, filter_singleton, hgE]
  omega

/-- Closed systems have the same boundary along either side of a face
partition. -/
theorem boundary_complement (hclosed : ∀ e ∈ D.edges, D.degree D.faces e = 2)
    {S : Finset F} (hS : S ⊆ D.faces) :
    D.boundary (D.faces \ S) = D.boundary S := by
  ext e
  simp only [boundary, mem_filter]
  constructor <;> rintro ⟨he,h⟩ <;> refine ⟨he, ?_⟩
  all_goals
    have hsum := D.degree_union (S := S) (T := D.faces \ S) disjoint_sdiff
      e
    rw [union_sdiff_of_subset hS, hclosed e he] at hsum
    omega

theorem same_mem_across_uncut {S T : Finset F} (hS : S ⊆ D.faces) (hT : T ⊆ D.faces)
    (hboundary : D.boundary T ⊆ D.boundary S) {f g : F} (hfg : D.Adj S f g) :
    f ∈ T ↔ g ∈ T := by
  obtain ⟨hf,hg,e,he,hfE,hgE⟩ := hfg
  by_cases eq : f = g
  · simp [eq]
  · have hdS := D.degree_two_of_two_faces hS he hf hg hfE hgE eq
    constructor
    · intro hfT
      by_contra hgT
      have hdT := D.degree_one_of_split_pair hT he hfT (hS hg) hfE hgE hgT
      have he' := hboundary (mem_filter.mpr ⟨he,hdT⟩)
      have := (mem_filter.mp he').2
      omega
    · intro hgT
      by_contra hfT
      have hdT := D.degree_one_of_split_pair hT he hgT (hS hf) hgE hfE hfT
      have he' := hboundary (mem_filter.mpr ⟨he,hdT⟩)
      have := (mem_filter.mp he').2
      omega

theorem same_mem_of_dualConnected {S T : Finset F} (hS : S ⊆ D.faces) (hT : T ⊆ D.faces)
    (hboundary : D.boundary T ⊆ D.boundary S) (hs : D.DualConnected S)
    {f g : F} (hf : f ∈ S) (hg : g ∈ S) : f ∈ T ↔ g ∈ T := by
  induction hs f hf g hg with
  | refl => rfl
  | tail _ h ih => exact (ih h.1).trans (D.same_mem_across_uncut hS hT hboundary h)

theorem all_or_none_of_dualConnected {S T : Finset F} (hS : S ⊆ D.faces) (hT : T ⊆ D.faces)
    (hboundary : D.boundary T ⊆ D.boundary S) (hs : D.DualConnected S) :
    S ⊆ T ∨ Disjoint S T := by
  by_cases hex : ∃ f ∈ S, f ∈ T
  · obtain ⟨f,hf,hfT⟩ := hex
    exact Or.inl fun g hg => (D.same_mem_of_dualConnected hS hT hboundary hs hf hg).mp hfT
  · exact Or.inr (disjoint_left.mpr fun f hf hfT => hex ⟨f,hf,hfT⟩)

/-- Algebraic minimality of the interface of two dual-connected sides.
Any face subset whose boundary uses only interface sides has empty
boundary, or uses the whole interface. -/
theorem boundary_minimal_of_dual_bond
    (hclosed : ∀ e ∈ D.edges, D.degree D.faces e = 2)
    {S T : Finset F} (hS : S ⊆ D.faces) (hT : T ⊆ D.faces)
    (hs : D.DualConnected S) (hc : D.DualConnected (D.faces \ S))
    (hboundary : D.boundary T ⊆ D.boundary S) :
    D.boundary T = ∅ ∨ D.boundary T = D.boundary S := by
  have hcomp := D.boundary_complement hclosed hS
  have hl := D.all_or_none_of_dualConnected hS hT hboundary hs
  have hr := D.all_or_none_of_dualConnected (S := D.faces \ S) (T := T) sdiff_subset hT
    (by simpa [hcomp] using hboundary) hc
  have hempty : D.boundary ∅ = ∅ := by ext e; simp [boundary,degree]
  have hfull : D.boundary D.faces = ∅ := by
    ext e
    simp only [boundary,mem_filter,Finset.notMem_empty, iff_false]
    intro h
    have := hclosed e h.1
    omega
  rcases hl with hl | hl <;> rcases hr with hr | hr
  · have h : T = D.faces := by
      apply Subset.antisymm hT
      intro f hf
      by_cases hm : f ∈ S
      · exact hl hm
      · exact hr (mem_sdiff.mpr ⟨hf,hm⟩)
    exact Or.inl (h ▸ hfull)
  · have h : T = S := by
      apply Subset.antisymm _ hl
      intro f hf
      by_contra hfS
      exact disjoint_left.mp hr (mem_sdiff.mpr ⟨hT hf,hfS⟩) hf
    exact Or.inr (h ▸ rfl)
  · have h : T = D.faces \ S := by
      apply Subset.antisymm _ hr
      intro f hf
      exact mem_sdiff.mpr ⟨hT hf, fun hfS => disjoint_left.mp hl hfS hf⟩
    exact Or.inr (h ▸ hcomp)
  · have h : T = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro f hf
      by_cases hfS : f ∈ S
      · exact disjoint_left.mp hl hfS hf
      · exact disjoint_left.mp hr (mem_sdiff.mpr ⟨hT hf,hfS⟩) hf
    exact Or.inl (h ▸ hempty)

end TriangleIncidence
end RandomThresholds.LocalGlobal
