import RandomThresholds.LocalGlobalComponents

/-! The exact finite face-family hull of a nonempty dual-connected region
in a closed connected triangulation. The outside component is removed;
all other complementary dual components are holes. Every component has
a dual-connected complement, and its boundary is part of the original
region perimeter. No topological homeomorphism or diagram gluing is
asserted here. -/

namespace RandomThresholds.LocalGlobal
open Finset
variable {F E : Type*} [DecidableEq F] [DecidableEq E]
namespace TriangleIncidence
variable (D : TriangleIncidence F E)

/-- A dual step leaving a complementary component enters the region. -/
theorem complementary_component_exit {S C : Finset F}
    (hC : C ∈ D.components (D.faces \ S)) {f g : F} (hf : f ∈ C) (hg : g ∉ C)
    (ha : D.Adj D.faces f g) : g ∈ S := by
  by_contra hgS
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hC
  exact hg (D.component_closed hf ⟨D.component_subset _ _ hf,mem_sdiff.mpr ⟨ha.2.1,hgS⟩,ha.2.2⟩)

/-- The complement of any complementary component of a connected region
is dual-connected. -/
theorem component_complement_connected (hconn : D.DualConnected D.faces)
    {S C : Finset F} (hS : S ⊆ D.faces) (hs : D.DualConnected S) (hne : S.Nonempty)
    (hC : C ∈ D.components (D.faces \ S)) : D.DualConnected (D.faces \ C) := by
  classical
  obtain ⟨r,hr⟩ := hne
  have hcs := D.components_subsets hC
  have hdis : Disjoint S C := disjoint_left.mpr fun f hf hc => (mem_sdiff.mp (hcs hc)).2 hf
  have hST : S ⊆ D.faces \ C := fun f hf => mem_sdiff.mpr ⟨hS hf,fun hc => disjoint_left.mp hdis hf hc⟩
  let A := D.faces \ C
  let R := D.Adj A
  have hSreach : ∀ g ∈ S, Relation.ReflTransGen R r g := by
    intro g hg
    induction hs r hr g hg with
    | refl => exact .refl
    | tail _ h ih => exact (ih h.1).tail (D.adj_mono hST h)
  have hReach : ∀ g ∈ D.faces, g ∈ C ∨ Relation.ReflTransGen R r g := by
    intro g hg
    induction hconn r (hS hr) g hg with
    | refl => exact Or.inr .refl
    | @tail f g _ h ih =>
      by_cases hgc : g ∈ C
      · exact Or.inl hgc
      · rcases ih h.1 with ha | ha
        · exact Or.inr (hSreach _ (D.complementary_component_exit hC ha hgc h))
        · have hA := h.1
          have hge := h.2.1
          have hfa : f ∈ A := by
            rcases ha with _ | ⟨_,hstep⟩
            · exact hST hr
            · exact hstep.2.1
          exact Or.inr (ha.tail ⟨hfa,mem_sdiff.mpr ⟨hge,hgc⟩,h.2.2⟩)
  intro f hf g hg
  have hf' := (hReach f (mem_sdiff.mp hf).1).resolve_left (mem_sdiff.mp hf).2
  have hg' := (hReach g (mem_sdiff.mp hg).1).resolve_left (mem_sdiff.mp hg).2
  exact (D.reach_symm hf').trans hg'

/-- The interface of any complementary component lies on the region's
boundary in a closed triangulation. -/
theorem complementary_component_boundary_subset
    (hclosed : ∀ e ∈ D.edges, D.degree D.faces e = 2)
    {S C : Finset F} (hS : S ⊆ D.faces) (hC : C ∈ D.components (D.faces \ S)) :
    D.boundary C ⊆ D.boundary S := by
  exact fun e he => (D.boundary_complement hclosed hS) ▸ D.component_boundary_subset sdiff_subset hC he

/-- Area and perimeter bookkeeping with an explicitly chosen outside
component; the holes are every other complementary component. -/
structure HullData (D : TriangleIncidence F E) (S : Finset F) where
  outside : Finset F
  outside_mem : outside ∈ D.components (D.faces \ S)
  holes : Finset (Finset F)
  holes_eq : holes = (D.components (D.faces \ S)).erase outside
  hull : Finset F
  hull_eq : hull = D.faces \ outside
  hull_union : hull = S ∪ holes.biUnion id
  hole_disjoint_region : ∀ U ∈ holes, Disjoint S U
  holes_pairwise : ∀ U ∈ holes, ∀ V ∈ holes, U ≠ V → Disjoint U V
  hole_nonempty : ∀ U ∈ holes, U.Nonempty
  hole_connected : ∀ U ∈ holes, D.DualConnected U
  hole_complement_connected : ∀ U ∈ holes, D.DualConnected (D.faces \ U)
  outside_connected : D.DualConnected outside
  hull_connected : D.DualConnected hull
  hull_area : hull.card = S.card + ∑ U ∈ holes, U.card
  perimeter_partition : D.perimeter S = D.perimeter hull + ∑ U ∈ holes, D.perimeter U

/-- Construct the exact outer hull from a dual-connected nonempty region.
The construction is entirely finite, and the outside component may be
selected by any distinguished outside face (e.g. an outer cap face). -/
noncomputable def hullData (hclosed : ∀ e ∈ D.edges, D.degree D.faces e = 2)
    (hconn : D.DualConnected D.faces) {S C : Finset F} (hS : S ⊆ D.faces)
    (hs : D.DualConnected S) (hne : S.Nonempty) (hC : C ∈ D.components (D.faces \ S)) : D.HullData S := by
  classical
  let H := (D.components (D.faces \ S)).erase C
  let U := D.faces \ C
  have hCS := D.components_subsets hC
  have hpart : U = S ∪ H.biUnion id := by
    ext f
    constructor
    · intro hf
      obtain ⟨hf,hfc⟩ := mem_sdiff.mp hf
      by_cases hfs : f ∈ S
      · exact mem_union_left _ hfs
      · let A := D.component (D.faces \ S) f
        have hf' := mem_sdiff.mpr ⟨hf,hfs⟩
        have ha := D.component_mem_components hf'
        have hfa := D.self_mem_component hf'
        have hne : A ≠ C := fun h => hfc (h ▸ hfa)
        exact mem_union_right _ (mem_biUnion.mpr ⟨A,mem_erase.mpr ⟨hne,ha⟩,hfa⟩)
    · intro hf
      rcases mem_union.mp hf with hf | hf
      · exact mem_sdiff.mpr ⟨hS hf,fun hc => (mem_sdiff.mp (hCS hc)).2 hf⟩
      · obtain ⟨A,hA,hf⟩ := mem_biUnion.mp hf
        obtain ⟨hne,hAm⟩ := mem_erase.mp hA
        exact mem_sdiff.mpr ⟨(mem_sdiff.mp (D.components_subsets hAm hf)).1,
          fun hc => disjoint_left.mp (D.components_pairwise_disjoint hAm hC hne) hf hc⟩
  have hdis : ∀ A ∈ H, Disjoint S A := fun A hA => disjoint_left.mpr
    fun f hf ha => (mem_sdiff.mp (D.components_subsets (mem_erase.mp hA).2 ha)).2 hf
  have hpair : ∀ A ∈ H, ∀ B ∈ H, A ≠ B → Disjoint A B :=
    fun A hA B hB hn => D.components_pairwise_disjoint (mem_erase.mp hA).2 (mem_erase.mp hB).2 hn
  refine ⟨C,hC,H,rfl,U,rfl,hpart,hdis,hpair,?_,?_,?_,D.components_connected hC,
    D.component_complement_connected hconn hS hs hne hC,?_,?_⟩
  · intro A hA; exact D.components_nonempty (mem_erase.mp hA).2
  · intro A hA; exact D.components_connected (mem_erase.mp hA).2
  · intro A hA; exact D.component_complement_connected hconn hS hs hne (mem_erase.mp hA).2
  · have hsdis : Disjoint S (H.biUnion id) := by
      rw [disjoint_left]
      intro f hf hH
      obtain ⟨A,hA,hfa⟩ := mem_biUnion.mp hH
      exact disjoint_left.mp (hdis A hA) hf hfa
    rw [hpart,card_union_of_disjoint hsdis,card_biUnion]
    · rfl
    · exact hpair
  · have hsum := D.components_perimeter_sum (S := D.faces \ S) sdiff_subset
    have hsum' := sum_erase_add (D.components (D.faces \ S)) D.perimeter hC
    rw [hsum] at hsum'
    have hper (A : Finset F) (hA : A ⊆ D.faces) : D.perimeter (D.faces \ A) = D.perimeter A := congrArg Finset.card (D.boundary_complement hclosed hA)
    rw [hper S hS] at hsum'
    change (∑ A ∈ H, D.perimeter A) + D.perimeter C = D.perimeter S at hsum'
    change D.perimeter S = D.perimeter (D.faces \ C) + ∑ A ∈ H, D.perimeter A
    rw [hper C (hCS.trans sdiff_subset)]
    omega

end TriangleIncidence
end RandomThresholds.LocalGlobal
