import RandomThresholds.LocalGlobalDiskSeparator

/-! Exact dual components of a finite face region. This is the finite
part of refining separator pieces and taking planar outer hulls. -/

namespace RandomThresholds.LocalGlobal
open Finset
variable {F E : Type*} [DecidableEq F] [DecidableEq E]
namespace TriangleIncidence
variable (D : TriangleIncidence F E)

theorem adj_symm {S : Finset F} {f g : F} (h : D.Adj S f g) : D.Adj S g f := by
  obtain ⟨hf,hg,e,he,hfe,hge⟩ := h
  exact ⟨hg,hf,e,he,hge,hfe⟩

theorem adj_mono {S T : Finset F} (hST : S ⊆ T) {f g : F} (h : D.Adj S f g) : D.Adj T f g :=
  ⟨hST h.1,hST h.2.1,h.2.2⟩

theorem reach_symm {S : Finset F} {f g : F} (h : Relation.ReflTransGen (D.Adj S) f g) :
    Relation.ReflTransGen (D.Adj S) g f := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact (Relation.ReflTransGen.single (D.adj_symm h)).trans ih

/-- The component of a face, restricted to the face family S. -/
noncomputable def component (S : Finset F) (f : F) : Finset F := by
  classical exact S.filter fun g => Relation.ReflTransGen (D.Adj S) f g

theorem mem_component {S : Finset F} {f g : F} : g ∈ D.component S f ↔
    g ∈ S ∧ Relation.ReflTransGen (D.Adj S) f g := by classical simp [component]

theorem component_subset (S : Finset F) (f : F) : D.component S f ⊆ S := fun _g hg => (D.mem_component.mp hg).1

theorem self_mem_component {S : Finset F} {f : F} (hf : f ∈ S) : f ∈ D.component S f :=
  D.mem_component.mpr ⟨hf,.refl⟩

theorem component_eq_of_mem {S : Finset F} {f g : F} (hg : g ∈ D.component S f) :
    D.component S g = D.component S f := by
  ext z
  obtain ⟨_,hfg⟩ := D.mem_component.mp hg
  rw [D.mem_component,D.mem_component]
  exact ⟨fun h => ⟨h.1,hfg.trans h.2⟩,fun h => ⟨h.1,(D.reach_symm hfg).trans h.2⟩⟩

theorem component_closed {S : Finset F} {f g h : F} (hg : g ∈ D.component S f) (ha : D.Adj S g h) :
    h ∈ D.component S f := D.mem_component.mpr ⟨ha.2.1,(D.mem_component.mp hg).2.tail ha⟩

/-- Any path from the root of a component lies wholly inside it. -/
theorem reach_in_component {S : Finset F} {f g : F} (_hf : f ∈ S)
    (h : Relation.ReflTransGen (D.Adj S) f g) : Relation.ReflTransGen (D.Adj (D.component S f)) f g := by
  induction h with
  | refl => exact .refl
  | tail hprev h ih =>
    have hmem := D.mem_component.mpr ⟨h.1,hprev⟩
    exact ih.tail ⟨hmem,D.component_closed hmem h,h.2.2⟩

theorem component_dualConnected {S : Finset F} {f : F} (hf : f ∈ S) :
    D.DualConnected (D.component S f) := by
  intro g hg h hh
  exact (D.reach_symm (D.reach_in_component hf (D.mem_component.mp hg).2)).trans
    (D.reach_in_component hf (D.mem_component.mp hh).2)

/-- The family of actual distinct dual components. -/
noncomputable def components (S : Finset F) : Finset (Finset F) := S.image (D.component S)

theorem component_mem_components {S : Finset F} {f : F} (hf : f ∈ S) : D.component S f ∈ D.components S :=
  mem_image_of_mem _ hf

theorem components_subsets {S U : Finset F} (hU : U ∈ D.components S) : U ⊆ S := by
  obtain ⟨f,hf,rfl⟩ := mem_image.mp hU
  exact D.component_subset S f

theorem components_nonempty {S U : Finset F} (hU : U ∈ D.components S) : U.Nonempty := by
  obtain ⟨f,hf,rfl⟩ := mem_image.mp hU
  exact ⟨f,D.self_mem_component hf⟩

theorem components_connected {S U : Finset F} (hU : U ∈ D.components S) : D.DualConnected U := by
  obtain ⟨f,hf,rfl⟩ := mem_image.mp hU
  exact D.component_dualConnected hf

theorem components_pairwise_disjoint {S U V : Finset F} (hU : U ∈ D.components S) (hV : V ∈ D.components S)
    (hne : U ≠ V) : Disjoint U V := by
  rw [disjoint_left]
  intro f hf hg
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hU
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hV
  exact hne ((D.component_eq_of_mem hf).symm.trans (D.component_eq_of_mem hg))

theorem components_biUnion (S : Finset F) : (D.components S).biUnion id = S := by
  ext f
  constructor
  · intro hf
    obtain ⟨U,hU,hfU⟩ := mem_biUnion.mp hf
    exact D.components_subsets hU hfU
  · intro hf
    exact mem_biUnion.mpr ⟨D.component S f,D.component_mem_components hf,D.self_mem_component hf⟩

theorem components_card_sum (S : Finset F) : ∑ U ∈ D.components S, U.card = S.card := by
  conv_rhs => rw [← D.components_biUnion S]
  exact (card_biUnion (fun U hU V hV hne => D.components_pairwise_disjoint hU hV hne)).symm

/-- No actual dual side joins distinct components of a region. -/
theorem no_adj_between_components {S U V : Finset F} (hU : U ∈ D.components S)
    (hV : V ∈ D.components S) (hne : U ≠ V) {f g : F} (hf : f ∈ U) (hg : g ∈ V) :
    ¬ D.Adj S f g := by
  intro ha
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hU
  exact disjoint_left.mp (D.components_pairwise_disjoint (D.component_mem_components hu) hV hne)
    (D.component_closed hf ha) hg

/-- Each component boundary consists only of boundary edges of the whole
region. Internal sides cannot cross between distinct components. -/
theorem component_boundary_subset {S U : Finset F} (hS : S ⊆ D.faces) (hU : U ∈ D.components S) :
    D.boundary U ⊆ D.boundary S := by
  classical
  intro e he
  obtain ⟨heE,hdeg⟩ := mem_filter.mp he
  have hUS := D.components_subsets hU
  have h1 := D.degree_mono hUS e
  have h2 := D.degree_le_two_of_subset hS heE
  refine mem_filter.mpr ⟨heE,?_⟩
  by_contra hne
  have htwo : D.degree S e = 2 := by omega
  have hcom : D.degree (S \ U) e = 1 := by
    have h := D.degree_union (S:=U) (T:=S \ U) disjoint_sdiff e
    rw [union_sdiff_of_subset hUS,htwo,hdeg] at h
    omega
  obtain ⟨f,hf⟩ : (U.filter fun f => e ∈ D.sides f).Nonempty := card_pos.mp (by change 0 < D.degree U e; omega)
  obtain ⟨g,hg⟩ : ((S \ U).filter fun f => e ∈ D.sides f).Nonempty := card_pos.mp (by change 0 < D.degree (S \ U) e; omega)
  obtain ⟨hf,hef⟩ := mem_filter.mp hf
  obtain ⟨hg,heg⟩ := mem_filter.mp hg
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hU
  have ha : D.Adj S f g := ⟨hUS hf,(mem_sdiff.mp hg).1,e,heE,hef,heg⟩
  exact (mem_sdiff.mp hg).2 (D.component_closed hf ha)

/-- Boundaries of distinct components in a region are disjoint. -/
theorem component_boundaries_disjoint {S U V : Finset F} (hS : S ⊆ D.faces)
    (hU : U ∈ D.components S) (hV : V ∈ D.components S) (hne : U ≠ V) :
    Disjoint (D.boundary U) (D.boundary V) := by
  classical
  rw [disjoint_left]
  intro e he he'
  obtain ⟨heE,hdeg⟩ := mem_filter.mp he
  have hdeg' := (mem_filter.mp he').2
  have hdegS := (mem_filter.mp (D.component_boundary_subset hS hU he)).2
  have hdis := D.components_pairwise_disjoint hU hV hne
  have hle := D.degree_mono (union_subset (D.components_subsets hU) (D.components_subsets hV)) e
  rw [D.degree_union hdis,hdeg,hdeg',hdegS] at hle
  omega

/-- The region boundary is exactly the disjoint union of the component
boundaries. -/
theorem components_boundary_biUnion {S : Finset F} (hS : S ⊆ D.faces) :
    (D.components S).biUnion D.boundary = D.boundary S := by
  classical
  ext e
  constructor
  · intro he
    obtain ⟨U,hU,heU⟩ := mem_biUnion.mp he
    exact D.component_boundary_subset hS hU heU
  · intro he
    obtain ⟨heE,hdeg⟩ := mem_filter.mp he
    obtain ⟨f,hf⟩ : (S.filter fun f => e ∈ D.sides f).Nonempty := card_pos.mp (by change 0 < D.degree S e; omega)
    obtain ⟨hf,hef⟩ := mem_filter.mp hf
    let U := D.component S f
    have hU := D.component_mem_components hf
    have hfu := D.self_mem_component hf
    have hpos : 0 < D.degree U e := card_pos.mpr ⟨f,mem_filter.mpr ⟨hfu,hef⟩⟩
    have hle := D.degree_mono (D.component_subset S f) e
    change 0 < D.degree (D.component S f) e at hpos
    exact mem_biUnion.mpr ⟨U,hU,mem_filter.mpr ⟨heE,by change D.degree (D.component S f) e = 1; omega⟩⟩

theorem components_perimeter_sum {S : Finset F} (hS : S ⊆ D.faces) :
    ∑ U ∈ D.components S, D.perimeter U = D.perimeter S := by
  unfold perimeter
  rw [← D.components_boundary_biUnion hS,card_biUnion]
  exact fun U hU V hV hne => D.component_boundaries_disjoint hS hU hV hne

end TriangleIncidence
end RandomThresholds.LocalGlobal
