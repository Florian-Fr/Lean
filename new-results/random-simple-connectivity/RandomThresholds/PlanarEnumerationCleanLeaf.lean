import RandomThresholds.PlanarEnumerationCleanPatch
namespace RandomThresholds.PlanarEnumeration
open Finset PreAbstractSimplicialComplex AbstractSimplicialComplex
open PaperLib.PreAbstractSimplicialComplex RandomThresholds.Pruning
variable {V : Type} [LinearOrder V] [Fintype V]

omit [Fintype V] in
/-- Any actual sphere facet touching an interior vertex of a represented
leaf belongs to the leaf. The spherical links coincide. -/
theorem leaf_interior_facet {S : PC V} {r : Finset V} {T : BlockTree V}
    (hS : S.IsCombinatorialSphere 2) (h : Represents S r T)
    {b : IrredBlock V} (hleaf : LeafIn b T)
    {v : V} (hv : v∈b.sphere.vertices) (hvr : v∉b.root)
    {f : Finset V} (hf : f∈S) (hc : f.card=3) (hvf : v∈f) :
    f∈b.sphere ∧ f≠b.root := by
  let B := sdiffFacets b.sphere (simplex b.root) 2
  have hB := represented_leaf_disk h hleaf
  have hbv : ({v} : Finset V)∈B := by
    change v∈B.vertices
    rw [show B.vertices=b.sphere.vertices from vertices_erase_triangle b.root_card b.sphere_isSphere b.root_mem]
    exact hv
  have hnot : ({v} : Finset V)∉B.pseudomanifoldBoundary 2 := by
    rw [hB.2.2]
    intro hm
    exact hvr ((mem_simplexBoundary.mp hm).2.subset (mem_singleton_self v))
  have hlB : (link B {v}).IsCombinatorialSphere (2-({v}:Finset V).card) :=
    (PaperLib.PreAbstractSimplicialComplex.IsCombinatorialManifold.notMem_pseudomanifoldBoundary_iff_isCombinatorialSphere_link
      hB.1.isCombinatorialManifold (by decide) hbv (by simp)).mp hnot
  have hlS := hS.link_isCombinatorialSphere (hB.2.1 hbv) (by simp : ({v}:Finset V).card ≤ 2)
  have heq := eq_of_le_of_isCombinatorialSphere (link_mono hB.2.1 : link B {v} ≤ link S {v}) hlB hlS
  have hlink := (link_erase_triangle hf hc hvf).1
  rw [← heq] at hlink
  have hF := (mem_link_nonempty.mp hlink).2.2
  have he : f.erase v ∪ {v} = f := by ext a; simp; aesop
  rw [he] at hF
  exact (erase_triangle_facet_iff b.root_card hc).mp hF

#print axioms leaf_interior_facet

/-- The combinatorial mark conditions which suffice for a genuine leaf.
A duplicate vertex label has a marked incident face; every unmarked
original triangle has three distinct labels and a genuine image. -/
structure CleanLeafRoles {n : ℕ} (X : AbstractSimplicialComplex (Fin n))
    (S : PC V) (M : Finset (Finset V)) (lab : V→Fin n) : Prop where
  duplicate_mark : ∀ v∈S.vertices, ∀ w∈S.vertices, v≠w → lab v=lab w →
    ∃ f∈M, f∈S ∧ f.card=3 ∧ v∈f
  unmarked_face : ∀ f∈S, f.card=3 → f∉M → (f.image lab).card=3 ∧ f.image lab∈X

variable {n : ℕ} {X : AbstractSimplicialComplex (Fin n)}
variable {S : PC V} {r : Finset V} {T : BlockTree V} {b : IrredBlock V}
variable {M : Finset (Finset V)} {lab : V→Fin n}

omit [Fintype V] in
/-- Each edge of the capped block belongs to an actual non-cap facet of
its leaf disk, including the three cap edges. -/
theorem noncap_triangle_over_edge (b : IrredBlock V)
    {e : Finset V} (he : e∈b.sphere) (hc : e.card=2) :
    ∃ f∈b.sphere, f.card=3 ∧ f≠b.root ∧ e⊆f := by
  have hBall := b.sphere_isSphere.isCombinatorialBall_eraseFacets (by decide)
    (isCombinatorialBall_simplex b.root_card) (simplex_le_of_triangle b.root_mem)
  have hem := (erase_triangle_edge_iff b.sphere_isSphere b.root_card b.root_mem hc).mpr he
  obtain ⟨f,hf,hes,hcf⟩ := hBall.isPure.exists_coface hem
  have hh := (erase_triangle_facet_iff b.root_card hcf).mp hf
  exact ⟨f,hh.1,hcf,hh.2,hes⟩

omit [Fintype V] in
/-- An unmarked represented leaf is injective on original vertex labels;
all its capped-block edges map to actual edges, and all non-cap
triangular faces map to actual triangles. -/
theorem clean_leaf_roles (hS : S.IsCombinatorialSphere 2) (h : Represents S r T)
    (hleaf : LeafIn b T) (roles : CleanLeafRoles X S M lab)
    (hclean : ∀ f∈b.sphere, f.card=3 → f∉M) :
    Set.InjOn lab b.sphere.vertices ∧
      (∀ e∈b.sphere, e.card=2 → e.image lab∈X) ∧
      (∀ f∈b.sphere, f.card=3 → f≠b.root → f.image lab∈X) := by
  have hverts : b.sphere.vertices⊆S.vertices := by
    rw [← vertices_erase_triangle b.root_card b.sphere_isSphere b.root_mem]
    exact vertices_mono (represented_leaf_disk h hleaf).2.1
  have hgood : ∀ f∈b.sphere, f.card=3 → f≠b.root → (f.image lab).card=3 ∧ f.image lab∈X :=
    fun f hf hc hn => roles.unmarked_face f (represented_leaf_facet h hleaf hf hc hn) hc (hclean f hf hc)
  have hedges : ∀ e∈b.sphere, e.card=2 → e.image lab∈X ∧ (e.image lab).card=2 := by
    intro e he hc
    obtain ⟨f,hf,hcf,hn,hes⟩ := noncap_triangle_over_edge b he hc
    have hg := hgood f hf hcf hn
    have hi : Set.InjOn lab (↑f : Set V) := Finset.card_image_iff.mp (hg.1.trans hcf.symm)
    have hcard : (e.image lab).card=2 := by rw [Finset.card_image_of_injOn (hi.mono (by exact_mod_cast hes)),hc]
    exact ⟨(X.isRelLowerSet_faces hg.2).2 (Finset.image_subset_image hes) (card_pos.mp (by omega)),hcard⟩
  refine ⟨?_,fun e he hc => (hedges e he hc).1,fun f hf hc hn => (hgood f hf hc hn).2⟩
  intro v hv w hw hl
  by_contra hne
  by_cases hvr : v∈b.root
  · by_cases hwr : w∈b.root
    · have he : ({v,w}:Finset V)∈b.sphere :=
        (b.sphere.isRelLowerSet_faces b.root_mem).2 (insert_subset_iff.mpr ⟨hvr,singleton_subset_iff.mpr hwr⟩) (by simp)
      have hh := (hedges {v,w} he (card_pair hne)).2
      simp [hl] at hh
    · obtain ⟨f,hm,hf,hc,hwf⟩ := roles.duplicate_mark w (hverts hw) v (hverts hv) (Ne.symm hne) hl.symm
      exact hclean f (leaf_interior_facet hS h hleaf hw hwr hf hc hwf).1 hc hm
  · obtain ⟨f,hm,hf,hc,hvf⟩ := roles.duplicate_mark v (hverts hv) w (hverts hw) hne hl
    exact hclean f (leaf_interior_facet hS h hleaf hv hvr hf hc hvf).1 hc hm

#print axioms clean_leaf_roles

omit [Fintype V] in
/-- In a flag complex the cap is also genuine, since all three edges
of its image are present. -/
theorem clean_flag_leaf_cap (G : SimpleGraph (Fin n))
    (roles : CleanLeafRoles G.cliqueComplex S M lab)
    (hS : S.IsCombinatorialSphere 2) (h : Represents S r T)
    (hleaf : LeafIn b T) (hclean : ∀ f∈b.sphere, f.card=3 → f∉M) :
    b.root.image lab∈G.cliqueComplex := by
  have hh := clean_leaf_roles hS h hleaf roles hclean
  have hcap : (b.root.image lab).card=3 := by
    rw [Finset.card_image_of_injOn (fun v hv w hw he => hh.1 (mem_vertices_of_mem b.root_mem hv) (mem_vertices_of_mem b.root_mem hw) he),b.root_card]
  apply SimpleGraph.mem_cliqueComplex_iff.mpr
  refine ⟨card_pos.mp (by omega),?_⟩
  intro v hv w hw hne
  obtain ⟨a,ha,hae⟩ := mem_image.mp (show v∈b.root.image lab from hv)
  obtain ⟨c,hc,hce⟩ := mem_image.mp (show w∈b.root.image lab from hw)
  have hn : a≠c := fun he => hne (hae.symm.trans (he ▸ hce))
  have he : ({a,c}:Finset V)∈b.sphere :=
    (b.sphere.isRelLowerSet_faces b.root_mem).2 (insert_subset_iff.mpr ⟨ha,singleton_subset_iff.mpr hc⟩) (by simp)
  have hg := hh.2.1 {a,c} he (card_pair hn)
  rw [show ({a,c}:Finset V).image lab={v,w} by simp [hae,hce]] at hg
  exact (SimpleGraph.mem_cliqueComplex_iff.mp hg).2 (by simp) (by simp) hne

/-- The actual capped leaf is a genuine injectively labelled triangular
sphere in the flag complex. -/
noncomputable def cleanFlagLeafPatch (G : SimpleGraph (Fin n))
    (roles : CleanLeafRoles G.cliqueComplex S M lab)
    (hS : S.IsCombinatorialSphere 2) (h : Represents S r T)
    (hleaf : LeafIn b T) (hclean : ∀ f∈b.sphere, f.card=3 → f∉M) :
    SimplicialPatchLabels (actualFlagTriComplex G) b.sphere := by
  have hh := clean_leaf_roles hS h hleaf roles hclean
  apply cleanPatchLabels G.cliqueComplex b.sphere lab hh.1 hh.2.1
  intro f hf hc
  by_cases hn : f=b.root
  · rw [hn]; exact clean_flag_leaf_cap G roles hS h hleaf hclean
  · exact hh.2.2 f hf hc hn

#print axioms cleanFlagLeafPatch
end RandomThresholds.PlanarEnumeration
