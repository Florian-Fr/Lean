module

public import PaperLib.AlgebraicTopology.SimplicialComplex.MetricComplex
public import PaperLib.AlgebraicTopology.PersistentHomology.Interleaving
public import PaperLib.Topology.MetricSpace.Correspondence
public import TauCeti.AlgebraicTopology.SimplicialComplex.Restriction
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Map

/-!
# Persistent homology of filtered simplicial complexes and multivalued maps

A *filtered simplicial complex* on a set `X` is a monotone family
`K : P → PreAbstractSimplicialComplex X`, where `P` is an ordered commutative monoid of scales, for
example `ℝ`. Not every point of `X` has to be a vertex of `K p`.
`TopComb.Persistence.persistentHomology` is the persistence module of the singular homology groups
of the realizations of the complexes `K p`, with the maps induced by the inclusions.

A multivalued map from `X` to `Y` is a set `C ⊆ X × Y` that projects onto `X`. It is `v`-simplicial
if for every simplex `σ` of `K p` every nonempty finite subset of the image `C(σ)` is a simplex of
`L (p + v)`.

* `TopComb.Persistence.multivaluedHomologyMap`: a `v`-simplicial multivalued map induces a morphism
  of degree `v` of persistent homology modules; `multivaluedHomologyMap_eq` states that every
  function subordinate to it gives the same morphism.
* `TopComb.Persistence.multivaluedHomologyMap_mono`, `multivaluedHomologyMap_comp`: compatibility
  with subsets and composition.
* `TopComb.Persistence.interleavingOfCorrespondence`: a correspondence that is `v`-simplicial in
  both directions gives a `v`-interleaving.

These are Propositions 3.3–3.5 and 4.2 of F. Chazal, V. de Silva, S. Oudot, *Persistence stability
for geometric complexes*, Geom. Dedicata 173 (2014), 193–214, arXiv:1207.3885. The coefficients are
here in an object of any preadditive category with coproducts and homology. -/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicTopology AbstractSimplicialComplex PaperLib.CategoryTheory
open PreAbstractSimplicialComplex (SimplicialMap AreContiguous)
open PaperLib.CategoryTheory.Preorder (shiftFunctor)
open Metric (IsCorrespondence)
open scoped Classical

universe u v w

namespace TopComb.Persistence

section Complexes

variable {X Y Z : Type u} {K K' : PreAbstractSimplicialComplex X}
  {L L' : PreAbstractSimplicialComplex Y} {M : PreAbstractSimplicialComplex Z}

/-- The vertices of a simplicial complex. -/
def vertexSet (K : PreAbstractSimplicialComplex X) : Set X := {x | {x} ∈ K}

/-- A simplicial complex as a complex on its own set of vertices. -/
def onVertices (K : PreAbstractSimplicialComplex X) : AbstractSimplicialComplex (vertexSet K) where
  toPreAbstractSimplicialComplex := K.restrict (vertexSet K)
  singleton_mem x := by
    change {x} ∈ K.restrict (vertexSet K)
    rw [PreAbstractSimplicialComplex.mem_restrict_iff, Finset.image_singleton]
    exact x.2

theorem mem_onVertices {σ : Finset (vertexSet K)} :
    σ ∈ (onVertices K).toPreAbstractSimplicialComplex ↔ σ.image Subtype.val ∈ K :=
  K.mem_restrict_iff _ _

/-- A function of the vertices that sends simplices to simplices, as a simplicial map. -/
def onVerticesMap (f : X → Y) (hf : ∀ σ ∈ K, σ.image f ∈ L) :
    SimplicialMap (onVertices K).toPreAbstractSimplicialComplex
      (onVertices L).toPreAbstractSimplicialComplex where
  toFun x := ⟨f x, by simpa [vertexSet] using hf _ x.2⟩
  map_face' σ hσ := by
    rw [mem_onVertices] at hσ ⊢
    have h := hf _ hσ
    rw [Finset.image_image] at h ⊢
    exact h

@[simp]
theorem coe_onVerticesMap (f : X → Y) (hf : ∀ σ ∈ K, σ.image f ∈ L) (x : vertexSet K) :
    (onVerticesMap f hf x : Y) = f x := rfl

/-- The map of realizations induced by a function of the vertices. -/
def realizationHom (f : X → Y) (hf : ∀ σ ∈ K, σ.image f ∈ L) :
    TopCat.of (Realization (onVertices K)) ⟶ TopCat.of (Realization (onVertices L)) :=
  TopCat.ofHom (onVerticesMap f hf).realizationMap

theorem realizationHom_id (h : ∀ σ ∈ K, σ.image id ∈ K) :
    realizationHom id h = 𝟙 (TopCat.of (Realization (onVertices K))) := by
  have : onVerticesMap id h = SimplicialMap.id _ :=
    DFunLike.coe_injective (by rw [SimplicialMap.coe_id]; rfl)
  rw [realizationHom, this, PreAbstractSimplicialComplex.SimplicialMap.realizationMap_id]
  rfl

theorem realizationHom_comp {f : X → Y} {g : Y → Z} {h : X → Z} (hf : ∀ σ ∈ K, σ.image f ∈ L)
    (hg : ∀ σ ∈ L, σ.image g ∈ M) (hh : ∀ σ ∈ K, σ.image h ∈ M) (hgf : g ∘ f = h) :
    realizationHom f hf ≫ realizationHom g hg = realizationHom h hh := by
  subst hgf
  have : onVerticesMap (g ∘ f) hh = (onVerticesMap g hg).comp (onVerticesMap f hf) :=
    DFunLike.coe_injective (by rw [SimplicialMap.coe_comp]; rfl)
  rw [realizationHom, realizationHom, realizationHom, this,
    PreAbstractSimplicialComplex.SimplicialMap.realizationMap_comp]
  rfl

variable (C : Type v) [Category.{w} C] [Limits.HasCoproducts.{u} C]
  [Preadditive C] [CategoryWithHomology C] (R : C) (i : ℕ)

/-- Two functions of the vertices such that `f(σ) ∪ g(σ)` is a simplex for every simplex `σ` induce
the same map in homology. -/
theorem homologyMap_realizationHom_eq {f g : X → Y} (hf : ∀ σ ∈ K, σ.image f ∈ L)
    (hg : ∀ σ ∈ K, σ.image g ∈ L) (hfg : ∀ σ ∈ K, σ.image f ∪ σ.image g ∈ L) :
    ((singularHomologyFunctor C i).obj R).map (realizationHom f hf) =
      ((singularHomologyFunctor C i).obj R).map (realizationHom g hg) := by
  apply singularHomologyMap_realizationMap_eq_of_areContiguous
  intro σ hσ
  rw [mem_onVertices] at hσ ⊢
  have h := hfg _ hσ
  rw [Finset.image_image, Finset.image_image] at h
  rw [Finset.image_union, Finset.image_image, Finset.image_image]
  exact h

end Complexes

section Filtrations

variable {P : Type*} [Preorder P] {X : Type u} (K : P → PreAbstractSimplicialComplex X)
  (hK : Monotone K)

include hK in
theorem image_id_mem_of_le {p q : P} (h : p ≤ q) : ∀ σ ∈ K p, σ.image id ∈ K q := by
  intro σ hσ
  rw [Finset.image_id]
  exact hK h hσ

/-- The filtered space of the realizations of a filtered simplicial complex. -/
def filteredRealization : P ⥤ TopCat.{u} where
  obj p := TopCat.of (Realization (onVertices (K p)))
  map h := realizationHom id (image_id_mem_of_le K hK (leOfHom h))
  map_id _ := realizationHom_id _
  map_comp a b := (realizationHom_comp (image_id_mem_of_le K hK (leOfHom a))
    (image_id_mem_of_le K hK (leOfHom b)) (image_id_mem_of_le K hK (leOfHom (a ≫ b))) rfl).symm

variable (C : Type v) [Category.{w} C] [Limits.HasCoproducts.{u} C]
  [Preadditive C] [CategoryWithHomology C] (R : C) (i : ℕ)

/-- The persistent homology of a filtered simplicial complex in degree `i`. -/
abbrev persistentHomology : P ⥤ C :=
  filteredRealization K hK ⋙ (singularHomologyFunctor C i).obj R

end Filtrations

section Multivalued

variable {P : Type*} [AddCommMonoid P] [Preorder P] [IsOrderedAddMonoid P] {X Y Z : Type u}
  {K : P → PreAbstractSimplicialComplex X} (hK : Monotone K)
  {L : P → PreAbstractSimplicialComplex Y} (hL : Monotone L)
  {M : P → PreAbstractSimplicialComplex Z} (hM : Monotone M)

/-- The set `S` of pairs, regarded as a multivalued map, is `v`-simplicial from `K` to `L`: for
every simplex `σ` of `K p`, every nonempty finite set of images of vertices of `σ` is a simplex of
`L (p + v)`. -/
def IsShiftSimplicial (S : Set (X × Y)) (K : P → PreAbstractSimplicialComplex X)
    (L : P → PreAbstractSimplicialComplex Y) (v : P) : Prop :=
  ∀ p, ∀ σ ∈ K p, ∀ τ : Finset Y, τ.Nonempty → (∀ y ∈ τ, ∃ x ∈ σ, (x, y) ∈ S) → τ ∈ L (p + v)

/-- The composite of two multivalued maps. -/
def multivaluedComp (S : Set (X × Y)) (T : Set (Y × Z)) : Set (X × Z) :=
  {q | ∃ y, (q.1, y) ∈ S ∧ (y, q.2) ∈ T}

variable {S S' : Set (X × Y)} {T : Set (Y × Z)} {v w' : P}

omit [Preorder P] [IsOrderedAddMonoid P] in
theorem IsShiftSimplicial.mono (h : IsShiftSimplicial S K L v) (hS : S' ⊆ S) :
    IsShiftSimplicial S' K L v := fun p σ hσ τ hτ hy ↦
  h p σ hσ τ hτ fun y hyτ ↦ (hy y hyτ).imp fun _ hx ↦ ⟨hx.1, hS hx.2⟩

omit [Preorder P] [IsOrderedAddMonoid P] in
theorem IsShiftSimplicial.comp (h : IsShiftSimplicial S K L v) (h' : IsShiftSimplicial T L M w') :
    IsShiftSimplicial (multivaluedComp S T) K M (v + w') := by
  intro p σ hσ τ hτ hz
  choose x hx y hy hyz using hz
  rw [← add_assoc]
  refine h' (p + v) (τ.attach.image fun z : τ ↦ y z z.2)
    (h p σ hσ _ (hτ.attach.image _) ?_) τ hτ fun z hz ↦
      ⟨y z hz, Finset.mem_image_of_mem (fun z : τ ↦ y z z.2) (τ.mem_attach ⟨z, hz⟩), hyz z hz⟩
  intro b hb
  obtain ⟨z, -, rfl⟩ := Finset.mem_image.mp hb
  exact ⟨x z z.2, hx z z.2, hy z z.2⟩

omit [Preorder P] [IsOrderedAddMonoid P] in
theorem IsShiftSimplicial.image_mem (h : IsShiftSimplicial S K L v) {f : X → Y}
    (hf : ∀ x, (x, f x) ∈ S) (p : P) : ∀ σ ∈ K p, σ.image f ∈ L (p + v) := fun σ hσ ↦
  h p σ hσ _ (((K p).isRelLowerSet_faces hσ).1.image f) fun y hy ↦ by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact ⟨x, hx, hf x⟩

omit [Preorder P] [IsOrderedAddMonoid P] in
theorem IsShiftSimplicial.image_union_mem (h : IsShiftSimplicial S K L v) {f g : X → Y}
    (hf : ∀ x, (x, f x) ∈ S) (hg : ∀ x, (x, g x) ∈ S) (p : P) :
    ∀ σ ∈ K p, σ.image f ∪ σ.image g ∈ L (p + v) := fun σ hσ ↦
  h p σ hσ _
    ((((K p).isRelLowerSet_faces hσ).1.image f).mono Finset.subset_union_left) fun y hy ↦ by
    rcases Finset.mem_union.mp hy with hy | hy <;> obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exacts [⟨x, hx, hf x⟩, ⟨x, hx, hg x⟩]

/-- A function that shifts simplices by `v` induces a map of filtered realizations of degree `v`. -/
def shiftRealizationMap (f : X → Y) (hf : ∀ p, ∀ σ ∈ K p, σ.image f ∈ L (p + v)) :
    filteredRealization K hK ⟶ shiftFunctor v ⋙ filteredRealization L hL where
  app p := realizationHom f (hf p)
  naturality p q a := by
    have hmem : ∀ σ ∈ K p, σ.image f ∈ L (q + v) := fun σ hσ ↦ hf q σ (hK (leOfHom a) hσ)
    exact (realizationHom_comp (image_id_mem_of_le K hK (leOfHom a)) (hf q) hmem rfl).trans
      (realizationHom_comp (hf p)
        (image_id_mem_of_le L hL (add_le_add_left (leOfHom a) v)) hmem rfl).symm

variable (C : Type v) [Category.{w} C] [Limits.HasCoproducts.{u} C]
  [Preadditive C] [CategoryWithHomology C] (R : C) (i : ℕ)

/-- The morphism of degree `v` of persistent homology modules induced by a `v`-simplicial
multivalued map (Proposition 3.3 of arXiv:1207.3885). -/
def multivaluedHomologyMap (hS : ∀ x, ∃ y, (x, y) ∈ S) (h : IsShiftSimplicial S K L v) :
    persistentHomology K hK C R i ⟶ shiftFunctor v ⋙ persistentHomology L hL C R i :=
  Functor.whiskerRight (shiftRealizationMap hK hL (fun x ↦ (hS x).choose)
    (h.image_mem fun x ↦ (hS x).choose_spec)) ((singularHomologyFunctor C i).obj R)

/-- Every function subordinate to a multivalued map induces the same morphism in homology
(Proposition 3.3 of arXiv:1207.3885). -/
theorem multivaluedHomologyMap_eq (hS : ∀ x, ∃ y, (x, y) ∈ S) (h : IsShiftSimplicial S K L v)
    {f : X → Y} (hf : ∀ x, (x, f x) ∈ S) :
    multivaluedHomologyMap hK hL C R i hS h =
      Functor.whiskerRight (shiftRealizationMap hK hL f (h.image_mem hf))
        ((singularHomologyFunctor C i).obj R) := by
  ext p
  exact homologyMap_realizationHom_eq C R i _ _
    (h.image_union_mem (fun x ↦ (hS x).choose_spec) hf p)

/-- A multivalued map contained in a `v`-simplicial one induces the same morphism in homology
(Proposition 3.4 of arXiv:1207.3885). -/
theorem multivaluedHomologyMap_mono (hS : ∀ x, ∃ y, (x, y) ∈ S) (hS' : ∀ x, ∃ y, (x, y) ∈ S')
    (h : IsShiftSimplicial S K L v) (hSS' : S' ⊆ S) :
    multivaluedHomologyMap hK hL C R i hS' (h.mono hSS') =
      multivaluedHomologyMap hK hL C R i hS h :=
  (multivaluedHomologyMap_eq hK hL C R i hS h fun x ↦ hSS' (hS' x).choose_spec).symm

theorem exists_mem_multivaluedComp (hS : ∀ x, ∃ y, (x, y) ∈ S) (hT : ∀ y, ∃ z, (y, z) ∈ T) (x : X) :
    ∃ z, (x, z) ∈ multivaluedComp S T := by
  obtain ⟨y, hy⟩ := hS x
  obtain ⟨z, hz⟩ := hT y
  exact ⟨z, y, hy, hz⟩

/-- The morphism induced by a composite of multivalued maps is the composite of the induced
morphisms (Proposition 3.5 of arXiv:1207.3885). -/
theorem multivaluedHomologyMap_comp (hS : ∀ x, ∃ y, (x, y) ∈ S) (hT : ∀ y, ∃ z, (y, z) ∈ T)
    (h : IsShiftSimplicial S K L v) (h' : IsShiftSimplicial T L M w') (p : P) :
    (multivaluedHomologyMap hK hL C R i hS h).app p ≫
        (multivaluedHomologyMap hL hM C R i hT h').app (p + v) =
      (multivaluedHomologyMap hK hM C R i (exists_mem_multivaluedComp hS hT) (h.comp h')).app p ≫
        (persistentHomology M hM C R i).map (homOfLE (add_assoc p v w').symm.le) := by
  have hc (x : X) : (x, (hT (hS x).choose).choose) ∈ multivaluedComp S T :=
    ⟨_, (hS x).choose_spec, (hT _).choose_spec⟩
  rw [multivaluedHomologyMap_eq hK hM C R i _ (h.comp h') hc]
  let H := (singularHomologyFunctor C i).obj R
  refine (H.map_comp _ _).symm.trans (Eq.trans ?_ (H.map_comp _ _))
  have hmem : ∀ σ ∈ K p,
      σ.image ((fun y ↦ (hT y).choose) ∘ fun x ↦ (hS x).choose) ∈ M (p + v + w') :=
    fun σ hσ ↦ by
      have h0 := (h.comp h').image_mem hc p σ hσ
      rwa [← add_assoc] at h0
  exact congrArg H.map ((realizationHom_comp _ _ hmem rfl).trans
    (realizationHom_comp ((h.comp h').image_mem hc p)
      (image_id_mem_of_le M hM (add_assoc p v w').symm.le) hmem rfl).symm)

/-- A function `f` and a function `g` that shift simplices by `v`, such that `σ ∪ g(f(σ))` is a
simplex at the scale `p + v + v` for every simplex `σ` at the scale `p`: the composite of the
induced morphisms is the structure map. -/
theorem homologyMap_comp_eq_map (hv : 0 ≤ v) {f : X → Y} {g : Y → X}
    (hf : ∀ p, ∀ σ ∈ K p, σ.image f ∈ L (p + v)) (hg : ∀ p, ∀ σ ∈ L p, σ.image g ∈ K (p + v))
    (hgf : ∀ p, ∀ σ ∈ K p, σ.image (g ∘ f) ∪ σ ∈ K (p + v + v)) (p : P) :
    (Functor.whiskerRight (shiftRealizationMap hK hL f hf)
      ((singularHomologyFunctor C i).obj R)).app
        p ≫ (Functor.whiskerRight (shiftRealizationMap hL hK g hg)
          ((singularHomologyFunctor C i).obj R)).app (p + v) =
      (persistentHomology K hK C R i).map
        (homOfLE ((le_add_of_nonneg_right hv).trans (le_add_of_nonneg_right hv))) := by
  let H := (singularHomologyFunctor C i).obj R
  refine (H.map_comp _ _).symm.trans ?_
  have hmem : ∀ σ ∈ K p, σ.image (g ∘ f) ∈ K (p + v + v) := fun σ hσ ↦ by
    rw [← Finset.image_image]
    exact hg _ _ (hf _ _ hσ)
  refine (congrArg H.map (realizationHom_comp (hf p) (hg (p + v)) hmem rfl)).trans ?_
  refine homologyMap_realizationHom_eq C R i _ _ fun σ hσ ↦ ?_
  rw [Finset.image_id]
  exact hgf p σ hσ

/-- A correspondence that is `v`-simplicial in both directions gives a `v`-interleaving of
persistent homology modules (Proposition 4.2 of arXiv:1207.3885). -/
def interleavingOfCorrespondence (hS : IsCorrespondence S) (hv : 0 ≤ v)
    (h : IsShiftSimplicial S K L v) (h' : IsShiftSimplicial (Prod.swap ⁻¹' S) L K v) :
    Interleaving (persistentHomology K hK C R i) (persistentHomology L hL C R i) hv :=
  Interleaving.ofNatTransPair hv
    (multivaluedHomologyMap hK hL C R i (S := S) hS.exists_right h)
    (multivaluedHomologyMap hL hK C R i (S := Prod.swap ⁻¹' S) hS.exists_left h')
    (homologyMap_comp_eq_map hK hL C R i hv _ _ fun p σ hσ ↦
      h' (p + v) _ (h.image_mem (fun x ↦ (hS.exists_right x).choose_spec) p σ hσ) _
        (((K p).isRelLowerSet_faces hσ).1.mono Finset.subset_union_right) fun x hx ↦ by
          rcases Finset.mem_union.mp hx with hx | hx
          · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
            exact ⟨_, Finset.mem_image_of_mem _ ha, (hS.exists_left _).choose_spec⟩
          · exact ⟨_, Finset.mem_image_of_mem _ hx, (hS.exists_right x).choose_spec⟩)
    (homologyMap_comp_eq_map hL hK C R i hv _ _ fun p σ hσ ↦
      h (p + v) _ (h'.image_mem (fun y ↦ (hS.exists_left y).choose_spec) p σ hσ) _
        (((L p).isRelLowerSet_faces hσ).1.mono Finset.subset_union_right) fun y hy ↦ by
          rcases Finset.mem_union.mp hy with hy | hy
          · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy
            exact ⟨_, Finset.mem_image_of_mem _ ha, (hS.exists_right _).choose_spec⟩
          · exact ⟨_, Finset.mem_image_of_mem _ hy, (hS.exists_left y).choose_spec⟩)

end Multivalued

end TopComb.Persistence
