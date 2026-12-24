module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Homology.HomologicalComplex
public import TopComb.Graph.LoopGraphCat
public import TopComb.Simplicial.CategoricalProduct
public import TopComb.Trisp.Map

/-!
# Chapter 4, Section 1: The notion of a category

D. N. Kozlov, *Combinatorial Algebraic Topology*, Section 4.1, Examples 4.11–4.15, pp. 62–63.

The categories of these examples:

* **Graphs** is `LoopGraphCat`: graphs are symmetric relations, so loops are allowed;
* **ASC** is `SimplicialComplexCat`: a complex is an `AbstractSimplicialComplex` on its type of
  vertices;
* **TriSp** and **RTS** are the full subcategories `TriSp` and `RTS` of the category of simplicial
  sets: a trisp is a simplicial set in which faces of nondegenerate simplices are nondegenerate, a
  regular trisp is a nonsingular simplicial set. Trisps given by gluing data and trisp maps are
  `GluingData` and `GluingData.TrispMap`.
* **R-CCom** is Mathlib's category of chain complexes of `R`-modules, graded by `ℕ`.
-/

@[expose] public section

open TopComb CategoryTheory PreAbstractSimplicialComplex
open scoped Simplicial

namespace CombinatorialAlgebraicTopology

universe u

/-- **Example 4.11** (p. 62), the category of graphs, **Graphs**: the objects are the graphs, with
loops allowed, the morphisms are the graph homomorphisms, and two graphs are isomorphic in the
category if and only if they are isomorphic as graphs. -/
theorem example_4_11 {V W : Type u} (G : LoopGraph V) (H : LoopGraph W) :
    (∀ φ : V → W, (∃ f : LoopGraphCat.of V G ⟶ .of W H, ⇑(LoopGraphCat.hom f) = φ) ↔
      ∀ a b, G.Adj a b → H.Adj (φ a) (φ b)) ∧
    (Nonempty (LoopGraphCat.of V G ≅ .of W H) ↔ Nonempty (G.Iso H)) :=
  ⟨fun φ => ⟨by rintro ⟨f, rfl⟩ a b h; exact (LoopGraphCat.hom f).map_rel h,
    fun h => ⟨LoopGraphCat.ofHom ⟨φ, h _ _⟩, rfl⟩⟩, LoopGraphCat.nonempty_iso_iff⟩

/-- **Example 4.12** (p. 62), the category of abstract simplicial complexes, **ASC**: the morphisms
are the maps of vertices that send simplices to simplices, and two complexes are isomorphic in the
category if and only if they are isomorphic as abstract simplicial complexes. -/
theorem example_4_12 {V W : Type u} [DecidableEq W] (K : AbstractSimplicialComplex V)
    (L : AbstractSimplicialComplex W) :
    (∀ φ : V → W, (∃ f : SimplicialComplexCat.of V K ⟶ .of W L,
      SimplicialComplexCat.vertexMap f = φ) ↔ ∀ σ ∈ K, σ.image φ ∈ L) ∧
    (Nonempty (SimplicialComplexCat.of V K ≅ .of W L) ↔
      ∃ e : V ≃ W, ∀ σ : Finset V, σ.map e.toEmbedding ∈ L ↔ σ ∈ K) := by
  refine ⟨fun φ => ⟨?_, fun h => ⟨@SimplicialComplexCat.ofMap (.of V K) (.of W L) ‹_› φ h, rfl⟩⟩,
    SimplicialComplexCat.nonempty_iso_iff⟩
  rintro ⟨f, rfl⟩ σ hσ
  exact @SimplicialComplexCat.image_mem (.of V K) (.of W L) ‹_› f σ hσ

/-- The category **TriSp** of trisps: the full subcategory of the simplicial sets in which every
face of a nondegenerate simplex is nondegenerate. -/
abbrev TriSp : Type (u + 1) := ObjectProperty.FullSubcategory fun X : SSet.{u} => IsTrisp X

/-- The trisp with given gluing data as an object of **TriSp**. -/
noncomputable abbrev triSpOf (S : GluingData.{u}) : TriSp.{u} := ⟨S.toSSet, inferInstance⟩

/-- **Example 4.13** (p. 62), the category of trisps, **TriSp**: the morphisms are the trisp maps,
and isomorphisms of trisps are isomorphisms of their gluing data. -/
theorem example_4_13 (S T : GluingData.{u}) :
    (∃ e : (GluingData.TrispMap S T) ≃ (triSpOf S ⟶ triSpOf T), ∀ F, (e F).hom = F.toHom) ∧
    (Nonempty (triSpOf S ≅ triSpOf T) ↔ Nonempty (S ≅ T)) := by
  refine ⟨⟨(GluingData.TrispMap.equivHom S T).trans
    ⟨fun f => ObjectProperty.homMk f, fun f => f.hom, fun _ => rfl, fun _ => rfl⟩,
    fun _ => rfl⟩, ?_, ?_⟩
  · rintro ⟨e⟩
    let e' : S.toSSet ≅ T.toSSet := (ObjectProperty.ι _).mapIso e
    obtain ⟨φ, -⟩ := GluingData.TrispMap.exists_iso_of_inverse
      (F := (GluingData.TrispMap.equivHom S T).symm e'.hom)
      (G := (GluingData.TrispMap.equivHom T S).symm e'.inv)
      (GluingData.TrispMap.toHom_injective (by
        rw [GluingData.TrispMap.toHom_comp, GluingData.TrispMap.toHom_id]
        exact (congrArg₂ _ ((GluingData.TrispMap.equivHom S T).apply_symm_apply _)
          ((GluingData.TrispMap.equivHom T S).apply_symm_apply _)).trans e'.hom_inv_id))
      (GluingData.TrispMap.toHom_injective (by
        rw [GluingData.TrispMap.toHom_comp, GluingData.TrispMap.toHom_id]
        exact (congrArg₂ _ ((GluingData.TrispMap.equivHom T S).apply_symm_apply _)
          ((GluingData.TrispMap.equivHom S T).apply_symm_apply _)).trans e'.inv_hom_id))
    exact ⟨φ⟩
  · rintro ⟨φ⟩
    exact ⟨ObjectProperty.isoMk _ (GluingData.toSSetFunctor.mapIso φ)⟩

/-- The category **RTS** of regular trisps: the full subcategory of the nonsingular simplicial
sets. -/
abbrev RTS : Type (u + 1) := ObjectProperty.FullSubcategory fun X : SSet.{u} => X.Nonsingular

/-- **Example 4.14** (p. 63), the category of regular trisps, **RTS**: the objects are the trisps
whose simplices have distinct vertices, and the morphisms are all trisp maps between them, so
**RTS** is a full subcategory of **TriSp**. -/
theorem example_4_14 :
    (∀ X : SSet.{u}, X.Nonsingular ↔ ∀ (n : ℕ) (x : X _⦋n⦌), x ∈ X.nonDegenerate n →
      Function.Injective (vertexAt x)) ∧
    ∃ F : RTS.{u} ⥤ TriSp.{u}, F.Full ∧ F.Faithful ∧ ∀ X, (F.obj X).obj = X.obj :=
  ⟨fun _ => nonsingular_iff_injective_vertexAt,
    ObjectProperty.ιOfLE fun _ h => @IsTrisp.of_nonsingular _ h, inferInstance, inferInstance,
    fun _ => rfl⟩

/-- **Example 4.15** (p. 63), the category of chain complexes of `R`-modules, **R-CCom**: the
morphisms are the families of linear maps that commute with the differentials. -/
theorem example_4_15 {R : Type u} [Ring R] (C D : ChainComplex (ModuleCat.{u} R) ℕ)
    (f : ∀ n, C.X n ⟶ D.X n) :
    (∃ φ : C ⟶ D, ∀ n, φ.f n = f n) ↔ ∀ n, f (n + 1) ≫ D.d (n + 1) n = C.d (n + 1) n ≫ f n := by
  constructor
  · rintro ⟨φ, hφ⟩ n
    rw [← hφ, ← hφ, φ.comm]
  · intro h
    refine ⟨⟨f, ?_⟩, fun _ => rfl⟩
    rintro i j rfl
    exact h j

end CombinatorialAlgebraicTopology
