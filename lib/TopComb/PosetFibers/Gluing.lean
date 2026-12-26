module

public import TopComb.Homotopy.AttachEquiv
public import TopComb.Morse.CellAttachment
public import TopComb.Nerve.MappingCylinder

/-!
# Gluing complexes along null-homotopic subcomplexes

Let a simplicial complex be the union of two subcomplexes `A` and `Z` that meet in `L`. If the
inclusion of `L` into `Z` is changed by a homotopy, or if `Z` is replaced by a homotopy equivalent
complex, the homotopy type of the union does not change. This file states this property of
cofibrations for simplicial complexes, where the pieces may lie in different sets of vertices.

* `TopComb.Nerve.polyMap φ h`: the map of polyhedra given by an injective map `φ` of the vertices.
* `TopComb.isPushout_poly_sup`: the polyhedron of the union of two complexes is a pushout.
* `TopComb.exists_homotopyEquiv_sup`: let `L ⊆ A` be complexes with copies in two complexes
  `A ∪ Z` and `A ∪ Z'`, such that `A ∩ Z = L = A ∩ Z'`. If `e : |Z| ≃ₕ |Z'|` is a homotopy
  equivalence that is compatible with the inclusions of `L` up to homotopy, then
  `|A ∪ Z| ≃ₕ |A ∪ Z'|` by an extension of `e`.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Set Topology
open AbstractSimplicialComplex PreAbstractSimplicialComplex TauCeti
open scoped ContinuousMap

universe u

namespace TopComb

namespace Nerve

variable {α β γ : Type*} [DecidableEq β] [DecidableEq γ]

/-- The map of polyhedra `|L| → |Z|` given by an injective map `φ` of the vertices that maps the
complex `L` into `Z`. -/
def polyMap {L : PreAbstractSimplicialComplex α} {Z : PreAbstractSimplicialComplex β} (φ : α ↪ β)
    (h : L.map φ ≤ Z) : C(Poly L, Poly Z) :=
  (polyInclusion h).comp (relabelHomeomorph L φ)

/-- The barycentric coordinates of the image of a point under `TopComb.Nerve.polyMap`. -/
theorem polyMap_val {L : PreAbstractSimplicialComplex α} {Z : PreAbstractSimplicialComplex β}
    (φ : α ↪ β) (h : L.map φ ≤ Z) (x : Poly L) :
    (polyMap φ h x).1.1 = Finsupp.mapDomain φ x.1.1 :=
  PreAbstractSimplicialComplex.relabelingHomeomorph_val _ _ _ _ _

theorem poly_ext {L : PreAbstractSimplicialComplex α} {x y : Poly L} (h : x.1.1 = y.1.1) :
    x = y :=
  Subtype.ext (Subtype.ext h)

theorem support_polyMap {L : PreAbstractSimplicialComplex α} {Z : PreAbstractSimplicialComplex β}
    (φ : α ↪ β) (h : L.map φ ≤ Z) (x : Poly L) :
    (polyMap φ h x).1.1.support = x.1.1.support.image φ := by
  rw [polyMap_val, Finsupp.mapDomain_support_of_injective φ.injective]

theorem polyMap_injective {L : PreAbstractSimplicialComplex α}
    {Z : PreAbstractSimplicialComplex β} (φ : α ↪ β) (h : L.map φ ≤ Z) :
    Function.Injective (polyMap φ h) := fun x y hxy => by
  refine poly_ext (Finsupp.mapDomain_injective φ.injective ?_)
  rw [← polyMap_val φ h, ← polyMap_val φ h, hxy]

/-- The image of the polyhedron of `L` in the polyhedron of `Z` consists of the points whose
support is a face of the image of `L`. -/
theorem range_polyMap {L : PreAbstractSimplicialComplex α} {Z : PreAbstractSimplicialComplex β}
    (φ : α ↪ β) (h : L.map φ ≤ Z) :
    range (polyMap φ h) = {z | z.1.1.support ∈ L.map φ} := by
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    change (polyMap φ h x).1.1.support ∈ L.map φ
    rw [support_polyMap]
    exact mem_map_iff.2 ⟨_, x.2, rfl⟩
  · intro hz
    exact ⟨(relabelHomeomorph L φ).symm ⟨z.1, hz⟩, Subtype.ext <| by
      change ((relabelHomeomorph L φ) ((relabelHomeomorph L φ).symm ⟨z.1, hz⟩)).1 = z.1
      rw [Homeomorph.apply_symm_apply]⟩

theorem isClosedEmbedding_polyMap {L : PreAbstractSimplicialComplex α}
    {Z : PreAbstractSimplicialComplex β} (φ : α ↪ β) (h : L.map φ ≤ Z) :
    IsClosedEmbedding (polyMap φ h) :=
  (IsClosedEmbedding.inclusion (poly_mono _ h)
    ((isClosed_poly_top _).preimage continuous_subtype_val)).comp
    (relabelHomeomorph L φ).isClosedEmbedding

theorem polyMap_polyMap {L : PreAbstractSimplicialComplex α} {Z : PreAbstractSimplicialComplex β}
    {W : PreAbstractSimplicialComplex γ} (φ : α ↪ β) (ψ : β ↪ γ) (χ : α ↪ γ) (h : L.map φ ≤ Z)
    (h' : Z.map ψ ≤ W) (h'' : L.map χ ≤ W) (hχ : ∀ a, ψ (φ a) = χ a) (x : Poly L) :
    polyMap ψ h' (polyMap φ h x) = polyMap χ h'' x := by
  refine poly_ext ?_
  rw [polyMap_val, polyMap_val, polyMap_val, ← Finsupp.mapDomain_comp]
  exact congrArg (fun g => Finsupp.mapDomain g x.1.1) (funext hχ)

end Nerve

open Nerve

variable {α ι κ : Type u} [DecidableEq α] [DecidableEq ι] [DecidableEq κ]

theorem map_embedding_refl (L : PreAbstractSimplicialComplex α) :
    L.map (Function.Embedding.refl α) = L := by
  refine SetLike.ext fun s => ?_
  simp only [mem_map_iff, Function.Embedding.coe_refl, Finset.image_id, exists_eq_right]

theorem map_refl_le {L A : PreAbstractSimplicialComplex α} (h : L ≤ A) :
    L.map (Function.Embedding.refl α) ≤ A :=
  (map_embedding_refl L).trans_le h

/-- A complex that is the union of a copy of `A` and a subcomplex `Z` which meet in a copy of `L` is
a pushout. -/
theorem isPushout_poly_sup {A L : PreAbstractSimplicialComplex α}
    {Z : PreAbstractSimplicialComplex ι} (hL : L ≤ A) (φ : α ↪ ι) (hZ : A.map φ ⊓ Z = L.map φ) :
    IsPushout (TopCat.ofHom (polyMap (Function.Embedding.refl α) (map_refl_le hL)))
      (TopCat.ofHom (polyMap φ (hZ ▸ inf_le_right : L.map φ ≤ Z)))
      (TopCat.ofHom (polyMap φ (le_sup_left : A.map φ ≤ A.map φ ⊔ Z)))
      (TopCat.ofHom (polyMap (Function.Embedding.refl ι)
        (map_refl_le (le_sup_right : Z ≤ A.map φ ⊔ Z)))) := by
  have hLZ : L.map φ ≤ Z := hZ ▸ inf_le_right
  have hLAZ : L.map φ ≤ A.map φ ⊔ Z := hLZ.trans le_sup_right
  refine isPushout_of_isClosedMap ?_ (isClosedEmbedding_polyMap _ _)
    (isClosedEmbedding_polyMap _ _).isClosedMap ?_ ?_
    fun b b' h => Or.inl (polyMap_injective _ _ h)
  · refine TopCat.hom_ext (ContinuousMap.ext fun x => ?_)
    exact (polyMap_polyMap (.refl α) φ φ (map_refl_le hL) le_sup_left hLAZ (fun _ => rfl) x).trans
      (polyMap_polyMap φ (.refl ι) φ hLZ (map_refl_le le_sup_right) hLAZ (fun _ => rfl) x).symm
  · refine eq_univ_of_forall fun z => ?_
    rcases z.2 with h | h
    · refine Or.inr ?_
      change z ∈ range (polyMap φ _)
      rw [range_polyMap]
      exact h
    · refine Or.inl ?_
      change z ∈ range (polyMap _ _)
      rw [range_polyMap]
      exact mem_map_iff.2 ⟨_, h, by rw [Function.Embedding.coe_refl, Finset.image_id]⟩
  · intro b y h
    have h' : (polyMap φ (le_sup_left : A.map φ ≤ A.map φ ⊔ Z) b).1.1 = y.1.1 := by
      have := congrArg (fun z => z.1.1) h
      refine this.trans ((polyMap_val _ _ _).trans ?_)
      exact Finsupp.mapDomain_id
    have hy : y.1.1.support ∈ A.map φ := by
      rw [← h', support_polyMap]
      exact mem_map_iff.2 ⟨_, b.2, rfl⟩
    have hyL : y.1.1.support ∈ L.map φ := hZ ▸ (⟨hy, y.2⟩ : y.1.1.support ∈ A.map φ ⊓ Z)
    obtain ⟨l, hl⟩ : y ∈ range (polyMap φ hLZ) := by
      rw [range_polyMap]
      exact hyL
    refine ⟨l, ?_⟩
    refine polyMap_injective φ (le_sup_left : A.map φ ≤ A.map φ ⊔ Z) (poly_ext ?_)
    rw [h', ← hl]
    exact (congrArg (fun z => z.1.1) (polyMap_polyMap (.refl α) φ φ (map_refl_le hL) le_sup_left
      hLAZ (fun _ => rfl) l)).trans ((polyMap_val _ _ _).trans (polyMap_val _ _ _).symm)

/-- **Gluing along homotopic inclusions.** Let `L ⊆ A` be complexes on a set of vertices `α`, let
`φ` and `φ'` be injective maps of `α` into the vertices of complexes `Z` and `Z'`, and suppose that
`φ(A) ∩ Z = φ(L)` and `φ'(A) ∩ Z' = φ'(L)`. If `e : |Z| ≃ₕ |Z'|` is a homotopy equivalence such that
`e ∘ φ` and `φ'` are homotopic maps on `|L|`, then `e` extends to a homotopy equivalence of
`φ(A) ∪ Z` and `φ'(A) ∪ Z'`. The complexes may be infinite. -/
theorem exists_homotopyEquiv_sup {A L : PreAbstractSimplicialComplex α}
    {Z : PreAbstractSimplicialComplex ι} {Z' : PreAbstractSimplicialComplex κ} (hL : L ≤ A)
    (φ : α ↪ ι) (φ' : α ↪ κ) (hZ : A.map φ ⊓ Z = L.map φ) (hZ' : A.map φ' ⊓ Z' = L.map φ')
    (e : Poly Z ≃ₕ Poly Z')
    (he : (e.toFun.comp (polyMap φ (hZ ▸ inf_le_right : L.map φ ≤ Z))).Homotopic
      (polyMap φ' (hZ' ▸ inf_le_right : L.map φ' ≤ Z'))) :
    ∃ E : Poly (A.map φ ⊔ Z) ≃ₕ Poly (A.map φ' ⊔ Z'), ∀ z,
      E (polyInclusion le_sup_right z) = polyInclusion le_sup_right (e z) := by
  obtain ⟨E, hE⟩ := exists_homotopyEquiv_attach_of_homotopic (isPushout_poly_sup hL φ hZ)
    (isPushout_poly_sup hL φ' hZ') (isClosedEmbedding_polyMap _ _).isEmbedding (by
      change HasHomotopyExtensionProperty (range (polyMap (.refl α) (map_refl_le hL)))
      rw [range_polyMap]
      rw [map_embedding_refl]
      exact hasHomotopyExtensionProperty_support_mem L A) e he
  have hincl {β : Type u} [DecidableEq β] {M N : PreAbstractSimplicialComplex β} (h : M ≤ N)
      (z : Poly M) : polyMap (.refl β) (map_refl_le h) z = polyInclusion h z :=
    poly_ext ((polyMap_val _ _ _).trans Finsupp.mapDomain_id)
  refine ⟨E, fun z => ?_⟩
  rw [← hincl, ← hincl]
  exact hE z

/-- The existence statement of `TopComb.exists_homotopyEquiv_sup`. -/
theorem nonempty_homotopyEquiv_sup {A L : PreAbstractSimplicialComplex α}
    {Z : PreAbstractSimplicialComplex ι} {Z' : PreAbstractSimplicialComplex κ} (hL : L ≤ A)
    (φ : α ↪ ι) (φ' : α ↪ κ) (hZ : A.map φ ⊓ Z = L.map φ) (hZ' : A.map φ' ⊓ Z' = L.map φ')
    (e : Poly Z ≃ₕ Poly Z')
    (he : (e.toFun.comp (polyMap φ (hZ ▸ inf_le_right : L.map φ ≤ Z))).Homotopic
      (polyMap φ' (hZ' ▸ inf_le_right : L.map φ' ≤ Z'))) :
    Nonempty (Poly (A.map φ ⊔ Z) ≃ₕ Poly (A.map φ' ⊔ Z')) :=
  have ⟨E, _⟩ := exists_homotopyEquiv_sup hL φ φ' hZ hZ' e he
  ⟨E⟩

end TopComb
