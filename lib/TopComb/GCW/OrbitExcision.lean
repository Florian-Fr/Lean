module

public import TopComb.GCW.OrbitChart

/-!
# Excision for a family of characteristic maps

Suppose a map of pairs embeds the complement of the subspace onto the
corresponding complement in the target. Compatible open thickenings with
deformations give an isomorphism on relative homology, regardless of
identifications made at the boundary.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Set Topology unitInterval

namespace TopComb.OrbitExcision

open RelativeSuspension

variable {X Y : TopCat.{0}} {A U : Set X} {B V : Set Y}
  {C : Type 1} [Category.{0} C] [HasCoproducts.{0} C] [Abelian C] (R : C) (n : ℕ)

/-- Enlarge the subspace of a pair. -/
def enlarge (h : A ⊆ U) : TopPair.ofSubset A ⟶ TopPair.ofSubset U :=
  TopPair.ofSubsetMap (𝟙 X) (fun _ ha ↦ h ha)

/-- A homotopy fixing the smaller set and pushing the larger set into it. -/
theorem isIso_enlarge (h : A ⊆ U) (move : C(I × X, X)) (h0 : ∀ x, move (0, x) = x)
    (hfix : ∀ t, ∀ x ∈ A, move (t, x) = x) (hm : ∀ t, ∀ x ∈ U, move (t, x) ∈ U)
    (h1 : ∀ x ∈ U, move (1, x) ∈ A) :
    IsIso (TopPair.singularHomologyMap (enlarge h) R n) := by
  let ρ : X ⟶ X := TopCat.ofHom ⟨fun x ↦ move (1, x), by fun_prop⟩
  let H : (TopCat.Hom.hom (𝟙 X)).Homotopy ρ.hom :=
    { toFun := move
      continuous_toFun := move.continuous
      map_zero_left := h0
      map_one_left := fun _ ↦ rfl }
  exact TopPair.isIso_singularHomologyMap_ofSubsetMap_id_of_homotopy
    (ρ := ρ) _ H (fun t x hx ↦ (hfix t x hx).symm ▸ hx) hm (fun x hx ↦ h1 x hx) R n

/-- An embedding covering the complement of the old subspace suffices for
excision after thickening. -/
theorem isIso_open (f : X ⟶ Y) (h : MapsTo f U V) (hB : IsClosed B)
    (hV : IsOpen V) (hb : B ⊆ V) (he : IsEmbedding f) (hc : Bᶜ ⊆ range f)
    (hp : ∀ x, f x ∈ V → x ∈ U) :
    IsIso (TopPair.singularHomologyMap (subsetMap f h) R n) := by
  refine TopPair.isIso_singularHomologyMap_of_open_cover R _ he ?_
    (fun i : Bool ↦ bif i then V else Bᶜ) ?_ ?_ ?_ n
  · intro x hx
    rw [TopPair.range_ofSubset_map] at hx ⊢
    exact hp x hx
  · rintro (_ | _)
    exacts [hB.isOpen_compl, hV]
  · refine eq_univ_of_forall fun y ↦ mem_iUnion.2 ?_
    by_cases hy : y ∈ B
    exacts [⟨true, hb hy⟩, ⟨false, hy⟩]
  · rintro (_ | _)
    · exact Or.inr hc
    · left
      rw [TopPair.range_ofSubset_map]
      exact Subset.rfl

/-- Relative excision through compatible open neighbourhoods. -/
theorem isIso_relative (f : X ⟶ Y) (h : MapsTo f A B) (hA : IsClosed A) (hB : IsClosed B)
    (hU : IsOpen U) (hV : IsOpen V) (ha : A ⊆ U) (hb : B ⊆ V)
    (he : IsEmbedding (fun x : ↥Aᶜ ↦ f x.val)) (hc : Bᶜ ⊆ f '' Aᶜ)
    (hp : ∀ x, f x ∈ V ↔ x ∈ U)
    (hi : IsIso (TopPair.singularHomologyMap (enlarge ha) R n))
    (hj : IsIso (TopPair.singularHomologyMap (enlarge hb) R n)) :
    IsIso (TopPair.singularHomologyMap (subsetMap f h) R n) := by
  let i : TopCat.of ↥Aᶜ ⟶ X := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  let D : Set (↥Aᶜ) := Subtype.val ⁻¹' U
  let j := subsetMap i (Q := D) (Q' := U) (fun _ hx ↦ hx)
  let g := subsetMap f (Q := U) (Q' := V) (fun x hx ↦ (hp x).2 hx)
  have h1 : IsIso (TopPair.singularHomologyMap j R n) :=
    isIso_open R n i _ hA hU ha IsEmbedding.subtypeVal (fun x hx ↦ ⟨⟨x, hx⟩, rfl⟩)
      (fun _ hx ↦ hx)
  have h2 : IsIso (TopPair.singularHomologyMap (j ≫ g) R n) := by
    let e := subsetMap (i ≫ f) (Q := D) (Q' := V) (fun x hx ↦ (hp x.1).2 hx)
    rw [show j ≫ g = e from TopPair.hom_ext_of_fst _ rfl]
    apply isIso_open R n (i ≫ f) _ hB hV hb he
    · rintro y hy
      obtain ⟨x, hx, rfl⟩ := hc hy
      exact ⟨⟨x, hx⟩, rfl⟩
    · exact fun x hx ↦ (hp x.1).1 hx
  rw [TopPair.singularHomologyMap_comp] at h2
  have h3 := (isIso_comp_left_iff _ _).1 h2
  have hs : subsetMap f h ≫ enlarge hb = enlarge ha ≫ g := by
    apply TopPair.hom_ext_of_fst
    erw [TopPair.Hom.fst_comp, TopPair.Hom.fst_comp, enlarge, enlarge,
      TopPair.ofSubsetMap_fst, TopPair.ofSubsetMap_fst]
    rfl
  apply (isIso_comp_right_iff _ (TopPair.singularHomologyMap (enlarge hb) R n)).1
  rw [← TopPair.singularHomologyMap_comp, hs, TopPair.singularHomologyMap_comp]
  infer_instance

end TopComb.OrbitExcision
