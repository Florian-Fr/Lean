module

public import TopComb.Nerve.MappingCylinder
public import TopComb.Nerve.TwoOutOfThree
public import TopComb.Nerve.Stable
public import PaperLib.AlgebraicTopology.SimplicialComplex.OrderComplexHomotopy
public import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Homeomorph
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Homotopy
public import TauCeti.Order.Chain

/-!
# The fiber lemma

* `TopComb.Nerve.exists_homotopyEquiv_orderComplexMap`: **the fiber lemma** (McCord, Quillen;
  Theorem 1.1 of arXiv:1005.0538): if `f : P →o Q` is a monotone map from an arbitrary poset to a
  finite poset and the order complex of `f⁻¹(U_y) = {x | f x ≤ y}` is contractible for every
  `y`, then the induced map of order complexes is a homotopy equivalence.
* `TopComb.Nerve.exists_homotopyEquiv_realizationMap_of_contractible_preimage`: **the simplicial
  fiber lemma** (the homotopy-equivalence part of Theorem 4.2 of arXiv:1005.0538): a simplicial
  map `φ : K → L` of finite complexes such that the preimage of every closed simplex of `L` is
  contractible induces a homotopy equivalence `|K| → |L|`. The preimage of the simplex `τ` is the
  full subcomplex `TopComb.Nerve.fullSub K (φ ⁻¹' τ)`.
* `TopComb.Nerve.nonempty_homotopyEquiv_of_contractible_preimage`: the same for finite
  precomplexes, as a homotopy equivalence of polyhedra.
* `TopComb.Nerve.stablyEquiv_of_contractible_preimage`: the stable form. Under the same
  hypotheses `K * M` and `L * M` have homotopy equivalent polyhedra for every finite `M`, since
  `φ * id` again has contractible preimages: the preimage of `τ ⊔ λ` is a cone if `λ` is nonempty
  and the preimage of `τ` otherwise.

The poset version follows Barmak's proof (arXiv:1005.0538, §3). In the non-Hausdorff mapping
cylinder `B(f)`, the points of the finite poset `Q` are removed from the bottom up: the points
below a minimal one `y` form `f⁻¹(U_y)`, so the link of `y` is a join with a contractible complex;
this needs no finiteness of `P`. The inclusion of `Q` has the retraction `B(f) → Q`, `x ↦ f x` on
`P`, as homotopy inverse: its composite with the inclusion lies above the identity of `B(f)`.
(For finite `P`, `TopComb.Nerve.inclusionHomotopyEquiv_range_inr` removes the points of `P` from
the top down instead.) Both inclusions `|K(P)| ↪ |K(B(f))| ↩ |K(Q)|` are therefore homotopy
equivalences. Quillen's monotone homotopy lemma (`i ≤ j ∘ f`, from the vendored
`PaperLib.AbstractSimplicialComplex.orderComplexMap_homotopic_of_le`) and the two-out-of-three
property finish the proof.

The simplicial version applies the poset version to the face posets (the map `faceOrderHom φ`),
whose order complexes are the barycentric subdivisions. The fiber of the face poset map over `τ`
is the face poset of the preimage of `τ`, whose order complex is homeomorphic to the preimage. The
subdivision homeomorphisms commute with `φ` up to the straight-line homotopy: for a point of the
subdivision simplex of a chain with top face `σ`, both images lie in the closed simplex `φ σ`.
-/

@[expose] public section

noncomputable section

open AbstractSimplicialComplex PreAbstractSimplicialComplex TauCeti.AbstractSimplicialComplex
open TauCeti.PreAbstractSimplicialComplex.SimplicialMap TauCeti.SetLike
open scoped ContinuousMap

namespace TopComb.Nerve

/-! ### The fiber lemma for finite posets -/

section Poset

variable {P Q : Type*} [PartialOrder P] [PartialOrder Q] {f : P →o Q}

set_option quotPrecheck false in
/-- The order complex of the mapping cylinder, as a precomplex. -/
local notation "𝒦" f:max => (orderComplex (MappingCylinder f)).toPreAbstractSimplicialComplex

open MappingCylinder

theorem inl_lt_inr {x : P} {y : Q} : inl f x < inr f y ↔ f x ≤ y :=
  ⟨fun h => h.le, fun h => lt_of_le_of_ne h inl_ne_inr⟩

/-- **Removing the points of `P` from the top down.** The inclusion of the order complex of `Q`
into that of `Q ∪ A`, for `A ⊆ P`, is a homotopy equivalence (arXiv:1005.0538, proof of
Theorem 1.1, first half). -/
theorem inclusionHomotopyEquiv_range_inr [DecidableEq P] [DecidableEq Q] (A : Finset P) :
    InclusionHomotopyEquiv (fullSub (𝒦 f) (Set.range (inr f)))
      (fullSub (𝒦 f) (Set.range (inr f) ∪ inl f '' ↑A)) := by
  induction A using Finset.strongInduction with
  | H A ih =>
  rcases A.eq_empty_or_nonempty with rfl | hne
  · exact InclusionHomotopyEquiv.of_eq (by simp)
  obtain ⟨x, hx⟩ := Finset.exists_maximal hne
  set S : Set (MappingCylinder f) := Set.range (inr f) ∪ inl f '' ↑A with hS
  have hxS : inl f x ∈ S := Or.inr ⟨x, hx.prop, rfl⟩
  have hmemS : ∀ x', inl f x' ∈ S → x' ∈ A := by
    rintro x' (⟨y, hy⟩ | ⟨x'', hx'', hxx⟩)
    · exact absurd hy.symm inl_ne_inr
    · rw [(inl f).injective hxx] at hx''
      exact hx''
  have hdel : S \ {inl f x} = Set.range (inr f) ∪ inl f '' ↑(A.erase x) := by
    ext t
    rcases eq_inl_or_eq_inr t with ⟨x', rfl⟩ | ⟨y, rfl⟩
    · simp only [hS, Set.mem_sdiff, Set.mem_union, Set.mem_range, Set.mem_image,
        Finset.coe_erase, Set.mem_singleton_iff, (inl f).injective.eq_iff]
      constructor
      · rintro ⟨⟨y, hy⟩ | ⟨x'', hx'', rfl⟩, hne'⟩
        · exact absurd hy.symm inl_ne_inr
        · exact Or.inr ⟨x'', ⟨hx'', hne'⟩, rfl⟩
      · rintro (⟨y, hy⟩ | ⟨x'', ⟨hx'', hne'⟩, rfl⟩)
        · exact absurd hy.symm inl_ne_inr
        · exact ⟨Or.inr ⟨x'', hx'', rfl⟩, hne'⟩
    · simp only [hS, Set.mem_sdiff, Set.mem_union, Set.mem_range, Set.mem_singleton_iff]
      constructor
      · rintro ⟨h, -⟩
        exact Or.inl (h.elim id fun ⟨x'', _, hxy⟩ => absurd hxy inl_ne_inr)
      · rintro (h | ⟨x'', _, hxy⟩)
        · exact ⟨Or.inl h, fun h' => inl_ne_inr h'.symm⟩
        · exact absurd hxy inl_ne_inr
  -- The link of `x` is a cone with apex `f x`.
  have hcone : IsCone (fullSub (𝒦 f) {t | t ∈ S ∧ (t < inl f x ∨ inl f x < t)})
      (inr f (f x)) := by
    refine isCone_fullSub_orderComplex ⟨Or.inl ⟨_, rfl⟩, Or.inr (inl_lt_inr.2 le_rfl)⟩ ?_
    rintro t ⟨htS, hlt | hlt⟩
    · rcases eq_inl_or_eq_inr t with ⟨x', rfl⟩ | ⟨y, rfl⟩
      · exact Or.inl (inl_le_inr.2 (f.monotone ((inl f).le_iff_le.1 hlt.le)))
      · exact absurd hlt.le not_inr_le_inl
    · rcases eq_inl_or_eq_inr t with ⟨x', rfl⟩ | ⟨y, rfl⟩
      · have hlt' : x < x' := (inl f).lt_iff_lt.1 hlt
        exact absurd (hx.2 (hmemS x' htS) hlt'.le) (not_le_of_gt hlt')
      · exact Or.inr ((inr f).le_iff_le.2 (inl_lt_inr.1 hlt))
  have : ContractibleSpace (Poly (fullSub (𝒦 f) {t | t ∈ S ∧ (t < inl f x ∨ inl f x < t)})) :=
    contractibleSpace_poly_top_of_isCone hcone
  refine (ih _ (Finset.erase_ssubset hx.prop)).trans ?_
  rw [← hdel]
  exact inclusionHomotopyEquiv_fullSub_diff hxS

/-- The inclusion of the fiber `f⁻¹(U_y)` into the mapping cylinder. -/
def fiberEmbedding (f : P →o Q) (y : Q) : {x : P // f x ≤ y} ↪o MappingCylinder f :=
  (OrderEmbedding.subtype _).trans (inl f)

theorem range_fiberEmbedding (y : Q) :
    Set.range (fiberEmbedding f y) = inl f '' {x | f x ≤ y} := by
  ext t
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x.1, x.2, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩

/-- A point `inr y` of `range inl ∪ inr '' A` comes from `A`. -/
theorem mem_of_inr_mem_range_inl_union {A : Finset Q} {y : Q}
    (h : inr f y ∈ Set.range (inl f) ∪ inr f '' ↑A) : y ∈ A := by
  rcases h with ⟨x, hx⟩ | ⟨y', hy', hyy⟩
  · exact absurd hx inl_ne_inr
  · rw [(inr f).injective hyy] at hy'
    exact hy'

/-- Deleting `inr y` from `range inl ∪ inr '' A` deletes `y` from `A`. -/
theorem range_inl_union_image_inr_diff [DecidableEq Q] (A : Finset Q) (y : Q) :
    (Set.range (inl f) ∪ inr f '' ↑A) \ {inr f y} =
      Set.range (inl f) ∪ inr f '' ↑(A.erase y) := by
  ext t
  rcases eq_inl_or_eq_inr t with ⟨x, rfl⟩ | ⟨y', rfl⟩
  · simp only [Set.mem_sdiff, Set.mem_union, Set.mem_range, Set.mem_singleton_iff]
    constructor
    · rintro ⟨h, -⟩
      exact Or.inl (h.elim id fun ⟨y'', _, hxy⟩ => absurd hxy.symm inl_ne_inr)
    · rintro (h | ⟨y'', _, hxy⟩)
      · exact ⟨Or.inl h, inl_ne_inr⟩
      · exact absurd hxy.symm inl_ne_inr
  · simp only [Set.mem_sdiff, Set.mem_union, Set.mem_range, Set.mem_image,
      Finset.coe_erase, Set.mem_singleton_iff, (inr f).injective.eq_iff]
    constructor
    · rintro ⟨⟨x, hx⟩ | ⟨y'', hy'', rfl⟩, hne'⟩
      · exact absurd hx inl_ne_inr
      · exact Or.inr ⟨y'', ⟨hy'', hne'⟩, rfl⟩
    · rintro (⟨x, hx⟩ | ⟨y'', ⟨hy'', hne'⟩, rfl⟩)
      · exact absurd hx inl_ne_inr
      · exact ⟨Or.inr ⟨y'', hy'', rfl⟩, hne'⟩

/-- **Removing the points of `Q` from the bottom up.** If every fiber `f⁻¹(U_y)` has contractible
order complex, the inclusion of the order complex of `P` into that of `P ∪ A`, for `A ⊆ Q`, is a
homotopy equivalence (arXiv:1005.0538, proof of Theorem 1.1, second half). -/
theorem inclusionHomotopyEquiv_range_inl [DecidableEq P] [DecidableEq Q]
    (hf : ∀ y : Q, ContractibleSpace (Realization (orderComplex {x : P // f x ≤ y})))
    (A : Finset Q) :
    InclusionHomotopyEquiv (fullSub (𝒦 f) (Set.range (inl f)))
      (fullSub (𝒦 f) (Set.range (inl f) ∪ inr f '' ↑A)) := by
  induction A using Finset.strongInduction with
  | H A ih =>
  classical
  rcases A.eq_empty_or_nonempty with rfl | hne
  · exact InclusionHomotopyEquiv.of_eq (by simp)
  obtain ⟨y, hy⟩ := Finset.exists_minimal hne
  set S : Set (MappingCylinder f) := Set.range (inl f) ∪ inr f '' ↑A with hS
  have hyS : inr f y ∈ S := Or.inr ⟨y, hy.prop, rfl⟩
  have hmemS : ∀ y', inr f y' ∈ S → y' ∈ A := fun y' => mem_of_inr_mem_range_inl_union
  have hdel : S \ {inr f y} = Set.range (inl f) ∪ inr f '' ↑(A.erase y) :=
    range_inl_union_image_inr_diff A y
  -- The link of `y`: the fiber `f⁻¹(U_y)` below, the points of `A` above `y`.
  have hlink : {t | t ∈ S ∧ (t < inr f y ∨ inr f y < t)} =
      Set.range (fiberEmbedding f y) ∪ ↑((A.filter (y < ·)).image (inr f)) := by
    rw [range_fiberEmbedding]
    ext t
    rcases eq_inl_or_eq_inr t with ⟨x, rfl⟩ | ⟨y', rfl⟩
    · simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_image, Finset.coe_image,
        Finset.coe_filter, (inl f).injective.eq_iff, exists_eq_right]
      constructor
      · rintro ⟨-, hlt | hlt⟩
        · exact Or.inl (inl_lt_inr.1 hlt)
        · exact absurd hlt.le not_inr_le_inl
      · rintro (h | ⟨y', -, hxy⟩)
        · exact ⟨Or.inl ⟨x, rfl⟩, Or.inl (inl_lt_inr.2 h)⟩
        · exact absurd hxy.symm inl_ne_inr
    · simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_image, Finset.coe_image,
        Finset.coe_filter, (inr f).injective.eq_iff, exists_eq_right, (inr f).lt_iff_lt]
      constructor
      · rintro ⟨htS, hlt | hlt⟩
        · exact absurd (hy.2 (hmemS y' htS) hlt.le) (not_le_of_gt hlt)
        · exact Or.inr ⟨hmemS y' htS, hlt⟩
      · rintro (⟨x, -, hxy⟩ | ⟨hy', hlt⟩)
        · exact absurd hxy inl_ne_inr
        · exact ⟨Or.inr ⟨y', hy', rfl⟩, Or.inr hlt⟩
  have : ContractibleSpace (Poly (fullSub (𝒦 f) (Set.range (fiberEmbedding f y)))) :=
    have := hf y
    (orderComplexHomeomorph (fiberEmbedding f y)).symm.contractibleSpace
  have : ContractibleSpace (Poly (fullSub (𝒦 f) {t | t ∈ S ∧ (t < inr f y ∨ inr f y < t)})) := by
    rw [hlink]
    refine contractibleSpace_fullSub_union _ ?_
    rintro a ⟨x, rfl⟩ b hb
    obtain ⟨y', hy', rfl⟩ := Finset.mem_image.1 hb
    exact inl_lt_inr.2 (x.2.trans (Finset.mem_filter.1 hy').2.le)
  refine (ih _ (Finset.erase_ssubset hy.prop)).trans ?_
  rw [← hdel]
  exact inclusionHomotopyEquiv_fullSub_diff hyS

namespace MappingCylinder

/-- The retraction of the mapping cylinder `B(f)` onto `Q`: `x ↦ f x` on `P`, the identity on
`Q`. -/
def retract (f : P →o Q) : MappingCylinder f →o Q where
  toFun a := Sum.elim (⇑f) id (show P ⊕ Q from a)
  monotone' := by
    intro a b hab
    rcases eq_inl_or_eq_inr a with ⟨x, rfl⟩ | ⟨y, rfl⟩ <;>
      rcases eq_inl_or_eq_inr b with ⟨x', rfl⟩ | ⟨y', rfl⟩
    · exact f.monotone ((inl f).le_iff_le.1 hab)
    · exact inl_le_inr.1 hab
    · exact absurd hab not_inr_le_inl
    · exact (inr f).le_iff_le.1 hab

theorem retract_comp_inr :
    (retract f).comp (inr f : Q →o MappingCylinder f) = OrderHom.id :=
  OrderHom.ext _ _ rfl

theorem id_le_inr_comp_retract :
    (OrderHom.id : MappingCylinder f →o MappingCylinder f) ≤
      (inr f : Q →o MappingCylinder f).comp (retract f) := by
  intro a
  rcases eq_inl_or_eq_inr a with ⟨x, rfl⟩ | ⟨y, rfl⟩
  · exact inl_le_inr.2 le_rfl
  · exact le_rfl

end MappingCylinder

open MappingCylinder

/-- **The inclusion of `Q` into the mapping cylinder** induces a homotopy equivalence of order
complexes, for an arbitrary poset `P`: the retraction `B(f) → Q` is a homotopy inverse. -/
theorem exists_homotopyEquiv_orderComplexMap_inr [DecidableEq P] [DecidableEq Q] :
    ∃ e : Realization (orderComplex Q) ≃ₕ Realization (orderComplex (MappingCylinder f)),
      ⇑e.toFun = (orderComplexMap (inr f : Q →o MappingCylinder f)).realizationMap := by
  refine ⟨{ toFun := (orderComplexMap (inr f : Q →o MappingCylinder f)).realizationMap
            invFun := (orderComplexMap (retract f)).realizationMap
            left_inv := ?_
            right_inv := ?_ }, rfl⟩
  · rw [← PreAbstractSimplicialComplex.SimplicialMap.realizationMap_comp,
      ← orderComplexMap_comp, retract_comp_inr, orderComplexMap_id,
      PreAbstractSimplicialComplex.SimplicialMap.realizationMap_id]
  · have h := PaperLib.AbstractSimplicialComplex.orderComplexMap_homotopic_of_le
      (id_le_inr_comp_retract (f := f))
    rw [orderComplexMap_id, PreAbstractSimplicialComplex.SimplicialMap.realizationMap_id,
      orderComplexMap_comp, PreAbstractSimplicialComplex.SimplicialMap.realizationMap_comp] at h
    exact h.symm

/-- **The fiber lemma** (McCord, Quillen; Theorem 1.1 of arXiv:1005.0538, with Barmak's proof):
if `f : P →o Q` is a monotone map from an arbitrary poset to a finite poset and the order complex
of `f⁻¹(U_y) = {x | f x ≤ y}` is contractible for every `y`, then the induced map of order
complexes is a homotopy equivalence. The points of `Q` are removed from the mapping cylinder from
the bottom up; the inclusion of `Q` has the retraction `x ↦ f x` as homotopy inverse. -/
theorem exists_homotopyEquiv_orderComplexMap [Finite Q] [DecidableEq Q] (f : P →o Q)
    (hf : ∀ y : Q, ContractibleSpace (Realization (orderComplex {x : P // f x ≤ y}))) :
    ∃ e : Realization (orderComplex P) ≃ₕ Realization (orderComplex Q),
      ⇑e.toFun = (orderComplexMap f).realizationMap := by
  classical
  have := Fintype.ofFinite Q
  -- `|K(P)| ↪ |K(B(f))|` is a homotopy equivalence: remove the points of `Q` from the bottom up.
  obtain ⟨eP, heP⟩ := (inclusionHomotopyEquiv_range_inl hf Finset.univ).trans
    (InclusionHomotopyEquiv.of_eq (Q := 𝒦 f) (by
      rw [Finset.coe_univ, Set.image_univ]
      convert fullSub_univ (𝒦 f)
      ext t
      rcases eq_inl_or_eq_inr t with ⟨x, rfl⟩ | ⟨y, rfl⟩ <;> simp))
  -- `|K(Q)| → |K(B(f))|` is a homotopy equivalence: retract onto `Q`.
  obtain ⟨eQ, heQ⟩ := exists_homotopyEquiv_orderComplexMap_inr (f := f)
  let E := realizationHomeomorph (orderComplex (MappingCylinder f))
  let H := (orderComplexHomeomorph (inl f)).toHomotopyEquiv.trans eP
  let G := eQ.trans E.toHomotopyEquiv
  let E' : C(Realization (orderComplex (MappingCylinder f)), Poly (𝒦 f)) := E
  have hH : H.toFun =
      E'.comp (orderComplexMap (inl f : P →o MappingCylinder f)).realizationMap := by
    refine ContinuousMap.ext fun x => Subtype.ext (Subtype.ext ?_)
    change (eP.toFun (orderComplexHomeomorph (inl f) x)).1.1 = _
    rw [heP, orderComplexHomeomorph_val]
    change _ = (realizationHomeomorph _ _).1.1
    rw [realizationHomeomorph_val, PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val,
      coe_orderComplexMap]
    rfl
  have hG : G.toFun =
      E'.comp (orderComplexMap (inr f : Q →o MappingCylinder f)).realizationMap := by
    refine ContinuousMap.ext fun x => ?_
    change E (eQ.toFun x) = _
    rw [heQ]
    rfl
  refine exists_homotopyEquiv_of_homotopic_comp G H _ ?_
  rw [hG, hH, ContinuousMap.comp_assoc,
    ← PreAbstractSimplicialComplex.SimplicialMap.realizationMap_comp, ← orderComplexMap_comp]
  exact (ContinuousMap.Homotopic.refl E').comp
    (PaperLib.AbstractSimplicialComplex.orderComplexMap_homotopic_of_le inl_le_inr_comp).symm

end Poset

/-! ### Order complexes of face posets -/

section FacePoset

variable {α : Type*} [DecidableEq α]

/-- An order isomorphism induces a homeomorphism of the realizations of the order complexes. -/
def orderComplexHomeomorphOfOrderIso {X Y : Type*} [Preorder X] [Preorder Y] [DecidableEq Y]
    (e : X ≃o Y) : Realization (orderComplex X) ≃ₜ Realization (orderComplex Y) :=
  (orderComplexHomeomorph e.toOrderEmbedding).trans
    ((congrHomeomorph (by
      rw [show Set.range e.toOrderEmbedding = Set.univ from e.surjective.range_eq,
        fullSub_univ])).trans (realizationHomeomorph _).symm)

open scoped Classical in
/-- The face poset of a precomplex `M` is order isomorphic to the face poset of `M` as an abstract
simplicial complex on its vertex subtype. -/
def faceOrderIsoToCx (M : PreAbstractSimplicialComplex α) :
    Face (PreCx.toCx M).toPreAbstractSimplicialComplex ≃o Face M where
  toFun σ := ⟨σ.1.map (Function.Embedding.subtype _), σ.2⟩
  invFun τ := ⟨τ.1.subtype (fun a => ({a} : Finset α) ∈ M), by
    change (τ.1.subtype _).map _ ∈ M
    rw [Finset.subtype_map_of_mem (p := fun a => ({a} : Finset α) ∈ M) fun a ha =>
      (M.isRelLowerSet_faces τ.2).2 (Finset.singleton_subset_iff.2 ha)
        (Finset.singleton_nonempty a)]
    exact τ.2⟩
  left_inv σ := Subtype.ext (by
    ext a
    simp [a.2])
  right_inv τ := Subtype.ext (Finset.subtype_map_of_mem (p := fun a => ({a} : Finset α) ∈ M)
    fun a ha => (M.isRelLowerSet_faces τ.2).2 (Finset.singleton_subset_iff.2 ha)
      (Finset.singleton_nonempty a))
  map_rel_iff' {_ _} := Finset.map_subset_map

/-- **The order complex of the face poset** of a precomplex `M` (its barycentric subdivision) is
homeomorphic to the polyhedron of `M`. -/
def orderComplexFaceHomeomorph (M : PreAbstractSimplicialComplex α) :
    Realization (orderComplex (Face M)) ≃ₜ Poly M :=
  (orderComplexHomeomorphOfOrderIso (faceOrderIsoToCx M).symm).trans
    ((barycentricSubdivisionRealizationHomeomorph (PreCx.toCx M)).trans
      (PreCx.polyHomeomorph ⊤ (PreAbstractSimplicialComplex.le_top M)))

variable {β : Type*} [DecidableEq β] {P : PreAbstractSimplicialComplex α}
  {Q : PreAbstractSimplicialComplex β}

/-- The fiber of the face poset map of `φ` over a face `τ` is the face poset of the preimage of
`τ` (arXiv:1005.0538, proof of Theorem 4.2). -/
def fiberFaceOrderIso (φ : SimplicialMap P Q) (τ : Face Q) :
    {σ : Face P // faceOrderHom φ σ ≤ τ} ≃o Face (fullSub P (φ ⁻¹' (τ.1 : Set β))) where
  toFun σ := ⟨σ.1.1, σ.1.2, fun a ha => (face_le_iff.1 σ.2) (by
    rw [coe_faceOrderHom_apply]
    exact Finset.mem_image_of_mem φ ha)⟩
  invFun σ := ⟨⟨σ.1, σ.2.1⟩, face_le_iff.2 fun b hb => by
    rw [coe_faceOrderHom_apply] at hb
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
    exact σ.2.2 ha⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- The order complex of a fiber of the face poset map is homeomorphic to the preimage of the
corresponding face. -/
def fiberHomeomorph (φ : SimplicialMap P Q) (τ : Face Q) :
    Realization (orderComplex {σ : Face P // faceOrderHom φ σ ≤ τ}) ≃ₜ
      Poly (fullSub P (φ ⁻¹' (τ.1 : Set β))) :=
  (orderComplexHomeomorphOfOrderIso (fiberFaceOrderIso φ τ)).trans
    (orderComplexFaceHomeomorph _)

omit [DecidableEq α] in
theorem finite_face {M : PreAbstractSimplicialComplex α} (hM : M.faces.Finite) :
    Finite (Face M) :=
  hM.to_subtype

end FacePoset

/-! ### The simplicial fiber lemma -/

section Simplicial

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- **The simplicial fiber lemma for precomplexes** (Theorem 4.2 of arXiv:1005.0538, the
homotopy-equivalence part): if `φ : P → Q` is a simplicial map of finite precomplexes and the
preimage of every face `τ` of `Q` (the full subcomplex of `P` on `φ⁻¹(τ)`) is contractible, then
the polyhedra of `P` and `Q` are homotopy equivalent. -/
theorem nonempty_homotopyEquiv_of_contractible_preimage {P : PreAbstractSimplicialComplex α}
    {Q : PreAbstractSimplicialComplex β} (hP : P.faces.Finite) (hQ : Q.faces.Finite)
    (φ : SimplicialMap P Q)
    (hφ : ∀ τ ∈ Q, ContractibleSpace (Poly (fullSub P (φ ⁻¹' (τ : Set β))))) :
    Nonempty (Poly P ≃ₕ Poly Q) := by
  have := finite_face hP
  have := finite_face hQ
  obtain ⟨e, -⟩ := exists_homotopyEquiv_orderComplexMap (faceOrderHom φ) fun τ =>
    have := hφ τ.1 τ.2
    (fiberHomeomorph φ τ).contractibleSpace
  exact ⟨(orderComplexFaceHomeomorph P).symm.toHomotopyEquiv.trans
    (e.trans (orderComplexFaceHomeomorph Q).toHomotopyEquiv)⟩

/-- A point of the realization of `L` with support in a face `τ` lies in the closed simplex of
`τ`. -/
theorem mem_convexHull_of_support_subset {L : AbstractSimplicialComplex β} (y : Realization L)
    {τ : Finset β} (hy : y.1.support ⊆ τ) :
    y.1 ∈ convexHull ℝ (τ.image (fun b => Finsupp.single b (1 : ℝ)) : Set (β →₀ ℝ)) := by
  have h := mem_convexHull_carrier L y
  rw [carrier_val] at h
  refine convexHull_mono ?_ h
  intro z hz
  simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hz ⊢
  obtain ⟨v, hv, rfl⟩ := hz
  exact ⟨v, hy hv, rfl⟩

omit [DecidableEq α] in
/-- **Straight-line homotopy.** Two maps `|K| → |L|` that send each closed simplex of `K` into a
common closed simplex of `L` are homotopic. No finiteness is needed. -/
theorem homotopic_of_forall_support_subset {K : AbstractSimplicialComplex α}
    {L : AbstractSimplicialComplex β} (f g : C(Realization K, Realization L))
    (h : ∀ σ : Face K, ∃ τ ∈ L, ∀ x : StandardSimplex σ.1,
      (f (faceInclusion K σ x)).1.support ⊆ τ ∧ (g (faceInclusion K σ x)).1.support ⊆ τ) :
    f.Homotopic g := by
  choose τ hτL hτ using h
  have hmem : ∀ (σ : Face K) (p : unitInterval × StandardSimplex σ.1),
      AffineMap.lineMap (f (faceInclusion K σ p.2)).1 (g (faceInclusion K σ p.2)).1 (p.1 : ℝ) ∈
        convexHull ℝ ((τ σ).image (fun b => Finsupp.single b (1 : ℝ)) : Set (β →₀ ℝ)) :=
    fun σ p => (convex_convexHull ℝ _).lineMap_mem
      (mem_convexHull_of_support_subset _ (hτ σ p.2).1)
      (mem_convexHull_of_support_subset _ (hτ σ p.2).2) p.1.2
  have hcoord : ∀ (σ : Face K) (u : C(Realization K, Realization L)) (b : β),
      Continuous fun p : unitInterval × StandardSimplex σ.1 =>
        (u (faceInclusion K σ p.2)).1 b :=
    fun σ u b => ((continuous_apply b).comp (continuous_realization_coe L)).comp
      (u.continuous.comp ((continuous_faceInclusion K σ).comp continuous_snd))
  refine ⟨homotopyOfFaces K (fun σ =>
    { toFun := fun p => faceInclusion L ⟨τ σ, hτL σ⟩ ⟨AffineMap.lineMap
        (f (faceInclusion K σ p.2)).1 (g (faceInclusion K σ p.2)).1 (p.1 : ℝ), by
          convert hmem σ p⟩
      continuous_toFun := (continuous_faceInclusion L ⟨τ σ, hτL σ⟩).comp <|
        continuous_induced_rng.2 (continuous_pi fun b => by
          have ht : Continuous fun p : unitInterval × StandardSimplex σ.1 => (p.1 : ℝ) :=
            continuous_subtype_val.comp continuous_fst
          refine (((continuous_const (y := (1 : ℝ))).sub ht).mul (hcoord σ f b)).add
            (ht.mul (hcoord σ g b)) |>.congr fun p => ?_
          simp [AffineMap.lineMap_apply_module])
      map_zero_left := fun x => Subtype.ext (by simp)
      map_one_left := fun x => Subtype.ext (by simp) })
    (fun σ σ' x y hxy t => Subtype.ext (by
      change (faceInclusion L _ _ : β →₀ ℝ) = (faceInclusion L _ _ : β →₀ ℝ)
      simp only [faceInclusion_val]
      rw [hxy]))⟩

/-- Barycentric coordinates of a linear combination of face barycenters vanish outside `σ` if all
faces involved lie in `σ`. -/
theorem support_barycentricSubdivisionLinearMap_subset (K : AbstractSimplicialComplex α)
    (a : Face K →₀ ℝ) {σ : Finset α} (h : ∀ τ ∈ a.support, (τ.1 : Finset α) ⊆ σ) :
    (barycentricSubdivisionLinearMap K a).support ⊆ σ := by
  intro v hv
  by_contra hvσ
  rw [Finsupp.mem_support_iff, barycentricSubdivisionLinearMap_apply] at hv
  refine hv (Finset.sum_eq_zero fun τ hτ => ?_)
  have hvτ : v ∉ (τ.1 : Finset α) := fun hvτ => hvσ (h τ hτ hvτ)
  simp [hvτ]

/-- **The subdivision homeomorphisms commute with simplicial maps up to homotopy**: `|φ| ∘ h_K` is
homotopic to `h_L ∘ |φ'|`, where `h` is the realization homeomorphism of the barycentric
subdivision and `φ'` is the induced map of subdivisions. -/
theorem homotopic_realizationMap_comp_barycentricSubdivision {K : AbstractSimplicialComplex α}
    {L : AbstractSimplicialComplex β}
    (φ : SimplicialMap K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex) :
    (φ.realizationMap.comp (barycentricSubdivisionRealizationHomeomorph K :
        C(Realization (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
          K.toPreAbstractSimplicialComplex), Realization K))).Homotopic
      ((barycentricSubdivisionRealizationHomeomorph L : C(Realization
          (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
            L.toPreAbstractSimplicialComplex), Realization L)).comp
        (orderComplexMap (faceOrderHom φ)).realizationMap) := by
  refine homotopic_of_forall_support_subset _ _ fun ρ => ?_
  have hρ := TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff.mp ρ.2
  obtain ⟨σ, -, hσmax⟩ := IsChain.exists_isGreatest hρ.2 ρ.1.finite_toSet hρ.1
  refine ⟨σ.1.image φ, φ.map_face σ.2, fun x => ⟨?_, ?_⟩⟩
  · -- `|φ|` of a point of the closed simplex `σ`.
    simp only [ContinuousMap.comp_apply, ContinuousMap.coe_ofClass]
    rw [PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val]
    refine Finsupp.mapDomain_support.trans (Finset.image_subset_image ?_)
    rw [barycentricSubdivisionRealizationHomeomorph_apply,
      barycentricSubdivisionRealizationMap_val, faceInclusion_val]
    exact support_barycentricSubdivisionLinearMap_subset K _ fun τ hτ =>
      face_le_iff.1 (hσmax (StandardSimplex.support_subset x hτ))
  · -- `h_L` of the image chain, whose faces lie in `φ σ`.
    erw [ContinuousMap.comp_apply]
    simp only [ContinuousMap.coe_ofClass]
    rw [barycentricSubdivisionRealizationHomeomorph_apply,
      barycentricSubdivisionRealizationMap_val]
    refine support_barycentricSubdivisionLinearMap_subset L _ fun τ' hτ' => ?_
    erw [PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val, faceInclusion_val] at hτ'
    obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hτ')
    rw [orderComplexMap_apply, coe_faceOrderHom_apply]
    exact Finset.image_subset_image
      (face_le_iff.1 (hσmax (StandardSimplex.support_subset x hτ)))

/-- **The simplicial fiber lemma** (Theorem 4.2 of arXiv:1005.0538, the homotopy-equivalence
part; Quillen's simplicial Theorem A): let `φ : K → L` be a simplicial map of finite simplicial
complexes such that the preimage of every closed simplex `τ` of `L` (the full subcomplex of `K` on
`φ⁻¹(τ)`) is contractible. Then `|φ| : |K| → |L|` is a homotopy equivalence. -/
theorem exists_homotopyEquiv_realizationMap_of_contractible_preimage
    {K : AbstractSimplicialComplex α} {L : AbstractSimplicialComplex β}
    (hK : K.faces.Finite) (hL : L.faces.Finite)
    (φ : SimplicialMap K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    (hφ : ∀ τ ∈ L, ContractibleSpace
      (Poly (fullSub K.toPreAbstractSimplicialComplex (φ ⁻¹' (τ : Set β))))) :
    ∃ e : Realization K ≃ₕ Realization L, ⇑e.toFun = φ.realizationMap := by
  have := finite_face (M := K.toPreAbstractSimplicialComplex) hK
  have := finite_face (M := L.toPreAbstractSimplicialComplex) hL
  obtain ⟨e₀, he₀⟩ := exists_homotopyEquiv_orderComplexMap (faceOrderHom φ) fun τ =>
    have := hφ τ.1 τ.2
    (fiberHomeomorph φ τ).contractibleSpace
  let hK' := barycentricSubdivisionRealizationHomeomorph K
  let hL' := barycentricSubdivisionRealizationHomeomorph L
  refine exists_homotopyEquiv_of_homotopic
    (hK'.symm.toHomotopyEquiv.trans (e₀.trans hL'.toHomotopyEquiv)) φ.realizationMap ?_
  have H := (homotopic_realizationMap_comp_barycentricSubdivision φ).comp
    (ContinuousMap.Homotopic.refl (hK'.symm : C(Realization K, _)))
  convert H using 1
  · refine ContinuousMap.ext fun x => ?_
    simp [hK']
  · refine ContinuousMap.ext fun x => ?_
    change hL' (e₀.toFun (hK'.symm x)) = _
    rw [he₀]
    rfl

/-! ### The stable form -/

/-- The join of a simplicial map with the identity of a precomplex `M`. -/
def joinMap {γ : Type*} [DecidableEq γ] {P : PreAbstractSimplicialComplex α}
    {Q : PreAbstractSimplicialComplex β}
    (φ : SimplicialMap P Q) (M : PreAbstractSimplicialComplex γ) :
    SimplicialMap (P.join M) (Q.join M) where
  toFun := Sum.map φ id
  map_face' := by
    intro σ hσ
    obtain ⟨hne, h₁, h₂⟩ := PreAbstractSimplicialComplex.mem_join_iff.1 hσ
    have hl : (σ.image (Sum.map φ id)).toLeft = σ.toLeft.image φ := by
      ext b
      simp only [Finset.mem_toLeft, Finset.mem_image, Sum.exists, Sum.map_inl, Sum.map_inr,
        Sum.inl.injEq, reduceCtorEq, and_false, exists_false, or_false]
    have hr : (σ.image (Sum.map φ id)).toRight = σ.toRight := by
      ext c
      simp only [Finset.mem_toRight, Finset.mem_image, Sum.exists, Sum.map_inl, Sum.map_inr,
        reduceCtorEq, and_false, exists_false, false_or, id_eq, Sum.inr.injEq, exists_eq_right]
    refine PreAbstractSimplicialComplex.mem_join_iff.2 ⟨hne.image _, ?_, ?_⟩
    · rw [hl]
      exact h₁.imp (fun h => by rw [h, Finset.image_empty]) fun h => φ.map_face h
    · rw [hr]
      exact h₂

omit [DecidableEq α] in
theorem joinMap_apply_inl {γ : Type*} [DecidableEq γ] {P : PreAbstractSimplicialComplex α}
    {Q : PreAbstractSimplicialComplex β} (φ : SimplicialMap P Q)
    (M : PreAbstractSimplicialComplex γ) (a : α) :
    joinMap φ M (Sum.inl a) = (Sum.inl (φ a) : β ⊕ γ) :=
  rfl

omit [DecidableEq α] in
theorem joinMap_apply_inr {γ : Type*} [DecidableEq γ] {P : PreAbstractSimplicialComplex α}
    {Q : PreAbstractSimplicialComplex β} (φ : SimplicialMap P Q)
    (M : PreAbstractSimplicialComplex γ) (c : γ) : joinMap φ M (Sum.inr c) = (Sum.inr c : β ⊕ γ) :=
  rfl

/-- The preimages of `φ * id` are contractible if those of `φ` are: the preimage of `τ ⊔ λ` is a
cone with apex in `λ` if `λ` is nonempty, and the preimage of `τ` otherwise. -/
theorem contractibleSpace_fullSub_joinMap {γ : Type*} [DecidableEq γ]
    {P : PreAbstractSimplicialComplex α} {Q : PreAbstractSimplicialComplex β}
    (φ : SimplicialMap P Q)
    (hφ : ∀ τ ∈ Q, ContractibleSpace (Poly (fullSub P (φ ⁻¹' (τ : Set β)))))
    (M : PreAbstractSimplicialComplex γ) {ρ : Finset (β ⊕ γ)} (hρ : ρ ∈ Q.join M) :
    ContractibleSpace (Poly (fullSub (P.join M) (joinMap φ M ⁻¹' (ρ : Set (β ⊕ γ))))) := by
  obtain ⟨hne, h₁, h₂⟩ := PreAbstractSimplicialComplex.mem_join_iff.1 hρ
  rcases h₂ with h₂ | h₂
  · -- `ρ = τ`: the preimage is the preimage of `τ`, relabeled into the left summand.
    have hτ : ρ.toLeft ∈ Q := h₁.resolve_left fun h => by
      obtain ⟨b, hb⟩ := hne
      rcases b with b | c
      · exact Finset.notMem_empty b (h ▸ Finset.mem_toLeft.2 hb)
      · exact Finset.notMem_empty c (h₂ ▸ Finset.mem_toRight.2 hb)
    have := hφ _ hτ
    have heq : fullSub (P.join M) (joinMap φ M ⁻¹' (ρ : Set (β ⊕ γ))) =
        (fullSub P (φ ⁻¹' (ρ.toLeft : Set β))).join (⊥ : PreAbstractSimplicialComplex γ) := by
      refine SetLike.ext fun σ => ?_
      change σ ∈ fullSub _ _ ↔ σ ∈ PreAbstractSimplicialComplex.join _ _
      rw [mem_fullSub, PreAbstractSimplicialComplex.mem_join_iff,
        PreAbstractSimplicialComplex.mem_join_iff]
      constructor
      · rintro ⟨⟨hne', hl, hr⟩, hsub⟩
        refine ⟨hne', hl.imp_right fun h => ⟨h, fun a ha => ?_⟩, Or.inl ?_⟩
        · have := hsub (Finset.mem_toLeft.1 ha)
          exact Finset.mem_toLeft.2 this
        · ext c
          simp only [Finset.mem_toRight, Finset.notMem_empty, iff_false]
          intro hc
          have := hsub hc
          exact Finset.notMem_empty c (h₂ ▸ Finset.mem_toRight.2 this)
      · rintro ⟨hne', hl, hr⟩
        have hr' : σ.toRight = ∅ := hr.resolve_right fun h => h
        refine ⟨⟨hne', hl.imp_right fun h => h.1, Or.inl hr'⟩, fun t ht => ?_⟩
        rcases t with a | c
        · rcases hl with hl | hl
          · exact absurd (Finset.mem_toLeft.2 ht) (hl ▸ Finset.notMem_empty a)
          · exact Finset.mem_toLeft.1 (hl.2 (Finset.mem_toLeft.2 ht))
        · exact absurd (Finset.mem_toRight.2 ht) (hr' ▸ Finset.notMem_empty c)
    exact (congrHomeomorph heq).trans (joinBotHomeomorph _).symm |>.contractibleSpace
  · -- `λ = ρ.toRight` is nonempty: the preimage is a cone with apex in `λ`.
    obtain ⟨c, hc⟩ := (M.isRelLowerSet_faces h₂).1
    refine contractibleSpace_poly_top_of_isCone (v := Sum.inr c) ⟨?_, fun σ hσ => ?_⟩
    · refine ⟨PreAbstractSimplicialComplex.mem_join_iff.2 ⟨Finset.singleton_nonempty _,
        Or.inl (by ext; simp), Or.inr ?_⟩, fun t ht => ?_⟩
      · have : ({Sum.inr c} : Finset (α ⊕ γ)).toRight = {c} := by ext; simp
        rw [this]
        exact (M.isRelLowerSet_faces h₂).2 (Finset.singleton_subset_iff.2 hc)
          (Finset.singleton_nonempty c)
      · rw [Finset.coe_singleton, Set.mem_singleton_iff] at ht
        subst ht
        exact Finset.mem_toRight.1 hc
    · obtain ⟨hσJ, hsub⟩ := hσ
      obtain ⟨-, hl, hr⟩ := PreAbstractSimplicialComplex.mem_join_iff.1 hσJ
      refine ⟨PreAbstractSimplicialComplex.mem_join_iff.2 ⟨Finset.insert_nonempty _ _, ?_, ?_⟩,
        fun t ht => ?_⟩
      · have : (insert (Sum.inr c) σ).toLeft = σ.toLeft := by ext; simp
        rw [this]
        exact hl
      · have : (insert (Sum.inr c) σ).toRight = insert c σ.toRight := by ext; simp
        rw [this]
        refine Or.inr ((M.isRelLowerSet_faces h₂).2 ?_ (Finset.insert_nonempty _ _))
        refine Finset.insert_subset hc fun c' hc' => ?_
        have := hsub (Finset.mem_toRight.1 hc')
        exact Finset.mem_toRight.2 this
      · rw [Finset.coe_insert, Set.mem_insert_iff] at ht
        rcases ht with rfl | ht
        · exact Finset.mem_toRight.1 hc
        · exact hsub ht

/-- **The simplicial fiber lemma, stable form**: under the hypotheses of the simplicial fiber lemma
(Theorem 4.2 of arXiv:1005.0538) for finite precomplexes, `P` and `Q` are stably equivalent: for
every finite precomplex `M`, the joins `P * M` and `Q * M` have homotopy equivalent polyhedra. -/
theorem stablyEquiv_of_contractible_preimage {α β : Type} [DecidableEq α] [DecidableEq β]
    {P : PreAbstractSimplicialComplex α} {Q : PreAbstractSimplicialComplex β}
    (hP : P.faces.Finite) (hQ : Q.faces.Finite) (φ : SimplicialMap P Q)
    (hφ : ∀ τ ∈ Q, ContractibleSpace (Poly (fullSub P (φ ⁻¹' (τ : Set β))))) :
    StablyEquiv P Q := by
  classical
  intro γ M hM
  exact nonempty_homotopyEquiv_of_contractible_preimage (finite_join hP hM) (finite_join hQ hM)
    (joinMap φ M) fun ρ hρ => contractibleSpace_fullSub_joinMap φ hφ M hρ

end Simplicial

end TopComb.Nerve
