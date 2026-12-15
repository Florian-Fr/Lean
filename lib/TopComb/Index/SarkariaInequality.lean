module

public import TopComb.Index.JoinBounds
public import TopComb.Index.Subdivision
public import PaperLib.AlgebraicTopology.SimplicialComplex.FreeQuotientCovering

@[expose] public section

/-!
# Sarkaria's inequality

For a simplicial complex `L₀` and a family `S` of finite vertex sets, `FacesIn L₀ S` is the poset
of the faces of `L₀` that lie in `S`, ordered by inclusion; its order complex is `Δ₀(L₁)` of
Section 5.7 of J. Matoušek, *Using the Borsuk–Ulam Theorem*, for the part `L₁ = L₀ ∩ S` of the
faces of `L₀`, and `FacesIn L₀ Sᶜ` gives the complementary part `L₂`.

* `Sarkaria.splitMap`: **Lemma 5.7.1**. Sending a face of `L₀` to itself, in the first or second
  factor according to its part, is a simplicial embedding `sd L₀ → Δ₀(L₁) * Δ₀(L₂)`: a chain of
  faces splits into the chains of its members in `L₁` and in `L₂` (`Sarkaria.splitMap_injective`).
  For a group acting simplicially on `L₀`, with `S` invariant, the map is equivariant
  (`Sarkaria.splitMap_smul`), and with the subdivision homeomorphism it gives an equivariant map
  `|L₀| → |Δ₀(L₁) * Δ₀(L₂)|` (`Sarkaria.splitEquivariantMap`).
* `Sarkaria.polyhedron`: the polyhedron `‖L‖ ⊆ |L₀|` of an invariant subcomplex `L ≤ L₀` (the points
  whose support is a face of `L`), with the restricted action.
* `Sarkaria.succ_ind_le_add`: **Theorem 5.7.2** (Sarkaria's inequality) in the additive form
  `ind L₀ + 1 ≤ (ind L + 1) + (ind Δ(L₀ ∖ L) + 1)`, with `+ 1` given by `WithBot.succ`; it allows
  the values `-1` (empty spaces) and `∞`.

The invariance of a family of vertex sets is the class `Sarkaria.IsInvariant`.
-/

noncomputable section

open Finset AbstractSimplicialComplex TauCeti.SetLike
open TauCeti.AbstractSimplicialComplex

namespace TopComb.Sarkaria

variable {V : Type*}

/-! ### The face posets of a partition -/

/-- The faces of `L₀` that lie in the family `S`, ordered by inclusion. Its order complex is
`Δ₀(L₀ ∩ S)` of Section 5.7 of J. Matoušek, *Using the Borsuk–Ulam Theorem*. -/
@[ext]
structure FacesIn (L₀ : AbstractSimplicialComplex V) (S : Set (Finset V)) where
  /-- The underlying face of `L₀`. -/
  face : Face L₀
  mem : face.1 ∈ S

namespace FacesIn

variable {L₀ : AbstractSimplicialComplex V} {S : Set (Finset V)}

theorem face_injective : Function.Injective (face (L₀ := L₀) (S := S)) :=
  fun _ _ h => FacesIn.ext h

instance : PartialOrder (FacesIn L₀ S) := PartialOrder.lift face face_injective

instance [DecidableEq V] : DecidableEq (FacesIn L₀ S) :=
  fun σ τ => decidable_of_iff (σ.face = τ.face) face_injective.eq_iff

instance [Finite V] : Finite (FacesIn L₀ S) := Finite.of_injective _ face_injective

theorem le_iff {σ τ : FacesIn L₀ S} : σ ≤ τ ↔ σ.face.1 ⊆ τ.face.1 := Iff.rfl

end FacesIn

/-- A family of finite vertex sets closed under the action of `G`. -/
class IsInvariant (G : Type*) [Group G] [MulAction G V] (S : Set (Finset V)) : Prop where
  smul_mem : ∀ (g : G) ⦃σ : Finset V⦄, σ ∈ S → σ.map ⟨(g • ·), MulAction.injective g⟩ ∈ S

section Action

variable {G : Type*} [Group G] [MulAction G V]

theorem map_smul_map (g h : G) (σ : Finset V) :
    (σ.map ⟨(h • ·), MulAction.injective h⟩).map ⟨(g • ·), MulAction.injective g⟩ =
      σ.map ⟨((g * h) • ·), MulAction.injective (g * h)⟩ := by
  ext v
  simp [mul_smul]

theorem map_one_smul (σ : Finset V) : σ.map ⟨((1 : G) • ·), MulAction.injective (1 : G)⟩ = σ := by
  ext v
  simp

/-- The complement of an invariant family is invariant. -/
instance IsInvariant.compl (S : Set (Finset V)) [IsInvariant G S] : IsInvariant G Sᶜ where
  smul_mem g σ hσ h := hσ (by
    have := IsInvariant.smul_mem g⁻¹ h
    rwa [map_smul_map, inv_mul_cancel, map_one_smul] at this)

variable (L₀ : AbstractSimplicialComplex V) [L₀.IsSimplicialAction G] (S : Set (Finset V))
  [IsInvariant G S]

attribute [local instance] AbstractSimplicialComplex.faceMulAction

instance : MulAction G (FacesIn L₀ S) where
  smul g σ := ⟨g • σ.face, IsInvariant.smul_mem g σ.mem⟩
  one_smul σ := FacesIn.ext (one_smul G σ.face)
  mul_smul g h σ := FacesIn.ext (mul_smul g h σ.face)

theorem smul_val (g : G) (σ : FacesIn L₀ S) :
    (g • σ).face.1 = σ.face.1.map ⟨(g • ·), MulAction.injective g⟩ := rfl

/-- The action of `G` on `FacesIn L₀ S` is by order automorphisms. -/
theorem smul_le_smul {g : G} {σ τ : FacesIn L₀ S} (h : σ ≤ τ) : g • σ ≤ g • τ := by
  rw [FacesIn.le_iff, smul_val, smul_val]
  exact Finset.map_subset_map.mpr h

/-- The action of `G` on the face poset `FacesIn L₀ S` is simplicial on its order complex. -/
instance isSimplicialAction_orderComplex :
    (orderComplex (FacesIn L₀ S)).IsSimplicialAction G where
  smul_mem g σ hσ := by
    rw [mem_orderComplex_iff] at hσ ⊢
    refine ⟨hσ.1.map, ?_⟩
    rw [Finset.coe_map]
    exact hσ.2.image_of_map_rel _ _ _ fun _ _ h => smul_le_smul L₀ S h

end Action

/-! ### Lemma 5.7.1 -/

section SplitMap

variable (L₀ : AbstractSimplicialComplex V) (S : Set (Finset V))

/-- The vertex map of Lemma 5.7.1: a face of `L₀` goes to itself, in the first factor if it lies
in `S` and in the second factor otherwise. -/
def split (σ : Face L₀) : FacesIn L₀ S ⊕ FacesIn L₀ Sᶜ :=
  open Classical in if h : σ.1 ∈ S then Sum.inl ⟨σ, h⟩ else Sum.inr ⟨σ, h⟩

theorem split_eq_inl {σ : Face L₀} {τ : FacesIn L₀ S} :
    split L₀ S σ = Sum.inl τ ↔ τ.face = σ := by
  unfold split
  by_cases h : σ.1 ∈ S
  · simp only [h, ↓reduceDIte, Sum.inl.injEq, FacesIn.ext_iff]
    exact eq_comm
  · simp only [h, ↓reduceDIte, reduceCtorEq, false_iff]
    intro h'
    exact h (h' ▸ τ.mem)

theorem split_eq_inr {σ : Face L₀} {τ : FacesIn L₀ Sᶜ} :
    split L₀ S σ = Sum.inr τ ↔ τ.face = σ := by
  unfold split
  by_cases h : σ.1 ∈ S
  · simp only [h, ↓reduceDIte, reduceCtorEq, false_iff]
    intro h'
    exact τ.mem (h' ▸ h)
  · simp only [h, ↓reduceDIte, Sum.inr.injEq, FacesIn.ext_iff]
    exact eq_comm

theorem split_injective : Function.Injective (split L₀ S) := by
  intro σ τ h
  rcases hs : split L₀ S τ with ρ | ρ
  · rw [hs, split_eq_inl] at h
    rw [split_eq_inl] at hs
    rw [← h, hs]
  · rw [hs, split_eq_inr] at h
    rw [split_eq_inr] at hs
    rw [← h, hs]

/-- `split` is a bijection of the face poset of `L₀` with the vertices of the join. -/
theorem split_surjective : Function.Surjective (split L₀ S) := by
  rintro (σ | σ)
  · exact ⟨σ.face, (split_eq_inl L₀ S).mpr rfl⟩
  · exact ⟨σ.face, (split_eq_inr L₀ S).mpr rfl⟩

/-- A chain of faces of `L₀` restricts to a chain of faces in `S`. -/
theorem isChain_of_mem_toLeft {S : Set (Finset V)} {c : Finset (Face L₀)}
    (hc : IsChain (· ≤ ·) (c : Set (Face L₀))) {C : Finset (FacesIn L₀ S)}
    (hC : ∀ τ ∈ C, τ.face ∈ c) : IsChain (· ≤ ·) (C : Set (FacesIn L₀ S)) := by
  intro σ hσ τ hτ hne
  exact hc (hC σ hσ) (hC τ hτ) (fun h => hne (FacesIn.ext h))

variable [DecidableEq V]

theorem mem_toLeft_image_split {c : Finset (Face L₀)} {τ : FacesIn L₀ S} :
    τ ∈ (c.image (split L₀ S)).toLeft ↔ τ.face ∈ c := by
  simp only [Finset.mem_toLeft, Finset.mem_image, split_eq_inl]
  exact ⟨fun ⟨σ, hσ, he⟩ => he ▸ hσ, fun h => ⟨_, h, rfl⟩⟩

theorem mem_toRight_image_split {c : Finset (Face L₀)} {τ : FacesIn L₀ Sᶜ} :
    τ ∈ (c.image (split L₀ S)).toRight ↔ τ.face ∈ c := by
  simp only [Finset.mem_toRight, Finset.mem_image, split_eq_inr]
  exact ⟨fun ⟨σ, hσ, he⟩ => he ▸ hσ, fun h => ⟨_, h, rfl⟩⟩

/-- **Lemma 5.7.1** of J. Matoušek, *Using the Borsuk–Ulam Theorem*: the simplicial map
`sd L₀ → Δ₀(L₁) * Δ₀(L₂)` sending every face of `L₀` to itself. A chain of faces splits into the
chains of its members in `S` and outside `S`. -/
def splitMap : PreAbstractSimplicialComplex.SimplicialMap
    (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
      L₀.toPreAbstractSimplicialComplex).toPreAbstractSimplicialComplex
    ((orderComplex (FacesIn L₀ S)).join
      (orderComplex (FacesIn L₀ Sᶜ))).toPreAbstractSimplicialComplex where
  toFun := split L₀ S
  map_face' c hc := by
    rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
      TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff] at hc
    rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
      AbstractSimplicialComplex.mem_join_iff]
    refine ⟨hc.1.image _, ?_, ?_⟩
    · rcases (c.image (split L₀ S)).toLeft.eq_empty_or_nonempty with h | h
      · exact Or.inl h
      · exact Or.inr (mem_orderComplex_iff.mpr ⟨h, isChain_of_mem_toLeft L₀ hc.2
          fun τ hτ => (mem_toLeft_image_split L₀ S).mp hτ⟩)
    · rcases (c.image (split L₀ S)).toRight.eq_empty_or_nonempty with h | h
      · exact Or.inl h
      · exact Or.inr (mem_orderComplex_iff.mpr ⟨h, isChain_of_mem_toLeft L₀ hc.2
          fun τ hτ => (mem_toRight_image_split L₀ S).mp hτ⟩)

@[simp] theorem splitMap_apply (σ : Face L₀) : splitMap L₀ S σ = split L₀ S σ := rfl

/-- **Lemma 5.7.1**: the map `sd L₀ → Δ₀(L₁) * Δ₀(L₂)` is a simplicial embedding. -/
theorem splitMap_injective : Function.Injective (splitMap L₀ S) := split_injective L₀ S

end SplitMap

/-! ### Equivariance -/

section Equivariance

variable {G : Type*} [Group G] [MulAction G V] [DecidableEq V]
  (L₀ : AbstractSimplicialComplex V) [L₀.IsSimplicialAction G] (S : Set (Finset V))
  [IsInvariant G S]

attribute [local instance] AbstractSimplicialComplex.faceMulAction
  AbstractSimplicialComplex.realizationMulAction

local instance : MulAction G (Face L₀.toPreAbstractSimplicialComplex) := L₀.faceMulAction G

local instance : (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
    L₀.toPreAbstractSimplicialComplex).IsSimplicialAction G :=
  IsSimplicialAction.barycentricSubdivision (K := L₀) (G := G)

omit [DecidableEq V] in
theorem smul_mem_iff (g : G) (σ : Face L₀) : (g • σ).1 ∈ S ↔ σ.1 ∈ S := by
  refine ⟨fun h => ?_, fun h => IsInvariant.smul_mem g h⟩
  have := IsInvariant.smul_mem (S := S) g⁻¹ h
  rwa [faceMulAction_smul_val, map_smul_map, inv_mul_cancel, map_one_smul] at this

omit [DecidableEq V] in
/-- **Lemma 5.7.1**, equivariance: for an invariant family `S`, the vertex map of `splitMap`
commutes with the action. -/
theorem split_smul (g : G) (σ : Face L₀) : split L₀ S (g • σ) = g • split L₀ S σ := by
  by_cases h : σ.1 ∈ S
  · have h' : (g • σ).1 ∈ S := (smul_mem_iff L₀ S g σ).mpr h
    rw [(split_eq_inl L₀ S (τ := ⟨σ, h⟩)).mpr rfl, (split_eq_inl L₀ S (τ := ⟨g • σ, h'⟩)).mpr rfl]
    rfl
  · have h' : (g • σ).1 ∉ S := fun h' => h ((smul_mem_iff L₀ S g σ).mp h')
    rw [(split_eq_inr L₀ S (τ := ⟨σ, h⟩)).mpr rfl, (split_eq_inr L₀ S (τ := ⟨g • σ, h'⟩)).mpr rfl]
    rfl

/-- **Lemma 5.7.1**: for a simplicial action on `L₀` and an invariant family `S`, the realization
of `splitMap` is equivariant. -/
theorem splitMap_smul (g : G)
    (x : (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
      L₀.toPreAbstractSimplicialComplex).Realization) :
    (splitMap L₀ S).realizationMap (g • x) = g • (splitMap L₀ S).realizationMap x :=
   SimplicialJoin.realizationMap_smul _ _ (splitMap L₀ S) (split_smul L₀ S) g x

/-- **Lemma 5.7.1**, the map of spaces: the equivariant map `|L₀| → |Δ₀(L₁) * Δ₀(L₂)|`, the
realization of `splitMap` after the inverse of the subdivision homeomorphism `|sd L₀| ≃ |L₀|`. -/
def splitEquivariantMap :
    EquivariantMap G L₀.Realization
      ((orderComplex (FacesIn L₀ S)).join (orderComplex (FacesIn L₀ Sᶜ))).Realization where
  toContinuousMap := (splitMap L₀ S).realizationMap.comp
    ⟨(barycentricSubdivisionRealizationHomeomorph L₀).symm,
      (barycentricSubdivisionRealizationHomeomorph L₀).symm.continuous⟩
  map_smul' g x := by
    change (splitMap L₀ S).realizationMap ((barycentricSubdivisionRealizationHomeomorph L₀).symm
      (g • x)) = _
    rw [barycentricSubdivisionRealizationHomeomorph_symm_smul, splitMap_smul]
    rfl

/-! ### The polyhedron of a subcomplex -/

/-- The inclusion of the faces in `S` into the face poset of `L₀`. -/
def FacesIn.incl : FacesIn L₀ S →o Face L₀.toPreAbstractSimplicialComplex :=
  ⟨fun σ => σ.face, fun _ _ h => h⟩

/-- The simplicial map `Δ₀(L₀ ∩ S) → sd L₀` induced by the inclusion of face posets. -/
def inclMap : PreAbstractSimplicialComplex.SimplicialMap
    (orderComplex (FacesIn L₀ S)).toPreAbstractSimplicialComplex
    (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
      L₀.toPreAbstractSimplicialComplex).toPreAbstractSimplicialComplex :=
  orderComplexMap (FacesIn.incl L₀ S)

@[simp] theorem inclMap_apply (σ : FacesIn L₀ S) : inclMap L₀ S σ = σ.face :=
  orderComplexMap_apply _ _

/-- A point of `|sd L₀|` whose support consists of faces contained in a face `m` of `L₀` is sent
by the subdivision homeomorphism to a point supported on `m`. -/
theorem support_barycentricSubdivisionRealizationMap_subset
    (x : (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
      L₀.toPreAbstractSimplicialComplex).Realization)
    {m : Finset V} (hm : ∀ σ ∈ x.1.support, σ.1 ⊆ m) :
    (barycentricSubdivisionRealizationMap L₀ x).1.support ⊆ m := by
  intro v hv
  by_contra hvm
  apply Finsupp.mem_support_iff.mp hv
  rw [barycentricSubdivisionRealizationMap_val,
    barycentricSubdivisionLinearMap_eq_linearCombination, Finsupp.linearCombination_apply,
    Finsupp.sum_apply]
  refine Finset.sum_eq_zero fun σ hσ => ?_
  have hv' : v ∉ σ.1 := fun h => hvm (hm σ hσ h)
  simp [faceBarycenter_apply, hv']

variable (G) in
/-- The polyhedron `‖L‖ ⊆ |L₀|` of an invariant subcomplex `L`: the points whose support is a
face of `L`, with the restricted action. -/
def polyhedron (L : PreAbstractSimplicialComplex V) [IsInvariant G (L : Set (Finset V))] :
    SubMulAction G L₀.Realization where
  carrier := {x | x.1.support ∈ L}
  smul_mem' g x hx := by
    change (g • x).1.support ∈ L
    rw [realizationMulAction_smul_val, Finsupp.mapDomain_support_of_injective
      (MulAction.injective g)]
    have := IsInvariant.smul_mem (S := (L : Set (Finset V))) g hx
    rw [Finset.map_eq_image] at this
    exact this

theorem mem_polyhedron {L : PreAbstractSimplicialComplex V} [IsInvariant G (L : Set (Finset V))]
    {x : L₀.Realization} : x ∈ polyhedron G L₀ L ↔ x.1.support ∈ L := Iff.rfl

/-- The image of `|Δ₀(L)| → |sd L₀| → |L₀|` lies in the polyhedron of `L`: the support of a point
of `|Δ₀(L)|` is a chain of faces of `L`, and its image is supported on the largest of them. -/
theorem barycentricSubdivisionRealizationMap_inclMap_mem (L : PreAbstractSimplicialComplex V)
    [IsInvariant G (L : Set (Finset V))]
    (y : (orderComplex (FacesIn L₀ (L : Set (Finset V)))).Realization) :
    barycentricSubdivisionRealizationMap L₀ ((inclMap L₀ (L : Set (Finset V))).realizationMap y) ∈
      polyhedron G L₀ L := by
  have hy := (orderComplex _).support_mem y
  rw [mem_orderComplex_iff] at hy
  obtain ⟨τ, hτ, hmax⟩ := y.1.support.exists_max_image (fun τ => τ.face.1.card) hy.1
  have hsub : ∀ τ' ∈ y.1.support, τ'.face.1 ⊆ τ.face.1 := by
    intro τ' hτ'
    rcases eq_or_ne τ' τ with h | h
    · rw [h]
    rcases hy.2 hτ' hτ h with h' | h'
    · exact h'
    · rw [Finset.eq_of_subset_of_card_le h' (hmax τ' hτ')]
  have hsupp := support_barycentricSubdivisionRealizationMap_subset L₀
    ((inclMap L₀ (L : Set (Finset V))).realizationMap y) (m := τ.face.1) (by
      intro σ hσ
      rw [PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val] at hσ
      obtain ⟨τ', hτ', rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hσ)
      rw [inclMap_apply]
      exact hsub τ' hτ')
  have hne := L₀.isRelLowerSet_faces.prop_of_mem (L₀.support_mem
    (barycentricSubdivisionRealizationMap L₀ ((inclMap L₀ (L : Set (Finset V))).realizationMap y)))
  exact (L.isRelLowerSet_faces τ.mem).2 hsupp hne

/-- **Toward Theorem 5.7.2**: `Δ₀(L) ≅ sd L` maps equivariantly to the polyhedron of `L`. -/
def toPolyhedron (L : PreAbstractSimplicialComplex V) [IsInvariant G (L : Set (Finset V))] :
    EquivariantMap G (orderComplex (FacesIn L₀ (L : Set (Finset V)))).Realization
      (polyhedron G L₀ L) where
  toFun y := ⟨_, barycentricSubdivisionRealizationMap_inclMap_mem L₀ L y⟩
  continuous_toFun := Continuous.subtype_mk
    ((continuous_barycentricSubdivisionRealizationMap L₀).comp
      (inclMap L₀ (L : Set (Finset V))).realizationMap.continuous) _
  map_smul' g y := by
    apply Subtype.ext
    change barycentricSubdivisionRealizationMap L₀
        ((inclMap L₀ (L : Set (Finset V))).realizationMap (g • y)) =
      g • barycentricSubdivisionRealizationMap L₀
        ((inclMap L₀ (L : Set (Finset V))).realizationMap y)
    rw [SimplicialJoin.realizationMap_smul _ _ (inclMap L₀ (L : Set (Finset V)))
      (fun _ _ => by rw [inclMap_apply, inclMap_apply]; rfl),
      barycentricSubdivisionRealizationMap_smul]

end Equivariance

/-! ### Theorem 5.7.2 -/

section Inequality

variable [DecidableEq V] [Finite V] (L₀ : AbstractSimplicialComplex V) [MulAction ℤˣ V]
  [L₀.IsSimplicialAction ℤˣ]

attribute [local instance] AbstractSimplicialComplex.realizationMulAction

/-- **Theorem 5.7.2** of J. Matoušek, *Using the Borsuk–Ulam Theorem* (Sarkaria's inequality), in
the additive form: for a finite simplicial `ℤ₂`-complex `L₀` and an invariant subcomplex `L`,
`ind L₀ + 1 ≤ (ind ‖L‖ + 1) + (ind Δ(L₀ ∖ L) + 1)`, where `+ 1` is `WithBot.succ`
(`-1 ↦ 0`, `∞ ↦ ∞`). -/
theorem succ_ind_le_add (L : PreAbstractSimplicialComplex V)
    [IsInvariant ℤˣ (L : Set (Finset V))] :
    WithBot.succ (Z2.ind L₀.Realization) ≤
      WithBot.succ (Z2.ind (polyhedron ℤˣ L₀ L)) +
        WithBot.succ (Z2.ind (orderComplex (FacesIn L₀ (L : Set (Finset V))ᶜ)).Realization) := by
  calc WithBot.succ (Z2.ind L₀.Realization)
      ≤ WithBot.succ (Z2.ind ((orderComplex (FacesIn L₀ (L : Set (Finset V)))).join
          (orderComplex (FacesIn L₀ (L : Set (Finset V))ᶜ))).Realization) :=
        WithBot.succ_le_succ (Z2.ind_le_of_equivariantMap (splitEquivariantMap L₀ _))
    _ ≤ WithBot.succ (Z2.ind (orderComplex (FacesIn L₀ (L : Set (Finset V)))).Realization) +
          WithBot.succ (Z2.ind (orderComplex (FacesIn L₀ (L : Set (Finset V))ᶜ)).Realization) :=
        Z2.ind_join_succ_le _ _
    _ ≤ _ := add_le_add_left (WithBot.succ_le_succ
          (Z2.ind_le_of_equivariantMap (toPolyhedron L₀ L))) _

end Inequality


end TopComb.Sarkaria
