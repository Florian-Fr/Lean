module

public import TopComb.EquivariantHomotopy.StableStemSplitting.StemRing
public import TopComb.EquivariantHomotopy.StableStem.BurnsideIso

/-!
# The summands of the splitting of `ω₀ᴳ`, and the basis `(x_H)`

Let `G` be a finite group, `H` a subgroup, `W = NH/H` and `EW` a classifying space of the family
`{1}` of `W`. The main results of this file are:

* `TopComb.bijective_zsmul_freeUnit`, `TopComb.freeUnitEquiv`: the group `ω₀ᵂ(S⁰; EW⁺)` is infinite
  cyclic with generator `1_H` (T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, (8.2),
  p. 156);
* `TopComb.IsConjugacyRepresentatives.stemIndexBasis`,
  `TopComb.IsConjugacyRepresentatives.stemIndexBasis_eq_stemSplitting`: the elements
  `x_H = ζ_H(1_H)` form a basis of `ω₀ᴳ`, where `H` runs through a complete set of representatives
  of the conjugacy classes of subgroups (p. 156);
* `TopComb.burnsideStemEquiv_quotient`: the isomorphism from the Burnside ring to `ω₀ᴳ` sends the
  class of `G/H` to `x_H` (loc. cit., (8.4), (8.5), p. 157).

The first statement is derived from the splitting theorem: the elements `ζ_H(1_H) = I(G/H)` form a
basis of `ω₀ᴳ`, and `ω₀ᴳ` is the direct sum of the images of the maps `ζ_H`.
-/

@[expose] public section

noncomputable section

open Set Topology Module OnePoint TauCeti unitInterval

namespace TopComb

universe u w

attribute [local instance] continuousConstSMul_of_discreteSpace

/-! ### Representatives of conjugacy classes and orbit types -/

section Representatives

variable {G : Type*} [Group G] {J : Type*} {H : J → Subgroup G}

/-- A family of subgroups is a complete set of representatives of the conjugacy classes if and only
if each orbit type is the type of exactly one member. -/
theorem isConjugacyRepresentatives_iff_bijective :
    IsConjugacyRepresentatives H ↔ Function.Bijective fun j ↦ OrbitType.mk (H j) := by
  constructor
  · intro h
    refine ⟨fun j j' hj ↦ ?_, fun o ↦ ?_⟩
    · obtain ⟨g, hg⟩ := OrbitType.mk_eq_mk_iff.1 hj.symm
      exact h.eq_of_conj j j' g hg.symm
    · obtain ⟨j, g, hg⟩ := h.exists_eq o.out
      refine ⟨j, ?_⟩
      rw [← OrbitType.mk_out o]
      exact OrbitType.mk_eq_mk_iff.2 ⟨g, hg.symm⟩
  · intro h
    refine ⟨fun L ↦ ?_, fun j j' g hj ↦ ?_⟩
    · obtain ⟨j, hj⟩ := h.2 (OrbitType.mk L)
      obtain ⟨g, hg⟩ := OrbitType.mk_eq_mk_iff.1 hj
      exact ⟨j, g, hg.symm⟩
    · exact h.1 (OrbitType.mk_eq_mk_iff.2 ⟨g, hj.symm⟩).symm

/-- Each subgroup is a member of a complete set of representatives. -/
theorem exists_isConjugacyRepresentatives_mem {G : Type u} [Group G] (H : Subgroup G) :
    ∃ (J : Type u) (K : J → Subgroup G) (j : J), IsConjugacyRepresentatives K ∧ K j = H := by
  classical
  let K : OrbitType G → Subgroup G := fun o ↦ if o = OrbitType.mk H then H else o.out
  have hK (o : OrbitType G) : OrbitType.mk (K o) = o := by
    by_cases h : o = OrbitType.mk H
    · rw [h]
      exact congrArg OrbitType.mk (ite_eq_left rfl)
    · exact (congrArg OrbitType.mk (ite_eq_right h)).trans (OrbitType.mk_out o)
  refine ⟨OrbitType G, K, OrbitType.mk H, isConjugacyRepresentatives_iff_bijective.2 ?_,
    ite_eq_left rfl⟩
  rw [funext hK]
  exact Function.bijective_id

/-- The bijection between the members of a complete set of representatives and the orbit types. -/
def IsConjugacyRepresentatives.orbitTypeEquiv (hH : IsConjugacyRepresentatives H) :
    J ≃ OrbitType G :=
  Equiv.ofBijective _ (isConjugacyRepresentatives_iff_bijective.1 hH)

end Representatives

/-! ### Independence of the classifying space and of the point -/

section Independence

variable {W : Type*} [Group W] {E E' : Type*} [TopologicalSpace E] [MulAction W E]
  [TopologicalSpace E'] [MulAction W E']

/-- Homotopic `W`-maps `E → E'` give homotopic pointed maps `E⁺ → E'⁺`. -/
theorem AddBasepoint.map_homotopic {φ ψ : EquivariantMap W E E'} (h : EquivariantHomotopic φ ψ) :
    PointedEquivariantHomotopic (AddBasepoint.map φ) (AddBasepoint.map ψ) := by
  obtain ⟨h⟩ := h
  refine ⟨{
    toFun := fun p ↦ Sum.map (fun e ↦ h (p.1, e)) id p.2
    continuous_toFun := ?_
    map_zero_left := fun z ↦ ?_
    map_one_left := fun z ↦ ?_
    prop' := fun t g z ↦ ?_ }, fun _ ↦ rfl⟩
  · refine (Homeomorph.prodSumDistrib (X := I) (Y := E) (Z := Unit)).symm.comp_continuous_iff'.1
      (continuous_sum_dom.2 ⟨continuous_inl.comp h.continuous, continuous_inr.comp continuous_snd⟩)
  · rcases z with e | e
    · exact congrArg Sum.inl (h.apply_zero e)
    · rfl
  · rcases z with e | e
    · exact congrArg Sum.inl (h.apply_one e)
    · rfl
  · rcases z with e | e
    · exact congrArg Sum.inl (h.map_smul t g e)
    · rfl

/-- The composition of the maps `E⁺ → E'⁺ → E''⁺`. -/
theorem AddBasepoint.map_comp {E'' : Type*} [TopologicalSpace E''] [MulAction W E'']
    (ψ : EquivariantMap W E' E'') (φ : EquivariantMap W E E') :
    (AddBasepoint.map ψ).comp (AddBasepoint.map φ) = AddBasepoint.map (ψ.comp φ) :=
  Subtype.ext (EquivariantMap.ext fun t ↦ by rcases t with t | t <;> rfl)

/-- The map `E⁺ → E⁺` of the identity. -/
theorem AddBasepoint.map_id : AddBasepoint.map (.id W E) = .id W (Sum.inr ()) :=
  Subtype.ext (EquivariantMap.ext fun t ↦ by rcases t with t | t <;> rfl)

end Independence

section Classifying

variable {W : Type u} [Group W] [TopologicalSpace W] {E E' : Type u} [TopologicalSpace E]
  [MulAction W E] [TopologicalSpace E'] [MulAction W E']

/-- A `W`-map `E → E'` between classifying spaces for the same family induces an isomorphism
`ω₀ᵂ(S⁰; E⁺) → ω₀ᵂ(S⁰; E'⁺)`. -/
theorem IsFamilyClassifying.bijective_map_addBasepoint {𝔉 : Set (Subgroup W)}
    (hE : IsFamilyClassifying 𝔉 E) (hE' : IsFamilyClassifying 𝔉 E') (φ : EquivariantMap W E E') :
    Function.Bijective (StableClasses.map (.id W _) (AddBasepoint.map φ) :
      StableClasses (ZeroSphere.fix.{u} W) (AddBasepoint.smul_base (G := W) (Z := E)) →
        StableClasses (ZeroSphere.fix.{u} W) (AddBasepoint.smul_base (G := W) (Z := E'))) := by
  obtain ⟨ψ, h1, h2⟩ := hE.exists_inverse hE' φ
  exact (StableClasses.mapAddEquiv (.id W _) (AddBasepoint.map φ) (.id W _) (AddBasepoint.map ψ)
    (.refl _) (.refl _) (by
      rw [AddBasepoint.map_comp, ← AddBasepoint.map_id]
      exact AddBasepoint.map_homotopic h1) (by
        rw [AddBasepoint.map_comp, ← AddBasepoint.map_id]
        exact AddBasepoint.map_homotopic h2)).bijective

/-- A classifying space for a family with a member is not empty. -/
theorem IsFamilyClassifying.nonempty_carrier {𝔉 : Set (Subgroup W)}
    (hE : IsFamilyClassifying 𝔉 E) {K : Subgroup W} (hK : K ∈ 𝔉) : Nonempty E :=
  let ⟨f⟩ := hE.nonempty_map (isFamilyNumerable_quotient (G := W) hK)
  ⟨f ((1 : W) : W ⧸ K)⟩

/-- **The element** `1 ∈ ω₀ᵂ(S⁰; EW⁺)` does not depend on the choice of the point of `EW`. -/
theorem IsFamilyClassifying.freeUnit_eq [Finite W] [DiscreteTopology W]
    (hE : IsFamilyClassifying {(⊥ : Subgroup W)} E) (e e' : E) :
    freeUnit.{u} (W := W) e = freeUnit.{u} (W := W) e' := by
  have := continuousSMul_of_discreteTopology W W
  let a (e : E) : EquivariantMap W W E :=
    ⟨⟨fun w ↦ w • e, continuous_of_discreteTopology⟩, fun g w ↦ mul_smul (α := W) g w e⟩
  have h1 (e : E) : freeUnit.{u} (W := W) e =
      StableClasses.map (.id W _) (AddBasepoint.map (a e)) (freeUnit.{u} (W := W) (1 : W)) := by
    rw [map_freeUnit]
    exact congrArg freeUnit.{u} (one_smul W e).symm
  rw [h1 e, h1 e']
  exact StableClasses.map_congr (.refl _) (AddBasepoint.map_homotopic
    (hE.equivariantHomotopic _ _)) _

end Classifying

/-! ### The basis of `ω₀ᴳ` -/

section Basis

variable {G : Type} [Group G] [Finite G] {J : Type*} {H : J → Subgroup G}

/-- The basis `(I(G/H_j))` of `ω₀ᴳ`, for a complete set `(H_j)` of representatives of the
conjugacy classes of subgroups. -/
def IsConjugacyRepresentatives.stemIndexBasis (hH : IsConjugacyRepresentatives H) :
    Basis J ℤ (StableStem G) :=
  (stemBasis G).reindex hH.orbitTypeEquiv.symm

/-- The members of the basis are the indices `I(G/H_j)`. -/
theorem IsConjugacyRepresentatives.stemIndexBasis_apply (hH : IsConjugacyRepresentatives H)
    (j : J) : hH.stemIndexBasis j = stemIndex G (G ⧸ H j) := by
  rw [stemIndexBasis, Basis.reindex_apply, Equiv.symm_symm]
  exact stemBasis_mk (H j)

/-- The index of the one-point orbit `G/G` is the unit of `ω₀ᴳ`. -/
theorem stemIndex_quotient_top : stemIndex G (G ⧸ (⊤ : Subgroup G)) = 1 := by
  have h1 : ∀ x y : G ⧸ (⊤ : Subgroup G), x = y := fun x y ↦ by
    induction x using QuotientGroup.induction_on
    induction y using QuotientGroup.induction_on
    exact QuotientGroup.eq.2 (Subgroup.mem_top _)
  rw [← stemIndex_unit]
  exact (stemIndex_eq_iff _ _).2 ⟨{
    toFun := fun _ ↦ ()
    invFun := fun _ ↦ ((1 : G) : G ⧸ (⊤ : Subgroup G))
    left_inv := fun _ ↦ h1 _ _
    right_inv := fun _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl }⟩

/-- **The nonequivariant stable stem** `ω₀ ≅ ℤ`: for a group with one element the group `ω₀ᴳ` is
infinite cyclic, and the class of the identity is a generator. -/
theorem bijective_zsmul_one_stableStem [Subsingleton G] :
    Function.Bijective fun n : ℤ ↦ n • (1 : StableStem G) := by
  have h1 : IsConjugacyRepresentatives fun _ : Unit ↦ (⊤ : Subgroup G) :=
    ⟨fun _ ↦ ⟨(), 1, Subsingleton.elim _ _⟩, fun _ _ _ _ ↦ rfl⟩
  have h2 := h1.stemIndexBasis.equivFun.symm.bijective.comp
    (Equiv.funUnique Unit ℤ).symm.bijective
  refine (congrArg Function.Bijective (funext fun n ↦ ?_)).mpr h2
  refine Eq.symm ((Basis.equivFun_symm_apply _ _).trans ?_)
  rw [Fintype.sum_unique, h1.stemIndexBasis_apply, stemIndex_quotient_top]
  rfl

variable [TopologicalSpace G] [DiscreteTopology G] {E : J → Type} [∀ j, TopologicalSpace (E j)]
  [∀ j, MulAction (NormalizerQuotient (H j)) (E j)]
  [∀ j, ContinuousSMul (NormalizerQuotient (H j)) (E j)]

/-- **The basis** `(x_H)` **of** `ω₀ᴳ` (T. tom Dieck, *Transformation Groups*, p. 156): the members
of the basis are the images `x_H = ζ_H(1_H)` of the elements `1_H` under the splitting maps, where
`H` runs through a complete set of representatives of the conjugacy classes of subgroups of the
finite group `G`. -/
theorem IsConjugacyRepresentatives.stemIndexBasis_eq_stemSplitting
    (hH : IsConjugacyRepresentatives H) (e : ∀ j, E j) (j : J) :
    hH.stemIndexBasis j = stemSplitting (H j) (E j) (freeUnit (e j)) := by
  rw [stemSplitting_freeUnit]
  exact hH.stemIndexBasis_apply j

end Basis

/-- **The isomorphism** `I : A(G) → ω₀ᴳ` **and the basis** `(x_H)`: the class of `G/H` is sent to
`x_H = ζ_H(1_H)` (T. tom Dieck, *Transformation Groups*, (8.4) and (8.5), p. 157). -/
theorem burnsideStemEquiv_quotient {G : Type} [Group G] [Finite G] [TopologicalSpace G]
    [DiscreteTopology G] (H : Subgroup G) {E : Type} [TopologicalSpace E]
    [MulAction (NormalizerQuotient H) E] [ContinuousSMul (NormalizerQuotient H) E] (e : E) :
    burnsideStemEquiv G (BurnsideRing.classOf (G ⧸ H)) = stemSplitting H E (freeUnit.{0} e) := by
  rw [burnsideStemEquiv_classOf, stemSplitting_freeUnit]

/-! ### The summands -/

section Summands

variable {G : Type} [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G]

/-- For a complete set of representatives of the conjugacy classes of subgroups all summands are
infinite cyclic with generator `1_H`. -/
theorem bijective_zsmul_freeUnit_of_representatives {J : Type*} [Fintype J] {H : J → Subgroup G}
    (hH : IsConjugacyRepresentatives H) {E : J → Type} [∀ j, TopologicalSpace (E j)]
    [∀ j, MulAction (NormalizerQuotient (H j)) (E j)]
    [∀ j, ContinuousSMul (NormalizerQuotient (H j)) (E j)]
    (hE : ∀ j, IsFamilyClassifying (G := NormalizerQuotient (H j)) {⊥} (E j)) (e : ∀ j, E j)
    (j : J) : Function.Bijective fun n : ℤ ↦ n • freeUnit.{0} (W := NormalizerQuotient (H j))
      (e j) := by
  classical
  have h1 := bijective_sum_stemSplitting E hH hE
  have h2 : Function.Bijective ((fun a : ∀ j, StableClasses
      (ZeroSphere.fix.{0} (NormalizerQuotient (H j)))
        (AddBasepoint.smul_base (G := NormalizerQuotient (H j)) (Z := E j)) ↦
          ∑ j, stemSplitting (H j) (E j) (a j)) ∘
      Pi.map fun j (n : ℤ) ↦ n • freeUnit.{0} (W := NormalizerQuotient (H j)) (e j)) := by
    refine (congrArg Function.Bijective (funext fun n ↦ ?_)).mpr
      hH.stemIndexBasis.equivFun.symm.bijective
    refine Eq.trans ?_ (Basis.equivFun_symm_apply _ n).symm
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hH.stemIndexBasis_apply, ← stemSplitting_freeUnit (H j) (e j)]
    exact map_zsmul _ _ _
  have h3 : Function.Bijective (Pi.map fun j (n : ℤ) ↦
      n • freeUnit.{0} (W := NormalizerQuotient (H j)) (e j)) :=
    (Function.Bijective.of_comp_iff' h1 _).1 h2
  refine ⟨Pi.map_injective.1 h3.1 j, fun z ↦ ?_⟩
  obtain ⟨n, hn⟩ := h3.2 (Function.update (fun _ ↦ 0) j z)
  exact ⟨n j, (congrFun hn j).trans (Function.update_self ..)⟩

/-- **(8.2)** of T. tom Dieck, *Transformation Groups*, p. 156, for a finite group `G`: for a
subgroup `H` and a classifying space `EW` of `W = NH/H` the group `ω₀ᵂ(S⁰; EW⁺)` is infinite cyclic,
and `1_H` is a generator. -/
theorem bijective_zsmul_freeUnit (H : Subgroup G) {E : Type} [TopologicalSpace E]
    [MulAction (NormalizerQuotient H) E] [ContinuousSMul (NormalizerQuotient H) E]
    (hE : IsFamilyClassifying (G := NormalizerQuotient H) {⊥} E) (e : E) :
    Function.Bijective fun n : ℤ ↦ n • freeUnit.{0} (W := NormalizerQuotient H) e := by
  obtain ⟨J, K, j, hK, rfl⟩ := exists_isConjugacyRepresentatives_mem H
  have := hK.finite
  have := Fintype.ofFinite J
  have hE' (i : J) := isFamilyClassifying_familyClassifyingSpace
    (G := NormalizerQuotient (K i)) {⊥}
  have e' (i : J) := ((hE' i).nonempty_carrier (Set.mem_singleton _)).some
  have h1 := bijective_zsmul_freeUnit_of_representatives hK hE' e' j
  obtain ⟨φ⟩ := (hE' j).nonempty_map hE.isFamilyNumerable
  have h2 := hE.bijective_map_addBasepoint (hE' j) φ
  refine (Function.Bijective.of_comp_iff' h2 _).1 ?_
  convert h1 using 1
  funext n
  refine (map_zsmul (StableClasses.mapHom (.id _ _) (AddBasepoint.map φ)) n _).trans ?_
  exact congrArg (n • ·) ((map_freeUnit φ e).trans (IsFamilyClassifying.freeUnit_eq (hE' j) _ _))

/-- **The isomorphism** `ℤ ≅ ω₀ᵂ(S⁰; EW⁺)`, `n ↦ n 1_H`, `W = NH/H` (T. tom Dieck, *Transformation
Groups*, (8.2), p. 156). -/
def freeUnitEquiv (H : Subgroup G) {E : Type} [TopologicalSpace E]
    [MulAction (NormalizerQuotient H) E] [ContinuousSMul (NormalizerQuotient H) E]
    (hE : IsFamilyClassifying (G := NormalizerQuotient H) {⊥} E) (e : E) :
    ℤ ≃+ StableClasses (ZeroSphere.fix.{0} (NormalizerQuotient H))
      (AddBasepoint.smul_base (G := NormalizerQuotient H) (Z := E)) :=
  AddEquiv.ofBijective (zmultiplesHom _ (freeUnit.{0} (W := NormalizerQuotient H) e))
    (bijective_zsmul_freeUnit H hE e)

/-- The isomorphism sends `n` to `n 1_H`. -/
theorem freeUnitEquiv_apply (H : Subgroup G) {E : Type} [TopologicalSpace E]
    [MulAction (NormalizerQuotient H) E] [ContinuousSMul (NormalizerQuotient H) E]
    (hE : IsFamilyClassifying (G := NormalizerQuotient H) {⊥} E) (e : E) (n : ℤ) :
    freeUnitEquiv H hE e n = n • freeUnit.{0} (W := NormalizerQuotient H) e := rfl

end Summands

end TopComb
