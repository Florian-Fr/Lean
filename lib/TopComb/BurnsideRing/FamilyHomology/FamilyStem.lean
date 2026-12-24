module

public import TopComb.BurnsideRing.FamilyHomology.FamilyExactSequence
public import TopComb.BurnsideRing.FamilyHomology.FamilyInjectivity
public import TopComb.BurnsideRing.FamilyHomology.FamilyMarks

/-!
# The groups `A(G; 𝔉₁, 𝔉₂)` and stable equivariant homotopy

Let `𝔉₂ ⊆ 𝔉₁` be families of subgroups of the finite group `G` with a pair `E = (E₁, E₂)` of
classifying spaces. In stable equivariant homotopy, `ω_*ᴳ[𝔉₁, 𝔉₂] = ω_*ᴳ(E ∧ S⁰)`, the isomorphism
`ω₀ᴳ ≅ A(G)` induces isomorphisms

`ω₀ᴳ(E₁⁺) ≅ A(G; 𝔉₁)` and `ω₀ᴳ[𝔉₁, 𝔉₂] ≅ A(G; 𝔉₁)/A(G; 𝔉₂) = A(G; 𝔉₁, 𝔉₂)`.

* `stemBurnsideEquiv`: the isomorphism `ω₀ᴳ(S⁰) ≅ A(G)` for the stable homology theory `ω_*ᴳ`.
* `familyIndex`: the composite `ω₀ᴳ(F⁺ ∧ S⁰) → ω₀ᴳ(S⁰) ≅ A(G)`. For a classifying space `F` of `𝔉`
  it is injective with image `A(G; 𝔉)` (`familyIndex_injective`, `range_familyIndex`).
* `exists_familyQuotientEquiv`: the isomorphism `A(G; 𝔉₁, 𝔉₂) ≅ ω₀ᴳ[𝔉₁, 𝔉₂]`.

This is Exercise 3 of (10.22) in Chapter IV of T. tom Dieck, *Transformation Groups*, de Gruyter,
1987, p. 292.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Set TauCeti

namespace TopComb.StableHomologyTheory

open PointedGSpace FinGSet BurnsideRing

variable {G : Type} [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G]
  {C : ObjectProperty (PointedGSpace.{0} G)} (hC : IsFamilyStable C)
  (hS : C (pointedZeroSphere G))

/-- **The isomorphism `ω₀ᴳ(S⁰) ≅ A(G)`.** -/
def stemBurnsideEquiv : ((stableHomotopy C).h ((stableHomotopy C).ι 0)).obj
    ⟨pointedZeroSphere G, hS⟩ ≃+ BurnsideRing G :=
  (stableHomotopyTheoryIntEquiv (pointedZeroSphere G) 0
    (⟨pointedZeroSphere G, hS⟩ : C.FullSubcategory)).symm.trans
      ((zeroStemEquiv G).trans (burnsideStemEquiv G).symm.toAddEquiv)

omit [TopologicalSpace G] [DiscreteTopology G] in
/-- The value of `ω₀ᴳ(S⁰) ≅ A(G)` on a stable class. -/
theorem burnsideStemEquiv_stemBurnsideEquiv
    (z : StableClasses (ZeroSphere.fix.{0} G) (ZeroSphere.fix.{0} G)) :
    burnsideStemEquiv G (stemBurnsideEquiv hS (stableHomotopyTheoryIntEquiv (pointedZeroSphere G) 0
      (⟨pointedZeroSphere G, hS⟩ : C.FullSubcategory) z)) = zeroStemEquiv G z := by
  refine ((burnsideStemEquiv G).apply_symm_apply _).trans (congrArg (zeroStemEquiv G) ?_)
  exact (stableHomotopyTheoryIntEquiv (pointedZeroSphere G) 0
    (⟨pointedZeroSphere G, hS⟩ : C.FullSubcategory)).symm_apply_apply z

omit [TopologicalSpace G] [DiscreteTopology G] in
/-- If the base point is the only `K`-fixed point of `Y`, then the elements of `ω₀ᴳ(S⁰) ≅ A(G)`
which come from `ω₀ᴳ(Y)` have mark `φ_K = 0`. -/
theorem mark_stemBurnsideEquiv_map {Y : C.FullSubcategory}
    (f : Y ⟶ (⟨pointedZeroSphere G, hS⟩ : C.FullSubcategory)) {K : Subgroup G}
    (hK : ∀ y : Y.obj, (∀ k ∈ K, k • y = y) → y = Y.obj.pt)
    (x : ((stableHomotopy C).h ((stableHomotopy C).ι 0)).obj Y) :
    mark K (stemBurnsideEquiv hS (((stableHomotopy C).h _).map f x)) = 0 := by
  obtain ⟨z, rfl⟩ := (stableHomotopyTheoryIntEquiv (pointedZeroSphere G) 0 Y).surjective x
  rw [← stemDegree_burnsideStemEquiv]
  refine Eq.trans (congrArg (fun y ↦ stemDegree K (burnsideStemEquiv G (stemBurnsideEquiv hS y)))
    (stableHomotopyTheoryIntEquiv_map 0 f z).symm) ?_
  exact (congrArg (stemDegree K) (burnsideStemEquiv_stemBurnsideEquiv hS _)).trans
    (stemDegree_map_eq_zero (hy₀ := Y.obj.smul_pt) (map f.hom) hK z)

/-- For an `L`-fixed point `y` of `Y` with image `1 ∈ S⁰`, the class `[G/L]` comes from `ω₀ᴳ(Y)`. -/
theorem exists_stemBurnsideEquiv_map_eq {Y : C.FullSubcategory}
    (f : Y ⟶ (⟨pointedZeroSphere G, hS⟩ : C.FullSubcategory)) {L : Subgroup G} (y : Y.obj)
    (hy : ∀ k ∈ L, k • y = y) (hfy : (map f.hom).1 y = (Sum.inl PUnit.unit : ZeroSphere.{0})) :
    ∃ x, stemBurnsideEquiv hS (((stableHomotopy C).h _).map f x) = orbitClass (OrbitType.mk L) := by
  let c : PointedEquivariantMap G (AddBasepoint (G ⧸ L)) Y.obj (Sum.inr ()) Y.obj.pt :=
    (isOrbitPoint_quotient L).lift Y.obj.smul_pt y hy
  let u : StableClasses (ZeroSphere.fix.{0} G) (AddBasepoint.smul_base (G := G) (Z := G ⧸ L)) :=
    StableClasses.orbitUnit (isOrbitPoint_quotient L)
  refine ⟨stableHomotopyTheoryIntEquiv (pointedZeroSphere G) 0 Y
    (StableClasses.map (.id G _) c u), (burnsideStemEquiv G).injective ?_⟩
  rw [← classOf_quotient, burnsideStemEquiv_classOf, ← zeroStemEquiv_map_orbitUnit]
  refine Eq.trans (congrArg (fun y ↦ burnsideStemEquiv G (stemBurnsideEquiv hS y))
    (stableHomotopyTheoryIntEquiv_map 0 f _).symm) ?_
  refine (burnsideStemEquiv_stemBurnsideEquiv hS _).trans (congrArg (zeroStemEquiv G) ?_)
  refine (StableClasses.map_map (hx₀' := ZeroSphere.fix.{0} G) (hy₀' := Y.obj.smul_pt)
    _ _ _ _ u).trans (congrArg (fun F ↦ StableClasses.map _ F u) ?_)
  refine (isOrbitPoint_quotient L).ext_map ?_
  refine Eq.trans ?_ ((isOrbitPoint_quotient L).lift_self _ _ _).symm
  exact (congrArg (map f.hom).1 ((isOrbitPoint_quotient L).lift_self _ _ _)).trans hfy

section Family

variable (F : Type) [TopologicalSpace F] [MulAction G F] [ContinuousSMul G F]

/-- **The index map** `ω₀ᴳ(F⁺ ∧ S⁰) → ω₀ᴳ(S⁰) ≅ A(G)` of a `G`-space `F`. -/
def familyIndex : ((stableHomotopy C).h ((stableHomotopy C).ι 0)).obj
    (hC.halfObj F ⟨pointedZeroSphere G, hS⟩) →+ BurnsideRing G :=
  (stemBurnsideEquiv hS).toAddMonoidHom.comp
    (((stableHomotopy C).h _).map (projHom hC F ⟨pointedZeroSphere G, hS⟩)).hom

variable {F} {𝔉 : Set (Subgroup G)}
  (h𝔉 : ∀ {L K : Subgroup G}, OrbitType.mk L ≤ OrbitType.mk K → K ∈ 𝔉 → L ∈ 𝔉)

include h𝔉

omit [Finite G] [TopologicalSpace G] [DiscreteTopology G] in
theorem isSubgroupFamily_of_closed : IsSubgroupFamily 𝔉 where
  of_conj _ g hL := h𝔉 (OrbitType.mk_le_mk_iff.2 ⟨g, fun _ hk ↦ hk⟩) hL
  of_le _ hK _ hL := h𝔉 (mk_le_mk_of_le hL) hK

omit [Finite G] [DiscreteTopology G] in
/-- A subgroup outside of `𝔉` fixes only the base point of `F⁺ ∧ Y`, if `F` is `𝔉`-numerable. -/
theorem eq_pt_of_fixed (hF : IsFamilyNumerable 𝔉 F) (Y : PointedGSpace.{0} G) {K : Subgroup G}
    (hK : K ∉ 𝔉) (y : relSmash (GTopPair.ofSpace F) Y) (hy : ∀ k ∈ K, k • y = y) :
    y = (relSmash (GTopPair.ofSpace F) Y).pt := by
  induction y using RelSmash.induction with
  | hpt => rfl
  | h e s =>
    by_contra h1
    have h2 : (e, s) ∉ relSmashSub (GTopPair.ofSpace F) Y := fun h2 ↦ h1 (Collapse.mk_of_mem h2)
    exact hK ((isSubgroupFamily_of_closed h𝔉).mem_of_fixed hF (e := e)
      fun k hk ↦ (congrArg Prod.fst ((Collapse.mk_eq_mk_iff h2).1 (hy k hk).symm)).symm)

/-- **The map `ω₀ᴳ(E𝔉⁺) → ω₀ᴳ ≅ A(G)` is injective.** -/
theorem familyIndex_injective (hF : IsFamilyClassifying 𝔉 F) :
    Function.Injective (familyIndex hC hS F) := by
  let S₀ : C.FullSubcategory := ⟨pointedZeroSphere G, hS⟩
  have : T2Space (pointedZeroSphere G) := inferInstanceAs (T2Space (PUnit ⊕ Unit))
  have : ContinuousConstSMul G (pointedZeroSphere G) := ⟨fun _ ↦
    continuous_of_discreteTopology (α := PUnit ⊕ Unit)⟩
  -- the result for the Hausdorff model `F'` of the classifying space
  let F' := FamilyClassifyingSpace 𝔉
  have hF' : IsFamilyClassifying 𝔉 F' := isFamilyClassifying_familyClassifyingSpace 𝔉
  have : T2Space F' := t2Space_familyClassifyingSpace fun L _ ↦ isClosed_discrete _
  have h1 : Function.Injective (familyIndex hC hS F') := (stemBurnsideEquiv hS).injective.comp
    (injective_map_projHom hC (isSubgroupFamily_of_closed h𝔉) hF' S₀)
  obtain ⟨φ⟩ := hF'.nonempty_map hF.isFamilyNumerable
  obtain ⟨ψ⟩ := hF.nonempty_map hF'.isFamilyNumerable
  let φ' : hC.halfObj F S₀ ⟶ hC.halfObj F' S₀ :=
    ObjectProperty.homMk (RelSmash.map (GTopPair.ofMap φ) (𝟙 S₀.obj))
  let ψ' : hC.halfObj F' S₀ ⟶ hC.halfObj F S₀ :=
    ObjectProperty.homMk (RelSmash.map (GTopPair.ofMap ψ) (𝟙 S₀.obj))
  have h2 (y) : familyIndex hC hS F' (((stableHomotopy C).h _).map φ' y) =
      familyIndex hC hS F y := by
    refine congrArg (stemBurnsideEquiv hS) ((map_comp_apply _ φ' (projHom hC F' S₀)
      y).symm.trans ?_)
    refine congrArg (fun f ↦ ((stableHomotopy C).h _).map f y) (ObjectProperty.hom_ext _ ?_)
    exact RelSmash.hom_ext fun _ _ ↦ rfl
  have h3 (y) : ((stableHomotopy C).h ((stableHomotopy C).ι 0)).map ψ'
      (((stableHomotopy C).h _).map φ' y) = y := by
    refine (map_comp_apply _ φ' ψ' y).symm.trans ((map_apply_congr _ (g := 𝟙 _) ?_ y).trans
      (map_id_apply _ _ y))
    have h4 := RelSmash.homotopic_map_left (GTopPair.GHomotopic.ofMap
      (hF.equivariantHomotopic (ψ.comp φ) (.id G F))) S₀.obj
    refine .trans (.of_eq ?_) (h4.trans (.of_eq ?_))
    · exact RelSmash.hom_ext fun _ _ ↦ rfl
    · exact RelSmash.hom_ext fun _ _ ↦ rfl
  exact fun x y h ↦ (h3 x).symm.trans ((congrArg _ (h1 ((h2 x).trans (h.trans (h2 y).symm)))).trans
    (h3 y))

/-- **The image of `ω₀ᴳ(E𝔉⁺) → ω₀ᴳ ≅ A(G)` is the ideal `A(G; 𝔉)`.** -/
theorem range_familyIndex (hF : IsFamilyClassifying 𝔉 F) :
    (familyIndex hC hS F).range = (familyIdeal 𝔉).toAddSubgroup := by
  refine le_antisymm ?_ (familyIdeal_le_of_orbitClass_mem h𝔉 fun L hL ↦ ?_)
  · rintro _ ⟨x, rfl⟩
    refine (mem_familyIdeal_iff_forall_mark_eq_zero h𝔉).2 fun K hK ↦
      mark_stemBurnsideEquiv_map hS _ (eq_pt_of_fixed h𝔉 hF.isFamilyNumerable _ hK) x
  · obtain ⟨φ⟩ := hF.nonempty_map (isFamilyNumerable_quotient hL)
    let e := φ ((1 : G) : G ⧸ L)
    have he : ∀ k ∈ L, k • e = e := fun k hk ↦ (φ.map_smul k _).symm.trans
      (congrArg φ ((isOrbitPoint_quotient L).smul_eq k hk))
    exact exists_stemBurnsideEquiv_map_eq hS (projHom hC F ⟨pointedZeroSphere G, hS⟩)
      (RelSmash.mk (GTopPair.ofSpace F) (pointedZeroSphere G) e (Sum.inl PUnit.unit))
      (fun k hk ↦ congrArg (fun e ↦ RelSmash.mk (GTopPair.ofSpace F) (pointedZeroSphere G) e
        (Sum.inl PUnit.unit)) (he k hk)) rfl

end Family

section Quotient

variable {𝔉₁ 𝔉₂ : Set (Subgroup G)} {E : GTopPair G}
  (hcof : IsGCofibration G (E.sub : Set E.carrier)) (hE : IsFamilyPair 𝔉₁ 𝔉₂ E)
  (h𝔉₁ : ∀ {L K : Subgroup G}, OrbitType.mk L ≤ OrbitType.mk K → K ∈ 𝔉₁ → L ∈ 𝔉₁)
  (h𝔉₂ : ∀ {L K : Subgroup G}, OrbitType.mk L ≤ OrbitType.mk K → K ∈ 𝔉₂ → L ∈ 𝔉₂)

include hE h𝔉₂

/-- **The kernel of `ω₀ᴳ(E₁⁺) → ω₀ᴳ[𝔉₁, 𝔉₂]`** corresponds to the ideal `A(G; 𝔉₂)`. -/
theorem map_toPairHom_eq_zero_iff
    (hinj : Function.Injective (familyIndex hC hS E.carrier))
    (hex : Function.Exact (((stableHomotopy C).h ((stableHomotopy C).ι 0)).map
      (projHom hC (conePair (G := G) E.sub).sub (hC.halfObj E.carrier ⟨pointedZeroSphere G, hS⟩)))
        (((stableHomotopy C).h _).map (toPairHom hC hcof ⟨pointedZeroSphere G, hS⟩)))
    (y : ((stableHomotopy C).h ((stableHomotopy C).ι 0)).obj
      (hC.halfObj E.carrier ⟨pointedZeroSphere G, hS⟩)) :
    ((stableHomotopy C).h _).map (toPairHom hC hcof ⟨pointedZeroSphere G, hS⟩) y = 0 ↔
      familyIndex hC hS E.carrier y ∈ familyIdeal 𝔉₂ := by
  let S₀ : C.FullSubcategory := ⟨pointedZeroSphere G, hS⟩
  constructor
  · intro h
    obtain ⟨z, rfl⟩ := (hex y).1 h
    refine (mem_familyIdeal_iff_forall_mark_eq_zero h𝔉₂).2 fun K hK ↦ ?_
    have h1 := mark_stemBurnsideEquiv_map hS
      (projHom hC (conePair (G := G) E.sub).sub (hC.halfObj E.carrier S₀) ≫
        projHom hC E.carrier S₀)
      (eq_pt_of_fixed h𝔉₂ (isFamilyPair_conePair hE.sub).sub.isFamilyNumerable _ hK) z
    rw [map_comp_apply] at h1
    exact h1
  · intro h
    rw [← Submodule.mem_toAddSubgroup, ← range_familyIndex hC hS h𝔉₂ hE.sub] at h
    obtain ⟨z, hz⟩ := h
    let i : hC.halfObj E.sub S₀ ⟶ hC.halfObj E.carrier S₀ :=
      ObjectProperty.homMk (RelSmash.map (GTopPair.fromSub E) (𝟙 S₀.obj))
    have h1 : familyIndex hC hS E.carrier (((stableHomotopy C).h _).map i z) =
        familyIndex hC hS E.sub z := by
      refine congrArg (stemBurnsideEquiv hS) ((map_comp_apply _ i (projHom hC E.carrier S₀)
        z).symm.trans ?_)
      refine congrArg (fun f ↦ ((stableHomotopy C).h _).map f z) (ObjectProperty.hom_ext _ ?_)
      exact RelSmash.hom_ext fun _ _ ↦ rfl
    rw [← hinj (h1.trans hz), ← map_comp_apply]
    refine map_apply_eq_zero hC _ (.of_eq (RelSmash.hom_ext fun e x ↦ ?_)) z
    exact RelSmash.mk_of_mem (E := E) e.2 x

include h𝔉₁

/-- The isomorphism for pairs of Hausdorff spaces. -/
theorem exists_familyQuotientEquiv_of_t2Space [T2Space E.carrier] :
    ∃ θ : FamilyQuotient 𝔉₁ 𝔉₂ ≃+ ((stableHomotopy C).h ((stableHomotopy C).ι 0)).obj
        (hC.smashObj E hcof ⟨pointedZeroSphere G, hS⟩),
      ∀ y (h : familyIndex hC hS E.carrier y ∈ familyIdeal 𝔉₁),
        θ (Submodule.Quotient.mk ⟨familyIndex hC hS E.carrier y, h⟩) =
          ((stableHomotopy C).h _).map (toPairHom hC hcof ⟨pointedZeroSphere G, hS⟩) y := by
  let S₀ : C.FullSubcategory := ⟨pointedZeroSphere G, hS⟩
  have : T2Space (pointedZeroSphere G) := inferInstanceAs (T2Space (PUnit ⊕ Unit))
  have : T2Space (hC.halfObj E.carrier S₀).obj := t2Space_relSmash_ofSpace E.carrier S₀.obj
  have : ContinuousConstSMul G (pointedZeroSphere G) := ⟨fun _ ↦
    continuous_of_discreteTopology (α := PUnit ⊕ Unit)⟩
  have : ContinuousConstSMul G (hC.halfObj E.carrier S₀).obj :=
    continuousConstSMul_relSmash_ofSpace E.carrier S₀.obj
  have : T2Space (conePair (G := G) E.sub).carrier :=
    inferInstanceAs (T2Space (MilnorJoinPair E.sub PUnit))
  have hinj := familyIndex_injective hC hS h𝔉₁ hE.space
  obtain ⟨hsurj, hex⟩ := surjective_and_exact_map_toPairHom hC (isAdditive_stableHomotopy C) hcof hE
    h𝔉₂ S₀ _ (injective_map_lineHom_projHom hC (isSubgroupFamily_of_closed h𝔉₂)
      (isFamilyPair_conePair hE.sub).sub (hC.halfObj E.carrier S₀))
  have hker := map_toPairHom_eq_zero_iff hC hS hcof hE h𝔉₂ hinj hex
  have hrange := range_familyIndex hC hS h𝔉₁ hE.space
  have hmem (y) : familyIndex hC hS E.carrier y ∈ familyIdeal 𝔉₁ := by
    rw [← Submodule.mem_toAddSubgroup, ← hrange]
    exact ⟨y, rfl⟩
  let e : _ ≃+ ↥(familyIdeal 𝔉₁) := AddEquiv.ofBijective
    ((familyIndex hC hS E.carrier).codRestrict (familyIdeal 𝔉₁) hmem)
    ⟨fun x y h ↦ hinj (congrArg Subtype.val h), fun x ↦ by
      obtain ⟨y, hy⟩ := hrange.ge x.2
      exact ⟨y, Subtype.ext hy⟩⟩
  let q := (((stableHomotopy C).h ((stableHomotopy C).ι 0)).map (toPairHom hC hcof S₀)).hom.comp
    e.symm.toAddMonoidHom
  have hq (x : ↥(familyIdeal 𝔉₁)) : q x = 0 ↔ x.1 ∈ familyIdeal 𝔉₂ := by
    obtain ⟨y, rfl⟩ := e.surjective x
    refine Iff.trans ?_ (hker y)
    change ((stableHomotopy C).h _).map (toPairHom hC hcof S₀) (e.symm (e y)) = 0 ↔ _
    rw [e.symm_apply_apply]
  let p := Submodule.comap (familyIdeal 𝔉₁).subtype (familyIdeal 𝔉₂)
  let θ : (↥(familyIdeal 𝔉₁) ⧸ p.toAddSubgroup) →+ _ :=
    QuotientAddGroup.lift p.toAddSubgroup q fun x hx ↦ (hq x).2 hx
  refine ⟨AddEquiv.ofBijective θ ⟨(injective_iff_map_eq_zero θ).2 fun x hx ↦ ?_, fun z ↦ ?_⟩,
    fun y h ↦ ?_⟩
  · induction x using QuotientAddGroup.induction_on with
    | H x => exact (QuotientAddGroup.eq_zero_iff x).2 ((hq x).1 hx)
  · obtain ⟨y, rfl⟩ := hsurj z
    exact ⟨QuotientAddGroup.mk (e y), congrArg (((stableHomotopy C).h _).map
      (toPairHom hC hcof S₀)) (e.symm_apply_apply y)⟩
  · exact congrArg (((stableHomotopy C).h _).map (toPairHom hC hcof S₀)) (e.symm_apply_apply y)

/-- **The isomorphism `A(G; 𝔉₁, 𝔉₂) ≅ ω₀ᴳ[𝔉₁, 𝔉₂]`**. It sends the class of `x ∈ A(G; 𝔉₁)` to the
image of the element of `ω₀ᴳ(E₁⁺)` with index `x`. -/
theorem exists_familyQuotientEquiv :
    ∃ θ : FamilyQuotient 𝔉₁ 𝔉₂ ≃+ ((stableHomotopy C).h ((stableHomotopy C).ι 0)).obj
        (hC.smashObj E hcof ⟨pointedZeroSphere G, hS⟩),
      ∀ y (h : familyIndex hC hS E.carrier y ∈ familyIdeal 𝔉₁),
        θ (Submodule.Quotient.mk ⟨familyIndex hC hS E.carrier y, h⟩) =
          ((stableHomotopy C).h _).map (toPairHom hC hcof ⟨pointedZeroSphere G, hS⟩) y := by
  let S₀ : C.FullSubcategory := ⟨pointedZeroSphere G, hS⟩
  have hsub : 𝔉₂ ⊆ 𝔉₁ := fun K hK ↦ by
    obtain ⟨φ⟩ := hE.sub.nonempty_map (isFamilyNumerable_quotient hK)
    let e := φ ((1 : G) : G ⧸ K)
    exact (isSubgroupFamily_of_closed h𝔉₁).mem_of_fixed hE.space.isFamilyNumerable (e := e.1)
      fun k hk ↦ congrArg Subtype.val ((φ.map_smul k _).symm.trans
        (congrArg φ ((isOrbitPoint_quotient K).smul_eq k hk)))
  let E' := familyPair 𝔉₁ 𝔉₂
  have hE' : IsFamilyPair 𝔉₁ 𝔉₂ E' := isFamilyPair_familyPair hsub
  have hcof' := isGCofibration_familyPair 𝔉₁ 𝔉₂
  have ht (𝔉 : Set (Subgroup G)) : T2Space (FamilyClassifyingSpace 𝔉) :=
    t2Space_familyClassifyingSpace fun L _ ↦ isClosed_discrete _
  have ht' := ht 𝔉₁
  have ht₂ := ht 𝔉₂
  have : T2Space E'.carrier := inferInstanceAs (T2Space (MilnorJoinPair (FamilyClassifyingSpace 𝔉₂)
    (FamilyClassifyingSpace 𝔉₁)))
  obtain ⟨θ', hθ'⟩ := exists_familyQuotientEquiv_of_t2Space hC hS hcof' hE' h𝔉₁ h𝔉₂
  obtain ⟨f, f', h1, h2, -⟩ := hE.exists_equivalence hE'
  let F : hC.smashObj E hcof S₀ ⟶ hC.smashObj E' hcof' S₀ :=
    ObjectProperty.homMk (RelSmash.map f (𝟙 S₀.obj))
  let F' : hC.smashObj E' hcof' S₀ ⟶ hC.smashObj E hcof S₀ :=
    ObjectProperty.homMk (RelSmash.map f' (𝟙 S₀.obj))
  have hF := bijective_map_of_homotopic (T := stableHomotopy C) F F'
    (by
      have h3 := RelSmash.homotopic_map_left h1 S₀.obj
      rwa [RelSmash.map_id, ← Category.id_comp (𝟙 S₀.obj), RelSmash.map_comp] at h3)
    (by
      have h3 := RelSmash.homotopic_map_left h2 S₀.obj
      rwa [RelSmash.map_id, ← Category.id_comp (𝟙 S₀.obj), RelSmash.map_comp] at h3)
    ((stableHomotopy C).ι 0)
  let F₁ : hC.halfObj E.carrier S₀ ⟶ hC.halfObj E'.carrier S₀ :=
    ObjectProperty.homMk (RelSmash.map (GTopPair.ofMap f.toMap) (𝟙 S₀.obj))
  have h4 (y) : familyIndex hC hS E'.carrier (((stableHomotopy C).h _).map F₁ y) =
      familyIndex hC hS E.carrier y := by
    refine congrArg (stemBurnsideEquiv hS) ((map_comp_apply _ F₁ (projHom hC E'.carrier S₀)
      y).symm.trans ?_)
    refine congrArg (fun f ↦ ((stableHomotopy C).h _).map f y) (ObjectProperty.hom_ext _ ?_)
    exact RelSmash.hom_ext fun _ _ ↦ rfl
  refine ⟨θ'.trans (AddEquiv.ofBijective (((stableHomotopy C).h _).map F).hom hF).symm,
    fun y h ↦ ?_⟩
  refine (AddEquiv.ofBijective (((stableHomotopy C).h _).map F).hom hF).symm_apply_eq.2 ?_
  have h5 := hθ' (((stableHomotopy C).h _).map F₁ y) ((h4 y).symm ▸ h)
  refine Eq.trans ?_ (h5.trans ?_)
  · exact congrArg (fun x ↦ θ' (Submodule.Quotient.mk x)) (Subtype.ext (h4 y).symm)
  · refine (map_comp_apply _ F₁ (toPairHom hC hcof' S₀) y).symm.trans (Eq.trans ?_
      (map_comp_apply _ (toPairHom hC hcof S₀) F y))
    refine congrArg (fun f ↦ ((stableHomotopy C).h _).map f y) (ObjectProperty.hom_ext _ ?_)
    exact RelSmash.hom_ext fun _ _ ↦ rfl

end Quotient

end TopComb.StableHomologyTheory
