module

public import TopComb.BurnsideRing.FamilyHomology.TorsionIsomorphisms
public import TopComb.EquivariantHomotopy.StableSplitting.FamilyInduction
public import TopComb.EquivariantHomotopy.StableStemSplitting.StemBasis
public import TopComb.EquivariantHomotopy.StableTheories.IntegerDegrees
public import TopComb.EquivariantHomotopy.StableTheories.StableHomotopyWedges

/-!
# Injectivity in the stable homotopy of classifying spaces of families

Let `𝔉 ⊆ 𝔉'` be families of subgroups of the finite group `G` with classifying spaces `E` and `E'`.
The splitting theorem describes `ω₀ᴳ(T; Sᵇ ∧ (E⁺ ∧ X))` as a direct sum of groups which belong to
the conjugacy classes in `𝔉`, naturally in `E`. Therefore the maps

`ω₀ᴳ(T; Sᵇ ∧ (E⁺ ∧ X)) → ω₀ᴳ(T; Sᵇ ∧ (E'⁺ ∧ X))`

are injective (`TopComb.SphereHalfSmash.injective_mapHom_of_subset`). For the theory `ω_*ᴳ` this
gives the injectivity of `ω_nᴳ(E⁺ ∧ X) → ω_nᴳ(X)` for `n = 0` and `n = -1`
(`TopComb.StableHomologyTheory.injective_map_projHom`,
`TopComb.StableHomologyTheory.injective_map_lineHom_projHom`).
-/

@[expose] public section

noncomputable section

open CategoryTheory Set Topology OnePoint TauCeti

universe u v w

namespace TopComb

namespace SphereHalfSmash

variable {G : Type u} [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G] {J : Type w}
  {H : J → Subgroup G} {X : Type v} [TopologicalSpace X] [MulAction G X]
  [ContinuousConstSMul G X] [T2Space X] {x₀ : X} (hx₀ : ∀ g : G, g • x₀ = x₀) (b : ℕ)

/-- **Injectivity for families** `𝔉 ⊆ 𝔉'`: the maps
`ω₀ᴳ(T; Sᵇ ∧ (E⁺ ∧ X)) → ω₀ᴳ(T; Sᵇ ∧ (E'⁺ ∧ X))` of classifying spaces `E` of `𝔉` and `E'` of `𝔉'`
are injective. -/
theorem injective_mapHom_of_subset [Finite J] (hH : IsConjugacyRepresentatives H)
    {𝔉 𝔉' : Set (Subgroup G)} (h𝔉 : IsSubgroupFamily 𝔉) (h𝔉' : IsSubgroupFamily 𝔉') (h : 𝔉 ⊆ 𝔉')
    {E E' : Type u} [TopologicalSpace E] [MulAction G E] [T2Space E] [ContinuousSMul G E]
    [TopologicalSpace E'] [MulAction G E'] [T2Space E'] [ContinuousSMul G E']
    (hE : IsFamilyClassifying 𝔉 E) (hE' : IsFamilyClassifying 𝔉' E') (φ : EquivariantMap G E E')
    (S : SourceSystem H) : Function.Injective
      (StableClasses.mapHom (.id G S.pt) (SphereHalfSmash.map hx₀ b φ) :
        StableClasses S.fix SphereHalfSmash.fix →+ StableClasses S.fix SphereHalfSmash.fix) := by
  have := Fintype.ofFinite J
  let EW (j : J) := FamilyClassifyingSpace {(⊥ : Subgroup (NormalizerQuotient (H j)))}
  have hEW (j : J) : IsFamilyClassifying (G := NormalizerQuotient (H j)) {⊥} (EW j) :=
    isFamilyClassifying_familyClassifyingSpace _
  refine (injective_iff_map_eq_zero _).2 fun z hz ↦ ?_
  obtain ⟨a, rfl⟩ := (bijective_splittingSum hx₀ b hH hEW h𝔉 S E hE).2 z
  rw [map_splittingSum] at hz
  have h1 := (injective_iff_map_eq_zero _).1
    (bijective_splittingSum hx₀ b hH hEW h𝔉' S E' hE').1 _ hz
  have h2 : a = 0 := funext fun j ↦ by
    by_cases hj : H j ∈ 𝔉
    · obtain ⟨ψ, h3, h4⟩ := (isFamilyClassifying_prod_fixedPoints hE hj (hEW j)).exists_inverse
        (isFamilyClassifying_prod_fixedPoints hE' (h hj) (hEW j)) (weylProdMap (H j) (EW j) φ)
      exact (injective_iff_map_eq_zero (summandMap hx₀ b EW S φ j)).1
        (SphereHalfSmash.bijective_map (ht₀ := S.fix' j) (fixedBase_fix (H j) hx₀) b h3 h4).1 _
          (congrFun h1 j)
    · have := h𝔉.isEmpty_fixedPoints hE.isFamilyNumerable hj
      exact summand_eq_zero hx₀ b EW S E j _
  rw [h2, map_zero]

/-- **Injectivity for the projection** `E⁺ ∧ X → X` of a classifying space `E` of a family. -/
theorem injective_mapHom_proj [Finite J] (hH : IsConjugacyRepresentatives H)
    {𝔉 : Set (Subgroup G)} (h𝔉 : IsSubgroupFamily 𝔉) {E : Type u} [TopologicalSpace E]
    [MulAction G E] [T2Space E] [ContinuousSMul G E] (hE : IsFamilyClassifying 𝔉 E)
    (S : SourceSystem H) : Function.Injective (StableClasses.mapHom (.id G S.pt)
      (repSmashMap (HalfSmash.fix E hx₀) hx₀ (TrivialRep G b) (HalfSmash.proj hx₀ E)) :
        StableClasses S.fix SphereHalfSmash.fix →+ StableClasses S.fix (trivialBase b hx₀)) := by
  let φ : EquivariantMap G E PUnit.{u + 1} :=
    ⟨⟨fun _ ↦ PUnit.unit, continuous_const⟩, fun _ _ ↦ rfl⟩
  have h1 := (bijective_map_proj_punit hx₀ S.fix b).1.comp (injective_mapHom_of_subset hx₀ b hH h𝔉
    (isSubgroupFamily_univ G) (subset_univ _) hE (isFamilyClassifying_univ_punit G) φ S)
  refine fun z w hzw ↦ h1 ?_
  have h2 : (repSmashMap (HalfSmash.fix _ hx₀) hx₀ (TrivialRep G b)
      (HalfSmash.proj hx₀ PUnit.{u + 1})).comp (SphereHalfSmash.map hx₀ b φ) =
        repSmashMap (HalfSmash.fix E hx₀) hx₀ (TrivialRep G b) (HalfSmash.proj hx₀ E) :=
    Subtype.ext (EquivariantMap.ext fun z ↦ by
      induction z using SphereHalfSmash.induction with
      | hbase => rfl
      | hmk s e x => rfl)
  have h3 (z : StableClasses S.fix (SphereHalfSmash.fix (E := E) (hx₀ := hx₀) (b := b))) :
      (StableClasses.map (.id G S.pt) (repSmashMap (HalfSmash.fix _ hx₀) hx₀ (TrivialRep G b)
        (HalfSmash.proj hx₀ PUnit.{u + 1})) (StableClasses.map (.id G S.pt)
          (SphereHalfSmash.map hx₀ b φ) z) : StableClasses S.fix (trivialBase b hx₀)) =
        StableClasses.map (.id G S.pt) (repSmashMap (HalfSmash.fix E hx₀) hx₀ (TrivialRep G b)
          (HalfSmash.proj hx₀ E)) z := 
      (StableClasses.map_map (hx₀' := S.fix) (hy₀' := SphereHalfSmash.fix) _ _ _ _ z).trans
        (congrArg (fun F ↦ StableClasses.map _ F z) h2)
  exact (h3 z).trans (hzw.trans (h3 w).symm)

end SphereHalfSmash

namespace PointedGSpace

variable {G : Type u} [Group G] [TopologicalSpace G] (E : Type u) [TopologicalSpace E]
  [MulAction G E] [ContinuousSMul G E] (X : PointedGSpace.{u} G)

/-- The map `E × X / E × {x₀} → E⁺ ∧ X`, `e ∧ x ↦ e ∧ x`. -/
def relToHalfSmash : PointedEquivariantMap G (relSmash (GTopPair.ofSpace E) X)
    (HalfSmash E X.smul_pt) (relSmash (GTopPair.ofSpace E) X).pt Smash.base :=
  map (RelSmash.desc (B := ⟨HalfSmash E X.smul_pt, Smash.base, Smash.smul_base⟩)
    (fun (e : E) x ↦ Smash.mk (Sum.inl e) x)
    (Collapse.continuous_mk.comp ((continuous_inl.comp continuous_fst).prodMk continuous_snd))
    (fun _ _ _ ↦ rfl) (fun _ h ↦ False.elim h) fun _ ↦ Smash.mk_right _)

/-- The map `E⁺ ∧ X → E × X / E × {x₀}`, `e ∧ x ↦ e ∧ x`. -/
def halfSmashToRel : PointedEquivariantMap G (HalfSmash E X.smul_pt)
    (relSmash (GTopPair.ofSpace E) X) Smash.base (relSmash (GTopPair.ofSpace E) X).pt :=
  Smash.desc _ _ (relSmash (GTopPair.ofSpace E) X).smul_pt
    (fun t x ↦ Sum.elim (fun e : E ↦ RelSmash.mk (GTopPair.ofSpace E) X e x)
      (fun _ ↦ (relSmash (GTopPair.ofSpace E) X).pt) t)
    (Homeomorph.sumProdDistrib.symm.isQuotientMap.continuous_iff.2 (continuous_sum_dom.2
      ⟨RelSmash.continuous_mk (E := GTopPair.ofSpace E) (X := X), continuous_const⟩))
    (fun g t x ↦ by
      rcases t with e | ⟨⟩
      · rfl
      · exact ((relSmash (GTopPair.ofSpace E) X).smul_pt g).symm)
    (fun x ↦ rfl) fun t ↦ by
      rcases t with e | ⟨⟩
      · exact RelSmash.mk_pt (E := GTopPair.ofSpace E) (X := X) e
      · rfl

theorem halfSmashToRel_relToHalfSmash (z) :
    (halfSmashToRel E X).1 ((relToHalfSmash E X).1 z) = z := by
  induction z using RelSmash.induction with
  | h e x => rfl
  | hpt => rfl

theorem relToHalfSmash_halfSmashToRel (z) :
    (relToHalfSmash E X).1 ((halfSmashToRel E X).1 z) = z := by
  induction z using Smash.mk_induction with
  | h t x =>
    rcases t with e | ⟨⟩
    · rfl
    · exact (Smash.mk_left x).symm

theorem proj_relToHalfSmash :
    (HalfSmash.proj X.smul_pt E).comp (relToHalfSmash E X) = map (RelSmash.proj E X) :=
  Subtype.ext (EquivariantMap.ext fun z ↦ by
    induction z using RelSmash.induction with
    | h e x => rfl
    | hpt => rfl)

theorem continuousConstSMul_relSmash_ofSpace [ContinuousConstSMul G X] :
    ContinuousConstSMul G (relSmash (GTopPair.ofSpace E) X) :=
  ⟨fun g ↦ by
    have := HalfSmash.continuousConstSMul X.smul_pt E
    refine ((halfSmashToRel E X).1.continuous.comp ((continuous_const_smul g).comp
      (relToHalfSmash E X).1.continuous)).congr fun z ↦ ?_
    exact ((halfSmashToRel E X).1.map_smul g _).trans
      (congrArg (g • ·) (halfSmashToRel_relToHalfSmash E X z))⟩

theorem t2Space_relSmash_ofSpace [T2Space E] [T2Space X] :
    T2Space (relSmash (GTopPair.ofSpace E) X) :=
  have : T2Space (HalfSmash E X.smul_pt) := Smash.t2Space _ _
  .of_injective_continuous (Function.LeftInverse.injective (halfSmashToRel_relToHalfSmash E X))
    (relToHalfSmash E X).1.continuous

end PointedGSpace

namespace StableHomologyTheory

open PointedGSpace

variable {G : Type u} [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G]
  {J : Type w} [Finite J] {H : J → Subgroup G}

/-- The maps `ω₀ᴳ(T; Sᵇ ∧ (E × X / E × {x₀})) → ω₀ᴳ(T; Sᵇ ∧ X)` are injective. -/
theorem injective_mapHom_suspension_proj (hH : IsConjugacyRepresentatives H)
    {𝔉 : Set (Subgroup G)} (h𝔉 : IsSubgroupFamily 𝔉) {E : Type u} [TopologicalSpace E]
    [MulAction G E] [T2Space E] [ContinuousSMul G E] (hE : IsFamilyClassifying 𝔉 E)
    (X : PointedGSpace.{u} G) [ContinuousConstSMul G X] [T2Space X] (S : SourceSystem H) (b : ℕ) :
    Function.Injective (StableClasses.mapHom (.id G S.pt)
      (map ((suspension (TrivialRep G b)).map (RelSmash.proj E X))) :
        StableClasses S.fix (suspBase (TrivialRep G b) (relSmash (GTopPair.ofSpace E) X).smul_pt) →+
          StableClasses S.fix (suspBase (TrivialRep G b) X.smul_pt)) := by
  let V := TrivialRep G b
  let i := repSmashMap (relSmash (GTopPair.ofSpace E) X).smul_pt (HalfSmash.fix E X.smul_pt) V
    (relToHalfSmash E X)
  let i' := repSmashMap (HalfSmash.fix E X.smul_pt) (relSmash (GTopPair.ofSpace E) X).smul_pt V
    (halfSmashToRel E X)
  let q := repSmashMap (HalfSmash.fix E X.smul_pt) X.smul_pt V (HalfSmash.proj X.smul_pt E)
  have h1 : i'.comp i = .id G Smash.base :=
    (repSmashMap_comp _ _).symm.trans ((congrArg (repSmashMap _ _ V) (Subtype.ext
      (EquivariantMap.ext (halfSmashToRel_relToHalfSmash E X)))).trans repSmashMap_id)
  have h2 : q.comp i = map ((suspension (TrivialRep G b)).map (RelSmash.proj E X)) :=
    (repSmashMap_comp _ _).symm.trans (congrArg (repSmashMap _ _ V) (proj_relToHalfSmash E X))
  have h3 : Function.Injective (StableClasses.map (.id G S.pt) i :
      StableClasses S.fix (suspBase V (relSmash (GTopPair.ofSpace E) X).smul_pt) →
        StableClasses S.fix SphereHalfSmash.fix) := by
    refine Function.LeftInverse.injective (g := StableClasses.map (.id G S.pt) i') fun z ↦ ?_
    refine (StableClasses.map_map (hx₀' := S.fix) (hy₀' := SphereHalfSmash.fix) _ _ _ _ z).trans ?_
    exact (congrArg (fun F ↦ StableClasses.map _ F z) h1).trans (StableClasses.map_id z)
  refine fun z w hzw ↦ h3 (SphereHalfSmash.injective_mapHom_proj X.smul_pt b hH h𝔉 hE S ?_)
  have h4 (z : StableClasses S.fix (suspBase V (relSmash (GTopPair.ofSpace E) X).smul_pt)) :
      (StableClasses.map (.id G S.pt) q (StableClasses.map (.id G S.pt) i z :
        StableClasses S.fix SphereHalfSmash.fix) : StableClasses S.fix (suspBase V X.smul_pt)) =
        StableClasses.map (.id G S.pt)
          (map ((suspension (TrivialRep G b)).map (RelSmash.proj E X))) z :=
    (StableClasses.map_map (hx₀' := S.fix) (hy₀' := SphereHalfSmash.fix) _ _ _ _ z).trans
      (congrArg (fun F ↦ StableClasses.map _ F z) h2)
  exact (h4 z).trans (hzw.trans (h4 w).symm)

variable {C : ObjectProperty (PointedGSpace.{u} G)} (hC : IsFamilyStable C) {𝔉 : Set (Subgroup G)}
  (h𝔉 : IsSubgroupFamily 𝔉) {E : Type u} [TopologicalSpace E]
  [MulAction G E] [T2Space E] [ContinuousSMul G E] (hE : IsFamilyClassifying 𝔉 E)
  (X : C.FullSubcategory) [ContinuousConstSMul G X.obj] [T2Space X.obj]

include h𝔉 hE

/-- **Injectivity of `ω_{-1}ᴳ(E⁺ ∧ X) → ω_{-1}ᴳ(X)`**, in the form
`ω₀ᴳ(S¹ ∧ (E⁺ ∧ X)) → ω₀ᴳ(S¹ ∧ X)`. -/
theorem injective_map_lineHom_projHom :
    Function.Injective (((stableHomotopy C).h ((stableHomotopy C).ι 0)).map
      (lineHom hC (projHom hC E X))) := by
  obtain ⟨J, H, hH⟩ := IsConjugacyRepresentatives.exists_representatives G
  have := hH.finite
  have h1 := injective_mapHom_suspension_proj hH h𝔉 hE X.obj (.zeroSphere H) 1
  intro z w hzw
  let e (Y : C.FullSubcategory) := stableHomotopyTheoryIntEquiv (pointedZeroSphere G) 0 Y
  obtain ⟨z, rfl⟩ := (e _).surjective z
  obtain ⟨w, rfl⟩ := (e _).surjective w
  refine congrArg _ (h1 ((e (hC.lineObj X)).injective ?_))
  exact (stableHomotopyTheoryIntEquiv_map 0 (lineHom hC (projHom hC E X))
    z).trans (hzw.trans (stableHomotopyTheoryIntEquiv_map 0
      (lineHom hC (projHom hC E X)) w).symm)

/-- **Injectivity of `ω₀ᴳ(E⁺ ∧ X) → ω₀ᴳ(X)`**. -/
theorem injective_map_projHom :
    Function.Injective (((stableHomotopy C).h ((stableHomotopy C).ι 0)).map (projHom hC E X)) := by
  obtain ⟨J, H, hH⟩ := IsConjugacyRepresentatives.exists_representatives G
  have := hH.finite
  let T := stableHomotopy C
  have h1 : Function.Injective ((T.h (T.ι 1)).map (lineHom hC (projHom hC E X))) := by
    have h2 := injective_mapHom_suspension_proj hH h𝔉 hE X.obj
      ((SourceSystem.zeroSphere H).sphere 1) 1
    intro z w hzw
    let e (Y : C.FullSubcategory) := stableHomotopyTheoryIntEquiv (pointedZeroSphere G) 1 Y
    obtain ⟨z, rfl⟩ := (e _).surjective z
    obtain ⟨w, rfl⟩ := (e _).surjective w
    refine congrArg _ (h2 ((e (hC.lineObj X)).injective ?_))
    have h3 : (gradedMapHom (.id G (pointedZeroSphere G).pt)
        (map (lineHom hC (projHom hC E X)).hom) 1 :
          GradedStableClasses (pointedZeroSphere G).smul_pt
            (hC.lineObj (hC.halfObj E X)).obj.smul_pt 1 →+
              GradedStableClasses (pointedZeroSphere G).smul_pt (hC.lineObj X).obj.smul_pt 1) =
        StableClasses.mapHom (.id G Smash.base) (map (lineHom hC (projHom hC E X)).hom) :=
      congrArg (fun k ↦ StableClasses.mapHom k _) repSmashMap_id
    have h4 (z) := (congrArg (e (hC.lineObj X)) (DFunLike.congr_fun h3 z)).symm.trans
      (stableHomotopyTheoryIntEquiv_map 1 (lineHom hC (projHom hC E X)) z)
    exact (h4 z).trans (hzw.trans (h4 w).symm)
  have h2 : ∀ b, b = T.ι 1 → Function.Injective ((T.h b).map (lineHom hC (projHom hC E X))) := by
    rintro _ rfl
    exact h1
  have h3 := h2 (T.ι 0 + T.ι 1) (by rw [← map_add, zero_add])
  let σ (Y : C.FullSubcategory) := T.σ (T.ι 0) Y (hC.lineObj Y).property
  have h4 (z) : (T.h _).map (lineHom hC (projHom hC E X)) (σ _ z) =
      σ X ((T.h _).map (projHom hC E X) z) :=
    (ConcreteCategory.congr_hom (T.σ_naturality (T.ι 0) (projHom hC E X)
      (hC.lineObj _).property (hC.lineObj X).property) z).symm
  intro z w hzw
  have := T.isIso_σ (T.ι 0) (hC.halfObj E X) (hC.lineObj _).property
  exact (ConcreteCategory.bijective_of_isIso (σ (hC.halfObj E X))).1
    (h3 ((h4 z).trans ((congrArg (σ X) hzw).trans (h4 w).symm)))

end StableHomologyTheory

end TopComb
