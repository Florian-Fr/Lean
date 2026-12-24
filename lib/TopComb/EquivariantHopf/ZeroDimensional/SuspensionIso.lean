module

public import TauCeti.AlgebraicTopology.Singular.MayerVietoris.Reduced
public import TopComb.EquivariantHopf.SuspendedPairs.SuspendedAssumptions
public import TopComb.EquivariantHopf.ZeroDimensional.ReducedCohomology

/-!
# Suspension of fixed sets with two path components

T. tom Dieck, *Transformation Groups*, p. 129. Let `X` be a `G`-space and `H` a subgroup of `G`. The
suspension isomorphism in degree zero is `H̃⁰(X^H; ℤ) ≅ H¹((σX)^H; ℤ)`.

* `TopComb.GUSuspension.ker_fixedSuspensionHom_zero`: the kernel of `H⁰(X^H) → H¹((σX)^H)` consists
  of the constant classes.
* `TopComb.GUSuspension.reducedSuspensionIso` and its naturality
  `TopComb.GUSuspension.reducedSuspensionIso_natural`.
* `TopComb.reducedIteratedIso`: the isomorphism `H̃⁰(X^H; ℤ) ≅ Hᵏ⁺¹((Σᵏ(σX))^H; ℤ)`, which commutes
  with `WH` (`TopComb.reducedIteratedIso_translation`) and with `G`-maps
  (`TopComb.reducedIteratedIso_natural`).
* `TopComb.mapDegree_reducedIterated`: `d((Σᵏ(σf))^H) = d(f^H)`.
* `TopComb.nonempty_homotopyEquiv_of_card_components`: if `X^H` has two path components, then
  `π_{k+1}((Σᵏ(σX))^H) ≅ ℤ` for `k ≥ 1`.
-/

@[expose] public section

noncomputable section

open AlgebraicTopology CategoryTheory Limits TauCeti Set Topology unitInterval TopologicalSpace

namespace TopComb

open Fundamental (Z)

attribute [local instance 2000] ModuleCat.instLinear

namespace GUSuspension

variable {G : Type} [Group G] (X : Type) [TopologicalSpace X] [MulAction G X] (H : Subgroup G)

/-- The homomorphism `H⁰(X^H; ℤ) → H¹((σX)^H; ℤ)` is surjective. -/
theorem surjective_fixedSuspensionHom_zero : Function.Surjective (fixedSuspensionHom X H 0) := by
  have hz : IsZero ((TopCat.of (lowerCone X H)).singularCohomology Z ℤ Z 1 ⊞
        (TopCat.of (upperCone X H)).singularCohomology Z ℤ Z 1) :=
    (biprod_isZero_iff _ _).2 ⟨isZero_singularCohomology_of_contractibleSpace _ _ _ _ one_ne_zero,
      isZero_singularCohomology_of_contractibleSpace _ _ _ _ one_ne_zero⟩
  have h2 : Epi (coneConnecting X H 0) :=
    (TopCat.singularCohomologyMayerVietoris_exact₁ Z ℤ Z (isOpen_lowerCone X H)
      (isOpen_upperCone X H) (lowerCone_union_upperCone X H) 0 1 rfl).epi_f (hz.eq_of_tgt _ _)
  exact ((ModuleCat.epi_iff_surjective _).1 h2).comp
    (bijective_integralPullback (middleEquiv X H) 0).2

/-- **The kernel of `H⁰(X^H; ℤ) → H¹((σX)^H; ℤ)`** consists of the constant classes. -/
theorem ker_fixedSuspensionHom_zero :
    LinearMap.ker (fixedSuspensionHom X H 0) = constantClasses (MulAction.fixedPoints H X) := by
  let A : TopCat.of ↥(lowerCone X H ∩ upperCone X H) ⟶ TopCat.of ↥(lowerCone X H) :=
    TopCat.ofHom (ContinuousMap.inclusion inter_subset_left)
  let B : TopCat.of ↥(lowerCone X H ∩ upperCone X H) ⟶ TopCat.of ↥(upperCone X H) :=
    TopCat.ofHom (ContinuousMap.inclusion inter_subset_right)
  let p₁ : integralCohomology (lowerCone X H) 0 ⊞ integralCohomology (upperCone X H) 0 ⟶
    integralCohomology (lowerCone X H) 0 := biprod.fst
  let p₂ : integralCohomology (lowerCone X H) 0 ⊞ integralCohomology (upperCone X H) 0 ⟶
    integralCohomology (upperCone X H) 0 := biprod.snd
  let i₁ : integralCohomology (lowerCone X H) 0 ⟶
    integralCohomology (lowerCone X H) 0 ⊞ integralCohomology (upperCone X H) 0 := biprod.inl
  have hex := (ShortComplex.moduleCat_exact_iff _).1
    (TopCat.singularCohomologyMayerVietoris_exact₃
      (X := TopCat.of (MulAction.fixedPoints H (GUSuspension X))) Z ℤ Z (isOpen_lowerCone X H)
      (isOpen_upperCone X H) (lowerCone_union_upperCone X H) 0 1 rfl)
  have hw := TopCat.singularCohomologyMayerVietorisFromBiprod_δ
    (X := TopCat.of (MulAction.fixedPoints H (GUSuspension X))) Z ℤ Z (isOpen_lowerCone X H)
    (isOpen_upperCone X H) (lowerCone_union_upperCone X H) 0 1 rfl
  ext v
  rw [LinearMap.mem_ker, mem_constantClasses_iff]
  constructor
  · intro hv x y
    obtain ⟨a, ha⟩ := hex (integralPullback (middleProjection X H) 0 v) hv
    -- the classes from the cones have constant values
    have hconst (z z' : ↥(lowerCone X H ∩ upperCone X H)) :
        pointValue z (integralPullback (middleProjection X H) 0 v) =
          pointValue z' (integralPullback (middleProjection X H) 0 v) := by
      have hd : TopCat.singularCohomologyMayerVietorisFromBiprod
          (X := TopCat.of (MulAction.fixedPoints H (GUSuspension X))) Z ℤ Z
          (lowerCone X H) (upperCone X H) 0 =
          biprod.fst ≫ TopCat.singularCohomologyMap A 0 -
            biprod.snd ≫ TopCat.singularCohomologyMap B 0 := by
        refine biprod.hom_ext' _ _ ?_ ?_
        · rw [TopCat.inl_singularCohomologyMayerVietorisFromBiprod, Preadditive.comp_sub,
            biprod.inl_fst_assoc, biprod.inl_snd_assoc, zero_comp, sub_zero]
        · rw [TopCat.inr_singularCohomologyMayerVietorisFromBiprod, Preadditive.comp_sub,
            biprod.inr_fst_assoc, biprod.inr_snd_assoc, zero_comp, zero_sub]
      have ha' : integralPullback (middleProjection X H) 0 v =
          integralPullback A.hom 0 (p₁.hom a) - integralPullback B.hom 0 (p₂.hom a) :=
        ha.symm.trans (congrArg (fun F ↦ F.hom a) hd)
      rw [ha', map_sub, map_sub, pointValue_pullback, pointValue_pullback, pointValue_pullback,
        pointValue_pullback,
        pointValue_eq_of_joined (PathConnectedSpace.joined (A.hom z) (A.hom z')),
        pointValue_eq_of_joined (PathConnectedSpace.joined (B.hom z) (B.hom z'))]
    have h1 := hconst (middleInclusion X H x) (middleInclusion X H y)
    have h2 (x : MulAction.fixedPoints H X) : middleProjection X H (middleInclusion X H x) = x :=
      Subtype.ext (coordinate_eq _)
    rwa [pointValue_pullback, pointValue_pullback, h2, h2] at h1
  · intro hv
    obtain ⟨c, rfl⟩ := mem_constantClasses_iff.2 hv
    let a : integralCohomology (lowerCone X H) 0 :=
      integralPullback (ContinuousMap.const _ PUnit.unit) 0 c
    have h1 : integralPullback (middleProjection X H) 0
        (integralPullback (ContinuousMap.const _ PUnit.unit) 0 c) = integralPullback A.hom 0 a := by
      rw [← integralPullback_comp, ← integralPullback_comp]
      rfl
    change (coneConnecting X H 0).hom (integralPullback (middleProjection X H) 0 _) = 0
    rw [h1]
    have h2 : (i₁ ≫ TopCat.singularCohomologyMayerVietorisFromBiprod
        (X := TopCat.of (MulAction.fixedPoints H (GUSuspension X))) Z ℤ Z
        (lowerCone X H) (upperCone X H) 0) = TopCat.singularCohomologyMap A 0 :=
      TopCat.inl_singularCohomologyMayerVietorisFromBiprod
        (X := TopCat.of (MulAction.fixedPoints H (GUSuspension X))) Z ℤ Z
        (lowerCone X H) (upperCone X H) 0
    have h3 : TopCat.singularCohomologyMap (R := Z) (k := ℤ) (M := Z) A 0 ≫
        coneConnecting X H 0 = 0 := by
      rw [← h2, Category.assoc]
      exact (congrArg (i₁ ≫ ·) hw).trans comp_zero
    exact ConcreteCategory.congr_hom h3 a

/-- The homomorphism `H̃⁰(X^H; ℤ) → H¹((σX)^H; ℤ)`. -/
def reducedSuspensionHom : reducedCohomologyZero (MulAction.fixedPoints H X) →ₗ[ℤ]
    integralCohomology (MulAction.fixedPoints H (GUSuspension X)) 1 :=
  (constantClasses _).liftQ (fixedSuspensionHom X H 0) (ker_fixedSuspensionHom_zero X H).ge

theorem reducedSuspensionHom_reducedClass (u : integralCohomology (MulAction.fixedPoints H X) 0) :
    reducedSuspensionHom X H (reducedClass u) = fixedSuspensionHom X H 0 u := rfl

theorem bijective_reducedSuspensionHom : Function.Bijective (reducedSuspensionHom X H) := by
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun u hu ↦ ?_
    obtain ⟨u, rfl⟩ := reducedClass_surjective u
    rw [reducedSuspensionHom_reducedClass] at hu
    rw [← map_zero (reducedClass (U := MulAction.fixedPoints H X)), reducedClass_eq_iff, sub_zero,
      ← ker_fixedSuspensionHom_zero]
    exact hu
  · intro v
    obtain ⟨u, hu⟩ := surjective_fixedSuspensionHom_zero X H v
    exact ⟨reducedClass u, hu⟩

/-- **The suspension isomorphism in degree zero** `H̃⁰(X^H; ℤ) ≅ H¹((σX)^H; ℤ)`. -/
def reducedSuspensionIso : reducedCohomologyZero (MulAction.fixedPoints H X) ≃ₗ[ℤ]
    integralCohomology (MulAction.fixedPoints H (GUSuspension X)) 1 :=
  .ofBijective (reducedSuspensionHom X H) (bijective_reducedSuspensionHom X H)

variable {X H} in
/-- **Naturality of the suspension isomorphism in degree zero** for a map `F : (σX)^H → (σY)^K`
which preserves the height and has the form `[t, x] ↦ [t, φ(x)]`. -/
theorem reducedSuspensionIso_natural {G' Y : Type} [Group G'] [TopologicalSpace Y] [MulAction G' Y]
    {K : Subgroup G'}
    (F : C(MulAction.fixedPoints H (GUSuspension X), MulAction.fixedPoints K (GUSuspension Y)))
    (φ : C(MulAction.fixedPoints H X, MulAction.fixedPoints K Y))
    (hF : ∀ z, height (F z).1 = height z.1)
    (hφ : ∀ t (x : MulAction.fixedPoints H X),
      (F ⟨mk t x, mk_mem_fixedPoints H t x⟩ : GUSuspension Y) = mk t (φ x : Y))
    (v : reducedCohomologyZero (MulAction.fixedPoints K Y)) :
    integralPullback F 1 (reducedSuspensionIso Y K v) =
      reducedSuspensionIso X H (reducedPullback φ v) := by
  obtain ⟨v, rfl⟩ := reducedClass_surjective v
  change integralPullback F 1 (fixedSuspensionHom Y K 0 v) =
    fixedSuspensionHom X H 0 (integralPullback φ 0 v)
  have hU : MapsTo F (lowerCone X H) (lowerCone Y K) := fun z hz ↦
    (congrArg Subtype.val (hF z)).trans_lt hz
  have hV : MapsTo F (upperCone X H) (upperCone Y K) := fun z hz ↦
    lt_of_lt_of_eq hz (congrArg Subtype.val (hF z)).symm
  let F' : C((lowerCone X H ∩ upperCone X H : Set _), (lowerCone Y K ∩ upperCone Y K : Set _)) :=
    ⟨(hU.inter_inter hV).restrict, F.continuous.restrict (hU.inter_inter hV)⟩
  have h1 := TopCat.singularCohomologyMayerVietorisδ_naturality Z ℤ Z
    (isOpen_lowerCone X H) (isOpen_upperCone X H) (lowerCone_union_upperCone X H)
    (isOpen_lowerCone Y K) (isOpen_upperCone Y K) (lowerCone_union_upperCone Y K)
    (TopCat.ofHom F) hU hV 0 1 rfl
  have h2 := ConcreteCategory.congr_hom h1 (integralPullback (middleProjection Y K) 0 v)
  refine h2.trans (congrArg (coneConnecting X H 0).hom ?_)
  change integralPullback F' 0 _ = _
  rw [← integralPullback_comp]
  refine Eq.trans ?_ (integralPullback_comp φ (middleProjection X H) 0 v)
  refine congrArg (fun f ↦ integralPullback f 0 v) (ContinuousMap.ext fun z ↦ Subtype.ext ?_)
  have h3 : z.1 = ⟨mk (height z.1.1) (middleProjection X H z), mk_mem_fixedPoints H _ _⟩ :=
    Subtype.ext (mk_coordinate ⟨z.1.1, mem_cylinderPart X H z⟩).symm
  have h4 : (F z.1).1 = mk (height z.1.1) (φ (middleProjection X H z) : Y) :=
    (congrArg (fun z ↦ (F z).1) h3).trans (hφ _ _)
  change coordinate Y ⟨(F z.1).1, _⟩ = _
  have hm := mem_cylinderPart Y K (F' z)
  change (F z.1).1 ∈ _ at hm
  simp only [h4]
  exact coordinate_eq _

end GUSuspension

variable {G : Type} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]

section Iterated

variable (X : Type) [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] (H : Subgroup G)

/-- **The suspension isomorphism** `H̃⁰(X^H; ℤ) ≅ Hᵏ⁺¹((Σᵏ(σX))^H; ℤ)`. -/
def reducedIteratedIso : ∀ k,
    reducedCohomologyZero (MulAction.fixedPoints H X) ≃ₗ[ℤ]
      integralCohomology (MulAction.fixedPoints H (iteratedSuspension G X k).carrier) (k + 1)
  | 0 => GUSuspension.reducedSuspensionIso X H
  | k + 1 => (reducedIteratedIso k).trans
      ((iteratedSuspension G X k).fixedSuspensionIso H k.succ_pos)

/-- The suspension isomorphism is an isomorphism of `WH`-modules. -/
theorem reducedIteratedIso_translation [DiscreteTopology G] (w : NormalizerQuotient H) :
    ∀ (k : ℕ) (v : reducedCohomologyZero (MulAction.fixedPoints H X)),
    integralPullback (translation
        (MulAction.fixedPoints H (iteratedSuspension G X k).carrier) w) (k + 1)
        (reducedIteratedIso X H k v) =
      reducedIteratedIso X H k (reducedPullback (translation (MulAction.fixedPoints H X) w) v)
  | 0, v => by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective w
    exact GUSuspension.reducedSuspensionIso_natural (X := X) (H := H) (K := H)
      (translation (MulAction.fixedPoints H (GUSuspension X)) (g : NormalizerQuotient H))
      (translation (MulAction.fixedPoints H X) (g : NormalizerQuotient H))
      (fun z ↦ GUSuspension.height_smul (g : G) z.1) (fun _ _ ↦ rfl) v
  | k + 1, v => ((iteratedSuspension G X k).fixedSuspensionIso_translation H k.succ_pos w
      (reducedIteratedIso X H k v)).trans
        (congrArg _ (reducedIteratedIso_translation w k v))

variable {X} {Y : Type} [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]

/-- The suspension isomorphism is natural for `G`-maps `f : X → Y`. -/
theorem reducedIteratedIso_natural (f : GMap G X Y) : ∀ (k : ℕ)
    (v : reducedCohomologyZero (MulAction.fixedPoints H Y)),
    integralPullback ((iteratedSuspensionMap f k).toGMap.fixed H) (k + 1)
      (reducedIteratedIso Y H k v) =
        reducedIteratedIso X H k (reducedPullback (f.fixed H) v)
  | 0, v => GUSuspension.reducedSuspensionIso_natural (H := H) (K := H)
      ((GUSuspension.map f).fixed H) (f.fixed H) (fun z ↦ GUSuspension.height_map f z.1)
      (fun _ _ ↦ rfl) v
  | k + 1, v => (WellPointedGSpace.fixedSuspensionIso_natural H k.succ_pos
      (iteratedSuspensionMap f k) (reducedIteratedIso Y H k v)).trans
        (congrArg _ (reducedIteratedIso_natural f k v))

variable {H}

/-- The orientation of `(Σᵏ(σX))^H` which corresponds to an orientation of `X^H`. -/
def ReducedOrientation.iterated (o : ReducedOrientation (MulAction.fixedPoints H X)) (k : ℕ) :
    CohomologyOrientation (MulAction.fixedPoints H (iteratedSuspension G X k).carrier) (k + 1) :=
  (reducedIteratedIso X H k).symm.trans o

/-- **Suspension does not change degrees** (tom Dieck, p. 130): `d((Σᵏ(σf))^H) = d(f^H)`, for maps
between spaces `X^H`, `Y^H` with two path components. -/
theorem mapDegree_reducedIterated (oX : ReducedOrientation (MulAction.fixedPoints H X))
    (oY : ReducedOrientation (MulAction.fixedPoints H Y)) (f : GMap G X Y) (k : ℕ) :
    mapDegree (oX.iterated k) (oY.iterated k) ((iteratedSuspensionMap f k).toGMap.fixed H) =
      reducedDegree oX oY (f.fixed H) := by
  change oX ((reducedIteratedIso X H k).symm (integralPullback _ _
    (reducedIteratedIso Y H k oY.generator))) = _
  rw [reducedIteratedIso_natural H f k oY.generator, LinearEquiv.symm_apply_apply]
  rfl

/-! ### Homotopy groups -/

omit [ContinuousSMul G X] [TopologicalSpace G] [LocallyCompactSpace G] in
/-- If `X^H` has two path components, then `H₁((σX)^H; ℤ) ≅ ℤ`. -/
theorem nonempty_homologyIso_of_card_components
    (hX : Nat.card (ZerothHomotopy (MulAction.fixedPoints H X)) = 2) :
    Nonempty (integralHomology (MulAction.fixedPoints H (GUSuspension X)) 1 ≅
      ModuleCat.of ℤ ℤ) := by
  let R := ModuleCat.of ℤ ℤ
  let T := TopCat.of (MulAction.fixedPoints H (GUSuspension X))
  have h1 : IsIso (TopCat.reducedMayerVietorisδ (X := T) R (GUSuspension.isOpen_lowerCone X H)
    (GUSuspension.isOpen_upperCone X H) (GUSuspension.lowerCone_union_upperCone X H) 0) :=
      inferInstance
  obtain ⟨x, y, hxy, hz⟩ := (card_zerothHomotopy_eq_two_iff _).1 hX
  have hq (x y : MulAction.fixedPoints H X) :
      ZerothHomotopy.mk x = ZerothHomotopy.mk y ↔ Joined x y := Quotient.eq
  let _ : Unique {c : ZerothHomotopy (TopCat.of (MulAction.fixedPoints H X)) //
      c ≠ ZerothHomotopy.mk x} :=
    { default := ⟨.mk y, fun h ↦ hxy ((hq y x).1 h).symm⟩
      uniq := by
        rintro ⟨c, hc⟩
        obtain ⟨z, rfl⟩ := ZerothHomotopy.mk_surjective c
        exact Subtype.ext ((hq z y).2 ((hz z).resolve_left fun h ↦ hc ((hq z x).2 h))) }
  exact ⟨(asIso (TopCat.reducedMayerVietorisδ (X := T) R (GUSuspension.isOpen_lowerCone X H)
    (GUSuspension.isOpen_upperCone X H) (GUSuspension.lowerCone_union_upperCone X H) 0)).trans
      (((GUSuspension.middleEquiv X H).reducedSingularHomologyIso R 0).trans
        ((reducedSingularHomology₀Iso R (X := TopCat.of (MulAction.fixedPoints H X)) x).trans
          (coproductUniqueIso _)))⟩

/-- If `X^H` has two path components, then `H_{k+1}((Σᵏ(σX))^H; ℤ) ≅ ℤ`. -/
theorem nonempty_iterated_homologyIso_of_card_components
    (hX : Nat.card (ZerothHomotopy (MulAction.fixedPoints H X)) = 2) : ∀ k,
    Nonempty (integralHomology (MulAction.fixedPoints H (iteratedSuspension G X k).carrier)
      (k + 1) ≅ ModuleCat.of ℤ ℤ)
  | 0 => nonempty_homologyIso_of_card_components hX
  | k + 1 => by
    obtain ⟨e⟩ := nonempty_iterated_homologyIso_of_card_components hX k
    obtain ⟨e'⟩ := (iteratedSuspension G X k).nonempty_homologyIso_suspension H k
    exact ⟨e'.trans e⟩

/-- **If `X^H` has two path components**, then `π_{k+2}((Σᵏ⁺¹(σX))^H) ≅ ℤ`. -/
theorem nonempty_homotopyEquiv_of_card_components
    (hX : Nat.card (ZerothHomotopy (MulAction.fixedPoints H X)) = 2) (k : ℕ)
    (y : MulAction.fixedPoints H (iteratedSuspension G X (k + 1)).carrier) :
    Nonempty (HomotopyGroup (Fin (k + 2))
      (MulAction.fixedPoints H (iteratedSuspension G X (k + 1)).carrier) y ≃*
        Multiplicative ℤ) := by
  obtain ⟨e⟩ := nonempty_iterated_homologyIso_of_card_components (G := G) hX (k + 1)
  obtain ⟨x, -⟩ := (card_zerothHomotopy_eq_two_iff _).1 hX
  have h1 := isConnBelow_iteratedSuspension X H ((isConnBelow_zero _).2 ⟨x⟩) (k + 1)
  rw [show 0 + (k + 1) + 1 = k + 2 by omega] at h1
  exact ⟨((HomotopyGroup.hurewiczAddEquiv (h1.2 y)).trans
    e.toLinearEquiv.toAddEquiv).toMultiplicativeRight⟩

end Iterated

end TopComb
