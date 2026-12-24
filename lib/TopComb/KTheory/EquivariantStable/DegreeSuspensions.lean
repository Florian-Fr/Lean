module

public import TopComb.KTheory.EquivariantStable.ComplexBottProducts
public import TopComb.KTheory.EquivariantPairs.ConeExactness

/-!
# The suspension isomorphisms of the groups `K̃_G(Sⁿ ∧ Y)`

Let `G` be a finite group and let `Y` be a pointed compact Hausdorff `G`-space. The groups
`K̃_G^{-n}(Y) = K̃_G(Sⁿ ∧ Y)` have three kinds of suspension isomorphisms:

* `TopComb.EquivariantStable.lowerK`: `K̃_G^{-n-1}(Y) ≅ K̃_G^{-n}(S¹ ∧ Y)`, from the homeomorphism
  `Sⁿ ∧ S¹ ∧ Y ≅ Sⁿ⁺¹ ∧ Y`.
* `TopComb.EquivariantStable.raiseK`: `K̃_G^{-n}(Y) ≅ K̃_G^{-n-1}(S¹ ∧ Y)`, the composite of the
  periodicity isomorphism with the preceding one. After the identification of the degrees `n` and
  `-n` this is the suspension isomorphism `K̃_G^n(Y) ≅ K̃_G^{n+1}(S¹ ∧ Y)`.
* `TopComb.EquivariantStable.complexDegreeThom`: the Thom isomorphism
  `K̃_G^{-n}(Y) ≅ K̃_G^{-n}(S^V ∧ Y)` of a complex representation `V`.

They are natural, the Thom isomorphisms commute with the others
(`TopComb.EquivariantStable.complexDegreeThom_lowerK`,
`TopComb.EquivariantStable.complexDegreeThom_raiseK`), and they are multiplicative in `V`
(`TopComb.EquivariantStable.complexDegreeThom_prod`). The sequence of a mapping cone is exact in all
degrees (`TopComb.EquivariantStable.exact_suspension_coneIncl`).

Compare T. tom Dieck, *Transformation Groups*, de Gruyter 1987, II (6.8), pp. 144–145.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti Topology

namespace TopComb.EquivariantStable

open BurnsideRing EquivariantThom PointedGSpace

universe u v

variable {G : Type u} [Group G]

/-! ### The suspension coordinate -/

section Lower

variable (n : ℕ) (Y : PointedGSpace.{v} G)

/-- The homeomorphism `Sⁿ ∧ S¹ ∧ Y ≅ Sⁿ⁺¹ ∧ Y`. -/
def rightSuspension : (suspension (TrivialRep G n)).obj ((suspension (TrivialRep G 1)).obj Y) ⟶
    (suspension (TrivialRep G (n + 1))).obj Y :=
  sphereSumMap Y.smul_pt (joinCoord G rfl) fun _ _ ↦ rfl

/-- The inverse homeomorphism `Sⁿ⁺¹ ∧ Y ≅ Sⁿ ∧ S¹ ∧ Y`. -/
def rightSuspensionInv : (suspension (TrivialRep G (n + 1))).obj Y ⟶
    (suspension (TrivialRep G n)).obj ((suspension (TrivialRep G 1)).obj Y) :=
  sphereSumInv Y.smul_pt (joinCoord G rfl) fun _ _ ↦ rfl

/-- **The suspension isomorphism** `K̃_G^{-n-1}(Y) ≅ K̃_G^{-n}(S¹ ∧ Y)`. -/
def lowerK : reducedContinuousK ((suspension (TrivialRep G (n + 1))).obj Y) ≃ₗ[repRing ℂ G]
    reducedContinuousK ((suspension (TrivialRep G n)).obj ((suspension (TrivialRep G 1)).obj Y)) :=
  reducedKEquiv (rightSuspension n Y) (rightSuspensionInv n Y)
    (hom_ext_apply fun z ↦ (sphereSumHomeomorph Y.smul_pt _).symm_apply_apply z)
    (hom_ext_apply fun z ↦ (sphereSumHomeomorph Y.smul_pt _).apply_symm_apply z)

theorem lowerK_apply (z) : lowerK n Y z = reducedKMap (rightSuspension n Y) z := rfl

variable {Y} {Y' : PointedGSpace.{v} G} (f : Y ⟶ Y')

theorem rightSuspension_naturality :
    (suspension (TrivialRep G n)).map ((suspension (TrivialRep G 1)).map f) ≫
        rightSuspension n Y' =
      rightSuspension n Y ≫ (suspension (TrivialRep G (n + 1))).map f :=
  (sphereSumMap_naturality (joinCoord G (a := n) (b := 1) rfl) (fun _ _ ↦ rfl) (map f)).symm

theorem lowerK_natural (z) :
    lowerK n Y (reducedKMap ((suspension (TrivialRep G (n + 1))).map f) z) =
      reducedKMap ((suspension (TrivialRep G n)).map ((suspension (TrivialRep G 1)).map f))
        (lowerK n Y' z) := by
  rw [lowerK_apply, lowerK_apply, reducedKMap_comp_apply, reducedKMap_comp_apply,
    rightSuspension_naturality]

end Lower

section Raise

variable [Finite G] (n : ℕ) {Y Y' : PointedGSpace.{v} G} (hY : IsCompactT2 Y)
  (hY' : IsCompactT2 Y') (f : Y ⟶ Y')

/-- The periodicity isomorphisms in the degree `-n` are natural. -/
theorem pointedBott_natural (z) :
    pointedBott n hY (reducedKMap ((suspension (TrivialRep G n)).map f) z) =
      reducedKMap ((suspension (TrivialRep G (n + 2))).map f) (pointedBott n hY' z) := by
  refine (planeSuspensionK n Y).injective ?_
  rw [planeSuspensionK_natural]
  refine (LinearEquiv.apply_symm_apply _ _).trans
    ((bottEquiv_natural _ (hY'.suspension n) _ _).trans
    (congrArg _ (LinearEquiv.apply_symm_apply _ _).symm))

/-- **The suspension isomorphism** `K̃_G^{-n}(Y) ≅ K̃_G^{-n-2}(Y) ≅ K̃_G^{-n-1}(S¹ ∧ Y)`, the
composite with the periodicity isomorphism. -/
def raiseK : reducedContinuousK ((suspension (TrivialRep G n)).obj Y) ≃ₗ[repRing ℂ G]
    reducedContinuousK ((suspension (TrivialRep G (n + 1))).obj
      ((suspension (TrivialRep G 1)).obj Y)) :=
  (pointedBott n hY).trans (lowerK (n + 1) Y)

theorem raiseK_apply (z) : raiseK n hY z = lowerK (n + 1) Y (pointedBott n hY z) := rfl

theorem raiseK_natural (z) :
    raiseK n hY (reducedKMap ((suspension (TrivialRep G n)).map f) z) =
      reducedKMap ((suspension (TrivialRep G (n + 1))).map ((suspension (TrivialRep G 1)).map f))
        (raiseK n hY' z) := by
  rw [raiseK_apply, raiseK_apply, pointedBott_natural n hY hY', lowerK_natural]

end Raise

/-! ### The Thom isomorphisms -/

section Thom

variable [Finite G] (U V : ComplexRep G) (n : ℕ) {Y Y' : PointedGSpace.{v} G}
  (hY : IsCompactT2 Y) (hY' : IsCompactT2 Y')

/-- **The Thom isomorphism in the degree `-n`** of a complex representation `V`,
`K̃_G^{-n}(Y) ≅ K̃_G^{-n}(S^V ∧ Y)`: the Thom isomorphism of `Sⁿ ∧ Y` followed by the exchange of
`S^V` and `Sⁿ`. -/
def complexDegreeThom : reducedContinuousK ((suspension (TrivialRep G n)).obj Y) ≃ₗ[repRing ℂ G]
    reducedContinuousK ((suspension (TrivialRep G n)).obj ((suspension V).obj Y)) :=
  (complexThom V (hY.suspension n)).trans (repTwistK (TrivialRep G n) V Y)

theorem complexDegreeThom_apply (y) : complexDegreeThom V n hY y =
    reducedKMap (repTwist (TrivialRep G n) V Y) (complexThom V (hY.suspension n) y) := rfl

theorem complexDegreeThom_natural (f : Y ⟶ Y') (y) :
    complexDegreeThom V n hY (reducedKMap ((suspension (TrivialRep G n)).map f) y) =
      reducedKMap ((suspension (TrivialRep G n)).map ((suspension V).map f))
        (complexDegreeThom V n hY' y) := by
  rw [complexDegreeThom_apply, complexDegreeThom_apply,
    complexThom_natural V _ (hY'.suspension n), reducedKMap_comp_apply, reducedKMap_comp_apply,
    repTwist_naturality]

omit [Finite G] in
theorem repTwist_suspensionCongr (A : Type) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [FiniteDimensional ℝ A] [DistribMulAction G A] {U V : ComplexRep G} (e : U ≃ₗ[ℂ] V)
    (he : ∀ (g : G) u, e (g • u) = g • e u) (Y : PointedGSpace.{v} G) :
    repTwist A U Y ≫ suspensionCongr e he ((suspension A).obj Y) =
      (suspension A).map (suspensionCongr e he Y) ≫ repTwist A V Y := by
  refine Smash.map_ext fun a z ↦ ?_
  induction z using Smash.mk_induction with
  | h s y =>
    have h1 := repTwist_mk A U Y a s y
    have h2 := repTwist_mk A V Y a (OnePoint.map e s) y
    refine Eq.trans ?_ h2.symm
    exact congrArg (map (suspensionCongr e he ((suspension A).obj Y))).1 h1

/-- The Thom isomorphisms in the degree `-n` are natural for linear isomorphisms `e : U → V`. -/
theorem complexDegreeThom_congr {U V : ComplexRep G} (e : U ≃ₗ[ℂ] V)
    (he : ∀ (g : G) u, e (g • u) = g • e u) (y) :
    reducedKMap ((suspension (TrivialRep G n)).map (suspensionCongr e he Y))
        (complexDegreeThom V n hY y) = complexDegreeThom U n hY y := by
  rw [complexDegreeThom_apply, complexDegreeThom_apply, reducedKMap_comp_apply,
    ← repTwist_suspensionCongr, ← reducedKMap_comp_apply, complexThom_congr]

/-- The homeomorphism `S^V ∧ Y ≅ S^W ∧ Y` for the unitary model `W` of `V`. -/
def modelMap (Y : PointedGSpace.{v} G) :
    (suspension V).obj Y ⟶ (suspension (UnitaryModel V)).obj Y :=
  suspensionCongr (UnitaryModel.equiv V) (UnitaryModel.equiv_smul V) Y

/-- The Thom isomorphism of `V` in the degree `-n` in terms of the unitary model of `V`. -/
theorem complexDegreeThom_eq (y) : complexDegreeThom V n hY y =
    reducedKMap ((suspension (TrivialRep G n)).map (modelMap V Y))
      (degreeThom (UnitaryModel V) n hY y) := by
  have h : repTwist (TrivialRep G n) V Y ≫ modelMap V ((suspension (TrivialRep G n)).obj Y) =
      (suspension (TrivialRep G n)).map (modelMap V Y) ≫
        repTwist (TrivialRep G n) (UnitaryModel V) Y :=
    repTwist_suspensionCongr (TrivialRep G n) (UnitaryModel.equiv V)
      (UnitaryModel.equiv_smul V) Y
  rw [degreeThom_apply, reducedKMap_comp_apply, ← h, ← reducedKMap_comp_apply]
  rfl

omit [Finite G] in
/-- The exchange of the coordinates of `S^A` with those of `S^U` and of `S^V`. -/
theorem repTwist_suspensionProd (A : Type) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [FiniteDimensional ℝ A] [DistribMulAction G A] (Y : PointedGSpace.{v} G) :
    (repTwist A U ((suspension V).obj Y) ≫ (suspension U).map (repTwist A V Y)) ≫
        suspensionProd U V ((suspension A).obj Y) =
      (suspension A).map (suspensionProd U V Y) ≫ repTwist A (U.prod V) Y := by
  refine Smash.map_ext fun a z ↦ ?_
  induction z using smash₂_induction with
  | h s t y =>
    have h1 := repTwist_mk A U ((suspension V).obj Y) a s (Smash.mk t y)
    have h2 := repTwist_mk A V Y a t y
    have h3 : (map (suspensionProd U V ((suspension A).obj Y))).1
        (Smash.mk s (Smash.mk t (Smash.mk a y))) =
          Smash.mk (sphereAdd (LinearEquiv.refl ℝ (U × V)) (s, t)) (Smash.mk a y) :=
      sphereSumHomeomorph_mk ((suspension A).obj Y).smul_pt _ s t _
    have h4 : (map (suspensionProd U V Y)).1 (Smash.mk s (Smash.mk t y)) =
        Smash.mk (sphereAdd (LinearEquiv.refl ℝ (U × V)) (s, t)) y :=
      sphereSumHomeomorph_mk Y.smul_pt _ s t y
    have h5 := repTwist_mk A (U.prod V) Y a (sphereAdd (LinearEquiv.refl ℝ (U × V)) (s, t)) y
    refine Eq.trans (congrArg (map (suspensionProd U V ((suspension A).obj Y))).1 ?_)
      (h3.trans (h5.symm.trans ?_))
    · exact (congrArg (map ((suspension U).map (repTwist A V Y))).1 h1).trans
        (congrArg (Smash.mk s) h2)
    · exact congrArg (fun w ↦ (map (repTwist A (U.prod V) Y)).1 (Smash.mk a w)) h4.symm

/-- **The composition of the Thom isomorphisms** in the degree `-n`: under the homeomorphism
`S^U ∧ S^V ∧ Y ≅ S^{U ⊕ V} ∧ Y` the Thom isomorphism of `U ⊕ V` is the composite of those of `V` and
of `U`. -/
theorem complexDegreeThom_prod (y) :
    reducedKMap ((suspension (TrivialRep G n)).map (suspensionProd U V Y))
        (complexDegreeThom (U.prod V) n hY y) =
      complexDegreeThom U n (isCompactT2_complexSuspension V hY) (complexDegreeThom V n hY y) := by
  rw [complexDegreeThom_apply, complexDegreeThom_apply, complexDegreeThom_apply,
    complexThom_natural U _ (isCompactT2_complexSuspension V (hY.suspension n)),
    reducedKMap_comp_apply, reducedKMap_comp_apply, ← complexThom_prod, reducedKMap_comp_apply,
    repTwist_suspensionProd]

/-- **The Thom isomorphisms commute with the suspension isomorphisms**
`K̃_G^{-n-1}(Y) ≅ K̃_G^{-n}(S¹ ∧ Y)`, up to the exchange of `S¹` and `S^V`. -/
theorem complexDegreeThom_lowerK (y) :
    reducedKMap ((suspension (TrivialRep G n)).map (suspensionTwist V Y))
        (complexDegreeThom V n (hY.suspension 1) (lowerK n Y y)) =
      lowerK n ((suspension V).obj Y) (complexDegreeThom V (n + 1) hY y) := by
  have h := repTwist_sum (TrivialRep G n) V Y (joinCoord G (a := n) (b := 1) rfl) (fun _ _ ↦ rfl)
    (rightSuspension n) fun _ ↦ rfl
  rw [lowerK_apply, lowerK_apply, complexDegreeThom_apply, complexDegreeThom_apply,
    complexThom_natural V _ (hY.suspension (n + 1)), reducedKMap_comp_apply,
    reducedKMap_comp_apply, reducedKMap_comp_apply, ← h]
  rfl

/-- The Thom isomorphisms commute with the periodicity isomorphisms. -/
theorem pointedBott_complexDegreeThom (y) :
    pointedBott n (isCompactT2_complexSuspension V hY) (complexDegreeThom V n hY y) =
      complexDegreeThom V (n + 2) hY (pointedBott n hY y) := by
  rw [complexDegreeThom_eq, complexDegreeThom_eq, ← pointedBott_degreeThom,
    pointedBott_natural n _ (isCompactT2_suspension (UnitaryModel V) hY)]

/-- **The Thom isomorphisms commute with the suspension isomorphisms**
`K̃_G^{-n}(Y) ≅ K̃_G^{-n-1}(S¹ ∧ Y)`, up to the exchange of `S¹` and `S^V`. -/
theorem complexDegreeThom_raiseK (y) :
    reducedKMap ((suspension (TrivialRep G (n + 1))).map (suspensionTwist V Y))
        (complexDegreeThom V (n + 1) (hY.suspension 1) (raiseK n hY y)) =
      raiseK n (isCompactT2_complexSuspension V hY) (complexDegreeThom V n hY y) := by
  rw [raiseK_apply, raiseK_apply, complexDegreeThom_lowerK, pointedBott_complexDegreeThom]

end Thom

/-! ### Mapping cones -/

section Cone

variable (n : ℕ) {X Y : PointedGSpace.{v} G} (f : X ⟶ Y)

/-- The map `Sⁿ ∧ C(f) → C(Sⁿ ∧ f)`, `s ∧ [x, t] ↦ [s ∧ x, t]`. -/
def suspensionCone : (suspension (TrivialRep G n)).obj (cone f) ⟶
    cone ((suspension (TrivialRep G n)).map f) :=
  MappingCone.smashCone X.smul_pt (map f) _ Y.smul_pt

theorem map_coneIncl_suspensionCone :
    (suspension (TrivialRep G n)).map (coneIncl f) ≫ suspensionCone n f =
      coneIncl ((suspension (TrivialRep G n)).map f) :=
  MappingCone.smashCone_comp_smashMap_incl X.smul_pt (map f)

theorem reducedKMap_suspension_homotopic (hX : IsCompactT2 X) {f g : X ⟶ Y} (h : Homotopic f g) :
    reducedKMap ((suspension (TrivialRep G n)).map f) =
      reducedKMap ((suspension (TrivialRep G n)).map g) :=
  have := (hX.suspension n).compactSpace
  reducedKMap_homotopic (h.suspension_map _)

variable [Finite G]

/-- **Exactness for mapping cones** in the degree `-n`: for every pointed `G`-map `f : X → Y` the
sequence `K̃_G^{-n}(C(f)) → K̃_G^{-n}(Y) → K̃_G^{-n}(X)` is exact. -/
theorem exact_suspension_coneIncl (hX : IsCompactT2 X) (hY : IsCompactT2 Y) :
    Function.Exact (reducedKMap ((suspension (TrivialRep G n)).map (coneIncl f)))
      (reducedKMap ((suspension (TrivialRep G n)).map f)) := by
  have h := exact_coneIncl ((suspension (TrivialRep G n)).map f) (hX.suspension n)
    (hY.suspension n)
  intro y
  constructor
  · intro hy
    obtain ⟨z, rfl⟩ := (h y).1 hy
    exact ⟨reducedKMap (suspensionCone n f) z, by
      rw [reducedKMap_comp_apply, map_coneIncl_suspensionCone]⟩
  · rintro ⟨z, rfl⟩
    have h1 : Homotopic (f ≫ coneIncl f) (constHom X (cone f)) :=
      MappingCone.incl_comp_homotopic X.smul_pt (map f)
    rw [reducedKMap_comp_apply, ← Functor.map_comp, reducedKMap_suspension_homotopic n hX h1,
      suspension_map_constHom, reducedKMap_constHom]
    rfl

end Cone

end TopComb.EquivariantStable
