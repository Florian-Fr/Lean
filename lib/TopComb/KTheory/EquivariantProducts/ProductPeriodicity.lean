module

public import TopComb.KTheory.EquivariantProducts.DegreeProducts

/-!
# Products, periodicity and Thom isomorphisms

The products `K̃_G^{-m}(X) × K̃_G^{-n}(Y) → K̃_G^{-m-n}(X ∧ Y)` commute with the periodicity
isomorphisms `β : K̃_G^{-n}(Y) ≅ K̃_G^{-n-2}(Y)` without a sign: `β(x) · y = β(x · y) = x · β(y)`
(`TopComb.pointedBott_degreeMul_left`, `TopComb.pointedBott_degreeMul_right`). They also commute
without a sign with the Thom isomorphisms `Φ_V : K̃_G^{-n}(Y) ≅ K̃_G^{-n}(S^V ∧ Y)` of complex
representations `V`: up to the canonical homeomorphisms, `Φ_V(x) · y = Φ_V(x · y) = x · Φ_V(y)`
(`TopComb.complexDegreeThom_degreeMul_left`, `TopComb.complexDegreeThom_degreeMul_right`).

Both isomorphisms are products with an element of the group of a sphere, and the statements follow
from the associativity of the external product.

Compare T. tom Dieck, *Transformation Groups*, de Gruyter 1987, IV.10, p. 291, and G. Segal,
*Equivariant K-theory*, Publ. Math. IHÉS 34 (1968), §2.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti Topology Set OnePoint

universe u

namespace TopComb

open BurnsideRing PointedGSpace EquivariantStable EquivariantThom

variable {G : Type u} [Group G] [Finite G] {m n k : ℕ} (h : m + n = k) {X Y : PointedGSpace.{u} G}
  (hX : IsCompactT2 X) (hY : IsCompactT2 Y)

/-- Isomorphisms of modules commute with the multiplication by integers. -/
theorem linearEquiv_map_zsmul {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (e : M ≃ₗ[R] N) (c : ℤ) (x : M) : e (c • x) = c • e x :=
  map_zsmul e c x

omit [Finite G] in
/-- The map `id ∧ ν` for the homeomorphism `ν : S^{m+n} ∧ (X ∧ Y) ≅ (Sᵐ ∧ X) ∧ (Sⁿ ∧ Y)`. -/
theorem smashHom_shuffleHom_mk (T : PointedGSpace.{0} G) (r : T) (s : OnePoint (TrivialRep G m))
    (t : OnePoint (TrivialRep G n)) (x : X) (y : Y) :
    (smashHom (𝟙 T) (shuffleHom h X Y)).1 (smk r (Smash.mk (sphereAdd (joinCoord G h) (s, t))
      (smk x y))) = smk (B := ((suspension (TrivialRep G m)).obj X).smash
        ((suspension (TrivialRep G n)).obj Y)) r (smk (A := (suspension (TrivialRep G m)).obj X)
          (B := (suspension (TrivialRep G n)).obj Y) (Smash.mk s x) (Smash.mk t y)) :=
  congrArg (smk r) (shuffleHom_mk h X Y s t x y)

/-! ### Periodicity -/

section Bott

/-- The image of `y` under the periodicity isomorphism is determined by the product of `y` with the
Bott class of `S²`. -/
theorem planeSuspensionK_pointedBott
    (y : reducedContinuousK ((suspension (TrivialRep G n)).obj Y)) :
    reducedKMap (planeSuspension n Y) (pointedBott n hY y) =
      smashK (isCompactT2_trivialSphere G 2) (hY.suspension n) (planeBottK G) y := by
  rw [← bottEquiv_eq_smashK]
  exact (planeSuspensionK n Y).apply_symm_apply _

/-- **Periodicity in the first factor**: `β(x) · y = β(x · y)`. -/
theorem pointedBott_degreeMul_left (h' : m + 2 + n = k + 2) (x) (y) :
    degreeMul h' hX hY (pointedBott m hX x) y = pointedBott k (hX.smash hY) (degreeMul h hX hY x y)
    := by
  have hS := isCompactT2_trivialSphere G 2
  have hXm := hX.suspension m
  have hYn := hY.suspension n
  refine (planeSuspensionK k (X.smash Y)).injective ?_
  rw [planeSuspensionK_apply, planeSuspensionK_apply, planeSuspensionK_pointedBott,
    degreeMul_apply, degreeMul_apply]
  have e1 := reducedKMap_smashK hS ((hX.smash hY).suspension k) hS (hXm.smash hYn) (𝟙 _)
    (shuffleHom h X Y) (planeBottK G) (smashK hXm hYn x y)
  have e2 := reducedKMap_smashK (hS.smash hXm) hYn (hX.suspension (m + 2)) hYn
    (planeSuspension m X) (𝟙 _) (pointedBott m hX x) y
  rw [reducedKMap_id] at e1 e2
  replace e2 := e2.trans (congrArg (fun w ↦ smashK _ hYn w y) (planeSuspensionK_pointedBott hX x))
  refine Eq.trans ?_ e1
  refine Eq.trans ?_ (congrArg (reducedKMap _)
    (reducedKMap_assocHom_smashK hS hXm hYn (planeBottK G) x y))
  refine Eq.trans ?_ (congrArg (fun w ↦ reducedKMap _ (reducedKMap _ w)) e2)
  rw [reducedKMap_comp_apply, reducedKMap_comp_apply]
  refine Eq.trans ?_ (reducedKMap_comp_apply _ _ _).symm
  refine reducedKMap_congr (smash_ext fun r w ↦ ?_) _
  obtain ⟨w, v, rfl⟩ := smk_surjective (A := trivialSphere G k) w
  obtain ⟨s, t, rfl⟩ := exists_eq_sphereAdd h w
  obtain ⟨x, y, rfl⟩ := smk_surjective v
  have f1 : (planeSuspension k (X.smash Y)).1 (Smash.mk r (Smash.mk (sphereAdd (joinCoord G h)
      (s, t)) (smk x y))) = Smash.mk (sphereAdd (joinCoord G h') (sphereAdd (joinCoord G
        (Nat.add_comm 2 m)) (r, s), t)) (smk x y) := by
    rw [← sphereAdd_assoc (joinCoord G (Nat.add_comm 2 k)) (joinCoord G h) (joinCoord G h')
      (joinCoord G (Nat.add_comm 2 m)) fun a b c ↦ (joinCoord_assoc _ _ _ _ a b c).symm]
    exact planeSuspension_mk k (X.smash Y) r _ (smk x y)
  have f2 := comp_eq_of_eq (planeSuspension k (X.smash Y)) (shuffleHom h' X Y) f1
    (shuffleHom_mk h' X Y _ t x y)
  refine f2.trans (Eq.symm ?_)
  have f3 := comp_eq_of_eq (smashHom (𝟙 (trivialSphere G 2)) (shuffleHom h X Y))
    (assocHom (trivialSphere G 2) ((suspension (TrivialRep G m)).obj X)
      ((suspension (TrivialRep G n)).obj Y))
        (smashHom_shuffleHom_mk h (trivialSphere G 2) r s t x y) rfl
  exact comp_eq_of_eq _ (smashHom (planeSuspension m X) (𝟙 ((suspension (TrivialRep G n)).obj Y)))
    f3 (congrArg (fun v ↦ smk (B := (suspension (TrivialRep G n)).obj Y) v (Smash.mk t y))
      (planeSuspension_mk m X r s x))

/-- **Periodicity in the second factor**: `x · β(y) = β(x · y)`. -/
theorem pointedBott_degreeMul_right (h' : m + (n + 2) = k + 2) (x) (y) :
    degreeMul h' hX hY x (pointedBott n hY y) = pointedBott k (hX.smash hY) (degreeMul h hX hY x y)
    := by
  rw [degreeMul_eq_swap h' (by omega) hX hY, degreeMul_eq_swap h (by omega) hX hY,
    pointedBott_degreeMul_left (by omega : n + m = k), linearEquiv_map_zsmul,
    pointedBott_natural k (hX.smash hY) (hY.smash hX), mul_add, pow_add,
    Even.neg_one_pow (n := m * 2) (even_two.mul_left m), mul_one]

end Bott

/-! ### Thom isomorphisms -/

section Thom

variable (V : ComplexRep G)

omit [Finite G] in
/-- The homeomorphism `S^V ∧ (X ∧ Y) → (S^V ∧ X) ∧ Y`. -/
def thomAssoc (X Y : PointedGSpace.{u} G) :
    (suspension V).obj (X.smash Y) ⟶ ((suspension V).obj X).smash Y :=
  assocLeft (repSphere G V) X Y

omit [Finite G] in
/-- The homeomorphism `S^V ∧ (X ∧ Y) → X ∧ (S^V ∧ Y)`. -/
def thomExchange (X Y : PointedGSpace.{u} G) :
    (suspension V).obj (X.smash Y) ⟶ X.smash ((suspension V).obj Y) :=
  exchange (repSphere G V) X Y

/-- The Thom isomorphism in the degree `-n` is the product with the Bott class of `S^V`, up to the
exchange of the spheres. -/
theorem repTwist_complexDegreeThom (y : reducedContinuousK ((suspension (TrivialRep G n)).obj Y)) :
    reducedKMap (repTwist V (TrivialRep G n) Y) (complexDegreeThom V n hY y) =
      smashK (isCompactT2_complexSphere V) (hY.suspension n) (reducedBottK V) y := by
  rw [complexDegreeThom_apply, reducedKMap_comp_apply, repTwist_comp, reducedKMap_id,
    complexThom_eq_smashK]
  rfl

omit [Finite G] in
theorem repTwist_comp_shuffleHom (X Y : PointedGSpace.{u} G) :
    (repTwist V (TrivialRep G k) (X.smash Y) ≫ (suspension (TrivialRep G k)).map
        (thomAssoc V X Y)) ≫ shuffleHom h ((suspension V).obj X) Y =
      (smashHom (𝟙 (repSphere G V)) (shuffleHom h X Y) ≫
        assocHom (repSphere G V) ((suspension (TrivialRep G m)).obj X)
          ((suspension (TrivialRep G n)).obj Y)) ≫
        smashHom (B := (suspension (TrivialRep G n)).obj Y) (repTwist V (TrivialRep G m) X)
          (𝟙 _) := by
  refine smash_ext fun r w ↦ ?_
  obtain ⟨w, v, rfl⟩ := smk_surjective (A := trivialSphere G k) w
  obtain ⟨s, t, rfl⟩ := exists_eq_sphereAdd h w
  obtain ⟨x, y, rfl⟩ := smk_surjective v
  have f0 : ((suspension (TrivialRep G k)).map (thomAssoc V X Y)).1 (Smash.mk (sphereAdd
      (joinCoord G h) (s, t)) (Smash.mk r (smk x y))) = Smash.mk (sphereAdd (joinCoord G h) (s, t))
        (smk (A := (suspension V).obj X) (Smash.mk r x) y) := rfl
  have f1 := comp_eq_of_eq _ _ (repTwist_mk V (TrivialRep G k) (X.smash Y) r _ (smk x y)) f0
  have f2 := comp_eq_of_eq _ _ f1 (shuffleHom_mk h ((suspension V).obj X) Y s t (Smash.mk r x) y)
  have f3 := comp_eq_of_eq _ (assocHom (repSphere G V) ((suspension (TrivialRep G m)).obj X)
    ((suspension (TrivialRep G n)).obj Y)) (smashHom_shuffleHom_mk h (repSphere G V) r s t x y) rfl
  have f4 : (smashHom (B := (suspension (TrivialRep G n)).obj Y) (repTwist V (TrivialRep G m) X)
      (𝟙 _)).1 (smk (A := (suspension V).obj ((suspension (TrivialRep G m)).obj X))
        (Smash.mk r (Smash.mk s x)) (Smash.mk t y)) =
          smk (A := (suspension (TrivialRep G m)).obj ((suspension V).obj X))
            (Smash.mk s (Smash.mk r x)) (Smash.mk t y) :=
    congrArg (fun v ↦ smk (A := (suspension (TrivialRep G m)).obj ((suspension V).obj X))
      (B := (suspension (TrivialRep G n)).obj Y) v (Smash.mk t y))
        (repTwist_mk V (TrivialRep G m) X r s x)
  exact f2.trans (comp_eq_of_eq _ _ f3 f4).symm

/-- **The Thom isomorphism in the first factor**: under the homeomorphism
`S^V ∧ (X ∧ Y) ≅ (S^V ∧ X) ∧ Y` the product `Φ_V(x) · y` corresponds to `Φ_V(x · y)`. -/
theorem complexDegreeThom_degreeMul_left (x) (y) :
    reducedKMap ((suspension (TrivialRep G k)).map (thomAssoc V X Y))
        (degreeMul h (isCompactT2_complexSuspension V hX) hY (complexDegreeThom V m hX x) y) =
      complexDegreeThom V k (hX.smash hY) (degreeMul h hX hY x y) := by
  have hS := isCompactT2_complexSphere V
  have hXm := hX.suspension m
  have hYn := hY.suspension n
  have hVX := isCompactT2_complexSuspension V hX
  refine (repTwistK V (TrivialRep G k) (X.smash Y)).injective ?_
  have e1 := reducedKMap_smashK hS ((hX.smash hY).suspension k) hS (hXm.smash hYn) (𝟙 _)
    (shuffleHom h X Y) (reducedBottK V) (smashK hXm hYn x y)
  have e2 := reducedKMap_smashK (hS.smash hXm) hYn (hVX.suspension m) hYn
    (repTwist V (TrivialRep G m) X) (𝟙 _) (complexDegreeThom V m hX x) y
  rw [reducedKMap_id] at e1 e2
  replace e2 := e2.trans (congrArg (fun w ↦ smashK _ hYn w y) (repTwist_complexDegreeThom hX V x))
  have e3 := reducedKMap_assocHom_smashK hS hXm hYn (reducedBottK V) x y
  refine Eq.trans ?_ ((congrArg (reducedKMap _) (((congrArg (reducedKMap _) e2).trans e3))).trans
    (e1.trans (repTwist_complexDegreeThom (hX.smash hY) V (degreeMul h hX hY x y)).symm))
  refine (reducedKMap_comp_apply (repTwist V (TrivialRep G k) (X.smash Y)) ((suspension
    (TrivialRep G k)).map (thomAssoc V X Y)) (degreeMul h hVX hY _ y)).trans ?_
  refine (reducedKMap_comp_apply _ (shuffleHom h ((suspension V).obj X) Y) _).trans ?_
  refine (reducedKMap_congr (repTwist_comp_shuffleHom h V X Y) _).trans ?_
  refine (reducedKMap_comp_apply _ _ _).symm.trans ?_
  exact (reducedKMap_comp_apply _ _ _).symm

omit [Finite G] in
theorem thomExchange_comp_swapHom (X Y : PointedGSpace.{u} G) :
    thomExchange V X Y ≫ swapHom X ((suspension V).obj Y) =
      (suspension V).map (swapHom X Y) ≫ thomAssoc V Y X := by
  refine smash_ext fun r w ↦ ?_
  obtain ⟨x, y, rfl⟩ := smk_surjective w
  rfl

/-- **The Thom isomorphism in the second factor**: under the homeomorphism
`S^V ∧ (X ∧ Y) ≅ X ∧ (S^V ∧ Y)` the product `x · Φ_V(y)` corresponds to `Φ_V(x · y)`. -/
theorem complexDegreeThom_degreeMul_right (x) (y) :
    reducedKMap ((suspension (TrivialRep G k)).map (thomExchange V X Y))
        (degreeMul h hX (isCompactT2_complexSuspension V hY) x (complexDegreeThom V n hY y)) =
      complexDegreeThom V k (hX.smash hY) (degreeMul h hX hY x y) := by
  have hVY := isCompactT2_complexSuspension V hY
  rw [degreeMul_eq_swap h (by omega) hX hVY, degreeMul_eq_swap h (by omega) hX hY, map_zsmul,
    linearEquiv_map_zsmul, complexDegreeThom_natural V k (hX.smash hY) (hY.smash hX),
    ← complexDegreeThom_degreeMul_left (by omega : n + m = k) hY hX, reducedKMap_comp_apply,
    reducedKMap_comp_apply, ← Functor.map_comp, ← Functor.map_comp]
  rw [thomExchange_comp_swapHom]

end Thom

end TopComb
