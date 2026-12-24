module

public import TopComb.KTheory.EquivariantProducts.CoordinateSigns
public import TopComb.KTheory.EquivariantProducts.ReducedProduct

/-!
# Products of the reduced equivariant K-groups in degrees `≤ 0`

Let `X` and `Y` be pointed compact Hausdorff `G`-spaces, for a finite group `G`, and let
`K̃_G^{-n}(X) = K̃_G(Sⁿ ∧ X)`. The external product of the reduced groups and the homeomorphism

  `S^{m+n} ∧ (X ∧ Y) ≅ (Sᵐ ∧ X) ∧ (Sⁿ ∧ Y)`, `(s, t) ∧ (x ∧ y) ↦ (s ∧ x) ∧ (t ∧ y)`

(`TopComb.shuffleHom`; the first `m` coordinates belong to `Sᵐ`) give the products
(`TopComb.degreeMul`)

  `K̃_G^{-m}(X) × K̃_G^{-n}(Y) → K̃_G^{-m-n}(X ∧ Y)`.

They are `R(G)`-bilinear and natural (`TopComb.reducedKMap_degreeMul`), associative
(`TopComb.degreeMul_assoc`), and graded commutative (`TopComb.degreeMul_comm`): under the exchange
`X ∧ Y ≅ Y ∧ X` the product `y · x` corresponds to `(-1)^{mn} x · y`.

Compare T. tom Dieck, *Transformation Groups*, de Gruyter 1987, IV.10, p. 291, and G. Segal,
*Equivariant K-theory*, Publ. Math. IHÉS 34 (1968), §2.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti Topology Set OnePoint

universe u

namespace TopComb

open BurnsideRing PointedGSpace EquivariantStable EquivariantThom

variable {G : Type u} [Group G]

/-! ### The exchange of the spheres and the spaces -/

section Shuffle

variable {m n k : ℕ} (h : m + n = k)

omit [Group G] in
theorem exists_eq_sphereAdd (w : OnePoint (TrivialRep G k)) :
    ∃ s t, w = sphereAdd (joinCoord G h) (s, t) := by
  cases w with
  | infty => exact ⟨∞, ∞, rfl⟩
  | coe w => exact ⟨((joinCoord G h).symm w).1, ((joinCoord G h).symm w).2,
      congrArg OnePoint.some ((joinCoord G h).apply_symm_apply w).symm⟩

/-- Two pointed `G`-maps on `S^{m+n} ∧ Z` which agree on the points `(s, t) ∧ z` are equal. -/
theorem suspension_sum_ext {Z T : PointedGSpace.{u} G}
    {f g : (suspension (TrivialRep G k)).obj Z ⟶ T}
    (hfg : ∀ (s : OnePoint (TrivialRep G m)) (t : OnePoint (TrivialRep G n)) (z : Z),
      f.1 (Smash.mk (sphereAdd (joinCoord G h) (s, t)) z) =
        g.1 (Smash.mk (sphereAdd (joinCoord G h) (s, t)) z)) : f = g := by
  refine (cancel_epi (push (joinCoord G h) (fun _ _ ↦ rfl) Z)).1 (smash₂_ext fun s t z ↦ ?_)
  have h1 := push_mk (joinCoord G h) (fun _ _ ↦ rfl) Z s t z
  exact (comp_eq_of_eq _ f h1 rfl).trans ((hfg s t z).trans (comp_eq_of_eq _ g h1 rfl).symm)

variable (X Y : PointedGSpace.{u} G)

/-- **The homeomorphism** `S^{m+n} ∧ (X ∧ Y) → (Sᵐ ∧ X) ∧ (Sⁿ ∧ Y)`,
`(s, t) ∧ (x ∧ y) ↦ (s ∧ x) ∧ (t ∧ y)`. -/
def shuffleHom : (suspension (TrivialRep G k)).obj (X.smash Y) ⟶
    ((suspension (TrivialRep G m)).obj X).smash ((suspension (TrivialRep G n)).obj Y) :=
  sphereSumInv (X.smash Y).smul_pt (joinCoord G h) (fun _ _ ↦ rfl) ≫
    (suspension (TrivialRep G m)).map (exchange (trivialSphere G n) X Y) ≫
      assocLeft (trivialSphere G m) X ((suspension (TrivialRep G n)).obj Y)

theorem shuffleHom_mk (s : OnePoint (TrivialRep G m)) (t : OnePoint (TrivialRep G n)) (x : X)
    (y : Y) : (shuffleHom h X Y).1 (Smash.mk (sphereAdd (joinCoord G h) (s, t)) (smk x y)) =
      smk (A := (suspension (TrivialRep G m)).obj X) (B := (suspension (TrivialRep G n)).obj Y)
        (Smash.mk s x) (Smash.mk t y) := by
  have h1 : (sphereSumHomeomorph (X.smash Y).smul_pt (joinCoord G h)).symm
      (Smash.mk (sphereAdd (joinCoord G h) (s, t)) (smk x y)) =
        Smash.mk s (Smash.mk t (smk x y)) :=
    (Homeomorph.symm_apply_eq _).2 (sphereSumHomeomorph_mk _ _ s t _).symm
  exact comp_eq_of_eq _ _ h1 rfl

variable {X Y}

/-- Two pointed `G`-maps on `S^{m+n} ∧ (X ∧ Y)` which agree on the points `(s, t) ∧ (x ∧ y)` are
equal. -/
theorem suspension_smash_ext {T : PointedGSpace.{u} G}
    {f g : (suspension (TrivialRep G k)).obj (X.smash Y) ⟶ T}
    (hfg : ∀ (s : OnePoint (TrivialRep G m)) (t : OnePoint (TrivialRep G n)) (x : X) (y : Y),
      f.1 (Smash.mk (sphereAdd (joinCoord G h) (s, t)) (smk x y)) =
        g.1 (Smash.mk (sphereAdd (joinCoord G h) (s, t)) (smk x y))) : f = g :=
  suspension_sum_ext h fun s t z ↦ by
    obtain ⟨x, y, rfl⟩ := smk_surjective z
    exact hfg s t x y

theorem shuffleHom_naturality {X' Y' : PointedGSpace.{u} G} (f : X ⟶ X') (g : Y ⟶ Y') :
    (suspension (TrivialRep G k)).map (smashHom f g) ≫ shuffleHom h X' Y' =
      shuffleHom h X Y ≫ smashHom ((suspension (TrivialRep G m)).map f)
        ((suspension (TrivialRep G n)).map g) :=
  suspension_smash_ext h fun s t x y ↦
    (comp_eq_of_eq ((suspension (TrivialRep G k)).map (smashHom f g)) _ rfl
      (shuffleHom_mk h X' Y' s t (f.1 x) (g.1 y))).trans
        (comp_eq_of_eq _ (smashHom ((suspension (TrivialRep G m)).map f)
          ((suspension (TrivialRep G n)).map g)) (shuffleHom_mk h X Y s t x y) rfl).symm

end Shuffle

/-! ### The products -/

section Products

variable [Finite G] {m n k : ℕ} (h : m + n = k) {X Y : PointedGSpace.{u} G}
  (hX : IsCompactT2 X) (hY : IsCompactT2 Y)

/-- **The product** `K̃_G^{-m}(X) × K̃_G^{-n}(Y) → K̃_G^{-m-n}(X ∧ Y)`. -/
def degreeMul : reducedContinuousK ((suspension (TrivialRep G m)).obj X) →ₗ[repRing ℂ G]
    reducedContinuousK ((suspension (TrivialRep G n)).obj Y) →ₗ[repRing ℂ G]
      reducedContinuousK ((suspension (TrivialRep G k)).obj (X.smash Y)) :=
  (smashK (hX.suspension m) (hY.suspension n)).compr₂ (reducedKMap (shuffleHom h X Y))

theorem degreeMul_apply (x) (y) : degreeMul h hX hY x y =
    reducedKMap (shuffleHom h X Y) (smashK (hX.suspension m) (hY.suspension n) x y) := rfl

/-- **The products are natural.** -/
theorem reducedKMap_degreeMul {X' Y' : PointedGSpace.{u} G} (hX' : IsCompactT2 X')
    (hY' : IsCompactT2 Y') (f : X ⟶ X') (g : Y ⟶ Y') (x) (y) :
    reducedKMap ((suspension (TrivialRep G k)).map (smashHom f g)) (degreeMul h hX' hY' x y) =
      degreeMul h hX hY (reducedKMap ((suspension (TrivialRep G m)).map f) x)
        (reducedKMap ((suspension (TrivialRep G n)).map g) y) := by
  rw [degreeMul_apply, degreeMul_apply, reducedKMap_comp_apply, shuffleHom_naturality,
    ← reducedKMap_comp_apply, reducedKMap_smashK (hX.suspension m) (hY.suspension n)]

omit [Finite G] in
/-- A congruence for the pullbacks along equal maps. -/
theorem reducedKMap_congr {Z Z' : PointedGSpace.{u} G} {f g : Z ⟶ Z'} (hfg : f = g) (z) :
    reducedKMap f z = reducedKMap g z := by rw [hfg]

/-- **The products are associative.** -/
theorem degreeMul_assoc {Z : PointedGSpace.{u} G} (hZ : IsCompactT2 Z) [LocallyCompactSpace X]
    {p a b q : ℕ} (h₁ : m + n = a) (h₂ : a + p = q) (h₃ : n + p = b) (h₄ : m + b = q)
    (x) (y) (z) :
    reducedKMap ((suspension (TrivialRep G q)).map (assocHom X Y Z))
        (degreeMul h₂ (hX.smash hY) hZ (degreeMul h₁ hX hY x y) z) =
      degreeMul h₄ hX (hY.smash hZ) x (degreeMul h₃ hY hZ y z) := by
  have hXm := hX.suspension m
  have hYn := hY.suspension n
  have hZp := hZ.suspension p
  have := hXm.compactSpace
  have := hXm.t2Space
  have e1 := reducedKMap_smashK ((hX.smash hY).suspension a) hZp (hXm.smash hYn) hZp
    (shuffleHom h₁ X Y) (𝟙 _) (smashK hXm hYn x y) z
  have e2 := reducedKMap_smashK hXm ((hY.smash hZ).suspension b) hXm (hYn.smash hZp) (𝟙 _)
    (shuffleHom h₃ Y Z) x (smashK hYn hZp y z)
  rw [reducedKMap_id] at e1 e2
  rw [degreeMul_apply, degreeMul_apply, degreeMul_apply, degreeMul_apply]
  refine (congrArg (fun w ↦ reducedKMap _ (reducedKMap _ w)) e1.symm).trans
    (Eq.trans ?_ (congrArg (reducedKMap _) e2))
  rw [← reducedKMap_assocHom_smashK, reducedKMap_comp_apply, reducedKMap_comp_apply,
    reducedKMap_comp_apply, reducedKMap_comp_apply]
  refine reducedKMap_congr (suspension_sum_ext h₄ fun s w v ↦ ?_) _
  obtain ⟨x, v, rfl⟩ := smk_surjective v
  obtain ⟨y, z, rfl⟩ := smk_surjective v
  have key : ∀ t r, w = sphereAdd (joinCoord G h₃) (t, r) →
      (((suspension (TrivialRep G q)).map (assocHom X Y Z) ≫ shuffleHom h₂ (X.smash Y) Z) ≫
        smashHom (shuffleHom h₁ X Y) (𝟙 _)).1
          (Smash.mk (sphereAdd (joinCoord G h₄) (s, w)) (smk x (smk y z))) =
      ((shuffleHom h₄ X (Y.smash Z) ≫ smashHom (𝟙 _) (shuffleHom h₃ Y Z)) ≫
        assocHom _ _ _).1 (Smash.mk (sphereAdd (joinCoord G h₄) (s, w)) (smk x (smk y z))) := by
    rintro t r rfl
    have f1 := comp_eq_of_eq (shuffleHom h₄ X (Y.smash Z)) (smashHom (𝟙 _) (shuffleHom h₃ Y Z))
      (shuffleHom_mk h₄ X (Y.smash Z) s _ x (smk y z))
        (congrArg (smk (A := (suspension (TrivialRep G m)).obj X) (Smash.mk s x))
          (shuffleHom_mk h₃ Y Z t r y z))
    have f2 := comp_eq_of_eq _ (assocHom ((suspension (TrivialRep G m)).obj X)
      ((suspension (TrivialRep G n)).obj Y) ((suspension (TrivialRep G p)).obj Z)) f1 rfl
    have f3 : ((suspension (TrivialRep G q)).map (assocHom X Y Z)).1 (Smash.mk (sphereAdd
        (joinCoord G h₄) (s, sphereAdd (joinCoord G h₃) (t, r))) (smk x (smk y z))) =
          Smash.mk (sphereAdd (joinCoord G h₂) (sphereAdd (joinCoord G h₁) (s, t), r))
            (smk (A := X.smash Y) (smk x y) z) := by
      rw [← sphereAdd_assoc (joinCoord G h₄) (joinCoord G h₃) (joinCoord G h₂) (joinCoord G h₁)
        fun a b c ↦ (joinCoord_assoc h₃ h₄ h₁ h₂ a b c).symm]
      rfl
    have f4 := comp_eq_of_eq _ (shuffleHom h₂ (X.smash Y) Z) f3
      (shuffleHom_mk h₂ (X.smash Y) Z _ r (smk x y) z)
    have f5 := comp_eq_of_eq _ (smashHom (shuffleHom h₁ X Y)
      (𝟙 ((suspension (TrivialRep G p)).obj Z))) f4
        (congrArg (fun v ↦ smk (B := (suspension (TrivialRep G p)).obj Z) v (Smash.mk r z))
          (shuffleHom_mk h₁ X Y s t x y))
    exact f5.trans f2.symm
  obtain ⟨t, r, hw⟩ := exists_eq_sphereAdd h₃ w
  exact key t r hw

end Products

/-! ### Graded commutativity -/

section Commutativity

theorem val_finRotate_pow (k j : ℕ) (i : Fin (k + 1)) :
    ((finRotate (k + 1) ^ j) i : Fin (k + 1)).1 = (i.1 + j) % (k + 1) := by
  induction j with
  | zero => rw [pow_zero, add_zero, Nat.mod_eq_of_lt i.2]; rfl
  | succ j ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, finRotate_apply, Fin.val_add, ih, Fin.val_one',
      ← Nat.add_mod, add_assoc]

variable {m n k : ℕ}

omit [Group G] in
/-- The exchange of the coordinates of `ℝⁿ ⊕ ℝᵐ` is a power of the cyclic permutation. -/
theorem permLin_joinCoord (h : m + n = k) (h' : n + m = k) (s : TrivialRep G m)
    (t : TrivialRep G n) :
    permLin G (finRotate k ^ m) (joinCoord G h (s, t)) = joinCoord G h' (t, s) := by
  funext i
  obtain ⟨k, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by have := i.2; omega⟩
  change joinCoord G h (s, t) ((finRotate (k + 1) ^ m) i) = _
  rw [joinCoord_apply, joinCoord_apply]
  have hi := i.2
  have hv := val_finRotate_pow k m i
  by_cases h1 : i.1 < n
  · have h2 : (i.1 + m) % (k + 1) = i.1 + m := Nat.mod_eq_of_lt (by omega)
    rw [dite_eq_left h1, dite_eq_right (by omega)]
    exact congrArg t (Fin.ext (by simp only; omega))
  · have h2 : (i.1 + m) % (k + 1) = i.1 - n := by
      rw [show i.1 + m = (i.1 - n) + (k + 1) by omega, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega)
    rw [dite_eq_right h1, dite_eq_left (by omega)]
    exact congrArg s (Fin.ext (by simp only; omega))

theorem sign_finRotate_pow (h : m + n = k) :
    (Equiv.Perm.sign (finRotate k ^ m) : ℤ) = (-1) ^ (m * n) := by
  subst h
  rw [map_pow, sign_finRotate, ← pow_mul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
  refine neg_one_pow_congr ?_
  rcases m with _ | m
  · simp
  · rw [show m + 1 + n - 1 = m + n by omega, Nat.even_mul, Nat.even_mul, Nat.even_add,
      Nat.even_add_one]
    tauto

variable [Finite G] (h : m + n = k) (h' : n + m = k) {X Y : PointedGSpace.{u} G}
  (hX : IsCompactT2 X) (hY : IsCompactT2 Y)

/-- **The products are graded commutative**: under the exchange `X ∧ Y → Y ∧ X` the product `y · x`
of `y ∈ K̃_G^{-n}(Y)` and `x ∈ K̃_G^{-m}(X)` corresponds to `(-1)^{mn} x · y`. -/
theorem degreeMul_comm (x) (y) :
    reducedKMap ((suspension (TrivialRep G k)).map (swapHom X Y)) (degreeMul h' hY hX y x) =
      ((-1) ^ (m * n) : ℤ) • degreeMul h hX hY x y := by
  have hXm := hX.suspension m
  have hYn := hY.suspension n
  have h0 : (suspension (TrivialRep G k)).map (swapHom X Y) ≫ shuffleHom h' Y X =
      permSphere (X.smash Y) (finRotate k ^ n) ≫ shuffleHom h X Y ≫
        swapHom ((suspension (TrivialRep G m)).obj X) ((suspension (TrivialRep G n)).obj Y) := by
    refine suspension_smash_ext h' fun t s x y ↦ ?_
    have f1 : ((suspension (TrivialRep G k)).map (swapHom X Y)).1 (Smash.mk (sphereAdd
        (joinCoord G h') (t, s)) (smk x y)) = Smash.mk (sphereAdd (joinCoord G h') (t, s))
          (smk y x) := rfl
    have f2 : (permSphere (X.smash Y) (finRotate k ^ n)).1 (Smash.mk (sphereAdd (joinCoord G h')
        (t, s)) (smk x y)) = Smash.mk (sphereAdd (joinCoord G h) (s, t)) (smk x y) := by
      refine congrArg (Smash.mk · (smk x y)) ?_
      cases s with
      | infty => cases t <;> rfl
      | coe s =>
        cases t with
        | infty => rfl
        | coe t => exact congrArg OnePoint.some (permLin_joinCoord h' h t s)
    have f3 := comp_eq_of_eq _ (swapHom ((suspension (TrivialRep G m)).obj X)
      ((suspension (TrivialRep G n)).obj Y)) (shuffleHom_mk h X Y s t x y) rfl
    exact (comp_eq_of_eq _ _ f1 (shuffleHom_mk h' Y X t s y x)).trans
      (comp_eq_of_eq _ _ f2 f3).symm
  have h1 := reducedKMap_permSphere (hX.smash hY) (finRotate k ^ n) (degreeMul h hX hY x y)
  rw [sign_finRotate_pow h', mul_comm n m] at h1
  refine Eq.trans ?_ h1
  rw [degreeMul_apply, degreeMul_apply, ← reducedKMap_swapHom_smashK hXm hYn,
    reducedKMap_comp_apply, h0, ← reducedKMap_comp_apply, ← reducedKMap_comp_apply]

/-- Graded commutativity as a formula for the product `x · y`. -/
theorem degreeMul_eq_swap (x) (y) : degreeMul h hX hY x y = ((-1) ^ (m * n) : ℤ) •
    reducedKMap ((suspension (TrivialRep G k)).map (swapHom X Y)) (degreeMul h' hY hX y x) := by
  rw [degreeMul_comm h h' hX hY, smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]

end Commutativity

end TopComb
