module

public import TopComb.StiefelWhitney.GroupClasses
public import TopComb.WreathSquare.PermutationBundle
public import TopComb.WreathSquare.ElementaryAbelianImage
public import TopComb.InvariantTheory.RegularBundleAssociated
public import TopComb.InvariantTheory.RegularBundleInfinite

/-!
# The Stiefel–Whitney classes of the permutation representation

Let `w_i ∈ Hⁱ(𝔖_n; 𝔽₂)` be the Stiefel–Whitney classes of the permutation representation of the
symmetric group on `ℝ^n`, that is, of the bundle `ξ_n` over `B𝔖_n = F(ℝ^∞, n)/𝔖_n`.

* `GroupCohomologyTwo.permClass n i`: the class `w_i`; `GroupCohomologyTwo.permClass_eq_zero`:
  `w_i = 0` for `i ≥ n`, and `GroupCohomologyTwo.freeModelEquiv_permClass`: over
  `F(ℝ^∞, n)/𝔖_n` it is the class of the bundle `F(ℝ^∞, n) ×_{𝔖_n} ℝ^n`;
* `WreathTower.groupRes_permPair_permClass`: `w_i` restricts to zero on the subgroup
  `𝔖_{2^m} × 𝔖_{2^m}` of `𝔖_{2^{m+1}}` for `i ≥ 2^{m+1} - 1`;
* `WreathTower.symmetricRestriction m`: the restriction
  `H*(𝔖_{2^m}; 𝔽₂) → H*(E_m; 𝔽₂) = 𝔽₂[y_1, …, y_m]` to the elementary abelian group `E_m ≅ (ℤ/2)^m`
  that acts on `2^m` points by its regular representation;
* `WreathTower.symmetricRestriction_permClass`: **the class of degree `2^m - 2^i` restricts to the
  Dickson invariant**, and `WreathTower.symmetricRestriction_permClass_eq_zero`: the classes of the
  other degrees restrict to zero.

These statements are part of Lemma 3.12 of P. V. M. Blagojević, F. R. Cohen, M. C. Crabb, W. Lück,
G. M. Ziegler, *Equivariant cohomology of configuration spaces mod 2* (2021), arXiv:2004.12350.
-/

@[expose] public section

noncomputable section

open Module MulAction TauCeti Equiv
open TopComb.Height TopComb.Examples TopComb.InvariantTheory TopComb.InvariantTheory.ModTwo
open TopComb.Postnikov (pull pull_comp pull_id)

namespace TopComb

namespace GroupCohomologyTwo

/-! ### The classes of the symmetric groups -/

/-- **The Stiefel–Whitney class** `w_i ∈ Hⁱ(𝔖_n; 𝔽₂)` of the permutation representation of the
symmetric group on `ℝ^n`, `n ≥ 1`. -/
def permClass (n : ℕ) [NeZero n] (i : ℕ) : H (classifyingSpace (Perm (Fin n))) i :=
  repClass (permRep (Fin n)) i

variable (n : ℕ) [NeZero n]

@[simp] theorem permClass_zero : permClass n 0 = one _ := rfl

/-- The permutation representation fixes the vector `(1, …, 1)`, so `w_i = 0` for `i ≥ n`. -/
theorem permClass_eq_zero {i : ℕ} (hi : n ≤ i) : permClass n i = 0 := by
  refine repClass_eq_zero_of_linearIndependent _ (k := 0) (v := fun _ ↦ WithLp.toLp 2 1)
    (Fintype.linearIndependent_iff.2 fun c hc ↦ Fin.forall_fin_one.2 ?_) (fun _ _ ↦ rfl)
    (by simpa using hi)
  simpa using congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v 0) hc

/-- The projection `F(ℝ^∞, ι) → F(ℝ^∞, ι)/𝔖_ι` is the covering of the action of `𝔖_ι`. -/
theorem isQuotientCoveringMap_unorderedProj (ι : Type) [Finite ι] :
    IsQuotientCoveringMap (WreathTower.unorderedProj ι) (Perm ι) :=
  InfiniteConfiguration.isQuotientCoveringMap_quotientMk

/-- **The bundle over the configuration space.** Under the isomorphism
`H*(𝔖_n; 𝔽₂) ≅ H*(F(ℝ^∞, n)/𝔖_n; 𝔽₂)` the class `w_i` is the class of the bundle
`ξ_n = F(ℝ^∞, n) ×_{𝔖_n} ℝ^n`. -/
theorem freeModelEquiv_permClass (i : ℕ) :
    freeModelEquiv (isQuotientCoveringMap_unorderedProj (Fin n)) i (permClass n i) =
      RepresentationBundle.sw (permRep (Fin n)) (isQuotientCoveringMap_unorderedProj (Fin n)) i :=
  freeModelEquiv_repClass (permRep (Fin n)) (isQuotientCoveringMap_unorderedProj (Fin n)) i

end GroupCohomologyTwo

namespace WreathTower

open GroupCohomologyTwo ProjectionBundle

/-- **The classes of high degree vanish on `𝔖_{2^m} × 𝔖_{2^m}`.** This group fixes two linearly
independent vectors of `ℝ^{2^{m+1}}`, so `w_i` restricts to zero for `i ≥ 2^{m+1} - 1`. -/
theorem groupRes_permPair_permClass (m : ℕ) {i : ℕ} (hi : 2 ^ (m + 1) ≤ i + 1) :
    groupRes (permPair m) i (permClass (2 ^ (m + 1)) i) = 0 := by
  rw [permClass, groupRes_repClass]
  let v : Fin 2 → EuclideanSpace ℝ (Fin (2 ^ (m + 1))) := fun j ↦ WithLp.toLp 2 fun i ↦
    if ((blocks m).symm i).isLeft = decide (j = 0) then 1 else 0
  have h1 (j : Fin 2) (i : Fin (2 ^ m)) : v j (blocks m (.inl i)) = if j = 0 then 1 else 0 := by
    fin_cases j <;> simp [v]
  have h2 (j : Fin 2) (i : Fin (2 ^ m)) : v j (blocks m (.inr i)) = if j = 0 then 0 else 1 := by
    fin_cases j <;> simp [v]
  refine repClass_eq_zero_of_linearIndependent _ (k := 1) (v := v)
    (Fintype.linearIndependent_iff.2 fun c hc ↦ ?_) (fun g j ↦ ?_) (by simpa using hi)
  · have h3 (i) : c 0 * v 0 i + c 1 * v 1 i = 0 := by
      simpa [Fin.sum_univ_two] using congrArg (fun v : EuclideanSpace ℝ _ ↦ v i) hc
    have h4 := h3 (blocks m (.inl 0))
    have h5 := h3 (blocks m (.inr 0))
    simp only [h1, h2] at h4 h5
    exact Fin.forall_fin_two.2 ⟨by simpa using h4, by simpa using h5⟩
  · refine permRep_apply_eq_iff.2 fun i ↦ ?_
    obtain ⟨i | i, rfl⟩ := (blocks m).surjective i
    · rw [permPair_inl, h1, h1]
    · rw [permPair_inr, h2, h2]

/-! ### The restriction to the elementary abelian group -/

/-- **The restriction** `H*(𝔖_{2^m}; 𝔽₂) → H*(E_m; 𝔽₂) = 𝔽₂[y_1, …, y_m]` to the elementary abelian
group `E_m`, which acts on `2^m` points by its regular representation. -/
def symmetricRestriction (m : ℕ) :
    HRing (classifyingSpace (Perm (Fin (2 ^ m)))) →ₐ[F] MvPolynomial (Fin m) F :=
  (torusEquiv m).symm.toAlgHom.comp
    ((freeModelRingEquiv (isQuotientCoveringMap_elementaryProj m)).toAlgHom.comp
      (groupResRing (regularHom m)))

theorem torusEquiv_symmetricRestriction (m : ℕ)
    (z : HRing (classifyingSpace (Perm (Fin (2 ^ m))))) :
    torusEquiv m (symmetricRestriction m z) =
      freeModelRingEquiv (isQuotientCoveringMap_elementaryProj m) (groupResRing (regularHom m) z) :=
  (torusEquiv m).apply_symm_apply _

theorem symmetricRestriction_eq_zero_iff {m : ℕ}
    {z : HRing (classifyingSpace (Perm (Fin (2 ^ m))))} :
    symmetricRestriction m z = 0 ↔ groupResRing (regularHom m) z = 0 := by
  rw [← map_eq_zero_iff _ (torusEquiv m).injective, torusEquiv_symmetricRestriction,
    map_eq_zero_iff _ (AlgEquiv.injective _)]

/-- The isomorphism `(ℤ/2)^m → E_m`. -/
def signsHom : ∀ m, (Fin m → ℤˣ) →* ElementaryGroup m
  | 0 => 1
  | m + 1 => ((signsHom m).comp
      (MonoidHom.pi fun j ↦ Pi.evalMonoidHom (fun _ ↦ ℤˣ) j.castSucc)).prod
        (Pi.evalMonoidHom (fun _ ↦ ℤˣ) (Fin.last m))

theorem signsHom_injective (m : ℕ) : Function.Injective (signsHom m) := by
  induction m with
  | zero => exact Function.injective_of_subsingleton _
  | succ m ih =>
    intro e e' h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    refine funext fun j ↦ ?_
    induction j using Fin.lastCases with
    | last => exact h2
    | cast j => exact congrFun (ih h1) j

theorem signsHom_bijective (m : ℕ) : Function.Bijective (signsHom m) := by
  have : Fintype (ElementaryGroup m) := Fintype.ofFinite _
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨signsHom_injective m, ?_⟩
  rw [← Nat.card_eq_fintype_card (α := ElementaryGroup m), card_elementaryGroup]
  simp

/-- The homeomorphism from `(S^∞)^m` to the space `ElementarySpace m`. -/
def ofSpheres : ∀ m, C(Fin m → InfiniteSphere, ElementarySpace m)
  | 0 => .const _ PUnit.unit
  | m + 1 => ((ofSpheres m).comp ⟨fun s j ↦ s j.castSucc, by fun_prop⟩).prodMk
      (.eval (Fin.last m))

theorem ofSpheres_smul : ∀ (m : ℕ) (e : Fin m → ℤˣ) (s : Fin m → InfiniteSphere),
    ofSpheres m (fun j ↦ e j • s j) = signsHom m e • ofSpheres m s
  | 0, _, _ => rfl
  | m + 1, e, s => Prod.ext (ofSpheres_smul m (fun j ↦ e j.castSucc) fun j ↦ s j.castSucc) rfl

theorem elementaryProj_ofSpheres : ∀ (m : ℕ) (s : Fin m → InfiniteSphere),
    elementaryProj m (ofSpheres m s) = ofPi m fun j ↦ InfiniteSphere.projection (s j)
  | 0, _ => rfl
  | m + 1, s => Prod.ext (elementaryProj_ofSpheres m fun j ↦ s j.castSucc) rfl

variable (m : ℕ)

/-- The bijection `(ℤ/2)^m → Fin (2^m)`, `e ↦ e • 0`, for the regular action of `E_m`. -/
def signsEquiv : (Fin m → ℤˣ) ≃ Fin (2 ^ m) :=
  .ofBijective (fun e ↦ regularHom m (signsHom m e) 0)
    ((bijective_elementary_apply m 0).comp (signsHom_bijective m))

theorem signsEquiv_mul (e e' : Fin m → ℤˣ) :
    signsEquiv m (e * e') = regularHom m (signsHom m e) (signsEquiv m e') := by
  change regularHom m (signsHom m (e * e')) 0 = _
  rw [map_mul, map_mul]
  rfl

section Cover

variable {X : Type} [TopologicalSpace X] {m} (L : Fin m → LineCover X)

/-- The map from the fibre product of the double covers to the contractible free `E_m`-space. -/
def coverToSpace : C(ProductCover L, ElementarySpace m) :=
  (ofSpheres m).comp (.pi fun j ↦ (L j).toInfiniteSphere.comp (ProductCover.coord L j))

theorem coverToSpace_smul (e : Fin m → ℤˣ) (z : ProductCover L) :
    coverToSpace L (e • z) = signsHom m e • coverToSpace L z := by
  refine Eq.trans ?_ (ofSpheres_smul m e _)
  refine congrArg (ofSpheres m) (funext fun j ↦ ?_)
  change (L j).toInfiniteSphere (e j • z.1.2 j) = e j • (L j).toInfiniteSphere (z.1.2 j)
  rcases Int.units_eq_one_or (e j) with h | h
  · rw [h, one_smul, one_smul]
  · rw [h, LineCover.toInfiniteSphere_neg_one_smul]

theorem classifyingMapPi_base (z : ProductCover L) :
    ofPi m (classifyingMapPi L (ProductCover.base L z)) =
      elementaryProj m (coverToSpace L z) := by
  refine Eq.trans ?_ (elementaryProj_ofSpheres m _).symm
  refine congrArg (ofPi m) (funext fun j ↦ ?_)
  change (L j).classifyingMap z.1.1 = _
  rw [z.2 j, LineCover.classifyingMap_apply]
  rfl

/-- The group `(ℤ/2)^m` acts on the fibre product of `m` double covers by a covering space
action. -/
theorem isQuotientCoveringMap_base :
    IsQuotientCoveringMap (ProductCover.base L) (Fin m → ℤˣ) :=
  isQuotientCoveringMap_of_equivariant (isQuotientCoveringMap_elementaryProj m)
    (ProductCover.isOpenQuotientMap_base L).isQuotientMap
    (fun x y ↦ eq_comm.trans (ProductCover.base_eq_iff L y x))
    (signsHom m) (signsHom_injective m) (coverToSpace L) (coverToSpace_smul L)

/-- **The permutation representation and the regular representation.** The classes of the
permutation representation of `𝔖_{2^m}` pull back to the classes of the bundle of the regular
representation of `m` line bundles. -/
theorem pull_permClass_eq_sw_regularBundle (i : ℕ) :
    pull ((ofPi m).comp (classifyingMapPi L)) R i
        (freeModelEquiv (isQuotientCoveringMap_elementaryProj m) i
          (groupRes (regularHom m) i (permClass (2 ^ m) i))) =
      (regularBundle L).hasRank.sw i := by
  let ρ : (Fin m → ℤˣ) →* _ := (permRep (Fin m → ℤˣ)).comp (MulAction.toPermHom _ _)
  let T := (ProductCover.frame L).fiberFrame
  rw [permClass, groupRes_repClass, freeModelEquiv_repClass,
    ← RepresentationBundle.sw_eq_of_frame ρ (isQuotientCoveringMap_base L) (regularBundle L).hasRank
      (by rw [finrank_euclideanSpace, rank_regularBundle]; simp) T.op
      (fun p ↦ Function.LeftInverse.injective (g := T.coeff p) (T.coeff_op p))
      (fun p u ↦ (T.mem_fiber_iff p _).2 ⟨u, rfl⟩) (fun g p u ↦ T.op_smul g p u)]
  exact RepresentationBundle.pull_sw _ ρ _ _ (signsHom m) (coverToSpace L) (coverToSpace_smul L)
    (.piLpCongrLeft 2 ℝ ℝ (signsEquiv m))
    (fun e u ↦ piLpCongrLeft_permRep (signsEquiv m) (signsEquiv_mul m e) u) _
    (classifyingMapPi_base L) i

end Cover

theorem pullRing_ofPi_torusEquiv (p : MvPolynomial (Fin m) F) :
    pullRing (ofPi m) (torusEquiv m p) = MvPolynomial.aeval infiniteProjectiveClass p := by
  refine DFunLike.congr_fun (f := (cohomologyRingMap (K := F) (TopCat.ofHom (ofPi m))).comp
    (torusEquiv m).toAlgHom) (g := MvPolynomial.aeval infiniteProjectiveClass)
      (MvPolynomial.algHom_ext fun j ↦ ?_) p
  rw [MvPolynomial.aeval_X]
  change pullRing (ofPi m) (torusEquiv m (MvPolynomial.X j)) = _
  rw [torusEquiv_X, torusClass, ← pullRing_comp, show (toPi m).comp (ofPi m) = .id _ from
    ContinuousMap.ext (toPi_ofPi m), pullRing_id]

/-- A polynomial that has the same images as a class `z` of `𝔖_{2^m}` for all families of `m` line
bundles is the restriction of `z`. -/
theorem symmetricRestriction_eq_of_forall {z : HRing (classifyingSpace (Perm (Fin (2 ^ m))))}
    {p : MvPolynomial (Fin m) F}
    (h : ∀ k, pullRing ((ofPi m).comp (classifyingMapPi (canonicalLineCovers m k)))
        (freeModelRingEquiv (isQuotientCoveringMap_elementaryProj m)
          (groupResRing (regularHom m) z)) =
      MvPolynomial.aeval (fun j ↦ (canonicalLineCovers m k j).cl) p) :
    symmetricRestriction m z = p := by
  refine (torusEquiv m).injective ?_
  rw [torusEquiv_symmetricRestriction]
  have hinj : Function.Injective (pullRing (ofPi m)) :=
    Function.LeftInverse.injective (g := pullRing (toPi m)) fun x ↦ by
      rw [← pullRing_comp, show (ofPi m).comp (toPi m) = .id _ from
        ContinuousMap.ext (ofPi_toPi m), pullRing_id]
  refine hinj (eq_of_pullRing_canonicalLineCovers fun k ↦ ?_)
  rw [← pullRing_comp, h, pullRing_ofPi_torusEquiv, pullRing_classifyingMapPi_aeval]

/-- **The Dickson invariants are the restrictions of Stiefel–Whitney classes**: the restriction to
`E_m` sends the class of degree `2^m - 2^i` of the permutation representation of `𝔖_{2^m}` to the
Dickson invariant `d_{m,i}`. This is the formula for the classes `w_{m,i}` in Lemma 3.12 of
arXiv:2004.12350. -/
theorem symmetricRestriction_permClass {i : ℕ} (hi : i ≤ m) :
    symmetricRestriction m (cls (2 ^ m - 2 ^ i) (permClass (2 ^ m) (2 ^ m - 2 ^ i))) =
      dicksonInvariant (Fin m) (ZMod 2) i := by
  refine symmetricRestriction_eq_of_forall m fun k ↦ ?_
  rw [groupResRing_cls, freeModelRingEquiv_cls, pullRing_cls, pull_permClass_eq_sw_regularBundle,
    sw_regularBundle _ hi]

/-- The Stiefel–Whitney classes of the permutation representation of `𝔖_{2^m}` whose degree is not
of the form `2^m - 2^i` restrict to zero on `E_m`. -/
theorem symmetricRestriction_permClass_eq_zero {n : ℕ} (hn : ∀ i ≤ m, n ≠ 2 ^ m - 2 ^ i) :
    symmetricRestriction m (cls n (permClass (2 ^ m) n)) = 0 := by
  refine symmetricRestriction_eq_of_forall m fun k ↦ ?_
  rw [groupResRing_cls, freeModelRingEquiv_cls, pullRing_cls, pull_permClass_eq_sw_regularBundle,
    sw_regularBundle_eq_zero _ hn, map_zero, map_zero]

end WreathTower

end TopComb
