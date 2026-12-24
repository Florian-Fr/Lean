module

public import TopComb.BorelCech.CircleExamples.OddClasses

/-!
# Restriction to an embedded subspace, products and power maps

* `BorelCech.TrivialSpace X`: the space `X` with the trivial action of the circle.
* `BorelCech.TrivialSpace.exists_eq_three`, `BorelCech.TrivialSpace.oneTensor_add_tMul_inj`: the
  classes of degree `3` for the trivial action are the sums `1 ⊗ v + t ⊗ u` with unique `u`, `v`.
* `BorelCech.surjective_pull_of_free`: let `X` be a compact Hausdorff space with an action of the
  circle that is free outside the image of an equivariant embedding `j : Y → X`. If
  `Ȟⁱ⁺²⁺²ᵏ(X; R) = 0` for all `k` and the product with `t` is injective on `Ȟ^*_G(Y; R)` in the
  degrees `≥ i`, then `j^* : Ȟⁱ_G(X; R) → Ȟⁱ_G(Y; R)` is onto.
* `BorelCech.exists_toFibre_ringCup`: products of classes that extend to equivariant classes extend.
* `BorelCech.powPull`: the map `f^* : Ȟⁿ_G(Y; ℤ) → Ȟⁿ_G(X; ℤ)` of a map `f` with
  `f(z x) = zᵐ f(x)`; it satisfies `f^*(t y) = κ_m t f^*(y)` with `|κ_m| = m`
  (`BorelCech.natAbs_powCoeff`).
-/

@[expose] public section

noncomputable section

open Set CategoryTheory Topology MulAction TopComb.Cech TopComb.JoinStages TopComb.GysinModules

universe v

namespace TopComb.BorelCech

/-- **The space `X` with the trivial action** of the circle. -/
def TrivialSpace (X : Type) : Type := X

namespace TrivialSpace

variable {X : Type} [TopologicalSpace X]

instance : TopologicalSpace (TrivialSpace X) := inferInstanceAs (TopologicalSpace X)

instance [T2Space X] : T2Space (TrivialSpace X) := inferInstanceAs (T2Space X)

instance [CompactSpace X] : CompactSpace (TrivialSpace X) := inferInstanceAs (CompactSpace X)

instance [ParacompactSpace X] : ParacompactSpace (TrivialSpace X) :=
  inferInstanceAs (ParacompactSpace X)

instance : MulAction Circle (TrivialSpace X) where
  smul _ x := x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

omit [TopologicalSpace X] in
theorem smul_eq (g : Circle) (x : TrivialSpace X) : g • x = x := rfl

instance : ContinuousSMul Circle (TrivialSpace X) := ⟨continuous_snd⟩

variable {R : Type v} [CommRing R]

/-- **The class** `1 ⊗ x ∈ Ȟⁿ_G(X; R)` of `x ∈ Ȟⁿ(X; R)` for the trivial action. -/
def oneTensor (n : ℕ) : Cech.CohomologyGroup R X n →ₗ[R] CircleGroup R (TrivialSpace X) n :=
  ofFibre (X := TrivialSpace X) TrivialSpace.smul_eq n

/-- **The restriction to the fibre** for the trivial action. -/
def fibre (n : ℕ) : CircleGroup R (TrivialSpace X) n →ₗ[R] Cech.CohomologyGroup R X n :=
  toFibre (X := TrivialSpace X) n

theorem fibre_oneTensor (n : ℕ) (x : Cech.CohomologyGroup R X n) : fibre n (oneTensor n x) = x :=
  toFibre_ofFibre (X := TrivialSpace X) _ n x

variable {Y : Type} [TopologicalSpace Y]

/-- A map as an equivariant map for the trivial actions. -/
def map (f : C(X, Y)) : C(TrivialSpace X, TrivialSpace Y) := f

theorem map_smul (f : C(X, Y)) (g : Circle) (x : TrivialSpace X) : map f (g • x) = g • map f x :=
  rfl

theorem pull_oneTensor (f : C(X, Y)) (n : ℕ) (y : Cech.CohomologyGroup R Y n) :
    pull (map f) (map_smul f) n (oneTensor n y) = oneTensor n (Cech.groupMap f.continuous n y) :=
  pull_ofFibre (map f) (map_smul f) TrivialSpace.smul_eq TrivialSpace.smul_eq n y

section Decomposition

variable [T2Space X] [ParacompactSpace X]

theorem fibre_tMul {i n : ℕ} (h : 2 + i = n) (y : CircleGroup R (TrivialSpace X) i) :
    fibre n (tMul h y) = 0 :=
  toFibre_tMul h y

theorem injective_tMul {i n : ℕ} (h : 2 + i = n) :
    Function.Injective (tMul (R := R) (X := TrivialSpace X) h) :=
  injective_tMul_of_trivial TrivialSpace.smul_eq h

/-- **The classes of degree** `3` for the trivial action are the sums `1 ⊗ v + t ⊗ u`. -/
theorem exists_eq_three (y : CircleGroup R (TrivialSpace X) 3) : ∃ u : Cech.CohomologyGroup R X 1,
    y = oneTensor 3 (fibre 3 y) + tMul rfl (oneTensor 1 u) :=
  BorelCech.exists_eq_three TrivialSpace.smul_eq y

/-- The classes `u` and `v` in `1 ⊗ v + t ⊗ u` are unique. -/
theorem oneTensor_add_tMul_inj {i n : ℕ} (h : 2 + i = n) {v v' : Cech.CohomologyGroup R X n}
    {u u' : Cech.CohomologyGroup R X i} (e : oneTensor n v + tMul h (oneTensor i u) =
      oneTensor n v' + tMul h (oneTensor i u')) : v = v' ∧ u = u' := by
  have hv : v = v' := by
    have := congrArg (fibre n) e
    rwa [map_add, map_add, fibre_oneTensor, fibre_oneTensor, fibre_tMul, fibre_tMul, add_zero,
      add_zero] at this
  subst hv
  have := congrArg (fibre i) (injective_tMul h (add_left_cancel e))
  rw [fibre_oneTensor, fibre_oneTensor] at this
  exact ⟨rfl, this⟩

/-- If `1 ⊗ v + t ⊗ u = t ⊗ u'`, then `u = u'`. -/
theorem eq_of_oneTensor_add_eq_tMul {i n : ℕ} (h : 2 + i = n) {v : Cech.CohomologyGroup R X n}
    {u u' : Cech.CohomologyGroup R X i}
    (e : oneTensor n v + tMul h (oneTensor i u) = tMul h (oneTensor i u')) : u = u' := by
  refine (oneTensor_add_tMul_inj h (v' := 0) (u' := u') (e.trans ?_)).2
  rw [map_zero, zero_add]

theorem injective_tMul_oneTensor {i n : ℕ} (h : 2 + i = n) :
    Function.Injective fun u : Cech.CohomologyGroup R X i => tMul h (oneTensor i u) :=
  (injective_tMul h).comp (Function.LeftInverse.injective (fibre_oneTensor i))

end Decomposition

end TrivialSpace

section Embedding

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [MulAction Circle X]
  [MulAction Circle Y] [ContinuousSMul Circle X] [T2Space X] [CompactSpace X]
  [CompactSpace Y] {R : Type v} [CommRing R]

/-- **Extension of classes from an embedded subspace**: let the circle act freely outside the image
of the equivariant embedding `j : Y → X`, let `Ȟⁱ⁺²⁺²ᵏ(X; R) = 0` for all `k`, and let the product
with `t` be injective on `Ȟⁿ_G(Y; R)` for `n ≥ i`, `n ≡ i (2)`. Then
`j^* : Ȟⁱ_G(X; R) → Ȟⁱ_G(Y; R)` is onto. -/
theorem surjective_pull_of_free (j : C(Y, X)) (hj : ∀ (g : Circle) y, j (g • y) = g • j y)
    (hinj : Function.Injective j)
    (hfree : ∀ (g : Circle) (x : X), x ∉ range j → g • x = x → g = 1) {i : ℕ}
    (hX : ∀ k, Subsingleton (Cech.CohomologyGroup R X (i + 2 + 2 * k)))
    (ht : ∀ k n (h : 2 + (2 * k + i) = n), Function.Injective (tMul (R := R) (X := Y) h)) :
    Function.Surjective (pull (R := R) j hj i) := by
  let A : SubMulAction Circle X :=
    { carrier := range j
      smul_mem' := by
        rintro g _ ⟨y, rfl⟩
        exact ⟨g • y, hj g y⟩ }
  have hA : IsClosed (A : Set X) := (isCompact_range j.continuous).isClosed
  let e : Y ≃ₜ A := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofInjective j hinj)
    (j.continuous.subtype_mk _)
  have he : ∀ (g : Circle) y, e (g • y) = g • e y := fun g y => Subtype.ext (hj g y)
  have hb := bijective_pull_homeomorph (R := R) e he
  have hY : ∀ k, Function.Injective (circleTPow (∅ : Set Y) (Smith.fieldCoeff.{v, 0} R) i
      (2 * k + i)) := by
    intro k
    induction k with
    | zero =>
      have : ∀ m, i = m →
          Function.Injective (circleTPow (∅ : Set Y) (Smith.fieldCoeff.{v, 0} R) i m) := by
        rintro _ rfl x y h
        rwa [circleTPow, tPow_self _ two_pos, tPow_self _ two_pos] at h
      exact this _ (by omega)
    | succ k ih =>
      have h' : 2 + (2 * k + i) = 2 * (k + 1) + i := by omega
      intro x y h
      rw [circleTPow, ← t_tPow _ two_pos h' (by omega), ← t_tPow _ two_pos h' (by omega)] at h
      exact ih (ht k _ h' h)
  have hA' : ∀ k, Function.Injective (circleTPow (∅ : Set A) (Smith.fieldCoeff.{v, 0} R) i
      (2 * k + i)) := by
    intro k x y h
    refine (hb i).1 (hY k ?_)
    have key := map_circleTPow (R := R) (A := (∅ : Set A)) (B := (∅ : Set Y))
      (M := Smith.fieldCoeff.{v, 0} R) (fun n => pull (R := R) (e : C(Y, A)) he n)
      (fun _ _ h z => pull_tMul _ _ h z) i (2 * k + i)
    rw [← key, ← key, h]
  have hs := surjective_restrict_of_free (M := Smith.fieldCoeff.{v, 0} R) hA hfree hX hA'
  intro y
  obtain ⟨a, rfl⟩ := (hb i).2 y
  obtain ⟨x, rfl⟩ := hs a
  exact ⟨x, (pull_pull (e : C(Y, A)) he ⟨Subtype.val, continuous_subtype_val⟩ (fun _ _ => rfl) j hj
    (fun _ => rfl) i x).symm⟩

end Embedding

section Products

variable {X : Type} [TopologicalSpace X] [MulAction Circle X] {R : Type v} [CommRing R]

/-- **Products of classes that extend** to equivariant classes extend. -/
theorem exists_toFibre_ringCup {p q n : ℕ} (h : p + q = n) (a : CircleGroup R X p)
    (b : CircleGroup R X q) : ∃ c : CircleGroup R X n,
      toFibre n c = Cech.ringCup h (toFibre p a) (toFibre q b) := by
  refine ⟨cup (Smith.smulPairing R _) (empty_subset (∅ ∪ ∅)) h a b, ?_⟩
  have h₁ := fibreRestriction_of (cup (Smith.smulPairing R _) (empty_subset (∅ ∪ ∅)) h a b)
  rw [groupEquiv_cup, ← of_mul_of_eq h, map_mul, fibreRestriction_of, fibreRestriction_of,
    of_mul_of_eq h] at h₁
  exact (DirectSum.of_injective n h₁).symm

end Products

section Powers

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [MulAction Circle X] [MulAction Circle Y] [MulAction Circle Z]

/-- **The map** `f^* : Ȟⁿ_G(Y; ℤ) → Ȟⁿ_G(X; ℤ)` of a map `f : X → Y` with `f(z x) = zᵐ f(x)`. -/
def powPull (m : ℕ) (f : C(X, Y)) (hf : ∀ (g : Circle) x, f (g • x) = g ^ m • f x) (n : ℕ) :
    CircleGroup ℤ Y n →ₗ[ℤ] CircleGroup ℤ X n :=
  (map (circlePowHom m) f hf (empty_subset (f ⁻¹' ∅)) (Smith.fieldCoeff.{0, 0} ℤ) n).hom

variable {m : ℕ} (f : C(X, Y)) (hf : ∀ (g : Circle) x, f (g • x) = g ^ m • f x)

theorem toFibre_powPull (n : ℕ) (y : CircleGroup ℤ Y n) :
    toFibre n (powPull m f hf n y) = Cech.groupMap f.continuous n (toFibre n y) := by
  have hf' : ∀ g x, f (g • x) = circlePowHom m g • f x := hf
  have h := fibreRestriction_equivariantRingMap ℤ (circlePowHom m) f hf'
    (DirectSum.of (Cech.CohomologyGroup ℤ _) n (groupEquiv Circle Y ℤ n y))
  rw [equivariantRingMap_of, fibreRestriction_of, fibreRestriction_of,
    Cech.cohomologyRingMap_of] at h
  exact DirectSum.of_injective n h

/-- `f^*(t y) = κ_m t f^*(y)`. -/
theorem powPull_tMul {i n : ℕ} (h : 2 + i = n) (y : CircleGroup ℤ Y i) :
    powPull m f hf n (tMul h y) = powCoeff m • tMul h (powPull m f hf i y) := by
  have hf' : ∀ g x, f (g • x) = circlePowHom m g • f x := hf
  have h₁ := congrArg (equivariantRingMap ℤ (circlePowHom m) f hf') (circleElement_mul_of h y)
  rw [map_mul, powMap_circleElement, equivariantRingMap_of, equivariantRingMap_of, mul_assoc,
    circleElement_mul_of h, eq_intCast, ← zsmul_eq_mul] at h₁
  refine (groupEquiv Circle X ℤ n).injective (DirectSum.of_injective n (h₁.symm.trans ?_))
  refine (map_zsmul (DirectSum.of (Cech.CohomologyGroup ℤ _) n) (powCoeff m) _).symm.trans ?_
  exact congrArg (DirectSum.of (Cech.CohomologyGroup ℤ _) n)
    (map_zsmul (groupEquiv Circle X ℤ n) (powCoeff m) _).symm

theorem powPull_ofFibre (hX : ∀ (g : Circle) (x : X), g • x = x)
    (hY : ∀ (g : Circle) (y : Y), g • y = y) (n : ℕ) (y : Cech.CohomologyGroup ℤ Y n) :
    powPull m f hf n (ofFibre hY n y) = ofFibre hX n (Cech.groupMap f.continuous n y) :=
  cohomologyMap_apply_eq_apply _ _ _ _ (fun z => Quotient.inductionOn z fun _ => rfl) _ _ _ _ y

/-- Composition of `f` with an equivariant map from the left. -/
theorem pull_powPull (e : C(Z, X)) (he : ∀ (g : Circle) z, e (g • z) = g • e z) (l : C(Z, Y))
    (hl : ∀ (g : Circle) z, l (g • z) = g ^ m • l z) (hel : ∀ z, f (e z) = l z) (n : ℕ)
    (y : CircleGroup ℤ Y n) : pull e he n (powPull m f hf n y) = powPull m l hl n y :=
  mapOver_mapOver _ _ _ _ _ _ (MonoidHom.ext fun _ => rfl) (ContinuousMap.ext fun _ => rfl)
    (ContinuousMap.ext hel) _ _ _ y

/-- Composition of `f` with an equivariant map from the right. -/
theorem powPull_pull (e : C(Y, Z)) (he : ∀ (g : Circle) y, e (g • y) = g • e y) (l : C(X, Z))
    (hl : ∀ (g : Circle) x, l (g • x) = g ^ m • l x) (hel : ∀ x, e (f x) = l x) (n : ℕ)
    (z : CircleGroup ℤ Z n) : powPull m f hf n (pull e he n z) = powPull m l hl n z :=
  mapOver_mapOver _ _ _ _ _ _ (MonoidHom.ext fun _ => rfl) (ContinuousMap.ext fun _ => rfl)
    (ContinuousMap.ext hel) _ _ _ z

/-- The identity of a space with trivial action is equivariant along every power map. -/
theorem powPull_oneTensor (m : ℕ) {F : Type} [TopologicalSpace F] (n : ℕ)
    (y : Cech.CohomologyGroup ℤ F n) :
    powPull m (.id (TrivialSpace F)) (fun _ _ => rfl) n (TrivialSpace.oneTensor n y) =
      TrivialSpace.oneTensor n y :=
  (powPull_ofFibre (.id (TrivialSpace F)) (fun _ _ => rfl) TrivialSpace.smul_eq
    TrivialSpace.smul_eq n y).trans
      (congrArg (TrivialSpace.oneTensor n) (Cech.groupMap_id continuous_id y))

theorem powCoeff_one : powCoeff 1 = 1 := by
  have h := pointMap_circleElement 1
  have h₁ : pointMap (circlePowHom 1) (circleElement ℤ PUnit) = circleElement ℤ PUnit :=
    (equivariantRingMap_comp ℤ (φ := circlePowHom 1) (ψ := ContinuousMonoidHom.id Circle)
      (χ := ContinuousMonoidHom.id Circle) (const_equivariant _) (const_equivariant _)
      (const_equivariant _) (fun g => pow_one g) (fun _ => rfl) _).trans rfl
  rw [h₁, ← circleRingEquiv_C_mul_X, circleElement_point] at h
  have h₂ := congrArg (fun P : Polynomial ℤ => P.coeff 1) ((circleRingEquiv ℤ).injective h)
  simpa using h₂.symm

/-- **The number** `κ_m` with `φ_m^*(t) = κ_m t` for the power map `φ_m(z) = zᵐ` is `m` or `−m`. -/
theorem natAbs_powCoeff (m : ℕ) : (powCoeff m).natAbs = m := by
  induction m using Nat.recOnMul with
  | zero =>
    have h := pointMap_circleElement 0
    rw [pointMap_one_circleElement _ (fun g => pow_zero g), ← circleRingEquiv_C_mul_X,
      ← map_zero (circleRingEquiv ℤ)] at h
    have h₂ := congrArg (fun P : Polynomial ℤ => P.coeff 1) ((circleRingEquiv ℤ).injective h)
    simpa using h₂.symm
  | one => rw [powCoeff_one, Int.natAbs_one]
  | prime p hp =>
    have : Fact p.Prime := ⟨hp⟩
    exact natAbs_powCoeff_prime p
  | mul a b ha hb => rw [powCoeff_mul, Int.natAbs_mul, ha, hb]

end Powers

end TopComb.BorelCech
