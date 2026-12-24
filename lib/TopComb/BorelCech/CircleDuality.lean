module

public import TopComb.BorelCech.CircleComponents
public import TopComb.BorelCech.CircleLocalization
public import TopComb.CechBorel.DualityTheorem
public import TopComb.GysinModules.Duality

/-!
# Equivariant cohomology of Poincaré duality pairs with a circle action

Bredon, *Introduction to Compact Transformation Groups*, Lemma VII.6.2 (p. 401) and Lemma VII.6.3
(p. 402), for the circle and coefficients in a field `k`.

* `BorelCech.circlePairing`: the equivariant cohomology of `X` and `(X, A)` with its products as a
  `GysinModules.GysinPairing` of degree `2`.
* `BorelCech.totallyNonhomologous_circle_pair`: Lemma VII.6.2: if `(X, A)` is a Poincaré duality
  pair and `X` is totally nonhomologous to zero, then so is `(X, A)`.
* `BorelCech.circleSum`: the class `∑ tⁱ φ(aᵢ)`.
* `BorelCech.exists_circle_class_vanishing_at_point`: Lemma VII.6.3.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory Topology MulAction TopComb.Cech TopComb.JoinStages TopComb.GysinModules
  Module Pointwise

namespace TopComb.BorelCech

/-- The class of `BG` passes through a product from the second factor, for classes of even
degree. -/
theorem cup_act {G : Type*} [Group G] {E X : Type} [TopologicalSpace E] [TopologicalSpace X]
    [MulAction G E] [MulAction G X] {k : Type} [Field k] {A : Set X} {d i j j' n n' : ℕ}
    (hd : Even d) (h : d + j = j') (h₁ : i + j' = n') (h₂ : i + j = n) (h₃ : d + n = n')
    (a : pointCohomology G E k d) (b : cohomologyOver G E X ∅ (Smith.fieldCoeff.{0, 0} k) i)
    (z : cohomologyOver G E X A (Smith.fieldCoeff.{0, 0} k) j) :
    cup (Smith.smulPairing k _) (subset_union_right (s := ∅)) h₁ b (act h a z) =
      act h₃ a (cup (Smith.smulPairing k _) (subset_union_right (s := ∅)) h₂ b z) := by
  have hm : ∀ a b c : ULift.{0} k, Smith.smulPairing k (Smith.fieldCoeff.{0, 0} k)
      (Smith.smulPairing k (Smith.fieldCoeff.{0, 0} k) a b) c =
        Smith.smulPairing k (Smith.fieldCoeff.{0, 0} k) a
          (Smith.smulPairing k (Smith.fieldCoeff.{0, 0} k) b c) :=
    fun a b c => mul_smul a.down b.down c
  rw [act_apply, act_apply]
  refine (cup_assoc (empty_subset (∅ ∪ ∅)) subset_union_right subset_union_right subset_union_right
    _ _ _ _ hm (rfl : i + d = i + d) (by omega) h h₁ b _ z).symm.trans (Eq.trans ?_
      (cup_assoc (empty_subset (∅ ∪ ∅)) subset_union_right subset_union_right subset_union_right
        _ _ _ _ hm (Nat.add_comm d i) (by omega) h₂ h₃ _ b z))
  rw [cup_comm (Smith.smulPairing k (Smith.fieldCoeff.{0, 0} k))
    (Smith.smulPairing k (Smith.fieldCoeff.{0, 0} k))
    (fun a b => ULift.down_injective (mul_comm b.down a.down)) (empty_subset (∅ ∪ ∅))
    (empty_subset (∅ ∪ ∅)) rfl (Nat.add_comm d i) b, (hd.mul_left i).neg_one_pow, one_smul]

section Pairing

variable {k : Type} [Field k] {X : Type} [TopologicalSpace X] [MulAction Circle X]
  [ContinuousSMul Circle X] [T2Space X] [ParacompactSpace X] {A : SubMulAction Circle X}

/-- **The equivariant cohomology of** `X` **and** `(X, A)` **with its products**: the two Gysin
sequences of degree `2` and the cup products. -/
def circlePairing (k : Type) [Field k] (hA : IsClosed (A : Set X)) :
    GysinPairing k 2 (fun n => cohomology Circle X ∅ (Smith.fieldCoeff.{0, 0} k) n)
    (fun n => cohomology Circle X (A : Set X) (Smith.fieldCoeff.{0, 0} k) n)
    (fun n => PairGroup k X ∅ n) (fun n => PairGroup k X (A : Set X) n) where
  tB _ _ h := act h (circleClass k)
  πB n := (fibreMap (G := Circle) (∅ : Set X) _ n).hom
  δB _ _ h := circleBoundary (A := (⊥ : SubMulAction Circle X)) isClosed_empty _ h
  gysinB := isGysinSequence_circle (A := (⊥ : SubMulAction Circle X)) isClosed_empty _
  tH _ _ h := act h (circleClass k)
  πH n := (fibreMap (G := Circle) (A : Set X) _ n).hom
  δH _ _ h := circleBoundary hA _ h
  gysinH := isGysinSequence_circle hA _
  mul h := cup (Smith.smulPairing k _) (subset_union_right (s := ∅)) h
  mulF h := pairCup h
  π_mul h b z := fibreMapOver_cup _ _ _ h b z
  t_mul h h₁ h₂ h₃ b z := act_cup _ _ h h₁ h₂ h₃ _ b z
  mul_t h h₁ h₂ h₃ b z := cup_act even_two h h₁ h₂ h₃ _ b z

variable {n : ℕ} (hP : IsPoincareDualityPair k X (A : Set X) n)

include hP in
theorem isDuality_circlePairing : (circlePairing k hP.isClosed).IsDuality n where
  subsingletonB := hP.subsingleton_absolute
  subsingletonH := hP.subsingleton
  finrank_top := hP.finrank_top
  exists_left hx := hP.exists_pairCup_ne_zero hx
  exists_right ha := hP.exists_pairCup_ne_zero' ha

variable (hT : TotallyNonhomologous Circle (∅ : Set X) (Smith.fieldCoeff.{0, 0} k))

include hP hT

/-- **Lemma VII.6.2 for the circle** (Bredon, *Introduction to Compact Transformation Groups*,
p. 401): if `(X, A)` is a Poincaré duality pair over the field `k`, `A` is invariant and `X` is
totally nonhomologous to zero in the Borel construction, then `(X, A)` is totally nonhomologous to
zero. -/
theorem totallyNonhomologous_circle_pair :
    TotallyNonhomologous Circle (A : Set X) (Smith.fieldCoeff.{0, 0} k) :=
  GysinPairing.surjective_of_isDuality (isDuality_circlePairing hP) hT le_rfl

omit [ContinuousSMul Circle X] [T2Space X] [ParacompactSpace X] hP hT in
/-- **At a fixed point every equivariant class comes from** `BG`. -/
theorem exists_fromPoint_restrictOver {S : SubMulAction Circle X} {x : X} (hS : (S : Set X) = {x})
    {j : ℕ} (b : cohomology Circle X ∅ (Smith.fieldCoeff.{0, 0} k) j) :
    ∃ w : classifyingCohomology Circle k j, (restrictOver (MilnorJoin Circle) S _ j).hom
      (b - (fromPoint Circle (MilnorJoin Circle) k X j).hom w) = 0 := by
  have hx : ∀ y : S, (y : X) = x := fun y => (hS ▸ y.2 : (y : X) ∈ ({x} : Set X))
  have hxS : x ∈ S := (hS ▸ mem_singleton x : x ∈ (S : Set X))
  have hfix : ∀ g : Circle, x = g • x := fun g => (hx ⟨_, S.smul_mem g hxS⟩).symm
  refine ⟨(mapOver (MonoidHom.id Circle) (.id _) (.const PUnit.{1} x) (fun _ _ => rfl)
    (fun g _ => hfix g) (empty_subset _) _ j).hom b, ?_⟩
  rw [map_sub, sub_eq_zero]
  refine Eq.trans ?_ (mapOver_mapOver (χ := MonoidHom.id Circle) (k := .id _)
    (l := .const S PUnit.unit) _ _ _ _ (empty_subset (_ ⁻¹' ∅)) _ rfl rfl rfl (fun _ _ => rfl)
    (fun _ _ => rfl) (empty_subset _) _).symm
  exact (mapOver_mapOver (χ := MonoidHom.id Circle) (k := .id _)
    (l := ⟨Subtype.val, continuous_subtype_val⟩) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun g _ => hfix g) (empty_subset (_ ⁻¹' ∅)) (empty_subset _) rfl rfl
    (ContinuousMap.ext fun y => (hx y).symm : (ContinuousMap.const PUnit.{1} x).comp
      (.const S PUnit.unit) = ⟨Subtype.val, continuous_subtype_val⟩) (fun _ _ => rfl)
    (fun _ _ => rfl) (empty_subset _)
    b).symm

/-- **Products with classes that vanish at a fixed point**: for a class `y` of `Ȟ_G^e(X, A; k)`,
`e < n`, with `i^*(y) ≠ 0` and a fixed point `x` there is a class `α` of `Ȟ_G^{n−e}(X, {x}; k)` with
`i^*(α) ≠ 0` and `i^*(α y) ≠ 0`. -/
theorem exists_circle_class_of_fibreMap_ne_zero (x : fixedPoints Circle X) {e : ℕ} (he : e < n)
    (y : cohomology Circle X (A : Set X) (Smith.fieldCoeff.{0, 0} k) e)
    (hy : (fibreMap (G := Circle) (A : Set X) _ e).hom y ≠ 0) :
    ∃ (j : ℕ) (_ : 0 < j) (h : j + e = n)
      (α : cohomology Circle X ({x.1} : Set X) (Smith.fieldCoeff.{0, 0} k) j),
      (fibreMap (G := Circle) ({x.1} : Set X) _ j).hom α ≠ 0 ∧
      (fibreMap (G := Circle) (A : Set X) _ n).hom
        (cup (Smith.smulPairing k _) (subset_union_right (s := {x.1})) h α y) ≠ 0 := by
  obtain ⟨j, h, b, hb⟩ := GysinPairing.exists_mul_ne_zero (isDuality_circlePairing hP) hT hy
  have hj : 0 < j := by omega
  let S : SubMulAction Circle X := ⟨{x.1}, fun g y hy => by
    obtain rfl : y = x.1 := hy
    exact x.2 g⟩
  obtain ⟨w, hw⟩ := exists_fromPoint_restrictOver (S := S) (x := x.1) rfl b
  obtain ⟨α, hα⟩ := (exact_over₁ (E := MilnorJoin Circle) (A := S)
    (isClosed_singleton (x := x.1)) _ j _).1 hw
  -- the class of `BG` restricts to zero on the fibre
  have h₀ : (fibreMap (G := Circle) (∅ : Set X) _ j).hom
      ((fromPoint Circle (MilnorJoin Circle) k X j).hom w) = 0 := by
    refine (fibreMapOver_naturality _ _ _ _ w).trans ?_
    obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
    have := ModuleCat.subsingleton_of_isZero
      (isZero_cohomology_point.{0, 0} (Smith.fieldCoeff.{0, 0} k) m)
    exact (congrArg _ (Subsingleton.elim _ 0)).trans (map_zero _)
  have h₁ : (fibreMap (G := Circle) (∅ : Set X) _ j).hom
      ((mapOfSubsetOver (MilnorJoin Circle) (empty_subset (S : Set X)) _ j).hom α) =
        (fibreMap (G := Circle) (∅ : Set X) _ j).hom b := by
    rw [hα, map_sub, h₀, sub_zero]
  have h₂ : cup (Smith.smulPairing k _) (subset_union_right (s := {x.1})) h α y =
      cup (Smith.smulPairing k _) (subset_union_right (s := ∅)) h
        ((mapOfSubsetOver (MilnorJoin Circle) (empty_subset (S : Set X)) _ j).hom α) y := by
    have e := mapOver_cup (φ := MonoidHom.id Circle) (i := .id (MilnorJoin Circle))
      (f := .id X) (C := (A : Set X)) (fun _ _ => rfl) (fun _ _ => rfl)
      (Smith.smulPairing k (Smith.fieldCoeff.{0, 0} k)) (subset_union_right (s := ∅))
      (subset_union_right (s := {x.1})) (empty_subset _) subset_rfl subset_rfl h α y
    refine (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (mapOver_id _ _)) _).symm.trans
      (e.trans ?_)
    exact congrArg _ (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (mapOver_id _ _)) y)
  have h₃ : (circlePairing k hP.isClosed).πB j ((mapOfSubsetOver (MilnorJoin Circle)
      (empty_subset (S : Set X)) _ j).hom α) = (circlePairing k hP.isClosed).πB j b := h₁
  refine ⟨j, hj, h, α, fun h0 => hb ?_, fun h0 => hb ?_⟩
  · have e : (circlePairing k hP.isClosed).πB j b = 0 := by
      refine h₁.symm.trans ((fibreMapOver_naturality _ _ _ _ α).trans ?_)
      exact (congrArg _ h0).trans (map_zero _)
    rw [(circlePairing k hP.isClosed).π_mul, e, map_zero, LinearMap.zero_apply]
  · rw [(circlePairing k hP.isClosed).π_mul, ← h₃, ← (circlePairing k hP.isClosed).π_mul]
    exact (congrArg _ h₂.symm).trans h0

omit hP hT in
/-- **The class** `∑ᵢ tⁱ φ(aᵢ)` of degree `e`, for classes `aᵢ ∈ Ȟ^{e−2i}(X, A; k)`, `2 i ≤ e`
(Bredon, *Introduction to Compact Transformation Groups*, p. 402). -/
def circleSum (φ : ∀ i, PairGroup k X (A : Set X) i →ₗ[k]
      cohomology Circle X (A : Set X) (Smith.fieldCoeff.{0, 0} k) i) (e : ℕ)
    (a : ∀ i, PairGroup k X (A : Set X) (e - 2 * i)) :
    cohomology Circle X (A : Set X) (Smith.fieldCoeff.{0, 0} k) e :=
  ∑ i : Fin (e / 2 + 1), act (by have := i.2; omega : 2 * (i : ℕ) + (e - 2 * i) = e)
    (circlePow k i) (φ _ (a i))

variable (φ : ∀ i, PairGroup k X (A : Set X) i →ₗ[k]
    cohomology Circle X (A : Set X) (Smith.fieldCoeff.{0, 0} k) i)
  (hφ : ∀ i a, (fibreMap (G := Circle) (A : Set X) _ i).hom (φ i a) = a)

omit hT in
include hφ in
/-- The restriction of `∑ᵢ tⁱ φ(aᵢ)` to the fibre is `a₀`. -/
theorem fibreMap_circleSum (e : ℕ) (a : ∀ i, PairGroup k X (A : Set X) (e - 2 * i)) :
    (fibreMap (G := Circle) (A : Set X) _ e).hom (circleSum φ e a) = a 0 := by
  have S := isGysinSequence_circle hP.isClosed (Smith.fieldCoeff.{0, 0} k)
  rw [circleSum, map_sum, Fin.sum_univ_succ, Finset.sum_eq_zero, add_zero]
  · exact (congrArg _ (one_act _)).trans (hφ _ _)
  · intro i _
    have := i.2
    refine (congrArg _ (act_eulerPow (isThomGroup_circle k) _ _)).trans (S.π_tPow ?_ _)
    simp only [Fin.val_succ]
    omega

include hφ in
/-- **Lemma VII.6.3 for the circle** (Bredon, *Introduction to Compact Transformation Groups*,
p. 402). Let `(X, A)` be a Poincaré duality pair over `k` of formal dimension `n`, `A` invariant,
such that `X` is totally nonhomologous to zero in the Borel construction, and let `x` be a fixed
point. Let `φ` be a cohomology extension of the fibre for `(X, A)` and let `∑ tⁱ φ(aᵢ)` be a
homogeneous class with `a₀ ≠ 0` and `deg a₀ < n`. Then there is a class `α ∈ Ȟ_G^*(X, {x}; k)` of
positive degree with `0 ≠ i^*(α) ∈ Ȟ^*(X, {x}; k)` such that `α ∑ tⁱ φ(aᵢ)` is not zero. -/
theorem exists_circle_class_vanishing_at_point (x : fixedPoints Circle X) {e : ℕ} (he : e < n)
    (a : ∀ i, PairGroup k X (A : Set X) (e - 2 * i)) (ha : a 0 ≠ 0) :
    ∃ (j : ℕ) (_ : 0 < j) (h : j + e = n)
      (α : cohomology Circle X ({x.1} : Set X) (Smith.fieldCoeff.{0, 0} k) j),
      (fibreMap (G := Circle) ({x.1} : Set X) _ j).hom α ≠ 0 ∧
      cup (Smith.smulPairing k _) (subset_union_right (s := {x.1})) h α (circleSum φ e a) ≠ 0 := by
  obtain ⟨j, hj, h, α, h₁, h₂⟩ := exists_circle_class_of_fibreMap_ne_zero hP hT x he
    (circleSum φ e a) (by rwa [fibreMap_circleSum hP φ hφ])
  exact ⟨j, hj, h, α, h₁, fun h0 => h₂ (by rw [h0, map_zero])⟩

end Pairing

end TopComb.BorelCech
