module

public import TopComb.CliffordClasses.FibreClasses
public import TopComb.CliffordClasses.Symbols
public import TopComb.ChernCharacter.Character

/-!
# The class `A` of a Clifford bundle

Let `H` be a Clifford bundle for a real bundle `ν` of rank `2m > 0` over a compact connected space
`B`, `W = S(ν ⊕ ℝ)` with the projection `π`, and `σ_H ∈ K(W)` the class of `H`. The coefficients are
a field `K` of characteristic zero. A power series `A` over the even cohomology of `B` is the
*normalized class* of `H` if it has the constant coefficient `1` and

`ch(σ_H) = u t^m π^*(A)`

for a fibre class `u ∈ H^{2m}(W; K)`. The coefficient of `t^k` of `A` is a class in `H^{2k}(B; K)`,
and `u` is the part of `ch(σ_H)` of degree `2m`. No orientation of `ν` is needed.

* `CliffordBundle.IsClass`: the normalized classes; `IsClass.unique`, `IsClass.pullback`,
  `IsClass.homogeneous`;
* `CliffordBundle.Nondeg`, `Nondeg.exists_isClass`: the class exists if the part of `ch(σ_H)` of
  degree `2m` is nonzero on every fibre.
-/

@[expose] public section

noncomputable section

open Topology Module CategoryTheory PowerSeries

namespace TopComb

open KTheory ProjectionBundle

/-! ### Homogeneous parts -/

section Parts

variable {K : Type} [CommRing K] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- The part of degree `2k` of an element of the even cohomology. -/
def evenComp (k : ℕ) (a : EvenCohomology K (TopCat.of X)) : EvenCohomology K (TopCat.of X) :=
  evenClass (even_two_mul k) (a.val (2 * k))

theorem evenPull_evenComp (f : C(X, Y)) (k : ℕ) (a : EvenCohomology K (TopCat.of Y)) :
    evenPull f (evenComp k a) = evenComp k (evenPull f a) := by
  rw [evenPull, evenComp, evenMap_evenClass, evenComp, val_evenMap, cohomologyRingMap_apply]

theorem val_evenComp_self (k : ℕ) (a : EvenCohomology K (TopCat.of X)) :
    (evenComp k a).val (2 * k) = a.val (2 * k) := cohomologyOf_apply_same _ _

theorem val_evenComp_of_ne {j k : ℕ} (h : j ≠ k) (a : EvenCohomology K (TopCat.of X)) :
    (evenComp k a).val (2 * j) = 0 :=
  cohomologyOf_apply_of_ne (fun h' ↦ h (Nat.eq_of_mul_eq_mul_left two_pos h')) _

theorem evenComp_evenClass (k : ℕ) (a : CohomologyGroup K (TopCat.of X) (2 * k)) :
    evenComp k (evenClass (even_two_mul k) a) = evenClass (even_two_mul k) a := by
  rw [evenComp, val_evenClass, cohomologyOf_apply_same]

theorem evenComp_evenClass_of_ne {j k : ℕ} (h : j ≠ k)
    (a : CohomologyGroup K (TopCat.of X) (2 * k)) :
    evenComp j (evenClass (even_two_mul k) a) = 0 := by
  rw [evenComp, val_evenClass,
    cohomologyOf_apply_of_ne fun h' ↦ h (Nat.eq_of_mul_eq_mul_left two_pos h'), map_zero]

/-- An element whose parts of degree different from `2k` vanish is homogeneous. -/
theorem eq_evenComp {k : ℕ} {a : EvenCohomology K (TopCat.of X)}
    (h : ∀ j ≠ k, evenComp j a = 0) : evenComp k a = a := EvenCohomology.ext fun j ↦ by
  by_cases hj : j = k
  · subst hj
    exact val_evenComp_self _ _
  · rw [val_evenComp_of_ne hj, ← val_evenComp_self j, h j hj]
    rfl

/-- An element whose parts vanish is zero. -/
theorem eq_zero_of_evenComp {a : EvenCohomology K (TopCat.of X)} (h : ∀ j, evenComp j a = 0) :
    a = 0 := EvenCohomology.ext fun j ↦ by rw [← val_evenComp_self j, h j]

/-- The parts of the product with a homogeneous element. -/
theorem evenComp_mul (m k : ℕ) (u : CohomologyGroup K (TopCat.of X) (2 * m))
    (a : EvenCohomology K (TopCat.of X)) : evenComp (m + k) (evenClass (even_two_mul m) u * a) =
      evenClass (even_two_mul m) u * evenComp k a := by
  rw [mul_comm, mul_comm _ (evenComp k a), evenComp, evenComp,
    evenClass_mul _ _ (even_two_mul (m + k)) (by ring)]
  refine congrArg _ ?_
  rw [map_mul, val_evenClass]
  exact mul_homogeneous_apply _ _ _

/-- The homomorphism of power series rings over the even cohomology of a continuous map. -/
abbrev seriesPull (f : C(X, Y)) :
    (EvenCohomology K (TopCat.of Y))⟦X⟧ →+* (EvenCohomology K (TopCat.of X))⟦X⟧ :=
  PowerSeries.map (evenMap (TopCat.ofHom f)).toRingHom

theorem coeff_seriesPull (f : C(X, Y)) (k : ℕ) (A : (EvenCohomology K (TopCat.of Y))⟦X⟧) :
    coeff k (seriesPull f A) = evenPull f (coeff k A) := coeff_map _ _ _

theorem seriesPull_seriesPull {Z : Type} [TopologicalSpace Z] (f : C(X, Y)) (g : C(Y, Z))
    (A : (EvenCohomology K (TopCat.of Z))⟦X⟧) :
    seriesPull f (seriesPull g A) = seriesPull (g.comp f) A := PowerSeries.ext fun k ↦ by
  rw [coeff_seriesPull, coeff_seriesPull, coeff_seriesPull, evenPull_evenPull]

end Parts

namespace ProjectionBundle

variable {K : Type} [Field K] {B V : Type} [TopologicalSpace B] [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] {ν : ProjectionBundle B V} {m : ℕ}
  {u : EvenCohomology K (TopCat.of ν.Cap)}

theorem IsFibreClass.evenComp_mul (h : IsFibreClass ν m u) (k : ℕ)
    (a : EvenCohomology K (TopCat.of ν.Cap)) : evenComp (m + k) (u * a) = u * evenComp k a := by
  obtain ⟨u', rfl⟩ := h.homogeneous
  exact TopComb.evenComp_mul m k u' a

variable [FiniteDimensional ℝ V]

/-- If the product of a fibre class with `π^*(a)` is homogeneous of degree `2(m + k)`, then `a` is
homogeneous of degree `2k`. -/
theorem IsFibreClass.evenComp_eq (h : IsFibreClass ν m u) (hν : ν.HasRank (2 * m)) (hm : 0 < m)
    {k : ℕ} {a : EvenCohomology K (TopCat.of B)}
    (ha : ∀ j ≠ k, evenComp (m + j) (u * evenPull (Cap.toBase ν) a) = 0) : evenComp k a = a :=
  eq_evenComp fun j hj ↦ h.mul_injective hν hm (by
    rw [evenPull_evenComp, ← h.evenComp_mul, ha j hj, map_zero, mul_zero])

end ProjectionBundle

namespace CliffordBundle

/-! ### Normalized classes -/

section Class

variable {K : Type} [Field K] [CharZero K] {B B' V : Type} [TopologicalSpace B]
  [TopologicalSpace B'] [NormedAddCommGroup V] [InnerProductSpace ℝ V] {ν : ProjectionBundle B V}
  {ι : Type} [Fintype ι] [DecidableEq ι] {H : CliffordBundle ℂ ν ι} {m : ℕ}

/-- The right side of the equation `ch(σ_H) = u t^m π^*(A)`. -/
def classProduct (ν : ProjectionBundle B V) (m : ℕ) (u : EvenCohomology K (TopCat.of ν.Cap))
    (A : (EvenCohomology K (TopCat.of B))⟦X⟧) : (EvenCohomology K (TopCat.of ν.Cap))⟦X⟧ :=
  C u * seriesPull (Cap.toBase ν) A * PowerSeries.X ^ m

omit [CharZero K] in
theorem coeff_classProduct (u : EvenCohomology K (TopCat.of ν.Cap))
    (A : (EvenCohomology K (TopCat.of B))⟦X⟧) (k : ℕ) :
    coeff (m + k) (classProduct ν m u A) = u * evenPull (Cap.toBase ν) (coeff k A) := by
  rw [classProduct, add_comm, coeff_mul_X_pow, coeff_C_mul, coeff_seriesPull]

omit [CharZero K] in
theorem coeff_classProduct_self (u : EvenCohomology K (TopCat.of ν.Cap))
    {A : (EvenCohomology K (TopCat.of B))⟦X⟧} (hA : constantCoeff A = 1) :
    coeff m (classProduct ν m u A) = u := by
  have h := coeff_classProduct (m := m) u A 0
  rwa [add_zero, coeff_zero_eq_constantCoeff_apply, hA, map_one, mul_one] at h

variable (H m) in
/-- **The normalized class of a Clifford bundle.** A power series `A` over the even cohomology of
the base with the constant coefficient `1` such that `ch(σ_H) = u t^m π^*(A)` for a fibre class
`u`. -/
def IsClass [ConnectedSpace ν.Cap] (A : (EvenCohomology K (TopCat.of B))⟦X⟧) : Prop :=
  constantCoeff A = 1 ∧ ∃ u, IsFibreClass ν m u ∧
    chernCharacter ν.Cap K H.symbol = classProduct ν m u A

/-- The fibre class of a normalized class is the part of degree `2m` of the Chern character. -/
theorem IsClass.isFibreClass [ConnectedSpace ν.Cap] {A : (EvenCohomology K (TopCat.of B))⟦X⟧}
    (h : IsClass H m A) : IsFibreClass ν m (coeff m (chernCharacter ν.Cap K H.symbol)) ∧
      chernCharacter ν.Cap K H.symbol =
        classProduct ν m (coeff m (chernCharacter ν.Cap K H.symbol)) A := by
  obtain ⟨hA, u, hu, h⟩ := h
  rw [h, coeff_classProduct_self u hA]
  exact ⟨hu, rfl⟩

variable [FiniteDimensional ℝ V]

/-- **The normalized class is unique.** -/
theorem IsClass.unique [ConnectedSpace ν.Cap] (hν : ν.HasRank (2 * m)) (hm : 0 < m)
    {A A' : (EvenCohomology K (TopCat.of B))⟦X⟧} (h : IsClass H m A) (h' : IsClass H m A') :
    A = A' := PowerSeries.ext fun k ↦ h.isFibreClass.1.mul_injective hν hm (by
  rw [← coeff_classProduct, ← coeff_classProduct, ← h.isFibreClass.2, ← h'.isFibreClass.2])

/-- The coefficient of `t^k` of the normalized class is a class of degree `2k`. -/
theorem IsClass.homogeneous [ConnectedSpace ν.Cap] (hν : ν.HasRank (2 * m)) (hm : 0 < m)
    {A : (EvenCohomology K (TopCat.of B))⟦X⟧} (h : IsClass H m A) (k : ℕ) :
    evenComp k (coeff k A) = coeff k A := h.isFibreClass.1.evenComp_eq hν hm fun j hj ↦ by
  rw [← coeff_classProduct, ← h.isFibreClass.2, ← evenClass_chernPart]
  exact evenComp_evenClass_of_ne (fun h' ↦ hj (Nat.add_left_cancel h')) _

omit [FiniteDimensional ℝ V] in
/-- **Naturality** of the normalized class. -/
theorem IsClass.pullback [ConnectedSpace ν.Cap] (g : C(B', B)) [ConnectedSpace (ν.pullback g).Cap]
    {A : (EvenCohomology K (TopCat.of B))⟦X⟧} (h : IsClass H m A) :
    IsClass (H.pullback g) m (seriesPull g A) := by
  obtain ⟨hA, u, hu, h⟩ := h
  refine ⟨?_, _, hu.pullback g, ?_⟩
  · rw [← coeff_zero_eq_constantCoeff_apply, coeff_seriesPull, coeff_zero_eq_constantCoeff_apply,
      hA, map_one]
  · rw [symbol_pullback, chernCharacter_pull, h, classProduct, classProduct, map_mul, map_mul,
      map_pow, PowerSeries.map_X, PowerSeries.map_C]
    change _ * seriesPull _ (seriesPull _ A) * _ = _
    rw [seriesPull_seriesPull, seriesPull_seriesPull, Cap.toBase_comp_pullMap]
    rfl

variable (H m K) in
/-- The part of degree `2m` of the Chern character of `σ_H` is nonzero on every fibre. -/
def Nondeg [ConnectedSpace ν.Cap] : Prop := ∀ b, evenPull (Cap.pullMap (.const PUnit b))
  (coeff m (chernCharacter ν.Cap K H.symbol)) ≠ 0

omit [FiniteDimensional ℝ V] in
theorem IsClass.nondeg [ConnectedSpace ν.Cap] {A : (EvenCohomology K (TopCat.of B))⟦X⟧}
    (h : IsClass H m A) : Nondeg K H m := h.isFibreClass.1.fibre

omit [FiniteDimensional ℝ V] in
/-- The Chern character of `σ_H` vanishes on the section `s = -1`. -/
theorem evenPull_south_chernCharacter [ConnectedSpace ν.Cap] [CompactSpace B] [ConnectedSpace B]
    (k : ℕ) : evenPull (Cap.south ν) (coeff k (chernCharacter ν.Cap K H.symbol)) = 0 := by
  rw [← coeff_seriesPull, ← chernCharacter_pull, pull_south_symbol, map_zero, map_zero]

/-- **Existence of the normalized class.** -/
theorem Nondeg.exists_isClass [ConnectedSpace ν.Cap] [CompactSpace B] [ConnectedSpace B]
    (hν : ν.HasRank (2 * m)) (hm : 0 < m) (h : Nondeg K H m) :
    ∃ A : (EvenCohomology K (TopCat.of B))⟦X⟧, IsClass H m A := by
  let c (k : ℕ) := coeff k (chernCharacter ν.Cap K H.symbol)
  have hc (k : ℕ) : evenPull (Cap.south ν) (c k) = 0 := evenPull_south_chernCharacter k
  have hu : IsFibreClass ν m (c m) := ⟨⟨_, evenClass_chernPart K m _⟩, hc m, h⟩
  choose a ha _ using fun k ↦ hu.existsUnique hν hm (hc k)
  simp only at ha
  have hdeg (j k : ℕ) (hjk : j ≠ k) : evenComp j (c k) = 0 := by
    have h' : evenClass (even_two_mul k) (chernPart ν.Cap K k H.symbol) = c k :=
      evenClass_chernPart K k _
    rw [← h']
    exact evenComp_evenClass_of_ne hjk _
  have hlow (k : ℕ) (hk : k < m) : c k = 0 := by
    have h₀ : a k = 0 := eq_zero_of_evenComp fun j ↦ hu.mul_injective hν hm (by
      rw [evenPull_evenComp, ← hu.evenComp_mul, ← ha, hdeg _ _ (by omega), map_zero, mul_zero])
    rw [ha k, h₀, map_zero, mul_zero]
  refine ⟨.mk fun k ↦ a (m + k), ?_, c m, hu, PowerSeries.ext fun k ↦ ?_⟩
  · rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk]
    refine hu.mul_injective hν hm ?_
    rw [add_zero, ← ha, map_one, mul_one]
  · by_cases hk : m ≤ k
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
      rw [coeff_classProduct, coeff_mk]
      exact ha _
    · rw [classProduct, coeff_mul_X_pow', ite_eq_right hk]
      exact hlow k (not_le.1 hk)

end Class

end CliffordBundle

end TopComb
