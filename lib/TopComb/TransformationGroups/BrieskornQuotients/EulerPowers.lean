module

public import TopComb.Cech.Gysin
public import TopComb.TransformationGroups.ProjectiveActions.ProjectiveRings

/-!
# Powers of the Euler class of a free circle action

Let the circle act freely on a compact Hausdorff space `P`, with orbit space `B = P/S¹`, and let
`e ∈ Ȟ²(B; R)` be the Euler class. By the Gysin sequence

`⋯ → Ȟⁱ⁻²(B) --e ∪--> Ȟⁱ(B) --π^*--> Ȟⁱ(P) → Ȟⁱ⁻¹(B) --e ∪--> Ȟⁱ⁺¹(B) → ⋯`

and since `e` is nilpotent, the vanishing of groups of `P` has the following consequences (Bredon,
*Introduction to Compact Transformation Groups*, p. 161 and p. 392).

* `TopComb.Cech.CircleQuotient.euler`: the class `e`; `TopComb.Cech.CircleQuotient.groupMap_euler`:
  it is natural for equivariant maps.
* `TopComb.Cech.CircleQuotient.subsingleton_of_le`: if `Ȟⁱ(P) = 0` for `i > d`, then `Ȟⁱ(B) = 0` for
  `i ≥ d`.
* `TopComb.Cech.CircleQuotient.bijective_eulerPow`,
  `TopComb.Cech.CircleQuotient.subsingleton_of_sphere`: if `P` is connected with
  `Ȟⁱ(P) = 0` for `i ≠ 0, 2h + 1`, then `eᵏ` is a basis of `Ȟ²ᵏ(B)` for `k ≤ h`, and the other
  groups of `B` vanish;
  `TopComb.Cech.CircleQuotient.isTruncatedGenerator_euler`: `Ȟ^*(B; R) = R[e]/(eʰ⁺¹)`.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory Topology MulAction

namespace TopComb.Cech.CircleQuotient

variable {P : Type} [TopologicalSpace P] [MulAction Circle P] [ContinuousSMul Circle P]
  [T2Space P] [CompactSpace P] (R : Type) [CommRing R]
  (hfree : ∀ (g : Circle) (x : P), g • x = x → g = 1)

/-- **The Euler class** `e ∈ Ȟ²(P/S¹; R)` of a free action of the circle on a compact space `P`. -/
def euler : CohomologyGroup R (orbitRel.Quotient Circle P) 2 :=
  eulerClass (thomClass R hfree finitistic_of_compactSpace)

variable (P) in
/-- The homomorphism `π^* : Ȟⁿ(P/S¹; R) → Ȟⁿ(P; R)` of the orbit map. -/
abbrev proj (n : ℕ) :
    CohomologyGroup R (orbitRel.Quotient Circle P) n →ₗ[R] CohomologyGroup R P n :=
  groupMap (circleProj P).continuous n

/-- **Naturality of the Euler class** for equivariant maps of free actions. -/
theorem groupMap_euler {P' : Type} [TopologicalSpace P'] [MulAction Circle P']
    [ContinuousSMul Circle P'] [T2Space P'] [CompactSpace P'] {f : P' → P} (hf : Continuous f)
    (hfe : ∀ (g : Circle) x, f (g • x) = g • f x)
    (hfree' : ∀ (g : Circle) (x : P'), g • x = x → g = 1) :
    groupMap (circleQuotientMap hf hfe).continuous 2 (euler R hfree) = euler R hfree' :=
  cohomologyMap_eulerClass_thomClass R hf hfe hfree _ hfree' _

/-- The Gysin sequence, exactness at `Ȟⁿ(P/S¹)`, `2 + i = n`. -/
theorem exact_euler_proj {i n : ℕ} (h : 2 + i = n) :
    Function.Exact (ringCup h (euler R hfree)) (proj P R n) := by
  obtain rfl : n = i + 2 := by omega
  exact exact_gysinCup_pullback R (Smith.fieldCoeff.{0, 0} R) hfree finitistic_of_compactSpace
    isClosed_empty i

/-- The Gysin sequence, exactness at `Ȟⁱ⁺¹(P)` and `Ȟⁱ(P/S¹)`. -/
theorem exists_boundary {i m n : ℕ} (hm : i + 1 = m) (h : 2 + i = n) :
    ∃ δ : CohomologyGroup R P m →ₗ[R] CohomologyGroup R (orbitRel.Quotient Circle P) i,
      Function.Exact (proj P R m) δ ∧ Function.Exact δ (ringCup h (euler R hfree)) := by
  subst hm
  obtain rfl : n = i + 2 := by omega
  exact ⟨gysinConnecting R (Smith.fieldCoeff.{0, 0} R) hfree finitistic_of_compactSpace
    isClosed_empty i,
    exact_pullback_gysinConnecting R _ hfree finitistic_of_compactSpace isClosed_empty i,
    exact_gysinConnecting_gysinCup R _ hfree finitistic_of_compactSpace isClosed_empty i⟩

/-- If `Ȟⁱ⁺¹(P) = 0`, the product with `e` is injective on `Ȟⁱ(P/S¹)`. -/
theorem injective_cup_euler {i n : ℕ} (h : 2 + i = n)
    (hP : Subsingleton (CohomologyGroup R P (i + 1))) :
    Function.Injective (ringCup h (euler R hfree)) := by
  obtain ⟨δ, -, hδ⟩ := exists_boundary R hfree rfl h
  refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
  obtain ⟨y, rfl⟩ := (hδ a).1 ha
  rw [Subsingleton.elim y 0, map_zero]

/-- If `Ȟⁿ(P) = 0`, the product with `e` maps onto `Ȟⁿ(P/S¹)`. -/
theorem surjective_cup_euler {i n : ℕ} (h : 2 + i = n)
    (hP : Subsingleton (CohomologyGroup R P n)) :
    Function.Surjective (ringCup h (euler R hfree)) := fun b =>
  (exact_euler_proj R hfree h b).1 (Subsingleton.elim _ _)

include hfree in
/-- If `Ȟᵐ⁻¹(P/S¹) = 0`, then `π^*` is onto in degree `m`. -/
theorem surjective_proj {i m : ℕ} (hm : i + 1 = m)
    (hB : Subsingleton (CohomologyGroup R (orbitRel.Quotient Circle P) i)) :
    Function.Surjective (proj P R m) := fun y => by
  obtain ⟨δ, hδ, -⟩ := exists_boundary R hfree hm rfl
  exact (hδ y).1 (Subsingleton.elim _ _)

include hfree in
/-- If `Ȟ¹(P) = 0`, then `Ȟ¹(P/S¹) = 0`. -/
theorem subsingleton_one (hP : Subsingleton (CohomologyGroup R P 1)) :
    Subsingleton (CohomologyGroup R (orbitRel.Quotient Circle P) 1) := by
  have h := injective_circlePullback_one R (Smith.fieldCoeff.{0, 0} R) hfree
    finitistic_of_compactSpace isClosed_empty
  exact ⟨fun a b => h (hP.elim _ _)⟩

/-! ### Nilpotence of the Euler class -/

/-- The power `eᵏ` as a class of degree `2k`. -/
def eulerPow : ∀ k, CohomologyGroup R (orbitRel.Quotient Circle P) (2 * k)
  | 0 => one PUnit.{1} _ R
  | k + 1 => ringCup (by omega) (euler R hfree) (eulerPow k)

/-- `eᵏ` in the cohomology ring. -/
theorem of_euler_pow (k : ℕ) : DirectSum.of (CohomologyGroup R (orbitRel.Quotient Circle P)) 2
    (euler R hfree) ^ k = DirectSum.of _ (2 * k) (eulerPow R hfree k) := by
  induction k with
  | zero => rw [pow_zero]; rfl
  | succ k ih => rw [pow_succ', ih, of_mul_of_eq (n := 2 * (k + 1)) (by omega)]; rfl

/-- The powers `cupPow` in the cohomology ring. -/
theorem of_cupPow {X : Type} [TopologicalSpace X] {i : ℕ} (a : CohomologyGroup R X i) (k : ℕ) :
    DirectSum.of (CohomologyGroup R X) (i * k) (cupPow a k) =
      DirectSum.of (CohomologyGroup R X) i a ^ k := by
  induction k with
  | zero => rw [pow_zero]; rfl
  | succ k ih => rw [pow_succ, ← ih, of_mul_of_eq (n := i * (k + 1)) (Nat.mul_succ i k).symm]; rfl

/-- **Nilpotence**: every class of `P/S¹` is annihilated by a power of `e`. -/
theorem exists_pow_mul_eq_zero {j : ℕ} (b : CohomologyGroup R (orbitRel.Quotient Circle P) j) :
    ∃ N, DirectSum.of (CohomologyGroup R (orbitRel.Quotient Circle P)) 2 (euler R hfree) ^ N *
      DirectSum.of _ j b = 0 := by
  obtain ⟨N, hN⟩ := cupPow_cup_eq_zero (X := orbitRel.Quotient Circle P) finitistic_of_compactSpace
    two_pos (euler R hfree) b
  refine ⟨N, ?_⟩
  rw [← of_cupPow, of_mul_of_eq rfl]
  exact (congrArg _ (hN N le_rfl)).trans (map_zero _)

include hfree in
/-- **Vanishing above the dimension**: if `Ȟⁱ(P) = 0` for all `i > d`, then `Ȟⁱ(P/S¹) = 0` for all
`i ≥ d`, since `e` is injective and nilpotent there. -/
theorem subsingleton_of_le {d : ℕ} (hP : ∀ i, d < i → Subsingleton (CohomologyGroup R P i)) {i : ℕ}
    (hi : d ≤ i) : Subsingleton (CohomologyGroup R (orbitRel.Quotient Circle P) i) := by
  have key : ∀ N i, d ≤ i → ∀ b : CohomologyGroup R (orbitRel.Quotient Circle P) i,
      DirectSum.of (CohomologyGroup R (orbitRel.Quotient Circle P)) 2 (euler R hfree) ^ N *
        DirectSum.of _ i b = 0 → b = 0 := by
    intro N
    induction N with
    | zero =>
      intro i _ b hb
      rw [pow_zero, one_mul] at hb
      exact DirectSum.of_injective i (hb.trans (map_zero _).symm)
    | succ N ih =>
      intro i hi b hb
      rw [pow_succ, mul_assoc, of_mul_of_eq (n := 2 + i) rfl] at hb
      exact injective_cup_euler R hfree rfl (hP _ (by omega))
        ((ih _ (by omega) _ hb).trans (map_zero _).symm)
  refine subsingleton_of_forall_eq 0 fun b => ?_
  obtain ⟨N, hN⟩ := exists_pow_mul_eq_zero R hfree b
  exact key N i hi b hN

/-! ### Orbit spaces of cohomology spheres -/

section Low

variable [ConnectedSpace P] {m : ℕ}

omit [ContinuousSMul Circle P] [T2Space P] [CompactSpace P] in
variable (P) in
theorem connectedSpace_quotient : ConnectedSpace (orbitRel.Quotient Circle P) :=
  Quotient.mk_surjective.connectedSpace continuous_quotient_mk'

/-- **The powers of `e` below the first cohomology group**: if `Ȟⁱ(P) = 0` for `0 < i < m`, then
`eᵏ` is a basis of `Ȟ²ᵏ(P/S¹)` for `2k < m`. -/
theorem bijective_eulerPow_of_lt (hP : ∀ i, i ≠ 0 → i < m → Subsingleton (CohomologyGroup R P i))
    {k : ℕ} (hk : 2 * k < m) : Function.Bijective fun r : R => r • eulerPow R hfree k := by
  have : T2Space (orbitRel.Quotient Circle P) := t2Space_orbitRel_quotient
  have := connectedSpace_quotient P
  induction k with
  | zero =>
    obtain ⟨φ⟩ := nonempty_cohomology_zero_equiv (X := orbitRel.Quotient Circle P)
      (Smith.fieldCoeff.{0, 0} R)
    exact bijective_smul_one (φ.trans ULift.moduleEquiv)
  | succ k ih =>
    have h2 := (show Function.Bijective (ringCup (R := R) (by omega : 2 + 2 * k = 2 * (k + 1))
      (euler R hfree)) from ⟨injective_cup_euler R hfree _ (hP _ (by omega) (by omega)),
        surjective_cup_euler R hfree _ (hP _ (by omega) hk)⟩).comp (ih (by omega))
    refine (congrArg Function.Bijective (funext fun r => ?_)).mp h2
    exact map_smul (ringCup (R := R) (by omega : 2 + 2 * k = 2 * (k + 1)) (euler R hfree)) r _

omit [ConnectedSpace P] in
include hfree in
/-- **The odd groups below the first even cohomology group**: if `Ȟⁱ(P) = 0` for odd `i ≤ j`, then
`Ȟʲ(P/S¹) = 0` for odd `j`. -/
theorem subsingleton_of_odd {j : ℕ} (hj : Odd j)
    (hP : ∀ i, Odd i → i ≤ j → Subsingleton (CohomologyGroup R P i)) :
    Subsingleton (CohomologyGroup R (orbitRel.Quotient Circle P) j) := by
  obtain ⟨k, rfl⟩ := hj
  induction k with
  | zero => exact subsingleton_one R hfree (hP 1 odd_one le_rfl)
  | succ k ih =>
    have := ih fun i hi hik => hP i hi (by omega)
    exact (surjective_cup_euler R hfree (i := 2 * k + 1) (by omega)
      (hP _ ⟨k + 1, rfl⟩ le_rfl)).subsingleton

end Low

section Sphere

variable [ConnectedSpace P] {h : ℕ}
  (hP : ∀ i, i ≠ 0 → i ≠ 2 * h + 1 → Subsingleton (CohomologyGroup R P i))

include hP

/-- **The orbit space of a cohomology sphere of dimension `2h + 1`**: `eᵏ` is a basis of
`Ȟ²ᵏ(P/S¹)` for `k ≤ h`. -/
theorem bijective_eulerPow {k : ℕ} (hk : k ≤ h) :
    Function.Bijective fun r : R => r • eulerPow R hfree k :=
  bijective_eulerPow_of_lt R hfree (m := 2 * h + 1) (fun i h0 hi => hP i h0 hi.ne) (by omega)

omit [ConnectedSpace P] in
include hfree in
/-- **The orbit space of a cohomology sphere of dimension `2h + 1`**: the other groups vanish. -/
theorem subsingleton_of_sphere {i : ℕ} (hi : ∀ k ≤ h, i ≠ 2 * k) :
    Subsingleton (CohomologyGroup R (orbitRel.Quotient Circle P) i) := by
  rcases le_or_gt (2 * h + 1) i with h1 | h1
  · exact subsingleton_of_le R hfree (fun j hj => hP j (by omega) hj.ne') h1
  · rcases Nat.even_or_odd i with ⟨k, rfl⟩ | h2
    · exact absurd (two_mul k).symm (hi k (by omega))
    · exact subsingleton_of_odd R hfree h2 fun j hj hji => hP j (by rintro rfl; simp at hj)
        (by omega)

/-- **The cohomology ring of the orbit space of a cohomology sphere**: `Ȟ^*(P/S¹; R) = R[e]/(eʰ⁺¹)`
if `P` is connected with `Ȟⁱ(P; R) = 0` for `i ≠ 0, 2h + 1`. -/
theorem isTruncatedGenerator_euler : IsTruncatedGenerator R h
    (DirectSum.of (CohomologyGroup R (orbitRel.Quotient Circle P)) 2 (euler R hfree)) := by
  refine isTruncatedGenerator_of_bijective ?_ ?_
  · have := subsingleton_of_sphere R hfree hP (i := 2 * (h + 1)) (fun k hk => by omega)
    rw [of_euler_pow, Subsingleton.elim (eulerPow R hfree (h + 1)) 0, map_zero]
  · simp only [of_euler_pow]
    exact bijective_sum_of_bijective_smul one_le_two (eulerPow R hfree)
      (fun k hk => bijective_eulerPow R hfree hP hk) fun i => subsingleton_of_sphere R hfree hP

end Sphere

end TopComb.Cech.CircleQuotient
