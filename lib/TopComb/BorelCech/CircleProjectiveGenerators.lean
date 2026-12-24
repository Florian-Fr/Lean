module

public import TopComb.BorelCech.CircleProjectiveIsolated
public import TopComb.BorelCech.CircleProjectiveWeights

/-!
# Circle actions on projective spaces: generators, lifts and the integers `cᵢ`

Let `X ∼_ℤ Pʰ(2k)`, `k ≥ 1`, that is `Ȟ^*(X; ℤ) ≅ ℤ[a]/(aʰ⁺¹)` with `deg a = 2k`, and let the circle
act on `X`. As in Bredon, *Introduction to Compact Transformation Groups*, p. 395, let `a` be a
generator of the group `Ȟ²ᵏ(X; ℤ)` and let `α ∈ Ȟ²ᵏ_{S¹}(X; ℤ)` restrict to `a`.

* `BorelCech.bijective_powers_of_generator`: `1, a, …, aʰ` is a basis of `Ȟ^*(X; ℤ)`.
* `BorelCech.exists_lift_generator`: a class `α` exists, and it is unique up to the addition of an
  integral multiple of `tᵏ`.
* `BorelCech.exists_coeff`: there are unique integers `c_C`, `C` a component of the fixed set, such
  that `α` has the value `c_C tᵏ` at the points of `C`.
* `BorelCech.subset_connectedComponentIn_iff`: two components of the fixed set lie in the same
  component of the fixed set of `ℤ_p ⊂ S¹` if and only if `c_C ≡ c_{C'}` mod `p`.
* `BorelCech.injective_fixedRingRestriction_of_projective`: the restriction to the fixed set.
* `BorelCech.prod_weights_eq`: the product of the weights of the normal representation at a fixed
  point, for a locally smooth action on a closed manifold and `2k = 2`.
* `BorelCech.exists_component_weight_dvd`: the weights at an isolated fixed point.
-/

@[expose] public section

noncomputable section

open CategoryTheory Set Topology MulAction DirectSum TopComb.Cech TopComb.CechBorel

namespace TopComb.BorelCech

/- The cohomology groups with integral coefficients carry the `ℤ`-module structure of
`ModuleCat ℤ`. -/
attribute [-instance] AddCommGroup.toIntModule ZSMul.toSMul Ring.toIntAlgebra

section Generator

variable {X : Type} [TopologicalSpace X]

/-- The scalar multiplication of `ℤ` on the cohomology ring is the multiplication by integers. -/
theorem smul_eq_intCast_mul (m : ℤ) (x : Cech.CohomologyRing ℤ X) :
    m • x = (m : Cech.CohomologyRing ℤ X) * x :=
  (Algebra.smul_def m x).trans (congrArg (· * x) (eq_intCast (algebraMap ℤ _) m))

/-- **Generators**: if `X ∼_ℤ Pʰ(N)`, `N ≥ 1`, and `a` generates the group `Ȟᴺ(X; ℤ)`, then
`1, a, …, aʰ` is a basis of `Ȟ^*(X; ℤ)`. -/
theorem bijective_powers_of_generator {h N : ℕ} (hN : 1 ≤ N)
    (hP : Cech.IsCohomologyProjectiveSpace ℤ X h N) {a : Cech.CohomologyGroup ℤ X N}
    (ha : AddSubgroup.zmultiples a = ⊤) : Function.Bijective fun c : Fin (h + 1) → ℤ =>
      ∑ j, c j • of (Cech.CohomologyGroup ℤ X) N a ^ (j : ℕ) := by
  obtain ⟨b, hb⟩ := (isTruncatedPolynomial_iff hN).1 hP
  obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.1 (ha.ge (AddSubgroup.mem_top b))
  have hm' : of (Cech.CohomologyGroup ℤ X) N b =
      (m : Cech.CohomologyRing ℤ X) * of (Cech.CohomologyGroup ℤ X) N a := by
    rw [← hm, map_zsmul, zsmul_eq_mul]
  let f : (Fin (h + 1) → ℤ) →ₗ[ℤ] Cech.CohomologyRing ℤ X :=
    Fintype.linearCombination ℤ fun j : Fin (h + 1) => of (Cech.CohomologyGroup ℤ X) N a ^ (j : ℕ)
  let g : (Fin (h + 1) → ℤ) ≃ₗ[ℤ] Cech.CohomologyRing ℤ X :=
    LinearEquiv.ofBijective (Fintype.linearCombination ℤ
      fun j : Fin (h + 1) => of (Cech.CohomologyGroup ℤ X) N b ^ (j : ℕ)) hb
  have hf : Function.Surjective f := fun y => by
    obtain ⟨c, rfl⟩ := hb.2 y
    refine ⟨fun j => c j * m ^ (j : ℕ), (Finset.sum_congr rfl fun j _ => ?_ :
      ∑ j : Fin (h + 1), (c j * m ^ (j : ℕ)) • of (Cech.CohomologyGroup ℤ X) N a ^ (j : ℕ) =
        ∑ j : Fin (h + 1), c j • of (Cech.CohomologyGroup ℤ X) N b ^ (j : ℕ))⟩
    rw [hm', (Int.cast_commute m _).mul_pow]
    refine (smul_eq_intCast_mul _ _).trans (Eq.trans ?_ (smul_eq_intCast_mul _ _).symm)
    rw [Int.cast_mul, Int.cast_pow, mul_assoc]
  have hi : Function.Injective (g.symm.toLinearMap ∘ₗ f) :=
    OrzechProperty.injective_of_surjective_endomorphism _ (g.symm.surjective.comp hf)
  exact ⟨fun c c' hcc => hi (congrArg g.symm hcc), hf⟩

end Generator

section Lift

variable {X : Type} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] [MulAction Circle X]
  [ContinuousSMul Circle X] {h k : ℕ}

/-- The equivariant classes of degree `2i < 2k` are the integral multiples of `tⁱ`. -/
theorem exists_eq_intCast_mul_pow {a : Cech.CohomologyGroup ℤ X (2 * k)}
    (ha : Function.Bijective fun c : Fin (h + 1) → ℤ =>
      ∑ j, c j • of (Cech.CohomologyGroup ℤ X) (2 * k) a ^ (j : ℕ)) {i : ℕ} (hi : i < k)
    (y : Cech.CohomologyGroup ℤ (AssocSpace Circle (MilnorJoin Circle) X) (2 * i)) :
    ∃ m : ℤ, of (Cech.CohomologyGroup ℤ _) (2 * i) y =
      algebraMap ℤ _ m * circleElement ℤ X ^ i := by
  induction i with
  | zero =>
    obtain ⟨c, hc⟩ := ha.2 (fibreRestriction ℤ Circle X (of (Cech.CohomologyGroup ℤ _) (2 * 0) y))
    obtain ⟨z, hz⟩ : ∃ z, fibreRestriction ℤ Circle X (of (Cech.CohomologyGroup ℤ _) (2 * 0) y) =
        of (Cech.CohomologyGroup ℤ X) (2 * 0) z := ⟨_, Cech.cohomologyRingMap_of _ _ y⟩
    let w : Cech.CohomologyGroup ℤ (AssocSpace Circle (MilnorJoin Circle) X) (2 * 0) :=
      GAlgebra.toFun (R := ℤ) (A := Cech.CohomologyGroup ℤ _) (c 0)
    have hw : of (Cech.CohomologyGroup ℤ _) (2 * 0) w = algebraMap ℤ _ (c 0) :=
      (DirectSum.algebraMap_apply _ _ _).symm
    have h₁ : of (Cech.CohomologyGroup ℤ X) (2 * 0) z = algebraMap ℤ _ (c 0) := by
      rw [← degreePart_of_same (R := ℤ) (2 * 0) z, ← hz, ← hc, map_sum,
        Finset.sum_eq_single 0 (fun j _ hj => ?_) fun h => absurd (Finset.mem_univ _) h]
      · rw [Fin.val_zero, pow_zero, ← Algebra.algebraMap_eq_smul_one]
        exact degreePart_zero_algebraMap _
      · rw [map_smul, degreePart_pow_ne, smul_zero]
        have := Nat.mul_pos (Fin.pos_of_ne_zero hj) (by omega : 0 < 2 * k)
        omega
    refine ⟨c 0, ?_⟩
    rw [pow_zero, mul_one, ← hw]
    refine sub_eq_zero.1 ((map_sub _ _ _).symm.trans ?_)
    rcases exists_circleElement_mul (y - w) (by
      rw [map_sub, map_sub, hw, AlgHom.commutes, hz, h₁, sub_self]) with h₂ | ⟨i, hi', -⟩
    · exact h₂
    · omega
  | succ i ih =>
    have hs : Subsingleton (Cech.CohomologyGroup ℤ X (2 * (i + 1))) :=
      subsingleton_of_bijective_powers ha fun j _ hj => by
        rcases j with - | j
        · omega
        · have := Nat.le_mul_of_pos_left (2 * k) j.succ_pos
          rw [Nat.succ_eq_add_one] at this
          omega
    rcases exists_circleElement_mul y ((Cech.cohomologyRingMap_of _ _ y).trans
      ((congrArg _ (Subsingleton.elim _ 0)).trans (map_zero _))) with h₁ | ⟨i', hi', y', hy'⟩
    · exact ⟨0, by rw [h₁, map_zero, zero_mul]⟩
    · obtain rfl : i' = 2 * i := by omega
      obtain ⟨m, hm⟩ := ih (by omega) y'
      refine ⟨m, ?_⟩
      rw [← hy', hm, pow_succ', ← mul_assoc, ← mul_assoc, Algebra.commutes]

/-- **The equivariant lifts of a generator** (Bredon, *Introduction to Compact Transformation
Groups*, p. 395). Let `X ∼_ℤ Pʰ(2k)`, `k ≥ 1`, let the circle act on `X`, and let `a` generate
`Ȟ²ᵏ(X; ℤ)`. Then `a` is the restriction of a class `α ∈ Ȟ²ᵏ_{S¹}(X; ℤ)`, and `α` is unique up to
the addition of an integral multiple of `tᵏ`. -/
theorem exists_lift_generator (hk : 1 ≤ k) (hP : Cech.IsCohomologyProjectiveSpace ℤ X h (2 * k))
    {a : Cech.CohomologyGroup ℤ X (2 * k)} (ha : AddSubgroup.zmultiples a = ⊤) :
    (∃ α : Cech.CohomologyGroup ℤ (AssocSpace Circle (MilnorJoin Circle) X) (2 * k),
      fibreRestriction ℤ Circle X (of (Cech.CohomologyGroup ℤ _) (2 * k) α) =
        of (Cech.CohomologyGroup ℤ X) (2 * k) a) ∧
    ∀ α β : Cech.CohomologyGroup ℤ (AssocSpace Circle (MilnorJoin Circle) X) (2 * k),
      fibreRestriction ℤ Circle X (of (Cech.CohomologyGroup ℤ _) (2 * k) α) =
        of (Cech.CohomologyGroup ℤ X) (2 * k) a →
      fibreRestriction ℤ Circle X (of (Cech.CohomologyGroup ℤ _) (2 * k) β) =
        of (Cech.CohomologyGroup ℤ X) (2 * k) a →
      ∃ m : ℤ, of (Cech.CohomologyGroup ℤ _) (2 * k) β = of (Cech.CohomologyGroup ℤ _) (2 * k) α +
        algebraMap ℤ _ m * circleElement ℤ X ^ k := by
  have hb := bijective_powers_of_generator (by omega) hP ha
  refine ⟨exists_equivariant_lift (fun i hi => subsingleton_of_bijective_powers hb fun j _ hj => ?_)
    a, fun α β hα hβ => ?_⟩
  · rw [Nat.odd_iff] at hi
    have : j * (2 * k) = 2 * (j * k) := by ring
    omega
  · have h₀ : fibreRestriction ℤ Circle X (of (Cech.CohomologyGroup ℤ _) (2 * k) (β - α)) = 0 := by
      rw [map_sub, map_sub, hα, hβ, sub_self]
    have h₁ : of (Cech.CohomologyGroup ℤ _) (2 * k) β = of (Cech.CohomologyGroup ℤ _) (2 * k) α +
        of (Cech.CohomologyGroup ℤ _) (2 * k) (β - α) := by rw [map_sub, add_sub_cancel]
    rcases exists_circleElement_mul _ h₀ with h₂ | ⟨i, hi, y, hy⟩
    · exact ⟨0, by rw [h₁, h₂, map_zero, zero_mul]⟩
    · obtain ⟨i, rfl⟩ : ∃ i', i = 2 * i' := ⟨k - 1, by omega⟩
      obtain rfl : k = i + 1 := by omega
      obtain ⟨m, hm⟩ := exists_eq_intCast_mul_pow hb (Nat.lt_succ_self i) y
      refine ⟨m, ?_⟩
      rw [h₁, ← hy, hm, pow_succ', ← mul_assoc, ← mul_assoc, Algebra.commutes]

variable (hX : Cech.Finitistic X) (hk : 1 ≤ k) {a : Cech.CohomologyGroup ℤ X (2 * k)}
  (ha : Function.Bijective fun c : Fin (h + 1) → ℤ =>
    ∑ j, c j • of (Cech.CohomologyGroup ℤ X) (2 * k) a ^ (j : ℕ))
  {α : Cech.CohomologyGroup ℤ (AssocSpace Circle (MilnorJoin Circle) X) (2 * k)}
  (hα : fibreRestriction ℤ Circle X (of (Cech.CohomologyGroup ℤ _) (2 * k) α) =
    of (Cech.CohomologyGroup ℤ X) (2 * k) a)

omit [TopologicalSpace X] [T2Space X] [ParacompactSpace X] [ContinuousSMul Circle X] in
/-- The fixed set of the circle is contained in the fixed set of `ℤ_p`. -/
theorem fixedPoints_subset_circleRoots (p : ℕ) :
    fixedPoints Circle X ⊆ fixedPoints (Cech.circleRoots p) X := fun _ hx g => hx g

include hX hk ha hα in
/-- **The integers `c_C`**: the coefficient `c` of the value `c tᵏ` of `α` at a fixed point depends
only on the component of the point in the fixed set. -/
theorem exists_coeff : ∃ c : ConnectedComponents (fixedPoints Circle X) → ℤ,
    ∀ x : fixedPoints Circle X, coeffAt (x : X) x.2 α = c (ConnectedComponents.mk x) := by
  have key : ∀ x y : fixedPoints Circle X, ConnectedComponents.mk x = ConnectedComponents.mk y →
      coeffAt (x : X) x.2 α = coeffAt (y : X) y.2 α := fun x y hxy => by
    have h₁ : (y : X) ∈ connectedComponentIn (fixedPoints Circle X) x := by
      rw [connectedComponentIn_eq_image x.2]
      exact ⟨y, ConnectedComponents.coe_eq_coe'.1 hxy.symm, rfl⟩
    obtain ⟨p, hp, hpp⟩ := Nat.exists_infinite_primes
      ((coeffAt (x : X) x.2 α - coeffAt (y : X) y.2 α).natAbs + 1)
    have := Fact.mk hpp
    refine sub_eq_zero.1 (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
      ((mem_connectedComponentIn_iff_dvd p hX hk ha hα x.2 y.2).1
        (connectedComponentIn_mono _ (fixedPoints_subset_circleRoots p) h₁)) ?_)
    rw [Int.natAbs_natCast]
    omega
  refine ⟨fun C => coeffAt ((ConnectedComponents.surjective_coe C).choose : X)
    (ConnectedComponents.surjective_coe C).choose.2 α, fun x => key _ _ ?_⟩
  exact (ConnectedComponents.surjective_coe (ConnectedComponents.mk x)).choose_spec.symm

include hX hk ha hα in
/-- **The components of the fixed set of the circle in the components of the fixed set of** `ℤ_p`
(Bredon, *Introduction to Compact Transformation Groups*, Proposition VII.5.3, p. 395). Let `c_C tᵏ`
be the value of `α` at the points of the component `C` of the fixed set of the circle. The
components `C` and `C'` are contained in the same component of the fixed set of `ℤ_p ⊂ S¹` if and
only if `c_C ≡ c_{C'}` mod `p`. -/
theorem subset_connectedComponentIn_iff (p : ℕ) [Fact p.Prime]
    {c : ConnectedComponents (fixedPoints Circle X) → ℤ}
    (hc : ∀ x : fixedPoints Circle X, coeffAt (x : X) x.2 α = c (ConnectedComponents.mk x))
    (C C' : ConnectedComponents (fixedPoints Circle X)) :
    (∃ z : X, Subtype.val '' Cech.componentSet C ⊆
        connectedComponentIn (fixedPoints (Cech.circleRoots p) X) z ∧
      Subtype.val '' Cech.componentSet C' ⊆
        connectedComponentIn (fixedPoints (Cech.circleRoots p) X) z) ↔ c C ≡ c C' [ZMOD p] := by
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe C
  obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe C'
  have key : ∀ w : fixedPoints Circle X, (w : X) ∈
      connectedComponentIn (fixedPoints (Cech.circleRoots p) X) x ↔
        (p : ℤ) ∣ c (ConnectedComponents.mk x) - c (ConnectedComponents.mk w) := fun w => by
    rw [← hc, ← hc]
    exact mem_connectedComponentIn_iff_dvd p hX hk ha hα x.2 w.2
  rw [Int.modEq_iff_dvd, ← dvd_neg, neg_sub, ← key]
  constructor
  · rintro ⟨z, h₁, h₂⟩
    rw [connectedComponentIn_eq (h₁ ⟨x, rfl, rfl⟩)] at h₂
    exact h₂ ⟨y, rfl, rfl⟩
  · intro hy
    refine ⟨x, ?_, ?_⟩
    · rintro _ ⟨w, hw, rfl⟩
      refine (key w).2 ?_
      rw [show ConnectedComponents.mk w = _ from hw, sub_self]
      exact dvd_zero _
    · rintro _ ⟨w, hw, rfl⟩
      refine (key w).2 ?_
      rw [show ConnectedComponents.mk w = _ from hw]
      exact (key y).1 hy

/-- **The restriction to the fixed set for** `X ∼_ℤ Pʰ(2k)` (Bredon, *Introduction to Compact
Transformation Groups*, Proposition VII.5.4, p. 396). Let the circle act with finitely many orbit
types on the finitistic paracompact Hausdorff space `X ∼_ℤ Pʰ(2k)`, `k ≥ 1`. Then
`j^* : Ȟ^*_{S¹}(X; ℤ) → Ȟ^*_{S¹}(F; ℤ)` is injective. -/
theorem injective_fixedRingRestriction_of_projective (hk : 1 ≤ k)
    (hP : Cech.IsCohomologyProjectiveSpace ℤ X h (2 * k))
    (hfin : (range fun x : X => stabilizer Circle x).Finite) (hX : Cech.Finitistic X) :
    Function.Injective (fixedRingRestriction ℤ X) := by
  obtain ⟨b, hb⟩ := (isTruncatedPolynomial_iff (by omega)).1 hP
  obtain ⟨β, hβ⟩ := exists_equivariant_lift (fun i hi =>
    subsingleton_of_bijective_powers hb fun j _ hj => by
      rw [Nat.odd_iff] at hi
      have : j * (2 * k) = 2 * (j * k) := by ring
      omega) b
  exact injective_fixedRingRestriction hX (exists_fixedPoints_circleRoots_eq hfin) hb hβ

end Lift

section Manifold

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [MulAction Circle X]
  [ContinuousSMul Circle X] {d h : ℕ}

/-- **The components of the fixed set of a circle action on** `X ∼_ℤ CPʰ` (compare Bredon,
*Introduction to Compact Transformation Groups*, Theorem VII.5.1, p. 393). For an action with
finitely many orbit types on a compact Hausdorff space the fixed set has finitely many components
`C`, they are open and closed in it, `C ∼_ℤ CP^{h_C}`, and `∑ (h_C + 1) = h + 1`. -/
theorem exists_fixed_complex_projective_components
    (hfin : (range fun x : X => stabilizer Circle x).Finite)
    (hP : Cech.IsCohomologyProjectiveSpace ℤ X h 2) :
    Finite (ConnectedComponents (fixedPoints Circle X)) ∧
      (∀ C : ConnectedComponents (fixedPoints Circle X), IsClopen (Cech.componentSet C)) ∧
      ∃ h' : ConnectedComponents (fixedPoints Circle X) → ℕ,
        (∀ C, Cech.IsCohomologyProjectiveSpace ℤ (Cech.componentSet C) (h' C) 2) ∧
        ∑ᶠ C, (h' C + 1) = h + 1 := by
  obtain ⟨-, h₁, h₂, h', n', h₃, h₄, h₅, -⟩ := exists_circle_fixed_projective_components hfin
    Cech.finitistic_of_compactSpace Cech.finitistic_of_compactSpace one_le_two even_two hP
  refine ⟨h₁, h₂, h', fun C => ?_, h₄⟩
  have h₆ : n' C = 2 := by
    obtain ⟨h₇, h₈, r, h₉⟩ := h₅ C
    omega
  exact h₆ ▸ h₃ C

variable (hS : IsLocallySmooth Circle X) (hM : Cech.IsLocallyEuclidean d X)
  (hP : Cech.IsCohomologyProjectiveSpace ℤ X h 2) {a : Cech.CohomologyGroup ℤ X (2 * 1)}
  (ha : AddSubgroup.zmultiples a = ⊤)
  {α : Cech.CohomologyGroup ℤ (AssocSpace Circle (MilnorJoin Circle) X) (2 * 1)}
  (hα : fibreRestriction ℤ Circle X (of (Cech.CohomologyGroup ℤ _) (2 * 1) α) =
    of (Cech.CohomologyGroup ℤ X) (2 * 1) a)
  {c : ConnectedComponents (fixedPoints Circle X) → ℤ}
  (hc : ∀ x : fixedPoints Circle X, coeffAt (x : X) x.2 α = c (ConnectedComponents.mk x))

include hS hM hP ha hα hc

/-- **The product of the weights of the normal representation** (Bredon, *Introduction to Compact
Transformation Groups*, Theorem VII.5.5, p. 397). Let the circle act locally smoothly on the closed
manifold `X ∼_ℤ CPʰ`, let `a` generate `Ȟ²(X; ℤ)`, let `α ∈ Ȟ²_{S¹}(X; ℤ)` restrict to `a`, let
`C ∼_ℤ CP^{h_C}` be the components of the fixed set, and let `c_C t` be the value of `α` at the
points of `C`. If `∑ η^{m_i}` is the normal representation at the point `x` of the component `C₀`,
then `∏ m_i = ± ∏_{C ≠ C₀} (c_{C₀} - c_C)^{h_C + 1}`. -/
theorem prod_weights_eq {h' : ConnectedComponents (fixedPoints Circle X) → ℕ}
    (hC : ∀ C, Cech.IsCohomologyProjectiveSpace ℤ (Cech.componentSet C) (h' C) 2)
    (x : fixedPoints Circle X) {l : ℕ} {m : Fin l → ℤ}
    (hm : HasNormalRepresentation (x : X) m) :
    ∏ i, m i = ∏ᶠ (C) (_ : C ≠ ConnectedComponents.mk x),
        (c (ConnectedComponents.mk x) - c C) ^ (h' C + 1) ∨
      ∏ i, m i = -∏ᶠ (C) (_ : C ≠ ConnectedComponents.mk x),
        (c (ConnectedComponents.mk x) - c C) ^ (h' C + 1) := by
  classical
  have hb := bijective_powers_of_generator one_le_two hP ha
  have : PreconnectedSpace X := connectedSpace_of_projective (p := 2) one_le_two
    ((isTruncatedPolynomial_iff one_le_two).2 ⟨_, bijective_powers_reduce 2 hb⟩)
  have : ConnectedSpace X := { toNonempty := ⟨x⟩ }
  obtain ⟨h₁, h₂, -⟩ := exists_fixed_complex_projective_components
    (finite_range_stabilizer_of_locallySmooth isFiniteDimRealLieGroup_circle hS) hP
  have := Fintype.ofFinite (ConnectedComponents (fixedPoints Circle X))
  have h₃ := natAbs_prod_eq hS hM hb hα c hc h₂ (n' := fun _ => 2) hC
    (fun _ => ⟨one_le_two, even_two⟩) x hm
  rw [finprod_cond_eq_prod_of_cond_iff _ (t := Finset.univ.erase (ConnectedComponents.mk x))
    fun {C} _ => (and_iff_left (Finset.mem_univ C)).symm.trans Finset.mem_erase.symm]
  exact Int.natAbs_eq_natAbs_iff.1 h₃

/-- **The weights at an isolated fixed point** (Bredon, *Introduction to Compact Transformation
Groups*, Proposition VII.5.6, p. 399). Let the circle act locally smoothly on the closed manifold
`X ∼_ℤ CPʰ`, let `a` generate `Ȟ²(X; ℤ)`, let `α ∈ Ȟ²_{S¹}(X; ℤ)` restrict to `a`, and let `c_C t`
be the value of `α` at the points of the component `C` of the fixed set. If `C₀ = {x}` is an
isolated fixed point and `∑ η^{m_i}` is the representation at `x`, then every `m_i` divides
`c_C - c_{C₀}` for some `C ≠ C₀`. -/
theorem exists_component_weight_dvd (x : fixedPoints Circle X)
    (hx : Cech.componentSet (ConnectedComponents.mk x) = {x}) {l : ℕ} {m : Fin l → ℤ}
    (hm : HasNormalRepresentation (x : X) m) (i : Fin l) :
    ∃ C, C ≠ ConnectedComponents.mk x ∧ m i ∣ c C - c (ConnectedComponents.mk x) := by
  have hb := bijective_powers_of_generator one_le_two hP ha
  have : PreconnectedSpace X := connectedSpace_of_projective (p := 2) one_le_two
    ((isTruncatedPolynomial_iff one_le_two).2 ⟨_, bijective_powers_reduce 2 hb⟩)
  have : ConnectedSpace X := { toNonempty := ⟨x⟩ }
  obtain ⟨y, hy, hyx, h₁⟩ := exists_weight_dvd hS hM hb hα x.2 hm i
  refine ⟨ConnectedComponents.mk ⟨y, hy⟩, fun h₂ => hyx ?_, ?_⟩
  · exact congrArg Subtype.val (hx.le (show (⟨y, hy⟩ : fixedPoints Circle X) ∈ _ from h₂))
  · rwa [← hc ⟨y, hy⟩, ← hc x]

end Manifold

end TopComb.BorelCech
