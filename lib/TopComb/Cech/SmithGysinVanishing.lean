module

public import TopComb.Cech.SmithGysin
public import TopComb.Cech.CupProduct
public import TopComb.Cech.GradedFinite

/-!
# Vanishing and finite generation through the Smith–Gysin sequence

Bredon, *Introduction to Compact Transformation Groups*, Proposition III.10.7 (p. 162) and
Theorem III.10.13 (p. 165), in the semifree case. The circle `T` acts semifreely on a paracompact
Hausdorff space `X` with finitistic orbit space `X*`, and `A ⊆ X` is closed and invariant.

* `TopComb.Cech.injective_smithGysinMap₃`: if `Ȟⁱ⁺¹(X, A) = 0`, the map
  `(a, h) ↦ μ^* a − δ h` of the Smith–Gysin sequence (10.6) is injective, hence so is `μ^*`
  (`TopComb.Cech.injective_smithGysinEuler`).
* `TopComb.Cech.restrictMap_eq_zero_of_cup_eq_zero`: the descent along `μ^*`. If `μ^*` is
  injective in degrees `≥ n`, a class of `Ȟʲ(X*, A* ∪ N*)`, `j ≥ n`, whose image in
  `Ȟʲ(B_N, (A* ∪ N*) ∩ B_N)` is killed by a power of the Euler class, restricts to `0` in
  `Ȟʲ(X*, A* ∪ X^T)`; on `B_N = X* ∖ int N*`, `μ^*` is the cup product with the Euler class
  (`TopComb.Cech.smithGysinEuler_restrictMap`). It suffices that `μ^*` is injective in the degrees
  `≥ n` of the parity of `n`, if `j ≡ n (mod 2)`
  (`TopComb.Cech.restrictMap_eq_zero_of_cup_eq_zero_of_parity`).
* `TopComb.Cech.subsingleton_cohomology_orbit_of_vanishing`,
  `TopComb.Cech.subsingleton_cohomology_fixed_of_vanishing`: Proposition III.10.7, semifree case:
  if `Ȟⁱ(X, A; M) = 0` for `i > n`, then `Ȟⁱ(X*, A* ∪ X^T; M) = 0` for `i ≥ n` (the powers of the
  Euler class vanish on the finitistic `B_N`, Lemma III.10.8, and every class of
  `Ȟⁱ(X*, A* ∪ X^T)` comes from some `Ȟⁱ(X*, A* ∪ N*)` by tautness) and `Ȟⁱ(X^T, A^T; M) = 0`
  for `i > n`.
* `TopComb.Cech.cohomologyFG_fixed_of_semifree`,
  `TopComb.Cech.cohomologyFG_orbit_union_of_semifree`,
  `TopComb.Cech.cohomologyFG_orbit_of_semifree`: Theorem III.10.13, semifree case, over a
  Noetherian ring: if `Ȟ*(X, A; M)` is finitely generated, so are `Ȟ*(X^T, A^T; M)`,
  `Ȟ*(X*, A* ∪ X^T; M)` and `Ȟ*(X*, A*; M)`, by descending induction in (10.6) and the exact
  sequence of the triple `(X*, A* ∪ X^T, A*)` with `Ȟ_{X*}(A* ∪ X^T, A*) ≅ Ȟ(X^T, A^T)`.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction CategoryTheory Limits TauCeti TauCeti.MappingCylinder Pointwise

universe u v

namespace TopComb.Cech

section Injective

variable {X : Type u} [TopologicalSpace X] [MulAction Circle X] [ContinuousSMul Circle X]
  [T2Space X] [ParacompactSpace X] [T2Space (orbitRel.Quotient Circle X)]
  [ParacompactSpace (orbitRel.Quotient Circle X)] {R : Type v} [CommRing R]
  (M : ModuleCat.{max u v} R) {A : Set X} (hA : ∀ g : Circle, g • A ⊆ A) (hAc : IsClosed A)
  (ψ : ∀ i : ℕ, cohomology PUnit.{1} (OrbitCyl Circle X)
    (orbitCylAug Circle X ∪ orbitCylOver Circle X A) M (i + 2) ≅
      cohomology PUnit.{1} (orbitRel.Quotient Circle X)
        (orbitMk Circle X '' A ∪ orbitMk Circle X '' fixedPoints Circle X) M i)

/-- **The third map of the Smith–Gysin sequence is injective above the top degree** (Bredon,
p. 163): if `Ȟⁱ⁺¹(X, A; M) = 0`, then `(a, h) ↦ μ^* a − δ h` is injective on
`Ȟⁱ(X*, A* ∪ X^T; M) × Ȟⁱ⁺¹(X^T, A^T; M)`. -/
theorem injective_smithGysinMap₃ {i : ℕ}
    (hX : Subsingleton (cohomology PUnit.{1} X A M (i + 1))) :
    Function.Injective (smithGysinMap₃ M hA hAc ψ i) := by
  refine (injective_iff_map_eq_zero _).2 fun p hp => ?_
  obtain ⟨y, rfl⟩ := ((exact_smithGysin₂ M hA hAc ψ i) p).1 hp
  rw [Subsingleton.elim y 0, map_zero]

theorem smithGysinMap₃_inl (i : ℕ)
    (a : cohomology PUnit.{1} (orbitRel.Quotient Circle X)
      (orbitMk Circle X '' A ∪ orbitMk Circle X '' fixedPoints Circle X) M i) :
    smithGysinMap₃ M hA hAc ψ i (a, 0) = smithGysinEuler M hA ψ i a := by
  change smithGysinEuler M hA ψ i a + (-smithGysinFixedConnecting M hA hAc (i + 1)) 0 = _
  rw [map_zero, add_zero]

include hAc in
/-- **`μ^*` is injective above the top degree** (Bredon, p. 163): if `Ȟⁱ⁺¹(X, A; M) = 0`, then
`μ^* : Ȟⁱ(X*, A* ∪ X^T; M) → Ȟⁱ⁺²(X*, A* ∪ X^T; M)` is injective. -/
theorem injective_smithGysinEuler {i : ℕ}
    (hX : Subsingleton (cohomology PUnit.{1} X A M (i + 1))) :
    Function.Injective (smithGysinEuler M hA ψ i) := by
  intro a b hab
  have h := injective_smithGysinMap₃ M hA hAc ψ hX (a₁ := (a, 0)) (a₂ := (b, 0))
    (by rw [smithGysinMap₃_inl, smithGysinMap₃_inl, hab])
  exact congrArg Prod.fst h

end Injective

section Powers

variable {Z : Type u} [TopologicalSpace Z] {R : Type v} [CommRing R]

/-- **Powers and the cup product with a class of degree `2`**: `eᵏ⁺¹ ∪ y = eᵏ ∪ (e ∪ y)`, the
second cup product being `TopComb.Cech.gysinCup`. -/
theorem cup_cupPow_succ (e : cohomology PUnit.{1} Z ∅ (Smith.fieldCoeff.{v, u} R) 2)
    {M : ModuleCat.{max u v} R} {K : Set Z} (k j m : ℕ) (hm : 2 * (k + 1) + j = m)
    (hm' : 2 * k + (j + 2) = m) (y : cohomology PUnit.{1} Z K M j) :
    cup (Smith.smulPairing R M) (subset_union_right : K ⊆ ∅ ∪ K) hm (cupPow e (k + 1)) y =
      cup (Smith.smulPairing R M) (subset_union_right : K ⊆ ∅ ∪ K) hm' (cupPow e k)
        (gysinCup e M K j y) := by
  rw [cupPow]
  exact cup_assoc (empty_subset _) subset_union_right subset_union_right subset_union_right
    (Smith.smulPairing R _) (Smith.smulPairing R M) (Smith.smulPairing R M)
    (Smith.smulPairing R M) (fun a b c => mul_smul a.down b.down c) rfl hm
    (Nat.add_comm 2 j) hm' _ _ _

end Powers

section Vanishing

variable {X : Type u} [TopologicalSpace X] [MulAction Circle X] [ContinuousSMul Circle X]
  [T2Space X] [ParacompactSpace X] [T2Space (orbitRel.Quotient Circle X)]
  [ParacompactSpace (orbitRel.Quotient Circle X)] {R : Type v} [CommRing R]
  (M : ModuleCat.{max u v} R)
  (hfree : ∀ (g : Circle) (x : X), x ∉ fixedPoints Circle X → g • x = x → g = 1)
  (hB : Finitistic (orbitRel.Quotient Circle X))
  {A : Set X} (hA : ∀ g : Circle, g • A ⊆ A) (hAc : IsClosed A)

/-- **The descent along `μ^*` in one parity** (Bredon, p. 163): if `μ^*` is injective on
`Ȟʲ(X*, A* ∪ X^T; M)` for `j ≥ n`, `j ≡ n (mod 2)`, `N*` is a closed neighbourhood of `X^T` and
`x ∈ Ȟʲ(X*, A* ∪ N*; M)`, `j ≥ n`, `j ≡ n (mod 2)`, has an image `x|` in
`Ȟʲ(B_N, (A* ∪ N*) ∩ B_N; M)` with `eᵏ ∪ x| = 0`, then `x` restricts to `0` in
`Ȟʲ(X*, A* ∪ X^T; M)`. -/
theorem restrictMap_eq_zero_of_cup_eq_zero_of_parity {n : ℕ}
    (hinj : ∀ j, n ≤ j → j % 2 = n % 2 →
      Function.Injective (smithGysinEuler M hA (semifreeThomIso M hfree hB hA hAc) j))
    {N : Set (orbitRel.Quotient Circle X)} (hN : IsClosed N)
    (hFN : orbitMk Circle X '' fixedPoints Circle X ⊆ interior N) (k : ℕ) :
    ∀ (j : ℕ), n ≤ j → j % 2 = n % 2 →
      ∀ (x : cohomology PUnit.{1} (orbitRel.Quotient Circle X) (orbitMk Circle X '' A ∪ N) M j)
        (m : ℕ) (hm : 2 * k + j = m),
      cup (Smith.smulPairing R M) subset_union_right hm
          (cupPow (eulerClass (thomClass R (outsidePart_free hfree hFN)
            (finitistic_outsidePart hB N))) k)
          ((cohomologyMap .rel M j (outsideBase N).continuous (punit_equivariant _)
            (subset_rfl : outsideBase N ⁻¹' (orbitMk Circle X '' A ∪ N) ⊆ _)).hom x) = 0 →
        (restrictMap M j (union_subset_union_right _ (hFN.trans interior_subset))).hom x =
          0 := by
  induction k with
  | zero =>
    intro j _ _ x m hm h
    obtain rfl : j = m := by omega
    have h' := (one_cup ((cohomologyMap .rel M j (outsideBase N).continuous
      (punit_equivariant _)
      (subset_rfl : outsideBase N ⁻¹' (orbitMk Circle X '' A ∪ N) ⊆ _)).hom x)).symm.trans h
    have hx : x = 0 := (bijective_outsideBase M j hN (isClosed_orbitMk_image_union hA hAc hN)
      subset_union_right).1 (h'.trans (map_zero _).symm)
    rw [hx, map_zero]
  | succ k ih =>
    intro j hj hjp x m hm h
    set e := eulerClass (thomClass R (outsidePart_free hfree hFN) (finitistic_outsidePart hB N))
    obtain ⟨y, hy⟩ := (bijective_outsideBase M (j + 2) hN
      (isClosed_orbitMk_image_union hA hAc hN) subset_union_right).2
      (gysinCup e M _ j ((cohomologyMap .rel M j (outsideBase N).continuous (punit_equivariant _)
        (subset_rfl : outsideBase N ⁻¹' (orbitMk Circle X '' A ∪ N) ⊆ _)).hom x))
    have hm' : 2 * k + (j + 2) = m := by omega
    rw [cup_cupPow_succ e k j m hm hm', ← hy] at h
    have hy0 := ih (j + 2) (by omega) (by omega) y m hm' h
    have hμ := smithGysinEuler_restrictMap M hfree hB hA hAc hN hFN j x y hy
    rw [hy0] at hμ
    exact hinj j hj hjp (hμ.trans (map_zero _).symm)

include hfree hB hA hAc in
/-- **Vanishing of `Ȟ(X*, A* ∪ X^T)` in one parity from the injectivity of `μ^*`** (Bredon,
p. 163): if `μ^*` is injective on `Ȟʲ(X*, A* ∪ X^T; M)` for all `j ≥ n` with `j ≡ n (mod 2)`,
then `Ȟʲ(X*, A* ∪ X^T; M) = 0` for these `j`. -/
theorem subsingleton_cohomology_orbit_of_injective_of_parity {n : ℕ}
    (hinj : ∀ j, n ≤ j → j % 2 = n % 2 →
      Function.Injective (smithGysinEuler M hA (semifreeThomIso M hfree hB hA hAc) j))
    (j : ℕ) (hj : n ≤ j) (hjp : j % 2 = n % 2) :
    Subsingleton (cohomology PUnit.{1} (orbitRel.Quotient Circle X)
      (orbitMk Circle X '' A ∪ orbitMk Circle X '' fixedPoints Circle X) M j) := by
  suffices h : ∀ x : cohomology PUnit.{1} (orbitRel.Quotient Circle X)
      (orbitMk Circle X '' A ∪ orbitMk Circle X '' fixedPoints Circle X) M j, x = 0 from
    ⟨fun x y => (h x).trans (h y).symm⟩
  intro x
  obtain ⟨N, hN, y, rfl⟩ := (tautSystem_union (orbitMk Circle X '' A)
    (orbitMk Circle X '' fixedPoints Circle X)).exists_restrictMap_eq M j x
  have hFN : orbitMk Circle X '' fixedPoints Circle X ⊆ interior N :=
    subset_interior_iff_mem_nhdsSet.2 hN.2
  obtain ⟨K, hK⟩ := cupPow_cup_eq_zero (finitistic_outsidePart hB N) two_pos
    (eulerClass (thomClass R (outsidePart_free hfree hFN) (finitistic_outsidePart hB N)))
    ((cohomologyMap .rel M j (outsideBase N).continuous (punit_equivariant _)
      (subset_rfl : outsideBase N ⁻¹' (orbitMk Circle X '' A ∪ N) ⊆ _)).hom y)
  exact restrictMap_eq_zero_of_cup_eq_zero_of_parity M hfree hB hA hAc hinj hN.1 hFN K j hj hjp
    y _ rfl (hK K le_rfl)

/-- **The descent along `μ^*`** (Bredon, p. 163): if `μ^*` is injective on
`Ȟʲ(X*, A* ∪ X^T; M)` for `j ≥ n`, `N*` is a closed neighbourhood of `X^T` and
`x ∈ Ȟʲ(X*, A* ∪ N*; M)`, `j ≥ n`, has an image `x|` in `Ȟʲ(B_N, (A* ∪ N*) ∩ B_N; M)` with
`eᵏ ∪ x| = 0`, `e` the Euler class of the free part over `B_N = X* ∖ int N*`, then `x` restricts
to `0` in `Ȟʲ(X*, A* ∪ X^T; M)`. -/
theorem restrictMap_eq_zero_of_cup_eq_zero {n : ℕ}
    (hinj : ∀ j, n ≤ j →
      Function.Injective (smithGysinEuler M hA (semifreeThomIso M hfree hB hA hAc) j))
    {N : Set (orbitRel.Quotient Circle X)} (hN : IsClosed N)
    (hFN : orbitMk Circle X '' fixedPoints Circle X ⊆ interior N) (k : ℕ) :
    ∀ (j : ℕ), n ≤ j →
      ∀ (x : cohomology PUnit.{1} (orbitRel.Quotient Circle X) (orbitMk Circle X '' A ∪ N) M j)
        (m : ℕ) (hm : 2 * k + j = m),
      cup (Smith.smulPairing R M) subset_union_right hm
          (cupPow (eulerClass (thomClass R (outsidePart_free hfree hFN)
            (finitistic_outsidePart hB N))) k)
          ((cohomologyMap .rel M j (outsideBase N).continuous (punit_equivariant _)
            (subset_rfl : outsideBase N ⁻¹' (orbitMk Circle X '' A ∪ N) ⊆ _)).hom x) = 0 →
        (restrictMap M j (union_subset_union_right _ (hFN.trans interior_subset))).hom x =
          0 :=
  fun j hj => restrictMap_eq_zero_of_cup_eq_zero_of_parity M hfree hB hA hAc
    (fun i hi _ => hinj i (hj.trans hi)) hN hFN k j le_rfl rfl

include hfree hB hA hAc in
/-- **Vanishing of `Ȟ(X*, A* ∪ X^T)` from the injectivity of `μ^*`** (Bredon, p. 163): if `μ^*`
is injective on `Ȟʲ(X*, A* ∪ X^T; M)` for all `j ≥ n`, then `Ȟʲ(X*, A* ∪ X^T; M) = 0` for
`j ≥ n`. -/
theorem subsingleton_cohomology_orbit_of_injective {n : ℕ}
    (hinj : ∀ j, n ≤ j →
      Function.Injective (smithGysinEuler M hA (semifreeThomIso M hfree hB hA hAc) j))
    (j : ℕ) (hj : n ≤ j) :
    Subsingleton (cohomology PUnit.{1} (orbitRel.Quotient Circle X)
      (orbitMk Circle X '' A ∪ orbitMk Circle X '' fixedPoints Circle X) M j) :=
  subsingleton_cohomology_orbit_of_injective_of_parity M hfree hB hA hAc
    (fun i hi _ => hinj i (hj.trans hi)) j le_rfl rfl

include hfree hB hA hAc in
/-- **Proposition III.10.7, semifree case, the orbit space** (Bredon, *Introduction to Compact
Transformation Groups*, Proposition III.10.7, p. 162): for a semifree action of the circle on a
paracompact Hausdorff space `X` with finitistic orbit space `X*` and a closed invariant `A ⊆ X`,
if `Ȟⁱ(X, A; M) = 0` for all `i > n`, then `Ȟⁱ(X*, A* ∪ X^T; M) = 0` for all `i ≥ n`. -/
theorem subsingleton_cohomology_orbit_of_vanishing {n : ℕ}
    (hX : ∀ i, n < i → Subsingleton (cohomology PUnit.{1} X A M i)) (i : ℕ) (hi : n ≤ i) :
    Subsingleton (cohomology PUnit.{1} (orbitRel.Quotient Circle X)
      (orbitMk Circle X '' A ∪ orbitMk Circle X '' fixedPoints Circle X) M i) :=
  subsingleton_cohomology_orbit_of_injective M hfree hB hA hAc
    (fun j hj => injective_smithGysinEuler M hA hAc _ (hX (j + 1) (by omega))) i hi

include hfree hB hA hAc in
/-- **Proposition III.10.7, semifree case, the fixed set** (Bredon, *Introduction to Compact
Transformation Groups*, Proposition III.10.7, p. 162): for a semifree action of the circle on a
paracompact Hausdorff space `X` with finitistic orbit space `X*` and a closed invariant `A ⊆ X`,
if `Ȟⁱ(X, A; M) = 0` for all `i > n`, then `Ȟⁱ(X^T, A^T; M) = 0` for all `i > n`. -/
theorem subsingleton_cohomology_fixed_of_vanishing {n : ℕ}
    (hX : ∀ i, n < i → Subsingleton (cohomology PUnit.{1} X A M i)) (i : ℕ) (hi : n < i) :
    Subsingleton (cohomology PUnit.{1} (fixedPoints Circle X) (Subtype.val ⁻¹' A) M i) := by
  obtain ⟨i, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  have hO := subsingleton_cohomology_orbit_of_vanishing M hfree hB hA hAc hX (i + 2) (by omega)
  refine ⟨fun h h' => ?_⟩
  have := injective_smithGysinMap₃ M hA hAc (semifreeThomIso M hfree hB hA hAc)
    (hX (i + 1) (by omega)) (a₁ := (0, h)) (a₂ := (0, h')) (Subsingleton.elim _ _)
  exact congrArg Prod.snd this

end Vanishing

section Finite

variable {X : Type u} [TopologicalSpace X] [MulAction Circle X] [ContinuousSMul Circle X]
  [T2Space X] [ParacompactSpace X] [T2Space (orbitRel.Quotient Circle X)]
  [ParacompactSpace (orbitRel.Quotient Circle X)] {R : Type v} [CommRing R]
  [IsNoetherianRing R] (M : ModuleCat.{max u v} R)
  (hfree : ∀ (g : Circle) (x : X), x ∉ fixedPoints Circle X → g • x = x → g = 1)
  (hB : Finitistic (orbitRel.Quotient Circle X))
  {A : Set X} (hA : ∀ g : Circle, g • A ⊆ A) (hAc : IsClosed A)

include hfree hB hA hAc in
/-- **Descending finite generation in the Smith–Gysin sequence**: if every `Ȟⁱ(X, A; M)` is
finitely generated and `Ȟⁱ⁺²(X*, A* ∪ X^T; M)` is finitely generated, so are
`Ȟⁱ(X*, A* ∪ X^T; M)` and `Ȟⁱ⁺¹(X^T, A^T; M)`. -/
theorem module_finite_smithGysin_step
    (hf : ∀ i, Module.Finite R (cohomology PUnit.{1} X A M i)) (i : ℕ)
    [Module.Finite R (cohomology PUnit.{1} (orbitRel.Quotient Circle X)
      (orbitMk Circle X '' A ∪ orbitMk Circle X '' fixedPoints Circle X) M (i + 2))] :
    Module.Finite R (cohomology PUnit.{1} (orbitRel.Quotient Circle X)
        (orbitMk Circle X '' A ∪ orbitMk Circle X '' fixedPoints Circle X) M i) ∧
      Module.Finite R (cohomology PUnit.{1} (fixedPoints Circle X) (Subtype.val ⁻¹' A) M
        (i + 1)) := by
  have := hf (i + 1)
  have hP := module_finite_of_exact
    (f := smithGysinMap₂ M hA hAc (semifreeThomIso M hfree hB hA hAc) i)
    (g := smithGysinMap₃ M hA hAc (semifreeThomIso M hfree hB hA hAc) i)
    (exact_smithGysin₂ M hA hAc (semifreeThomIso M hfree hB hA hAc) i)
  exact ⟨Module.Finite.of_surjective (LinearMap.fst R _ (cohomology PUnit.{1}
      (fixedPoints Circle X) (Subtype.val ⁻¹' A) M (i + 1))) LinearMap.fst_surjective,
    Module.Finite.of_surjective (LinearMap.snd R (cohomology PUnit.{1}
      (orbitRel.Quotient Circle X)
      (orbitMk Circle X '' A ∪ orbitMk Circle X '' fixedPoints Circle X) M i) _)
      LinearMap.snd_surjective⟩

include hfree hB hA hAc in
/-- **Theorem III.10.13, semifree case, `Ȟ*(X*, A* ∪ X^T)`** (Bredon, *Introduction to Compact
Transformation Groups*, Theorem III.10.13, p. 165): for a semifree action of the circle on a
paracompact Hausdorff space `X` with finitistic orbit space `X*`, a closed invariant `A ⊆ X` and
coefficients in a module `M` over a Noetherian ring, if `Ȟ*(X, A; M)` is finitely generated, so is
`Ȟ*(X*, A* ∪ X^T; M)`. -/
theorem cohomologyFG_orbit_union_of_semifree (h : CohomologyFG X A M) :
    CohomologyFG (orbitRel.Quotient Circle X)
      (orbitMk Circle X '' A ∪ orbitMk Circle X '' fixedPoints Circle X) M := by
  obtain ⟨hf, n, hn⟩ := h
  have hO := subsingleton_cohomology_orbit_of_vanishing M hfree hB hA hAc hn
  refine ⟨fun i => ?_, n, fun i hi => hO i hi.le⟩
  suffices H : ∀ k i, n ≤ i + k → Module.Finite R (cohomology PUnit.{1}
      (orbitRel.Quotient Circle X)
      (orbitMk Circle X '' A ∪ orbitMk Circle X '' fixedPoints Circle X) M i) from
    H n i (Nat.le_add_left n i)
  intro k
  induction k with
  | zero =>
    intro i hi
    have := hO i hi
    infer_instance
  | succ k ih =>
    intro i hi
    have := ih (i + 2) (by omega)
    exact (module_finite_smithGysin_step M hfree hB hA hAc hf i).1

include hfree hB hA hAc in
/-- **Theorem III.10.13, semifree case, the fixed set** (Bredon, *Introduction to Compact
Transformation Groups*, Theorem III.10.13, p. 165): for a semifree action of the circle on a
paracompact Hausdorff space `X` with finitistic orbit space `X*`, a closed invariant `A ⊆ X` and
coefficients in a module `M` over a Noetherian ring, if `Ȟ*(X, A; M)` is finitely generated, so is
`Ȟ*(X^T, A^T; M)`. -/
theorem cohomologyFG_fixed_of_semifree (h : CohomologyFG X A M) :
    CohomologyFG (fixedPoints Circle X) (Subtype.val ⁻¹' A) M := by
  have hO := cohomologyFG_orbit_union_of_semifree M hfree hB hA hAc h
  obtain ⟨hf, n, hn⟩ := h
  refine ⟨fun i => ?_, n, subsingleton_cohomology_fixed_of_vanishing M hfree hB hA hAc hn⟩
  cases i with
  | zero =>
    have := hf 0
    have := hO.1 1
    exact module_finite_of_exact (exact_smithGysinRestrict_fixedConnecting_zero M hA hAc
      (subsingleton_cohomology_orbitCylAug_union M hfree hB hA hAc (k := 1) (by norm_num)))
  | succ i =>
    have := hO.1 (i + 2)
    exact (module_finite_smithGysin_step M hfree hB hA hAc hf i).2

/-- **`Ȟⁿ_{X*}(A* ∪ X^T, A*) ≅ Ȟⁿ(X^T, A^T)`** for the circle: the fixed set embeds as a closed
subspace of `X*`, and the map `x ↦ π x` induces the isomorphism. -/
def orbitFixedTripleEquiv (n : ℕ) :
    cohomology PUnit.{1} (fixedPoints Circle X) (Subtype.val ⁻¹' A) M n ≃ₗ[R]
      cohomologyIn PUnit.{1} (orbitRel.Quotient Circle X)
        (subset_union_left : orbitMk Circle X '' A ⊆
          orbitMk Circle X '' A ∪ orbitMk Circle X '' fixedPoints Circle X) M n :=
  have hc : Continuous fun x : fixedPoints Circle X => orbitMk Circle X x :=
    (orbitMk Circle X).continuous.comp continuous_subtype_val
  have hSi : univ ⊆ (fun x : fixedPoints Circle X => orbitMk Circle X x) ⁻¹'
      (orbitMk Circle X '' A ∪ orbitMk Circle X '' fixedPoints Circle X) :=
    fun x _ => Or.inr ⟨x.1, x.2, rfl⟩
  have hBi : (Subtype.val ⁻¹' A : Set (fixedPoints Circle X)) ⊆
      (fun x : fixedPoints Circle X => orbitMk Circle X x) ⁻¹' (orbitMk Circle X '' A) :=
    fun x hx => ⟨x.1, hx, rfl⟩
  haveI := isIso_cohomologyToIn_univ PUnit.{1} .rel M n
    (Subtype.val ⁻¹' A : Set (fixedPoints Circle X))
  haveI := isIso_cohomologyInMap_orbitMk_fixedPoints (G := Circle) M n
    isClosedMap_orbitMk_circle hA hAc
    (S := orbitMk Circle X '' A ∪ orbitMk Circle X '' fixedPoints Circle X)
    (B := orbitMk Circle X '' A) (union_comm _ _) rfl subset_union_left hc hSi hBi
  (asIso (cohomologyToIn PUnit.{1} .rel (subset_univ (Subtype.val ⁻¹' A)) M n) ≪≫
    (asIso (cohomologyInMap (G := PUnit.{1}) .rel M n hc (fun _ _ => rfl)
      (subset_univ _) subset_union_left hSi hBi)).symm).toLinearEquiv

include hfree hB hA hAc in
/-- **Theorem III.10.13, semifree case, the orbit space** (Bredon, *Introduction to Compact
Transformation Groups*, Theorem III.10.13, p. 165): for a semifree action of the circle on a
paracompact Hausdorff space `X` with finitistic orbit space `X*`, a closed invariant `A ⊆ X` and
coefficients in a module `M` over a Noetherian ring, if `Ȟ*(X, A; M)` is finitely generated, so is
`Ȟ*(X*, A*; M)`, by the exact sequence of the triple `(X*, A* ∪ X^T, A*)`. -/
theorem cohomologyFG_orbit_of_semifree (h : CohomologyFG X A M) :
    CohomologyFG (orbitRel.Quotient Circle X) (orbitMk Circle X '' A) M :=
  CohomologyFG.of_triple_middle subset_union_left
    (cohomologyFG_orbit_union_of_semifree M hfree hB hA hAc h)
    ((cohomologyFG_fixed_of_semifree M hfree hB hA hAc h).of_linearEquiv
      (orbitFixedTripleEquiv M hA hAc))

end Finite

end TopComb.Cech
