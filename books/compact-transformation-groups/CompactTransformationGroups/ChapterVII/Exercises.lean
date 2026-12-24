module

public import TopComb.CechBorel.FixedPointExercises.CayleyPlanes
public import TopComb.CechBorel.FixedPointExercises.FreeInvolutionForms
public import TopComb.CechBorel.FixedPointExercises.QuaternionicPlanes
public import TopComb.CechBorel.FixedPointExercises.SemifreeProjectiveActions
public import TopComb.CechBorel.FixedPointExercises.SphereProductProjective
public import TopComb.CechBorel.FixedPointExercises.SwappedSphereProducts
public import TopComb.CechBorel.FixedPointExercises.TwoCellExamples

/-!
# Chapter VII: exercises

Bredon, *Introduction to Compact Transformation Groups*, Exercises for Chapter VII (pp. 428–431).
Spaces with a group action are paracompact Hausdorff, and "finitistic" is `TopComb.Cech.Finitistic`.

* `X ∼_p Pʰ(n)` is `IsCohomologyProjectiveSpace (ZMod p) X h n`, as in
  `CompactTransformationGroups.ChapterVII.ProjectiveSpaces`; it is `ℚPʰ` for `n = 4`, `ℂPʰ` for
  `n = 2`, and the Cayley projective plane for `h = 2`, `n = 8`.
* `X ∼₂ Sⁿ × Sᵐ` is `IsCohomologySphereProduct (ZMod 2) X n m`.
* A component of the fixed set `F` is an element `C` of `ConnectedComponents F`, and
  `componentSet C` is the subspace of its points.
* `Y` is acyclic over `ℤ_p` if `IsModCohomologyDisk p Y ∅ 0`, and `Y ∼_p S^q` is
  `IsModCohomologySphere p Y q`. A disjoint union is given by an open and closed set `D` and `Dᶜ`.
* "`Ȟ^*(X; ℤ₂) ≈ H^*(Sᵃ ∨ Sᵇ; ℤ₂)` additively" is expressed by the ranks: the rank of `Ȟⁱ(X; ℤ₂)`
  is `[i = 0] + [i = a] + [i = b]`.
* `X ∼_ℤ Sᵃ ∨ Sᵇ` is `IsIntCohomologyWedge X a b`: the group `Ȟⁱ(X; ℤ)` is free of rank
  `[i = 0] + [i = a] + [i = b]`, and products of classes of positive degree are zero.
  `SphereWedge a b` is the space `Sᵃ ∨ Sᵇ`, and `ℂP²` is `TauCeti.ComplexProjectiveSpace 2`.
* `UnitSphere N`, `flipSphere u`, `fixedInclusion h` and `MapCone φ` are as in
  `CompactTransformationGroups.ChapterVII.InvolutionsSquares`; the condition on the class `[φ]` in
  the stable stem of dimension `r` is expressed by `Sqʳ⁺¹ ≠ 0` on the mapping cone of `φ`.
* The intersection form of Exercise 16 on `H₂ₙ(M; ℤ)` is, by Poincaré duality, the form
  `ε(x ∪ y)` on `Ȟ²ⁿ(M; ℤ)`, where `ε : Ȟ⁴ⁿ(M; ℤ) → ℤ` is the evaluation on the fundamental class;
  `involutionForm` is `⟨x, y⟩ = ε(x ∪ T^*y)`. That `T` preserves the orientation means `ε T^* = ε`.
* `P¹` is the reduced power, written in the ring `Ȟ^*(X; ℤ_p)` as `ringPower 1`.
* The cohomology ring over `ℤ₂` of a product of `m` copies of `Sⁿ`, `n ≥ 1`, is
  `ℤ₂[e₁, …, e_m]/(e₁², …, e_m²)`, the exterior algebra over `ℤ₂` on generators of degree `n`; it is
  expressed by `IsOddSphereProduct (ZMod 2) X fun _ : Fin m => n`, for even and for odd `n`.

The results:

* Exercise 1: `exercise_VII_1`, for the spaces `X ∼₅ P²(8)` with `P¹ ≠ 0` on `Ȟ⁸(X; ℤ₅)`. For the
  Cayley projective plane itself see `exercise_VII_1_cayley_plane` in `ChapterVII/Examples.lean`.
* Exercise 2: `exercise_VII_2`.
* Exercise 3: `exercise_VII_3`.
* Exercise 4: `exercise_VII_4`.
* Exercise 5: `exercise_VII_5`.
* Exercise 6: `exercise_VII_6`.
* Exercise 7: `exercise_VII_7`.
* Exercise 10: `exercise_VII_10`.
* Exercise 11: `exercise_VII_11`.
* Exercise 12: `exercise_VII_12` and `exercise_VII_12_homotopy_type`.
* Exercise 15: `exercise_VII_15`, for semifree actions which have a fixed point if `n` is odd;
  `exercise_VII_15_free` is a free action on `ℝP²ᵐ⁺¹`.
* Exercise 16: `exercise_VII_16`, for involutions that preserve the orientation, and
  `exercise_VII_16_reversing`, for involutions that reverse it.
-/

@[expose] public section

noncomputable section

open CategoryTheory MulAction TopComb TopComb.Cech TopComb.CechBorel Module Set
open scoped Pointwise

namespace CompactTransformationGroups

universe u

section Projective

variable {G : Type} [Group G] {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X]
  [MulAction G X] [ContinuousConstSMul G X]

attribute [local instance] fact_prime_five in
/-- **Exercise VII.1** (p. 428), for a space with the cohomology of the Cayley projective plane. Let
`G = ℤ₅` act on the finitistic space `X ∼₅ P²(8)` with `P¹ ≠ 0` on `Ȟ⁸(X; ℤ₅)`. Then `F` has at most
two components. The exercise is about `X = Cay P²`; the two properties of `Cay P²` that enter are
the hypotheses `hP` and `hS`. -/
theorem exercise_VII_1 (hG : Nat.card G = 5) (hX : Finitistic X)
    (hP : IsCohomologyProjectiveSpace (ZMod 5) X 2 8)
    (hS : ∃ x : CohomologyGroup (ZMod 5) X 8,
      Cech.ringPower 1 (DirectSum.of (CohomologyGroup (ZMod 5) X) 8 x) ≠ 0) :
    Finite (ConnectedComponents (fixedPoints G X)) ∧
      Nat.card (ConnectedComponents (fixedPoints G X)) ≤ 2 :=
  card_components_cayleyPlane_five hG hX hP hS

/-- **Exercise VII.2** (p. 428). Let `ℤ₃` act on the finitistic space `X ∼₃ ℚP²` with fixed set
`F ∼₃ ℂP²`. If the operation `P¹` is trivial on `Ȟ^*(X; ℤ₃)`, then the restriction
`Ȟ⁴(X; ℤ₃) → Ȟ⁴(F; ℤ₃)` is trivial. -/
theorem exercise_VII_2 (hG : Nat.card G = 3) (hX : Finitistic X)
    (hP : IsCohomologyProjectiveSpace (ZMod 3) X 2 4)
    (hF : IsCohomologyProjectiveSpace (ZMod 3) (fixedPoints G X) 2 2)
    (hS : ∀ x : CohomologyRing (ZMod 3) X, Cech.ringPower 1 x = 0)
    (x : CohomologyGroup (ZMod 3) X 4) :
    groupMap (R := ZMod 3)
      (continuous_subtype_val : Continuous (Subtype.val : fixedPoints G X → X)) 4 x = 0 :=
  groupMap_four_eq_zero_of_ringPower_eq_zero hG hX le_rfl hP (fun _ => hS _) one_le_two hF x

/-- **Exercise VII.4** (p. 429). Let `p` be an odd prime and let `ℤ_p` act on the finitistic space
`X ∼_p ℚPʰ`. If `F` has exactly `(p + 1) / 2` components, then `F₀ ∼_p ℚPᵏ` for some component `F₀`
of `F` and some `k ≥ 0`. -/
theorem exercise_VII_4 {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (hG : Nat.card G = p)
    (hX : Finitistic X) {h : ℕ} (hP : IsCohomologyProjectiveSpace (ZMod p) X h 4)
    (hF : Nat.card (ConnectedComponents (fixedPoints G X)) = (p + 1) / 2) :
    ∃ (F₀ : ConnectedComponents (fixedPoints G X)) (k : ℕ),
      IsCohomologyProjectiveSpace (ZMod p) (componentSet F₀) k 4 :=
  exists_quaternionic_component hp hG hX hP hF

/-- **Exercise VII.10** (p. 429). Let `G = ℤ₃` act on the finitistic space `X ∼₃ Cay P²`. If `F` is
not connected, then either `F ∼₃` three points, or `F ∼₃` the disjoint union of a point and `S⁶`. -/
theorem exercise_VII_10 (hG : Nat.card G = 3) (hX : Finitistic X)
    (hP : IsCohomologyProjectiveSpace (ZMod 3) X 2 8)
    (hF : ¬ PreconnectedSpace (fixedPoints G X)) :
    (Nat.card (ConnectedComponents (fixedPoints G X)) = 3 ∧
      ∀ C : ConnectedComponents (fixedPoints G X), IsClopen (componentSet C) ∧
        IsModCohomologyDisk 3 (componentSet C) ∅ 0) ∨
    ∃ D : Set (fixedPoints G X), IsClopen D ∧ IsModCohomologyDisk 3 ↥Dᶜ ∅ 0 ∧
      IsModCohomologySphere 3 D 6 :=
  fixedPoints_cayleyPlane_three hG hX hP hF

end Projective

section Involutions

variable {G : Type} [Group G] {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X]
  [MulAction G X] [ContinuousConstSMul G X]

/-- **Exercise VII.5** (p. 429). Let `ℤ₂` act on the finitistic space `X ∼₂ Sⁿ × Sᵐ` with fixed set
`F ∼₂ P³(q)`, `q ≥ 1`. Then `n > q`, and if `n < 2q`, then `2q ≤ m < 3q`. The condition `n ≤ m` of
the book is not used. -/
theorem exercise_VII_5 (hG : Nat.card G = 2) (hX : Finitistic X) {n m q : ℕ} (hq : 1 ≤ q)
    (h : IsCohomologySphereProduct (ZMod 2) X n m)
    (hF : IsCohomologyProjectiveSpace (ZMod 2) (fixedPoints G X) 3 q) :
    q < n ∧ (n < 2 * q → 2 * q ≤ m ∧ m < 3 * q) :=
  degrees_of_fixedPoints_projective_three hG hX hq h hF

/-- **Exercise VII.6** (p. 429). Let `X` be a finitistic space with the cohomology ring over `ℤ₂` of
a product of `2k` copies of `Sⁿ`. If `G = ℤ₂` acts on `X` such that the invariants of `Ȟⁿ(X; ℤ₂)`
have rank `k`, then `X^G` is not empty and has the cohomology ring over `ℤ₂` of a product of `k`
copies of `Sⁿ`. The invariants are the classes `x` with `g^*x = x` for all `g ∈ G`. -/
theorem exercise_VII_6 (hG : Nat.card G = 2) (hX : Finitistic X) {k n : ℕ} (hn : 1 ≤ n)
    (hS : IsOddSphereProduct (ZMod 2) X fun _ : Fin (2 * k) => n)
    (hk : finrank (ZMod 2) ↥(⨅ g : G, LinearMap.eqLocus (groupMap (R := ZMod 2)
      (continuous_const_smul g : Continuous fun x : X => g • x) n) LinearMap.id) = k) :
    (fixedPoints G X).Nonempty ∧
      IsOddSphereProduct (ZMod 2) (fixedPoints G X) fun _ : Fin k => n := by
  have : Finite G := Nat.finite_of_card_ne_zero (hG ▸ two_ne_zero)
  have : Nontrivial G := Finite.one_lt_card_iff_nontrivial.1 (hG ▸ one_lt_two)
  obtain ⟨T, hT⟩ := exists_ne (1 : G)
  rw [iInf_eqLocus_eq_ker hG hT] at hk
  rw [two_mul] at hS
  exact isSphereProduct_fixedPoints_of_finrank_invariants hG hT hX hn hS hk

/-- **Exercise VII.11** (p. 429). Suppose that `ℤ₂` acts on the finitistic space `X` with fixed set
`F`, and that additively `Ȟ^*(X; ℤ₂) ≈ H^*(Sⁿ ∨ Sⁿ⁺ᵏ; ℤ₂)` and
`Ȟ^*(F; ℤ₂) ≈ H^*(S^q ∨ S^{q+r}; ℤ₂)`, where `q ≤ n < q + r ≤ n + k`. If `r < k`, then
`Sqʳ : Ȟ^q(F; ℤ₂) → Ȟ^{q+r}(F; ℤ₂)` is trivial. If `r = k`, then `Sqʳ` is trivial on `Ȟ^q(F; ℤ₂)` if
and only if `Sqᵏ : Ȟⁿ(X; ℤ₂) → Ȟⁿ⁺ᵏ(X; ℤ₂)` is trivial. -/
theorem exercise_VII_11 (hG : Nat.card G = 2) (hX : Finitistic X) {n k q r : ℕ}
    (hr : ∀ i, rankENat (ZMod 2) (CohomologyGroup (ZMod 2) X i) = (((if i = 0 then 1 else 0) +
      ((if i = n then 1 else 0) + if i = n + k then 1 else 0) : ℕ) : ℕ∞))
    (hF : ∀ i, rankENat (ZMod 2) (CohomologyGroup (ZMod 2) (fixedPoints G X) i) =
      (((if i = 0 then 1 else 0) + ((if i = q then 1 else 0) + if i = q + r then 1 else 0) : ℕ) :
        ℕ∞))
    (h₀ : q ≤ n) (h₁ : n < q + r) (h₂ : q + r ≤ n + k) :
    (r < k → Cech.sq (∅ : Set (fixedPoints G X)) r q (q + r) (Nat.add_comm r q) = 0) ∧
      (r = k → (Cech.sq (∅ : Set (fixedPoints G X)) r q (q + r) (Nat.add_comm r q) = 0 ↔
        Cech.sq (∅ : Set X) k n (n + k) (Nat.add_comm k n) = 0)) :=
  ⟨sq_fixed_eq_zero_of_lt hG hX hr hF h₀ h₁ h₂, sq_fixed_eq_zero_iff hG hX hr hF h₀ h₁ h₂⟩

end Involutions

section Maps

/-- **Exercise VII.7** (p. 429). Let `r` be `1`, `3` or `7`, let `φ : (Sᵐ⁺ʳ, T_u) → (Sᵐ, T_w)` be
equivariant and suppose that `Sqʳ⁺¹` is nonzero on `Ȟᵐ` of the mapping cone of `φ` (in the book:
`[φ] ∈ π_rˢ` is an odd multiple of a generator). If `u ≤ r`, so that `u = w`, then `Sqʳ⁺¹` is
nonzero on `Ȟᵈ`, `d = m - w`, of the mapping cone of the restriction `φ^G : Sᵈ⁺ʳ → Sᵈ` to the fixed
point sets (in the book: `[φ^G] ∈ π_rˢ` is an odd multiple of a generator). The proof does not use
the values of `r`. -/
theorem exercise_VII_7 {m r u w : ℕ} (hu : u ≤ r) (hw : w ≤ m + 1)
    (φ : C(UnitSphere (m + (r + 1)), UnitSphere (m + 1)))
    (hφ : ∀ x, φ (flipSphere u x) = flipSphere w (φ x))
    (hSq : Cech.sq (∅ : Set (MapCone φ)) (r + 1) m (m + (r + 1)) (Nat.add_comm (r + 1) m) ≠ 0) :
    u = w ∧ ∃ (d : ℕ) (hu' : u + (d + (r + 1)) = m + (r + 1)) (hw' : w + (d + 1) = m + 1)
      (ψ : C(UnitSphere (d + (r + 1)), UnitSphere (d + 1))),
      (∀ x, φ (fixedInclusion hu' x) = fixedInclusion hw' (ψ x)) ∧
        Cech.sq (∅ : Set (MapCone ψ)) (r + 1) d (d + (r + 1)) (Nat.add_comm (r + 1) d) ≠ 0 :=
  involution_sphereMap_eq (Nat.lt_succ_of_le hu) hw φ hφ hSq

end Maps

section Examples

/-- **Exercise VII.3** (p. 429). There is a semifree action of `S¹` on a compact Hausdorff space `X`
with the integral cohomology ring of `S⁴ ∨ S⁶` and with fixed set homeomorphic to `ℂP²`. The space
is the join `S¹ * ℂP²`. -/
theorem exercise_VII_3 : ∃ (X : Type) (_ : TopologicalSpace X) (_ : CompactSpace X)
    (_ : T2Space X) (_ : MulAction Circle X) (_ : ContinuousSMul Circle X),
    IsIntCohomologyWedge X 4 6 ∧ (∀ x ∉ fixedPoints Circle X, ∀ g : Circle, g • x = x → g = 1) ∧
      Nonempty (fixedPoints Circle X ≃ₜ TauCeti.ComplexProjectiveSpace 2) :=
  exists_circle_wedge_four_six

/-- **Exercise VII.12, the construction** (p. 430). There is a compact Hausdorff space
`X ∼_ℤ S³ ∨ S⁵` with an involution `T` whose fixed set is homeomorphic to `ℂP²`. The space is the
suspension of `ℂP²`. -/
theorem exercise_VII_12 : ∃ (X : Type) (_ : TopologicalSpace X) (_ : CompactSpace X)
    (_ : T2Space X) (T : X → X), Continuous T ∧ Function.Involutive T ∧
      IsIntCohomologyWedge X 3 5 ∧ Nonempty ({x | T x = x} ≃ₜ TauCeti.ComplexProjectiveSpace 2) :=
  exists_involution_wedge_three_five

/-- **Exercise VII.12, the homotopy type** (p. 430). A compact Hausdorff space `X ∼_ℤ S³ ∨ S⁵` with
an involution whose fixed set is homeomorphic to `ℂP²` does not have the homotopy type of
`S³ ∨ S⁵`. -/
theorem exercise_VII_12_homotopy_type {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {T : X → X} (hT : Continuous T) (hT' : Function.Involutive T)
    (hX : IsIntCohomologyWedge X 3 5)
    (hF : Nonempty ({x | T x = x} ≃ₜ TauCeti.ComplexProjectiveSpace 2)) :
    ¬ Nonempty (ContinuousMap.HomotopyEquiv X (SphereWedge 3 5)) :=
  not_homotopyEquiv_wedge_three_five hT hT' hX hF

end Examples

section Manifolds

/-- **Exercise VII.15** (p. 430). A semifree action of `S¹` on `ℝPⁿ` is trivial if it has a fixed
point; for even `n` every semifree action is trivial, and the hypothesis `hF` is not needed. For odd
`n` the group `S¹ ≅ S¹/{±1}` acts freely on `ℝPⁿ`, by multiplication on the unit sphere of
`ℂ^{(n+1)/2}`. -/
theorem exercise_VII_15 {n : ℕ} [MulAction Circle (TauCeti.RealProjectiveSpace n)]
    [ContinuousSMul Circle (TauCeti.RealProjectiveSpace n)]
    (hfree : ∀ x ∉ fixedPoints Circle (TauCeti.RealProjectiveSpace n), ∀ g : Circle,
      g • x = x → g = 1)
    (hF : Odd n → (fixedPoints Circle (TauCeti.RealProjectiveSpace n)).Nonempty)
    (g : Circle) (x : TauCeti.RealProjectiveSpace n) : g • x = x :=
  (fixedPoints_realProjectiveSpace_eq_univ hfree
    ((Nat.even_or_odd n).symm.imp_left hF)).symm.subset (Set.mem_univ x) g

/-- **Free actions for Exercise VII.15** (p. 430). On `ℝP²ᵐ⁺¹` there is a free action of `S¹`, so
the fixed point in `exercise_VII_15` is needed for odd `n`. -/
theorem exercise_VII_15_free (m : ℕ) :
    ∃ (_ : MulAction Circle (TauCeti.RealProjectiveSpace (2 * m + 1)))
      (_ : ContinuousSMul Circle (TauCeti.RealProjectiveSpace (2 * m + 1))),
      ∀ (x : TauCeti.RealProjectiveSpace (2 * m + 1)) (g : Circle), g • x = x → g = 1 :=
  exists_free_circle_action_realProjectiveSpace m

/-- **Exercise VII.16** (p. 430). Let `T` be a free involution on the closed manifold `M` of
dimension `4n`, and let `ε : Ȟ⁴ⁿ(M; ℤ) → ℤ` be additive with `ε T^* = ε`, for example the evaluation
on the fundamental class for an oriented `M` and an involution `T` that preserves the orientation.
Then the form `⟨x, y⟩ = ε(x ∪ T^*y)` on `Ȟ²ⁿ(M; ℤ)` is symmetric and even. -/
theorem exercise_VII_16 {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M] {n : ℕ}
    (hM : IsLocallyEuclidean (4 * n) M) {T : M → M} (hT : Continuous T)
    (hTT : Function.Involutive T) (hfree : ∀ x, T x ≠ x)
    (ε : CohomologyGroup ℤ M (4 * n) →+ ℤ) (hε : ∀ z, ε (groupMap hT (4 * n) z) = ε z) :
    (∀ x y : CohomologyGroup ℤ M (2 * n),
      involutionForm (by ring) hT ε x y = involutionForm (by ring) hT ε y x) ∧
    ∀ x : CohomologyGroup ℤ M (2 * n), Even (involutionForm (by ring) hT ε x x) :=
  ⟨fun x y => (involutionForm_comm _ hT ε (even_two_mul n) hTT (s := 1)
      (fun z => (hε z).trans (one_mul _).symm) x y).trans (one_mul _),
    even_involutionForm_self finitistic_of_compactSpace _
      (fun _ hi => subsingleton_cohomology_of_isLocallyEuclidean_of_compactSpace hM _ hi)
      (subsingleton_cohomology_of_isLocallyEuclidean_of_compactSpace hM _ (Nat.lt_succ_self _))
      hT hTT hfree ε hε⟩

/-- **Exercise VII.16, involutions that reverse the orientation** (p. 430). If `ε T^* = -ε` in the
situation of `exercise_VII_16`, then the form `⟨x, y⟩ = ε(x ∪ T^*y)` is skew symmetric, and
`⟨x, x⟩ = 0`. An example is `T(x, y) = (-x, y)` on `S² × S²`, for which the form is not zero. -/
theorem exercise_VII_16_reversing {M : Type u} [TopologicalSpace M] {n : ℕ} {T : M → M}
    (hT : Continuous T) (hTT : Function.Involutive T) (ε : CohomologyGroup ℤ M (4 * n) →+ ℤ)
    (hε : ∀ z, ε (groupMap hT (4 * n) z) = -ε z) (x y : CohomologyGroup ℤ M (2 * n)) :
    involutionForm (by ring) hT ε x y = -involutionForm (by ring) hT ε y x ∧
      involutionForm (by ring) hT ε x x = 0 := by
  have h := fun x y => (involutionForm_comm (by ring) hT ε (even_two_mul n) hTT (s := -1)
    (fun z => (hε z).trans (neg_one_mul _).symm) x y).trans (neg_one_mul _)
  exact ⟨h x y, by have := h x x; omega⟩

end Manifolds

end CompactTransformationGroups
