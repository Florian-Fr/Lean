module

public import TopComb.BorelCech.CircleProjectiveCongruence
public import TopComb.Cech.DoubleCoverCohomology
public import TopComb.Cech.DoubleCoverOrientation
public import TopComb.TransformationGroups.DenseChains

/-!
# Circle actions on cohomology complex projective spaces: dimensions of fixed sets

Let the circle act locally smoothly on the closed manifold `X ∼_ℤ CPʰ`, let `x` be a fixed point and
`N` the component through `x` of the fixed set of the subgroup `C_q ⊂ S¹` of prime power order
`q = pʳ`.

* `BorelCech.eulerChar_biUnion`: the Euler characteristic of a finite disjoint union of closed sets.
* `BorelCech.isOrientable_rootsComponent`: `N` is orientable modulo `p`.
* `BorelCech.dim_add_two_eq`: `dim N + 2 = 2 ∑ (h_C + 1)`, where `C` runs through the components of
  the fixed set of the circle contained in `N` and `C ∼_ℤ P^{h_C}`. Both sides are `2 χ(N)`.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory Topology MulAction TopComb.Cech TopComb.CechBorel TopComb.JoinStages
  DirectSum

namespace TopComb.BorelCech

/- The cohomology groups with integral coefficients carry the `ℤ`-module structure of
`ModuleCat ℤ`. -/
attribute [-instance] AddCommGroup.toIntModule ZSMul.toSMul Ring.toIntAlgebra

section Euler

/-- A subset of a subset, as a subspace. -/
def subsetHomeomorph {T : Type*} [TopologicalSpace T] {A B : Set T} (h : A ⊆ B) :
    (Subtype.val ⁻¹' A : Set B) ≃ₜ A where
  toFun x := ⟨x.1.1, x.2⟩
  invFun y := ⟨⟨y.1, h y.2⟩, y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- **The Euler characteristic of a finite disjoint union of closed sets** in a compact Hausdorff
space is the sum of their Euler characteristics. -/
theorem eulerChar_biUnion {T : Type} [TopologicalSpace T] [CompactSpace T] [T2Space T] {ι : Type*}
    (s : Finset ι) {F : ι → Set T} (hF : ∀ j ∈ s, IsClosed (F j))
    (hd : (s : Set ι).PairwiseDisjoint F) (hFG : ∀ j ∈ s, CohomologyFG (F j) ∅ intCoeff.{0}) :
    CohomologyFG ↥(⋃ j ∈ s, F j) ∅ intCoeff.{0} ∧
      eulerChar ↥(⋃ j ∈ s, F j) ∅ = ∑ j ∈ s, eulerChar (F j) ∅ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have : IsEmpty ↥(⋃ j ∈ (∅ : Finset ι), F j) := by simp
    exact ⟨cohomologyFG_of_isEmpty _ ∅, by rw [eulerChar_of_isEmpty, Finset.sum_empty]⟩
  | insert j s hj ih =>
    obtain ⟨h₁, h₂⟩ := ih (fun i hi => hF i (Finset.mem_insert_of_mem hi))
      (hd.subset (by simp)) fun i hi => hFG i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert hj, ← h₂, Finset.set_biUnion_insert]
    set B := ⋃ i ∈ s, F i with hB
    have hBc : IsClosed B := s.finite_toSet.isClosed_biUnion fun i hi =>
      hF i (Finset.mem_insert_of_mem hi)
    have hjc := hF j (Finset.mem_insert_self j s)
    have : CompactSpace ↥(F j ∪ B) := isCompact_iff_compactSpace.1 (hjc.union hBc).isCompact
    let e₁ := subsetHomeomorph (subset_union_left : F j ⊆ F j ∪ B)
    let e₂ := subsetHomeomorph (subset_union_right : B ⊆ F j ∪ B)
    have hdisj : Disjoint (Subtype.val ⁻¹' F j : Set ↥(F j ∪ B)) (Subtype.val ⁻¹' B) := by
      refine Disjoint.preimage _ ?_
      rw [hB, disjoint_iUnion₂_right]
      exact fun i hi => hd (Finset.mem_insert_self j s) (Finset.mem_insert_of_mem hi)
        (by rintro rfl; exact hj hi)
    have hcov : (Subtype.val ⁻¹' F j ∪ Subtype.val ⁻¹' B : Set ↥(F j ∪ B)) = univ :=
      eq_univ_of_forall fun z => z.2
    have hP : CohomologyFG _ ∅ intCoeff.{0} :=
      cohomologyFG_of_homeomorph e₁ (B := ∅) rfl (hFG j (Finset.mem_insert_self j s))
    have hQ : CohomologyFG _ ∅ intCoeff.{0} := cohomologyFG_of_homeomorph e₂ (B := ∅) rfl h₁
    refine ⟨(cohomologyFG_of_disjoint_union (hjc.preimage continuous_subtype_val)
      (hBc.preimage continuous_subtype_val) hdisj hcov hP hQ).2.1, ?_⟩
    rw [eulerChar_of_disjoint_union (hjc.preimage continuous_subtype_val)
      (hBc.preimage continuous_subtype_val) hdisj hcov hP hQ]
    exact congrArg₂ (· + ·) (eulerChar_eq_of_homeomorph e₁ (B := ∅) rfl)
      (eulerChar_eq_of_homeomorph e₂ (B := ∅) rfl)

end Euler

section Orientable

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [MulAction Circle X]
  [ContinuousSMul Circle X] (hS : IsLocallySmooth Circle X)

omit [MulAction Circle X] [ContinuousSMul Circle X] in
/-- **Orientability without cohomology in degree one** modulo `2`. -/
theorem isOrientable_of_subsingleton_one {d : ℕ} (hM : Cech.IsLocallyEuclidean d X)
    (h : Subsingleton (Cech.CohomologyGroup (ZMod 2) X 1)) : IsOrientable ℤ d X := by
  have := hM.secondCountableTopology_of_compactSpace
  have := hM.locallyCompactSpace
  exact (trivialDoubleCoversOn_of_subsingleton_cohomology_one h).isOrientable hM

include hS in
/-- **The components of the fixed sets of `p`-subgroups of the circle are orientable modulo `p`**
(after Bredon, *Introduction to Compact Transformation Groups*, Theorem IV.2.1, p. 175), for
locally smooth actions on closed `ℤ`-orientable manifolds. -/
theorem isOrientable_rootsComponent [ConnectedSpace X] {d e : ℕ} (hM : Cech.IsLocallyEuclidean d X)
    (ho : IsOrientable ℤ d X) (p r : ℕ) [Fact p.Prime] {x : X} (hx : ∀ g : Circle, g • x = x)
    (hN : Cech.IsLocallyEuclidean e (rootsComponent (p ^ r) x)) :
    IsOrientable (ZMod p) e (rootsComponent (p ^ r) x) := by
  have := hM.secondCountableTopology_of_compactSpace
  have := compactSpace_rootsComponent (p ^ r) x
  have := hN.secondCountableTopology_of_compactSpace
  rcases (Fact.out : p.Prime).eq_two_or_odd' with rfl | hp
  · exact isOrientable_zmod_two hN
  · have : NeZero (p ^ r) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
    have : Finite (Cech.circleRoots (p ^ r)) := Cech.finite_circleRoots (Nat.pos_of_neZero _)
    obtain ⟨e', -, h₁, h₂⟩ := exists_isOrientable_connectedComponentIn_fixedPoints_of_odd
      (N := (univ : Set X)) isClopen_univ isPreconnected_univ
      (hM.homeomorph (Homeomorph.Set.univ X).symm) (ho.of_homeomorph (Homeomorph.Set.univ X))
      (G := Cech.circleRoots (p ^ r)) (by rw [card_circleRoots]; exact hp.pow)
      (isFiniteDimRealLieGroup_subgroup_of_isClosed isFiniteDimRealLieGroup_circle _
        (isClosed_circleRoots _)) (isLocallySmooth_circleRoots hS _) (x := x) (fun g => hx g)
      (mem_univ x)
    have : Nonempty (rootsComponent (p ^ r) x) := ⟨⟨x, mem_rootsComponent_self hx⟩⟩
    obtain rfl := IsLocallyEuclidean.eq hN h₁
    exact IsOrientable.zmod p hN h₂

end Orientable

section Dimension

/-- **The dimension of a closed manifold that is a cohomology projective space**: a nonempty
connected closed `ℤ_p`-orientable manifold `N` such that the powers `1, b, …, bᵏ` of a class `b` of
degree `2` are a basis of `Ȟ^*(N; ℤ_p)` has dimension `2k`. -/
theorem dim_eq_two_mul {N : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N]
    [ConnectedSpace N] {e k p : ℕ} [Fact p.Prime] (hN : Cech.IsLocallyEuclidean e N)
    (ho : IsOrientable (ZMod p) e N) {b : Cech.CohomologyGroup (ZMod p) N (2 * 1)}
    (hb : Function.Bijective fun c : Fin (k + 1) → ZMod p =>
      ∑ j, c j • of (Cech.CohomologyGroup (ZMod p) N) (2 * 1) b ^ (j : ℕ)) : e = 2 * k := by
  have := hN.secondCountableTopology_of_compactSpace
  obtain ⟨φ⟩ := ho.nonempty_linearEquiv_of_compactSpace hN
  have h₁ : ¬ Subsingleton (Cech.CohomologyGroup (ZMod p) N e) := fun h =>
    not_subsingleton (ZMod p) (φ.symm.injective.subsingleton)
  have h₂ : ∃ j ≤ k, e = j * (2 * 1) := by
    by_contra h
    push Not at h
    exact h₁ (subsingleton_of_bijective_powers hb h)
  obtain ⟨j, hj, rfl⟩ := h₂
  rcases hj.lt_or_eq with h | rfl
  · exfalso
    have h₃ : Subsingleton (Cech.CohomologyGroup (ZMod p) N ((2 * 1) * k)) :=
      subsingleton_cohomology_of_isLocallyEuclidean_of_compactSpace hN _ (by omega)
    obtain ⟨z, hz⟩ := exists_of_eq_pow (R := ZMod p) b k
    have h₄ := @hb.1 (Pi.single (Fin.last k) 1) 0 (by
      refine (Finset.sum_eq_zero fun i _ => ?_).trans
        (Finset.sum_eq_zero fun i _ => zero_smul (ZMod p) _).symm
      by_cases hi : i = Fin.last k
      · subst hi
        rw [Fin.val_last, hz, Subsingleton.elim z 0, map_zero, smul_zero]
      · rw [Pi.single_eq_of_ne hi, zero_smul])
    have h₅ := congrFun h₄ (Fin.last k)
    rw [Pi.single_eq_same] at h₅
    exact one_ne_zero h₅
  · ring

/-- The integral Euler characteristic of a cohomology projective space. -/
theorem eulerChar_projective {N : Type} [TopologicalSpace N] {h n : ℕ} (hn : 1 ≤ n) (hne : Even n)
    (hP : Cech.IsCohomologyProjectiveSpace ℤ N h n) : eulerChar N ∅ = ((h + 1 : ℕ) : ℤ) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [eulerChar_eq_mod 2 (cohomologyFG_projective hn hP)]
  exact gradedEulerChar_projective hne (hP.reduce 2 hn)

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [MulAction Circle X]
  [ContinuousSMul Circle X]

omit [T2Space X] [CompactSpace X] in
/-- The fixed points of the circle in the component `N` of the fixed set of `C_q`, as a union of
components of the fixed set of the circle. -/
def fixedPointsRootsComponent {q : ℕ} {x : X} {S : Set (fixedPoints Circle X)}
    (hS : ∀ z : fixedPoints Circle X, (z : X) ∈ rootsComponent q x ↔ z ∈ S) :
    fixedPoints Circle (rootsComponent q x) ≃ₜ S where
  toFun y := ⟨⟨y.1.1, fun g => congrArg Subtype.val (y.2 g)⟩, (hS _).1 y.1.2⟩
  invFun y := ⟨⟨y.1.1, (hS _).2 y.2⟩, fun g => Subtype.ext (y.1.2 g)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- **The dimension of the components of the fixed sets of** `C_q`, `q = pʳ`: let the circle act
locally smoothly on the closed manifold `X`, let the powers `1, a, …, aʰ` of `a ∈ Ȟ²(X; ℤ)` be a
basis of `Ȟ^*(X; ℤ)`, and let `α ∈ Ȟ²_{S¹}(X; ℤ)` restrict to `a`. Let the fixed set of the circle
have finitely many components `C`, open and closed, `C ∼_ℤ P^{h_C}(n_C)`, `n_C` even, at whose
points `α` has the value `c_C t`. If the component of the fixed set of `C_q` through the fixed point
`x` is a manifold of dimension `e`, then `e + 2 = 2 ∑ (h_C + 1)`, where the sum is over the `C` with
`c(x) ≡ c_C` mod `q`. -/
theorem dim_add_two_eq [ConnectedSpace X] (hS : IsLocallySmooth Circle X) {d : ℕ}
    (hM : Cech.IsLocallyEuclidean d X) {h : ℕ} {a : Cech.CohomologyGroup ℤ X (2 * 1)}
    (ha : Function.Bijective fun c : Fin (h + 1) → ℤ =>
      ∑ j, c j • of (Cech.CohomologyGroup ℤ X) (2 * 1) a ^ (j : ℕ))
    {α : Cech.CohomologyGroup ℤ (AssocSpace Circle (MilnorJoin Circle) X) (2 * 1)}
    (hα : fibreRestriction ℤ Circle X (of (Cech.CohomologyGroup ℤ _) (2 * 1) α) =
      of (Cech.CohomologyGroup ℤ X) (2 * 1) a)
    [Fintype (ConnectedComponents (fixedPoints Circle X))]
    (hcl : ∀ C : ConnectedComponents (fixedPoints Circle X), IsClopen (Cech.componentSet C))
    {h' n' : ConnectedComponents (fixedPoints Circle X) → ℕ}
    (hC : ∀ C, Cech.IsCohomologyProjectiveSpace ℤ (Cech.componentSet C) (h' C) (n' C))
    (hn' : ∀ C, 1 ≤ n' C ∧ Even (n' C)) (c : ConnectedComponents (fixedPoints Circle X) → ℤ)
    (hc : ∀ x : fixedPoints Circle X, coeffAt (x : X) x.2 α = c (ConnectedComponents.mk x))
    (p r : ℕ) [Fact p.Prime] {x : X} (hx : ∀ g : Circle, g • x = x) {e : ℕ}
    (hN : Cech.IsLocallyEuclidean e (rootsComponent (p ^ r) x)) :
    e + 2 = 2 * ∑ C with ((p ^ r : ℕ) : ℤ) ∣ coeffAt x hx α - c C, (h' C + 1) := by
  have h₀ := compactSpace_rootsComponent (p ^ r) x
  have h₀' := connectedSpace_rootsComponent (q := p ^ r) hx
  have hfin := finite_range_stabilizer_of_locallySmooth isFiniteDimRealLieGroup_circle hS
  have hap := bijective_powers_reduce 2 ha
  have hX₁ : Subsingleton (Cech.CohomologyGroup (ZMod 2) X 1) :=
    subsingleton_of_bijective_powers hap fun j _ hij => by omega
  obtain ⟨k, hk⟩ := exists_bijective_powers_rootsComponent_reduce hfin p r
    (isOpen_connectedComponent_rootsFixed hS _) (cohomologyFG_rootsFixed hS hM _) ha hx
  have hek := dim_eq_two_mul hN (isOrientable_rootsComponent hS hM
    (isOrientable_of_subsingleton_one hM hX₁) p r hx hN) hk
  have hFG := cohomologyFG_rootsComponent hx (isOpen_connectedComponent_rootsFixed hS _ _)
    (cohomologyFG_rootsFixed hS hM (p ^ r))
  have h₁ : eulerChar (rootsComponent (p ^ r) x) ∅ = ((k + 1 : ℕ) : ℤ) := by
    rw [eulerChar_eq_mod p hFG]
    exact gradedEulerChar_projective (n := 2 * 1) (by decide)
      ((isTruncatedPolynomial_iff (by omega)).2 ⟨_, hk⟩)
  have h₂ := eulerChar_fixedPoints_circle_of_compactSpace
    (finite_range_stabilizer_subMulAction hfin (rootsComponent (p ^ r) x)) hFG
  have h₃ : CompactSpace (fixedPoints Circle X) := isCompact_iff_compactSpace.1
    (TauCeti.isClosed_fixedPoints_of_continuousConstSMul (M := Circle) (X := X)).isCompact
  set s : Finset (ConnectedComponents (fixedPoints Circle X)) :=
    Finset.univ.filter fun C => ((p ^ r : ℕ) : ℤ) ∣ coeffAt x hx α - c C with hs
  have h₄ := (eulerChar_biUnion s (fun C _ => (hcl C).isClosed)
    (fun C _ C' _ hCC' => (disjoint_singleton.2 hCC').preimage _)
    fun C _ => cohomologyFG_projective (hn' C).1 (hC C)).2
  have h₅ : ∀ z : fixedPoints Circle X, (z : X) ∈ rootsComponent (p ^ r) x ↔
      z ∈ ⋃ C ∈ s, Cech.componentSet C := fun z => by
    rw [mem_rootsComponent_iff_dvd hfin p (fun r => isOpen_connectedComponent_rootsFixed hS _)
      (fun r => cohomologyFG_rootsFixed hS hM _) ha hα r hx z.2, hc, mem_iUnion₂]
    constructor
    · exact fun h => ⟨_, by rw [hs, Finset.mem_filter]; exact ⟨Finset.mem_univ _, h⟩, rfl⟩
    · rintro ⟨C, hC, hz⟩
      rw [hs, Finset.mem_filter] at hC
      exact (show ConnectedComponents.mk z = C from hz) ▸ hC.2
  have h₆ : eulerChar (fixedPoints Circle (rootsComponent (p ^ r) x)) ∅ =
      eulerChar ↥(⋃ C ∈ s, Cech.componentSet C) ∅ :=
    eulerChar_eq_of_homeomorph (fixedPointsRootsComponent h₅) (B := ∅) rfl
  have h₇ : ((k + 1 : ℕ) : ℤ) = ((∑ C ∈ s, (h' C + 1) : ℕ) : ℤ) := by
    rw [← h₁, ← h₂, h₆, h₄, Nat.cast_sum]
    exact Finset.sum_congr rfl fun C _ => eulerChar_projective (hn' C).1 (hn' C).2 (hC C)
  have h₈ := Nat.cast_injective (R := ℤ) h₇
  omega

end Dimension

end TopComb.BorelCech
