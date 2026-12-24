module

public import TopComb.TransformationGroups.KnotManifoldSpheres
public import TopComb.Cech.LocalFiniteness
public import TopComb.Cech.IntegralSpheres

/-!
# Closed three-manifolds with a mod 2 acyclic pair

The computation of the integral cohomology of the double branched covering of a knot for
Theorem V.11.5 of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press,
1972), p. 291. Let `N` be a compact Hausdorff space, locally Euclidean of dimension `3`, let
`U ⊂ N` be an open `3`-cell, and let `Q ⊆ L = N - U` be a closed set such that `(Q, y)` is acyclic
for a point `y` and `(L, Q)` is acyclic mod 2.

* `TopComb.Cech.subsingleton_cohomology_of_mod_two`: `Ȟⁱ(L, Q; ℤ) = 0` for `i ≠ 2`.
* `TopComb.Cech.nonempty_cohomology_two_equiv`: `Ȟ²(L, Q; ℤ) ≅ Ȟ²(N; ℤ)`.
* `TopComb.Cech.preconnectedSpace_of_subsingleton_pointed`: a space `X` with `Ȟ⁰(X, x; 𝔽_p) = 0`
  is connected.
-/

@[expose] public section

noncomputable section

open Set Topology Module

namespace TopComb.Cech

/-- **An additive map to `ℤ` from a group divisible by 2 vanishes.** -/
theorem eq_zero_of_two_divisible {A : Type*} [AddCommGroup A]
    (h₂ : ∀ x : A, ∃ y : A, 2 • y = x) (f : A →+ ℤ) (x : A) : f x = 0 := by
  have h : ∀ (k : ℕ) (x : A), (2 : ℤ) ^ k ∣ f x := fun k => by
    induction k with
    | zero => exact fun x => by rw [pow_zero]; exact one_dvd _
    | succ k ih =>
      intro x
      obtain ⟨y, rfl⟩ := h₂ x
      rw [map_nsmul, nsmul_eq_mul, pow_succ']
      exact mul_dvd_mul_left 2 (ih y)
  by_contra hx
  have h₁ := Int.natAbs_dvd_natAbs.2 (h (f x).natAbs x)
  rw [Int.natAbs_pow] at h₁
  exact (Nat.le_of_dvd (Int.natAbs_pos.2 hx) h₁).not_gt Nat.lt_two_pow_self

/-- **A finitely generated abelian group without torsion that is divisible by 2 is trivial.** -/
theorem subsingleton_of_two_divisible {A : Type*} [AddCommGroup A] (hA : AddGroup.FG A)
    (h₂ : ∀ x : A, ∃ y : A, 2 • y = x)
    (htor : ∀ p : ℕ, p.Prime → ∀ x : A, p • x = 0 → x = 0) : Subsingleton A := by
  obtain ⟨a, ⟨e⟩⟩ := exists_addEquiv_fin_of_prime_torsion hA htor
  refine subsingleton_of_forall_eq 0 fun x => e.injective (funext fun i => ?_)
  rw [map_zero]
  exact eq_zero_of_two_divisible h₂ ((Pi.evalAddMonoidHom _ i).comp e.toAddMonoidHom) x

universe u

section Mod

variable (p : ℕ) [Fact p.Prime] {X : Type u} [TopologicalSpace X]

/-- **Connectedness from `Ȟ⁰(X, x; 𝔽_p) = 0`.** -/
theorem preconnectedSpace_of_subsingleton_pointed [T2Space X] (x : X)
    (h : Subsingleton (cohomology PUnit.{1} X {x} (Smith.fieldCoeff.{0, u} (ZMod p)) 0)) :
    PreconnectedSpace X := by
  by_contra hc
  have h₂ := two_le_rankENat_cohomology_zero_of_not_preconnected p hc
  rw [rankENat_congr (LinearEquiv.ofBijective _
    (bijective_cohomologyRestriction_singleton_zero _ x h)),
    rankENat_cohomology_singleton_zero p x] at h₂
  exact absurd h₂ (by decide)

variable {A : Set X} {j : ℕ}
  (h : Subsingleton (cohomology PUnit.{1} X A (Smith.fieldCoeff.{0, u} (ZMod p)) j))

include h in
/-- **`Ȟʲ(X, A; ℤ)` is divisible by `p`** if `Ȟʲ(X, A; 𝔽_p) = 0`. -/
theorem exists_nsmul_eq_of_subsingleton_mod (z : cohomology PUnit.{1} X A intCoeff.{u} j) :
    ∃ y, p • y = z := by
  by_contra! hz
  exact rankENat_ne_zero_of_forall_nsmul_ne p hz rankENat_eq_zero

include h in
/-- **`Ȟʲ⁺¹(X, A; ℤ)` has no `p`-torsion** if `Ȟʲ(X, A; 𝔽_p) = 0`. -/
theorem eq_zero_of_subsingleton_mod (x : cohomology PUnit.{1} X A intCoeff.{u} (j + 1))
    (hx : p • x = 0) : x = 0 := by
  by_contra h0
  exact rankENat_ne_zero_of_prime_torsion p h0 hx rankENat_eq_zero

end Mod

section Three

variable {N : Type} [TopologicalSpace N] [CompactSpace N] [T2Space N]
  (hN : IsLocallyEuclidean 3 N) {U Q : Set N} (hU : IsOpenCell 3 U) (hQ : IsClosed Q)
  (hQU : Q ⊆ Uᶜ) {y : N} (hy : y ∈ Q)
  (hQ₂ : IsAcyclicPair (Smith.fieldCoeff.{0, 0} (ZMod 2)) (Subtype.val ⁻¹' Q : Set ↥Uᶜ)
    (Subtype.val ⁻¹' (Subtype.val ⁻¹' {y})))
  (hQZ : IsAcyclicPair intCoeff.{0} (Subtype.val ⁻¹' Q : Set ↥Uᶜ)
    (Subtype.val ⁻¹' (Subtype.val ⁻¹' {y})))
  (h₂ : IsAcyclicPair (Smith.fieldCoeff.{0, 0} (ZMod 2)) ↥Uᶜ (Subtype.val ⁻¹' Q))

include hQ hy hQ₂ h₂ in
omit [CompactSpace N] in
theorem isAcyclicPair_compl_mod_two :
    IsAcyclicPair (Smith.fieldCoeff.{0, 0} (ZMod 2)) ↥Uᶜ (Subtype.val ⁻¹' {y}) :=
  h₂.trans (preimage_mono (singleton_subset_iff.2 hy)) (hQ.preimage continuous_subtype_val) hQ₂

include hQ hQU hy hQ₂ h₂ in
omit [CompactSpace N] in
/-- `N - U` is connected. -/
theorem preconnectedSpace_compl : PreconnectedSpace ↥Uᶜ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine preconnectedSpace_of_subsingleton_pointed 2 (⟨y, hQU hy⟩ : ↥Uᶜ) ?_
  convert isAcyclicPair_compl_mod_two hQ hy hQ₂ h₂ 0 using 3
  ext z
  exact Subtype.ext_iff

include hU hQ hQU hy hQ₂ h₂ in
/-- `N` is connected. -/
theorem preconnectedSpace_three : PreconnectedSpace N := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine preconnectedSpace_of_subsingleton_pointed 2 y ?_
  have := subsingleton_cohomology_cell (Smith.fieldCoeff.{0, 0} (ZMod 2)) hU (i := 0) (by decide)
  exact (bijective_restrictMap (singleton_subset_iff.2 (hQU hy)) hU.isOpen.isClosed_compl
    (isAcyclicPair_compl_mod_two hQ hy hQ₂ h₂) 0).2.subsingleton

include hU hQ hQU hy hQZ in
/-- `Ȟⁱ(N - U, Q; ℤ) ≅ Ȟⁱ(N - U; ℤ)` for `i ≠ 0`. -/
theorem nonempty_relEquiv {i : ℕ} (hi : i ≠ 0) :
    Nonempty (cohomology PUnit.{1} ↥Uᶜ (Subtype.val ⁻¹' Q) intCoeff.{0} i ≃ₗ[ℤ]
      cohomology PUnit.{1} ↥Uᶜ ∅ intCoeff.{0} i) := by
  have : CompactSpace ↥Uᶜ := isCompact_iff_compactSpace.1 hU.isOpen.isClosed_compl.isCompact
  have e : (Subtype.val ⁻¹' {y} : Set ↥Uᶜ) = {⟨y, hQU hy⟩} := by
    ext z
    exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  have hb := bijective_restrictMap (Y := ↥Uᶜ) (preimage_mono (singleton_subset_iff.2 hy))
    (hQ.preimage continuous_subtype_val) hQZ i
  have e' := pointedCohomologyEquiv intCoeff.{0} (⟨y, hQU hy⟩ : ↥Uᶜ) hi
  rw [← e] at e'
  exact ⟨(LinearEquiv.ofBijective _ hb).trans e'⟩

include h₂ in
omit [CompactSpace N] [T2Space N] in
theorem exists_two_nsmul_eq {i : ℕ}
    (z : cohomology PUnit.{1} ↥Uᶜ (Subtype.val ⁻¹' Q) intCoeff.{0} i) : ∃ y, 2 • y = z :=
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exists_nsmul_eq_of_subsingleton_mod 2 (h₂ i) z

include hN hU hQ hQU hy hQ₂ hQZ h₂ in
/-- **`Ȟⁱ(N - U, Q; ℤ) = 0` for `i ≠ 2`.** -/
theorem subsingleton_cohomology_of_mod_two {i : ℕ} (hi : i ≠ 2) :
    Subsingleton (cohomology PUnit.{1} ↥Uᶜ (Subtype.val ⁻¹' Q) intCoeff.{0} i) := by
  have hL := preconnectedSpace_compl hQ hQU hy hQ₂ h₂
  have hNc := preconnectedSpace_three hU hQ hQU hy hQ₂ h₂
  have hne : (Subtype.val ⁻¹' Q : Set ↥Uᶜ).Nonempty := ⟨⟨y, hQU hy⟩, hy⟩
  have hUc := hU.isOpen.isClosed_compl
  have : SecondCountableTopology N := hN.secondCountableTopology_of_compactSpace
  have hcell (j : ℕ) (hj : j ≠ 3) := subsingleton_cohomology_cell intCoeff.{0} hU hj
  have hsurj (j : ℕ) (hj : j ≠ 2) : Function.Surjective
      (cohomologyRestriction Uᶜ intCoeff.{0} j).hom := fun x => by
    have := hcell (j + 1) (by omega)
    exact (exact_closedPair₂ Uᶜ intCoeff.{0} j hUc x).1 (Subsingleton.elim _ _)
  rcases i with _ | i
  · exact subsingleton_cohomology_zero_of_preconnected hne _
  obtain ⟨e⟩ := nonempty_relEquiv hU hQ hQU hy hQZ (Nat.succ_ne_zero i)
  suffices h : i + 1 = 1 ∨ Subsingleton (cohomology PUnit.{1} ↥Uᶜ ∅ intCoeff.{0} (i + 1)) by
    rcases h with h | h
    · obtain rfl : i = 0 := by omega
      have : Module.Finite ℤ (ULift.{0} ℤ) := Module.Finite.equiv ULift.moduleEquiv.symm
      have : Module.Finite ℤ intCoeff.{0} := this
      have := module_finite_cohomology_of_isLocallyEuclidean hN intCoeff.{0} 1
      have h₁ : Module.Finite ℤ (cohomology PUnit.{1} ↥Uᶜ ∅ intCoeff.{0} 1) :=
        Module.Finite.of_surjective _ (hsurj 1 (by decide))
      have : Module.Finite ℤ
          (cohomology PUnit.{1} ↥Uᶜ (Subtype.val ⁻¹' Q) intCoeff.{0} (0 + 1)) :=
        Module.Finite.equiv e.symm
      refine subsingleton_of_two_divisible (addGroupFG_of_moduleFinite this)
        (exists_two_nsmul_eq h₂) fun p hp x hx => ?_
      have : Fact p.Prime := ⟨hp⟩
      exact eq_zero_of_subsingleton_mod p (subsingleton_cohomology_zero_of_preconnected hne _) x hx
    · exact e.toEquiv.subsingleton
  rcases Nat.lt_trichotomy (i + 1) 3 with h | h | h
  · exact Or.inl (by omega)
  · right
    refine subsingleton_of_forall_eq 0 fun x => ?_
    obtain ⟨z, rfl⟩ := hsurj (i + 1) hi x
    have huniv : Uᶜ ≠ (univ : Set N) := fun h => by
      obtain ⟨-, ⟨c⟩⟩ := hU
      exact (h.symm ▸ mem_univ _ : (c.symm 0 : N) ∈ Uᶜ) (c.symm 0).2
    obtain rfl : i = 2 := by omega
    rw [cohomologyRestriction_eq_zero_of_ne_univ intCoeff.{0} hN hUc huniv]
    rfl
  · right
    have := subsingleton_cohomology_of_isLocallyEuclidean_of_compactSpace hN intCoeff.{0} h
    exact (hsurj (i + 1) hi).subsingleton

include hU hQ hQU hy hQZ h₂ in
/-- **`Ȟ²(N - U, Q; ℤ) ≅ Ȟ²(N; ℤ)`.** -/
theorem nonempty_cohomology_two_equiv :
    Nonempty (cohomology PUnit.{1} ↥Uᶜ (Subtype.val ⁻¹' Q) intCoeff.{0} 2 ≃ₗ[ℤ]
      cohomology PUnit.{1} N ∅ intCoeff.{0} 2) := by
  have hUc := hU.isOpen.isClosed_compl
  obtain ⟨e⟩ := nonempty_relEquiv hU hQ hQU hy hQZ two_ne_zero
  have := subsingleton_cohomology_cell intCoeff.{0} hU (i := 2) (by decide)
  refine ⟨e.trans (LinearEquiv.ofBijective (cohomologyRestriction Uᶜ intCoeff.{0} 2).hom
    ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun x => ?_⟩).symm⟩
  · obtain ⟨z, rfl⟩ := (exact_closedPair₁ Uᶜ intCoeff.{0} 2 hUc x).1 hx
    rw [Subsingleton.elim z 0, map_zero]
  · refine (exact_closedPair₂ Uᶜ intCoeff.{0} 2 hUc x).1 ?_
    let c : cohomology PUnit.{1} N Uᶜ intCoeff.{0} 3 ≃ₗ[ℤ] ℤ :=
      (cellCohomologyEquiv intCoeff.{0} hU).trans ULift.moduleEquiv
    refine c.injective (Eq.trans ?_ (map_zero c).symm)
    refine eq_zero_of_two_divisible (fun x => ?_)
      ((c.toLinearMap ∘ₗ (closedConnecting Uᶜ intCoeff.{0} 2 hUc).hom).toAddMonoidHom) x
    obtain ⟨z, hz⟩ := exists_two_nsmul_eq h₂ (e.symm x)
    exact ⟨e z, by rw [← map_nsmul, hz, e.apply_symm_apply]⟩

end Three

end TopComb.Cech
