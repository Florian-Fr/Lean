module

public import TopComb.DavisComplex.CohomologicalDimension
public import TopComb.DavisComplex.NerveCohomology

/-!
# Nonvanishing of the cohomology with coefficients in the group ring

* `TopComb.DavisComplex.exists_descentSet_eq`: every spherical set is the descent set of an element.
* `TopComb.DavisComplex.nontrivial_groupCohomology_iff`: over a field `k` the group
  `H^(n+2)(Γ; k Γ)` of a subgroup `Γ` of finite index is not zero if and only if there is a
  spherical set `T` such that the full subcomplex of the nerve on the complement of `T` has nonzero
  homology in degree `n + 1`.
* `TopComb.DavisComplex.nontrivial_and_forall_isZero_groupCohomology`: **if the spherical sets have
  at most `n + 2` elements and there is such a set `T`, then the cohomological dimension over `k` of
  the torsion-free subgroups of finite index is equal to `n + 2`**, the dimension of the Davis
  complex.

## References

* M. W. Davis, *The cohomology of a Coxeter group with group ring coefficients*, 1998.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits TauCeti AbstractSimplicialComplex
open DirectSum MulAction TopComb.Coxeter

universe u

namespace TopComb.DavisComplex

section Descents

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

/-- **Every spherical set is the descent set of an element**, the longest element of the parabolic
subgroup. -/
theorem exists_descentSet_eq {T : Set B} (hT : IsSpherical cs T) : ∃ w, descentSet cs w = T := by
  obtain ⟨v, hv, hvT, -⟩ := hT.exists_longest
  refine ⟨v, Set.Subset.antisymm (fun i hi => ?_) hvT⟩
  exact cs.simple_mem_parabolic_iff.mp (cs.simple_mem_parabolic_of_isLeftDescent (inv_mem hv)
    (cs.isLeftDescent_inv_iff.mpr hi))

end Descents

variable {B W : Type u} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

/-- **Nonvanishing of the cohomology with coefficients in the group ring.** The group
`H^(n+2)(Γ; k Γ)` is not zero if and only if there is a spherical set `T` such that the full
subcomplex of the nerve on the complement of `T` has nonzero homology in degree `n + 1`. -/
theorem nontrivial_groupCohomology_iff [Finite B] (Γ : Subgroup W) [Γ.FiniteIndex]
    (k : Type u) [Field k] (hst : ∀ C : SphericalCoset cs, Finite (stabilizer Γ C) ∧
      (Nat.card (stabilizer Γ C) : k) ≠ 0) (n : ℕ) :
    Nontrivial (groupCohomology (Rep.leftRegular k Γ) (n + 2)) ↔ ∃ T, IsSpherical cs T ∧
      Nontrivial (((AlgebraicTopology.singularHomologyFunctor.{u} (ModuleCat.{u} k) (n + 1)).obj
        (ModuleCat.of k k)).obj (TopCat.of ((nerve cs).restrict Tᶜ).Realization)) := by
  classical
  obtain ⟨e⟩ := nonempty_groupCohomologyIso_nerve (cs := cs) Γ k hst n
  rw [e.toLinearEquiv.toEquiv.nontrivial_congr]
  constructor
  · intro h
    by_contra! h'
    refine not_subsingleton _ (⟨fun x y => DFinsupp.ext fun w => ?_⟩ : Subsingleton (⨁ w : W,
      Module.Dual k (((AlgebraicTopology.singularHomologyFunctor.{u} (ModuleCat.{u} k)
        (n + 1)).obj (ModuleCat.of k k)).obj
          (TopCat.of ((nerve cs).restrict (descentSet cs w)ᶜ).Realization))))
    have := h' _ (isSpherical_descentSet cs w)
    exact Subsingleton.elim _ _
  · rintro ⟨T, hT, h⟩
    obtain ⟨w, rfl⟩ := exists_descentSet_eq hT
    have := (Module.nontrivial_dual_iff k).mpr h
    exact (DirectSum.of_injective (β := fun w : W =>
      Module.Dual k (((AlgebraicTopology.singularHomologyFunctor.{u} (ModuleCat.{u} k)
        (n + 1)).obj (ModuleCat.of k k)).obj
          (TopCat.of ((nerve cs).restrict (descentSet cs w)ᶜ).Realization))) w).nontrivial

/-- The stabilizers of the spherical cosets in a torsion-free subgroup are trivial, so their orders
are not zero in any field. -/
theorem natCard_stabilizer_ne_zero {Γ : Subgroup W} (hΓ : ∀ x ∈ Γ, IsOfFinOrder x → x = 1)
    (k : Type*) [Field k] (C : SphericalCoset cs) :
    Finite (stabilizer Γ C) ∧ (Nat.card (stabilizer Γ C) : k) ≠ 0 := by
  have : Subsingleton (stabilizer Γ C) := ⟨fun x y => by
    have h (x : stabilizer Γ C) : x = 1 :=
      Subtype.ext (Subtype.ext (eq_one_of_smul_eq (hΓ _ x.1.2) (C := C) x.2))
    rw [h x, h y]⟩
  exact ⟨inferInstance, by rw [Nat.card_unique, Nat.cast_one]; exact one_ne_zero⟩

/-- **The cohomological dimension of the torsion-free subgroups of finite index.** If the spherical
sets have at most `n + 2` elements and there is a spherical set `T` such that the full subcomplex of
the nerve on the complement of `T` has nonzero homology in degree `n + 1` over the field `k`, then
the cohomology of a torsion-free subgroup `Γ` of finite index vanishes above the degree `n + 2`,
and `H^(n+2)(Γ; k Γ)` is not zero. -/
theorem nontrivial_and_forall_isZero_groupCohomology [Finite B] {Γ : Subgroup W} [Γ.FiniteIndex]
    (hΓ : ∀ x ∈ Γ, IsOfFinOrder x → x = 1) (k : Type u) [Field k] {n : ℕ}
    (hd : ∀ T : Set B, IsSpherical cs T → T.ncard ≤ n + 2) {T : Set B} (hT : IsSpherical cs T)
    (h : Nontrivial (((AlgebraicTopology.singularHomologyFunctor.{u} (ModuleCat.{u} k)
      (n + 1)).obj (ModuleCat.of k k)).obj (TopCat.of ((nerve cs).restrict Tᶜ).Realization))) :
    Nontrivial (groupCohomology (Rep.leftRegular k Γ) (n + 2)) ∧
      ∀ (A : Rep.{u} k Γ) (i : ℕ), n + 2 < i → IsZero (groupCohomology A i) := by
  exact ⟨(nontrivial_groupCohomology_iff Γ k (natCard_stabilizer_ne_zero hΓ k) n).mpr ⟨T, hT, h⟩,
    fun A i hi => isZero_groupCohomology_of_torsionFree hd hΓ k A hi⟩

end TopComb.DavisComplex
