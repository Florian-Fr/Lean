module

public import Mathlib.RepresentationTheory.Homological.GroupCohomology.FiniteCyclic
public import TauCeti.AlgebraicTopology.ClassifyingSpace.LocalCoefficients

/-!
# The periodic complex of a finite cyclic group and local coefficients on its classifying space

Let `G` be a finite cyclic group of order `m` with a generator `g`, and let `L` be a representation
of `G` over a commutative ring `k`. Put `T = 1 - g` and `N = 1 + g + ⋯ + g^{m-1}`. The sequence
`⋯ → k[G] --T→ k[G] --N→ k[G] --T→ k[G] → k → 0` is exact, and the cohomology of `BG` with
coefficients in the local system of `L` is `ker T / im N` in positive even degrees and
`ker N / im T` in odd degrees. The proof combines Mathlib's periodic resolution with the comparison
of the cohomology of `BG` with local coefficients and group cohomology.

## References

* T. tom Dieck, *Transformation Groups*, III.(2.7), Exercise 5.
* K. S. Brown, *Cohomology of Groups*, I.6 and III.1.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti

namespace TopComb

universe u

section Operators

variable {k V G : Type*} [CommRing k] [AddCommGroup V] [Module k V]

/-- The operator `T = 1 - g` on a representation. -/
def cyclicDifference [Monoid G] (ρ : Representation k G V) (g : G) : V →ₗ[k] V :=
  LinearMap.id - ρ g

/-- The operator `N = 1 + g + ⋯ + g^{m-1}` on a representation. -/
def cyclicNorm [Monoid G] (ρ : Representation k G V) (g : G) (m : ℕ) : V →ₗ[k] V :=
  ∑ i ∈ Finset.range m, ρ (g ^ i)

/-- The difference operator on a vector. -/
theorem cyclicDifference_apply [Monoid G] (ρ : Representation k G V) (g : G) (v : V) :
    cyclicDifference ρ g v = v - ρ g v := rfl

/-- For a generator `g` of a finite cyclic group, `N` is the sum over all elements of the group. -/
theorem cyclicNorm_card [Group G] [Fintype G] (ρ : Representation k G V) {g : G}
    (hg : ∀ x, x ∈ Subgroup.zpowers g) : cyclicNorm ρ g (Nat.card G) = ρ.norm := by
  classical
  rw [cyclicNorm, Representation.norm, ← IsCyclic.image_range_card hg, Finset.sum_image]
  intro i hi j hj hij
  have h := orderOf_eq_card_of_forall_mem_zpowers hg
  exact pow_injOn_Iio_orderOf (by simpa [h] using hi) (by simpa [h] using hj) hij

end Operators

variable {k G : Type u} [CommRing k] [CommGroup G] [Fintype G]

omit [Fintype G] in
private theorem sub_id_toLinearMap (L : Rep k G) (g : G) :
    (Rep.applyAsHom L g - 𝟙 L).hom.toLinearMap = -cyclicDifference L.ρ g := by
  ext v
  simp [Rep.sub_hom, cyclicDifference_apply]

private theorem norm_toLinearMap (L : Rep k G) {g : G} (hg : ∀ x, x ∈ Subgroup.zpowers g) :
    L.norm.asHom.hom.toLinearMap = cyclicNorm L.ρ g (Nat.card G) := by
  rw [cyclicNorm_card L.ρ hg]
  rfl

private theorem ker_neg {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (f : V →ₗ[k] W) : LinearMap.ker (-f) = LinearMap.ker f := by
  ext; simp

/-- **Even cohomology of a finite cyclic group**: `Hⁱ(G; L) ≅ ker T / im N` for even `i > 0`. -/
theorem nonempty_groupCohomology_cyclic_even (L : Rep k G) {g : G}
    (hg : ∀ x, x ∈ Subgroup.zpowers g) {i : ℕ} (h₀ : 0 < i) (hi : Even i) :
    Nonempty (groupCohomology L i ≃ₗ[k]
      (LinearMap.ker (cyclicDifference L.ρ g)) ⧸
        (LinearMap.range (cyclicNorm L.ρ g (Nat.card G))).submoduleOf
          (LinearMap.ker (cyclicDifference L.ρ g))) := by
  have : NeZero i := ⟨h₀.ne'⟩
  let f := (Rep.FiniteCyclicGroup.groupCohomologyπEven L g hg i hi).hom
  have hf : Function.Surjective f := (ModuleCat.epi_iff_surjective _).1 inferInstance
  have hk : LinearMap.ker (cyclicDifference L.ρ g) =
      LinearMap.ker (Rep.applyAsHom L g - 𝟙 L).hom.toLinearMap := by
    rw [sub_id_toLinearMap, ker_neg]
  let e := LinearEquiv.ofEq _ _ hk
  refine ⟨((Submodule.quotEquivOfEq _ _ ?_).trans
    ((f ∘ₗ e.toLinearMap).quotKerEquivOfSurjective (hf.comp e.surjective))).symm⟩
  ext x
  refine Iff.trans ?_
    (Rep.FiniteCyclicGroup.groupCohomologyπEven_eq_zero_iff L g hg i hi (e x)).symm
  rw [norm_toLinearMap L hg]
  rfl

/-- **Odd cohomology of a finite cyclic group**: `Hⁱ(G; L) ≅ ker N / im T` for odd `i`. -/
theorem nonempty_groupCohomology_cyclic_odd (L : Rep k G) {g : G}
    (hg : ∀ x, x ∈ Subgroup.zpowers g) {i : ℕ} (hi : Odd i) :
    Nonempty (groupCohomology L i ≃ₗ[k]
      (LinearMap.ker (cyclicNorm L.ρ g (Nat.card G))) ⧸
        (LinearMap.range (cyclicDifference L.ρ g)).submoduleOf
          (LinearMap.ker (cyclicNorm L.ρ g (Nat.card G)))) := by
  let f := (Rep.FiniteCyclicGroup.groupCohomologyπOdd L g hg i hi).hom
  have hf : Function.Surjective f := (ModuleCat.epi_iff_surjective _).1 inferInstance
  let e := LinearEquiv.ofEq _ _ (congrArg LinearMap.ker (norm_toLinearMap L hg).symm)
  refine ⟨((Submodule.quotEquivOfEq _ _ ?_).trans
    ((f ∘ₗ e.toLinearMap).quotKerEquivOfSurjective (hf.comp e.surjective))).symm⟩
  ext x
  refine Iff.trans ?_ (Rep.FiniteCyclicGroup.groupCohomologyπOdd_eq_zero_iff L g hg i hi (e x)).symm
  rw [sub_id_toLinearMap, LinearMap.range_neg]
  rfl

/-- The periodic complex `⋯ → k[G] --T→ k[G] --N→ k[G] --T→ k[G] → k → 0` is exact. -/
theorem exact_periodicComplex (k : Type u) [CommRing k] {g : G}
    (hg : ∀ x, x ∈ Subgroup.zpowers g) :
    Function.Exact (cyclicNorm (Representation.leftRegular k G) g (Nat.card G))
        (cyclicDifference (Representation.leftRegular k G) g) ∧
      Function.Exact (cyclicDifference (Representation.leftRegular k G) g)
        (cyclicNorm (Representation.leftRegular k G) g (Nat.card G)) ∧
      Function.Exact (cyclicDifference (Representation.leftRegular k G) g)
        ((Finsupp.linearCombination k fun _ : G ↦ (1 : k)) ∘ₗ
          (MonoidAlgebra.coeffLinearEquiv k).toLinearMap) ∧
      Function.Surjective ((Finsupp.linearCombination k fun _ : G ↦ (1 : k)) ∘ₗ
          (MonoidAlgebra.coeffLinearEquiv k).toLinearMap) := by
  have h₁ := Rep.FiniteCyclicGroup.leftRegular.range_norm_eq_ker_applyAsHom_sub k g hg
  have h₂ := Rep.FiniteCyclicGroup.leftRegular.range_applyAsHom_sub_eq_ker_norm k g hg
  have h₃ := Rep.FiniteCyclicGroup.leftRegular.range_applyAsHom_sub_eq_ker_linearCombination k g hg
  rw [sub_id_toLinearMap, norm_toLinearMap _ hg] at h₁ h₂
  rw [sub_id_toLinearMap, LinearMap.range_neg] at h₃
  rw [ker_neg] at h₁
  rw [LinearMap.range_neg] at h₂
  refine ⟨LinearMap.exact_iff.2 h₁.symm, LinearMap.exact_iff.2 h₂.symm,
    LinearMap.exact_iff.2 h₃.symm, fun a ↦ ⟨MonoidAlgebra.single 1 a, ?_⟩⟩
  simp

/-- **Cohomology of `BG` with local coefficients, even degrees**: for a finite cyclic group `G`
with generator `g` and a representation `L`, `Hⁱ(BG; L) ≅ ker T / im N` for even `i > 0`. -/
theorem nonempty_classifyingSpace_cohomology_cyclic_even (L : Rep k G) {g : G}
    (hg : ∀ x, x ∈ Subgroup.zpowers g) {i : ℕ} (h₀ : 0 < i) (hi : Even i) :
    Nonempty ((classifyingSpaceLocalSystem k L).cohomology i ≃ₗ[k]
      (LinearMap.ker (cyclicDifference L.ρ g)) ⧸
        (LinearMap.range (cyclicNorm L.ρ g (Nat.card G))).submoduleOf
          (LinearMap.ker (cyclicDifference L.ρ g))) :=
  (nonempty_groupCohomology_cyclic_even L hg h₀ hi).map
    (classifyingSpaceCohomologyIsoGroupCohomology k L i).toLinearEquiv.trans

/-- **Cohomology of `BG` with local coefficients, odd degrees**: for a finite cyclic group `G`
with generator `g` and a representation `L`, `Hⁱ(BG; L) ≅ ker N / im T` for odd `i`. -/
theorem nonempty_classifyingSpace_cohomology_cyclic_odd (L : Rep k G) {g : G}
    (hg : ∀ x, x ∈ Subgroup.zpowers g) {i : ℕ} (hi : Odd i) :
    Nonempty ((classifyingSpaceLocalSystem k L).cohomology i ≃ₗ[k]
      (LinearMap.ker (cyclicNorm L.ρ g (Nat.card G))) ⧸
        (LinearMap.range (cyclicDifference L.ρ g)).submoduleOf
          (LinearMap.ker (cyclicNorm L.ρ g (Nat.card G)))) :=
  (nonempty_groupCohomology_cyclic_odd L hg hi).map
    (classifyingSpaceCohomologyIsoGroupCohomology k L i).toLinearEquiv.trans

/-- **Cohomology of `BG` with local coefficients** as isomorphisms of abelian groups: for a finite
cyclic group `G` with generator `g` and a representation `L`, `Hⁱ(BG; L)` is `ker T / im N` for even
`i > 0` and `ker N / im T` for odd `i`. -/
theorem nonempty_classifyingSpace_cohomology_cyclic_addEquiv (L : Rep k G) {g : G}
    (hg : ∀ x, x ∈ Subgroup.zpowers g) :
    (∀ i, 0 < i → Even i → Nonempty ((classifyingSpaceLocalSystem k L).cohomology i ≃+
      (LinearMap.ker (cyclicDifference L.ρ g)) ⧸
        (LinearMap.range (cyclicNorm L.ρ g (Nat.card G))).submoduleOf
          (LinearMap.ker (cyclicDifference L.ρ g)))) ∧
      ∀ i, Odd i → Nonempty ((classifyingSpaceLocalSystem k L).cohomology i ≃+
        (LinearMap.ker (cyclicNorm L.ρ g (Nat.card G))) ⧸
          (LinearMap.range (cyclicDifference L.ρ g)).submoduleOf
            (LinearMap.ker (cyclicNorm L.ρ g (Nat.card G)))) :=
  ⟨fun _ h₀ hi ↦ (nonempty_classifyingSpace_cohomology_cyclic_even L hg h₀ hi).map
      LinearEquiv.toAddEquiv,
    fun _ hi ↦ (nonempty_classifyingSpace_cohomology_cyclic_odd L hg hi).map
      LinearEquiv.toAddEquiv⟩

end TopComb
