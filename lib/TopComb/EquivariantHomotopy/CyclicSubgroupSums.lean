module

public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import Mathlib.GroupTheory.GroupAction.ConjAct
public import Mathlib.GroupTheory.Index
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup

/-!
# Sums over a finite group grouped by cyclic subgroups

For a finite group `G`, every element generates a cyclic subgroup, so a sum `Σ_g a(g)` regroups
as `Σ_C a*(C)` over the cyclic subgroups `C`, with `a*(C)` the sum of `a` over the generators of
`C` (`genSum`). For a class function `a`, the terms `a*(C)` are constant on conjugacy classes of
subgroups, and a class `(C)` has `[G : NC]` members; hence
`Σ_g a(g) = Σ_(C) [G : NC] a*(C)` (`sum_eq_sum_conjClasses_index_smul_genSum`), the sum over the
classes of subgroups under conjugation, where only the cyclic classes contribute
(`genSum_eq_zero_of_not_isCyclic`). This is display II(5.8) of T. tom Dieck, *Transformation
Groups* (de Gruyter 1987, p. 135), used there for the congruences of degrees of maps between
representation spheres.
-/

@[expose] public section

open Finset Pointwise

namespace TopComb

variable {G : Type*} [Group G] [Fintype G] {R : Type*} [AddCommMonoid R]

/-- `a*(C)`: the sum of `a` over the generators of the subgroup `C`, the `g` with
`zpowers g = C`. It vanishes unless `C` is cyclic. -/
noncomputable def genSum (a : G → R) (C : Subgroup G) : R := by
  classical
  exact ∑ g ∈ univ.filter (fun g ↦ Subgroup.zpowers g = C), a g

theorem genSum_eq_zero_of_not_isCyclic (a : G → R) {C : Subgroup G} (hC : ¬ IsCyclic C) :
    genSum a C = 0 := by
  classical
  unfold genSum
  refine Finset.sum_eq_zero fun g hg ↦ ?_
  have hg : Subgroup.zpowers g = C := by simpa using hg
  subst hg
  exact (hC inferInstance).elim

omit [Fintype G] in
/-- The members of the conjugacy class of `C` under `ConjAct G` correspond to the cosets of the
normalizer: the stabilizer of `C` is `NC`. -/
theorem mem_stabilizer_conjAct_iff (C : Subgroup G) (k : G) :
    ConjAct.toConjAct k ∈ MulAction.stabilizer (ConjAct G) C ↔
      k ∈ Subgroup.normalizer (C : Set G) := by
  rw [MulAction.mem_stabilizer_iff, Subgroup.mem_normalizer_iff]
  constructor
  · intro h x
    have hx : x ∈ ConjAct.toConjAct k • C ↔ x ∈ C := by rw [h]
    rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem] at hx
    have := hx
    constructor
    · intro hxC
      have h2 : k * x * k⁻¹ ∈ ConjAct.toConjAct k • C ↔ k * x * k⁻¹ ∈ C := by rw [h]
      rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem] at h2
      refine h2.1 ?_
      simpa [ConjAct.smul_def, mul_assoc] using hxC
    · intro hxC
      have h2 : k * x * k⁻¹ ∈ ConjAct.toConjAct k • C ↔ k * x * k⁻¹ ∈ C := by rw [h]
      rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem] at h2
      simpa [ConjAct.smul_def, mul_assoc] using h2.2 hxC
  · intro h
    ext x
    rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
    have := h (k⁻¹ * x * k)
    simp only [ConjAct.smul_def, map_inv, ConjAct.ofConjAct_toConjAct, inv_inv] at this ⊢
    rw [this]
    simp [mul_assoc]

omit [Fintype G] in
theorem stabilizer_conjAct_eq_comap (C : Subgroup G) :
    MulAction.stabilizer (ConjAct G) C =
      (Subgroup.normalizer (C : Set G)).comap (ConjAct.ofConjAct (G := G)).toMonoidHom := by
  ext k
  rw [Subgroup.mem_comap]
  simpa using mem_stabilizer_conjAct_iff C (ConjAct.ofConjAct k)

omit [Fintype G] in
/-- The conjugacy class of `C` has `[G : NC]` members. -/
theorem card_orbit_conjAct (C : Subgroup G) :
    Nat.card (MulAction.orbit (ConjAct G) C) = (Subgroup.normalizer (C : Set G)).index := by
  rw [Nat.card_coe_set_eq, ← MulAction.index_stabilizer, stabilizer_conjAct_eq_comap]
  exact Subgroup.index_comap_of_surjective _ (ConjAct.ofConjAct (G := G)).surjective

/-- For a class function `a`, `a*` is constant on conjugacy classes of subgroups. -/
theorem genSum_conjAct_smul (a : G → R) (ha : ∀ g h : G, a (h * g * h⁻¹) = a g) (k : ConjAct G)
    (C : Subgroup G) : genSum a (k • C) = genSum a C := by
  classical
  unfold genSum
  refine (Finset.sum_nbij' (fun g ↦ (ConjAct.ofConjAct k)⁻¹ * g * ConjAct.ofConjAct k)
    (fun g ↦ ConjAct.ofConjAct k * g * (ConjAct.ofConjAct k)⁻¹) ?_ ?_ ?_ ?_ ?_)
  · intro g hg
    simp only [mem_filter, mem_univ, true_and] at hg ⊢
    rw [← inv_smul_eq_iff] at hg
    rw [← hg, Subgroup.pointwise_smul_def]
    refine Eq.trans ?_ (MonoidHom.map_zpowers (MulDistribMulAction.toMonoidHom G k⁻¹) g).symm
    congr 1
    simp [ConjAct.smul_def]
  · intro g hg
    simp only [mem_filter, mem_univ, true_and] at hg ⊢
    rw [← hg, Subgroup.pointwise_smul_def]
    refine Eq.trans ?_ (MonoidHom.map_zpowers (MulDistribMulAction.toMonoidHom G k) g).symm
    congr 1
  · intro g _
    simp [mul_assoc]
  · intro g _
    simp [mul_assoc]
  · intro g _
    have := ha ((ConjAct.ofConjAct k)⁻¹ * g * ConjAct.ofConjAct k) (ConjAct.ofConjAct k)
    rw [← this]
    simp [mul_assoc]

omit [Fintype G] in
theorem finite_subgroup [Finite G] : Finite (Subgroup G) :=
  Finite.of_injective _ SetLike.coe_injective

/-- Every element lies in exactly one generator set: `Σ_g a(g) = Σ_C a*(C)` over all
subgroups `C` (the noncyclic ones contribute `0`). -/
theorem sum_eq_finsum_genSum (a : G → R) :
    ∑ g, a g = ∑ᶠ C : Subgroup G, genSum a C := by
  classical
  have := finite_subgroup (G := G)
  let _ := Fintype.ofFinite (Subgroup G)
  rw [finsum_eq_sum_of_fintype]
  have := Finset.sum_fiberwise (s := (univ : Finset G)) (g := fun g ↦ Subgroup.zpowers g) a
  rw [← this]
  refine Finset.sum_congr rfl fun C _ ↦ ?_
  unfold genSum
  congr 1

/-- **Sums over a finite group by conjugacy classes of cyclic subgroups** (tom Dieck,
*Transformation Groups*, display II(5.8)): for a class function `a`,
`Σ_g a(g) = Σ_(C) [G : NC] a*(C)`, the sum over the conjugacy classes `(C)` of subgroups with a
representative `C` of each; only cyclic classes contribute. -/
theorem sum_eq_sum_conjClasses_index_smul_genSum (a : G → R)
    (ha : ∀ g h : G, a (h * g * h⁻¹) = a g) :
    ∑ g, a g = ∑ᶠ ω : MulAction.orbitRel.Quotient (ConjAct G) (Subgroup G),
      (Subgroup.normalizer (ω.out : Set G)).index • genSum a ω.out := by
  classical
  have := finite_subgroup (G := G)
  let _ := Fintype.ofFinite (Subgroup G)
  let _ := Fintype.ofFinite (MulAction.orbitRel.Quotient (ConjAct G) (Subgroup G))
  rw [sum_eq_finsum_genSum, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  rw [← (MulAction.selfEquivSigmaOrbits (ConjAct G) (Subgroup G)).symm.sum_comp,
    Fintype.sum_sigma]
  refine Fintype.sum_congr _ _ fun ω ↦ ?_
  have hconst : ∀ C : MulAction.orbit (ConjAct G) ω.out, genSum a C = genSum a ω.out := by
    rintro ⟨C, k, rfl⟩
    exact genSum_conjAct_smul a ha k _
  have he : ∀ y : MulAction.orbit (ConjAct G) ω.out,
      genSum a ((MulAction.selfEquivSigmaOrbits (ConjAct G) (Subgroup G)).symm ⟨ω, y⟩) =
        genSum a ω.out := fun y ↦ hconst y
  rw [Fintype.sum_congr _ _ he, Finset.sum_const, Finset.card_univ,
    ← Nat.card_eq_fintype_card, card_orbit_conjAct]

end TopComb
