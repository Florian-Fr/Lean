module

public import TopComb.TransformationGroups.EquivariantJoinMapsCohomology

@[expose] public section

/-!
# Groups of odd order acting on subgroups of the integers

* `TopComb.rho_eq_self_of_injective`: a finite group of odd order acts trivially on an abelian group
  which is isomorphic to a subgroup of `ℤ`;
* `TopComb.subsingleton_groupCohomology_of_injective`: the cohomology of a cyclic group of odd order
  with coefficients in such a group vanishes in odd degrees;
* `TopComb.subsingleton_groupCohomology_homotopyRep_of_injective`: this holds in particular for the
  homotopy groups `π_i(M)`, `i ≥ 3` odd, of a `G`-space `M` at a fixed point.

These are the coefficients for which G. E. Bredon, *Introduction to Compact Transformation Groups*,
Section VI.11 is applied to the special unitary groups.
-/

noncomputable section

open CategoryTheory Function

namespace TopComb

/-- **A finite group of odd order acts trivially on an abelian group which is isomorphic to a
subgroup of `ℤ`.** -/
theorem rho_eq_self_of_injective {C : Type} [Group C] (hC : Odd (Nat.card C)) (A : Rep ℤ C)
    (Φ : A →+ ℤ) (hΦ : Injective Φ) (g : C) (a : A) : A.ρ g a = a := by
  obtain rfl | ha := eq_or_ne a 0
  · exact map_zero _
  have h0 : Φ a ≠ 0 := fun h => ha (hΦ (h.trans (map_zero Φ).symm))
  have h1 : ∀ k : ℕ, Φ (A.ρ (g ^ k) a) * Φ a ^ k = Φ (A.ρ g a) ^ k * Φ a := fun k => by
    induction k with
    | zero => rw [pow_zero, map_one, pow_zero, pow_zero, mul_one, one_mul]; rfl
    | succ k ih =>
      have h2 : Φ (A.ρ (g ^ k) a) • A.ρ g a = Φ a • A.ρ g (A.ρ (g ^ k) a) := by
        rw [← map_zsmul, ← map_zsmul]
        refine congrArg _ (hΦ ?_)
        rw [map_zsmul, map_zsmul, smul_eq_mul, smul_eq_mul, mul_comm]
      have h3 := congrArg Φ h2
      rw [map_zsmul, map_zsmul, smul_eq_mul, smul_eq_mul] at h3
      have h4 : A.ρ (g ^ (k + 1)) a = A.ρ g (A.ρ (g ^ k) a) := by
        rw [pow_succ', map_mul]; rfl
      rw [h4]
      linear_combination (-(Φ a) ^ k) * h3 + Φ (A.ρ g a) * ih
  have h2 := h1 (Nat.card C)
  rw [pow_card_eq_one', map_one] at h2
  change Φ a * _ = _ at h2
  rw [mul_comm] at h2
  exact hΦ (hC.strictMono_pow.injective (mul_right_cancel₀ h0 h2)).symm

/-- **The cohomology of a finite cyclic group of odd order with coefficients in a representation on
a subgroup of `ℤ` vanishes in odd degrees.** -/
theorem subsingleton_groupCohomology_of_injective {C : Type} [CommGroup C] [IsCyclic C]
    (hC : Odd (Nat.card C)) (A : Rep.{0} ℤ C) (Φ : A →+ ℤ) (hΦ : Injective Φ) {i : ℕ}
    (hi : Odd i) : Subsingleton (groupCohomology A i) := by
  have : Finite C := Nat.finite_of_card_ne_zero hC.pos.ne'
  have : Fintype C := Fintype.ofFinite C
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := C)
  have hπ : Surjective (Rep.FiniteCyclicGroup.groupCohomologyπOdd A g hg i hi) :=
    (ModuleCat.epi_iff_surjective _).1 inferInstance
  have h (z : LinearMap.ker A.norm.asHom.hom.toLinearMap) : z = 0 := by
    have h1 : A.ρ.norm z.1 = 0 := z.2
    rw [Representation.norm, LinearMap.sum_apply,
      Finset.sum_congr rfl fun g _ => rho_eq_self_of_injective hC A Φ hΦ g z.1, Finset.sum_const,
      Finset.card_univ] at h1
    refine Subtype.ext (hΦ ?_)
    have h2 := congrArg Φ h1
    rw [map_nsmul, map_zero, smul_eq_zero] at h2
    exact (h2.resolve_left Fintype.card_ne_zero).trans (map_zero Φ).symm
  refine ⟨fun a b => ?_⟩
  obtain ⟨x, rfl⟩ := hπ a
  obtain ⟨y, rfl⟩ := hπ b
  rw [h x, h y]

/-- `Hⁱ(G; π_i(M)) = 0` for a cyclic group `G` of odd order and odd `i ≥ 3`, if `π_i(M)` is
isomorphic to a subgroup of `ℤ`. -/
theorem subsingleton_groupCohomology_homotopyRep_of_injective {G M : Type} [Group G] [IsCyclic G]
    (hG : Odd (Nat.card G)) [TopologicalSpace M] [MulAction G M] [ContinuousConstSMul G M] {x : M}
    (hx : ∀ g : G, g • x = x) {i : ℕ} (hi : Odd i)
    (Φ : Additive (HomotopyGroup (Fin (i + 2)) M x) →+ ℤ) (hΦ : Injective Φ) :
    Subsingleton (groupCohomology (homotopyRep hx i) (i + 2)) := by
  let : CommGroup G := IsCyclic.commGroup
  exact subsingleton_groupCohomology_of_injective hG (homotopyRep hx i) Φ hΦ
    (hi.add_even even_two)

end TopComb
