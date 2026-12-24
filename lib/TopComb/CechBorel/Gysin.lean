module

public import TopComb.CechBorel.ClassifyingCohomology

@[expose] public section

/-!
# Gysin sequences and multiplication by `t` in high degrees

For a group `G` of order two the sequence
`Ȟⁿ_G(X, A) → Ȟⁿ(X, A) → Ȟⁿ_G(X, A) → Ȟⁿ⁺¹_G(X, A) → Ȟⁿ⁺¹(X, A)` of the restriction to the
fibre, the transfer and the product with `s ∈ H¹(BG; ℤ_2)` is exact (`CechBorel.exact_gysin_two`,
`CechBorel.exact_gysin_two_transfer`). For every prime `p` and a group `G` of order `p` the
product with `t ∈ H²(BG; ℤ_p)` is bijective on `Ȟⁿ_G(X, A; ℤ_p)` in the degrees `n > m` if
`Ȟⁱ(X, A; ℤ_p) = 0` for `i > m` (`CechBorel.bijective_t_of_large`).
-/

noncomputable section

open CategoryTheory TopComb.Smith TopComb.Cech
open scoped Pointwise

namespace TopComb.CechBorel

universe u

variable (p : ℕ) [Fact p.Prime] {G : Type} [Group G] (hG : Nat.card G = p) {X : Type u}
  [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X] [T2Space X] (g : G)
  (hg : ∀ x : G, x ∈ Subgroup.zpowers g) (A : Set X)

/-- **For `p = 2` the difference is the sum**: `gφ − φ = Σ φ`, a constant function. -/
theorem diffCoeff_eq_of_two [Finite G] (hp : p = 2) : (diffCoeff.{u} hg).toLinearMap =
    (constKernel.{u} hG).toLinearMap ∘ₗ (sumCoeff.{u} p G).toLinearMap := by
  classical
  let _ := Fintype.ofFinite G
  refine LinearMap.ext fun φ => ?_
  obtain ⟨a, ha⟩ := (bijective_constKernel_two.{u} hG hp).2 ((diffCoeff.{u} hg).toLinearMap φ)
  have h₁ : a = (φ : G → Fp.{u} p) (1 * g) - (φ : G → Fp.{u} p) 1 :=
    congrFun (f := (_ : G → Fp.{u} p)) (congrArg Subtype.val ha) 1
  have hg1 : (1 : G) ≠ g := fun h => by
    have : Subsingleton G := ⟨fun x y => by
      obtain ⟨_, rfl⟩ := hg x
      obtain ⟨_, rfl⟩ := hg y
      simp [← h]⟩
    have := Nat.card_of_subsingleton (1 : G)
    omega
  have h₂ : (sumCoeff.{u} p G).toLinearMap φ = (φ : G → Fp.{u} p) 1 + (φ : G → Fp.{u} p) g := by
    refine (sumCoeff_apply p G φ).trans ?_
    rw [← Finset.sum_pair hg1]
    refine Finset.sum_congr (Finset.eq_univ_of_card _ ?_).symm fun _ _ => rfl
    rw [Finset.card_pair hg1, ← Nat.card_eq_fintype_card, hG, hp]
  have h₃ : ∀ x : Fp.{u} p, -x = x := by
    have h : ∀ y : ZMod 2, -y = y := by decide
    subst hp
    exact fun x => ULift.down_injective (h x.down)
  refine ha.symm.trans (congrArg _ (h₁.trans ?_))
  rw [one_mul, sub_eq_add_neg, h₃, add_comm]
  exact h₂.symm

/-- **The Gysin sequence for `p = 2`**: `Ȟⁿ_G(X, A) → Ȟⁿ⁺¹_G(X, A) → Ȟⁿ⁺¹(X, A)`, the product
with `s` and the restriction to the fibre, is exact. -/
theorem exact_gysin_two (hp : p = 2) (n : ℕ) (hA' : ∀ g : G, g • A ⊆ A) :
    Function.Exact (act Set.univ A (trivialCoeff G (Fp.{u} p)) (Nat.add_comm 1 n) (sOne p hG g hg))
      (toCech (G := G) A (Fp.{u} p) (n + 1)).hom := fun y => by
  have := finite_of_card hG
  refine (exact_fromKernel_toCech p A hA' hg n y).trans ⟨fun ⟨x, hx⟩ => ?_, fun ⟨x, hx⟩ =>
    ⟨_, (sOne_act p A hA' hG g hg n x).symm.trans hx⟩⟩
  obtain ⟨z, rfl⟩ := (bijective_coeffCohomologyMap (A := Set.univ) (B := A) _
    (bijective_constKernel_two hG hp) n).2 x
  exact ⟨z, (sOne_act p A hA' hG g hg n z).trans hx⟩

/-- **The Gysin sequence for `p = 2`, continued with the transfer**:
`Ȟⁿ_G(X, A) → Ȟⁿ(X, A) → Ȟⁿ_G(X, A) → Ȟⁿ⁺¹_G(X, A)` is exact. -/
theorem exact_gysin_two_transfer (hp : p = 2) (n : ℕ) (hA' : ∀ g : G, g • A ⊆ A) :
    Function.Exact (toCech (G := G) A (Fp.{u} p) n).hom (transfer p A hA' hG n).hom ∧
    Function.Exact (transfer p A hA' hG n).hom
      (act Set.univ A (trivialCoeff G (Fp.{u} p)) (Nat.add_comm 1 n) (sOne p hG g hg)) := by
  have := finite_of_card hG
  have hj := bijective_coeffCohomologyMap (A := Set.univ) (B := A) _
    (bijective_constKernel_two.{u} hG hp) n
  have e : ∀ x, (diffToKernel A hA' hg n).hom x =
      (coeffCohomologyMap Set.univ A (constKernel.{u} hG) n).hom
        ((transfer p A hA' hG n).hom x) := fun x =>
    (coeffCohomologyMap_comp_apply _ _ _ (diffCoeff_eq_of_two p hG g hg hp) n _).symm
  refine ⟨fun y => (exact_kernelToCech_transfer p A hA' n y).trans ⟨fun ⟨x, hx⟩ => ?_,
    fun ⟨x, hx⟩ => ⟨_, (kernelToCech_constKernel p A hA' hG x).trans hx⟩⟩, fun y => ?_⟩
  · obtain ⟨z, rfl⟩ := hj.2 x
    exact ⟨z, (kernelToCech_constKernel p A hA' hG z).symm.trans hx⟩
  · rw [sOne_act p A hA' hG g hg n y]
    refine (exact_diff_fromKernel p A hA' hg n _).trans ⟨fun ⟨x, hx⟩ =>
      ⟨x, hj.1 ((e x).symm.trans hx)⟩, fun ⟨x, hx⟩ => ⟨x, (e x).trans (congrArg _ hx)⟩⟩

/-- **Multiplication by `t` in high degrees**: if `Ȟⁱ(X, A; ℤ_p) = 0` for `i > m`, the product
with `t` is a bijection `Ȟⁿ_G(X, A; ℤ_p) → Ȟⁿ⁺²_G(X, A; ℤ_p)` for `n > m`. -/
theorem bijective_t_of_large (hA' : ∀ g : G, g • A ⊆ A) (m : ℕ)
    (hm : ∀ i > m, Subsingleton (Cech.cohomology PUnit.{1} X A (Fp.{u} p) i)) (n : ℕ)
    (hn : m < n) : Function.Bijective
      (act Set.univ A (trivialCoeff G (Fp.{u} p)) (Nat.add_comm 2 n) (tTwo p hG g hg)) := by
  have := finite_of_card hG
  have h₁ := bijective_toKernelConnecting (G := G) p A hA' (n := n) (fun x => by
    have := hm n hn
    rw [Subsingleton.elim x 0, map_zero]) (hm (n + 1) (by omega))
  have h₂ := bijective_fromKernelConnecting p A hA' hg (n := n + 1) (fun x => by
    have := hm (n + 1) (by omega)
    rw [Subsingleton.elim x 0, map_zero]) (hm (n + 1 + 1) (by omega))
  exact (congrArg Function.Bijective (funext fun x => (tTwo_act p A hA' hG g hg n x).symm)).mp
    (h₂.comp h₁)

end TopComb.CechBorel
