module

public import Mathlib.GroupTheory.Perm.Sign
public import TopComb.Hom.CellSigns

/-!
# Orientations of products of simplices and permutations

The standard orientation of a product of simplices depends on the order of the vertices and on the
order of the factors. A permutation of the vertices of the factors changes it by the product of the
signs of the permutations of the factors (`ProductComplex.mapSign_perm`), and the exchange of two
adjacent factors changes it by `(-1)^(a * b)`, where `a` and `b` are the dimensions of the two
factors (`ProductComplex.comapSign_swap`).

* `inversions_swap`, `neg_one_pow_inversions_eq_sign`: the parity of the number of inversions of a
  permutation is its sign.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: Subsection 20.6.1, p. 369.
-/

@[expose] public section

open Finset

namespace TopComb

variable {ι : Type*} [LinearOrder ι]

/-- The only inversion of the transposition of two adjacent elements is the pair of these
elements. -/
theorem inversions_swap [Fintype ι] {a b : ι} (h : a ⋖ b) (c : ι → ι → ℕ) :
    inversions (Equiv.swap a b) univ c = c a b := by
  unfold inversions
  have key : ∀ x y, (x < y ∧ Equiv.swap a b y < Equiv.swap a b x) ↔ x = a ∧ y = b := by
    intro x y
    constructor
    · rintro ⟨h₁, h₂⟩
      rcases eq_or_ne x a with rfl | hxa
      · refine ⟨rfl, ?_⟩
        by_contra hy
        rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h₁.ne' hy] at h₂
        exact h.2 h₁ h₂
      · exfalso
        rcases eq_or_ne x b with rfl | hxb
        · rw [Equiv.swap_apply_right,
            Equiv.swap_apply_of_ne_of_ne (h.1.trans h₁).ne' h₁.ne'] at h₂
          exact (h.1.trans h₁).not_gt h₂
        · rw [Equiv.swap_apply_of_ne_of_ne hxa hxb] at h₂
          rcases eq_or_ne y a with rfl | hya
          · rw [Equiv.swap_apply_left] at h₂
            exact (h₁.trans h.1).not_gt h₂
          · rcases eq_or_ne y b with rfl | hyb
            · rw [Equiv.swap_apply_right] at h₂
              exact h.2 h₂ h₁
            · rw [Equiv.swap_apply_of_ne_of_ne hya hyb] at h₂
              exact h₁.not_gt h₂
    · rintro ⟨rfl, rfl⟩
      rw [Equiv.swap_apply_left, Equiv.swap_apply_right]
      exact ⟨h.1, h.1⟩
  simp only [key]
  rw [sum_eq_single a (fun x _ hx => sum_eq_zero fun y _ => ite_eq_right fun h' => hx h'.1)
    (fun h => absurd (mem_univ _) h), sum_eq_single b
    (fun x _ hx => ite_eq_right fun h' => hx h'.2) (fun h => absurd (mem_univ _) h),
    ite_eq_left ⟨rfl, rfl⟩]

/-- The parity of the number of inversions of a permutation is its sign. -/
theorem neg_one_pow_inversions_eq_sign [Fintype ι] (σ : Equiv.Perm ι) :
    (-1 : ℤˣ) ^ inversions σ univ (fun _ _ => 1) = Equiv.Perm.sign σ := by
  classical
  rcases subsingleton_or_nontrivial ι with hι | hι
  · rw [Subsingleton.elim σ 1, Equiv.Perm.sign_one, Equiv.Perm.coe_one, inversions_id, pow_zero]
  · let F : Equiv.Perm ι →* ℤˣ :=
      { toFun := fun σ => (-1) ^ inversions σ univ (fun _ _ => 1)
        map_one' := by rw [Equiv.Perm.coe_one, inversions_id, pow_zero]
        map_mul' := fun σ τ => by
          obtain ⟨k, hk⟩ := even_inversions_comp (f := τ) (g := σ) (s := univ)
            (σ.injective.comp τ.injective).injOn (c := fun _ _ => 1) (fun _ _ => rfl)
            (c' := fun _ _ => 1) fun _ _ _ _ => rfl
          rw [image_univ_equiv] at hk
          rw [← pow_add, Equiv.Perm.coe_mul]
          refine neg_one_pow_congr ?_
          rw [Nat.even_iff, Nat.even_iff]
          omega }
    obtain ⟨a, b, hab⟩ := exists_pair_lt ι
    obtain ⟨c, hc, -⟩ := exists_covBy_le_of_lt hab
    have hF : Function.Surjective F := fun u => by
      rcases Int.units_eq_one_or u with rfl | rfl
      · exact ⟨1, map_one F⟩
      · exact ⟨Equiv.swap a c, by
          change (-1 : ℤˣ) ^ inversions (Equiv.swap a c) univ _ = -1
          rw [inversions_swap hc, pow_one]⟩
    exact DFunLike.congr_fun (Equiv.Perm.eq_sign_of_surjective_hom hF) σ

theorem inversions_subtypePerm (σ : Equiv.Perm ι) (s : Finset ι)
    (h : ∀ x, σ x ∈ s ↔ x ∈ s) (c : ι → ι → ℕ) :
    inversions (σ.subtypePerm h) univ (fun x y => c x y) = inversions σ s c := by
  unfold inversions
  rw [← sum_coe_sort s]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_coe_sort s]
  rfl
namespace ProductComplex

universe u

variable {V W : Type u} [LinearOrder V] [Fintype V] [LinearOrder W]

omit [LinearOrder V] in
/-- **Permutation of the vertices**: if a permutation `σ` of the vertices maps every factor of `η`
onto itself, its sign on `η` is the product of the signs of the permutations of the factors. -/
theorem mapSign_perm (σ : Equiv.Perm W) (η : V → NonemptyFinset W)
    (h : ∀ v x, σ x ∈ (η v).1 ↔ x ∈ (η v).1) :
    mapSign σ η = ∏ v, (Equiv.Perm.sign (σ.subtypePerm (h v)) : ℤ) := by
  unfold mapSign
  rw [← prod_pow_eq_pow_sum]
  refine prod_congr rfl fun v _ => ?_
  have h' := congrArg Units.val (neg_one_pow_inversions_eq_sign (σ.subtypePerm (h v)))
  rw [← inversions_subtypePerm σ (η v).1 (h v)]
  push_cast at h'
  convert h'

omit [LinearOrder W] in
/-- **Exchange of two adjacent factors**: the sign is `(-1)^(a * b)`, where `a` and `b` are the
dimensions of the two factors. -/
theorem comapSign_swap {v v' : V} (h : v ⋖ v') (η : V → NonemptyFinset W) :
    comapSign (Equiv.swap v v') η = (-1) ^ ((#(η v).1 - 1) * (#(η v').1 - 1)) := by
  rw [comapSign, inversions_swap h, Equiv.swap_apply_left, Equiv.swap_apply_right, mul_comm]

end ProductComplex

end TopComb
