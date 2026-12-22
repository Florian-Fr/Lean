module

public import TopComb.Cech.FreeActions
public import TopComb.GroupTheory.CyclicAbelianPGroup

/-!
# Free p-group actions on mod p cohomology spheres

The tower detecting a noncyclic abelian subgroup has the same prime as the acting
group. Thus the Smith obstruction only needs cohomology with coefficients in that field.
-/

@[expose] public section

namespace TopComb.Cech

universe u

variable {p : ℕ} [hp : Fact p.Prime] {G : Type*} [Group G] [Finite G]
  {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] [MulAction G X]
  [ContinuousConstSMul G X]

/-- A finite p-group acting freely on a finitistic mod p Čech cohomology sphere is
cyclic or generalized quaternion. -/
theorem cyclic_or_quaternion_of_free (hG : IsPGroup p G) (hX : Finitistic X) {n : ℕ}
    (hsph : IsModCohomologySphere p X n) (hfree : ∀ (g : G) (x : X), g • x = x → g = 1) :
    IsCyclic G ∨ (p = 2 ∧ ∃ k : ℕ, Nonempty (QuaternionGroup (2 ^ (k + 1)) ≃* G)) := by
  apply cyclic_or_quaternion_of_abelian_subgroups_cyclic hG
  intro H hH
  by_contra hcyc
  obtain ⟨q, hq, S, A, hAn, hA, hSA, b, hbA, hbp⟩ :=
    Smith.exists_tower_of_not_isCyclic (H := H) (fun a b => Subtype.ext (hH _ a.2 _ b.2)) hcyc
  obtain ⟨j, hj⟩ := IsPGroup.iff_card.mp (((hG.to_subgroup H).to_subgroup S).to_subgroup A)
  have hqp : q = p := (Nat.prime_dvd_prime_iff_eq hq hp.out).mp
    (hq.dvd_of_dvd_pow (hA.symm.trans hj).dvd)
  subst hqp
  have hfreeS := Smith.free_subgroup (Smith.free_subgroup hfree H) S
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact false_of_free_of_even (G := S) hX A hA hSA hfreeS hsph ⟨0, rfl⟩
  · exact false_of_free_of_one_le (G := S) hX A hA hbA hbp hfreeS hn hsph

end TopComb.Cech
