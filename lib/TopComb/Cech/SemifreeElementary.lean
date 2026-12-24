module

public import TopComb.Cech.SemifreePGroup
public import TopComb.Cech.IntegralSpheres

/-!
# Semifree actions of `ℤ_p ⊕ ℤ_p` on spheres

Exercise III.10 of Bredon, *Introduction to Compact Transformation Groups* (p. 168):
`ℤ_p ⊕ ℤ_p` cannot act semifreely on a finitistic mod `p` cohomology `n`-sphere with fixed set a
mod `p` cohomology `r`-sphere, `−1 ≤ r < n`, where the empty set is the sphere of dimension `−1`.
By `Cech.fixed_sphere_of_semifree_of_card_eq_prime_sq` the fixed set of a semifree action is a
mod `p` cohomology `n`-sphere, and the dimension of a mod `p` cohomology sphere is unique.

* `Cech.not_semifree_of_card_eq_prime_sq`: the statement for noncyclic groups of order `p²`.
-/

@[expose] public section

noncomputable section

namespace TopComb.Cech

open MulAction

universe u

variable {G : Type*} [Group G] [Finite G] {X : Type u} [TopologicalSpace X] [T2Space X]
  [ParacompactSpace X] [MulAction G X] [ContinuousConstSMul G X] {p : ℕ} [Fact p.Prime]

/-- **No semifree actions of `ℤ_p ⊕ ℤ_p` with a fixed sphere of smaller dimension** (Bredon,
*Introduction to Compact Transformation Groups*, Exercise III.10, p. 168): let `G` be a noncyclic
group of order `p²` acting on a finitistic mod `p` Čech cohomology `n`-sphere `X`. If the fixed
set is empty or a mod `p` Čech cohomology `r`-sphere with `r < n`, then the action is not
semifree: some `g ≠ 1` fixes a point that is not fixed by `G`. -/
theorem not_semifree_of_card_eq_prime_sq (hX : Finitistic X) (hG : Nat.card G = p ^ 2)
    (hcyc : ¬ IsCyclic G) {n : ℕ} (hS : IsModCohomologySphere p X n)
    (hF : IsEmpty (fixedPoints G X) ∨ ∃ r < n, IsModCohomologySphere p (fixedPoints G X) r) :
    ¬ ∀ (g : G) (x : X), x ∉ fixedPoints G X → g • x = x → g = 1 := by
  intro hfree
  have h := fixed_sphere_of_semifree_of_card_eq_prime_sq
    (fun g x hg hx => not_not.1 fun hxF => hg (hfree g x hxF hx)) hX hG hcyc hS
  rcases hF with hF | ⟨r, hr, hF⟩
  · exact (not_isEmpty_iff.2 (nonempty_of_isModCohomologySphere h)) hF
  · exact hr.ne (hF.eq h)

end TopComb.Cech
