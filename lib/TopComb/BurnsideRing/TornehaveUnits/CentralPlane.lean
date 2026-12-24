module

public import TopComb.BurnsideRing.TornehaveUnits.UnitOperations
public import TopComb.GroupTheory.NormalPlane

/-!
# Units of the Burnside ring and central subgroups `ℤ/2 × ℤ/2`

Let `E` be a central subgroup of a finite group `G` which is isomorphic to `ℤ/2 × ℤ/2`, and let
`Z₁, Z₂, Z₃` be its subgroups of order 2. Every unit `x` of the Burnside ring `A(G)` satisfies
`φ_H(x) = φ_{HZ₁}(x) φ_{HZ₂}(x) φ_{HZ₃}(x)` for all subgroups `H`. Hence `x` is the product of three
units which are inflated from the quotients `G/Zᵢ` (`eq_mul_inflatePart`). If all units of the
Burnside rings of the proper quotients of `G` come from real representations, then so does `x`
(`isRealized_of_central_plane`).
-/

@[expose] public section

noncomputable section

open Subgroup TopComb.BorelSmith

universe u

namespace TopComb.TornehaveUnits

open BurnsideRing

variable {G : Type u} [Group G] [Finite G]

/-- For two central elements `a` and `b` with `a² = b² = 1` a unit `x` of `A(G)` is the product of
the elements inflated from the quotients by `⟨a⟩`, `⟨b⟩` and `⟨ab⟩`. -/
theorem eq_mul_inflatePart {x : BurnsideRing G} (hx : HasSignMarks x) {a b : G}
    (haZ : a ∈ center G) (hbZ : b ∈ center G) (ha : a * a = 1) (hb : b * b = 1)
    [(zpowers a).Normal] [(zpowers b).Normal] [(zpowers (a * b)).Normal] :
    x = inflatePart (zpowers a) x * inflatePart (zpowers b) x *
      inflatePart (zpowers (a * b)) x := by
  refine ext_mark fun H => ?_
  rw [map_mul, map_mul, mark_inflatePart, mark_inflatePart, mark_inflatePart]
  exact mark_eq_mul_of_involutions hx H ha hb (mem_center_iff.1 hbZ a)
    (center_le_normalizer _ haZ) (center_le_normalizer _ hbZ)

/-- **Central subgroups `ℤ/2 × ℤ/2`.** Let `E ≅ ℤ/2 × ℤ/2` be a central subgroup of `G`. If the
units of `A(G/N)` come from real representations for all normal subgroups `N ≠ 1`, then the units of
`A(G)` do so, too. -/
theorem isRealized_of_central_plane {E : Subgroup G} (hE : E ≤ center G) (e : E ≃* Plane 2)
    (hN : ∀ (N : Subgroup G) [N.Normal], N ≠ ⊥ → ∀ y : BurnsideRing (G ⧸ N), HasSignMarks y →
      IsRealized y) {x : BurnsideRing G} (hx : HasSignMarks x) : IsRealized x := by
  have hsq : ∀ i : Plane 2, i * i = 1 := by decide
  let a := e.symm (.ofAdd (1, 0))
  let b := e.symm (.ofAdd (0, 1))
  have ha : (a : G) * a = 1 := by
    rw [← coe_mul, ← map_mul, hsq, map_one, coe_one]
  have hb : (b : G) * b = 1 := by
    rw [← coe_mul, ← map_mul, hsq, map_one, coe_one]
  have h1 (i : Plane 2) (hi : i ≠ 1) : zpowers (e.symm i : G) ≠ ⊥ := by
    rw [Ne, zpowers_eq_bot, OneMemClass.coe_eq_one, map_eq_one_iff e.symm e.symm.injective]
    exact hi
  have hab : (a : G) * b = (e.symm (.ofAdd (1, 1)) : G) := by
    rw [← coe_mul, ← map_mul]
    rfl
  have := normal_of_le_center (zpowers_le.2 (hE a.2))
  have := normal_of_le_center (zpowers_le.2 (hE b.2))
  have := normal_of_le_center (zpowers_le.2 (mul_mem (hE a.2) (hE b.2)))
  rw [eq_mul_inflatePart hx (hE a.2) (hE b.2) ha hb]
  refine ((isRealized_inflatePart _ (hN _ (h1 _ (by decide))) hx).mul
    (isRealized_inflatePart _ (hN _ (h1 _ (by decide))) hx)).mul
    (isRealized_inflatePart _ (hN _ ?_) hx)
  rw [hab]
  exact h1 _ (by decide)

end TopComb.TornehaveUnits
