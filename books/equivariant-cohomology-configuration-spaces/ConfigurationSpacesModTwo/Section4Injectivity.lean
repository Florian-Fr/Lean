module

public import TopComb.ConfigurationRestriction.AllDimensions

/-!
# The Injectivity Theorem (Section 4)

Theorem 4.1 for all finite `d ≥ 2`. The space `Pe(ℝ^d,2^m)/𝒮_{2^m}` is `WreathTower (d - 1) m`, the
quotient of `WreathTower.SphereProduct (d - 1) m` by `orbitProj (d - 1) m`, and `F(ℝ^d,n)/𝔖_n` is
`UnorderedEuclidean d n`. The map `ρ_{d,2^m}` induced by `ecy_{d,2^m}` is
`ConfigurationRestriction.orbitSphereEpicycles (d - 1)`; its values are given in
`theorem_4_1_map`. The number `ε` is the parameter of the epicycles in Definition 2.1. The
configurations have values in `ℝ^{(d-1)+1}`, and `(d - 1) + 1 = d` for `d ≥ 2`.

The proof is by induction on `m`. A class in the kernel of `ρ_{d,2^{m+1}}^*` restricts to zero on
pairs of configurations of `2^m` points. The classes that restrict to zero on pairs form a space of
dimension `C(m + d - 1, m + 1)` (`theorem_4_1_kernel`). It is spanned by monomials in the
Stiefel–Whitney classes of the bundle `ξ_{ℝ^d,2^{m+1}}`, and the images of these monomials under
`ρ_{d,2^{m+1}}^*` are linearly independent. The dimension is computed with the cells of the
configuration space, in place of the homology operations in Sections 4.2 and 4.3 of the text.
-/

@[expose] public section

noncomputable section

open TopComb TopComb.Height TopComb.WreathTower TopComb.ConfigurationRestriction
open TopComb.Geometry (UnorderedEuclidean)
open TopComb.Postnikov (pull)
open Module

namespace ConfigurationSpacesModTwo

/-- The map `ρ_{d,2^m} : Pe(ℝ^d,2^m)/𝒮_{2^m} → F(ℝ^d,2^m)/𝔖_{2^m}` sends the class of `y` to the
set of the points `ecy_{d,2^m}(y)`. -/
theorem theorem_4_1_map (d : ℕ) {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1 / 3) (m : ℕ)
    (y : SphereProduct (d - 1) m) :
    orbitSphereEpicycles (d - 1) h0 h1 m (orbitProj (d - 1) m y) =
      Configuration.proj (d - 1 + 1) (2 ^ m) (epicycleConf (d - 1) h0 h1 m y) :=
  orbitSphereEpicycles_orbitProj h0 h1 m y

/-- The kernel of the restriction to pairs in the proof of **Theorem 4.1**: the classes of
`F(ℝ^d,2^{m+1})/𝔖_{2^{m+1}}` that restrict to zero on pairs of configurations of `2^m` points,
placed in the balls of radius `1/2` around `-e₀` and `e₀`, form a space of dimension
`C(m + d - 1, m + 1)`. -/
theorem theorem_4_1_kernel {d : ℕ} (hd : 2 ≤ d) (m : ℕ) :
    finrank F (LinearMap.ker (pullLinear (halfMap (d - 1) m (leftPole (d - 1))))) =
      (m + (d - 1)).choose (m + 1) :=
  finrank_ker_halfMap_eq (Nat.le_sub_one_of_lt hd) m

/-- **Theorem 4.1** for finite `d`. Let `d ≥ 2` and `m ≥ 0`. The homomorphism
`ρ_{d,2^m}^* : H*(F(ℝ^d,2^m)/𝔖_{2^m}; 𝔽₂) → H*(Pe(ℝ^d,2^m)/𝒮_{2^m}; 𝔽₂)` induced by the map
`ecy_{d,2^m}` is a monomorphism. -/
theorem theorem_4_1 {d : ℕ} (hd : 2 ≤ d) {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1 / 3) (m n : ℕ) :
    Function.Injective (pull (orbitSphereEpicycles (d - 1) h0 h1 m) R n) :=
  pull_orbitSphereEpicycles_injective (Nat.le_sub_one_of_lt hd) h0 h1 m n

end ConfigurationSpacesModTwo
