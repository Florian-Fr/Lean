module

public import TopComb.WreathSquare.ElementaryAbelianRegular
public import TopComb.WreathSquare.InfiniteTower
public import TopComb.WreathSquare.SylowGroupCohomology
public import TopComb.WreathSquare.TowerQuotient

/-!
# The Ptolemaic epicycles (Section 2) and the Injectivity Theorem for `d = ∞` (Section 4)

* Definition 2.1. The space `Pe(ℝ^d,2^m)` is `WreathTower.SphereProduct (d - 1) m` for finite `d`
  and `WreathTower.InfiniteSphereProduct m` for `d = ∞`; the group `𝒮_{2^m}` is
  `WreathTower.IteratedWreath m`, with the elements `pair h₁ h₂` and `swap m = ω`, and
  `ι_m : 𝒮_{2^m} → 𝔖_{2^m}` is `WreathTower.sylowHom m`. The map `ecy_{∞,2^m}` is
  `WreathTower.epicycles`. The definition is by recursion on `m`; the theorems `definition_2_1_…`
  are the formulas of the text.
* Proposition 2.6: the space `Pe(ℝ^∞,2^m)` is contractible with a free action of `𝒮_{2^m}`.
* Definition 2.7: the elementary abelian group `E_m ⊆ 𝒮_{2^m}`.
* Theorem 4.1 for `d = ∞`.

The letters `1, …, 2^m` are the elements of `Fin (2 ^ m)`, and `blocks m` is the decomposition of
the letters of `𝔖_{2^{m+1}}` into two blocks, `i` and `i + 2^m`. The space `ℝ^∞` is the space of
finitely supported sequences with the finest vector space topology.
-/

@[expose] public section

noncomputable section

open TopComb TopComb.Height TopComb.WreathTower TopComb.GroupCohomologyTwo
open TopComb.Postnikov (pull)
open Equiv (Perm)

namespace ConfigurationSpacesModTwo

/-! ### Definition 2.1 -/

/-- **Definition 2.1**, the space `Pe(ℝ^d,2^m)` for `d = k + 1`: a point for `m = 0`, and
`Pe(ℝ^d,2^{m+1}) = (Pe(ℝ^d,2^m) × Pe(ℝ^d,2^m)) × S^{d-1}`. -/
theorem definition_2_1_space (k m : ℕ) : SphereProduct k 0 = PUnit ∧
    SphereProduct k (m + 1) = (SphereProduct k m × SphereProduct k m × Examples.Sphere k) :=
  ⟨rfl, sphereProduct_succ k m⟩

/-- **Definition 2.1**, the action (12) of `𝒮_{2^{m+1}} = (𝒮_{2^m} × 𝒮_{2^m}) ⋊ ℤ/2` on
`Pe(ℝ^d,2^{m+1})` for finite `d`. -/
theorem definition_2_1_action {k m : ℕ} (h₁ h₂ : IteratedWreath m) (y₁ y₂ : SphereProduct k m)
    (x : Examples.Sphere k) :
    pair h₁ h₂ • join y₁ y₂ x = join (h₁ • y₁) (h₂ • y₂) x ∧
      (swap m * pair h₁ h₂) • join y₁ y₂ x = join (h₂ • y₂) (h₁ • y₁) (-x) :=
  ⟨pair_smul h₁ h₂ y₁ y₂ x, swap_mul_pair_smul h₁ h₂ y₁ y₂ x⟩

/-- **Definition 2.1**, the action (12) for `d = ∞`. -/
theorem definition_2_1_action_infinite {m : ℕ} (h₁ h₂ : IteratedWreath m)
    (y₁ y₂ : InfiniteSphereProduct m) (x : InfiniteSphere) :
    pair h₁ h₂ • infiniteJoin y₁ y₂ x = infiniteJoin (h₁ • y₁) (h₂ • y₂) x ∧
      (swap m * pair h₁ h₂) • infiniteJoin y₁ y₂ x = infiniteJoin (h₂ • y₂) (h₁ • y₁) (-x) :=
  ⟨pair_smul_infiniteJoin h₁ h₂ y₁ y₂ x, swap_mul_pair_smul_infiniteJoin h₁ h₂ y₁ y₂ x⟩

/-- **Definition 2.1**, the embedding (13): `ι_{m+1}(h₁, h₂)` acts by `ι_m(h₁)` on the first block
of `2^m` letters and by `ι_m(h₂)` on the second block, and `ι_{m+1}(ω)` exchanges the two blocks. -/
theorem definition_2_1_embedding {m : ℕ} (h₁ h₂ : IteratedWreath m) (i : Fin (2 ^ m)) :
    sylowHom (m + 1) (pair h₁ h₂) (blocks m (.inl i)) = blocks m (.inl (sylowHom m h₁ i)) ∧
    sylowHom (m + 1) (pair h₁ h₂) (blocks m (.inr i)) = blocks m (.inr (sylowHom m h₂ i)) ∧
    sylowHom (m + 1) (swap m) (blocks m (.inl i)) = blocks m (.inr i) ∧
    sylowHom (m + 1) (swap m) (blocks m (.inr i)) = blocks m (.inl i) :=
  ⟨sylowHom_pair_inl h₁ h₂ i, sylowHom_pair_inr h₁ h₂ i, sylowHom_swap_inl i, sylowHom_swap_inr i⟩

/-- **Definition 2.1**: the homomorphism `ι_m` is injective, and its image is a Sylow 2-subgroup of
`𝔖_{2^m}`. -/
theorem definition_2_1_sylow (m : ℕ) : Function.Injective (sylowHom m) ∧
    ∃ P : Sylow 2 (Perm (Fin (2 ^ m))), P.toSubgroup = (sylowHom m).range :=
  ⟨sylowHom_injective m, iteratedWreathSylow m, rfl⟩

/-- **Definition 2.1**, the points of the Ptolemaic epicycles embedding for `d = ∞`: the points of
`ecy(y₁, y₂, x)` are `x + ε ecy_i(y₁)` in the first block and `-x + ε ecy_i(y₂)` in the second one.
-/
theorem definition_2_1_epicycles (ε : ℝ) {m : ℕ} (y₁ y₂ : InfiniteSphereProduct m)
    (x : InfiniteSphere) (i : Fin (2 ^ m)) :
    epicyclePoint ε (m + 1) (infiniteJoin y₁ y₂ x) (blocks m (.inl i)) =
        x.val + ε • epicyclePoint ε m y₁ i ∧
      epicyclePoint ε (m + 1) (infiniteJoin y₁ y₂ x) (blocks m (.inr i)) =
        -x.val + ε • epicyclePoint ε m y₂ i := by
  constructor <;> simp [epicyclePoint, infiniteJoin]

/-- **Definition 2.1**: the map `ecy : Pe(ℝ^∞,2^m) → F(ℝ^∞,2^m)` is equivariant along `ι_m`, for
`0 < ε < 1/3`. -/
theorem definition_2_1_equivariant {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1 / 3) (m : ℕ)
    (g : IteratedWreath m) (y : InfiniteSphereProduct m) :
    epicycles h0 h1 m (g • y) = sylowHom m g • epicycles h0 h1 m y :=
  epicycles_smul h0 h1 m g y

/-- The quotient `Pe(ℝ^d,2^m)/𝒮_{2^m}`, for `d = k + 1`, is the space `WreathTower k m`. -/
theorem nonempty_homeomorph_orbitSpace (k m : ℕ) :
    Nonempty (MulAction.orbitRel.Quotient (IteratedWreath m) (SphereProduct k m) ≃ₜ
      WreathTower k m) :=
  ⟨homeomorphOrbitSpace k m⟩

/-! ### Proposition 2.6 and Definition 2.7 -/

/-- **Proposition 2.6.** The space `Pe(ℝ^∞,2^m)` is contractible, and the action of `𝒮_{2^m}` is
free; the projection to `InfiniteWreathTower m` is a covering map with the orbits as fibres. The
text has moreover the structure of an `𝒮_{2^m}`-CW complex. -/
theorem proposition_2_6 (m : ℕ) : ContractibleSpace (InfiniteSphereProduct m) ∧
    IsFreeAction (IteratedWreath m) (InfiniteSphereProduct m) ∧
      IsQuotientCoveringMap (infiniteOrbitProj m) (IteratedWreath m) :=
  ⟨inferInstance, isFreeAction_infiniteSphereProduct m, isQuotientCoveringMap_infiniteOrbitProj m⟩

/-- **Definition 2.7.** The group `E_m` has `2^m` elements, all of them with `a² = 1`, it is
embedded in `𝒮_{2^m}`, where `E_{m+1} = E_m × ℤ/2` consists of the elements `(a, a) u`, and it acts
simply transitively on the `2^m` letters. -/
theorem definition_2_7 (m : ℕ) : Nat.card (ElementaryGroup m) = 2 ^ m ∧
    (∀ a : ElementaryGroup m, a * a = 1) ∧
    elementaryHom (m + 1) =
      (wreathDiagonal (IteratedWreath m)).comp ((elementaryHom m).prodMap (.id ℤˣ)) ∧
    ∀ i : Fin (2 ^ m), Function.Bijective fun a : ElementaryGroup m ↦
      sylowHom m (elementaryHom m a) i :=
  ⟨card_elementaryGroup m, fun a ↦ elementaryGroup_mul_self a, rfl, bijective_elementary_apply m⟩

/-! ### Theorem 4.1 for `d = ∞` -/

/-- **Theorem 4.1** for `d = ∞`: the homomorphism
`ρ^* : H*(F(ℝ^∞,2^m)/𝔖_{2^m}; 𝔽₂) → H*(Pe(ℝ^∞,2^m)/𝒮_{2^m}; 𝔽₂)` induced by the map `ecy` is a
monomorphism. -/
theorem theorem_4_1_infinite {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1 / 3) (m n : ℕ) :
    Function.Injective (pull (orbitEpicycles h0 h1 m) R n) :=
  pull_orbitEpicycles_injective h0 h1 m n

/-- **Theorem 4.1** for `d = ∞`, in group cohomology: the restriction
`H*(𝔖_{2^m}; 𝔽₂) → H*(𝒮_{2^m}; 𝔽₂)` is a monomorphism. -/
theorem theorem_4_1_group (m n : ℕ) : Function.Injective (cohomologyTwoRes (sylowHom m) n) :=
  cohomologyTwoRes_sylowHom_injective m n

end ConfigurationSpacesModTwo
