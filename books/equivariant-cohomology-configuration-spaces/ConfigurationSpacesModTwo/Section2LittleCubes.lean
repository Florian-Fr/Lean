module

public import TopComb.LittleCubes.InfiniteCubes

/-!
# The little cubes epicycles (Remark 2.2)

The space `Ce(ℝ^d,2^m)` is `WreathTower.CubeEpicycles (Fin d) m` for finite `d` and
`WreathTower.InfiniteCubeEpicycles m` for `d = ∞`, with the action of the group
`𝒮_{2^m} = WreathTower.IteratedWreath m`. The map `cecy_{d,2^m} : Ce(ℝ^d,2^m) → C_d(2^m)` is
`WreathTower.cubeEpicycleMap (Fin d) m` for finite `d` and `WreathTower.infiniteCubeEpicycleMap m`
for `d = ∞`.

For finite `d` the spaces `Ce(ℝ^d,2^m)` and `Pe(ℝ^d,2^m)` are compared; this uses Lemma 7.9.

The symmetric group acts from the left on `C_d(n)` by `(σ c)ᵢ = c_{σ⁻¹(i)}`. For `d = ∞` the space
`C_∞(n)` is the union of the spaces `C_d(n)` with the colimit topology, and the maps are
k-continuous.
-/

@[expose] public section

noncomputable section

open TopComb TopComb.WreathTower

namespace ConfigurationSpacesModTwo

universe w

/-- **Remark 2.2**, the space `Ce(ℝ^d,2^m)`: it is `C_d(1)` for `m = 0`, and
`Ce(ℝ^d,2^{m+1}) = (Ce(ℝ^d,2^m) × Ce(ℝ^d,2^m)) × C_d(2)`. -/
theorem remark_2_2_space (d m : ℕ) :
    CubeEpicycles (Fin d) 0 = CubeConfiguration (Fin d) 1 ∧
      CubeEpicycles (Fin d) (m + 1) =
        (CubeEpicycles (Fin d) m × CubeEpicycles (Fin d) m × CubeConfiguration (Fin d) 2) :=
  ⟨rfl, tower_succ⟩

/-- **Remark 2.2**, the action (16) of `𝒮_{2^{m+1}} = (𝒮_{2^m} × 𝒮_{2^m}) ⋊ ℤ/2` on
`Ce(ℝ^d,2^{m+1})`. Here `(-1) • x` is the pair `x` of cubes in the other order. -/
theorem remark_2_2_action {d m : ℕ} (h₁ h₂ : IteratedWreath m) (y₁ y₂ : CubeEpicycles (Fin d) m)
    (x : CubeConfiguration (Fin d) 2) :
    pair h₁ h₂ • towerJoin y₁ y₂ x = towerJoin (h₁ • y₁) (h₂ • y₂) x ∧
      (swap m * pair h₁ h₂) • towerJoin y₁ y₂ x =
        towerJoin (h₂ • y₂) (h₁ • y₁) ((-1 : ℤˣ) • x) :=
  ⟨pair_smul_towerJoin h₁ h₂ y₁ y₂ x, swap_mul_pair_smul_towerJoin h₁ h₂ y₁ y₂ x⟩

/-- **Remark 2.2**, the map `cecy_{d,2^m}`: it is the identity for `m = 0`, and
`cecy(y₁, y₂, x) = μ(cecy(y₁), cecy(y₂); x)` for the structural map `μ` of the little cubes operad.
The number `2^m + 2^m` is identified with `2^{m+1}`. -/
theorem remark_2_2_map {d m : ℕ} (c : CubeConfiguration (Fin d) 1)
    (y₁ y₂ : CubeEpicycles (Fin d) m) (x : CubeConfiguration (Fin d) 2) :
    cubeEpicycleMap (Fin d) 0 c = c ∧
      cubeEpicycleMap (Fin d) (m + 1) (towerJoin y₁ y₂ x) =
        (littleCubes.{0} (Fin d)).relabel (finCongr (two_blocks m).symm)
          ((littleCubes.{0} (Fin d)).comp (fun _ : Fin 2 ↦ 2 ^ m)
            ![cubeEpicycleMap (Fin d) m y₁, cubeEpicycleMap (Fin d) m y₂] x) :=
  ⟨rfl, cubeEpicycleMap_eq_comp y₁ y₂ x⟩

/-- **Remark 2.2**: the map `cecy_{d,2^m} : Ce(ℝ^d,2^m) → C_d(2^m)` is continuous and equivariant
along the embedding `ι_m : 𝒮_{2^m} → 𝔖_{2^m}`. -/
theorem remark_2_2_equivariant (d m : ℕ) : Continuous (cubeEpicycleMap (Fin d) m) ∧
    ∀ (g : IteratedWreath m) (y : CubeEpicycles (Fin d) m),
      cubeEpicycleMap (Fin d) m (g • y) = sylowHom m g • cubeEpicycleMap (Fin d) m y :=
  ⟨continuous_cubeEpicycleMap (Fin d) m, cubeEpicycleMap_smul⟩

/-- **The comparison of Remark 2.2 with Definition 2.1**, `d = k + 1`: the spaces `Ce(ℝ^d,2^m)` and
`Pe(ℝ^d,2^m)` are `𝒮_{2^m}`-equivariantly homotopy equivalent. -/
theorem remark_2_2_comparison (k m : ℕ) : Nonempty (EquivariantHomotopyEquiv (IteratedWreath m)
    (CubeEpicycles (Fin (k + 1)) m) (SphereProduct k m)) := ⟨cubeEpicyclesEquiv k m⟩

/-- **Remark 2.2** for `d = ∞`, the operad `C_∞`: it is `𝔖`-free, it has the colimit topology of the
spaces `C_d(n)`, and the inclusions are a morphism of operads `C_d → C_∞`. -/
theorem remark_2_2_operad_infinite (d n : ℕ) : infiniteLittleCubes.{w}.IsSymmetricFree ∧
    (∀ U : Set (InfiniteCubeConfiguration n), IsOpen U ↔
      ∀ d, IsOpen (InfiniteCubeConfiguration.ofFinite d ⁻¹' U)) ∧
    ∃ Φ : TopOperad.Hom (littleCubes.{w} (Fin d)) infiniteLittleCubes.{w},
      ∀ n, Φ.toFun n = InfiniteCubeConfiguration.ofFinite d :=
  ⟨isSymmetricFree_infiniteLittleCubes, fun _ ↦ InfiniteCubeConfiguration.isOpen_iff,
    littleCubesInclusion d, fun _ ↦ rfl⟩

/-- **Remark 2.2** for `d = ∞`, the space `Ce(ℝ^∞,2^m)` and the action (16). -/
theorem remark_2_2_space_infinite {m : ℕ} (h₁ h₂ : IteratedWreath m)
    (y₁ y₂ : InfiniteCubeEpicycles m) (x : InfiniteCubeConfiguration 2) :
    InfiniteCubeEpicycles 0 = InfiniteCubeConfiguration 1 ∧
      InfiniteCubeEpicycles (m + 1) =
        (InfiniteCubeEpicycles m × InfiniteCubeEpicycles m × InfiniteCubeConfiguration 2) ∧
      pair h₁ h₂ • towerJoin y₁ y₂ x = towerJoin (h₁ • y₁) (h₂ • y₂) x ∧
      (swap m * pair h₁ h₂) • towerJoin y₁ y₂ x =
        towerJoin (h₂ • y₂) (h₁ • y₁) ((-1 : ℤˣ) • x) :=
  ⟨rfl, tower_succ, pair_smul_towerJoin h₁ h₂ y₁ y₂ x, swap_mul_pair_smul_towerJoin h₁ h₂ y₁ y₂ x⟩

/-- **Remark 2.2** for `d = ∞`, the map `cecy_{∞,2^m} : Ce(ℝ^∞,2^m) → C_∞(2^m)`: it is the identity
for `m = 0`, then it is given by the structural map of the operad `C_∞`; it is k-continuous, and it
is equivariant along the embedding `ι_m : 𝒮_{2^m} → 𝔖_{2^m}`. -/
theorem remark_2_2_infinite (m : ℕ) :
    (∀ c, infiniteCubeEpicycleMap 0 c = c) ∧
      (∀ (y₁ y₂ : InfiniteCubeEpicycles m) (x : InfiniteCubeConfiguration 2),
        infiniteCubeEpicycleMap (m + 1) (towerJoin y₁ y₂ x) =
          infiniteLittleCubes.{0}.relabel (finCongr (two_blocks m).symm)
            (infiniteLittleCubes.{0}.comp (fun _ : Fin 2 ↦ 2 ^ m)
              (Fin.cons (infiniteCubeEpicycleMap m y₁)
                (Fin.cons (infiniteCubeEpicycleMap m y₂) finZeroElim)) x)) ∧
      KContinuous.{w} (infiniteCubeEpicycleMap m) ∧
      ∀ (g : IteratedWreath m) (y : InfiniteCubeEpicycles m),
        infiniteCubeEpicycleMap m (g • y) = sylowHom m g • infiniteCubeEpicycleMap m y :=
  ⟨fun _ ↦ rfl, fun _ _ _ ↦ rfl, kContinuous_infiniteCubeEpicycleMap m,
    infiniteCubeEpicycleMap_smul⟩

end ConfigurationSpacesModTwo
