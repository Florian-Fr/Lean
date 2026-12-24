module

public import TopComb.EquivariantHomotopy.Suspension.Stability

/-!
# Suspension of maps between spheres of multiples of a representation

Let a finite group `G` act linearly on the finite dimensional real vector space `V`, and let `rV` be
the sum of `r` copies of `V`. For `n ≤ r - 2` the suspension map
`Σ^V : [S^{rV} ∧ S^n, S^{rV}]⁰_G → [S^V ∧ S^{rV} ∧ S^n, S^V ∧ S^{rV}]⁰_G` is bijective
(`TopComb.bijective_repSuspensionClasses_multiple`), where `S^n` is the sphere with trivial action
and the target `S^{rV}` is written as `S^{rV} ∧ S⁰`. This is Exercise II.2.11.9 of T. tom Dieck,
*Transformation Groups*, de Gruyter, 1987, p. 111, for finite groups.
-/

@[expose] public section

noncomputable section

open Set Topology Module OnePoint unitInterval TauCeti

universe u v

namespace TopComb

variable {G : Type v} [Group G]

/-- The fixed space of the sum of `r` copies of `V` has dimension `r · dim V^H`. -/
theorem finrank_repFixed_pi {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [DistribMulAction G V] [SMulCommClass G ℝ V] [FiniteDimensional ℝ V] (r : ℕ) (H : Subgroup G) :
    finrank ℝ (repFixed (Fin r → V) H) = r * finrank ℝ (repFixed V H) := by
  let e : repFixed (Fin r → V) H ≃ₗ[ℝ] (Fin r → repFixed V H) :=
    { toFun := fun v i ↦ ⟨v.1 i, fun g hg ↦ congrFun (v.2 g hg) i⟩
      invFun := fun v ↦ ⟨fun i ↦ (v i).1, fun g hg ↦ funext fun i ↦ (v i).2 g hg⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [e.finrank_eq, finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul]

/-- The representation `ℝⁿ` with trivial action of `G`. -/
def TrivialRep (_ : Type v) (n : ℕ) : Type := Fin n → ℝ

namespace TrivialRep

variable {n : ℕ}

instance : NormedAddCommGroup (TrivialRep G n) := inferInstanceAs (NormedAddCommGroup (Fin n → ℝ))

instance : NormedSpace ℝ (TrivialRep G n) := inferInstanceAs (NormedSpace ℝ (Fin n → ℝ))

instance : FiniteDimensional ℝ (TrivialRep G n) :=
  inferInstanceAs (FiniteDimensional ℝ (Fin n → ℝ))

instance : DistribMulAction G (TrivialRep G n) where
  smul _ x := x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero _ := rfl
  smul_add _ _ _ := rfl

instance : SMulCommClass G ℝ (TrivialRep G n) := ⟨fun _ _ _ ↦ rfl⟩

instance : ContinuousConstSMul G (TrivialRep G n) := ⟨fun _ ↦ continuous_id⟩

theorem finrank_repFixed_le (H : Subgroup G) : finrank ℝ (repFixed (TrivialRep G n) H) ≤ n :=
  (Submodule.finrank_le _).trans (finrank_fin_fun ℝ).le

end TrivialRep

variable [TopologicalSpace G] [DiscreteTopology G] [Finite G]
  {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] [DistribMulAction G V] [SMulCommClass G ℝ V]
  [FiniteDimensional ℝ V] [ContinuousConstSMul G V]

/-- Let `rV` be the sum of `r` copies of `V`, let `X` be a pointed `G`-complex of dimension at most
`n` with `n + 2 ≤ r`, and let `Y` be a Hausdorff pointed `G`-space whose base point has the
homotopy extension property in the fixed point sets. Then
`Σ^V : [Σ^{rV} X, Σ^{rV} Y]⁰_G → [Σ^V Σ^{rV} X, Σ^V Σ^{rV} Y]⁰_G` is bijective. -/
theorem bijective_repSuspensionClasses_of_multiple {X : Type*} [TopologicalSpace X] [MulAction G X]
    [ContinuousSMul G X] {x₀ : X} (hx₀ : ∀ g : G, g • x₀ = x₀)
    (K : RelGCWComplex G (univ : Set X) {x₀}) {Y : Type*} [TopologicalSpace Y] [MulAction G Y]
    {y₀ : Y} (hy₀ : ∀ g : G, g • y₀ = y₀) [T2Space Y] [ContinuousSMul G Y]
    (hc : ∀ K : Subgroup G, HasHomotopyExtensionProperty
      ({fixedBase K hy₀} : Set (MulAction.fixedPoints K Y)))
    {n r : ℕ} (hK : K.DimLE fun _ ↦ (n : ℕ∞)) (hnr : n + 2 ≤ r) :
    Function.Bijective (repSuspensionClasses (G := G) V
      (Smash.smul_base : ∀ g : G, g • (Smash.base : RepSuspension G (Fin r → V) hx₀) = Smash.base)
      (Smash.smul_base :
        ∀ g : G, g • (Smash.base : RepSuspension G (Fin r → V) hy₀) = Smash.base)) := by
  refine (repSuspensionClasses_repSuspension_surjective_and_bijective hy₀ hx₀ K (N := n + 1) hc
    (fun H h0 ↦ ?_) fun L H _ hlt ↦ ?_).2 fun m x hx hx' ↦ (hK m x hx hx').trans_lt ?_
  · rw [finrank_repFixed_pi]
    nlinarith
  · rw [finrank_repFixed_pi, finrank_repFixed_pi]
    nlinarith
  · exact Nat.cast_lt.2 (Nat.lt_succ_self n)

/-- The pointed `G`-space `S⁰ = {0, ∞}`, the one-point compactification of the representation
`0`. -/
abbrev SphereZero (G : Type v) : Type := OnePoint (TrivialRep G 0)

/-- **Maps between spheres of multiples of a representation** (tom Dieck, *Transformation Groups*,
Exercise II.2.11.9, p. 111). For `n + 2 ≤ r` the suspension map
`Σ^V : [S^{rV} ∧ S^n, S^{rV} ∧ S⁰]⁰_G → [S^V ∧ S^{rV} ∧ S^n, S^V ∧ S^{rV} ∧ S⁰]⁰_G` is bijective. -/
theorem bijective_repSuspensionClasses_multiple {n r : ℕ} (hnr : n + 2 ≤ r) :
    Function.Bijective (repSuspensionClasses (G := G) V
      (Smash.smul_base : ∀ g : G, g • (Smash.base : RepSuspension G (Fin r → V)
        (onePoint_smul_infty : ∀ g : G, g • (∞ : OnePoint (TrivialRep G n)) = ∞)) = Smash.base)
      (Smash.smul_base : ∀ g : G, g • (Smash.base : RepSuspension G (Fin r → V)
        (onePoint_smul_infty : ∀ g : G, g • (∞ : SphereZero G) = ∞)) = Smash.base)) := by
  obtain ⟨K, hK⟩ := RepSphere.exists_pointedGCWComplex_onePoint G (TrivialRep G n)
  obtain ⟨K₀, -⟩ := RepSphere.exists_pointedGCWComplex_onePoint G (TrivialRep G 0)
  refine bijective_repSuspensionClasses_of_multiple _ K _
    (K₀.hasHomotopyExtensionProperty_fixedPoints _) (n := n) (fun m x hx hx' ↦ ?_) hnr
  obtain ⟨j, -⟩ := (K.cells m).exists_eq x hx hx'
  exact Nat.cast_le.2 ((hK m j).trans (TrivialRep.finrank_repFixed_le _))

end TopComb
