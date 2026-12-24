module

public import TopComb.EquivariantHomotopy.Stable.SuspensionIsomorphism
public import TopComb.EquivariantHomotopy.Suspension.Multiples

/-!
# The graded sets of stable maps and their suspension isomorphisms

Let `G` be a group and let `X`, `Y` be pointed `G`-spaces. For an integer `n` the set
`ω_nᴳ(X; Y)` is `ω₀ᴳ(S^n ∧ X; Y)` for `n ≥ 0` and `ω₀ᴳ(X; S^{-n} ∧ Y)` for `n ≤ 0`, and
`ω_Gⁿ(X; Y) = ω_{-n}ᴳ(X; Y)` (`TopComb.GradedStableClasses`). The proposition on the maps `σ_A`,
applied to the trivial representation `A = ℝ`, gives the suspension isomorphisms

* `ω_nᴳ(X; Y) ≅ ω_{n+1}ᴳ(X; S¹ ∧ Y)` (`TopComb.gradedSuspendRight`),
* `ω_nᴳ(X; Y) ≅ ω_{n-1}ᴳ(S¹ ∧ X; Y)` (`TopComb.gradedSuspendLeft`)

of T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, (6.5) and (6.6), p. 143.
-/

@[expose] public section

noncomputable section

open Set Topology Module OnePoint TauCeti

namespace TopComb

variable {G : Type*} [Group G] {X Y : Type*} [TopologicalSpace X] [MulAction G X] {x₀ : X}
  [TopologicalSpace Y] [MulAction G Y] {y₀ : Y}

omit [TopologicalSpace X] in
/-- The base point of `S^n ∧ X` is fixed, for the trivial representation `ℝⁿ`. -/
theorem trivialBase (n : ℕ) (hx₀ : ∀ g : G, g • x₀ = x₀) (g : G) :
    g • (Smash.base : RepSuspension G (TrivialRep G n) hx₀) = Smash.base :=
  Smash.smul_base g

/-- **The sets `ω_nᴳ(X; Y)`** (T. tom Dieck, *Transformation Groups*, p. 140–141):
`ω₀ᴳ(S^n ∧ X; Y)` for `n > 0`, `ω₀ᴳ(X; Y)` for `n = 0` and `ω₀ᴳ(X; S^{-n} ∧ Y)` for `n < 0`. The set
`ω_Gⁿ(X; Y)` is the set for `-n`. -/
def GradedStableClasses (hx₀ : ∀ g : G, g • x₀ = x₀) (hy₀ : ∀ g : G, g • y₀ = y₀) : ℤ → Type _
  | .ofNat 0 => StableClasses hx₀ hy₀
  | .ofNat (n + 1) => StableClasses (trivialBase (n + 1) hx₀) hy₀
  | .negSucc n => StableClasses hx₀ (trivialBase (n + 1) hy₀)

section Congr

variable {A B C : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B] [NormedAddCommGroup C]
  [NormedSpace ℝ C] [DistribMulAction G A] [DistribMulAction G B] [DistribMulAction G C]
  {hx₀ : ∀ g : G, g • x₀ = x₀} {hy₀ : ∀ g : G, g • y₀ = y₀}

/-- The bijection `ω₀ᴳ(S^A ∧ S^B ∧ X; Y) ≅ ω₀ᴳ(S^C ∧ X; Y)` of an isomorphism `A ⊕ B ≅ C`. -/
def StableClasses.congrLeft (k : (A × B) ≃ₗ[ℝ] C) (hk : ∀ (g : G) p, k (g • p) = g • k p) :
    StableClasses (suspBase A (suspBase B hx₀)) hy₀ ≃ StableClasses (suspBase C hx₀) hy₀ :=
  StableClasses.mapEquiv (sphereSumInv hx₀ k hk) ⟨EquivariantMap.id _ _, rfl⟩
    (sphereSumMap hx₀ k hk) ⟨EquivariantMap.id _ _, rfl⟩
    (Homeomorph.symm_apply_apply _) (Homeomorph.apply_symm_apply _) (fun _ ↦ rfl) fun _ ↦ rfl

/-- The bijection `ω₀ᴳ(X; S^A ∧ S^B ∧ Y) ≅ ω₀ᴳ(X; S^C ∧ Y)` of an isomorphism `A ⊕ B ≅ C`. -/
def StableClasses.congrRight (k : (A × B) ≃ₗ[ℝ] C) (hk : ∀ (g : G) p, k (g • p) = g • k p) :
    StableClasses hx₀ (suspBase A (suspBase B hy₀)) ≃ StableClasses hx₀ (suspBase C hy₀) :=
  StableClasses.mapEquiv ⟨EquivariantMap.id _ _, rfl⟩ (sphereSumMap hy₀ k hk)
    ⟨EquivariantMap.id _ _, rfl⟩ (sphereSumInv hy₀ k hk) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (Homeomorph.symm_apply_apply _) (Homeomorph.apply_symm_apply _)

end Congr

/-- The isomorphism `ℝᵐ ⊕ ℝⁿ ≅ ℝ^{m+n}` of trivial representations. -/
def trivialSum (G : Type*) (m n : ℕ) :
    (TrivialRep G m × TrivialRep G n) ≃ₗ[ℝ] TrivialRep G (m + n) :=
  (LinearEquiv.sumArrowLequivProdArrow (Fin m) (Fin n) ℝ ℝ).symm.trans
    (LinearEquiv.funCongrLeft ℝ ℝ finSumFinEquiv.symm)

/-- The isomorphism `ℝ ⊕ ℝⁿ ≅ ℝ^{n+1}`, `(t, x) ↦ (x, t)`, of trivial representations. -/
def trivialSum' (G : Type*) (n : ℕ) :
    (TrivialRep G 1 × TrivialRep G n) ≃ₗ[ℝ] TrivialRep G (n + 1) :=
  (LinearEquiv.prodComm ℝ _ _).trans (trivialSum G n 1)

variable (hx₀ : ∀ g : G, g • x₀ = x₀) (hy₀ : ∀ g : G, g • y₀ = y₀)

/-- The suspension isomorphism `σ₁ : ω₀ᴳ(X; Y) ≅ ω₀ᴳ(S¹ ∧ X; S¹ ∧ Y)`. -/
def suspendOne : StableClasses hx₀ hy₀ ≃ StableClasses (trivialBase 1 hx₀) (trivialBase 1 hy₀) :=
  Equiv.ofBijective _ (StableClasses.bijective_suspend (TrivialRep G 1))

/-- **The suspension isomorphism** `σ : ω_nᴳ(X; Y) ≅ ω_{n+1}ᴳ(X; S¹ ∧ Y)` (T. tom Dieck,
*Transformation Groups*, (6.5), p. 143): for `n < 0` it is the identity, up to the identification
`S^{-n} = S^{-n-1} ∧ S¹`, and for `n ≥ 0` it is the map `σ₁`. -/
def gradedSuspendRight : ∀ n : ℤ,
    GradedStableClasses hx₀ hy₀ n ≃ GradedStableClasses hx₀ (trivialBase 1 hy₀) (n + 1)
  | .ofNat 0 => suspendOne hx₀ hy₀
  | .ofNat (n + 1) => (suspendOne (trivialBase (n + 1) hx₀) hy₀).trans
      (StableClasses.congrLeft (trivialSum' G (n + 1)) fun _ _ ↦ rfl)
  | .negSucc 0 => Equiv.refl _
  | .negSucc (n + 1) => (StableClasses.congrRight (trivialSum G (n + 1) 1) fun _ _ ↦ rfl).symm

/-- **The suspension isomorphism** `ω_{n+1}ᴳ(X; Y) ≅ ω_nᴳ(S¹ ∧ X; Y)`, which in the upper notation
is `ω_Gᵐ(X; Y) ≅ ω_G^{m+1}(S¹ ∧ X; Y)` for `m = -(n + 1)` (T. tom Dieck, *Transformation Groups*,
(6.6), p. 143). -/
def gradedSuspendLeft : ∀ n : ℤ,
    GradedStableClasses hx₀ hy₀ (n + 1) ≃ GradedStableClasses (trivialBase 1 hx₀) hy₀ n
  | .ofNat 0 => Equiv.refl _
  | .ofNat (n + 1) => (StableClasses.congrLeft (trivialSum G (n + 1) 1) fun _ _ ↦ rfl).symm
  | .negSucc 0 => suspendOne hx₀ hy₀
  | .negSucc (n + 1) => (suspendOne hx₀ (trivialBase (n + 1) hy₀)).trans
      (StableClasses.congrRight (trivialSum' G (n + 1)) fun _ _ ↦ rfl)

end TopComb
