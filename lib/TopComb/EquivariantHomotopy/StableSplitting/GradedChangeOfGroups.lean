module

public import TopComb.EquivariantHomotopy.StableSplitting.Inflation
public import TopComb.EquivariantHomotopy.StableTheory.StableHom
public import TopComb.EquivariantHomotopy.StableTheory.Wirthmuller

/-!
# Inflation and the Wirthmüller isomorphism in all degrees

The inflation `ω₀ᵂ(X; Y) → ω₀ᴷ(X; Y)` along a homomorphism `φ : K → W` of finite groups and the
isomorphism `ω₀ᴷ(X; Y) ≅ ω₀ᴳ(X; G₊ ∧_K Y)` of T. tom Dieck, *Transformation Groups*, de Gruyter,
1987, II(6.14), for a subgroup `K` of the finite group `G`, are extended to the groups `ω_n`,
`n ∈ ℤ`. In the negative degrees one uses the homeomorphism `G₊ ∧_K (Sⁿ ∧ Y) ≅ Sⁿ ∧ (G₊ ∧_K Y)`.
-/

@[expose] public section

noncomputable section

open Set Topology unitInterval OnePoint

namespace TopComb

/-! ### Spheres with trivial action for two groups -/

section Sphere

variable {K G : Type*} [Group K] [Group G] {X X' : Type*} [TopologicalSpace X] [MulAction G X]
  [TopologicalSpace X'] [MulAction K X'] {x₀ : X} {x₀' : X'}

/-- The map `Sⁿ ∧ f : Sⁿ ∧ X → Sⁿ ∧ X'` for a map `f` of a `G`-space into a `K`-space. -/
def trivialSmash (hx₀ : ∀ g : G, g • x₀ = x₀) (hx₀' : ∀ k : K, k • x₀' = x₀') (n : ℕ)
    (f : C(X, X')) (hf : f x₀ = x₀') :
    C(RepSuspension G (TrivialRep G n) hx₀, RepSuspension K (TrivialRep K n) hx₀') :=
  smashFun (hs₀ := onePoint_smul_infty) (hs₀' := onePoint_smul_infty) hx₀ hx₀'
    (ContinuousMap.id (OnePoint (Fin n → ℝ)) : C(OnePoint (TrivialRep G n),
      OnePoint (TrivialRep K n))) f rfl hf

theorem trivialRep_onePoint_smul (n : ℕ) (k : K) (s : OnePoint (TrivialRep K n)) : k • s = s := by
  cases s <;> rfl

end Sphere

section Restriction

variable {G : Type*} [Group G] (K : Subgroup G) {X : Type*} [TopologicalSpace X] [MulAction G X]
  {x₀ : X} (hx₀ : ∀ g : G, g • x₀ = x₀)

/-- The identity `Sⁿ ∧ X → Sⁿ ∧ X` as a map of `K`-spaces, where the action of `K` on the source is
the restriction of the action of `G`. -/
def trivialToRes (n : ℕ) : PointedEquivariantMap K (RepSuspension G (TrivialRep G n) hx₀)
    (RepSuspension K (TrivialRep K n) (resFix K hx₀)) Smash.base Smash.base :=
  ⟨⟨trivialSmash hx₀ (resFix K hx₀) n (.id X) rfl, fun k z ↦ by
    induction z using Smash.mk_induction with
    | h s x =>
      exact congrArg₂ (fun (s : OnePoint (TrivialRep K n)) (x : X) ↦
        (Smash.mk s x : RepSuspension K (TrivialRep K n) (resFix K hx₀)))
          ((trivialRep_onePoint_smul n (k : G) s).trans
            (trivialRep_onePoint_smul (K := K) n k s).symm) rfl⟩, rfl⟩

/-- The inverse of `trivialToRes`. -/
def trivialOfRes (n : ℕ) : PointedEquivariantMap K
    (RepSuspension K (TrivialRep K n) (resFix K hx₀)) (RepSuspension G (TrivialRep G n) hx₀)
      Smash.base Smash.base :=
  ⟨⟨trivialSmash (resFix K hx₀) hx₀ n (.id X) rfl, fun k z ↦ by
    induction z using Smash.mk_induction with
    | h s x =>
      exact congrArg₂ (fun (s : OnePoint (TrivialRep G n)) (x : X) ↦
        (Smash.mk s x : RepSuspension G (TrivialRep G n) hx₀))
          ((trivialRep_onePoint_smul (K := K) n k s).trans
            (trivialRep_onePoint_smul n (k : G) s).symm) rfl⟩, rfl⟩

theorem trivialOfRes_trivialToRes (n : ℕ) :
    (trivialOfRes K hx₀ n).comp (trivialToRes K hx₀ n) = .id K Smash.base :=
  Subtype.ext (EquivariantMap.ext fun z ↦ by
    induction z using Smash.mk_induction with | h s x => rfl)

theorem trivialToRes_trivialOfRes (n : ℕ) :
    (trivialToRes K hx₀ n).comp (trivialOfRes K hx₀ n) = .id K Smash.base :=
  Subtype.ext (EquivariantMap.ext fun z ↦ by
    induction z using Smash.mk_induction with | h s x => rfl)

variable {Y : Type*} [TopologicalSpace Y] [MulAction K Y] {y₀ : Y} (hy₀ : ∀ k : K, k • y₀ = y₀)

/-- The identity `Sⁿ ∧ Y → Sⁿ ∧ Y` as a map of `K`-spaces, where the sphere in the target is that of
the restriction of the trivial representation of `G`. -/
def trivialSphereRes (n : ℕ) : PointedEquivariantMap K (RepSuspension K (TrivialRep K n) hy₀)
    (RepSuspension K (TrivialRep G n) hy₀) Smash.base Smash.base :=
  ⟨⟨smashFun (hs₀ := onePoint_smul_infty) (hs₀' := onePoint_smul_infty) hy₀ hy₀
    (ContinuousMap.id (OnePoint (Fin n → ℝ)) : C(OnePoint (TrivialRep K n),
      OnePoint (TrivialRep G n))) (.id Y) rfl rfl, fun k z ↦ by
    induction z using Smash.mk_induction with
    | h s y => cases s <;> rfl⟩, rfl⟩

/-- The inverse of `trivialSphereRes`. -/
def trivialSphereOfRes (n : ℕ) : PointedEquivariantMap K (RepSuspension K (TrivialRep G n) hy₀)
    (RepSuspension K (TrivialRep K n) hy₀) Smash.base Smash.base :=
  ⟨⟨smashFun (hs₀ := onePoint_smul_infty) (hs₀' := onePoint_smul_infty) hy₀ hy₀
    (ContinuousMap.id (OnePoint (Fin n → ℝ)) : C(OnePoint (TrivialRep G n),
      OnePoint (TrivialRep K n))) (.id Y) rfl rfl, fun k z ↦ by
    induction z using Smash.mk_induction with
    | h s y => cases s <;> rfl⟩, rfl⟩

theorem trivialSphereOfRes_trivialSphereRes (n : ℕ) :
    (trivialSphereOfRes K hy₀ n).comp (trivialSphereRes K hy₀ n) = .id K Smash.base :=
  Subtype.ext (EquivariantMap.ext fun z ↦ by
    induction z using Smash.mk_induction with | h s x => rfl)

theorem trivialSphereRes_trivialSphereOfRes (n : ℕ) :
    (trivialSphereRes K hy₀ n).comp (trivialSphereOfRes K hy₀ n) = .id K Smash.base :=
  Subtype.ext (EquivariantMap.ext fun z ↦ by
    induction z using Smash.mk_induction with | h s x => rfl)

/-! ### The Wirthmüller isomorphism -/

variable {hx₀ hy₀} [Finite G] [TopologicalSpace G] [DiscreteTopology G]
  [ContinuousConstSMul G X] [ContinuousConstSMul K Y]

variable (hx₀ hy₀) in
/-- **The isomorphism** `ω_nᴷ(X; Y) ≅ ω_nᴳ(X; G₊ ∧_K Y)`, `n ∈ ℤ`, for a subgroup `K` of the finite
group `G`, a pointed `G`-space `X` and a pointed `K`-space `Y`, given in degree `0` by the map `w`
of T. tom Dieck, *Transformation Groups*, (6.13), (6.14). -/
def gradedWirthmullerEquiv : ∀ n : ℤ, GradedStableClasses (resFix K hx₀) hy₀ n ≃+
    GradedStableClasses hx₀ (PointedInduced.smul_base (H := K) (x₀ := y₀)) n
  | .ofNat 0 => StableClasses.wirthmullerEquiv
  | .ofNat (n + 1) =>
    have := continuousSMul_repSuspension (TrivialRep G (n + 1)) hx₀
    (StableClasses.mapAddEquiv (hx₀ := trivialBase (n + 1) (resFix K hx₀)) (hy₀ := hy₀)
      (hx₀' := resFix K (trivialBase (n + 1) hx₀)) (hy₀' := hy₀) (trivialToRes K hx₀ (n + 1))
        (.id K y₀) (trivialOfRes K hx₀ (n + 1)) (.id K y₀)
          (by rw [trivialToRes_trivialOfRes]; exact .refl _)
          (by rw [trivialOfRes_trivialToRes]; exact .refl _) (.refl _) (.refl _)).trans
      (StableClasses.wirthmullerEquiv (hx₀ := trivialBase (n + 1) hx₀) (hy₀ := hy₀))
  | .negSucc n =>
    have := continuousConstSMul_repSuspension hy₀ (TrivialRep G (n + 1))
    ((StableClasses.mapAddEquiv (hx₀ := resFix K hx₀) (hy₀ := trivialBase (n + 1) hy₀)
      (hx₀' := resFix K hx₀) (hy₀' := suspBase (TrivialRep G (n + 1)) hy₀) (.id K x₀)
        (trivialSphereRes K hy₀ (n + 1)) (.id K x₀) (trivialSphereOfRes K hy₀ (n + 1))
          (.refl _) (.refl _) (by rw [trivialSphereOfRes_trivialSphereRes]; exact .refl _)
            (by rw [trivialSphereRes_trivialSphereOfRes]; exact .refl _)).trans
      (StableClasses.wirthmullerEquiv (hx₀ := hx₀)
        (hy₀ := suspBase (TrivialRep G (n + 1)) hy₀))).trans
      (StableClasses.mapAddEquiv (hx₀ := hx₀) (hx₀' := hx₀)
        (hy₀' := trivialBase (n + 1) PointedInduced.smul_base) (.id G x₀)
          (inducedSmash hy₀ (TrivialRep G (n + 1))) (.id G x₀)
            (smashInduced hy₀ (TrivialRep G (n + 1))) (.refl _) (.refl _)
              (by
                rw [show (smashInduced hy₀ (TrivialRep G (n + 1))).comp
                  (inducedSmash hy₀ (TrivialRep G (n + 1))) = .id G _ from Subtype.ext
                    (EquivariantMap.ext (smashInduced_inducedSmash hy₀ _))]
                exact .refl _)
              (by
                rw [show (inducedSmash hy₀ (TrivialRep G (n + 1))).comp
                  (smashInduced hy₀ (TrivialRep G (n + 1))) = .id G _ from Subtype.ext
                    (EquivariantMap.ext (inducedSmash_smashInduced hy₀ _))]
                exact .refl _))

end Restriction

/-! ### Inflation -/

section Inflation

variable {K W : Type*} [Group K] [Group W] (φ : K →* W) {X Y : Type*} [TopologicalSpace X]
  [MulAction W X] {x₀ : X} (hx₀ : ∀ w : W, w • x₀ = x₀) [TopologicalSpace Y] [MulAction W Y]
  {y₀ : Y} (hy₀ : ∀ w : W, w • y₀ = y₀)

/-- The identity `Sⁿ ∧ X → Sⁿ ∧ X` as a map of `K`-spaces, where `K` acts on the target through the
homomorphism `φ : K → W`. -/
def trivialToInfl (n : ℕ) : PointedEquivariantMap K
    (RepSuspension K (TrivialRep K n) (Inflated.fix (φ := φ) hx₀))
      (Inflated φ (RepSuspension W (TrivialRep W n) hx₀)) Smash.base
        (Inflated.of φ Smash.base) :=
  ⟨⟨(trivialSmash (Inflated.fix (φ := φ) hx₀) hx₀ n (ContinuousMap.id X : C(Inflated φ X, X)) rfl :
      C(RepSuspension K (TrivialRep K n) (Inflated.fix (φ := φ) hx₀),
        RepSuspension W (TrivialRep W n) hx₀)), fun k z ↦ by
    induction z using Smash.mk_induction with
    | h s x =>
      exact congrArg₂ (fun (s : OnePoint (TrivialRep W n)) (x : X) ↦
        (Smash.mk s x : RepSuspension W (TrivialRep W n) hx₀))
          ((trivialRep_onePoint_smul n k s).trans
            (trivialRep_onePoint_smul (K := W) n (φ k) s).symm) rfl⟩, rfl⟩

/-- The inverse of `trivialToInfl`. -/
def trivialOfInfl (n : ℕ) : PointedEquivariantMap K
    (Inflated φ (RepSuspension W (TrivialRep W n) hx₀))
      (RepSuspension K (TrivialRep K n) (Inflated.fix (φ := φ) hx₀)) (Inflated.of φ Smash.base)
        Smash.base :=
  ⟨⟨(trivialSmash hx₀ (Inflated.fix (φ := φ) hx₀) n (ContinuousMap.id X : C(X, Inflated φ X)) rfl :
      C(RepSuspension W (TrivialRep W n) hx₀,
        RepSuspension K (TrivialRep K n) (Inflated.fix (φ := φ) hx₀))), fun k z ↦ by
    obtain ⟨z, rfl⟩ : ∃ z', Inflated.of φ z' = z := ⟨z, rfl⟩
    induction z using Smash.mk_induction with
    | h s x =>
      exact congrArg₂ (fun (s : OnePoint (TrivialRep K n)) (x : Inflated φ X) ↦
        (Smash.mk s x : RepSuspension K (TrivialRep K n) (Inflated.fix (φ := φ) hx₀)))
          ((trivialRep_onePoint_smul (K := W) n (φ k) s).trans
            (trivialRep_onePoint_smul n k s).symm) rfl⟩, rfl⟩

variable {hx₀ hy₀} [Finite K] [Finite W]

variable (hx₀ hy₀) in
/-- **The inflation** `ω_nᵂ(X; Y) → ω_nᴷ(X; Y)`, `n ∈ ℤ`, along a homomorphism `φ : K → W`: pointed
`W`-spaces are considered as pointed `K`-spaces. -/
def gradedInflHom : ∀ n : ℤ, GradedStableClasses hx₀ hy₀ n →+
    GradedStableClasses (Inflated.fix (φ := φ) hx₀) (Inflated.fix (φ := φ) hy₀) n
  | .ofNat 0 => StableClasses.inflHom φ
  | .ofNat (n + 1) => (StableClasses.mapHom (hx₀ := Inflated.fix (φ := φ) (trivialBase (n + 1) hx₀))
      (hx₀' := trivialBase (n + 1) (Inflated.fix (φ := φ) hx₀)) (trivialToInfl φ hx₀ (n + 1))
        (.id K _)).comp (StableClasses.inflHom φ)
  | .negSucc n => (StableClasses.mapHom (hy₀ := Inflated.fix (φ := φ) (trivialBase (n + 1) hy₀))
      (hy₀' := trivialBase (n + 1) (Inflated.fix (φ := φ) hy₀)) (.id K _)
        (trivialOfInfl φ hy₀ (n + 1))).comp (StableClasses.inflHom φ)

end Inflation

end TopComb
