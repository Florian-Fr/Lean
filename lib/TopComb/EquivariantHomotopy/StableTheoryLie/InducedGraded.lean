module

public import TopComb.EquivariantHomotopy.StableTheoryLie.InducedSpaces

/-!
# The graded stable groups of an induced space

Let `H` be a closed subgroup of a compact Hausdorff group `G`, for example of a compact Lie group,
`X` a pointed `H`-space and `Y` a pointed `G`-space. For each `n ∈ ℤ` restriction to `H` followed by
the map induced by `i : X → G₊ ∧_H X`, `i(x) = [e, x]`, is an isomorphism

`ω_nᴳ(G₊ ∧_H X; Y) ≅ ω_nᴴ(X; Y)`

(`TopComb.GradedStableClassesOver.inducedEquivOfIsClosed`). This is the graded form of
II.(6.9) in T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, p. 146. It is natural in both
variables (`TopComb.GradedStableClassesOver.inducedHom_mapHom`), and it commutes with the suspension
isomorphisms by `TopComb.GradedStableClassesOver.suspendRight_changeHom` and
`TopComb.GradedStableClassesOver.suspendLeft_changeHom`.
-/

@[expose] public section

noncomputable section

open Set Topology Module OnePoint TauCeti

universe v

namespace TopComb

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {H : Subgroup G}
  {X : Type*} [TopologicalSpace X] [MulAction H X] {x₀ : X} {hx₀ : ∀ h : H, h • x₀ = x₀}
  {Y : Type*} [TopologicalSpace Y] [MulAction G Y] {y₀ : Y} {hy₀ : ∀ g : G, g • y₀ = y₀}
  {𝒜 : AdmissibleReps G} {ℬ : AdmissibleReps H} (h : 𝒜 ≤ ℬ.comap H.subtype)

namespace StableClassesOver

variable [CompactSpace G] [ContinuousConstSMul H X] [ContinuousSMul G Y]

/-- The homomorphism `ω₀ᴳ(G₊ ∧_H X; Y) → ω₀ᴴ(X; Y')` for an `H`-homeomorphism `β` of `Y` with a
pointed `H`-space `Y'` is bijective. -/
theorem bijective_changeHom_unitInflated (h𝒜 : 𝒜 ≤ AdmissibleReps.continuous G)
    (hcof : AdmissibleReps.IsCofinalAlong H.subtype 𝒜 ℬ) {Y' : Type*} [TopologicalSpace Y']
    [MulAction H Y'] {y₀' : Y'} {hy₀' : ∀ h : H, h • y₀' = y₀'}
    (β : PointedEquivariantMap H (Inflated H.subtype Y) Y' (Inflated.of H.subtype y₀) y₀')
    (β' : PointedEquivariantMap H Y' (Inflated H.subtype Y) y₀' (Inflated.of H.subtype y₀))
    (hβ : ∀ y, β'.1 (β.1 y) = y) (hβ' : ∀ y, β.1 (β'.1 y) = y) :
    Function.Bijective (changeHom H.subtype h (unitInflated x₀) β :
      StableClassesOver 𝒜 (PointedInduced.smul_base (H := H) (x₀ := x₀)) hy₀ →
        StableClassesOver ℬ hx₀ hy₀') := by
  let δ : PointedEquivariantMap H Y Y' y₀ y₀' := β.comp (toInflated H.subtype y₀ fun _ _ ↦ rfl)
  let δ' : PointedEquivariantMap H Y' Y y₀' y₀ := (ofInflated H.subtype y₀ fun _ _ ↦ rfl).comp β'
  let e : StableClassesOver ℬ hx₀ (resFix H hy₀) ≃+ StableClassesOver ℬ hx₀ hy₀' :=
    homeoEquiv (.id H x₀) δ (.id H x₀) δ' (fun _ ↦ rfl) (fun _ ↦ rfl) hβ hβ'
  refine (congrArg Function.Bijective (funext fun z ↦ ?_)).mp
    (e.bijective.comp (bijective_inducedHom h (hx₀ := hx₀) (hy₀ := hy₀) h𝒜 hcof))
  change mapHom (.id H x₀) δ (inducedHom h z : StableClassesOver ℬ hx₀ (resFix H hy₀)) = _
  rw [inducedHom_eq_changeHom]
  exact mapHom_changeHom h _ _ _ _ z

end StableClassesOver

/-! ### Suspensions of isomorphic representations -/

namespace InducedSpace

variable {K : Type*} [Group K] {Z : Type*} [TopologicalSpace Z] [MulAction K Z] {z₀ : Z}
  (hz₀ : ∀ g : K, g • z₀ = z₀) {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [FiniteDimensional ℝ A] [DistribMulAction K A] [NormedAddCommGroup B] [NormedSpace ℝ B]
  [DistribMulAction K B]

/-- The `K`-map `S^A ∧ Z → S^B ∧ Z`, `a ∧ z ↦ k(a) ∧ z`, of an isomorphism `k : A ≅ B`. -/
def suspIso (k : A ≃ₗ[ℝ] B) (hk : ∀ (g : K) (a : A), k (g • a) = g • k a) :
    PointedEquivariantMap K (RepSuspension K A hz₀) (RepSuspension K B hz₀) Smash.base
      Smash.base :=
  ⟨⟨smashFun (G := K) (K := K) (X := Z) hz₀ hz₀ (sphereEquivMap k) (.id Z) rfl rfl, fun g z ↦ by
    induction z using RepSuspension.induction with
    | hbase => exact (congrArg _ (Smash.smul_base g)).trans (Smash.smul_base g).symm
    | hmk a z =>
      change (Smash.mk ((k (g • a) : B) : OnePoint B) (g • z) : RepSuspension K B hz₀) =
        g • Smash.mk ((k a : B) : OnePoint B) z
      rw [hk]
      rfl⟩, rfl⟩

theorem suspIso_mk (k : A ≃ₗ[ℝ] B) (hk : ∀ (g : K) (a : A), k (g • a) = g • k a) (a : A) (z : Z) :
    (suspIso hz₀ k hk).1 (Smash.mk (a : OnePoint A) z) = Smash.mk ((k a : B) : OnePoint B) z := rfl

theorem suspIso_symm_suspIso [FiniteDimensional ℝ B] (k : A ≃ₗ[ℝ] B)
    (hk : ∀ (g : K) (a : A), k (g • a) = g • k a)
    (hk' : ∀ (g : K) (b : B), k.symm (g • b) = g • k.symm b) (z : RepSuspension K A hz₀) :
    (suspIso hz₀ k.symm hk').1 ((suspIso hz₀ k hk).1 z) = z := by
  induction z using RepSuspension.induction with
  | hbase => rfl
  | hmk a z =>
    exact congrArg (fun a : A ↦ (Smash.mk (a : OnePoint A) z : RepSuspension K A hz₀))
      (k.symm_apply_apply a)

theorem suspIso_suspIso_symm [FiniteDimensional ℝ B] (k : A ≃ₗ[ℝ] B)
    (hk : ∀ (g : K) (a : A), k (g • a) = g • k a)
    (hk' : ∀ (g : K) (b : B), k.symm (g • b) = g • k.symm b) (z : RepSuspension K B hz₀) :
    (suspIso hz₀ k hk).1 ((suspIso hz₀ k.symm hk').1 z) = z := by
  induction z using RepSuspension.induction with
  | hbase => rfl
  | hmk b z =>
    exact congrArg (fun b : B ↦ (Smash.mk (b : OnePoint B) z : RepSuspension K B hz₀))
      (k.apply_symm_apply b)

/-- If `α' ∘ α` is the identity, then `(G₊ ∧_H α') ∘ (G₊ ∧_H α)` is the identity. -/
theorem inducedMap_leftInverse [CompactSpace G] [ContinuousConstSMul H X] {X' : Type*}
    [TopologicalSpace X'] [MulAction H X'] [ContinuousConstSMul H X'] {x₀' : X'}
    (α : PointedEquivariantMap H X' X x₀' x₀) (α' : PointedEquivariantMap H X X' x₀ x₀')
    (h : ∀ x, α'.1 (α.1 x) = x) (z : PointedInduced (H := H) x₀') :
    (inducedMap (G := G) α').1 ((inducedMap α).1 z) = z := by
  induction z using Collapse.induction with
  | hmk z =>
    induction z using TwistedProduct.ind with
    | hp g x =>
      refine (congrArg (inducedMap α').1 (inducedMap_mk α g x)).trans ?_
      exact (inducedMap_mk α' g _).trans (congrArg (PointedInduced.mk g) (h x))
  | hpt => exact (congrArg (inducedMap α').1 (inducedMap α).2).trans (inducedMap α').2

end InducedSpace

/-! ### Induced spaces and suspensions -/

namespace StableClassesOver

variable [CompactSpace G] [ContinuousConstSMul H X] [ContinuousSMul G Y]

variable {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [DistribMulAction G A] [ContinuousSMul G A] [NormedAddCommGroup B] [NormedSpace ℝ B]
  [FiniteDimensional ℝ B] [DistribMulAction H B] (k : A ≃ₗ[ℝ] B)
  (hk : ∀ (h : H) (a : A), k (H.subtype h • a) = h • k a)

/-- The homomorphism `ω₀ᴳ(S^A ∧ (G₊ ∧_H X); Y) → ω₀ᴴ(S^B ∧ X; Y')` is bijective for an isomorphism
`A ≅ B` of representations of `H`. -/
theorem bijective_changeHom_suspSource (h𝒜 : 𝒜 ≤ AdmissibleReps.continuous G)
    (hcof : AdmissibleReps.IsCofinalAlong H.subtype 𝒜 ℬ) {Y' : Type*} [TopologicalSpace Y']
    [MulAction H Y'] {y₀' : Y'} {hy₀' : ∀ h : H, h • y₀' = y₀'}
    (β : PointedEquivariantMap H (Inflated H.subtype Y) Y' (Inflated.of H.subtype y₀) y₀')
    (β' : PointedEquivariantMap H Y' (Inflated H.subtype Y) y₀' (Inflated.of H.subtype y₀))
    (hβ : ∀ y, β'.1 (β.1 y) = y) (hβ' : ∀ y, β.1 (β'.1 y) = y) :
    Function.Bijective (changeHom H.subtype h (suspSource (hx₀ := PointedInduced.smul_base)
      (hx₀' := hx₀) k hk (unitInflated x₀)) β : StableClassesOver 𝒜
        (suspBase A (PointedInduced.smul_base (H := H) (x₀ := x₀))) hy₀ →
          StableClassesOver ℬ (suspBase B hx₀) hy₀') := by
  have hk' : ∀ (h : H) (b : B), k.symm (h • b) = h • k.symm b := symm_smul_of_smul hk
  have := InducedSpace.continuousConstSMul_repSuspension hx₀ A
  have hB : ContinuousConstSMul H (RepSuspension H B hx₀) := by
    refine ⟨fun h ↦ ?_⟩
    have h1 : (fun z : RepSuspension H B hx₀ ↦ h • z) = fun z ↦ (InducedSpace.suspIso hx₀ k hk).1
        (h • (InducedSpace.suspIso hx₀ k.symm hk').1 z) := funext fun z ↦
      ((congrArg (h • ·) (InducedSpace.suspIso_suspIso_symm hx₀ k hk hk' z)).symm.trans
        ((InducedSpace.suspIso hx₀ k hk).1.map_smul h _).symm)
    rw [h1]
    exact (InducedSpace.suspIso hx₀ k hk).1.continuous.comp ((continuous_const_smul h).comp
      (InducedSpace.suspIso hx₀ k.symm hk').1.continuous)
  -- The `G`-homeomorphism `S^A ∧ (G₊ ∧_H X) ≅ G₊ ∧_H (S^B ∧ X)`.
  let γ := (InducedSpace.inducedMap (G := G) (InducedSpace.suspIso hx₀ k hk)).comp
    (InducedSpace.smashInduced hx₀ A)
  let γ' := (InducedSpace.inducedSmash hx₀ A).comp
    (InducedSpace.inducedMap (G := G) (InducedSpace.suspIso hx₀ k.symm hk'))
  have h1 : ∀ z, γ'.1 (γ.1 z) = z := fun z ↦
    (congrArg (InducedSpace.inducedSmash hx₀ A).1 (InducedSpace.inducedMap_leftInverse _ _
      (InducedSpace.suspIso_symm_suspIso hx₀ k hk hk') _)).trans
        (InducedSpace.inducedSmash_smashInduced hx₀ A z)
  have h2 : ∀ z, γ.1 (γ'.1 z) = z := fun z ↦
    (congrArg (InducedSpace.inducedMap (G := G) (InducedSpace.suspIso hx₀ k hk)).1
      (InducedSpace.smashInduced_inducedSmash hx₀ A _)).trans (InducedSpace.inducedMap_leftInverse
        _ _ (InducedSpace.suspIso_suspIso_symm hx₀ k hk hk') z)
  let e : StableClassesOver 𝒜 (PointedInduced.smul_base (H := H)
      (x₀ := (Smash.base : RepSuspension H B hx₀))) hy₀ ≃+ StableClassesOver 𝒜
        (suspBase A (PointedInduced.smul_base (H := H) (x₀ := x₀))) hy₀ :=
    homeoEquiv γ (.id G y₀) γ' (.id G y₀) h2 h1 (fun _ ↦ rfl) fun _ ↦ rfl
  refine (Function.Bijective.of_comp_iff _ e.bijective).1 ?_
  refine (congrArg Function.Bijective (funext fun z ↦ ?_)).mp
    (bijective_changeHom_unitInflated h (hx₀ := suspBase B hx₀) (hy₀ := hy₀) (hy₀' := hy₀') h𝒜 hcof
      β β' hβ hβ')
  refine Eq.trans ?_ (changeHom_mapHom h _ β γ (.id G y₀) z).symm
  refine congrArg (fun α ↦ changeHom H.subtype h α β z)
    (Subtype.ext (EquivariantMap.ext fun z ↦ ?_))
  induction z using RepSuspension.induction with
  | hbase => exact (unitInflated (G := G) Smash.base).2.trans ((γ.infl H.subtype).comp
      (suspSource (hx₀ := PointedInduced.smul_base) (hx₀' := hx₀) k hk (unitInflated x₀))).2.symm
  | hmk b x =>
    obtain ⟨a, rfl⟩ := k.surjective b
    refine Eq.symm ((congrArg (γ.infl H.subtype).1 (suspSource_mk
      (hx₀ := PointedInduced.smul_base) (hx₀' := hx₀) k hk (unitInflated x₀) a x)).trans ?_)
    refine (congrArg (InducedSpace.inducedMap (G := G) (InducedSpace.suspIso hx₀ k hk)).1
      (InducedSpace.smashInduced_mk hx₀ A (a : OnePoint A) 1 x)).trans ?_
    refine (InducedSpace.inducedMap_mk _ _ _).trans ?_
    rw [inv_one, one_smul]
    rfl

end StableClassesOver

/-! ### The graded groups -/

namespace GradedStableClassesOver

/-- **The homomorphism `ω_nᴳ(G₊ ∧_H X; Y) → ω_nᴴ(X; Y)`**: restriction to `H` followed by the map
induced by `i : X → G₊ ∧_H X`, `i(x) = [e, x]`. -/
def inducedHom (n : ℤ) :
    GradedStableClassesOver 𝒜 (PointedInduced.smul_base (H := H) (x₀ := x₀)) hy₀ n →+
      GradedStableClassesOver ℬ hx₀ (resFix H hy₀) n :=
  changeHom H.subtype h (StableClassesOver.unitInflated x₀)
    (ofInflated H.subtype y₀ fun _ _ ↦ rfl) n

/-- In the degree `0` the homomorphism is `TopComb.StableClassesOver.inducedHom`. -/
theorem inducedHom_zero
    (z : StableClassesOver 𝒜 (PointedInduced.smul_base (H := H) (x₀ := x₀)) hy₀) :
    (inducedHom h 0 z : StableClassesOver ℬ hx₀ (resFix H hy₀)) =
      StableClassesOver.inducedHom h z :=
  (StableClassesOver.inducedHom_eq_changeHom h z).symm

variable [CompactSpace G] [ContinuousConstSMul H X]

/-- **The homomorphism `ω_nᴳ(G₊ ∧_H X; Y) → ω_nᴴ(X; Y)` is natural in both variables.** -/
theorem inducedHom_mapHom {X' : Type*} [TopologicalSpace X'] [MulAction H X'] {x₀' : X'}
    {hx₀' : ∀ h : H, h • x₀' = x₀'} {Y' : Type*} [TopologicalSpace Y'] [MulAction G Y'] {y₀' : Y'}
    {hy₀' : ∀ g : G, g • y₀' = y₀'} (α : PointedEquivariantMap H X' X x₀' x₀)
    (β : PointedEquivariantMap G Y Y' y₀ y₀') (n : ℤ)
    (z : GradedStableClassesOver 𝒜 (PointedInduced.smul_base (H := H) (x₀ := x₀)) hy₀ n) :
    (inducedHom h n (mapHom (InducedSpace.inducedMap α) β n z :
      GradedStableClassesOver 𝒜 (PointedInduced.smul_base (H := H) (x₀ := x₀')) hy₀' n) :
        GradedStableClassesOver ℬ hx₀' (resFix H hy₀') n) =
      mapHom α (β.res H) n (inducedHom h n z :
        GradedStableClassesOver ℬ hx₀ (resFix H hy₀) n) := by
  refine (changeHom_mapHom H.subtype h _ _ _ _ n z).trans
    (Eq.trans ?_ (mapHom_changeHom H.subtype h _ _ _ _ n z).symm)
  exact congrArg (fun γ ↦ changeHom H.subtype h γ ((β.res H).comp
    (ofInflated H.subtype y₀ fun _ _ ↦ rfl)) n z)
      (Subtype.ext (EquivariantMap.ext fun x ↦ InducedSpace.inducedMap_mk α 1 x))

variable [ContinuousSMul G Y]

/-- **Bijectivity in all degrees**, for a class `𝒜` of continuous representations of `G` whose
restrictions are cofinal in the class `ℬ`. -/
theorem bijective_inducedHom (h𝒜 : 𝒜 ≤ AdmissibleReps.continuous G)
    (hcof : AdmissibleReps.IsCofinalAlong H.subtype 𝒜 ℬ) : ∀ n : ℤ,
    Function.Bijective (inducedHom h n : GradedStableClassesOver 𝒜
      (PointedInduced.smul_base (H := H) (x₀ := x₀)) hy₀ n →
        GradedStableClassesOver ℬ hx₀ (resFix H hy₀) n)
  | .ofNat 0 => StableClassesOver.bijective_changeHom_unitInflated h h𝒜 hcof _
      (toInflated H.subtype y₀ fun _ _ ↦ rfl) (fun _ ↦ rfl) fun _ ↦ rfl
  | .ofNat (n + 1) =>
    have : ContinuousSMul G (TrivialRep G (n + 1)) := ⟨continuous_snd⟩
    StableClassesOver.bijective_changeHom_suspSource h (trivialRepEquiv G H (n + 1))
      (fun _ _ ↦ rfl) h𝒜 hcof _ (toInflated H.subtype y₀ fun _ _ ↦ rfl) (fun _ ↦ rfl) fun _ ↦ rfl
  | .negSucc n => by
    have : ContinuousSMul G (TrivialRep G (n + 1)) := ⟨continuous_snd⟩
    have := StableOver.continuousSMul_repSuspension_of_compactGroup (TrivialRep G (n + 1)) hy₀
    refine StableClassesOver.bijective_changeHom_unitInflated h h𝒜 hcof
      (sphereTarget (n + 1) (ofInflated H.subtype y₀ fun _ _ ↦ rfl))
      (sphereSource (n + 1) (toInflated H.subtype y₀ fun _ _ ↦ rfl))
      (fun (w : RepSuspension G (TrivialRep G (n + 1)) hy₀) ↦ ?_) fun w ↦ ?_
    · induction w using RepSuspension.induction with
      | hbase => rfl
      | hmk v y => rfl
    · induction w using RepSuspension.induction with
      | hbase => rfl
      | hmk v y => rfl

/-- **The graded form of II.(6.9)** (T. tom Dieck, *Transformation Groups*, p. 146), for classes of
representations: `ω_nᴳ(G₊ ∧_H X; Y) ≅ ω_nᴴ(X; Y)`, `n ∈ ℤ`. -/
def inducedEquiv (h𝒜 : 𝒜 ≤ AdmissibleReps.continuous G)
    (hcof : AdmissibleReps.IsCofinalAlong H.subtype 𝒜 ℬ) (n : ℤ) :
    GradedStableClassesOver 𝒜 (PointedInduced.smul_base (H := H) (x₀ := x₀)) hy₀ n ≃+
      GradedStableClassesOver ℬ hx₀ (resFix H hy₀) n :=
  AddEquiv.ofBijective (inducedHom h n) (bijective_inducedHom h h𝒜 hcof n)

theorem inducedEquiv_apply (h𝒜 : 𝒜 ≤ AdmissibleReps.continuous G)
    (hcof : AdmissibleReps.IsCofinalAlong H.subtype 𝒜 ℬ) (n : ℤ)
    (z : GradedStableClassesOver 𝒜 (PointedInduced.smul_base (H := H) (x₀ := x₀)) hy₀ n) :
    (inducedEquiv h h𝒜 hcof n z : GradedStableClassesOver ℬ hx₀ (resFix H hy₀) n) =
      inducedHom h n z := rfl

/-- **The graded form of II.(6.9)** (T. tom Dieck, *Transformation Groups*, p. 146): for a closed
subgroup `H` of a compact Hausdorff group `G`, for example of a compact Lie group, a pointed
`H`-space `X` and a pointed `G`-space `Y` there are isomorphisms
`ω_nᴳ(G₊ ∧_H X; Y) ≅ ω_nᴴ(X; Y)`, `n ∈ ℤ`. The stable groups are formed over the continuous
representations. -/
def inducedEquivOfIsClosed [T2Space G] (hH : IsClosed (H : Set G)) (n : ℤ) :
    GradedStableClassesOver (AdmissibleReps.continuous G)
      (PointedInduced.smul_base (H := H) (x₀ := x₀)) hy₀ n ≃+
        GradedStableClassesOver (AdmissibleReps.continuous H) hx₀ (resFix H hy₀) n :=
  inducedEquiv (AdmissibleReps.continuous_le_comap H.subtype continuous_subtype_val) le_rfl
    (AdmissibleReps.isCofinalAlong_continuous hH) n

end GradedStableClassesOver

end TopComb
