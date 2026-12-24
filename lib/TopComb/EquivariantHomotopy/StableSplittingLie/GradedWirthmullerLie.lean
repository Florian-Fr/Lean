module

public import TopComb.EquivariantHomotopy.StableSplitting.GradedChangeOfGroups
public import TopComb.EquivariantHomotopy.StableTheoryLie.InducedSpaces
public import TopComb.EquivariantHomotopy.WirthmullerLie.CompactLieGroups

/-!
# The Wirthmüller isomorphism for compact Lie groups in all degrees

Let `K` be a closed subgroup of the compact Lie group `G` and let `L` be the tangent representation
of `G/K` with an invariant norm. The isomorphism `ω₀ᴷ(X; S^L ∧ Y) ≅ ω₀ᴳ(X; G₊ ∧_K Y)` of T. tom
Dieck, *Transformation Groups*, de Gruyter, 1987, II.(6.14), p. 149, is extended to the groups
`ω_n`, `n ∈ ℤ` (`TopComb.GradedStableClassesOver.wirthmullerCompactLie`). In the positive degrees it
is the isomorphism for the space `Sⁿ ∧ X`. In the negative degrees it is the isomorphism for the
space `Sⁿ ∧ Y` together with the homeomorphisms `Sⁿ ∧ S^L ∧ Y ≅ S^L ∧ Sⁿ ∧ Y`
(`TopComb.sphereSwap`) and `G₊ ∧_K (Sⁿ ∧ Y) ≅ Sⁿ ∧ (G₊ ∧_K Y)`.
-/

@[expose] public section

noncomputable section

open Set Topology

open scoped ContDiff Manifold

universe v

namespace TopComb

/-! ### The interchange of two spheres -/

section Swap

variable {G : Type*} [Group G] {X : Type*} [TopologicalSpace X] [MulAction G X] {x₀ : X}
  (hx₀ : ∀ g : G, g • x₀ = x₀) (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
  [FiniteDimensional ℝ A] [DistribMulAction G A] [NormedAddCommGroup B] [NormedSpace ℝ B]
  [FiniteDimensional ℝ B] [DistribMulAction G B]

/-- The pointed `G`-map `S^A ∧ (S^B ∧ X) → S^B ∧ (S^A ∧ X)`, `a ∧ b ∧ x ↦ b ∧ a ∧ x`. -/
def sphereSwap : PointedEquivariantMap G (RepSuspension₂ G A B hx₀) (RepSuspension₂ G B A hx₀)
    Smash.base Smash.base :=
  (sphereSumInv hx₀ (LinearEquiv.refl ℝ (B × A)) fun _ _ ↦ rfl).comp
    (sphereSumMap hx₀ (LinearEquiv.prodComm ℝ A B) fun _ _ ↦ rfl)

/-- The exchange of the spheres maps `a ∧ (b ∧ x)` to `b ∧ (a ∧ x)`. -/
theorem sphereSwap_mk (a : OnePoint A) (b : OnePoint B) (x : X) :
    (sphereSwap hx₀ A B).1 (Smash.mk a (Smash.mk b x)) = Smash.mk b (Smash.mk a x) := by
  refine (Homeomorph.symm_apply_eq (sphereSumHomeomorph hx₀ (LinearEquiv.refl ℝ (B × A)))).2 ?_
  refine (sphereSumHomeomorph_mk hx₀ _ a b x).trans (Eq.trans ?_
    (sphereSumHomeomorph_mk hx₀ _ b a x).symm)
  refine congrArg (fun s ↦ (Smash.mk s x : RepSuspension G (B × A) hx₀)) ?_
  cases a <;> cases b <;> rfl

/-- The exchange of the spheres in both orders is the identity. -/
theorem sphereSwap_sphereSwap (z : RepSuspension₂ G A B hx₀) :
    (sphereSwap hx₀ B A).1 ((sphereSwap hx₀ A B).1 z) = z := by
  induction z using smash₂_induction with
  | h a b x => rw [sphereSwap_mk, sphereSwap_mk]

end Swap

namespace GradedStableClassesOver

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] {I : ModelWithCorners ℝ E M} [I.Boundaryless]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [ChartedSpace M G]
  [LieGroup I ∞ G] [T2Space G] [CompactSpace G] {K : Subgroup G} [CompactSpace K]
  {hK : IsClosed (K : Set G)} {L : Type*} [NormedAddCommGroup L]
  [NormedSpace ℝ L] [FiniteDimensional ℝ L] [DistribMulAction K L] [SMulCommClass K ℝ L]
  {θ : L ≃ₗ[ℝ] Subgroup.QuotientModelSpace I K}
  {Y : Type*} [TopologicalSpace Y] [MulAction K Y] [ContinuousSMul K Y] {y₀ : Y}
  {hy₀ : ∀ h : K, h • y₀ = y₀} {X : Type*} [TopologicalSpace X] [MulAction G X]
  [ContinuousSMul G X] {x₀ : X} {hx₀ : ∀ g : G, g • x₀ = x₀}

variable (L hy₀) in
/-- The pointed `K`-map `Sⁿ ∧ (S^L ∧ Y) → S^L ∧ (Sⁿ ∧ Y)`, where the second sphere is that of the
restriction of the trivial representation of `G`. -/
def swapSphere (n : ℕ) : PointedEquivariantMap K (RepSuspension K (TrivialRep K n) (suspBase L hy₀))
    (RepSuspension K L (suspBase (TrivialRep G n) hy₀)) Smash.base Smash.base :=
  (repSmashMap (suspBase (TrivialRep K n) hy₀) (suspBase (TrivialRep G n) hy₀) L
    (trivialSphereRes K hy₀ n)).comp (sphereSwap hy₀ (TrivialRep K n) L)

omit [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [CompactSpace G] [CompactSpace K]
  [SMulCommClass K ℝ L] [ContinuousSMul K Y] in
/-- The exchange maps `a ∧ (l ∧ y)` to `l ∧ (a ∧ y)`. -/
theorem swapSphere_mk (n : ℕ) (a : OnePoint (TrivialRep K n)) (l : OnePoint L) (y : Y) :
    (swapSphere (G := G) L hy₀ n).1 (Smash.mk a (Smash.mk l y)) =
      Smash.mk l (Smash.mk (show OnePoint (TrivialRep G n) from a) y) :=
  congrArg (repSmashMap (suspBase (TrivialRep K n) hy₀) (suspBase (TrivialRep G n) hy₀) L
    (trivialSphereRes K hy₀ n)).1 (sphereSwap_mk hy₀ (TrivialRep K n) L a l y)

/-- The isomorphism `ω₀ᴷ(X; Sⁿ ∧ S^L ∧ Y) ≅ ω₀ᴷ(X; S^L ∧ Sⁿ ∧ Y)`. -/
def swapEquiv (n : ℕ) : StableClassesOver (AdmissibleReps.continuous K) (resFix K hx₀)
      (trivialBase n (suspBase L hy₀)) ≃+
    StableClassesOver (AdmissibleReps.continuous K) (resFix K hx₀)
      (suspBase L (suspBase (TrivialRep G n) hy₀)) :=
  StableClassesOver.homeoEquiv (.id K x₀) (swapSphere L hy₀ n) (.id K x₀)
    ((sphereSwap hy₀ L (TrivialRep K n)).comp (repSmashMap (suspBase (TrivialRep G n) hy₀)
      (suspBase (TrivialRep K n) hy₀) L (trivialSphereOfRes K hy₀ n)))
    (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun z ↦ by
      induction z using smash₂_induction with
      | h a l y =>
        refine (congrArg _ (swapSphere_mk n a l y)).trans ?_
        exact sphereSwap_mk hy₀ L (TrivialRep K n) l a y)
    fun z ↦ by
      induction z using smash₂_induction with
      | h l a y =>
        refine (congrArg (swapSphere L hy₀ n).1
          (sphereSwap_mk hy₀ L (TrivialRep K n) l a y)).trans ?_
        exact swapSphere_mk n a l y

omit [CompactSpace G] [T2Space G] [IsTopologicalGroup G] [CompactSpace K] [ContinuousSMul K Y]
  [ContinuousSMul G X] in
/-- The isomorphism `ω₀ᴷ(Sⁿ ∧ X; Y) ≅ ω₀ᴷ(Sⁿ ∧ X; Y)` for the two descriptions of the action of `K`
on `Sⁿ ∧ X`. -/
def sourceResEquiv (n : ℕ) : StableClassesOver (AdmissibleReps.continuous K)
      (trivialBase n (resFix K hx₀)) hy₀ ≃+
    StableClassesOver (AdmissibleReps.continuous K) (resFix K (trivialBase n hx₀)) hy₀ :=
  StableClassesOver.homeoEquiv (trivialToRes K hx₀ n) (.id K y₀) (trivialOfRes K hx₀ n) (.id K y₀)
    (fun z ↦ congrArg (fun f ↦ f.1 z) (trivialToRes_trivialOfRes K hx₀ n))
      (fun z ↦ congrArg (fun f ↦ f.1 z) (trivialOfRes_trivialToRes K hx₀ n)) (fun _ ↦ rfl)
        fun _ ↦ rfl

/-- The isomorphism `ω₀ᴳ(X; G₊ ∧_K (Sⁿ ∧ Y)) ≅ ω₀ᴳ(X; Sⁿ ∧ (G₊ ∧_K Y))`. -/
def inducedSmashEquiv (n : ℕ) : StableClassesOver (AdmissibleReps.continuous G) hx₀
      (PointedInduced.smul_base (H := K)
        (x₀ := (Smash.base : RepSuspension K (TrivialRep G n) hy₀))) ≃+
    StableClassesOver (AdmissibleReps.continuous G) hx₀
      (trivialBase n (PointedInduced.smul_base (H := K) (x₀ := y₀))) :=
  have : ContinuousSMul G (TrivialRep G n) := ⟨continuous_snd⟩
  StableClassesOver.homeoEquiv (.id G x₀) (InducedSpace.inducedSmash hy₀ (TrivialRep G n))
    (.id G x₀) (InducedSpace.smashInduced hy₀ (TrivialRep G n)) (fun _ ↦ rfl) (fun _ ↦ rfl)
      (InducedSpace.smashInduced_inducedSmash hy₀ _) (InducedSpace.inducedSmash_smashInduced hy₀ _)

/-- **The Wirthmüller isomorphism in all degrees** `ω_nᴷ(X; S^L ∧ Y) ≅ ω_nᴳ(X; G₊ ∧_K Y)`, `n ∈ ℤ`,
for a closed subgroup `K` of the compact Lie group `G` and the tangent representation `L` of `G/K`
(T. tom Dieck, *Transformation Groups*, (6.14), p. 149). -/
def wirthmullerCompactLie (hL : ∀ (h : K) (l : L), ‖h • l‖ = ‖l‖)
    (hθ : letI := cosetIsotropyAction I hK; ∀ (h : K) l, θ (h • l) = h • θ l) : ∀ n : ℤ,
    GradedStableClassesOver (AdmissibleReps.continuous K) (resFix K hx₀) (suspBase L hy₀) n ≃+
      GradedStableClassesOver (AdmissibleReps.continuous G) hx₀
        (PointedInduced.smul_base (H := K) (x₀ := y₀)) n
  | .ofNat 0 => StableClassesOver.wirthmullerCompactLie hL hθ
  | .ofNat (n + 1) =>
    have : ContinuousSMul G (TrivialRep G (n + 1)) := ⟨continuous_snd⟩
    have := StableOver.continuousSMul_repSuspension_of_compactGroup (TrivialRep G (n + 1)) hx₀
    (sourceResEquiv (hx₀ := hx₀) (n + 1)).trans (StableClassesOver.wirthmullerCompactLie
      (hx₀ := trivialBase (n + 1) hx₀) (hy₀ := hy₀) hL hθ)
  | .negSucc n =>
    have : ContinuousSMul K (TrivialRep G (n + 1)) := ⟨continuous_snd⟩
    have := StableOver.continuousSMul_repSuspension_of_compactGroup (TrivialRep G (n + 1)) hy₀
    ((swapEquiv (hx₀ := hx₀) (hy₀ := hy₀) (n + 1)).trans (StableClassesOver.wirthmullerCompactLie
      (hx₀ := hx₀) (hy₀ := suspBase (TrivialRep G (n + 1)) hy₀) hL hθ)).trans
        (inducedSmashEquiv (hx₀ := hx₀) (hy₀ := hy₀) (n + 1))

end GradedStableClassesOver

end TopComb
