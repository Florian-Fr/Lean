module

public import TopComb.EquivariantRetracts.StrataExtension.LinearSpheres
public import TopComb.EquivariantRetracts.StrataExtension.FiniteWeylSteps

/-!
# Extension of equivariant maps on representation spheres and disks

Let `G` be a compact Lie group, `V` a finite-dimensional real representation and `Y` a `G`-space.
The dimension of the orbit space of the stratum of type `G/K` is at most `dim V^K - dim WK` for
`S^V` and the unit ball `D(V)`, and at most `dim V^K - 1 - dim WK` for the unit sphere `S(V)`.

* `TopComb.exists_extension_onePoint`, `TopComb.exists_homotopy_extension_onePoint`: extension of
  equivariant maps and homotopies from a closed subspace `A` of `S^V` which is a `G`-ENR, if
  `πᵢ(Y^K) = 0` for `i < dim V^K - dim WK`, or `i < dim V^K - dim WK + 1` respectively, for the
  isotropy groups `K` of the points outside `A`.
* `TopComb.exists_homotopy_extension_onePoint_of_infinite`,
  `TopComb.homotopyExtends_onePoint_of_finite_steps`: if `Y^K` is `(dim V^K - 1)`-connected,
  homotopies extend over the strata with infinite `WK`; only the strata with finite `WK` need other
  arguments.
* `TopComb.exists_extension_unitSphere`, `TopComb.exists_homotopy_unitSphere_of_infinite` and
  `TopComb.exists_extension_closedBall`: the corresponding statements for `S(V)` and `D(V)`.

No condition on `Y` besides the homotopy groups of its fixed point sets is needed. In particular `Y`
can be a loop space `Ω^W Σ^W Z`. These statements replace the arguments with the cells of `S^V` in
T. tom Dieck, *Transformation Groups*, Sections II.2 and II.4, if `G` is not finite.
-/

@[expose] public section

open Set Topology TopologicalSpace MulAction Module Metric
open scoped OnePoint

universe u v

namespace TopComb

local notation "I" => unitInterval

section General

variable {G : Type v} [Group G] [TopologicalSpace G] [CompactSpace G] {M : Type u}
  [TopologicalSpace M] [MulAction G M]

/-- The complement of a closed invariant subspace of a locally smooth `G`-space is locally
smooth. -/
theorem IsLocallySmooth.complSubMulAction [IsTopologicalGroup G] [ContinuousSMul G M] [T1Space M]
    (hs : IsLocallySmooth G M) {A : SubMulAction G M} (hA : IsClosed (A : Set M)) :
    IsLocallySmooth G (TopComb.complSubMulAction A) :=
  hs.subtype _ hA.isOpen_compl

omit [TopologicalSpace G] [CompactSpace G] in
/-- A bound for the dimension of `M^K` is a bound for the dimension of `M^K ∖ A`. -/
theorem hasCoveringDimLE_fixedPoints_sdiff [MetrizableSpace M] {K : Subgroup G} {n : ℕ}
    (h : HasCoveringDimLE (MulAction.fixedPoints K M) n) (A : Set M) :
    HasCoveringDimLE (MulAction.fixedPoints K M \ A : Set M) n :=
  (IsEmbedding.inclusion sdiff_subset).hasCoveringDimLE h

end General

/-! ### The spheres `S^V` -/

section OnePoint

variable {G : Type v} [Group G] [TopologicalSpace G] [CompactSpace G]
  (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
  {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [DistribMulAction G V] [SMulCommClass G ℝ V] [ContinuousSMul G V]
  {Y : Type*} [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]

include hG

/-- **Extension of equivariant maps on `S^V`.** Let `V` be a finite-dimensional representation of
the compact Lie group `G` and `A` a closed invariant subspace of `S^V` which is a `G`-ENR. For the
isotropy groups `K` of the points outside `A` let `Y^K` be nonempty and `πᵢ(Y^K) = 0` for
`i < dim V^K - dim WK`. Then each equivariant map `A → Y` extends to `S^V`. -/
theorem exists_extension_onePoint (A : SubMulAction G (OnePoint V))
    (hA : IsClosed (A : Set (OnePoint V))) (hAG : IsGENR G A)
    (hY : ∀ x ∉ A, IsConnBelow (finrank ℝ (repFixed V (stabilizer G x)) - weylDim (stabilizer G x))
      (MulAction.fixedPoints (stabilizer G x) Y)) (f : C(A, Y))
    (hf : ∀ (g : G) a, f (g • a) = g • f a) :
    ∃ F : C(OnePoint V, Y), (∀ (g : G) x, F (g • x) = g • F x) ∧ ∀ a : A, F a = f a := by
  have := hG.isTopologicalGroup
  have hM := isGENR_onePoint G V
  have := hM.continuousSMul
  have := hM.isENR.metrizableSpace
  exact hM.exists_extension_of_weylDim hG A hA hAG
    ((isLocallySmooth_onePoint V hG).complSubMulAction hA) (fun K ↦ finrank ℝ (repFixed V K))
    (fun x _ ↦ hasCoveringDimLE_fixedPoints_sdiff (hasCoveringDimLE_fixedPoints_onePoint _) _) hY f
    hf

/-- **Extension of equivariant homotopies on `S^V`.** Let `V` be a finite-dimensional
representation of the compact Lie group `G` and `A` a closed invariant subspace of `S^V` which is a
`G`-ENR. For the isotropy groups `K` of the points outside `A` let `Y^K` be nonempty and
`πᵢ(Y^K) = 0` for `i < dim V^K - dim WK + 1`. Then each equivariant homotopy on `A` between the
restrictions of two equivariant maps `S^V → Y` extends to an equivariant homotopy between them. -/
theorem exists_homotopy_extension_onePoint (A : SubMulAction G (OnePoint V))
    (hA : IsClosed (A : Set (OnePoint V))) (hAG : IsGENR G A)
    (hY : ∀ x ∉ A, IsConnBelow
      (finrank ℝ (repFixed V (stabilizer G x)) - weylDim (stabilizer G x) + 1)
      (MulAction.fixedPoints (stabilizer G x) Y)) (f₀ f₁ : C(OnePoint V, Y))
    (hf₀ : ∀ (g : G) x, f₀ (g • x) = g • f₀ x) (hf₁ : ∀ (g : G) x, f₁ (g • x) = g • f₁ x)
    (h : C(A × I, Y)) (hh : ∀ (g : G) (a : A) t, h (g • a, t) = g • h (a, t))
    (h0 : ∀ a, h (a, 0) = f₀ a) (h1 : ∀ a, h (a, 1) = f₁ a) :
    ∃ H : C(OnePoint V × I, Y), (∀ (g : G) x t, H (g • x, t) = g • H (x, t)) ∧
      (∀ x, H (x, 0) = f₀ x) ∧ (∀ x, H (x, 1) = f₁ x) ∧ ∀ (a : A) t, H (a, t) = h (a, t) := by
  have := hG.isTopologicalGroup
  have hM := isGENR_onePoint G V
  have := hM.continuousSMul
  have := hM.isENR.metrizableSpace
  exact hM.exists_homotopy_extension_of_weylDim hG A hA hAG
    ((isLocallySmooth_onePoint V hG).complSubMulAction hA) (fun K ↦ finrank ℝ (repFixed V K))
    (fun x _ ↦ hasCoveringDimLE_fixedPoints_sdiff (hasCoveringDimLE_fixedPoints_onePoint _) _) hY
    f₀ f₁ hf₀ hf₁ h hh h0 h1

/-- **No obstruction on `S^V` at strata with infinite Weyl group.** Let `A ⊆ B` be closed invariant
subspaces of `S^V` which are `G`-ENRs, such that `WK` is infinite for the isotropy groups `K` of the
points of `B ∖ A`. If `Y^K` is nonempty and `πᵢ(Y^K) = 0` for `i < dim V^K`, that is, `Y^K` is
`(dim V^K - 1)`-connected, then each equivariant homotopy on `A` between the restrictions of two
equivariant maps `B → Y` extends to an equivariant homotopy between them. -/
theorem exists_homotopy_extension_onePoint_of_infinite {A B : SubMulAction G (OnePoint V)}
    (hAB : A ≤ B) (hA : IsClosed (A : Set (OnePoint V))) (hB : IsClosed (B : Set (OnePoint V)))
    (hAG : IsGENR G A) (hBG : IsGENR G B)
    (hW : ∀ x ∈ B, x ∉ A → Infinite (NormalizerQuotient (stabilizer G x)))
    (hY : ∀ x ∈ B, x ∉ A → IsConnBelow (finrank ℝ (repFixed V (stabilizer G x)))
      (MulAction.fixedPoints (stabilizer G x) Y)) (f₀ f₁ : C(B, Y))
    (hf₀ : ∀ (g : G) x, f₀ (g • x) = g • f₀ x) (hf₁ : ∀ (g : G) x, f₁ (g • x) = g • f₁ x)
    (h : C(A × I, Y)) (hh : ∀ (g : G) (a : A) t, h (g • a, t) = g • h (a, t))
    (h0 : ∀ a : A, h (a, 0) = f₀ ⟨a, hAB a.2⟩) (h1 : ∀ a : A, h (a, 1) = f₁ ⟨a, hAB a.2⟩) :
    ∃ H : C(B × I, Y), (∀ (g : G) x t, H (g • x, t) = g • H (x, t)) ∧ (∀ x, H (x, 0) = f₀ x) ∧
      (∀ x, H (x, 1) = f₁ x) ∧ ∀ (a : A) t, H (⟨a, hAB a.2⟩, t) = h (a, t) := by
  have := hG.isTopologicalGroup
  have hM := isGENR_onePoint G V
  have := hM.continuousSMul
  have := hM.isENR.metrizableSpace
  exact hM.exists_homotopy_extension_of_infinite hG le_rfl hAB hA hB hAG hBG
    ((isLocallySmooth_onePoint V hG).complSubMulAction hA) (fun K ↦ finrank ℝ (repFixed V K))
    (fun x _ _ ↦ hasCoveringDimLE_fixedPoints_sdiff (hasCoveringDimLE_fixedPoints_onePoint _) _) hW
    hY f₀ f₁ hf₀ hf₁ h hh h0 h1

/-- **Reduction to finite Weyl groups on `S^V`.** Let `A` be a closed invariant subspace of `S^V`
which is a `G`-ENR, and for the isotropy groups `K` of the points outside `A` with `WK` infinite let
`Y^K` be `(dim V^K - 1)`-connected. An equivariant homotopy on `A` between the restrictions of two
equivariant maps `S^V → Y` extends to an equivariant homotopy between them if it can be extended
over the strata with finite `WK`, one after the other, in the sense of
`TopComb.IsGENR.homotopyExtends_of_finite_steps`. -/
theorem homotopyExtends_onePoint_of_finite_steps (A : SubMulAction G (OnePoint V))
    (hA : IsClosed (A : Set (OnePoint V))) (hAG : IsGENR G A)
    (hY : ∀ x ∉ A, Infinite (NormalizerQuotient (stabilizer G x)) →
      IsConnBelow (finrank ℝ (repFixed V (stabilizer G x)))
        (MulAction.fixedPoints (stabilizer G x) Y)) (f₀ f₁ : C(OnePoint V, Y))
    (hf₀ : ∀ (g : G) x, f₀ (g • x) = g • f₀ x) (hf₁ : ∀ (g : G) x, f₁ (g • x) = g • f₁ x)
    (h : C(A × I, Y)) (hh : ∀ (g : G) (a : A) t, h (g • a, t) = g • h (a, t))
    (h0 : ∀ a, h (a, 0) = f₀ a) (h1 : ∀ a, h (a, 1) = f₁ a)
    (step : ∀ (x : OnePoint V) (B' B : SubMulAction G (OnePoint V)), x ∉ A →
      Finite (NormalizerQuotient (stabilizer G x)) → A ≤ B' → IsClosed (B' : Set (OnePoint V)) →
      IsClosed (B : Set (OnePoint V)) → IsGENR G B' → IsGENR G B →
      (∀ y, y ∈ B ↔ y ∈ B' ∨ orbitTypeOf G y = orbitTypeOf G x) →
      (∀ y ∈ B', orbitTypeOf G y = orbitTypeOf G x → y ∈ A) →
      (∀ y, orbitTypeOf G x < orbitTypeOf G y → y ∈ B') →
      HomotopyExtends f₀ f₁ h B' → HomotopyExtends f₀ f₁ h B) :
    ∃ H : C(OnePoint V × I, Y), (∀ (g : G) x t, H (g • x, t) = g • H (x, t)) ∧
      (∀ x, H (x, 0) = f₀ x) ∧ (∀ x, H (x, 1) = f₁ x) ∧ ∀ (a : A) t, H (a, t) = h (a, t) := by
  have := hG.isTopologicalGroup
  have hM := isGENR_onePoint G V
  have := hM.continuousSMul
  have := hM.isENR.metrizableSpace
  exact hM.homotopyExtends_of_finite_steps hG A hA hAG
    ((isLocallySmooth_onePoint V hG).complSubMulAction hA) (fun K ↦ finrank ℝ (repFixed V K))
    (fun x _ _ ↦ hasCoveringDimLE_fixedPoints_sdiff (hasCoveringDimLE_fixedPoints_onePoint _) _) hY
    f₀ f₁ hf₀ hf₁ h hh h0 h1 step

omit hG [CompactSpace G] [TopologicalSpace G] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [SMulCommClass G ℝ V] [ContinuousSMul G V] in
variable (G V) in
/-- The invariant subspace `{∞}` of `S^V`. -/
def inftySubMulAction : SubMulAction G (OnePoint V) where
  carrier := {∞}
  smul_mem' g x hx := by
    rw [mem_singleton_iff] at hx ⊢
    rw [hx, onePoint_smul_infty]

omit [FiniteDimensional ℝ V] [NormedSpace ℝ V] [SMulCommClass G ℝ V] [ContinuousSMul G V] in
variable (V) in
/-- The subspace `{∞}` of `S^V` is a `G`-ENR. -/
theorem isGENR_inftySubMulAction : IsGENR G (inftySubMulAction G V) := by
  have h : ∀ x : inftySubMulAction G V, x = ⟨∞, rfl⟩ := fun x ↦ Subtype.ext x.2
  have hE : IsENR (inftySubMulAction G V) := isENR_of_retraction (F := ℝ) (g := fun _ ↦ 0)
    (U := univ) (r := fun _ ↦ ⟨∞, rfl⟩) continuous_const isOpen_univ (fun _ ↦ mem_univ _)
    continuousOn_const fun x ↦ (h x).symm
  exact isGENR_of_trivial hG hE fun g x ↦ (h _).trans (h x).symm

/-- **Pointed homotopies on `S^V`.** Let `f₀, f₁ : S^V → Y` be equivariant maps with
`f₀(∞) = f₁(∞)`. If `Y^K` is nonempty and `πᵢ(Y^K) = 0` for `i < dim V^K - dim WK + 1` for the
isotropy groups `K` of the points of `V`, then `f₀` and `f₁` are equivariantly homotopic relative to
`∞`. -/
theorem exists_pointed_homotopy_onePoint
    (hY : ∀ v : V, IsConnBelow
      (finrank ℝ (repFixed V (stabilizer G v)) - weylDim (stabilizer G v) + 1)
      (MulAction.fixedPoints (stabilizer G v) Y)) (f₀ f₁ : C(OnePoint V, Y))
    (hf₀ : ∀ (g : G) x, f₀ (g • x) = g • f₀ x) (hf₁ : ∀ (g : G) x, f₁ (g • x) = g • f₁ x)
    (h : f₀ ∞ = f₁ ∞) :
    ∃ H : C(OnePoint V × I, Y), (∀ (g : G) x t, H (g • x, t) = g • H (x, t)) ∧
      (∀ x, H (x, 0) = f₀ x) ∧ (∀ x, H (x, 1) = f₁ x) ∧ ∀ t, H (∞, t) = f₀ ∞ := by
  have ha : ∀ a : inftySubMulAction G V, (a : OnePoint V) = ∞ := fun a ↦ a.2
  obtain ⟨H, h1, h2, h3, h4⟩ := exists_homotopy_extension_onePoint hG (inftySubMulAction G V)
    (isClosed_singleton (x := (∞ : OnePoint V))) (isGENR_inftySubMulAction hG V) (Y := Y)
    (fun x hx ↦ by
      obtain ⟨v, rfl⟩ := OnePoint.ne_infty_iff_exists.1 hx
      rw [stabilizer_onePoint_coe]
      exact hY v) f₀ f₁ hf₀ hf₁ ⟨fun _ ↦ f₀ ∞, continuous_const⟩ (fun g _ _ ↦ by
        change f₀ ∞ = g • f₀ ∞
        rw [← hf₀, onePoint_smul_infty]) (fun a ↦ by rw [ha a]; rfl) fun a ↦ by
        rw [ha a, ← h]; rfl
  exact ⟨H, h1, h2, h3, fun t ↦ h4 ⟨∞, rfl⟩ t⟩

end OnePoint

/-! ### The unit spheres `S(V)` -/

section UnitSphere

variable {G : Type v} [Group G] [TopologicalSpace G] [CompactSpace G]
  (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
  {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  (ρ : Representation ℝ G V) (hρ : ∀ g v, ‖ρ g v‖ = ‖v‖)
  (hc : Continuous fun p : G × V ↦ ρ p.1 p.2)
  {Y : Type*} [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]

include hG hc

/-- **Extension of equivariant maps on `S(V)`.** Let `V` be an orthogonal representation of the
compact Lie group `G` and `A` a closed invariant subspace of the unit sphere `S(V)` which is a
`G`-ENR, for example the unit sphere of a subrepresentation. For the isotropy groups `K` of the
points outside `A` let `Y^K` be nonempty and `πᵢ(Y^K) = 0` for `i < dim V^K - 1 - dim WK`. Then each
equivariant map `A → Y` extends to `S(V)`. -/
theorem exists_extension_unitSphere :
    letI := unitSphereAction ρ hρ
    ∀ (A : SubMulAction G (sphere (0 : V) 1)), IsClosed (A : Set (sphere (0 : V) 1)) →
      IsGENR G A → (∀ x ∉ A, IsConnBelow
        (finrank ℝ (repFixedSpace ρ (stabilizer G x)) - 1 - weylDim (stabilizer G x))
        (MulAction.fixedPoints (stabilizer G x) Y)) →
      ∀ f : C(A, Y), (∀ (g : G) a, f (g • a) = g • f a) →
        ∃ F : C(sphere (0 : V) 1, Y), (∀ (g : G) x, F (g • x) = g • F x) ∧ ∀ a : A, F a = f a := by
  let _ := unitSphereAction ρ hρ
  intro A hA hAG hY f hf
  have := hG.isTopologicalGroup
  have hM : IsGENR G (sphere (0 : V) 1) := isGENR_unitSphere ρ hρ hc
  have := hM.continuousSMul
  exact hM.exists_extension_of_weylDim hG A hA hAG
    ((isLocallySmooth_unitSphere hG ρ hρ hc).complSubMulAction hA)
    (fun K ↦ finrank ℝ (repFixedSpace ρ K) - 1)
    (fun x _ ↦ hasCoveringDimLE_fixedPoints_sdiff
      (hasCoveringDimLE_fixedPoints_unitSphere ρ hρ _) _) hY f hf

/-- **Extension of equivariant homotopies on `S(V)`.** Let `V` be an orthogonal representation of
the compact Lie group `G` and `A` a closed invariant subspace of the unit sphere `S(V)` which is a
`G`-ENR. For the isotropy groups `K` of the points outside `A` let `Y^K` be nonempty and
`πᵢ(Y^K) = 0` for `i < dim V^K - 1 - dim WK + 1`. Then each equivariant homotopy on `A` between the
restrictions of two equivariant maps `S(V) → Y` extends to an equivariant homotopy between them. -/
theorem exists_homotopy_extension_unitSphere :
    letI := unitSphereAction ρ hρ
    ∀ (A : SubMulAction G (sphere (0 : V) 1)), IsClosed (A : Set (sphere (0 : V) 1)) →
      IsGENR G A → (∀ x ∉ A, IsConnBelow
        (finrank ℝ (repFixedSpace ρ (stabilizer G x)) - 1 - weylDim (stabilizer G x) + 1)
        (MulAction.fixedPoints (stabilizer G x) Y)) →
      ∀ f₀ f₁ : C(sphere (0 : V) 1, Y), (∀ (g : G) x, f₀ (g • x) = g • f₀ x) →
        (∀ (g : G) x, f₁ (g • x) = g • f₁ x) → ∀ h : C(A × I, Y),
        (∀ (g : G) (a : A) t, h (g • a, t) = g • h (a, t)) → (∀ a, h (a, 0) = f₀ a) →
        (∀ a, h (a, 1) = f₁ a) →
        ∃ H : C(sphere (0 : V) 1 × I, Y), (∀ (g : G) x t, H (g • x, t) = g • H (x, t)) ∧
          (∀ x, H (x, 0) = f₀ x) ∧ (∀ x, H (x, 1) = f₁ x) ∧ ∀ (a : A) t, H (a, t) = h (a, t) := by
  let _ := unitSphereAction ρ hρ
  intro A hA hAG hY f₀ f₁ hf₀ hf₁ h hh h0 h1
  have := hG.isTopologicalGroup
  have hM : IsGENR G (sphere (0 : V) 1) := isGENR_unitSphere ρ hρ hc
  have := hM.continuousSMul
  exact hM.exists_homotopy_extension_of_weylDim hG A hA hAG
    ((isLocallySmooth_unitSphere hG ρ hρ hc).complSubMulAction hA)
    (fun K ↦ finrank ℝ (repFixedSpace ρ K) - 1)
    (fun x _ ↦ hasCoveringDimLE_fixedPoints_sdiff
      (hasCoveringDimLE_fixedPoints_unitSphere ρ hρ _) _) hY f₀ f₁ hf₀ hf₁ h hh h0 h1

/-- **Homotopies on spheres with infinite Weyl groups.** Let `V` be an orthogonal representation of
the compact Lie group `G` such that `WK` is infinite for all isotropy groups `K` of `S(V)`. If `Y^K`
is nonempty and `πᵢ(Y^K) = 0` for `i < dim V^K - 1`, for these `K`, then any two equivariant maps
`S(V) → Y` are equivariantly homotopic. -/
theorem exists_homotopy_unitSphere_of_infinite :
    letI := unitSphereAction ρ hρ
    (∀ x : sphere (0 : V) 1, Infinite (NormalizerQuotient (stabilizer G x))) →
      (∀ x : sphere (0 : V) 1, IsConnBelow (finrank ℝ (repFixedSpace ρ (stabilizer G x)) - 1)
        (MulAction.fixedPoints (stabilizer G x) Y)) →
      ∀ f₀ f₁ : C(sphere (0 : V) 1, Y), (∀ (g : G) x, f₀ (g • x) = g • f₀ x) →
        (∀ (g : G) x, f₁ (g • x) = g • f₁ x) →
        ∃ H : C(sphere (0 : V) 1 × I, Y), (∀ (g : G) x t, H (g • x, t) = g • H (x, t)) ∧
          (∀ x, H (x, 0) = f₀ x) ∧ ∀ x, H (x, 1) = f₁ x := by
  let _ := unitSphereAction ρ hρ
  intro hW hY f₀ f₁ hf₀ hf₁
  have := hG.isTopologicalGroup
  have hM : IsGENR G (sphere (0 : V) 1) := isGENR_unitSphere ρ hρ hc
  have := hM.continuousSMul
  have hE : IsEmpty (⊥ : SubMulAction G (sphere (0 : V) 1)) := ⟨fun x ↦ x.2⟩
  obtain ⟨H, h1, h2, h3, -⟩ := hM.homotopyExtends_of_finite_steps hG ⊥ isClosed_empty (Or.inl hE)
    ((isLocallySmooth_unitSphere hG ρ hρ hc).complSubMulAction isClosed_empty)
    (fun K ↦ finrank ℝ (repFixedSpace ρ K) - 1)
    (fun x _ _ ↦ hasCoveringDimLE_fixedPoints_sdiff
      (hasCoveringDimLE_fixedPoints_unitSphere ρ hρ _) _) (fun x _ _ ↦ hY x) f₀ f₁ hf₀ hf₁
    ⟨fun p ↦ hE.elim p.1, continuous_of_discreteTopology⟩ (fun _ a ↦ hE.elim a)
    (fun a ↦ hE.elim a) (fun a ↦ hE.elim a) fun x _ _ _ hF ↦
      (not_finite_iff_infinite.2 (hW x) hF).elim
  exact ⟨H, h1, h2, h3⟩

end UnitSphere

/-! ### The unit balls `D(V)` -/

section Ball

variable {G : Type v} [Group G] [TopologicalSpace G] [CompactSpace G]
  (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
  {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [DistribMulAction G V] [SMulCommClass G ℝ V] [ContinuousSMul G V]
  (hV : ∀ (g : G) (v : V), ‖g • v‖ = ‖v‖)
  {Y : Type*} [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]

/-- **The unit ball of a representation of a compact group is a `G`-ENR**, a retract of `V`. -/
theorem isGENR_closedBall [IsTopologicalGroup G] : IsGENR G (closedBallSubMulAction hV 1) := by
  have h0 : ∀ v : V, 0 < max 1 ‖v‖ := fun v ↦ lt_max_of_lt_left one_pos
  refine (isGENR_representation G V).of_retract (i := Subtype.val)
    (p := fun v ↦ ⟨(max 1 ‖v‖)⁻¹ • v, ?_⟩) continuous_subtype_val ?_ (fun x ↦ Subtype.ext ?_)
    (fun _ _ ↦ rfl) fun g v ↦ Subtype.ext ?_
  · change _ ∈ closedBall (0 : V) 1
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg (h0 v).le,
      inv_mul_le_iff₀ (h0 v), mul_one]
    exact le_max_right _ _
  · exact Continuous.subtype_mk (((continuous_const.max continuous_norm).inv₀ fun v ↦
      (h0 v).ne').smul continuous_id) _
  · have hx : ‖(x : V)‖ ≤ 1 := mem_closedBall_zero_iff.1 x.2
    change (max 1 ‖(x : V)‖)⁻¹ • (x : V) = x
    rw [max_eq_left hx, inv_one, one_smul]
  · change (max 1 ‖g • v‖)⁻¹ • g • v = g • (max 1 ‖v‖)⁻¹ • v
    rw [hV, smul_comm g]

omit [TopologicalSpace G] [CompactSpace G] [ContinuousSMul G V] in
/-- **The dimension of the fixed point sets of a linear disk**: `dim D(V)^K ≤ dim V^K`. -/
theorem hasCoveringDimLE_fixedPoints_closedBall (K : Subgroup G) :
    HasCoveringDimLE (MulAction.fixedPoints K (closedBallSubMulAction hV 1))
      (finrank ℝ (repFixed V K)) := by
  have h : IsEmbedding fun v : MulAction.fixedPoints K (closedBallSubMulAction hV 1) ↦
      (⟨v, fun k ↦ congrArg Subtype.val (v.2 k)⟩ : MulAction.fixedPoints K V) := by
    refine (IsEmbedding.of_comp_iff IsEmbedding.subtypeVal).1 ?_
    have h1 : IsEmbedding (((↑) : closedBallSubMulAction hV 1 → V) ∘
        ((↑) : MulAction.fixedPoints K (closedBallSubMulAction hV 1) → _)) :=
      IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
    exact h1
  exact h.hasCoveringDimLE (hasCoveringDimLE_fixedPoints_representation _)

include hG

/-- Outside a closed invariant subspace which contains the unit sphere the action on the unit ball
is locally smooth. -/
theorem isLocallySmooth_compl_closedBall {A : SubMulAction G (closedBallSubMulAction hV 1)}
    (hA : IsClosed (A : Set (closedBallSubMulAction hV 1)))
    (hS : ∀ x : closedBallSubMulAction hV 1, ‖(x : V)‖ = 1 → x ∈ A) :
    IsLocallySmooth G (complSubMulAction A) := by
  have := hG.isTopologicalGroup
  let U : SubMulAction G V := ⟨{v | ∃ h : v ∈ closedBallSubMulAction hV 1,
      (⟨v, h⟩ : closedBallSubMulAction hV 1) ∉ A}, fun g v ⟨h, hv⟩ ↦
    ⟨(closedBallSubMulAction hV 1).smul_mem g h, (complSubMulAction A).smul_mem g hv⟩⟩
  have hU : IsOpen (U : Set V) := by
    obtain ⟨O, hO, hOA⟩ := isOpen_induced_iff.1 hA.isOpen_compl
    have h : (U : Set V) = O ∩ ball 0 1 := by
      ext v
      constructor
      · rintro ⟨h, hv⟩
        refine ⟨hOA.ge hv, mem_ball_zero_iff.2 (lt_of_le_of_ne (mem_closedBall_zero_iff.1 h) ?_)⟩
        exact fun h1 ↦ hv (hS _ h1)
      · rintro ⟨h1, h2⟩
        exact ⟨ball_subset_closedBall h2, hOA.le h1⟩
    rw [h]
    exact hO.inter isOpen_ball
  let e : complSubMulAction A ≃ₜ U :=
    { toFun := fun x ↦ ⟨x.1.1, x.1.2, x.2⟩
      invFun := fun x ↦ ⟨⟨x.1, x.2.1⟩, x.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact (isLocallySmooth_congr e fun _ _ ↦ rfl).2 ((isLocallySmooth_representation V hG).subtype U
    hU)

/-- **Extension of equivariant maps on `D(V)`.** Let `V` be an orthogonal representation of the
compact Lie group `G` and `A` a closed invariant subspace of the unit ball `D(V)` which contains the
unit sphere and is a `G`-ENR. For the isotropy groups `K` of the points outside `A` let `Y^K` be
nonempty and `πᵢ(Y^K) = 0` for `i < dim V^K - dim WK`. Then each equivariant map `A → Y` extends to
`D(V)`. -/
theorem exists_extension_closedBall (A : SubMulAction G (closedBallSubMulAction hV 1))
    (hA : IsClosed (A : Set (closedBallSubMulAction hV 1))) (hAG : IsGENR G A)
    (hS : ∀ x : closedBallSubMulAction hV 1, ‖(x : V)‖ = 1 → x ∈ A)
    (hY : ∀ x ∉ A, IsConnBelow (finrank ℝ (repFixed V (stabilizer G x)) - weylDim (stabilizer G x))
      (MulAction.fixedPoints (stabilizer G x) Y)) (f : C(A, Y))
    (hf : ∀ (g : G) a, f (g • a) = g • f a) :
    ∃ F : C(closedBallSubMulAction hV 1, Y), (∀ (g : G) x, F (g • x) = g • F x) ∧
      ∀ a : A, F a = f a := by
  have := hG.isTopologicalGroup
  have : CompactSpace (closedBallSubMulAction hV 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall (0 : V) 1)
  exact (isGENR_closedBall hV).exists_extension_of_weylDim hG A hA hAG
    (isLocallySmooth_compl_closedBall hG hV hA hS) (fun K ↦ finrank ℝ (repFixed V K))
    (fun x _ ↦ hasCoveringDimLE_fixedPoints_sdiff
      (hasCoveringDimLE_fixedPoints_closedBall hV _) _) hY f hf

end Ball

end TopComb
