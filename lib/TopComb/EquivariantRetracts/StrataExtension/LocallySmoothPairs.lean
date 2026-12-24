module

public import TopComb.EquivariantRetracts.StrataExtension.Homotopy
public import TopComb.EquivariantRetracts.StrataExtension.StratumDimension

/-!
# Extension over strata with infinite Weyl groups

Let `G` be a compact Lie group, `(M, A)` a pair of compact `G`-ENRs such that the action on `M ∖ A`
is locally smooth, and `N(K)` a bound for the dimension of `M^K ∖ A`. For an isotropy group `K` of a
point of `M ∖ A` with `WK = NK/K` one has `dim (M_(K) ∖ A)/G ≤ N(K) - dim WK`. Therefore the
conditions of `TopComb.IsGENR.exists_extension_of_isConnBelow` follow from conditions on the
connectivity of `Y^K` in terms of `N(K)` and `dim WK`.

* `TopComb.weylDim K`: the dimension of `NK/K`.
* `TopComb.hasCoveringDimLE_stratum`: `dim (M_(K) ∖ A)/G ≤ N(K) - dim WK`.
* `TopComb.IsGENR.exists_extension_of_weylDim`: equivariant maps `A → Y` extend to `M` if `Y^K` is
  nonempty with `πᵢ(Y^K) = 0` for `i < N(K) - dim WK`.
* `TopComb.IsGENR.exists_homotopy_extension_of_weylDim`: the same for homotopies, with
  `i < N(K) - dim WK + 1`.
* `TopComb.IsGENR.exists_homotopy_extension_of_infinite`: homotopies extend over strata with
  infinite `WK` if `πᵢ(Y^K) = 0` for `i < N(K)` (compare T. tom Dieck, *Transformation Groups*,
  Section II.4, for `G`-complexes).
-/

@[expose] public section

open Set Topology TopologicalSpace MulAction

namespace TopComb

local notation "I" => unitInterval

/-! ### Homotopies on a closed subspace -/

section Closed

universe u v

variable {G : Type u} [Group G] [TopologicalSpace G] [CompactSpace G] {M : Type v}
  [TopologicalSpace M] [MulAction G M] [CompactSpace M]
  {Y : Type*} [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]

/-- **Extension of homotopies to a closed subspace.** Let `A ⊆ B` be closed invariant subspaces of
the compact `G`-ENR `M` which are `G`-ENRs. With the condition of
`TopComb.IsGENR.exists_homotopy_extension_of_isConnBelow` for the isotropy groups of the points of
`B ∖ A` only, an equivariant homotopy on `A` between the restrictions of two equivariant maps
`f₀, f₁ : B → Y` extends to an equivariant homotopy from `f₀` to `f₁`. -/
theorem IsGENR.exists_homotopy_extension_of_isConnBelow_of_isClosed
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hM : IsGENR G M) {A B : SubMulAction G M}
    (hAB : A ≤ B) (hA : IsClosed (A : Set M)) (hB : IsClosed (B : Set M)) (hAG : IsGENR G A)
    (hBG : IsGENR G B)
    (hY : ∀ x ∈ B, x ∉ A → ∃ n : ℕ, HasCoveringDimLE (Quotient.mk (orbitRel G M) ''
      ((B : Set M) ∩ (TopComb.pointsOfType G (stabilizer G x) \ A)) :
        Set (orbitRel.Quotient G M)) n ∧
      IsConnBelow (n + 1) (MulAction.fixedPoints (stabilizer G x) Y)) (f₀ f₁ : C(B, Y))
    (hf₀ : ∀ (g : G) x, f₀ (g • x) = g • f₀ x) (hf₁ : ∀ (g : G) x, f₁ (g • x) = g • f₁ x)
    (h : C(A × I, Y)) (hh : ∀ (g : G) (a : A) t, h (g • a, t) = g • h (a, t))
    (h0 : ∀ a : A, h (a, 0) = f₀ ⟨a, hAB a.2⟩) (h1 : ∀ a : A, h (a, 1) = f₁ ⟨a, hAB a.2⟩) :
    ∃ H : C(B × I, Y), (∀ (g : G) x t, H (g • x, t) = g • H (x, t)) ∧ (∀ x, H (x, 0) = f₀ x) ∧
      (∀ x, H (x, 1) = f₁ x) ∧ ∀ (a : A) t, H (⟨a, hAB a.2⟩, t) = h (a, t) := by
  have := hG.isTopologicalGroup
  have := hM.continuousSMul
  have := hM.isENR.metrizableSpace
  have : CompactSpace B := isCompact_iff_compactSpace.1 hB.isCompact
  let A' : SubMulAction G B := ⟨{x | (x : M) ∈ A}, fun g x hx ↦ A.smul_mem g hx⟩
  let e : A ≃ₜ A' :=
    { toFun := fun x ↦ ⟨⟨x, hAB x.2⟩, x.2⟩
      invFun := fun x ↦ ⟨x.1.1, x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hA'G : IsGENR G A' := hAG.of_homeomorph e fun _ _ ↦ rfl
  obtain ⟨H, hH, hH0, hH1, hHh⟩ := hBG.exists_homotopy_extension_of_isConnBelow (Y := Y) hG A'
    (hA.preimage continuous_subtype_val) hA'G (fun x hx ↦ by
      obtain ⟨n, hn, hYn⟩ := hY x x.2 hx
      rw [SubMulAction.stabilizer_of_subMul]
      exact ⟨n, hasCoveringDimLE_image_orbit_subtype B hn fun y hy ↦ ⟨y.2,
        (congrArg OrbitType.mk (SubMulAction.stabilizer_of_subMul y)).symm.trans hy.1, hy.2⟩,
        hYn⟩) f₀ f₁ hf₀ hf₁
    ⟨fun p ↦ h (e.symm p.1, p.2), by fun_prop⟩ (fun g a t ↦ hh g (e.symm a) t)
    (fun a ↦ h0 (e.symm a)) fun a ↦ h1 (e.symm a)
  exact ⟨H, hH, hH0, hH1, fun a t ↦ hHh (e a) t⟩

end Closed

/-! ### The dimension of the strata -/

/-- A `G`-ENR is second countable. -/
theorem IsGENR.secondCountableTopology {G M : Type*} [Group G] [TopologicalSpace G]
    [TopologicalSpace M] [MulAction G M] (hM : IsGENR G M) : SecondCountableTopology M := by
  have := hM.isENR.metrizableSpace
  have := hM.isENR.separableSpace
  let _ := metrizableSpaceMetric M
  exact UniformSpace.secondCountable_of_separable M

section Dimension

variable {G M : Type*} [Group G] [TopologicalSpace G]

/-- The dimension of `WK = NK/K` as a natural number. -/
noncomputable def weylDim (K : Subgroup G) : ℕ :=
  ((coveringDim (NormalizerQuotient K)).unbotD 0).toNat

theorem coveringDim_normalizerQuotient_eq [CompactSpace G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {K : Subgroup G} (hK : IsClosed (K : Set G)) :
    coveringDim (NormalizerQuotient K) = weylDim K := by
  obtain ⟨d, hd, -⟩ := exists_coveringDim_normalizerQuotient hG hK
  rw [weylDim, hd]
  rfl

theorem weylDim_pos [CompactSpace G] (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    {K : Subgroup G} (hK : IsClosed (K : Set G)) (hW : Infinite (NormalizerQuotient K)) :
    0 < weylDim K := by
  obtain ⟨d, hd, -, h⟩ := exists_coveringDim_normalizerQuotient hG hK
  rw [weylDim, hd]
  exact h hW

variable [TopologicalSpace M] [MulAction G M]

omit [TopologicalSpace G] [TopologicalSpace M] in
/-- The complement of an invariant subspace, as an invariant subspace. -/
def complSubMulAction (A : SubMulAction G M) : SubMulAction G M where
  carrier := (A : Set M)ᶜ
  smul_mem' g x hx h := hx (by simpa using A.smul_mem g⁻¹ h)

/-- The dimension of a set of orbits of an invariant subspace `B` does not change if one considers
them as orbits in the whole space. -/
theorem hasCoveringDimLE_image_orbit_of_subtype [CompactSpace G] [IsTopologicalGroup G]
    [ContinuousSMul G M] [MetrizableSpace M] (B : SubMulAction G M) {S : Set B} {n : ℕ}
    (hS : HasCoveringDimLE (Quotient.mk (orbitRel G B) '' S : Set (orbitRel.Quotient G B)) n) :
    HasCoveringDimLE (Quotient.mk (orbitRel G M) '' (Subtype.val '' S) :
      Set (orbitRel.Quotient G M)) n := by
  have he := isEmbedding_orbitSpaceMap_subtype B
  have : MetrizableSpace B := IsEmbedding.subtypeVal.metrizableSpace
  have := metrizableSpace_orbitRel_quotient_of_metrizableSpace (G := G) (X := B)
  have h : (Quotient.mk (orbitRel G M) '' (Subtype.val '' S) : Set (orbitRel.Quotient G M)) =
      orbitSpaceMap ((↑) : B → M) (fun g s => SubMulAction.val_smul g s) ''
        (Quotient.mk (orbitRel G B) '' S) := by
    rw [image_image, image_image]
    rfl
  rw [h]
  exact (he.homeomorphImage _).symm.isEmbedding.hasCoveringDimLE hS

/-- **The dimension of the strata outside `A`.** Let `G` be a compact Lie group and `A` a closed
invariant subspace of `M` such that the action on `M ∖ A` is locally smooth. If `M^K ∖ A` has
dimension at most `N`, then `(M_(K) ∖ A)/G` has dimension at most `N - dim WK`, and `dim WK ≤ N` if
`M_(K) ∖ A` is not empty. -/
theorem hasCoveringDimLE_stratum [CompactSpace G] [ContinuousSMul G M] [MetrizableSpace M]
    [SecondCountableTopology M] (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    {A : SubMulAction G M} (hs : IsLocallySmooth G (complSubMulAction A)) {K : Subgroup G}
    (hK : IsClosed (K : Set G)) {N : ℕ}
    (hN : HasCoveringDimLE (MulAction.fixedPoints K M \ A : Set M) N) :
    HasCoveringDimLE (Quotient.mk (orbitRel G M) '' (TopComb.pointsOfType G K \ A) :
      Set (orbitRel.Quotient G M)) (N - weylDim K) ∧
      ((TopComb.pointsOfType G K \ A : Set M).Nonempty → weylDim K ≤ N) := by
  have := hG.isTopologicalGroup
  have : SecondCountableTopology (complSubMulAction A) :=
    IsEmbedding.subtypeVal.secondCountableTopology
  have h1 := hs.coveringDim_quotientPointsOfType_add_weyl_le hG hK
  have h2 : IsEmbedding fun x : MulAction.fixedPoints K (complSubMulAction A) ↦
      (⟨x, fun k ↦ congrArg Subtype.val (x.2 k), x.1.2⟩ :
        (MulAction.fixedPoints K M \ A : Set M)) := by
    refine (IsEmbedding.of_comp_iff IsEmbedding.subtypeVal).1 ?_
    have h := (IsEmbedding.subtypeVal (p := (· ∈ (complSubMulAction A)))).comp
      (IsEmbedding.subtypeVal (p := (· ∈ MulAction.fixedPoints K (complSubMulAction A))))
    exact h
  have h3 := h1.trans (coveringDim_le_iff.2 (h2.hasCoveringDimLE hN))
  rw [coveringDim_normalizerQuotient_eq hG hK] at h3
  have h4 : (Subtype.val '' (TopComb.pointsOfType G K : Set (complSubMulAction A)) : Set M) =
      TopComb.pointsOfType G K \ A := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨(congrArg OrbitType.mk (SubMulAction.stabilizer_of_subMul y)).symm.trans hy, y.2⟩
    · intro hx
      let y : complSubMulAction A := ⟨x, hx.2⟩
      exact ⟨y, (congrArg OrbitType.mk (SubMulAction.stabilizer_of_subMul y)).trans hx.1, rfl⟩
  have h5 : HasCoveringDimLE (Quotient.mk (orbitRel G M) '' (TopComb.pointsOfType G K \ A) :
      Set (orbitRel.Quotient G M)) (N - weylDim K) := by
    rw [← h4]
    exact hasCoveringDimLE_image_orbit_of_subtype (complSubMulAction A)
      (coveringDim_le_iff.1 (le_natCast_sub_of_add_le h3))
  refine ⟨h5, fun ⟨x, hx⟩ ↦ ?_⟩
  have : Nonempty (quotientPointsOfType G K : Set (orbitRel.Quotient G (complSubMulAction A))) := by
    obtain ⟨y, hy, -⟩ := h4.ge hx
    exact ⟨⟨_, y, hy, rfl⟩⟩
  exact_mod_cast natCast_le_of_add_le (coveringDim_nonneg_of_nonempty _) h3

end Dimension

/-! ### Extension theorems -/

section Extension

universe u v

variable {G : Type u} [Group G] [TopologicalSpace G] [CompactSpace G] {M : Type v}
  [TopologicalSpace M] [MulAction G M] [CompactSpace M]
  {Y : Type*} [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]

/-- **Extension of equivariant maps and Weyl groups.** Let `G` be a compact Lie group and `(M, A)` a
pair of compact `G`-ENRs such that the action on `M ∖ A` is locally smooth. For the isotropy groups
`K` of the points of `M ∖ A` let `dim (M^K ∖ A) ≤ N(K)`, let `Y^K` be nonempty and let
`πᵢ(Y^K) = 0` for `i < N(K) - dim WK`. Then each equivariant map `A → Y` extends to `M`. -/
theorem IsGENR.exists_extension_of_weylDim (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hM : IsGENR G M) (A : SubMulAction G M) (hA : IsClosed (A : Set M)) (hAG : IsGENR G A)
    (hs : IsLocallySmooth G (complSubMulAction A)) (N : Subgroup G → ℕ)
    (hN : ∀ x ∉ A, HasCoveringDimLE (MulAction.fixedPoints (stabilizer G x) M \ A : Set M)
      (N (stabilizer G x)))
    (hY : ∀ x ∉ A, IsConnBelow (N (stabilizer G x) - weylDim (stabilizer G x))
      (MulAction.fixedPoints (stabilizer G x) Y)) (f : C(A, Y))
    (hf : ∀ (g : G) a, f (g • a) = g • f a) :
    ∃ F : C(M, Y), (∀ (g : G) x, F (g • x) = g • F x) ∧ ∀ a : A, F a = f a := by
  have := hM.continuousSMul
  have := hM.isENR.metrizableSpace
  have := hM.secondCountableTopology
  exact hM.exists_extension_of_isConnBelow hG A hA hAG (fun x hx ↦ ⟨_, (hasCoveringDimLE_stratum hG
    hs (isClosed_stabilizer_of_continuousSMul x) (hN x hx)).1, hY x hx⟩) f hf

/-- **Extension of equivariant homotopies and Weyl groups.** Let `G` be a compact Lie group and
`(M, A)` a pair of compact `G`-ENRs such that the action on `M ∖ A` is locally smooth. For the
isotropy groups `K` of the points of `M ∖ A` let `dim (M^K ∖ A) ≤ N(K)`, let `Y^K` be nonempty and
let `πᵢ(Y^K) = 0` for `i < N(K) - dim WK + 1`. Then each equivariant homotopy on `A` between the
restrictions of two equivariant maps `M → Y` extends to an equivariant homotopy between the maps. -/
theorem IsGENR.exists_homotopy_extension_of_weylDim
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hM : IsGENR G M) (A : SubMulAction G M)
    (hA : IsClosed (A : Set M)) (hAG : IsGENR G A) (hs : IsLocallySmooth G (complSubMulAction A))
    (N : Subgroup G → ℕ)
    (hN : ∀ x ∉ A, HasCoveringDimLE (MulAction.fixedPoints (stabilizer G x) M \ A : Set M)
      (N (stabilizer G x)))
    (hY : ∀ x ∉ A, IsConnBelow (N (stabilizer G x) - weylDim (stabilizer G x) + 1)
      (MulAction.fixedPoints (stabilizer G x) Y)) (f₀ f₁ : C(M, Y))
    (hf₀ : ∀ (g : G) x, f₀ (g • x) = g • f₀ x) (hf₁ : ∀ (g : G) x, f₁ (g • x) = g • f₁ x)
    (h : C(A × I, Y)) (hh : ∀ (g : G) (a : A) t, h (g • a, t) = g • h (a, t))
    (h0 : ∀ a, h (a, 0) = f₀ a) (h1 : ∀ a, h (a, 1) = f₁ a) :
    ∃ H : C(M × I, Y), (∀ (g : G) x t, H (g • x, t) = g • H (x, t)) ∧ (∀ x, H (x, 0) = f₀ x) ∧
      (∀ x, H (x, 1) = f₁ x) ∧ ∀ (a : A) t, H (a, t) = h (a, t) := by
  have := hM.continuousSMul
  have := hM.isENR.metrizableSpace
  have := hM.secondCountableTopology
  exact hM.exists_homotopy_extension_of_isConnBelow hG A hA hAG (fun x hx ↦ ⟨_,
    (hasCoveringDimLE_stratum hG hs (isClosed_stabilizer_of_continuousSMul x) (hN x hx)).1,
    hY x hx⟩) f₀ f₁ hf₀ hf₁ h hh h0 h1

/-- **No obstruction at strata with infinite Weyl group.** Let `G` be a compact Lie group, `M` a
compact `G`-ENR and `A₀ ⊆ A ⊆ B` closed invariant subspaces, such that `A` and `B` are `G`-ENRs and
the action on `M ∖ A₀` is locally smooth. For the isotropy groups `K` of the points of `B ∖ A` let
`WK` be infinite, `dim (M^K ∖ A₀) ≤ N(K)`, `Y^K` nonempty and `πᵢ(Y^K) = 0` for `i < N(K)`. Then
each equivariant homotopy on `A` between the restrictions of two equivariant maps `f₀, f₁ : B → Y`
extends to an equivariant homotopy from `f₀` to `f₁`.

For example, `B` can consist of `A` and the points of one more orbit type, as in
`TopComb.IsGENR.orbitType_induction`. -/
theorem IsGENR.exists_homotopy_extension_of_infinite
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hM : IsGENR G M)
    {A₀ A B : SubMulAction G M} (hA₀ : A₀ ≤ A) (hAB : A ≤ B) (hA : IsClosed (A : Set M))
    (hB : IsClosed (B : Set M)) (hAG : IsGENR G A) (hBG : IsGENR G B)
    (hs : IsLocallySmooth G (complSubMulAction A₀)) (N : Subgroup G → ℕ)
    (hN : ∀ x ∈ B, x ∉ A → HasCoveringDimLE
      (MulAction.fixedPoints (stabilizer G x) M \ A₀ : Set M) (N (stabilizer G x)))
    (hW : ∀ x ∈ B, x ∉ A → Infinite (NormalizerQuotient (stabilizer G x)))
    (hY : ∀ x ∈ B, x ∉ A → IsConnBelow (N (stabilizer G x))
      (MulAction.fixedPoints (stabilizer G x) Y)) (f₀ f₁ : C(B, Y))
    (hf₀ : ∀ (g : G) x, f₀ (g • x) = g • f₀ x) (hf₁ : ∀ (g : G) x, f₁ (g • x) = g • f₁ x)
    (h : C(A × I, Y)) (hh : ∀ (g : G) (a : A) t, h (g • a, t) = g • h (a, t))
    (h0 : ∀ a : A, h (a, 0) = f₀ ⟨a, hAB a.2⟩) (h1 : ∀ a : A, h (a, 1) = f₁ ⟨a, hAB a.2⟩) :
    ∃ H : C(B × I, Y), (∀ (g : G) x t, H (g • x, t) = g • H (x, t)) ∧ (∀ x, H (x, 0) = f₀ x) ∧
      (∀ x, H (x, 1) = f₁ x) ∧ ∀ (a : A) t, H (⟨a, hAB a.2⟩, t) = h (a, t) := by
  have := hM.continuousSMul
  have := hM.isENR.metrizableSpace
  have := hM.secondCountableTopology
  have := hG.isTopologicalGroup
  have := metrizableSpace_orbitRel_quotient_of_metrizableSpace (G := G) (X := M)
  refine hM.exists_homotopy_extension_of_isConnBelow_of_isClosed hG hAB hA hB hAG hBG
    (fun x hxB hxA ↦ ?_) f₀ f₁ hf₀ hf₁ h hh h0 h1
  have hK := isClosed_stabilizer_of_continuousSMul (G := G) x
  obtain ⟨h2, h3⟩ := hasCoveringDimLE_stratum hG hs hK (hN x hxB hxA)
  have h4 := h3 ⟨x, rfl, fun h ↦ hxA (hA₀ h)⟩
  have h5 := weylDim_pos hG hK (hW x hxB hxA)
  have hsub : Quotient.mk (orbitRel G M) ''
        ((B : Set M) ∩ (TopComb.pointsOfType G (stabilizer G x) \ A)) ⊆
      Quotient.mk (orbitRel G M) '' (TopComb.pointsOfType G (stabilizer G x) \ A₀) :=
    image_mono fun y hy ↦ ⟨hy.2.1, fun h ↦ hy.2.2 (hA₀ h)⟩
  exact ⟨_, (IsEmbedding.inclusion hsub).hasCoveringDimLE h2, (hY x hxB hxA).mono (by omega)⟩

end Extension

end TopComb
