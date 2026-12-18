module

public import TopComb.TransformationGroups.LocallySmoothRestrict
public import TopComb.TransformationGroups.OrthogonalOrbitTypes
public import TopComb.TransformationGroups.OneOrbitType

/-!
# Fixed sets of locally smooth actions

Lemma IV.5.1 of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press,
1972): for a locally smooth action of a compact Lie group `G` on `X` and a closed subgroup `K`,
the normalizer `N(K)` acts locally smoothly on the fixed set `X^K`.

* `normalFixedSubMulAction X K`: for a normal subgroup `K`, the fixed set `X^K` as a `G`-invariant
  set;
* `isLocallySmooth_normalFixedSubMulAction`: for a normal subgroup `K` of a compact group, the
  action of `G` on `X^K` is locally smooth. For a linear slice `S ≅ ℝᵐ` at `x ∈ X^K`, the set
  `S ∩ X^K` is a slice at `x` in `X^K`, and it corresponds to the subspace of `ℝᵐ` fixed by `K`,
  which is invariant under `G_x`;
* `isLocallySmooth_fixedSubMulAction`: Lemma IV.5.1, from the normal case applied to
  `K ⊴ N(K)` and Proposition IV.1.1 for `N(K)`.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction Function Pointwise

namespace TopComb

/-! ### The fixed set of a normal subgroup -/

section NormalFixed

variable {G : Type*} (X : Type*) [Group G] [MulAction G X] (K : Subgroup G) [K.Normal]

/-- **The fixed set of a normal subgroup.** For a normal subgroup `K` of `G`, the fixed set
`X^K = {x | k x = x for all k ∈ K}`, a `G`-invariant set. -/
def normalFixedSubMulAction : SubMulAction G X where
  carrier := {x | ∀ k ∈ K, k • x = x}
  smul_mem' g x hx k hk := by
    have hk' : g⁻¹ * k * g⁻¹⁻¹ ∈ K := ‹K.Normal›.conj_mem k hk g⁻¹
    rw [inv_inv] at hk'
    change k • g • x = g • x
    calc k • g • x = g • ((g⁻¹ * k * g) • x) := by
          rw [smul_smul, smul_smul]
          congr 1
          group
      _ = g • x := by rw [hx _ hk']

variable {X K}

theorem mem_normalFixedSubMulAction {x : X} :
    x ∈ normalFixedSubMulAction X K ↔ ∀ k ∈ K, k • x = x :=
  Iff.rfl

end NormalFixed

/-! ### Locally smooth actions on fixed sets -/

section Normal

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] [T1Space X]

/-- **Fixed sets of normal subgroups** (Bredon, *Introduction to Compact Transformation Groups*,
proof of Lemma IV.5.1 (p. 190)). If `X` is a locally smooth `G`-space for a compact group `G`
and `K` is a normal subgroup of `G`, then the action of `G` on the fixed set `X^K` is locally
smooth. -/
theorem isLocallySmooth_normalFixedSubMulAction (hX : IsLocallySmooth G X) (K : Subgroup G)
    [K.Normal] : IsLocallySmooth G (normalFixedSubMulAction X K) := by
  intro y
  obtain ⟨S, hS1, m, ρ, e, hρ, he⟩ := hX y
  have hKx : ∀ k ∈ K, k ∈ stabilizer G (y : X) := fun k hk => y.2 k hk
  let V : Submodule ℝ (EuclideanSpace ℝ (Fin m)) :=
    ⨅ (k : stabilizer G (y : X)) (_ : (k : G) ∈ K),
      LinearMap.ker ((orthogonalOp ρ k : _ →L[ℝ] _).toLinearMap - LinearMap.id)
  have hV : ∀ w, w ∈ V ↔ ∀ k : stabilizer G (y : X), (k : G) ∈ K → orthogonalOp ρ k w = w :=
    fun w => by simp [V, sub_eq_zero]
  let _ := orthogonalMulAction ρ
  have hVinv : ∀ (h : stabilizer G (y : X)), ∀ w ∈ V, h • w ∈ V := by
    intro h w hw
    rw [hV] at hw ⊢
    intro k hk
    rw [orthogonalMulAction_smul]
    have hk' : ((h⁻¹ * k * h : stabilizer G (y : X)) : G) ∈ K := by
      have := ‹K.Normal›.conj_mem k hk (h : G)⁻¹
      rwa [inv_inv] at this
    rw [← orthogonalOp_mul_apply, show k * h = h * (h⁻¹ * k * h) by group,
      orthogonalOp_mul_apply, hw _ hk']
  have hlin := isLinearIsometricAction_orthogonalMulAction ρ
  have hadd := orthogonalMulAction_smul_add ρ
  let ρV := subspaceRep hlin hadd V hVinv
  have hρV : Continuous ρV := by
    have := continuousSMul_orthogonalMulAction ρ hρ
    exact continuous_subspaceRep hlin hadd V hVinv
  let Y := normalFixedSubMulAction X K
  have hmem : ∀ s : S, (s : X) ∈ Y ↔ e s ∈ V := by
    intro s
    rw [hV]
    constructor
    · intro hs k hk
      apply e.symm.injective
      apply Subtype.ext
      rw [he, e.symm_apply_apply]
      exact hs k hk
    · intro hs k hk
      have := he ⟨k, hKx k hk⟩ (e s)
      rw [hs _ hk, e.symm_apply_apply] at this
      exact this.symm
  let β : V → Y := fun w =>
    ⟨(e.symm w : X), (hmem _).2 (by rw [e.apply_symm_apply]; exact w.2)⟩
  have hβ : IsEmbedding β := (IsEmbedding.subtypeVal.of_comp_iff).1
    ((IsEmbedding.subtypeVal.comp e.symm.isEmbedding).comp IsEmbedding.subtypeVal)
  have hrange : range β = (Subtype.val ⁻¹' S : Set Y) := by
    ext z
    constructor
    · rintro ⟨w, rfl⟩
      exact (e.symm w).2
    · intro hz
      refine ⟨⟨e ⟨z, hz⟩, (hmem ⟨z, hz⟩).1 z.2⟩, ?_⟩
      apply Subtype.ext
      change (e.symm (e ⟨z, hz⟩) : X) = z
      rw [e.symm_apply_apply]
  have hstab : stabilizer G y = stabilizer G (y : X) := SubMulAction.stabilizer_of_subMul y
  set R := (stdOrthonormalBasis ℝ V).repr
  let f : (Subtype.val ⁻¹' S : Set Y) ≃ₜ EuclideanSpace ℝ (Fin (Module.finrank ℝ V)) :=
    (hβ.toHomeomorph.trans (Homeomorph.setCongr hrange)).symm.trans R.toHomeomorph
  have hf : ∀ w : V, (((f.symm (R w)) : Y) : X) = (e.symm w : X) := fun w => by
    change ((e.symm (R.symm (R w)) : S) : X) = _
    rw [LinearIsometryEquiv.symm_apply_apply]
  refine ⟨_, hS1.preimage_subMulAction Y, Module.finrank ℝ V,
    ρV.comp (MulEquiv.subgroupCongr hstab).toMonoidHom, f,
    hρV.comp ((continuous_subtype_val).subtype_mk _), fun h v => ?_⟩
  obtain ⟨w, rfl⟩ := R.surjective v
  apply Subtype.ext
  rw [SubMulAction.val_smul, hf]
  change ((f.symm (orthogonalOp ρV ⟨(h : G), hstab ▸ h.2⟩ (R w)) : Y) : X) = _
  rw [orthogonalOp_subspaceRep, subspaceRepIsometry_apply, hf]
  simp only [orthogonalMulAction_smul,
    show (stdOrthonormalBasis ℝ V).repr.symm (R w) = w from R.symm_apply_apply w]
  exact he _ _

end Normal

/-! ### Lemma IV.5.1 -/

section Lemma

variable {G X : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [TopologicalSpace X]
  [MulAction G X] [ContinuousSMul G X] [T1Space X]

/-- **Lemma IV.5.1** (Bredon, *Introduction to Compact Transformation Groups*, p. 190). Let `X`
be a locally smooth `G`-space, `G` a compact Lie group, and let `K ⊆ G` be a closed subgroup.
Then the normalizer `N(K)` acts locally smoothly on the fixed set `X^K`. -/
theorem isLocallySmooth_fixedSubMulAction (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hX : IsLocallySmooth G X) (K : Subgroup G) (hK : IsClosed (K : Set G)) :
    IsLocallySmooth (Subgroup.normalizer (K : Set G)) (fixedSubMulAction K X) := by
  have := hG.isTopologicalGroup
  have hNc := Subgroup.isClosed_normalizer hK
  have : CompactSpace (Subgroup.normalizer (K : Set G)) :=
    isCompact_iff_compactSpace.mp hNc.isCompact
  have hN := hX.subgroup hG _ hNc
  have hY := isLocallySmooth_normalFixedSubMulAction hN
    (K.subgroupOf (Subgroup.normalizer (K : Set G)))
  have hYK : normalFixedSubMulAction X (K.subgroupOf (Subgroup.normalizer (K : Set G))) =
      fixedSubMulAction K X := by
    ext x
    rw [mem_normalFixedSubMulAction, mem_fixedSubMulAction]
    constructor
    · intro hx h hh
      exact hx ⟨h, Subgroup.le_normalizer hh⟩ hh
    · intro hx k hk
      exact hx k hk
  rw [← hYK]
  exact hY

end Lemma

end TopComb
