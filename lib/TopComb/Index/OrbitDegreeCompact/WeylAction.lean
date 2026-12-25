module

public import TopComb.Index.OrbitDegreeCompact.CoefficientTransfer
public import TopComb.Index.OrbitDegree.LocallyLinear
public import TopComb.TransformationGroups.LocallySmoothFixed
public import TopComb.TransformationGroups.SubgroupSpaceLimits.WeylComponents

/-!
# The action of a finite Weyl group on a fixed set

Let a compact Lie group `G` act on `M` and by linear isometries on `V`, and let `H` be a closed
subgroup for which `W(H) = N(H)/H` is finite. The finite group `W(H)` acts on `M^H` and on `V^H`. If
the action of `G` on `M` is locally smooth, that of `W(H)` on `M^H` is locally linear, and the
restriction of a `G`-equivariant map to the `H`-fixed points is equivariant for `W(H)`. The degree
data of the groups between `H` and `N(H)` correspond to those of the subgroups of `W(H)`.

* `TopComb.OrbitDegreeCompact.linearTubeOfEmbedding`: a linear chart from an open embedding;
* `TopComb.OrbitDegreeCompact.isLocallyLinear_of_surjective`: locally smooth actions which factor
  through a finite group;
* `TopComb.OrbitDegreeCompact.isLocallyLinear_weyl`: the action of `W(H)` on `M^H`;
* `TopComb.OrbitDegreeCompact.weylIsometry`: the action of `W(H)` on `V^H`;
* `TopComb.OrbitDegreeCompact.weylRow`: the degree data for the action of `W(H)`.
-/

@[expose] public section

noncomputable section

open Set Topology Metric Module TauCeti MulAction
open scoped Pointwise

namespace TopComb.OrbitDegreeCompact

open OrbitDegree

/-! ### Linear charts from open embeddings -/

section Embedding

variable {Γ X T : Type*} [Group Γ] [TopologicalSpace X] [MulAction Γ X] [NormedAddCommGroup T]
  [InnerProductSpace ℝ T] {L : Subgroup Γ} {a : X}

/-- An open embedding of a Euclidean space in whose coordinates the elements of `L` act by linear
isometries is a linear chart for `L`. -/
def linearTubeOfEmbedding (e : C(T, X)) (he : IsOpenEmbedding e) (h0 : e 0 = a)
    (hr : ∀ γ : L, ∃ u : T ≃ₗᵢ[ℝ] T, ∀ t, e (u t) = (γ : Γ) • e t) : LinearTube X T L a where
  rep :=
    { toFun := fun γ => (hr γ).choose
      map_one' := by
        ext t
        apply he.injective
        rw [(hr 1).choose_spec]
        exact one_smul _ _
      map_mul' := fun γ γ' => by
        ext t
        apply he.injective
        rw [(hr (γ * γ')).choose_spec]
        change _ = e ((hr γ).choose ((hr γ').choose t))
        rw [(hr γ).choose_spec, (hr γ').choose_spec, smul_smul]
        rfl }
  e := e
  isOpenEmbedding := he
  apply_zero := h0
  apply_smul γ := (hr γ).choose_spec

end Embedding

/-- **Locally smooth actions which factor through a finite group.** Let the group `N` act
locally smoothly on `X` through a homomorphism onto a finite group `Γ` with closed kernel. The
action of `Γ` on `X` is locally linear. -/
theorem isLocallyLinear_of_surjective {N Γ X : Type*} [Group N] [TopologicalSpace N]
    [IsTopologicalGroup N] [Group Γ] [Finite Γ] [TopologicalSpace X]
    [MulAction N X] [ContinuousSMul N X] [MulAction Γ X] (hX : IsLocallySmooth N X) (q : N →* Γ)
    (hq : Function.Surjective q) (hk : IsClosed (q.ker : Set N))
    (hs : ∀ (n : N) (x : X), q n • x = n • x) : IsLocallyLinear Γ X := by
  intro a
  obtain ⟨S, hS⟩ := hX a
  obtain ⟨m, ρ, e, -, he, h0⟩ := hS.exists_zero
  have hker : ∀ n ∈ q.ker, ∀ x : X, n • x = x := fun n hn x => by
    rw [← hs, MonoidHom.mem_ker.mp hn, one_smul]
  have : q.ker.FiniteIndex := by
    have := Finite.of_injective _ (QuotientGroup.kerLift_injective q)
    exact Subgroup.finiteIndex_of_finite_quotient
  have hSo : IsOpen S := by
    have h₁ := hS.isSlice.isOpen_smul (Subgroup.isOpen_of_isClosed_of_finiteIndex _ hk)
    convert h₁ using 1
    ext x
    constructor
    · exact fun hx => ⟨1, q.ker.one_mem, x, hx, one_smul _ _⟩
    · rintro ⟨n, hn, x, hx, rfl⟩
      change n • x ∈ S
      rwa [hker n hn]
  refine ⟨EuclideanSpace ℝ (Fin m), inferInstance, inferInstance, inferInstance,
    linearTubeOfEmbedding ⟨fun v => (e.symm v : X), by fun_prop⟩
      (hSo.isOpenEmbedding_subtypeVal.comp e.symm.isOpenEmbedding) (by
        change (e.symm 0 : X) = a
        rw [← h0, e.symm_apply_apply]) (fun γ => ?_), fun γ t t' hg => ?_⟩
  · obtain ⟨n, hn⟩ := hq γ
    have hna : n ∈ stabilizer N a := by
      rw [mem_stabilizer_iff, ← hs, hn]
      exact γ.2
    refine ⟨orthogonalIsometryHom ρ ⟨n, hna⟩, fun t => (he ⟨n, hna⟩ t).trans ?_⟩
    change n • (e.symm t : X) = (γ : Γ) • (e.symm t : X)
    rw [← hn, hs]
  · obtain ⟨n, rfl⟩ := hq γ
    rw [mem_stabilizer_iff, hs]
    refine hS.isSlice.mem_stabilizer (e.symm t).2 ?_
    rw [show n • (e.symm t : X) = e.symm t' from (hs _ _).symm.trans hg]
    exact (e.symm t').2

section Weyl

variable {G : Type*} [Group G] {H : Subgroup G}

/-- **The action of a finite Weyl group on the fixed set is locally linear.** -/
theorem isLocallyLinear_weyl {M : Type*} [TopologicalSpace G] [CompactSpace G]
    [TopologicalSpace M] [T1Space M] [MulAction G M] [ContinuousSMul G M]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hM : IsLocallySmooth G M)
    (hH : IsClosed (H : Set G)) [Finite (NormalizerQuotient H)] :
    IsLocallyLinear (NormalizerQuotient H) (fixedSubMulAction H M) := by
  have := hG.isTopologicalGroup
  refine isLocallyLinear_of_surjective (isLocallySmooth_fixedSubMulAction hG hM H hH)
    (QuotientGroup.mk' _) (QuotientGroup.mk'_surjective _) ?_ fun n x => rfl
  rw [QuotientGroup.ker_mk']
  exact hH.preimage continuous_subtype_val

section Isometry

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (ρ : G →* (V ≃ₗᵢ[ℝ] V))

variable (H) in
/-- **The action of the Weyl group on the fixed vectors** of an orthogonal representation. -/
def weylIsometry : NormalizerQuotient H →* (fixedVec ρ H ≃ₗᵢ[ℝ] fixedVec ρ H) :=
  QuotientGroup.lift _
    { toFun := fun n : Subgroup.normalizer (H : Set G) =>
        vecTranslate ρ (n := (n : G)) (Subgroup.mem_normalizer_iff.mp n.2)
      map_one' := by
        ext v
        exact congrArg (fun u : V ≃ₗᵢ[ℝ] V => u v) (map_one ρ)
      map_mul' := fun n n' => by
        ext v
        exact rep_mul_apply (ρ := ρ) (n : G) n' v }
    fun n hn => by
      ext v
      exact v.2 n hn

@[simp] theorem coe_weylIsometry (n : Subgroup.normalizer (H : Set G)) (v : fixedVec ρ H) :
    (weylIsometry H ρ (n : NormalizerQuotient H) v : V) = ρ n v := rfl

variable {ρ} {M : Type} [TopologicalSpace M] [MulAction G M]

/-- The restriction of an equivariant map to the `H`-fixed points is equivariant for `W(H)`. -/
theorem isEquiv_fixedMap {φ : C(M, sphere (0 : V) 1)} (hφ : IsEquiv ρ φ) :
    IsEquiv (weylIsometry H ρ) (fixedMap H φ hφ) := by
  intro γ x
  induction γ using QuotientGroup.induction_on with | H n =>
  exact Subtype.ext (hφ n x)

variable {K : Subgroup G} {L : Subgroup (NormalizerQuotient H)}

/-- The points of `M^H` which are fixed by `L ≤ W(H)` are the points of `M` which are fixed by the
preimage `K` of `L` in `N(H)`. -/
def weylFix (M : Type) [TopologicalSpace M] [MulAction G M]
    (hK : ∀ g, g ∈ K ↔ g ∈ weylPreimage H L) :
    fixedSubMulAction L (fixedSubMulAction H M) ≃ₜ fixedSubMulAction K M where
  toFun x := ⟨x.1.1, fun g hg => by
    obtain ⟨hn, hL⟩ := SubgroupSpace.mem_weylPreimage_iff.mp ((hK g).mp hg)
    exact congrArg Subtype.val (x.2 _ hL)⟩
  invFun x := ⟨⟨x.1, fun h hh => x.2 h ((hK h).mpr (le_weylPreimage H L hh))⟩, fun γ hγ => by
    induction γ using QuotientGroup.induction_on with | H n =>
    exact Subtype.ext (x.2 n ((hK n).mpr (SubgroupSpace.mem_weylPreimage_iff.mpr ⟨n.2, hγ⟩)))⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

variable (ρ) in
/-- The vectors of `V^H` which are fixed by `L ≤ W(H)` are the vectors of `V` which are fixed by the
preimage `K` of `L` in `N(H)`. -/
def weylVec (hK : ∀ g, g ∈ K ↔ g ∈ weylPreimage H L) :
    fixedVec (weylIsometry H ρ) L ≃ₗᵢ[ℝ] fixedVec ρ K where
  toFun x := ⟨x.1.1, fun g hg => by
    obtain ⟨hn, hL⟩ := SubgroupSpace.mem_weylPreimage_iff.mp ((hK g).mp hg)
    exact congrArg Subtype.val (x.2 _ hL)⟩
  invFun x := ⟨⟨x.1, fun h hh => x.2 h ((hK h).mpr (le_weylPreimage H L hh))⟩, fun γ hγ => by
    induction γ using QuotientGroup.induction_on with | H n =>
    exact Subtype.ext (x.2 n ((hK n).mpr (SubgroupSpace.mem_weylPreimage_iff.mpr ⟨n.2, hγ⟩)))⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl
  norm_map' _ := rfl

variable [T2Space M]

/-- **The degree data for the action of the Weyl group**: orientations of `M^K` and of the unit
sphere of `V^K`, for `H ≤ K ≤ N(H)`, as orientations of the points fixed by the subgroup `L` of
`W(H)` which corresponds to `K`. -/
def weylRow (r : FixedRow ρ M K) (hK : ∀ g, g ∈ K ↔ g ∈ weylPreimage H L) :
    FixedRow (weylIsometry H ρ) (fixedSubMulAction H M) L :=
  rowTransfer r (weylFix M hK) (weylVec ρ hK)

/-- The degree of the restriction to `M^H` on the points fixed by `L` is the degree on `M^K`. -/
theorem weylRow_deg (r : FixedRow ρ M K) (hK : ∀ g, g ∈ K ↔ g ∈ weylPreimage H L)
    [CompactSpace M] [ContinuousConstSMul G M] {φ : C(M, sphere (0 : V) 1)} (hφ : IsEquiv ρ φ) :
    (weylRow r hK).deg (fixedMap H φ hφ) (isEquiv_fixedMap hφ) = r.deg φ hφ :=
  rowTransfer_deg r _ _ hφ _ fun _ => rfl

theorem mem_weylPreimage_bot (g : G) : g ∈ H ↔ g ∈ weylPreimage H ⊥ := by
  rw [SubgroupSpace.mem_weylPreimage_iff]
  constructor
  · exact fun hg => ⟨Subgroup.le_normalizer hg,
      Subgroup.mem_bot.mpr ((QuotientGroup.eq_one_iff _).mpr hg)⟩
  · rintro ⟨hn, hg⟩
    exact (QuotientGroup.eq_one_iff (N := H.subgroupOf _) _).mp (Subgroup.mem_bot.mp hg)

/-- If the orientations for `H` are concordant with the action of `N(H)`, the orientations for the
action of `W(H)` are concordant. -/
theorem weylRow_normalizerConcordant [CompactSpace M] [ContinuousConstSMul G M]
    [ContinuousConstSMul (NormalizerQuotient H) (fixedSubMulAction H M)] (r : FixedRow ρ M H)
    (hr : r.NormalizerConcordant) : (weylRow r mem_weylPreimage_bot).NormalizerConcordant := by
  refine rowTransfer_normalizerConcordant r hr _ _ fun γ hγ => ?_
  induction γ using QuotientGroup.induction_on with | H n =>
  exact ⟨n, Subgroup.mem_normalizer_iff.mp n.2, fun x => rfl, fun v => rfl⟩

end Isometry

end Weyl

end TopComb.OrbitDegreeCompact
