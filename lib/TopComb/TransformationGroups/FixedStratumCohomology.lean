module

public import TopComb.Cech.OrientationProper
public import TopComb.CompactLie.LieBridge
public import TopComb.TransformationGroups.FixedSetComponents
public import TopComb.TransformationGroups.FreeActionBundle
public import TopComb.TransformationGroups.LinearOrbitSpace
public import TopComb.TransformationGroups.LocallySmoothRestrict
public import TopComb.TransformationGroups.MappingCylinderDisk
public import TopComb.TransformationGroups.StrataEstimates
public import TopComb.TransformationGroups.ToralSubgroups

/-!
# Top classes of `G(M^K)` mod `2`

Bredon, *Introduction to Compact Transformation Groups*, Proposition IV.3.9 (p. 184) and the
remark after it (p. 185): for a compact Lie group `G` acting locally smoothly on a locally
compact, Hausdorff, second countable space `M` and a subgroup `K` with `dim M_(K) = k`,
`Ȟᵏ(G(M^K)⁺, ∞; 𝔽₂) ≠ 0`; more generally
`Ȟᵏ(A⁺, ∞; 𝔽₂) ≠ 0` for a closed set `A ⊇ G(M^K)` containing a `k`-manifold `U ⊆ M_(K)` open
in `A`.

Let `N = N(K)`. The fixed set `M^K` is locally Euclidean (linear slices of the `K`-action), and
its points of local dimension `f` form a closed `N`-invariant set `F_f`, open in `M^K`
(`TopComb.fixedPointsDimSubMulAction`). The twisted product `W = G ×_N F_f` is a bundle over `G/N`
with fiber `F_f`, hence locally Euclidean of dimension `f + dim G/N`
(`TopComb.isLocallyEuclideanAt_twistedProduct`), and the action map `ψ : W → A`,
`[g, y] ↦ g y`, is proper. Over `M_(K)` the map `ψ` is injective (points of `M^K ∩ M_(K)` have
isotropy group `K`), and the set `ψ(W) ∩ U` is open in `A`: its complement in `U` is
`U ∩ G(M^K - F_f)`, and `G(M^K - F_f)` is closed. For `f` the local dimension of `M^K` at a
translate of a point `x₀ ∈ U` where `U` is locally Euclidean of dimension `k`, an open `k`-cell
`P ⊆ ψ(W) ∩ U` around `x₀` gives the open `k`-cell `V = ψ⁻¹(P)` of `W` on which `ψ` is a
homeomorphism onto `P` (so `f + dim G/N = k`), and
`TopComb.Cech.nontrivial_cohomology_zmod_two_of_isProperMap` concludes
(`TopComb.nontrivial_cohomology_zmod_two_of_subset`,
`TopComb.nontrivial_cohomology_zmod_two_univ_smul_fixedPoints`).
-/

@[expose] public section

noncomputable section

open Set Topology MulAction Function Pointwise
open scoped ContDiff

namespace TopComb

universe u

/-! ### Twisted products over Lie groups are locally Euclidean -/

section Twisted

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [CompactSpace G] {N : Subgroup G} {A : Type*} [TopologicalSpace A] [MulAction N A]
  [ContinuousSMul N A]

include I

/-- **Twisted products are locally Euclidean**: for a closed subgroup `N` of a compact Lie group
`G` with `G/N` locally Euclidean of dimension `b`, and an `N`-space `A` locally Euclidean of
dimension `f`, the twisted product `G ×_N A` is locally Euclidean of dimension `f + b` (it is a
bundle over `G/N` with fiber `A`). -/
theorem isLocallyEuclideanAt_twistedProduct (hN : IsClosed (N : Set G)) {f b : ℕ}
    (hA : ∀ a : A, IsLocallyEuclideanAt a f) (hb : ∀ q : G ⧸ N, IsLocallyEuclideanAt q b)
    (w : TwistedProduct N A) : IsLocallyEuclideanAt w (f + b) := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  obtain ⟨U, hU, hq, σ, hσ, hσq⟩ := exists_localSection_of_lieGroup I N hN (twistedProj N A w)
  let e := twistedChartHomeomorph A (cosetChart U hU σ hσ hσq) (cosetChart_mem U hU σ hσ hσq)
  have hopen : IsOpen (twistedProj N A ⁻¹' U) := hU.preimage (continuous_twistedProj A)
  have hι : IsOpenEmbedding fun z => (e z : TwistedProduct N A) :=
    hopen.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding
  have hz : IsLocallyEuclideanAt (e.symm ⟨w, hq⟩) (f + b) :=
    (hA _).prod ((hb _).of_map hU.isOpenEmbedding_subtypeVal)
  have := hz.map hι
  simpa using this

end Twisted

/-- `G ×_N A` is second countable when `G` and `A` are: it is the image of `G × A` under an open
quotient map. -/
theorem TwistedProduct.secondCountableTopology {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [SecondCountableTopology G] {N : Subgroup G} {A : Type*}
    [TopologicalSpace A] [SecondCountableTopology A] [MulAction N A] [ContinuousConstSMul N A] :
    SecondCountableTopology (TwistedProduct N A) :=
  TwistedProduct.isOpenQuotientMap_mk'.secondCountableTopology

/-! ### The pieces of `M^K` of a given local dimension -/

section FixedDim

variable {G : Type*} [Group G] (K : Subgroup G) {M : Type*} [MulAction G M]

/-- `N(K)` preserves `M^K`. -/
theorem smul_mem_fixedPoints_of_mem_normalizer {n : G} (hn : n ∈ Subgroup.normalizer (K : Set G))
    {x : M} (hx : x ∈ fixedPoints K M) : n • x ∈ fixedPoints K M := fun k =>
  (fixedSubMulAction K M).smul_mem' ⟨n, hn⟩ (fun k hk => hx ⟨k, hk⟩) k k.2

variable [TopologicalSpace M]

/-- The fixed set `M^K` is closed. -/
theorem isClosed_fixedPoints [T2Space M] [ContinuousConstSMul G M] :
    IsClosed (fixedPoints K M) := by
  have : fixedPoints K M = ⋂ k : K, {x | (k : G) • x = x} := by
    ext x
    simp only [mem_iInter, mem_ofPred_eq]
    rfl
  rw [this]
  exact isClosed_iInter fun k => isClosed_eq (continuous_const_smul _) continuous_id

/-- The homeomorphism of `M^K` given by an element of `N(K)`. -/
def fixedPointsSMulHomeomorph [ContinuousConstSMul G M] {n : G}
    (hn : n ∈ Subgroup.normalizer (K : Set G)) : fixedPoints K M ≃ₜ fixedPoints K M :=
  (Homeomorph.smul n).subtype fun x => ⟨fun hx => smul_mem_fixedPoints_of_mem_normalizer K hn hx,
    fun hx => by
      simpa using smul_mem_fixedPoints_of_mem_normalizer K (Subgroup.inv_mem _ hn) hx⟩

theorem fixedPointsSMulHomeomorph_apply [ContinuousConstSMul G M] {n : G}
    (hn : n ∈ Subgroup.normalizer (K : Set G)) (x : fixedPoints K M) :
    (fixedPointsSMulHomeomorph K hn x : M) = n • (x : M) :=
  rfl

variable (M) in
/-- **The points of `M^K` of local dimension `f`**: the points `x` of `M^K` having a neighborhood
in `M^K` homeomorphic to `ℝᶠ`. -/
def fixedPointsDim (f : ℕ) : Set M :=
  {x | ∃ hx : x ∈ fixedPoints K M, IsLocallyEuclideanAt (⟨x, hx⟩ : fixedPoints K M) f}

variable {K}

theorem fixedPointsDim_subset (f : ℕ) : fixedPointsDim K M f ⊆ (fixedPoints K M : Set M) :=
  fun _ hx => hx.1

theorem preimage_val_fixedPointsDim (f : ℕ) :
    (Subtype.val ⁻¹' fixedPointsDim K M f : Set (fixedPoints K M)) =
      {z | IsLocallyEuclideanAt z f} := by
  ext z
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨z.2, h⟩⟩

omit [Group G] [MulAction G M] in
/-- If every point has a local dimension, the points of local dimension `f` form a closed set. -/
theorem isClosed_setOf_isLocallyEuclideanAt {X : Type*} [TopologicalSpace X]
    (h : ∀ z : X, ∃ r, IsLocallyEuclideanAt z r) (f : ℕ) :
    IsClosed {z : X | IsLocallyEuclideanAt z f} := by
  have : {z : X | IsLocallyEuclideanAt z f}ᶜ = ⋃ r ∈ {r | r ≠ f},
      {z : X | IsLocallyEuclideanAt z r} := by
    ext z
    simp only [mem_compl_iff, mem_ofPred_eq, mem_iUnion, exists_prop]
    refine ⟨fun hz => ?_, fun ⟨r, hr, hz⟩ hz' => hr (hz.eq hz')⟩
    obtain ⟨r, hr⟩ := h z
    exact ⟨r, fun hrf => hz (hrf ▸ hr), hr⟩
  rw [← isOpen_compl_iff, this]
  exact isOpen_biUnion fun r _ => isOpen_setOf_isLocallyEuclideanAt r

/-- Every point of `M^K` has a local dimension when the `K`-action has linear fixed cells. -/
theorem HasLinearFixedCells.exists_isLocallyEuclideanAt (h : HasLinearFixedCells K M)
    (z : fixedPoints K M) : ∃ r, IsLocallyEuclideanAt z r := by
  obtain ⟨U, m, r, -, hzU, -, -, hU, ⟨e⟩, -⟩ := h.exists_cell z.2
  refine ⟨r, Subtype.val ∘ e.symm, hU.isOpenEmbedding_subtypeVal.comp e.symm.isOpenEmbedding,
    e ⟨z, hzU⟩, ?_⟩
  simp

/-- `N(K)` preserves the points of `M^K` of local dimension `f`. -/
theorem smul_mem_fixedPointsDim [ContinuousConstSMul G M] {n : G}
    (hn : n ∈ Subgroup.normalizer (K : Set G)) {f : ℕ} {x : M} (hx : x ∈ fixedPointsDim K M f) :
    n • x ∈ fixedPointsDim K M f := by
  obtain ⟨hx, hxf⟩ := hx
  exact ⟨smul_mem_fixedPoints_of_mem_normalizer K hn hx,
    hxf.map (fixedPointsSMulHomeomorph K hn).isOpenEmbedding⟩

variable (K M) in
/-- The points of `M^K` of local dimension `f`, an `N(K)`-invariant set. -/
def fixedPointsDimSubMulAction [ContinuousConstSMul G M] (f : ℕ) :
    SubMulAction (Subgroup.normalizer (K : Set G)) M where
  carrier := fixedPointsDim K M f
  smul_mem' n _ hx := smul_mem_fixedPointsDim n.2 hx

variable [ContinuousConstSMul G M]

theorem mem_fixedPointsDimSubMulAction {f : ℕ} {x : M} :
    x ∈ fixedPointsDimSubMulAction K M f ↔ x ∈ fixedPointsDim K M f :=
  Iff.rfl

/-- The points of `M^K` of local dimension `f` form a space locally Euclidean of dimension `f`. -/
theorem isLocallyEuclideanAt_fixedPointsDim {f : ℕ} (x : fixedPointsDimSubMulAction K M f) :
    IsLocallyEuclideanAt x f := by
  have hsub : (fixedPointsDimSubMulAction K M f : Set M) ⊆ fixedPoints K M :=
    fixedPointsDim_subset f
  have hι : IsOpenEmbedding (inclusion hsub) := by
    refine ⟨IsEmbedding.inclusion hsub, ?_⟩
    rw [range_inclusion]
    have := isOpen_setOf_isLocallyEuclideanAt (X := fixedPoints K M) f
    rwa [← preimage_val_fixedPointsDim] at this
  exact IsLocallyEuclideanAt.of_map hι x.2.2

/-- The points of `M^K` not of local dimension `f` form a closed set. -/
theorem isClosed_fixedPoints_diff_fixedPointsDim [T2Space M] (f : ℕ) :
    IsClosed (fixedPoints K M \ fixedPointsDim K M f) := by
  have hcl := (isClosed_fixedPoints (G := G) K (M := M)).isClosedEmbedding_subtypeVal
  have : fixedPoints K M \ fixedPointsDim K M f =
      Subtype.val '' (Subtype.val ⁻¹' fixedPointsDim K M f : Set (fixedPoints K M))ᶜ := by
    ext x
    constructor
    · rintro ⟨hx, hxf⟩
      exact ⟨⟨x, hx⟩, hxf, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z.2, hz⟩
  rw [this]
  refine hcl.isClosedMap _ (isOpen_compl_iff.1 ?_)
  rw [compl_compl, preimage_val_fixedPointsDim]
  exact isOpen_setOf_isLocallyEuclideanAt f

/-- The points of `M^K` of local dimension `f` form a closed set when every point of `M^K` has a
local dimension. -/
theorem isClosed_fixedPointsDim [T2Space M]
    (h : ∀ z : fixedPoints K M, ∃ r, IsLocallyEuclideanAt z r)
    (f : ℕ) : IsClosed (fixedPointsDim K M f) := by
  have hcl := (isClosed_fixedPoints (G := G) K (M := M)).isClosedEmbedding_subtypeVal
  have : fixedPointsDim K M f =
      Subtype.val '' (Subtype.val ⁻¹' fixedPointsDim K M f : Set (fixedPoints K M)) :=
    (image_preimage_eq_of_subset fun x hx => ⟨⟨x, hx.1⟩, rfl⟩).symm
  rw [this]
  refine hcl.isClosedMap _ ?_
  rw [preimage_val_fixedPointsDim]
  exact isClosed_setOf_isLocallyEuclideanAt h f

end FixedDim

/-! ### Isotropy over `M_(K)` -/

section Isotropy

variable {G M : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MulAction G M] {K : Subgroup G}

/-- A point of `M^K ∩ M_(K)` has isotropy group `K`. -/
theorem stabilizer_eq_of_mem_fixedPoints (hK : IsClosed (K : Set G)) {y : M}
    (hy : y ∈ fixedPoints K M) (hyK : y ∈ pointsOfType G K) : stabilizer G y = K := by
  obtain ⟨a, ha⟩ := orbitType_mk_eq_mk_iff.1 hyK
  exact eq_of_le_of_map_conj_eq hK (fun k hk => hy ⟨k, hk⟩) ha

/-- An element carrying a point with isotropy group `K` to another one normalizes `K`. -/
theorem mem_normalizer_of_smul_eq (hK : IsClosed (K : Set G)) {y y' : M}
    (hy : stabilizer G y = K) (hy' : stabilizer G y' = K) {c : G} (hc : c • y = y') :
    c ∈ Subgroup.normalizer (K : Set G) := by
  refine (mem_normalizer_iff_forall_conj_mem hK).2 fun k hk => ?_
  rw [← hy'] at ⊢
  rw [← hy] at hk
  rw [mem_stabilizer_iff, ← hc, mul_smul, mul_smul, inv_smul_smul, hk]

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] in
/-- `G(M^K)` is the set of points of type at most `G/K`. -/
theorem univ_smul_fixedPoints_eq (K : Subgroup G) :
    (univ : Set G) • fixedPoints K M = pointsOfTypeLE G K := by
  ext x
  rw [mem_pointsOfTypeLE_iff]
  constructor
  · rintro ⟨g, -, y, hy, rfl⟩
    exact ⟨g⁻¹, fun k hk => by rw [mem_stabilizer_iff, inv_smul_smul]; exact hy ⟨k, hk⟩⟩
  · rintro ⟨g, hg⟩
    exact ⟨g⁻¹, mem_univ _, g • x, fun k => hg k.2, inv_smul_smul g x⟩

variable [TopologicalSpace M] [ContinuousConstSMul G M]

/-- The action map `G ×_N F_f → M` is injective over `M_(K)`. -/
theorem injOn_twistedSMul_fixedPointsDim (hK : IsClosed (K : Set G)) (f : ℕ) :
    InjOn (TwistedProduct.twistedSMul (fixedPointsDimSubMulAction K M f))
      (TwistedProduct.twistedSMul (fixedPointsDimSubMulAction K M f) ⁻¹' pointsOfType G K) := by
  intro z hz z' hz' hzz
  obtain ⟨g, y, rfl⟩ := TwistedProduct.mk_surjective z
  obtain ⟨g', y', rfl⟩ := TwistedProduct.mk_surjective z'
  simp only [mem_preimage, TwistedProduct.twistedSMul_mk] at hz hz' hzz
  have hyK : (y : M) ∈ pointsOfType G K := by simpa using smul_mem_pointsOfType g⁻¹ hz
  have hy'K : (y' : M) ∈ pointsOfType G K := by simpa using smul_mem_pointsOfType g'⁻¹ hz'
  have hs := stabilizer_eq_of_mem_fixedPoints hK y.2.1 hyK
  have hs' := stabilizer_eq_of_mem_fixedPoints hK y'.2.1 hy'K
  have hn := mem_normalizer_of_smul_eq hK hs' hs (c := g⁻¹ * g')
    (by rw [mul_smul, ← hzz, inv_smul_smul])
  refine TwistedProduct.mk_eq_mk_iff.2 ⟨⟨_, hn⟩, by simp, Subtype.ext ?_⟩
  change (y : M) = (g⁻¹ * g') • (y' : M)
  rw [mul_smul, ← hzz, inv_smul_smul]

end Isotropy

/-! ### Proposition IV.3.9 and the remark after it -/

section Main

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type u} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [CompactSpace G] {M : Type u} [TopologicalSpace M] [T2Space M] [LocallyCompactSpace M]
  [SecondCountableTopology M] [MulAction G M] [ContinuousSMul G M]

include I

/-- **Cells of `A` through a twisted product** (Bredon, *Introduction to Compact Transformation
Groups*, the proof of Proposition IV.3.9, p. 184): for a compact Lie group `G` acting locally
smoothly on a locally compact, Hausdorff, second countable space `M`, a subgroup `K`, a closed set
`A` containing `G(M^K)`, a set `U ⊆ M_(K)` open in `A` with a point `x₀` at which `U` is locally
Euclidean of dimension `k`, and a set `S` open in `A` containing `x₀`, there are a Hausdorff,
second countable space `W`, locally Euclidean of dimension `k`, a proper map `ψ : W → A` and an
open `k`-cell `V` of `W` on which `ψ` is an open embedding, with `ψ⁻¹(ψ(V)) = V`, such that
`ψ(V) ⊆ S` is an open `k`-cell of `A`. The space `W` is `G ×_N F` for the normalizer `N` of `K`
and a piece `F` of `M^K`. -/
theorem exists_isProperMap_isOpenCell_of_subset (hM : IsLocallySmooth G M) (K : Subgroup G)
    {A : Set M} (hA : IsClosed A) (hKA : pointsOfTypeLE G K ⊆ A) {U : Set M}
    (hU : IsOpen (Subtype.val ⁻¹' U : Set A)) (hUK : U ⊆ pointsOfType G K) {k : ℕ} {x₀ : M}
    (hx₀ : x₀ ∈ U) (hk : IsLocallyEuclideanAt (⟨x₀, hx₀⟩ : U) k) {S : Set M}
    (hS : IsOpen (Subtype.val ⁻¹' S : Set A)) (hx₀S : x₀ ∈ S) :
    ∃ (W : Type u) (_ : TopologicalSpace W) (_ : T2Space W) (_ : SecondCountableTopology W)
      (ψ : W → A) (V : Set W), Cech.IsLocallyEuclidean k W ∧ IsProperMap ψ ∧
      Cech.IsOpenCell k V ∧ IsOpenEmbedding (V.domRestrict ψ) ∧ ψ ⁻¹' (ψ '' V) = V ∧
      Cech.IsOpenCell k (ψ '' V) ∧ ψ '' V ⊆ Subtype.val ⁻¹' S := by
  have hG := isFiniteDimRealLieGroup_of_lieGroup I G
  have := hG.isTopologicalGroup
  have : T2Space G := hG.1
  have : SecondCountableTopology G := secondCountableTopology_of_isFiniteDimRealLieGroup hG
  have : LocallyCompactSpace A := hA.isClosedEmbedding_subtypeVal.locallyCompactSpace
  have hUA : U ⊆ A := fun x hx => hKA (pointsOfType_subset_pointsOfTypeLE (hUK hx))
  -- `K` is closed, and conjugate to the isotropy group of `x₀`
  obtain ⟨a, ha⟩ := orbitType_mk_eq_mk_iff.1 (hUK hx₀)
  have hK : IsClosed (K : Set G) :=
    ha ▸ isClosed_map_conj (isClosed_stabilizer_of_continuousSMul x₀) a
  have hstab : stabilizer G (a • x₀) = K := by
    rw [stabilizer_smul_eq_stabilizer_map_conj, ha]
  have hx₁ : a • x₀ ∈ fixedPoints K M := fun k => by
    have h : (k : G) ∈ stabilizer G (a • x₀) := by rw [hstab]; exact k.2
    exact h
  -- the piece `F_f` of `M^K` through `a x₀`, and `W = G ×_N F_f`
  have hdims := (hM.subgroup hG K hK).hasLinearFixedCells.exists_isLocallyEuclideanAt
  obtain ⟨f, hf⟩ := hdims ⟨a • x₀, hx₁⟩
  have hx₁f : a • x₀ ∈ fixedPointsDim K M f := ⟨hx₁, hf⟩
  have hN : IsClosed (Subgroup.normalizer (K : Set G) : Set G) := isClosed_normalizer hK
  obtain ⟨b, -, hb⟩ := exists_coveringDim_quotient_eq hG hN
  let F := fixedPointsDimSubMulAction K M f
  have hFcl : IsClosed (F : Set M) := isClosed_fixedPointsDim hdims f
  have : SecondCountableTopology F := IsEmbedding.subtypeVal.secondCountableTopology
  have hW : ∀ w : TwistedProduct (Subgroup.normalizer (K : Set G)) F,
      IsLocallyEuclideanAt w (f + b) :=
    isLocallyEuclideanAt_twistedProduct I hN isLocallyEuclideanAt_fixedPointsDim hb
  have : T2Space (TwistedProduct (Subgroup.normalizer (K : Set G)) F) :=
    TwistedProduct.t2Space hN F
  have : SecondCountableTopology (TwistedProduct (Subgroup.normalizer (K : Set G)) F) :=
    TwistedProduct.secondCountableTopology
  -- the action map `ψ : W → A` is proper
  have hψA : ∀ w, TwistedProduct.twistedSMul F w ∈ A := fun w => by
    obtain ⟨g, y, rfl⟩ := TwistedProduct.mk_surjective w
    refine hKA (mem_pointsOfTypeLE_iff.2 ⟨g⁻¹, fun k hk => ?_⟩)
    rw [TwistedProduct.twistedSMul_mk, mem_stabilizer_iff, inv_smul_smul]
    exact y.2.1 ⟨k, hk⟩
  let ψ : TwistedProduct (Subgroup.normalizer (K : Set G)) F → A := fun w =>
    ⟨TwistedProduct.twistedSMul F w, hψA w⟩
  have hψc : Continuous ψ := (TwistedProduct.continuous_twistedSMul F).subtype_mk _
  have hψ : IsProperMap ψ := by
    let e : G × M ≃ₜ G × M :=
      { toFun := fun p => (p.1, p.1 • p.2)
        invFun := fun p => (p.1, p.1⁻¹ • p.2)
        left_inv := fun p => by simp
        right_inv := fun p => by simp
        continuous_toFun := continuous_fst.prodMk (continuous_fst.smul continuous_snd)
        continuous_invFun := continuous_fst.prodMk (continuous_fst.inv.smul continuous_snd) }
    have hact : IsProperMap fun p : G × F => p.1 • (p.2 : M) :=
      (isProperMap_snd_of_compactSpace.comp e.isProperMap).comp
        (isProperMap_id.prodMap hFcl.isProperMap_subtypeVal)
    have heq : Subtype.val ∘ ψ ∘ TwistedProduct.mk' = fun p : G × F => p.1 • (p.2 : M) :=
      funext fun p => TwistedProduct.twistedSMul_mk F p.1 p.2
    have h1 : IsProperMap (ψ ∘ TwistedProduct.mk') :=
      isProperMap_of_comp_of_inj (hψc.comp TwistedProduct.continuous_mk') continuous_subtype_val
        (by rw [heq]; exact hact) Subtype.val_injective
    refine isProperMap_of_comp_of_surj TwistedProduct.continuous_mk' hψc h1 fun z => ?_
    obtain ⟨g, y, rfl⟩ := TwistedProduct.mk_surjective z
    exact ⟨(g, y), rfl⟩
  -- `ψ(W) ∩ U` is open in `A`: its complement in `U` lies in the closed set `G(M^K - F_f)`
  let B : Set M := (univ : Set G) • (fixedPoints K M \ fixedPointsDim K M f)
  have hB : IsClosed B :=
    isClosed_univ_smul_of_compactSpace (isClosed_fixedPoints_diff_fixedPointsDim f)
  have hdisj : ∀ (g : G) (y : M), y ∈ fixedPointsDim K M f → g • y ∈ pointsOfType G K →
      g • y ∉ B := by
    rintro g y hy hgy ⟨c, -, y', ⟨hy'K, hy'f⟩, hcy⟩
    have hyK : y ∈ pointsOfType G K := by simpa using smul_mem_pointsOfType g⁻¹ hgy
    have hy'K' : y' ∈ pointsOfType G K := by
      have := smul_mem_pointsOfType c⁻¹ hgy
      rwa [← hcy, inv_smul_smul] at this
    have hs := stabilizer_eq_of_mem_fixedPoints hK hy.1 hyK
    have hs' := stabilizer_eq_of_mem_fixedPoints hK hy'K hy'K'
    have hn := mem_normalizer_of_smul_eq hK hs hs' (c := c⁻¹ * g)
      (by rw [mul_smul, ← hcy, inv_smul_smul])
    refine hy'f ?_
    have := smul_mem_fixedPointsDim hn hy
    rwa [mul_smul, ← hcy, inv_smul_smul] at this
  have hcover : ∀ x ∈ U, x ∉ B → ∃ w, (ψ w : M) = x := by
    intro x hx hxB
    obtain ⟨g, hg⟩ := mem_pointsOfTypeLE_iff.1 (pointsOfType_subset_pointsOfTypeLE (hUK hx))
    have hgx : g • x ∈ fixedPoints K M := fun k => hg k.2
    by_cases hgf : g • x ∈ fixedPointsDim K M f
    · exact ⟨TwistedProduct.mk g⁻¹ ⟨g • x, hgf⟩, by simp [ψ]⟩
    · exact (hxB ⟨g⁻¹, mem_univ _, g • x, ⟨hgx, hgf⟩, inv_smul_smul g x⟩).elim
  have hx₀B : x₀ ∉ B := by
    have := hdisj a⁻¹ (a • x₀) hx₁f (by rw [inv_smul_smul]; exact hUK hx₀)
    rwa [inv_smul_smul] at this
  -- an open `k`-cell `P` of `A` around `x₀` inside `ψ(W)`
  let O : Set A := (Subtype.val ⁻¹' U ∩ Subtype.val ⁻¹' Bᶜ) ∩ Subtype.val ⁻¹' S
  have hO : IsOpen O := (hU.inter (hB.isOpen_compl.preimage continuous_subtype_val)).inter hS
  have hιU : IsOpenEmbedding (inclusion hUA) := by
    refine ⟨IsEmbedding.inclusion hUA, ?_⟩
    rw [range_inclusion]
    exact hU
  obtain ⟨φ, hφ, hx₀φ, hφO⟩ := hk.exists_subset
    ((hO.preimage hιU.continuous).mem_nhds
      (show inclusion hUA ⟨x₀, hx₀⟩ ∈ O from ⟨⟨hx₀, hx₀B⟩, hx₀S⟩))
  have hΦ : IsOpenEmbedding (inclusion hUA ∘ φ) := hιU.comp hφ
  set P := range (inclusion hUA ∘ φ) with hPdef
  have hPO : P ⊆ O := by
    rintro _ ⟨v, rfl⟩
    exact hφO ⟨v, rfl⟩
  have hPψ : P ⊆ range ψ := fun p hp => by
    obtain ⟨w, hw⟩ := hcover p (hPO hp).1.1 (hPO hp).1.2
    exact ⟨w, Subtype.ext hw⟩
  have hx₀P : (⟨x₀, hUA hx₀⟩ : A) ∈ P := by
    obtain ⟨v, hv⟩ := hx₀φ
    exact ⟨v, by simp [hv]⟩
  -- `ψ` is a homeomorphism of `V = ψ⁻¹(P)` onto `P`
  set V := ψ ⁻¹' P with hVdef
  have hres : IsHomeomorph (P.restrictPreimage ψ) := by
    refine isHomeomorph_iff_continuous_isClosedMap_bijective.2
      ⟨hψc.restrictPreimage, (hψ.restrictPreimage P).isClosedMap, fun v v' hvv => ?_,
        fun p => ?_⟩
    · exact Subtype.ext (injOn_twistedSMul_fixedPointsDim hK f (hUK (hPO v.2).1.1)
        (hUK (hPO v'.2).1.1) (congrArg (fun q : P => ((q : A) : M)) hvv))
    · obtain ⟨w, hw⟩ := hPψ p.2
      exact ⟨⟨w, show ψ w ∈ P from hw ▸ p.2⟩, Subtype.ext hw⟩
  have hV : Cech.IsOpenCell k V :=
    ⟨hΦ.isOpen_range.preimage hψc, ⟨hres.homeomorph.trans hΦ.isEmbedding.toHomeomorph.symm⟩⟩
  have hkfb : f + b = k := by
    obtain ⟨w, hw⟩ := hPψ hx₀P
    obtain ⟨θ, hθ, hθV⟩ := hV.exists_isOpenEmbedding
    have hwV : w ∈ V := by
      rw [hVdef, mem_preimage, hw]
      exact hx₀P
    exact (hW w).eq ⟨θ, hθ, by rw [hθV]; exact hwV⟩
  have hψV : IsOpenEmbedding (V.domRestrict ψ) :=
    hΦ.isOpen_range.isOpenEmbedding_subtypeVal.comp hres.isOpenEmbedding
  have hpre : ψ ⁻¹' (ψ '' V) = V := by
    rw [hVdef, image_preimage_eq_of_subset hPψ]
  rw [hkfb] at hW
  have hψP : ψ '' V = P := by rw [hVdef, image_preimage_eq_of_subset hPψ]
  exact ⟨_, _, inferInstance, inferInstance, ψ, V, Cech.isLocallyEuclidean_iff.2 hW, hψ, hV, hψV,
    hpre, hψP ▸ Cech.isOpenCell_range hΦ, hψP ▸ fun p hp => (hPO hp).2⟩

/-- **Top classes mod `2` of closed sets containing `G(M^K)`** (Bredon, *Introduction to Compact
Transformation Groups*, the remark after Proposition IV.3.9 (p. 185), over `𝔽₂`): for a compact
Lie group `G` acting locally smoothly on a locally compact, Hausdorff, second countable space
`M`, a subgroup `K`, a closed set `A` containing `G(M^K)` (the points of type at most `G/K`), and
a set `U ⊆ M_(K)` open in `A` with a point `x₀` at which `U` is locally Euclidean of dimension
`k`, `Ȟᵏ(A⁺, ∞; 𝔽₂) ≠ 0`. -/
theorem nontrivial_cohomology_zmod_two_of_subset (hM : IsLocallySmooth G M) (K : Subgroup G)
    {A : Set M} (hA : IsClosed A) (hKA : pointsOfTypeLE G K ⊆ A) {U : Set M}
    (hU : IsOpen (Subtype.val ⁻¹' U : Set A)) (hUK : U ⊆ pointsOfType G K) {k : ℕ} {x₀ : M}
    (hx₀ : x₀ ∈ U) (hk : IsLocallyEuclideanAt (⟨x₀, hx₀⟩ : U) k) :
    Nontrivial (Cech.cohomology PUnit.{1} (OnePoint A) {OnePoint.infty}
      (Smith.fieldCoeff.{0, u} (ZMod 2)) k) := by
  have : LocallyCompactSpace A := hA.isClosedEmbedding_subtypeVal.locallyCompactSpace
  obtain ⟨W, _, _, _, ψ, V, hW, hψ, hV, hψV, hpre, -, -⟩ :=
    exists_isProperMap_isOpenCell_of_subset I hM K hA hKA hU hUK hx₀ hk (S := univ)
      (by rw [preimage_univ]; exact isOpen_univ) (mem_univ x₀)
  exact Cech.nontrivial_cohomology_zmod_two_of_isProperMap k hW hψ hV hψV hpre

/-- **Proposition IV.3.9** (Bredon, *Introduction to Compact Transformation Groups*, p. 184): for a
compact Lie group `G` acting locally smoothly on a locally compact, Hausdorff, second countable
space `M` and a subgroup `K` of `G` such that `M_(K)` has dimension `k`,
`Ȟᵏ(G(M^K)⁺, ∞; 𝔽₂) ≠ 0`. -/
theorem nontrivial_cohomology_zmod_two_univ_smul_fixedPoints (hM : IsLocallySmooth G M)
    (K : Subgroup G) {k : ℕ} (hk : coveringDim (pointsOfType G K : Set M) = k) :
    Nontrivial (Cech.cohomology PUnit.{1} (OnePoint ((univ : Set G) • fixedPoints K M : Set M))
      {OnePoint.infty} (Smith.fieldCoeff.{0, u} (ZMod 2)) k) := by
  have hG := isFiniteDimRealLieGroup_of_lieGroup I G
  have := hG.isTopologicalGroup
  have := hM.metrizableSpace hG
  have hLE := univ_smul_fixedPoints_eq (M := M) K
  -- a point of `M_(K)` of local dimension `k`
  obtain ⟨x₀, hx₀⟩ : ∃ x : (pointsOfType G K : Set M), IsLocallyEuclideanAt x k := by
    by_contra h
    push Not at h
    have hlt : ∀ x : (pointsOfType G K : Set M), ∃ d < k, IsLocallyEuclideanAt x d := fun x => by
      obtain ⟨d, hd⟩ : ∃ d, IsLocallyEuclideanAt x d :=
        exists_isLocallyEuclideanAt_pointsOfType hG hM K x
      have hdk : (d : WithBot ℕ∞) ≤ k := hk ▸ hd.le_coveringDim
      refine ⟨d, lt_of_le_of_ne (by exact_mod_cast hdk) fun h' => h x (h' ▸ hd), hd⟩
    have hne : Nonempty (pointsOfType G K : Set M) := by
      by_contra hem
      rw [not_nonempty_iff] at hem
      have := coveringDim_eq_bot_iff.2 hem
      rw [hk] at this
      exact WithBot.coe_ne_bot this
    obtain ⟨d, hd, -⟩ := hlt (Classical.arbitrary _)
    have hle := coveringDim_le_of_forall_isLocallyEuclideanAt (m := k - 1) fun x => by
      obtain ⟨d, hd, hx⟩ := hlt x
      exact ⟨d, by omega, hx⟩
    rw [hk] at hle
    have : k ≤ k - 1 := by exact_mod_cast hle
    omega
  have hK : IsClosed (K : Set G) := by
    obtain ⟨a, ha⟩ := orbitType_mk_eq_mk_iff.1 x₀.2
    exact ha ▸ isClosed_map_conj (isClosed_stabilizer_of_continuousSMul (x₀ : M)) a
  have hA : IsClosed ((univ : Set G) • fixedPoints K M) :=
    isClosed_univ_smul_of_compactSpace (isClosed_fixedPoints K)
  refine nontrivial_cohomology_zmod_two_of_subset I hM K hA hLE.ge ?_ subset_rfl x₀.2 hx₀
  have : (Subtype.val ⁻¹' pointsOfType G K : Set ((univ : Set G) • fixedPoints K M : Set M)) =
      Subtype.val ⁻¹' (pointsOfTypeLT G K)ᶜ := by
    ext ⟨x, hx⟩
    rw [hLE] at hx
    simp only [mem_preimage, mem_compl_iff, pointsOfType_eq_diff hK, mem_sdiff]
    exact ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩
  rw [this]
  exact (isClosed_pointsOfTypeLT hG).isOpen_compl.preimage continuous_subtype_val

end Main

end TopComb
