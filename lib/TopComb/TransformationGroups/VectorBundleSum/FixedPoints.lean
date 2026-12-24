module

public import TopComb.TransformationGroups.OneOrbitType
public import TopComb.TransformationGroups.VectorBundle.Averaging
public import TopComb.TransformationGroups.VectorBundleSum.Idempotent
public import TopComb.TransformationGroups.VectorBundleSum.RepresentationEmbedding
public import Mathlib.RepresentationTheory.Coinvariants

/-!
# Fixed points of equivariant vector bundles

Let `H` be a compact subgroup of the topological group `G`, let `NH` be its normalizer and
`WH = NH/H`. For a `G`-vector bundle `E → X` with the scalars `ℝ` or `ℂ`, the fixed point set `E^H`
is the total space of a `WH`-vector bundle over `X^H`, and it is a direct summand of the
`NH`-vector bundle `E|X^H` (T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, I.(9.10),
Exercise 4).

* `Representation.isCompl_invariants_coinvariantsKer`: a finite-dimensional continuous
  representation `V` of a compact group is the direct sum of the space of fixed vectors and the
  span of the vectors `g v - v`; `Representation.invariantProjection` is the projection to the
  first summand.
* `EquivariantVectorBundle.invariantHom`: the fibrewise projections to the vectors fixed by a
  compact group which acts trivially on the base, as an idempotent morphism.
* `EquivariantVectorBundle.quotientBundle`: a `K`-vector bundle on which the normal subgroup `N`
  acts trivially is a `K/N`-vector bundle.
* `EquivariantVectorBundle.fixedBundle`: the `WH`-vector bundle `E^H → X^H`, with the embedding
  `EquivariantVectorBundle.fixedBundleTo` of its total space onto the subspace `E^H` of `E`.
* `EquivariantVectorBundle.fixedSummandIso`: the splitting of `E|X^H`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Function Topology

namespace Representation

open TopComb
open scoped InnerProductSpace

variable {𝕜 : Type*} [RCLike 𝕜] {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] {V : Type*} [AddCommGroup V] [Module 𝕜 V] [FiniteDimensional 𝕜 V]
  (σ : Representation 𝕜 K V) (hσ : ∀ (ℓ : Module.Dual 𝕜 V) (v : V), Continuous fun k => ℓ (σ k v))

include hσ in
/-- A finite-dimensional continuous representation of a compact group is the direct sum of the space
of fixed vectors and the span of the vectors `g v - v`. -/
theorem isCompl_invariants_coinvariantsKer : IsCompl σ.invariants (Coinvariants.ker σ) := by
  obtain ⟨n, π, e, -, hu, he⟩ := exists_unitary_model σ hσ
  have horth : ∀ (k : K) (w w' : V), e w' ∈ ({u | ∀ k, π k u = u} : Set _) →
      ⟪e (σ k w - w), e w'⟫_𝕜 = 0 := fun k w w' hw' => by
    rw [map_sub, he, inner_sub_left, sub_eq_zero]
    conv_lhs => rw [← hw' k]
    exact hu.inner_map_map k _ _
  constructor
  · refine Submodule.disjoint_def.2 fun w hw hw' => ?_
    have hfix : e w ∈ ({u | ∀ k, π k u = u} : Set _) := fun k => by
      rw [← he, (mem_invariants σ w).1 hw k]
    have h1 : ∀ u ∈ Coinvariants.ker σ, ⟪e u, e w⟫_𝕜 = 0 := fun u hu' => by
      induction hu' using Submodule.span_induction with
      | mem u h =>
        obtain ⟨⟨k, w'⟩, rfl⟩ := h
        exact horth k w' w hfix
      | zero => rw [map_zero, inner_zero_left]
      | add u u' _ _ h h' => rw [map_add, inner_add_left, h, h', add_zero]
      | smul a u _ h => rw [map_smul, inner_smul_left, h, mul_zero]
    exact e.map_eq_zero_iff.1 (inner_self_eq_zero.1 (h1 w hw'))
  · refine codisjoint_iff.2 (eq_top_iff.2 fun w _ => ?_)
    let M := (Coinvariants.ker σ).map e.toLinearMap
    obtain ⟨a, ⟨a', ha', rfl⟩, b, hb, hab⟩ := M.exists_add_mem_mem_orthogonal (e w)
    have hbfix : ∀ k, π k b = b := fun k => by
      refine ext_inner_left 𝕜 fun y => ?_
      obtain ⟨y, rfl⟩ := e.surjective y
      have h1 : ⟪e (σ k⁻¹ y - y), b⟫_𝕜 = 0 :=
        (Submodule.mem_orthogonal _ _).1 hb _ ⟨_, Coinvariants.sub_mem_ker k⁻¹ y, rfl⟩
      rw [map_sub, he, inner_sub_left, sub_eq_zero] at h1
      rw [← h1]
      refine Eq.trans ?_ (hu.inner_map_map k _ _)
      rw [ContRepresentation.apply_inv_apply]
    refine Submodule.mem_sup.2 ⟨e.symm b, (mem_invariants σ _).2 fun k => ?_, a', ha', ?_⟩
    · rw [LinearEquiv.eq_symm_apply, he, LinearEquiv.apply_symm_apply, hbfix]
    · refine e.injective ?_
      rw [map_add, LinearEquiv.apply_symm_apply, hab, add_comm]
      rfl

/-- The projection of a finite-dimensional continuous representation of a compact group to the space
of fixed vectors, along the span of the vectors `g v - v`. -/
def invariantProjection : V →ₗ[𝕜] V :=
  σ.invariants.projection (Coinvariants.ker σ) (isCompl_invariants_coinvariantsKer σ hσ)

theorem invariantProjection_mem (v : V) : invariantProjection σ hσ v ∈ σ.invariants :=
  Submodule.projection_apply_mem _ v

theorem invariantProjection_eq_self {v : V} (hv : v ∈ σ.invariants) :
    invariantProjection σ hσ v = v :=
  Submodule.projection_apply_of_mem_left _ hv

/-- The projection to the fixed vectors is compatible with every linear map which maps fixed vectors
to fixed vectors and the vectors `g v - v` to vectors of this form. -/
theorem map_invariantProjection {K' : Type*} [Group K'] [TopologicalSpace K']
    [IsTopologicalGroup K'] [CompactSpace K'] {V' : Type*} [AddCommGroup V'] [Module 𝕜 V']
    [FiniteDimensional 𝕜 V'] (σ' : Representation 𝕜 K' V')
    (hσ' : ∀ (ℓ : Module.Dual 𝕜 V') (v : V'), Continuous fun k => ℓ (σ' k v)) (L : V →ₗ[𝕜] V')
    (h1 : ∀ v ∈ σ.invariants, L v ∈ σ'.invariants)
    (h2 : ∀ k v, ∃ k', L (σ k v) = σ' k' (L v)) (v : V) :
    L (invariantProjection σ hσ v) = invariantProjection σ' hσ' (L v) := by
  have h3 : Coinvariants.ker σ ≤ (Coinvariants.ker σ').comap L := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨⟨k, w⟩, rfl⟩
    obtain ⟨k', hk'⟩ := h2 k w
    change L (σ k w - w) ∈ Coinvariants.ker σ'
    rw [map_sub, hk']
    exact Coinvariants.sub_mem_ker k' (L w)
  have h4 : L (v - invariantProjection σ hσ v) ∈ Coinvariants.ker σ' :=
    h3 (Submodule.sub_projection_mem (isCompl_invariants_coinvariantsKer σ hσ) v)
  have h5 : invariantProjection σ' hσ' (L (v - invariantProjection σ hσ v)) = 0 :=
    Submodule.projection_apply_of_mem_right _ h4
  rw [map_sub, map_sub, sub_eq_zero] at h5
  exact (h5.trans (invariantProjection_eq_self σ' hσ'
    (h1 _ (invariantProjection_mem σ hσ v)))).symm

end Representation

namespace TopComb

universe u v w t t'

open LinearBundle Representation
open Bundle (TotalSpace)

namespace EquivariantVectorBundle

/-! ### The vectors fixed by a group which acts trivially on the base -/

section Invariant

variable {𝕜 : Type w} [RCLike 𝕜] {G : Type t} [Group G] [TopologicalSpace G]
  {X : Type u} [TopologicalSpace X] [MulAction G X] (E : EquivariantVectorBundle.{u, v, w, t} 𝕜 G X)
  {K : Type t'} [Group K] [TopologicalSpace K] {φ : K →* G} (hφ : Continuous φ)
  (hX : ∀ k (x : X), φ k • x = x)

include hφ in
theorem continuous_dual_fiberRep (x : X) (ℓ : Module.Dual 𝕜 (E.Fiber x)) (v : E.Fiber x) :
    Continuous fun k => ℓ (E.fiberRep φ x (hX · x) k v) :=
  ℓ.continuous_of_finiteDimensional.comp
    ((E.continuous_fiberRep hφ x _).comp (continuous_id.prodMk continuous_const))

variable [IsTopologicalGroup K] [CompactSpace K]

/-- The fibrewise projection to the vectors fixed by the compact group `K`, which acts trivially on
the base. -/
def invariantTotal (e : E.Total) : E.Total :=
  ⟨e.proj, invariantProjection (E.fiberRep φ e.proj (hX · e.proj))
    (E.continuous_dual_fiberRep hφ hX e.proj) e.2⟩

/-- A vector is fixed by `K` if and only if the projection maps it to itself. -/
theorem invariantTotal_eq_self_iff (e : E.Total) :
    E.invariantTotal hφ hX e = e ↔ ∀ k, φ k • e = e := by
  obtain ⟨x, v⟩ := e
  have h : v ∈ (E.fiberRep φ x (hX · x)).invariants ↔ ∀ k, φ k • (⟨x, v⟩ : E.Total) = ⟨x, v⟩ := by
    rw [mem_invariants]
    refine forall_congr' fun k => ?_
    rw [← E.mk_fiberRep φ x (hX · x) k v]
    exact ⟨congrArg _, fun h => TotalSpace.mk_injective (F := Unit) x h⟩
  rw [← h]
  refine ⟨fun h1 => ?_, fun h1 => congrArg (TotalSpace.mk x) (invariantProjection_eq_self _ _ h1)⟩
  rw [← TotalSpace.mk_injective (F := Unit) x h1]
  exact invariantProjection_mem _ _ v

/-- The image of the projection consists of vectors fixed by `K`. -/
theorem smul_invariantTotal (k : K) (e : E.Total) :
    φ k • E.invariantTotal hφ hX e = E.invariantTotal hφ hX e := by
  refine (E.invariantTotal_eq_self_iff hφ hX _).1 ?_ k
  exact congrArg (TotalSpace.mk e.proj) (invariantProjection_eq_self
    (E.fiberRep φ e.proj (hX · e.proj)) (E.continuous_dual_fiberRep hφ hX e.proj)
    (invariantProjection_mem _ (E.continuous_dual_fiberRep hφ hX e.proj) e.2))

variable [ContinuousSMul G X]

theorem continuous_invariantTotal : Continuous (E.invariantTotal hφ hX) := by
  refine continuous_iff_continuousAt.2 fun e₀ => ?_
  obtain ⟨V, hV, hxV, -, T, hT, hlin, hTe⟩ :=
    E.exists_equivariant_retraction φ hφ e₀.proj (hX · e₀.proj)
  obtain ⟨c, rfl, hc⟩ := TopVectorBundle.exists_localFrame_of_linearEquivAt hV hT hlin
  have hrep : ∀ y ∈ c.base, ∀ k v, c.coord y (E.fiberRep φ y (hX · y) k v) =
      E.fiberRep φ e₀.proj (hX · e₀.proj) k (c.coord y v) := fun y hy k v => by
    refine TotalSpace.mk_injective (F := Unit) e₀.proj ?_
    rw [← hc y hy, mk_fiberRep, mk_fiberRep, ← hc y hy]
    exact hTe k ⟨y, v⟩ hy
  let P := invariantProjection (E.fiberRep φ e₀.proj (hX · e₀.proj))
    (E.continuous_dual_fiberRep hφ hX e₀.proj)
  let Z : Set E.Total := {e | e.proj ∈ c.base}
  have hZ : Z ∈ 𝓝 e₀ := E.continuous_proj.continuousAt (hV.mem_nhds hxV)
  refine ContinuousOn.continuousAt ?_ hZ
  have h1 : ContinuousOn (fun e : E.Total => (⟨e.proj, c.frame e.proj
      (P (c.coord e.proj e.2))⟩ : E.Total)) Z :=
    c.continuousOn_frame.comp (E.continuous_proj.continuousOn.prodMk
      (P.continuous_of_finiteDimensional.comp_continuousOn c.continuousOn_coord))
      fun e he => ⟨he, Set.mem_univ _⟩
  refine h1.congr fun e he => congrArg (TotalSpace.mk e.proj) ?_
  have h2 : c.coord e.proj (invariantProjection (E.fiberRep φ e.proj (hX · e.proj))
      (E.continuous_dual_fiberRep hφ hX e.proj) e.2) = P (c.coord e.proj e.2) := by
    refine map_invariantProjection _ _ _ _ (c.coord e.proj) (fun v hv => ?_)
      (fun k v => ⟨k, hrep _ he k v⟩) e.2
    refine (mem_invariants _ _).2 fun k => ?_
    rw [← hrep _ he, (mem_invariants _ _).1 hv k]
  rw [← h2, c.frame_coord _ he]

variable (hconj : ∀ g k, ∃ k', φ k' = g * φ k * g⁻¹)

include hconj in
omit [ContinuousSMul G X] in
theorem invariantTotal_smul (g : G) (e : E.Total) :
    E.invariantTotal hφ hX (g • e) = g • E.invariantTotal hφ hX e := by
  obtain ⟨x, v⟩ := e
  obtain ⟨L, hL⟩ := E.linearAt_smul g x
  have hL' : ∀ v, (⟨g • x, L v⟩ : E.Total) = g • ⟨x, v⟩ := fun v => (hL v).symm
  rw [← hL' v]
  refine Eq.trans ?_ (hL' _)
  refine congrArg (TotalSpace.mk (g • x)) ?_
  refine (map_invariantProjection _ _ _ _ L (fun v hv => ?_) (fun k v => ?_) v).symm
  · refine (mem_invariants _ _).2 fun k => TotalSpace.mk_injective (F := Unit) (g • x) ?_
    obtain ⟨k', hk'⟩ := hconj g⁻¹ k
    rw [mk_fiberRep, hL', smul_smul, show φ k * g = g * φ k' by rw [hk']; group, mul_smul,
      ← E.mk_fiberRep φ x (hX · x) k' v, (mem_invariants _ _).1 hv k']
  · obtain ⟨k', hk'⟩ := hconj g k
    refine ⟨k', TotalSpace.mk_injective (F := Unit) (g • x) ?_⟩
    rw [mk_fiberRep, hL', hL', mk_fiberRep, smul_smul, smul_smul, hk']
    congr 1
    group

/-- **The projection to the fixed vectors** of a compact group `K` which acts trivially on the base,
as a morphism of `G`-vector bundles. Here `K` acts through a homomorphism `φ : K → G` whose image is
normal. -/
def invariantHom : E ⟶ E :=
  homMk (E.invariantTotal hφ hX) (E.continuous_invariantTotal hφ hX)
    (fun x => ⟨invariantProjection (E.fiberRep φ x (hX · x)) (E.continuous_dual_fiberRep hφ hX x),
      fun _ => rfl⟩) (E.invariantTotal_smul hφ hX hconj)

@[simp]
theorem total_invariantHom (e : E.Total) :
    total (E.invariantHom hφ hX hconj) e = E.invariantTotal hφ hX e :=
  total_homMk ..

theorem invariantHom_idempotent :
    E.invariantHom hφ hX hconj ≫ E.invariantHom hφ hX hconj = E.invariantHom hφ hX hconj :=
  hom_ext fun e => by
    change total (E.invariantHom hφ hX hconj) (total (E.invariantHom hφ hX hconj) e) = _
    rw [total_invariantHom, total_invariantHom]
    exact (E.invariantTotal_eq_self_iff hφ hX _).2 fun k => E.smul_invariantTotal hφ hX k e

/-- **The bundle of fixed vectors** of a compact group which acts trivially on the base. -/
def invariantBundle : EquivariantVectorBundle.{u, v, w, t} 𝕜 G X :=
  rangeBundle (E.invariantHom hφ hX hconj) (E.invariantHom_idempotent hφ hX hconj)

/-- The inclusion of the bundle of fixed vectors. -/
def invariantBundleIncl : E.invariantBundle hφ hX hconj ⟶ E :=
  rangeBundleIncl _ _

theorem isEmbedding_invariantBundleIncl :
    IsEmbedding (total (E.invariantBundleIncl hφ hX hconj)) :=
  isEmbedding_rangeBundleIncl _ _

/-- The image of the bundle of fixed vectors is the fixed point set of `K` in `E`. -/
theorem range_invariantBundleIncl :
    Set.range (total (E.invariantBundleIncl hφ hX hconj)) = {e | ∀ k, φ k • e = e} := by
  have hp := E.invariantHom_idempotent hφ hX hconj
  ext e
  constructor
  · rintro ⟨e, rfl⟩ k
    have h1 : total (E.invariantHom hφ hX hconj) (total (E.invariantBundleIncl hφ hX hconj) e) =
        total (E.invariantBundleIncl hφ hX hconj) e :=
      (Hom.toHom (E.invariantHom hφ hX hconj)).total_rangeIncl
        (fiberMap_idempotent (E.invariantHom hφ hX hconj) hp) e
    rw [total_invariantHom] at h1
    rw [← h1]
    exact E.smul_invariantTotal hφ hX k _
  · intro he
    refine ⟨total (rangeBundleRestrict _ hp) e, ?_⟩
    change total (rangeBundleRestrict _ hp ≫ rangeBundleIncl _ hp) e = e
    rw [rangeBundleRestrict_comp_incl, total_invariantHom]
    exact (E.invariantTotal_eq_self_iff hφ hX e).2 he

/-- `K` acts trivially on the bundle of fixed vectors. -/
theorem smul_invariantBundle (k : K) (e : (E.invariantBundle hφ hX hconj).Total) :
    φ k • e = e := by
  refine (E.isEmbedding_invariantBundleIncl hφ hX hconj).injective ?_
  rw [total_smul]
  have h : total (E.invariantBundleIncl hφ hX hconj) e ∈ {e | ∀ k, φ k • e = e} := by
    rw [← E.range_invariantBundleIncl hφ hX hconj]
    exact Set.mem_range_self e
  exact h k

/-- The complement of the bundle of fixed vectors: the vectors of the form `v - p v`, where `p` is
the projection to the fixed vectors. -/
def invariantComplement : EquivariantVectorBundle.{u, v, w, t} 𝕜 G X :=
  rangeBundle _ (subHom_idempotent _ (E.invariantHom_idempotent hφ hX hconj))

/-- `E` is the Whitney sum of the bundle of fixed vectors and its complement. -/
def invariantSumIso :
    (E.invariantBundle hφ hX hconj).whitneySum (E.invariantComplement hφ hX hconj) ≅ E :=
  rangeBundleSumIso _ (E.invariantHom_idempotent hφ hX hconj)

theorem whitneySumInl_comp_invariantSumIso :
    (E.invariantBundle hφ hX hconj).whitneySumInl _ ≫ (E.invariantSumIso hφ hX hconj).hom =
      E.invariantBundleIncl hφ hX hconj :=
  hom_ext_fiberMap fun x v => by
    refine (congrArg _ (fiberMap_whitneySumInl x v)).trans ?_
    refine (fiberMap_whitneySumDesc _ _ x (v, 0)).trans ?_
    exact (congrArg (_ + ·) (map_zero _)).trans (add_zero _)

end Invariant

/-! ### Bundles for a quotient group -/

section Quotient

variable {𝕜 : Type w} [NontriviallyNormedField 𝕜] {G : Type t} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {N : Subgroup G} [N.Normal] {X : Type u} [TopologicalSpace X]
  [MulAction G X] [MulAction (G ⧸ N) X] (hX : ∀ (g : G) (x : X), (g : G ⧸ N) • x = g • x)
  (E : EquivariantVectorBundle.{u, v, w, t} 𝕜 G X) (hE : ∀ g ∈ N, ∀ e : E.Total, g • e = e)

/-- The action of `G/N` on the total space, if `N` acts trivially. -/
abbrev quotientAction : MulAction (G ⧸ N) E.Total :=
  .ofEndHom (QuotientGroup.lift N (MulAction.toEndHom : G →* Function.End E.Total)
    fun g hg => funext (hE g hg))

/-- A `G`-vector bundle on whose total space the normal subgroup `N` acts trivially, as a
`G/N`-vector bundle. -/
def quotientBundle : EquivariantVectorBundle.{u, v, w, t} 𝕜 (G ⧸ N) X :=
  letI := E.quotientAction hE
  { E.toTopVectorBundle with
    mulAction := E.quotientAction hE
    continuousSMul := ⟨(QuotientGroup.isOpenQuotientMap_mk.prodMap
      IsOpenQuotientMap.id).isQuotientMap.continuous_iff.2 (continuous_smul (M := G))⟩
    linearAt_smul := fun q x => by
      induction q using QuotientGroup.induction_on with | H g =>
      rw [hX]
      exact E.linearAt_smul g x }

theorem quotientBundle_smul (g : G) (e : E.Total) :
    ((g : G ⧸ N) • (show (E.quotientBundle hX hE).Total from e)) = g • e :=
  rfl

end Quotient

/-! ### The bundle `E^H → X^H` -/

section Fixed

variable {𝕜 : Type w} [RCLike 𝕜] {G : Type t} [Group G] [TopologicalSpace G]
  {X : Type u} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  (E : EquivariantVectorBundle.{u, v, w, t} 𝕜 G X) (H : Subgroup G)

/-- The restriction `E|X^H`, as an `NH`-vector bundle over `X^H`. -/
def restrictFixed : EquivariantVectorBundle.{u, v, w, t} 𝕜 (Subgroup.normalizer (H : Set G))
    (fixedSubMulAction H X) :=
  E.pullback (Subgroup.normalizer (H : Set G)).subtype continuous_subtype_val
    ⟨Subtype.val, continuous_subtype_val⟩ fun _ _ => rfl

/-- The inclusion of the total space of `E|X^H` in `E`. -/
def restrictFixedTo : (E.restrictFixed H).Total → E.Total :=
  E.pullbackTo (Subgroup.normalizer (H : Set G)).subtype continuous_subtype_val
    ⟨Subtype.val, continuous_subtype_val⟩ fun _ _ => rfl

theorem proj_restrictFixedTo (e : (E.restrictFixed H).Total) :
    (E.restrictFixedTo H e).proj = e.proj :=
  rfl

theorem restrictFixedTo_smul (n : Subgroup.normalizer (H : Set G)) (e : (E.restrictFixed H).Total) :
    E.restrictFixedTo H (n • e) = (n : G) • E.restrictFixedTo H e :=
  E.pullbackTo_smul (Subgroup.normalizer (H : Set G)).subtype continuous_subtype_val
    ⟨Subtype.val, continuous_subtype_val⟩ (fun _ _ => rfl) n e

theorem isEmbedding_restrictFixedTo : IsEmbedding (E.restrictFixedTo H) := by
  let ι : C(fixedSubMulAction H X, X) := ⟨Subtype.val, continuous_subtype_val⟩
  have h1 : Continuous (E.restrictFixedTo H) := E.toTopVectorBundle.continuous_pullbackMap ι
  have h2 : IsEmbedding fun e : (E.restrictFixed H).Total =>
      ((e.proj : X), E.restrictFixedTo H e) :=
    (IsEmbedding.subtypeVal.prodMap IsEmbedding.id).comp
      (E.toTopVectorBundle.isEmbedding_pullback ι)
  exact .of_comp h1 (E.continuous_proj.prodMk continuous_id) h2

variable [IsTopologicalGroup G] [CompactSpace H]

omit [TopologicalSpace X] [ContinuousSMul G X] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace H] in
theorem inclusion_smul_fixed (h : H) (x : fixedSubMulAction H X) :
    Subgroup.inclusion Subgroup.le_normalizer h • x = x :=
  Subtype.ext (mem_fixedSubMulAction.1 x.2 h h.2)

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace H] in
theorem exists_inclusion_eq_conj (n : Subgroup.normalizer (H : Set G)) (h : H) :
    ∃ h' : H, Subgroup.inclusion Subgroup.le_normalizer h' =
      n * Subgroup.inclusion Subgroup.le_normalizer h * n⁻¹ :=
  ⟨⟨n * h * (n : G)⁻¹, (Subgroup.mem_normalizer_iff.1 n.2 h).1 h.2⟩, Subtype.ext rfl⟩

omit [IsTopologicalGroup G] [CompactSpace H] in
theorem continuous_inclusion_normalizer :
    Continuous (Subgroup.inclusion (Subgroup.le_normalizer (H := H))) :=
  continuous_subtype_val.subtype_mk _

/-- The fixed point set `E^H`, as an `NH`-vector bundle over `X^H`. -/
def fixedNormalizerBundle : EquivariantVectorBundle.{u, v, w, t} 𝕜
    (Subgroup.normalizer (H : Set G)) (fixedSubMulAction H X) :=
  (E.restrictFixed H).invariantBundle (continuous_inclusion_normalizer H) (inclusion_smul_fixed H)
    (exists_inclusion_eq_conj H)

/-- The complement of `E^H` in `E|X^H`. -/
def fixedComplement : EquivariantVectorBundle.{u, v, w, t} 𝕜
    (Subgroup.normalizer (H : Set G)) (fixedSubMulAction H X) :=
  (E.restrictFixed H).invariantComplement (continuous_inclusion_normalizer H)
    (inclusion_smul_fixed H) (exists_inclusion_eq_conj H)

/-- The inclusion of `E^H` in `E|X^H`. -/
def fixedIncl : E.fixedNormalizerBundle H ⟶ E.restrictFixed H :=
  (E.restrictFixed H).invariantBundleIncl _ _ _

/-- **`E^H` is a direct summand of `E|X^H`**, as an `NH`-vector bundle over `X^H`. -/
def fixedSummandIso : (E.fixedNormalizerBundle H).whitneySum (E.fixedComplement H) ≅
    E.restrictFixed H :=
  (E.restrictFixed H).invariantSumIso _ _ _

theorem whitneySumInl_comp_fixedSummandIso :
    (E.fixedNormalizerBundle H).whitneySumInl _ ≫ (E.fixedSummandIso H).hom = E.fixedIncl H :=
  (E.restrictFixed H).whitneySumInl_comp_invariantSumIso _ _ _

/-- **The `WH`-vector bundle `E^H → X^H`**, `WH = NH/H`. -/
def fixedBundle : EquivariantVectorBundle.{u, v, w, t} 𝕜 (NormalizerQuotient H)
    (fixedSubMulAction H X) :=
  (E.fixedNormalizerBundle H).quotientBundle (N := H.subgroupOf (Subgroup.normalizer (H : Set G)))
    normalizerQuotient_smul_fixed fun n hn e =>
      (E.restrictFixed H).smul_invariantBundle (continuous_inclusion_normalizer H)
        (inclusion_smul_fixed H) (exists_inclusion_eq_conj H) ⟨n, hn⟩ e

/-- The inclusion of the total space of `E^H → X^H` in `E`. -/
def fixedBundleTo (e : (E.fixedBundle H).Total) : E.Total :=
  E.restrictFixedTo H (total (E.fixedIncl H) e)

theorem proj_fixedBundleTo (e : (E.fixedBundle H).Total) : (E.fixedBundleTo H e).proj = e.proj :=
  rfl

theorem fixedBundleTo_smul (n : Subgroup.normalizer (H : Set G)) (e : (E.fixedBundle H).Total) :
    E.fixedBundleTo H ((n : NormalizerQuotient H) • e) = (n : G) • E.fixedBundleTo H e := by
  refine Eq.trans ?_ (E.restrictFixedTo_smul H n _)
  exact congrArg (E.restrictFixedTo H) (total_smul (E.fixedIncl H) n e)

/-- The inclusion of `E^H` in `E` is linear on the fibres. -/
theorem linearAt_fixedBundleTo (x : fixedSubMulAction H X) :
    LinearAt 𝕜 (E.fixedBundleTo H) x x :=
  ⟨fiberMap (E.fixedIncl H) x, fun _ => rfl⟩

theorem isEmbedding_fixedBundleTo : IsEmbedding (E.fixedBundleTo H) :=
  (E.isEmbedding_restrictFixedTo H).comp
    ((E.restrictFixed H).isEmbedding_invariantBundleIncl (continuous_inclusion_normalizer H)
      (inclusion_smul_fixed H) (exists_inclusion_eq_conj H))

/-- The total space of the bundle `E^H → X^H` is the fixed point set of `H` in `E`. -/
theorem range_fixedBundleTo :
    Set.range (E.fixedBundleTo H) = MulAction.fixedPoints H E.Total := by
  have hr := (E.restrictFixed H).range_invariantBundleIncl (continuous_inclusion_normalizer H)
    (inclusion_smul_fixed H) (exists_inclusion_eq_conj H)
  ext e
  constructor
  · rintro ⟨e, rfl⟩ h
    have h1 := hr.le ⟨e, rfl⟩ h
    exact (E.restrictFixedTo_smul H (Subgroup.inclusion Subgroup.le_normalizer h) _).symm.trans
      (congrArg (E.restrictFixedTo H) h1)
  · intro he
    have hx : e.proj ∈ fixedSubMulAction H X := mem_fixedSubMulAction.2 fun h hh => by
      rw [← proj_smul]
      exact congrArg TotalSpace.proj (he ⟨h, hh⟩)
    let e' : (E.restrictFixed H).Total := ⟨⟨e.proj, hx⟩, e.2⟩
    have he' : E.restrictFixedTo H e' = e := rfl
    obtain ⟨d, hd⟩ := hr.ge (show e' ∈ {e | ∀ k, _ • e = e} from fun h =>
      (E.isEmbedding_restrictFixedTo H).injective
        ((E.restrictFixedTo_smul H (Subgroup.inclusion Subgroup.le_normalizer h) e').trans (he h)))
    exact ⟨d, congrArg (E.restrictFixedTo H) hd⟩

end Fixed

end EquivariantVectorBundle

end TopComb
