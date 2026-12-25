module

public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Geometry.Manifold.Algebra.SMul
public import TauCeti.Geometry.Manifold.Gluing.Basic
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic

@[expose] public section

/-!
# Gluing two manifolds along open subsets

Let `φ` be a homeomorphism of an open subset of `X₁` onto an open subset of `X₂`. If `x ∈ X₁` moves
to the frontier of the domain of `φ`, then let `φ(x)` move to infinity in `X₂`, and conversely. Then
the space `X₁ ∪_φ X₂` is Hausdorff: it is a subspace of the product of the one-point
compactifications of `X₁` and `X₂`.

* `TopComb.exists_openGluing`: the space `X₁ ∪_φ X₂`;
* `TopComb.exists_smoothGluing`: it is a closed smooth `G`-manifold if `X₁` and `X₂` are smooth
  `G`-manifolds, `φ` is smooth and equivariant, and compact subsets of `X₁` and `X₂` cover it.
-/

noncomputable section

open Set Function Topology Manifold TauCeti

open scoped ContDiff Manifold

namespace TopComb

section Topology

variable {X₁ X₂ : Type} [TopologicalSpace X₁] [TopologicalSpace X₂]

/-- The extension of a partial homeomorphism by the point at infinity. -/
def extendInfty (φ : OpenPartialHomeomorph X₁ X₂) (x : X₁) : OnePoint X₂ :=
  open Classical in if x ∈ φ.source then (φ x : OnePoint X₂) else OnePoint.infty

theorem extendInfty_of_mem (φ : OpenPartialHomeomorph X₁ X₂) {x : X₁} (h : x ∈ φ.source) :
    extendInfty φ x = φ x := by
  classical exact ite_eq_left h

theorem extendInfty_of_notMem (φ : OpenPartialHomeomorph X₁ X₂) {x : X₁} (h : x ∉ φ.source) :
    extendInfty φ x = OnePoint.infty := by
  classical exact ite_eq_right h

theorem continuous_extendInfty (φ : OpenPartialHomeomorph X₁ X₂)
    (h : ∀ K : Set X₂, IsCompact K → IsClosed (φ.source ∩ φ ⁻¹' K)) :
    Continuous (extendInfty φ) := by
  refine continuous_def.2 fun V hV ↦ ?_
  by_cases hi : OnePoint.infty ∈ V
  · have h1 := (OnePoint.isOpen_iff_of_mem hi).1 hV
    have h2 : (extendInfty φ ⁻¹' V)ᶜ = φ.source ∩ φ ⁻¹' ((↑) ⁻¹' V)ᶜ := by
      ext x
      by_cases hx : x ∈ φ.source
      · simp [hx, extendInfty_of_mem φ hx]
      · simp [hx, extendInfty_of_notMem φ hx, hi]
    exact isClosed_compl_iff.1 (h2 ▸ h _ h1.2)
  · have h1 : extendInfty φ ⁻¹' V = φ.source ∩ φ ⁻¹' ((↑) ⁻¹' V) := by
      ext x
      by_cases hx : x ∈ φ.source
      · simp [hx, extendInfty_of_mem φ hx]
      · simp [hx, extendInfty_of_notMem φ hx, hi]
    rw [h1]
    exact φ.isOpen_inter_preimage (OnePoint.continuous_coe.isOpen_preimage V hV)

variable [T2Space X₁] [T2Space X₂] [LocallyCompactSpace X₁] [LocallyCompactSpace X₂]

/-- **Gluing along open subsets.** Let `φ` be a homeomorphism of an open subset of `X₁` onto an open
subset of `X₂` such that the preimages of compact sets under `φ` and `φ⁻¹` are closed, and let the
compact sets `K₁` and `K₂` cover `X₁ ∪_φ X₂`. Then `X₁ ∪_φ X₂` is a compact Hausdorff space `Y` that
contains `X₁` and `X₂` as open subspaces. -/
theorem exists_openGluing (φ : OpenPartialHomeomorph X₁ X₂)
    (h₁ : ∀ K : Set X₂, IsCompact K → IsClosed (φ.source ∩ φ ⁻¹' K))
    (h₂ : ∀ K : Set X₁, IsCompact K → IsClosed (φ.target ∩ φ.symm ⁻¹' K))
    {K₁ : Set X₁} {K₂ : Set X₂} (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂)
    (c₁ : ∀ x, x ∈ K₁ ∨ x ∈ φ.source ∧ φ x ∈ K₂)
    (c₂ : ∀ y, y ∈ K₂ ∨ y ∈ φ.target ∧ φ.symm y ∈ K₁) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (s₁ : X₁ → Y) (s₂ : X₂ → Y), T2Space Y ∧
      CompactSpace Y ∧ IsOpenEmbedding s₁ ∧ IsOpenEmbedding s₂ ∧
      (∀ z, z ∈ range s₁ ∨ z ∈ range s₂) ∧ ∀ x y, s₁ x = s₂ y ↔ x ∈ φ.source ∧ φ x = y := by
  let f₁ : X₁ → OnePoint X₁ × OnePoint X₂ := fun x ↦ (x, extendInfty φ x)
  let f₂ : X₂ → OnePoint X₁ × OnePoint X₂ := fun y ↦ (extendInfty φ.symm y, y)
  have hf₁ : Continuous f₁ := OnePoint.continuous_coe.prodMk (continuous_extendInfty φ h₁)
  have hf₂ : Continuous f₂ :=
    (continuous_extendInfty φ.symm h₂).prodMk OnePoint.continuous_coe
  have e₁ : ∀ x ∈ φ.source, f₁ x = f₂ (φ x) := fun x hx ↦ by
    refine Prod.ext ?_ (extendInfty_of_mem φ hx)
    refine Eq.symm ((extendInfty_of_mem φ.symm (φ.map_source hx)).trans ?_)
    exact congrArg _ (φ.left_inv hx)
  have e₂ : ∀ y ∈ φ.target, f₂ y = f₁ (φ.symm y) := fun y hy ↦ by
    rw [e₁ _ (φ.map_target hy), φ.right_inv hy]
  let S : Set (OnePoint X₁ × OnePoint X₂) := range f₁ ∪ range f₂
  have hS : S = f₁ '' K₁ ∪ f₂ '' K₂ := by
    refine Subset.antisymm ?_ (union_subset_union (image_subset_range _ _) (image_subset_range _ _))
    rintro _ (⟨x, rfl⟩ | ⟨y, rfl⟩)
    · rcases c₁ x with h | ⟨h, h'⟩
      · exact .inl ⟨x, h, rfl⟩
      · exact .inr ⟨_, h', (e₁ x h).symm⟩
    · rcases c₂ y with h | ⟨h, h'⟩
      · exact .inr ⟨y, h, rfl⟩
      · exact .inl ⟨_, h', (e₂ y h).symm⟩
  have hSc : IsCompact S := hS ▸ (hK₁.image hf₁).union (hK₂.image hf₂)
  let s₁ : X₁ → S := fun x ↦ ⟨f₁ x, .inl (mem_range_self x)⟩
  let s₂ : X₂ → S := fun y ↦ ⟨f₂ y, .inr (mem_range_self y)⟩
  have hs₁ : Continuous s₁ := hf₁.subtype_mk _
  have hs₂ : Continuous s₂ := hf₂.subtype_mk _
  have r₁ : range s₁ = {p | p.1.1 ≠ OnePoint.infty} := by
    ext p
    constructor
    · rintro ⟨x, rfl⟩
      exact OnePoint.coe_ne_infty x
    · intro hp
      obtain ⟨p, ⟨x, rfl⟩ | ⟨y, rfl⟩⟩ := p
      · exact ⟨x, rfl⟩
      · by_cases hy : y ∈ φ.target
        · exact ⟨φ.symm y, Subtype.ext (e₂ y hy).symm⟩
        · exact absurd (extendInfty_of_notMem φ.symm hy) hp
  have r₂ : range s₂ = {p | p.1.2 ≠ OnePoint.infty} := by
    ext p
    constructor
    · rintro ⟨x, rfl⟩
      exact OnePoint.coe_ne_infty x
    · intro hp
      obtain ⟨p, ⟨x, rfl⟩ | ⟨y, rfl⟩⟩ := p
      · by_cases hx : x ∈ φ.source
        · exact ⟨φ x, Subtype.ext (e₁ x hx).symm⟩
        · exact absurd (extendInfty_of_notMem φ hx) hp
      · exact ⟨y, rfl⟩
  refine ⟨S, inferInstance, s₁, s₂, inferInstance, isCompact_iff_compactSpace.1 hSc, ⟨?_, ?_⟩,
    ⟨?_, ?_⟩, ?_, fun x y ↦ ⟨fun h ↦ ?_, ?_⟩⟩
  · exact IsEmbedding.of_comp hs₁ (continuous_fst.comp continuous_subtype_val)
      OnePoint.isOpenEmbedding_coe.isEmbedding
  · rw [r₁]
    exact (isOpen_compl_singleton (x := (OnePoint.infty : OnePoint X₁))).preimage
      (continuous_fst.comp continuous_subtype_val)
  · exact IsEmbedding.of_comp hs₂ (continuous_snd.comp continuous_subtype_val)
      OnePoint.isOpenEmbedding_coe.isEmbedding
  · rw [r₂]
    exact (isOpen_compl_singleton (x := (OnePoint.infty : OnePoint X₂))).preimage
      (continuous_snd.comp continuous_subtype_val)
  · rintro ⟨p, ⟨x, rfl⟩ | ⟨y, rfl⟩⟩
    · exact .inl ⟨x, rfl⟩
    · exact .inr ⟨y, rfl⟩
  · have h' : extendInfty φ x = y := congrArg (fun p : S ↦ p.1.2) h
    by_cases hx : x ∈ φ.source
    · exact ⟨hx, OnePoint.coe_injective ((extendInfty_of_mem φ hx).symm.trans h')⟩
    · exact absurd ((extendInfty_of_notMem φ hx).symm.trans h').symm (OnePoint.coe_ne_infty y)
  · rintro ⟨hx, rfl⟩
    exact Subtype.ext (e₁ x hx)

end Topology

section Smooth

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X₁ X₂ Y : Type} [TopologicalSpace X₁] [TopologicalSpace X₂] [TopologicalSpace Y]
  [ChartedSpace E X₁] [ChartedSpace E X₂] [IsManifold 𝓘(ℝ, E) ∞ X₁] [IsManifold 𝓘(ℝ, E) ∞ X₂]

/-- The two pieces as a family of spaces. -/
abbrev PieceOf (X₁ X₂ : Type) (b : Bool) : Type := cond b X₁ X₂

/-- **The smooth structure of a union of two open submanifolds.** -/
theorem exists_chartedSpace_of_openCover (φ : OpenPartialHomeomorph X₁ X₂)
    (hφ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ φ φ.source)
    (hφ' : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ φ.symm φ.target) {s₁ : X₁ → Y} {s₂ : X₂ → Y}
    (h₁ : IsOpenEmbedding s₁) (h₂ : IsOpenEmbedding s₂) (hc : ∀ z, z ∈ range s₁ ∨ z ∈ range s₂)
    (hs : ∀ x y, s₁ x = s₂ y ↔ x ∈ φ.source ∧ φ x = y) :
    ∃ _ : ChartedSpace E Y, IsManifold 𝓘(ℝ, E) ∞ Y ∧ IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ s₁ ∧
      IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ s₂ := by
  let _ : ∀ b, TopologicalSpace (PieceOf X₁ X₂ b) := fun b ↦ match b with
    | true => ‹TopologicalSpace X₁›
    | false => ‹TopologicalSpace X₂›
  let _ : ∀ b, ChartedSpace E (PieceOf X₁ X₂ b) := fun b ↦ match b with
    | true => ‹ChartedSpace E X₁›
    | false => ‹ChartedSpace E X₂›
  have : ∀ b, IsManifold 𝓘(ℝ, E) ∞ (PieceOf X₁ X₂ b) := fun b ↦ match b with
    | true => ‹IsManifold 𝓘(ℝ, E) ∞ X₁›
    | false => ‹IsManifold 𝓘(ℝ, E) ∞ X₂›
  let f : ∀ b, PieceOf X₁ X₂ b → Y := fun b ↦ match b with
    | true => s₁
    | false => s₂
  have hf : ∀ b, IsOpenEmbedding (f b) := fun b ↦ match b with
    | true => h₁
    | false => h₂
  have hcov : ∀ z, ∃ b y, f b y = z := fun z ↦
    (hc z).elim (fun ⟨x, hx⟩ ↦ ⟨true, x, hx⟩) fun ⟨y, hy⟩ ↦ ⟨false, y, hy⟩
  have hdeck : ∀ (b c : Bool) (x : PieceOf X₁ X₂ b) (y : PieceOf X₁ X₂ c), f b x = f c y →
      ∃ T : PieceOf X₁ X₂ b → PieceOf X₁ X₂ c, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ T x ∧
        f c ∘ T =ᶠ[𝓝 x] f b := by
    intro b c x y hxy
    match b, c, x, y, hxy with
    | true, true, _, _, _ => exact ⟨id, contMDiffAt_id, .rfl⟩
    | false, false, _, _, _ => exact ⟨id, contMDiffAt_id, .rfl⟩
    | true, false, x, y, hxy =>
      obtain ⟨hx, -⟩ := (hs x y).1 hxy
      refine ⟨φ, (hφ x hx).contMDiffAt (φ.open_source.mem_nhds hx), ?_⟩
      filter_upwards [φ.open_source.mem_nhds hx] with z hz
      exact ((hs z _).2 ⟨hz, rfl⟩).symm
    | false, true, x, y, hxy =>
      obtain ⟨hy, hyx⟩ := (hs y x).1 hxy.symm
      have hx : x ∈ φ.target := hyx ▸ φ.map_source hy
      refine ⟨φ.symm, (hφ' x hx).contMDiffAt (φ.open_target.mem_nhds hx), ?_⟩
      filter_upwards [φ.open_target.mem_nhds hx] with z hz
      exact (hs _ z).2 ⟨φ.map_target hz, φ.right_inv hz⟩
  exact ⟨chartedSpaceOfIsOpenEmbedding hf hcov, isManifold_chartedSpaceOfIsOpenEmbedding hf hcov
    hdeck, isLocalDiffeomorph_chartedSpaceOfIsOpenEmbedding hf hcov hdeck true,
    isLocalDiffeomorph_chartedSpaceOfIsOpenEmbedding hf hcov hdeck false⟩

end Smooth

end TopComb
