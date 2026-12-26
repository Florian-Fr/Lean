module

public import TopComb.FixedSetClosing.EndSums
public import TopComb.FramedManifolds.AcyclicFibre

@[expose] public section

/-!
# The union of two manifolds along their cylindrical ends

Let `N₁` and `N₂` be manifolds with cylindrical ends `c₁`, `c₂` over the same closed manifold `S`.
The identification of `c₁(-t, a)` with `c₂(t, a)` gives a closed manifold `C`
(`TopComb.FixedSetClosing.IsCylinderEnd.exists_isClosedUnion`). By excision `Hⁱ(C, N₁)` is
isomorphic to the cohomology of `N₂` relative to its end.
-/

noncomputable section

open Set Function Filter Topology Manifold TauCeti

open TopComb.FramedManifolds

open scoped ContDiff Manifold

namespace TopComb.FixedSetClosing

variable {d : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {N₁ N₂ S C : Type} [TopologicalSpace N₁] [ChartedSpace E N₁] [TopologicalSpace N₂]
  [ChartedSpace E N₂] [TopologicalSpace S] [ChartedSpace (Euc d) S] [TopologicalSpace C]
  [ChartedSpace E C]

variable (E) in
/-- **The manifold `C` is the union** of the open subsets `s₁(N₁)` and `s₂(N₂)`, which intersect in
the ends `c₁` and `c₂`: the points `c₁(-t, a)` and `c₂(t, a)` are identified. -/
structure IsClosedUnion (c₁ : ℝ × S → N₁) (c₂ : ℝ × S → N₂) (s₁ : N₁ → C) (s₂ : N₂ → C) :
    Prop where
  isLocalDiffeomorph₁ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ s₁
  isLocalDiffeomorph₂ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ s₂
  injective₁ : Injective s₁
  injective₂ : Injective s₂
  glue : ∀ t a, s₁ (c₁ (-t, a)) = s₂ (c₂ (t, a))
  mem_of_eq : ∀ x y, s₁ x = s₂ y → y ∈ range c₂
  cover : ∀ z, z ∈ range s₁ ∨ z ∈ range s₂

variable {c₁ : ℝ × S → N₁} {c₂ : ℝ × S → N₂} {H₁ : N₁ → ℝ} {H₂ : N₂ → ℝ}

/-- **The union exists.** -/
theorem IsCylinderEnd.exists_isClosedUnion [T2Space N₁] [T2Space N₂] [IsManifold 𝓘(ℝ, E) ∞ N₁]
    [IsManifold 𝓘(ℝ, E) ∞ N₂] [CompactSpace S] [Nonempty S] (h₁ : IsCylinderEnd d E c₁ H₁)
    (h₂ : IsCylinderEnd d E c₂ H₂) :
    ∃ (C : Type) (_ : TopologicalSpace C) (_ : ChartedSpace E C) (_ : T2Space C)
      (_ : IsManifold 𝓘(ℝ, E) ∞ C) (_ : CompactSpace C) (s₁ : N₁ → C) (s₂ : N₂ → C),
      IsClosedUnion E c₁ c₂ s₁ s₂ := by
  classical
  have o₁ := h₁.isOpenEmbedding
  have o₂ := h₂.isOpenEmbedding
  obtain ⟨a₀⟩ := (inferInstance : Nonempty S)
  have : Nonempty N₁ := ⟨c₁ (0, a₀)⟩
  have : Nonempty N₂ := ⟨c₂ (0, a₀)⟩
  let f : N₂ → N₁ := fun y ↦ if h : ∃ q, c₂ q = y then c₁ (-h.choose.1, h.choose.2) else c₁ (0, a₀)
  have hf : ∀ q, f (c₂ q) = c₁ (-q.1, q.2) := fun q ↦ by
    have h : ∃ q', c₂ q' = c₂ q := ⟨q, rfl⟩
    refine (dite_eq_left h).trans ?_
    rw [h₂.injective h.choose_spec]
  have hcl : ∀ x ∈ (univ : Set N₁), ∀ p, (x, p) ∈ closure ((fun q ↦ (f q, q)) '' range c₂) →
      p ∈ range c₂ := fun x _ p hp ↦ by
    let K : Set (ℝ × S) := Icc (-(H₁ x + 1)) 3 ×ˢ univ
    have hK : IsCompact K := isCompact_Icc.prod isCompact_univ
    by_contra hpc
    have h3 : H₂ p < 3 := (h₂.notMem_range hpc).trans_lt (by norm_num)
    have h4 : IsOpen {z : N₁ × N₂ | H₁ z.1 < H₁ x + 1 ∧ H₂ z.2 < 3 ∧ z.2 ∉ c₂ '' K} := by
      refine (isOpen_lt (h₁.continuous.comp continuous_fst) continuous_const).inter
        ((isOpen_lt (h₂.continuous.comp continuous_snd) continuous_const).inter
          ((hK.image o₂.continuous).isClosed.isOpen_compl.preimage continuous_snd))
    obtain ⟨_, ⟨h5, h6, h7⟩, _, ⟨q, rfl⟩, rfl⟩ := mem_closure_iff.1 hp _ h4
      ⟨lt_add_one _, h3, fun h ↦ hpc (image_subset_range _ _ h)⟩
    refine h7 ⟨q, ⟨⟨?_, ?_⟩, mem_univ _⟩, rfl⟩
    · have h8 : H₁ (f (c₂ q)) < H₁ x + 1 := h5
      rw [hf, h₁.height_apply] at h8
      linarith [(le_max_left (-q.1) (-3)).trans_lt h8]
    · have h8 : H₂ (c₂ q) < 3 := h6
      rw [h₂.height_apply] at h8
      exact ((le_max_left _ _).trans_lt h8).le
  obtain ⟨C, _, _, s₁, s₂, _, _, h⟩ := exists_isOpenGluing (E := E) (f := f) isOpen_univ
    o₂.isOpen_range (mapsTo_univ _ _) (fun _ ⟨q, hq⟩ _ ⟨q', hq'⟩ hqq' ↦ by
      subst hq hq'
      rw [hf, hf] at hqq'
      have h3 := h₁.injective hqq'
      exact congrArg c₂ (Prod.ext (neg_injective (Prod.ext_iff.1 h3).1) (Prod.ext_iff.1 h3).2))
    (fun _ ⟨q, hq⟩ ↦ by
      subst hq
      refine IsLocalDiffeomorphAt.of_comp_right (f := f) ?_ (h₂.isLocalDiffeomorph q)
      have h3 : IsLocalDiffeomorph 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ fun t : ℝ ↦ -t :=
        (ContinuousLinearEquiv.neg ℝ (M := ℝ)).toDiffeomorph.isLocalDiffeomorph
      refine isLocalDiffeomorphAt_congr (((h3.prodMap
        (Diffeomorph.refl (𝓡 d) S ∞).isLocalDiffeomorph) q).comp (hg := h₁.isLocalDiffeomorph _)) ?_
      exact .of_forall fun q ↦ hf q) hcl
  have hd₁ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ s₁ := fun x ↦
    h.isLocalDiffeomorphAt₁ x (mem_univ x)
  have hglue : ∀ t a, s₁ (c₁ (-t, a)) = s₂ (c₂ (t, a)) := fun t a ↦ by
    rw [← h.glue _ (mem_range_self _), hf]
  have hcover : ∀ z, z ∈ range s₁ ∨ z ∈ range s₂ := fun z ↦
    (h.cover z).imp_left fun ⟨x, _, hx⟩ ↦ ⟨x, hx⟩
  refine ⟨C, inferInstance, inferInstance, inferInstance, inferInstance, ⟨?_⟩, s₁, s₂, hd₁,
    h.isLocalDiffeomorph₂, injOn_univ.1 h.injOn₁, h.injective₂, hglue,
    fun x y hxy ↦ h.mem_of_eq x (mem_univ x) y hxy, hcover⟩
  have h3 := ((h₁.isCompact 0).image hd₁.contMDiff.continuous).union
    ((h₂.isCompact 0).image h.isLocalDiffeomorph₂.contMDiff.continuous)
  convert h3
  symm
  have hle : ∀ t : ℝ, t ≤ 0 → max t (-3) ≤ 0 := fun t ht ↦ max_le ht (by norm_num)
  refine eq_univ_of_forall fun z ↦ ?_
  rcases hcover z with ⟨x, rfl⟩ | ⟨y, rfl⟩
  · by_cases hx : H₁ x ≤ 0
    · exact mem_union_left _ ⟨x, hx, rfl⟩
    · obtain ⟨q, rfl⟩ := h₁.exists_of_lt x (by linarith)
      have h4 := hglue (-q.1) q.2
      rw [neg_neg] at h4
      refine mem_union_right _ ⟨_, ?_, h4.symm⟩
      rw [h₁.height_apply, max_le_iff] at hx
      change H₂ _ ≤ 0
      rw [h₂.height_apply]
      exact hle _ (by by_contra h5; exact hx ⟨by linarith, by norm_num⟩)
  · by_cases hx : H₂ y ≤ 0
    · exact mem_union_right _ ⟨y, hx, rfl⟩
    · obtain ⟨q, rfl⟩ := h₂.exists_of_lt y (by linarith)
      refine mem_union_left _ ⟨_, ?_, hglue q.1 q.2⟩
      rw [h₂.height_apply, max_le_iff] at hx
      change H₁ _ ≤ 0
      rw [h₁.height_apply]
      exact hle _ (by by_contra h5; exact hx ⟨by linarith, by norm_num⟩)

namespace IsClosedUnion

variable {s₁ : N₁ → C} {s₂ : N₂ → C} (h : IsClosedUnion E c₁ c₂ s₁ s₂)

include h

omit [TopologicalSpace S] in
theorem isOpenEmbedding₁ : IsOpenEmbedding s₁ :=
  h.isLocalDiffeomorph₁.isLocalHomeomorph.isOpenEmbedding_of_injective h.injective₁

omit [TopologicalSpace S] in
theorem isOpenEmbedding₂ : IsOpenEmbedding s₂ :=
  h.isLocalDiffeomorph₂.isLocalHomeomorph.isOpenEmbedding_of_injective h.injective₂

omit [TopologicalSpace S] in
theorem connectedSpace [Nonempty S] [ConnectedSpace N₁] [ConnectedSpace N₂] : ConnectedSpace C := by
  obtain ⟨a⟩ := (inferInstance : Nonempty S)
  have h1 : IsPreconnected (range s₁ ∪ range s₂) := (isPreconnected_range
    h.isOpenEmbedding₁.continuous).union _ ⟨c₁ (-0, a), rfl⟩ ⟨c₂ (0, a), (h.glue 0 a).symm⟩
      (isPreconnected_range h.isOpenEmbedding₂.continuous)
  rw [show range s₁ ∪ range s₂ = univ from eq_univ_of_forall h.cover] at h1
  have h1 : PreconnectedSpace C := ⟨h1⟩
  exact { toPreconnectedSpace := h1, toNonempty := ⟨s₁ (c₁ (0, a))⟩ }

omit [TopologicalSpace S] in
/-- **Excision**: `Hⁱ(C, N₁)` is the cohomology of `N₂` relative to its end. -/
theorem subsingleton_pairH {k : Type} [CommRing k] {n : ℕ}
    (hN : Subsingleton (PairH k N₂ (range c₂) n)) : Subsingleton (PairH k C (range s₁) n) := by
  have h1 : MapsTo (⟨s₂, h.isOpenEmbedding₂.continuous⟩ : C(N₂, C)) (range c₂) (range s₁)ᶜᶜ := by
    rw [compl_compl]
    rintro _ ⟨⟨t, a⟩, rfl⟩
    exact ⟨_, h.glue t a⟩
  have h2 := bijective_pairPull_of_isOpenEmbedding (k := k)
    (e := ⟨s₂, h.isOpenEmbedding₂.continuous⟩) h.isOpenEmbedding₂
    h.isOpenEmbedding₁.isOpen_range.isClosed_compl (fun z hz ↦ (h.cover z).resolve_left hz) h1
    (fun x hx ↦ by
      obtain ⟨y, hy⟩ := not_notMem.1 hx
      exact h.mem_of_eq y x hy) n
  have h3 := h2.1.subsingleton
  rwa [compl_compl] at h3

end IsClosedUnion

end TopComb.FixedSetClosing
