module

public import TopComb.FiniteOrder.DetectedPoints

@[expose] public section

/-!
# Homology classes in a connected sum with a closed manifold

Let `M # N` be the connected sum of a manifold `M` with a closed connected oriented manifold `N` of
dimension `d + 1`, along two balls `e₁` and `e₂`. A class of `H_d(M ∖ e₁(0); ℤ)` which vanishes in
`M` vanishes in `M # N`: it comes from a multiple of the class of a sphere around `e₁(0)`, and this
sphere bounds the complement of the ball `e₂` in `N`.

* `TopComb.FiniteOrder.homMap_compl_eq_zero`: `H_d(N ∖ y; ℤ) → H_d(N; ℤ)` is injective;
* `TopComb.FiniteOrder.homMap_inl_eq_zero`: the statement for connected sums.
-/

noncomputable section

open Set Function Topology TauCeti Module TopologicalSpace Metric CategoryTheory
open TauCeti.ConnectedSum EuclideanGeometry
open TopComb.FramedManifolds TopComb.FramedSurgery TopComb.InvolutionInvariant

namespace TopComb.FiniteOrder

/-- The homology of a contractible space vanishes in positive degrees. -/
theorem homology_eq_zero_of_contractible {X : Type} [TopologicalSpace X] [ContractibleSpace X]
    {n : ℕ} (hn : n ≠ 0) (u : AbsHomology X n) : u = 0 :=
  (ModuleCat.subsingleton_of_isZero
    (isZero_singularHomologyFunctor_of_contractibleSpace intObj (TopCat.of X) hn)).elim _ _

variable {E M N : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [T2Space M] [TopologicalSpace N] [T2Space N] {d : ℕ}

omit [InnerProductSpace ℝ E] in
/-- **The homology of a punctured closed manifold.** For a closed connected oriented manifold `N` of
dimension `d + 1` the map `H_d(N ∖ y; ℤ) → H_d(N; ℤ)` is injective. -/
theorem homMap_compl_eq_zero [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompactSpace N]
    [ChartedSpace E N] (O : HomologicalOrientation N E (d + 1)) (hn : finrank ℝ E = d + 1) (y : N)
    (z : AbsHomology ({y}ᶜ : Set N) d)
    (hz : homMap (ContinuousMap.subtypeVal ({y}ᶜ : Set N)) d z = 0) : z = 0 := by
  have he := (TopPair.ofSubset (X := TopCat.of N) {y}ᶜ).singularHomology_exact_subspace
    intObj (d + 1) d
  obtain ⟨w, rfl⟩ := (ShortComplex.moduleCat_exact_iff _).1 he z hz
  obtain ⟨c, rfl⟩ := (isLocalOrientation_iff _ _ _).1 (O y).property w
  have h1 := O.singularHomologyToLocalHomology_fundamentalClass hn y
  rw [singularHomologyToLocalHomology_eq_singularHomologyπ] at h1
  have h2 := ConcreteCategory.congr_hom ((TopPair.ofSubset (X := TopCat.of N)
    {y}ᶜ).singularHomologyπ_comp_singularHomologyδ intObj (d + 1) d) (O.fundamentalClass hn)
  refine (map_zsmul _ c _).trans ?_
  rw [← h1]
  exact (congrArg (c • ·) h2).trans (zsmul_zero c)

/-- **Classes that die in a connected sum.** Let `b : S → M ∖ e₁(0)` be a map and `u ∈ H_d(S; ℤ)` a
class with the image zero in `H_d(M; ℤ)`, `d > 0`. If `N` is a closed oriented manifold of dimension
`d + 1`, then the image of `u` in `H_d(M # N; ℤ)` is zero. -/
theorem homMap_inl_eq_zero {S : Type} [TopologicalSpace S] [CompactSpace N] [ChartedSpace E N]
    (O : HomologicalOrientation N E (d + 1)) (hn : finrank ℝ E = d + 1) (hd : d ≠ 0)
    {e₁ : E → M} {e₂ : E → N} (h₁ : IsOpenEmbedding e₁) (h₂ : IsOpenEmbedding e₂)
    {b : C(S, M)} (hb : ∀ y, b y ∈ puncture e₁) {i : C(S, ConnectedSum e₁ e₂)}
    (hi : ∀ y, i y = inl e₁ e₂ ⟨b y, hb y⟩) (u : AbsHomology S d) (hu : homMap b d u = 0) :
    homMap i d u = 0 := by
  let a : C(S, ({e₁ 0}ᶜ : Set M)) := ⟨fun y ↦ ⟨b y, mem_puncture.1 (hb y)⟩,
    b.continuous.subtype_mk _⟩
  let U : Set M := {e₁ 0}ᶜ
  let V : Set M := range e₁
  have hUV : U ∪ V = univ := eq_univ_of_forall fun x ↦
    (em (x = e₁ 0)).symm.imp id fun h ↦ ⟨0, h.symm⟩
  obtain ⟨z, hz⟩ := exists_inter_of_eq_zero (U := U) (V := V) isOpen_compl_singleton
    h₁.isOpen_range hUV (homMap a d u) ((homMap_comp _ _ _ _).symm.trans hu)
  let η : C((U ∩ V : Set M), E) := (h₁.isEmbedding.toHomeomorph.symm : C(V, E)).comp
    (ContinuousMap.inclusion inter_subset_right)
  have hη : ∀ x, e₁ (η x) = x := fun x ↦
    congrArg Subtype.val (h₁.isEmbedding.toHomeomorph.apply_symm_apply ⟨x, x.2.2⟩)
  have hη₀ : ∀ x, η x ≠ 0 := fun x h ↦ x.2.1 (by rw [← hη x, h]; rfl)
  let ι : C((U ∩ V : Set M), E) := ⟨fun x ↦ inversion 0 1 (η x),
    continuous_const.inversion continuous_const η.continuous hη₀⟩
  have hι : ∀ x, e₂ (ι x) ∈ ({e₂ 0}ᶜ : Set N) := fun x h ↦
    inversion_ne_zero (hη₀ x) (h₂.injective h)
  let ρ : C((U ∩ V : Set M), ({e₂ 0}ᶜ : Set N)) :=
    ⟨fun x ↦ ⟨e₂ (ι x), hι x⟩, (h₂.continuous.comp ι.continuous).subtype_mk _⟩
  have h3 : homMap ρ d z = 0 := by
    refine homMap_compl_eq_zero O hn (e₂ 0) _ ((homMap_comp _ _ _ _).symm.trans ?_)
    refine (homMap_comp (⟨e₂, h₂.continuous⟩ : C(E, N)) ι d z).trans ?_
    rw [homology_eq_zero_of_contractible hd (homMap ι d z), map_zero]
  let i₁ : C(({e₁ 0}ᶜ : Set M), ConnectedSum e₁ e₂) := ⟨fun x ↦ inl e₁ e₂ ⟨x, mem_puncture.2 x.2⟩,
    (continuous_inl e₁ e₂).comp (continuous_subtype_val.subtype_mk _)⟩
  let i₂ : C(({e₂ 0}ᶜ : Set N), ConnectedSum e₁ e₂) := ⟨fun y ↦ inr e₁ e₂ ⟨y, mem_puncture.2 y.2⟩,
    (continuous_inr e₁ e₂).comp (continuous_subtype_val.subtype_mk _)⟩
  have h4 : i₁.comp (ContinuousMap.inclusion inter_subset_left) = i₂.comp ρ :=
    ContinuousMap.ext fun x ↦ (inl_eq_inr_iff h₁.injective h₂.injective).2 ⟨η x, hη₀ x, hη x, rfl⟩
  rw [show i = i₁.comp a from ContinuousMap.ext hi]
  refine (homMap_comp i₁ a d u).trans ?_
  rw [← hz]
  refine (homMap_comp i₁ _ d z).symm.trans ?_
  rw [h4, homMap_comp, h3, map_zero]

end TopComb.FiniteOrder
