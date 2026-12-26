module

public import TopComb.InvolutionSignature.FinitePieces
public import TopComb.InvolutionSignature.FiniteSums
public import TopComb.InvolutionSignature.OrientationCoverIndex
public import TopComb.NormalFieldCuts.FiniteDimension
public import TopComb.OddFunctionTubes.InvolutionCut

/-!
# The tube over an open part of the critical set

Let `Y` be a compact subset of a Euclidean space `V` with a family `Q` of projections, and let `e`
be a tube of `Y` in the sense of `TopComb.OddFunctionTubes.IsTubeOf`: an open embedding of the pairs
`(u, w)` of vectors of the bundle `ν` of the images of `Q`, for `|u|² + |w|² < 4 S`. For a subset
`Z ⊆ Y` that is open in `Y` the restriction to the points over `Z` is an open embedding of
`TopComb.InvolutionSignature.doubleTube` (`TopComb.NormalFieldCuts.partEmbedding`). It carries the
exchange of `u` and `w` to the involution (`partEmbedding_tubeSwap`), and the preimage of the set
`low` of the cut data is a lower set (`isLowerSet_preimage_low`).

The rank of `ν` over `Z` may be `0`; in this case the tube is `Z`.

The cohomology of a tube relative to a lower set is finite-dimensional
(`TopComb.NormalFieldCuts.finiteDimensional_pairH_tube`), for bundles of even rank that need not be
orientable.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Module Function TauCeti
open TopComb.OddFunctionTubes TopComb.InvolutionSignature TopComb.FramedManifolds
open TopComb.OrientationCovers

open scoped ContDiff InnerProductSpace

namespace TopComb.NormalFieldCuts

section Points

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {Y Z : Set V}
  {Q : V → V →L[ℝ] V} {ρ : ℝ}

/-- The restriction of a family of operators to a subset, as a map. -/
def restrictProj (hQ : ContinuousOn Q Y) (hZ : Z ⊆ Y) : C(Z, V →L[ℝ] V) :=
  ⟨fun z => Q z, (hQ.mono hZ).domRestrict⟩

variable (hQ : ContinuousOn Q Y) (hZ : Z ⊆ Y)

/-- The point `(y, u, w)` of the total space over `Y`, for a point of the tube over `Z ⊆ Y`. -/
def partPoint (z : doubleTube (restrictProj hQ hZ) ρ) : totalSpace Y Q :=
  ⟨(z.1.1, z.1.2.1, z.1.2.2), hZ z.1.1.2, z.2.1, z.2.2.1⟩

theorem fstSq_add_sndSq_partPoint (z : doubleTube (restrictProj hQ hZ) ρ) :
    fstSq (partPoint hQ hZ z) + sndSq (partPoint hQ hZ z) < ρ ^ 2 := z.2.2.2

/-- The tube over a relatively open subset is an open subset of the total space. -/
theorem isOpenEmbedding_partPoint {G : Set V} (hG : IsOpen G) (hZG : Z = Y ∩ G) :
    IsOpenEmbedding (partPoint hQ hZ : doubleTube (restrictProj hQ hZ) ρ → _) := by
  let O : Set (totalSpace Y Q) := {p | normSqTotal p < ρ ^ 2 ∧ p.1.1 ∈ G}
  have hO : IsOpen O := (isOpen_ballBundle ρ).inter (hG.preimage (by fun_prop))
  let h : doubleTube (restrictProj hQ hZ) ρ ≃ₜ O :=
    { toFun := fun z => ⟨partPoint hQ hZ z, z.2.2.2, (hZG.subset z.1.1.2).2⟩
      invFun := fun p => ⟨(⟨p.1.1.1, hZG.superset ⟨p.1.2.1, p.2.2⟩⟩, p.1.1.2.1, p.1.1.2.2),
        p.1.2.2.1, p.1.2.2.2, p.2.1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by
        unfold partPoint
        fun_prop
      continuous_invFun := by fun_prop }
  exact hO.isOpenEmbedding_subtypeVal.comp h.isOpenEmbedding

end Points

section Embedding

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {Y Z : Set V}
  {Q : V → V →L[ℝ] V} (hQ : ContinuousOn Q Y) (hZ : Z ⊆ Y) {X : Type} [TopologicalSpace X]
  {T : X → X} {f : X → ℝ} {S : ℝ} {e : totalSpace Y Q → X}
  (ht : IsTubeOf T f fstSq sndSq shrinkTotal swapTotal e S)
include ht

theorem partPoint_lt (z : doubleTube (restrictProj hQ hZ) (√S)) :
    fstSq (partPoint hQ hZ z) + sndSq (partPoint hQ hZ z) < S :=
  (fstSq_add_sndSq_partPoint hQ hZ z).trans_eq (Real.sq_sqrt ht.pos.le)

/-- **The tube over** `Z ⊆ Y`: the map `(y, u, w) ↦ e(y, u, w)` for `y ∈ Z`, `|u|² + |w|² < S`. -/
def partEmbedding : C(doubleTube (restrictProj hQ hZ) (√S), X) :=
  ⟨fun z => e (partPoint hQ hZ z), continuousOn_univ.1 (ht.continuousOn.comp
    (Continuous.continuousOn (by unfold partPoint; fun_prop)) fun z _ => by
      have := partPoint_lt hQ hZ ht z
      have := ht.pos
      change _ < 4 * S
      linarith)⟩

theorem isOpenEmbedding_partEmbedding {G : Set V} (hG : IsOpen G) (hZG : Z = Y ∩ G) :
    IsOpenEmbedding (partEmbedding hQ hZ ht) := by
  have hι := isOpenEmbedding_partPoint (ρ := √S) hQ hZ hG hZG
  have h (z : doubleTube (restrictProj hQ hZ) (√S)) :
      fstSq (partPoint hQ hZ z) + sndSq (partPoint hQ hZ z) < 4 * S := by
    have := partPoint_lt hQ hZ ht z
    have := ht.pos
    linarith
  refine .of_continuous_injective_isOpenMap (partEmbedding hQ hZ ht).continuous
    (fun z z' hz => hι.injective (ht.injOn (h z) (h z') hz)) fun O hO => ?_
  have h₁ := ht.isOpen_image (partPoint hQ hZ '' O) (by rintro _ ⟨z, -, rfl⟩; exact h z)
    (hι.isOpenMap O hO)
  rwa [image_image] at h₁

theorem mem_range_partEmbedding {x : X} : x ∈ range (partEmbedding hQ hZ ht) ↔
    ∃ p : totalSpace Y Q, fstSq p + sndSq p < S ∧ p.1.1 ∈ Z ∧ e p = x := by
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨_, partPoint_lt hQ hZ ht z, z.1.1.2, rfl⟩
  · rintro ⟨p, hp, hpZ, rfl⟩
    exact ⟨⟨(⟨p.1.1, hpZ⟩, p.1.2.1, p.1.2.2), p.2.2.1, p.2.2.2,
      lt_of_lt_of_eq hp (Real.sq_sqrt ht.pos.le).symm⟩, rfl⟩

/-- The tubes over the parts of `Y` cover the tube over `Y`. -/
theorem iUnion_range_partEmbedding {I : Type*} {Z : I → Set V} (hZ : ∀ i, Z i ⊆ Y)
    (hc : ⋃ i, Z i = Y) : ⋃ i, range (partEmbedding hQ (hZ i) ht) = {x | ht.level x < S} := by
  rw [ht.setOf_level_lt]
  ext x
  rw [mem_iUnion]
  constructor
  · rintro ⟨i, hx⟩
    obtain ⟨p, hp, -, rfl⟩ := (mem_range_partEmbedding hQ (hZ i) ht).1 hx
    exact ⟨p, hp, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hc.superset p.2.1)
    exact ⟨i, (mem_range_partEmbedding hQ (hZ i) ht).2 ⟨p, hp, hi, rfl⟩⟩

/-- The tubes over disjoint parts of `Y` are disjoint. -/
theorem disjoint_range_partEmbedding {Z' : Set V} (hZ' : Z' ⊆ Y) (hd : Disjoint Z Z') :
    Disjoint (range (partEmbedding hQ hZ ht)) (range (partEmbedding hQ hZ' ht)) := by
  refine Set.disjoint_left.2 fun x hx hx' => ?_
  obtain ⟨p, hp, hpZ, rfl⟩ := (mem_range_partEmbedding hQ hZ ht).1 hx
  obtain ⟨p', hp', hpZ', h⟩ := (mem_range_partEmbedding hQ hZ' ht).1 hx'
  have hS := ht.pos
  have h1 : p' = p := ht.injOn (show _ < 4 * S by linarith) (show _ < 4 * S by linarith) h
  rw [h1] at hpZ'
  exact Set.disjoint_left.1 hd hpZ hpZ'

theorem partEmbedding_tubeSwap (z) :
    partEmbedding hQ hZ ht (tubeSwap _ _ z) = T (partEmbedding hQ hZ ht z) :=
  ht.apply_swap (partPoint hQ hZ z) (by
    have := partPoint_lt hQ hZ ht z
    have := ht.pos
    linarith)

/-- **The set** `low` **in the tube** is a lower set. -/
theorem isLowerSet_preimage_low {r : X → ℝ} {a δ : ℝ}
    (hr : ∀ p, fstSq p + sndSq p < 4 * S → r (e p) < a) (hδ : 0 < δ) (hδS : 8 * δ < S) :
    InvolutionSignature.IsLowerSet (partEmbedding hQ hZ ht ⁻¹' ht.low r a δ) := by
  have hS := ht.pos
  have h (z : doubleTube (restrictProj hQ hZ) (√S)) :
      fstSq (partPoint hQ hZ z) + sndSq (partPoint hQ hZ z) < 2 * S := by
    have := partPoint_lt hQ hZ ht z
    linarith
  constructor
  · intro z hz h₀
    have h₁ : 0 < ‖z.1.2.1‖ ^ 2 := ht.fst_pos_of_mem_low hr hδ (h z) hz
    rw [h₀, norm_zero, zero_pow two_ne_zero] at h₁
    exact lt_irrefl _ h₁
  · intro z hz t ht₀ ht₁ hzt
    refine ht.mem_low_of_le hr (h z) (h _) le_rfl ?_ hz
    change ‖t • z.1.2.2‖ ^ 2 ≤ ‖z.1.2.2‖ ^ 2
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    rw [norm_smul, Real.norm_of_nonneg ht₀]
    exact mul_le_of_le_one_left (norm_nonneg _) ht₁
  · intro y u hu hz s hs hsu
    refine ht.mem_low_of_le hr (h ⟨_, hu⟩) (h _) ?_ le_rfl hz
    change ‖u‖ ^ 2 ≤ ‖s • u‖ ^ 2
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    rw [norm_smul, Real.norm_of_nonneg (zero_le_one.trans hs)]
    exact le_mul_of_one_le_left (norm_nonneg _) hs
  · refine ⟨√(S / 2), Real.sqrt_pos.2 (by linarith), Real.sqrt_lt_sqrt (by linarith) (by linarith),
      fun y u hu hη => ?_⟩
    have h₁ : S / 2 ≤ ‖u‖ ^ 2 := by
      have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hη 2
      rwa [Real.sq_sqrt (by linarith)] at this
    have h₂ : ‖u‖ ^ 2 + ‖(0 : V)‖ ^ 2 < 2 * S := h ⟨_, hu⟩
    rw [norm_zero, zero_pow two_ne_zero, add_zero] at h₂
    refine ht.mem_low_of_snd_eq_zero hr hδ (p := partPoint hQ hZ ⟨(y, u, 0), hu⟩) h₂ ?_ ?_
    · change ‖(0 : V)‖ ^ 2 = 0
      rw [norm_zero, zero_pow two_ne_zero]
    · change 8 * δ < 3 * ‖u‖ ^ 2
      linarith

end Embedding

section FiniteDimension

/-- A lower set of a tube of rank `0` is empty. -/
theorem lowerSet_eq_empty {Y V : Type} [TopologicalSpace Y] [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] {Q : C(Y, V →L[ℝ] V)} {ρ : ℝ}
    (hr : ∀ y, finrank ℝ (Q y : V →ₗ[ℝ] V).range = 0)
    {U : Set (doubleTube Q ρ)} (hU : InvolutionSignature.IsLowerSet U) : U = ∅ := by
  refine eq_empty_of_forall_notMem fun z hz => hU.fst_ne_zero z hz ?_
  have h1 : (Q z.1.1 : V →ₗ[ℝ] V).range = ⊥ := Submodule.finrank_eq_zero.1 (hr _)
  have h2 : z.1.2.1 ∈ (Q z.1.1 : V →ₗ[ℝ] V).range := ⟨_, z.2.1⟩
  rwa [h1, Submodule.mem_bot] at h2

variable {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B] {Y : Set A} [CompactSpace Y]
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {Q : C(Y, V →L[ℝ] V)} {ρ : ℝ}

/-- **The cohomology of a closed submanifold** is finite-dimensional. -/
theorem finiteDimensional_absH_subset
    (hYs : ∀ y ∈ Y, ∃ P : OpenPartialHomeomorph B Y, IsSubsetParam Y y P) (m : ℕ) :
    FiniteDimensional ℝ (AbsH ℝ Y m) := by
  choose P hP using fun y : Y => hYs y y.2
  let _ : ChartedSpace B Y :=
    { atlas := range fun y => (P y).symm
      chartAt := fun y => (P y).symm
      mem_chart_source := fun y => by
        have h₁ := (P y).map_source (hP y).zero_mem
        rwa [Subtype.ext (hP y).apply_zero] at h₁
      chart_mem_atlas := fun y => ⟨y, rfl⟩ }
  exact FramedManifolds.finiteDimensional_absH ℝ Y B m

/-- **The cohomology of the tube relative to a lower set** is finite-dimensional, for a bundle of
even rank over a closed submanifold. The bundle need not be orientable. -/
theorem finiteDimensional_pairH_tube
    (hYs : ∀ y ∈ Y, ∃ P : OpenPartialHomeomorph B Y, IsSubsetParam Y y P) (hρ : 0 < ρ)
    (hQ : ∀ y, IsIdempotentElem (Q y)) {r : ℕ} (he : Even r)
    (hr : ∀ y, finrank ℝ (Q y : V →ₗ[ℝ] V).range = r) {U : Set (doubleTube Q ρ)}
    (hU : InvolutionSignature.IsLowerSet U) {m : ℕ} (hm : r ≤ m + 1) :
    FiniteDimensional ℝ (PairH ℝ (doubleTube Q ρ) U (m + 1)) := by
  rcases Nat.eq_zero_or_pos r with rfl | h0
  · have h1 := finiteDimensional_absH_subset hYs (m + 1)
    have h2 : FiniteDimensional ℝ (AbsH ℝ (doubleTube Q ρ) (m + 1)) :=
      (LinearEquiv.ofBijective _ (bijective_absPull_of_homotopyEquiv (k := ℝ) (tubeEquiv Q hρ)
        (m + 1))).finiteDimensional
    rw [lowerSet_eq_empty hr hU]
    have h3 : FiniteDimensional ℝ (AbsH ℝ (∅ : Set (doubleTube Q ρ)) m) := by
      let _ : ChartedSpace B (∅ : Set (doubleTube Q ρ)) := ChartedSpace.empty B _
      exact FramedManifolds.finiteDimensional_absH ℝ _ B m
    exact finiteDimensional_pairH _ m
  · let F := EuclideanSpace ℝ (Fin r)
    have hF : finrank ℝ F = r := finrank_euclideanSpace_fin
    obtain ⟨c, hc⟩ := he
    have hr' : ∀ y, finrank ℝ (Q y : V →ₗ[ℝ] V).range = finrank ℝ F := fun y => (hr y).trans hF.symm
    obtain ⟨Y', _, _, _, p, τ, h, Θ, hΘ, -⟩ := exists_orientationCover (F := F) Q hQ hr'
    obtain ⟨d, hd⟩ : ∃ d, d + finrank ℝ F = m + 1 := ⟨m + 1 - r, by omega⟩
    have h1 := h.finiteDimensional_absH hYs ℝ d
    have h2 := finiteDimensional_pairH_doubleTube (Q := Q.comp p) hρ (fun y => hQ _)
      (by omega) (fun y => hr' _) hΘ (hU.preimage p) hd
    exact .of_injective _ (((IsDoubleCover.of_isFreeDoubleCover h).tube Q ρ).injective_pairPull U m)

end FiniteDimension

end TopComb.NormalFieldCuts
