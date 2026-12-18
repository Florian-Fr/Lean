module

public import TopComb.Cech.TopDegree
public import TopComb.Dimension.ManifoldDimension

@[expose] public section

/-!
# Open cells and the compactly supported Čech cohomology of open sets

Bredon, *Introduction to Compact Transformation Groups*, Section IV.2 (pp. 175–179), works with
the groups `Ȟⁱ(M⁺, M⁺ − U)` of the one-point compactification `M⁺` of an `n`-manifold `M` relative
to the complement of an open `n`-cell `U`, and with `Ȟⁱ(M⁺, ∞)`. This file sets up the
definitions for a topological space `X` with one-point compactification `X⁺ = OnePoint X`.

* `Cech.IsOpenCell n U`: `U` is open and homeomorphic to `ℝⁿ`; `Cech.IsLocallyEuclidean n X`:
  every point lies in an open `n`-cell. Open cells inside a neighbourhood, with compact closure
  (`Cech.IsLocallyEuclidean.exists_isOpenCell_subset`), manifolds with charts to `ℝⁿ`
  (`Cech.isLocallyEuclidean_of_chartedSpace`), open subspaces, homeomorphisms, invariance of
  dimension (`Cech.IsLocallyEuclidean.eq`) and local compactness.
* `Cech.onePointCompl U = X⁺ − U`, `Cech.compactCohomology X U M i = Ȟⁱ(X⁺, X⁺ − U; M)`, the
  extension `Cech.extendMap : Ȟⁱ(X⁺, X⁺ − U) → Ȟⁱ(X⁺, X⁺ − V)` for `U ⊆ V` (the restriction of
  the identity map of pairs) and `Cech.toInftyMap : Ȟⁱ(X⁺, X⁺ − U) → Ȟⁱ(X⁺, ∞)`.
* **The collapse** (`Cech.bijective_cohomologyMap_onePointRestrict_onePointCompl`): for a locally
  compact Hausdorff space `X`, open sets `D ⊆ W ⊆ X` and the collapse `X⁺ → W⁺` of `X⁺ − W` to
  `∞` (`Cech.onePointRestrict W`), the map `Ȟⁱ(W⁺, W⁺ − D; M) → Ȟⁱ(X⁺, X⁺ − D; M)` is bijective in
  every degree; for `D = W`, `Ȟⁱ(W⁺, ∞; M) ≅ Ȟⁱ(X⁺, X⁺ − W; M)`
  (`Cech.bijective_cohomologyMap_onePointRestrict_infty_compl`). Both sides are direct limits
  over the open sets `D' ⊆ D` with compact closure in `D` (tautness), and for such `D'` the map
  is a closed excision.
-/

noncomputable section

open Set Topology CategoryTheory
open scoped OnePoint

namespace TopComb.Cech

universe u v

section Cells

variable {X : Type u} [TopologicalSpace X]

/-- **Open `n`-cells**: an open set of `X` homeomorphic to `ℝⁿ`. -/
def IsOpenCell (n : ℕ) (U : Set X) : Prop :=
  IsOpen U ∧ Nonempty (U ≃ₜ EuclideanSpace ℝ (Fin n))

/-- **Locally Euclidean spaces of dimension `n`**: every point of `X` lies in an open `n`-cell. -/
def IsLocallyEuclidean (n : ℕ) (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ x : X, ∃ U : Set X, IsOpenCell n U ∧ x ∈ U

variable {n : ℕ} {U : Set X}

theorem IsOpenCell.isOpen (hU : IsOpenCell n U) : IsOpen U :=
  hU.1

/-- Open cells are nonempty. -/
theorem IsOpenCell.nonempty (hU : IsOpenCell n U) : U.Nonempty :=
  let ⟨e⟩ := hU.2
  ⟨(e.symm 0 : U), (e.symm 0).2⟩

/-- Open cells are connected. -/
theorem IsOpenCell.isConnected (hU : IsOpenCell n U) : IsConnected U := by
  obtain ⟨e⟩ := hU.2
  have : ConnectedSpace U := e.symm.surjective.connectedSpace e.symm.continuous
  exact isConnected_iff_connectedSpace.2 this

theorem IsOpenCell.isPreconnected (hU : IsOpenCell n U) : IsPreconnected U :=
  hU.isConnected.isPreconnected

/-- **The range of an open embedding of `ℝⁿ` is an open `n`-cell.** -/
theorem isOpenCell_range {φ : EuclideanSpace ℝ (Fin n) → X} (hφ : IsOpenEmbedding φ) :
    IsOpenCell n (range φ) :=
  ⟨hφ.isOpen_range, ⟨hφ.isEmbedding.toHomeomorph.symm⟩⟩

/-- **An open `n`-cell is the range of an open embedding of `ℝⁿ`.** -/
theorem IsOpenCell.exists_isOpenEmbedding (hU : IsOpenCell n U) :
    ∃ φ : EuclideanSpace ℝ (Fin n) → X, IsOpenEmbedding φ ∧ range φ = U := by
  obtain ⟨e⟩ := hU.2
  refine ⟨Subtype.val ∘ e.symm, hU.1.isOpenEmbedding_subtypeVal.comp e.symm.isOpenEmbedding, ?_⟩
  rw [range_comp, e.symm.range_coe, image_univ, Subtype.range_coe]

/-- **Open cells along homeomorphisms.** -/
theorem IsOpenCell.image_homeomorph {Y : Type*} [TopologicalSpace Y] (h : X ≃ₜ Y)
    (hU : IsOpenCell n U) : IsOpenCell n (h '' U) := by
  obtain ⟨φ, hφ, rfl⟩ := hU.exists_isOpenEmbedding
  rw [← range_comp]
  exact isOpenCell_range (h.isOpenEmbedding.comp hφ)

/-- **Open cells along open embeddings.** -/
theorem IsOpenCell.image_of_isOpenEmbedding {Y : Type*} [TopologicalSpace Y] {f : X → Y}
    (hf : IsOpenEmbedding f) (hU : IsOpenCell n U) : IsOpenCell n (f '' U) := by
  obtain ⟨φ, hφ, rfl⟩ := hU.exists_isOpenEmbedding
  rw [← range_comp]
  exact isOpenCell_range (hf.comp hφ)

/-- **Open cells of an open subspace** are open cells of the space. -/
theorem IsOpenCell.image_val {V : Set X} (hV : IsOpen V) {U : Set V} (hU : IsOpenCell n U) :
    IsOpenCell n (Subtype.val '' U) :=
  hU.image_of_isOpenEmbedding hV.isOpenEmbedding_subtypeVal

/-- **Open cells inside an open subspace** are open cells of the subspace. -/
theorem IsOpenCell.preimage_val {V : Set X} (hU : IsOpenCell n U) (hUV : U ⊆ V) :
    IsOpenCell n (Subtype.val ⁻¹' U : Set V) := by
  obtain ⟨e⟩ := hU.2
  refine ⟨hU.1.preimage continuous_subtype_val, ⟨?_⟩⟩
  refine (Homeomorph.trans ?_ e)
  exact
    { toFun := fun x => ⟨x.1.1, x.2⟩
      invFun := fun y => ⟨⟨y.1, hUV y.2⟩, y.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }

omit [TopologicalSpace X] in
/-- The preimage in an open subspace of the image of a set of the subspace. -/
theorem preimage_val_image_val {V : Set X} (U : Set V) :
    (Subtype.val ⁻¹' (Subtype.val '' U) : Set V) = U :=
  Subtype.val_injective.preimage_image U

/-- **Small open cells with compact closure**: in a locally Euclidean space, every neighbourhood
`W` of a point `x` contains an open `n`-cell `U ∋ x` and a compact set `L` with `U ⊆ L ⊆ W`
(the images of a ball and of the closed ball under a chart). -/
theorem IsLocallyEuclidean.exists_isOpenCell_subset (hX : IsLocallyEuclidean n X) {x : X}
    {W : Set X} (hW : W ∈ 𝓝 x) :
    ∃ U L : Set X, IsOpenCell n U ∧ x ∈ U ∧ IsCompact L ∧ U ⊆ L ∧ L ⊆ W := by
  obtain ⟨U₀, hU₀, hx⟩ := hX x
  obtain ⟨φ₀, hφ₀, hφ₀U⟩ := hU₀.exists_isOpenEmbedding
  have hloc : IsLocallyEuclideanAt x n := ⟨φ₀, hφ₀, hφ₀U ▸ hx⟩
  obtain ⟨φ, hφ, ⟨v, rfl⟩, hφW⟩ := hloc.exists_subset hW
  refine ⟨φ '' Metric.ball v 1, φ '' Metric.closedBall v 1, ?_, ⟨v, Metric.mem_ball_self one_pos,
    rfl⟩, (isCompact_closedBall v 1).image hφ.continuous, image_mono Metric.ball_subset_closedBall,
    (image_subset_range _ _).trans hφW⟩
  have e := ballHomeomorphEuclidean v (one_pos : (0 : ℝ) < 1)
  have hb : IsOpenEmbedding (φ ∘ Subtype.val ∘ e) :=
    hφ.comp (Metric.isOpen_ball.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding)
  convert isOpenCell_range hb using 1
  rw [range_comp, range_comp, e.range_coe, image_univ, Subtype.range_coe]

/-- `Cech.IsLocallyEuclidean n X` is the condition that every point is locally Euclidean of
dimension `n` in the sense of `TopComb.IsLocallyEuclideanAt`. -/
theorem isLocallyEuclidean_iff :
    IsLocallyEuclidean n X ↔ ∀ x : X, IsLocallyEuclideanAt x n := by
  refine ⟨fun h x => ?_, fun h x => ?_⟩
  · obtain ⟨U, hU, hx⟩ := h x
    obtain ⟨φ, hφ, rfl⟩ := hU.exists_isOpenEmbedding
    exact ⟨φ, hφ, hx⟩
  · obtain ⟨φ, hφ, hx⟩ := h x
    exact ⟨range φ, isOpenCell_range hφ, hx⟩

/-- **Manifolds with charts to `ℝⁿ` are locally Euclidean of dimension `n`.** -/
theorem isLocallyEuclidean_of_chartedSpace [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] :
    IsLocallyEuclidean n X :=
  isLocallyEuclidean_iff.2 fun x => by
    simpa using isLocallyEuclideanAt_of_chartedSpace (E := EuclideanSpace ℝ (Fin n)) x

/-- **`ℝⁿ` is locally Euclidean of dimension `n`.** -/
theorem isLocallyEuclidean_euclideanSpace : IsLocallyEuclidean n (EuclideanSpace ℝ (Fin n)) :=
  isLocallyEuclidean_iff.2 isLocallyEuclideanAt_euclideanSpace

/-- **Open subspaces of locally Euclidean spaces are locally Euclidean.** -/
theorem IsLocallyEuclidean.subtype (hX : IsLocallyEuclidean n X) {V : Set X} (hV : IsOpen V) :
    IsLocallyEuclidean n V :=
  isLocallyEuclidean_iff.2 fun x =>
    IsLocallyEuclideanAt.of_map hV.isOpenEmbedding_subtypeVal (isLocallyEuclidean_iff.1 hX x)

/-- **Locally Euclidean spaces along homeomorphisms.** -/
theorem IsLocallyEuclidean.homeomorph {Y : Type*} [TopologicalSpace Y] (h : X ≃ₜ Y)
    (hX : IsLocallyEuclidean n X) : IsLocallyEuclidean n Y := fun y => by
  obtain ⟨U, hU, hy⟩ := hX (h.symm y)
  exact ⟨h '' U, hU.image_homeomorph h, ⟨h.symm y, hy, h.apply_symm_apply y⟩⟩

/-- **Invariance of dimension**: a nonempty space that is locally Euclidean of dimensions `n` and
`m` has `n = m` (through the covering dimension of open subsets of Euclidean spaces). -/
theorem IsLocallyEuclidean.eq [Nonempty X] {m : ℕ} (hn : IsLocallyEuclidean n X)
    (hm : IsLocallyEuclidean m X) : n = m :=
  let x := Classical.arbitrary X
  (isLocallyEuclidean_iff.1 hn x).eq (isLocallyEuclidean_iff.1 hm x)

/-- **Locally Euclidean Hausdorff spaces are locally compact.** -/
theorem IsLocallyEuclidean.locallyCompactSpace [T2Space X] (hX : IsLocallyEuclidean n X) :
    LocallyCompactSpace X :=
  locallyCompactSpace_of_forall_isLocallyEuclideanAt fun x => ⟨n, isLocallyEuclidean_iff.1 hX x⟩

/-- **Covering dimension**: a Hausdorff, second countable space that is locally Euclidean of
dimension `n` has covering dimension at most `n`. -/
theorem IsLocallyEuclidean.coveringDim_le [T2Space X] [SecondCountableTopology X]
    (hX : IsLocallyEuclidean n X) : coveringDim X ≤ n := by
  have := metrizableSpace_of_forall_isLocallyEuclideanAt
    (X := X) fun x => ⟨n, isLocallyEuclidean_iff.1 hX x⟩
  exact coveringDim_le_of_forall_isLocallyEuclideanAt fun x =>
    ⟨n, le_rfl, isLocallyEuclidean_iff.1 hX x⟩

end Cells

section OnePointCompl

variable {X : Type u} [TopologicalSpace X]

/-- **The complement `X⁺ − U`** of a set `U ⊆ X` in the one-point compactification `X⁺`. -/
def onePointCompl (U : Set X) : Set (OnePoint X) :=
  ((↑) '' U)ᶜ

omit [TopologicalSpace X] in
theorem infty_mem_onePointCompl (U : Set X) : (∞ : OnePoint X) ∈ onePointCompl U :=
  fun ⟨_, _, h⟩ => OnePoint.coe_ne_infty _ h

omit [TopologicalSpace X] in
theorem singleton_infty_subset_onePointCompl (U : Set X) :
    ({∞} : Set (OnePoint X)) ⊆ onePointCompl U :=
  singleton_subset_iff.2 (infty_mem_onePointCompl U)

omit [TopologicalSpace X] in
@[simp]
theorem coe_mem_onePointCompl {U : Set X} {x : X} :
    (x : OnePoint X) ∈ onePointCompl U ↔ x ∉ U := by
  rw [onePointCompl, mem_compl_iff, OnePoint.coe_injective.mem_set_image]

theorem isClosed_onePointCompl {U : Set X} (hU : IsOpen U) : IsClosed (onePointCompl U) :=
  (OnePoint.isOpen_image_coe.2 hU).isClosed_compl

omit [TopologicalSpace X] in
theorem onePointCompl_mono {U V : Set X} (h : U ⊆ V) : onePointCompl V ⊆ onePointCompl U :=
  compl_subset_compl.2 (image_mono h)

omit [TopologicalSpace X] in
theorem onePointCompl_union (U V : Set X) :
    onePointCompl (U ∪ V) = onePointCompl U ∩ onePointCompl V := by
  rw [onePointCompl, image_union, compl_union]
  rfl

omit [TopologicalSpace X] in
theorem onePointCompl_empty : onePointCompl (∅ : Set X) = univ := by
  rw [onePointCompl, image_empty, compl_empty]

omit [TopologicalSpace X] in
theorem onePointCompl_univ : onePointCompl (univ : Set X) = {∞} := by
  ext z
  induction z using OnePoint.rec with
  | infty => exact iff_of_true (infty_mem_onePointCompl _) rfl
  | coe x => simp

variable {R : Type v} [CommRing R]

variable (X) in
/-- **The cohomology of `X⁺` relative to the complement of `U`**: `Ȟⁱ(X⁺, X⁺ − U; M)`. -/
abbrev compactCohomology (U : Set X) (M : ModuleCat.{max u v} R) (i : ℕ) :
    ModuleCat.{max u v} R :=
  cohomology PUnit.{1} (OnePoint X) (onePointCompl U) M i

variable (M : ModuleCat.{max u v} R) (i : ℕ)

/-- **The extension** `Ȟⁱ(X⁺, X⁺ − U; M) → Ȟⁱ(X⁺, X⁺ − V; M)` for `U ⊆ V`, the restriction along
`X⁺ − V ⊆ X⁺ − U` (the map of the identity of `X⁺` as a map of pairs). -/
abbrev extendMap {U V : Set X} (h : U ⊆ V) :
    compactCohomology X U M i ⟶ compactCohomology X V M i :=
  restrictMap M i (onePointCompl_mono h)

/-- **The extension to `X⁺`**, `Ȟⁱ(X⁺, X⁺ − U; M) → Ȟⁱ(X⁺, ∞; M)`. -/
abbrev toInftyMap (U : Set X) :
    compactCohomology X U M i ⟶ cohomology PUnit.{1} (OnePoint X) {∞} M i :=
  restrictMap M i (singleton_infty_subset_onePointCompl U)

/-- Restrictions compose, on elements. -/
theorem restrictMap_restrictMap_apply {Y : Type u} [TopologicalSpace Y] {S T T' : Set Y}
    (h₁ : S ⊆ T) (h₂ : T ⊆ T') (h₃ : S ⊆ T') (x : cohomology PUnit.{1} Y T' M i) :
    (restrictMap M i h₁).hom ((restrictMap M i h₂).hom x) = (restrictMap M i h₃).hom x :=
  LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (restrictMap_comp M i h₁ h₂ h₃)) x

/-- Extensions compose. -/
theorem extendMap_extendMap_apply {U V W : Set X} (h₁ : U ⊆ V) (h₂ : V ⊆ W) (h₃ : U ⊆ W)
    (x : compactCohomology X U M i) :
    (extendMap M i h₂).hom ((extendMap M i h₁).hom x) = (extendMap M i h₃).hom x :=
  restrictMap_restrictMap_apply M i _ _ _ x

/-- The extension followed by the extension to `X⁺`. -/
theorem toInftyMap_extendMap_apply {U V : Set X} (h : U ⊆ V) (x : compactCohomology X U M i) :
    (toInftyMap M i V).hom ((extendMap M i h).hom x) = (toInftyMap M i U).hom x :=
  restrictMap_restrictMap_apply M i _ _ _ x

/-- The extension of `U` to itself is the identity. -/
theorem extendMap_self_apply (U : Set X) (x : compactCohomology X U M i) :
    (extendMap M i (subset_refl U)).hom x = x := by
  rw [extendMap, restrictMap_id]
  rfl

end OnePointCompl

section Collapse

variable {X : Type u} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] {W : Set X}
  {R : Type v} [CommRing R] (M : ModuleCat.{max u v} R) (i : ℕ)

omit [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] in
/-- The trace of `W` on `W⁺` is everything but `∞`. -/
theorem compl_onePointTrace_self (W : Set X) : (onePointTrace W W)ᶜ = {∞} := by
  ext z
  induction z using OnePoint.rec with
  | infty => exact iff_of_true infty_notMem_onePointTrace rfl
  | coe w => simp [mem_onePointTrace, w.2]

omit [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] in
/-- The collapse `X⁺ → W⁺` is a map of pairs `(X⁺, X⁺ − W) → (W⁺, ∞)`. -/
theorem onePointCompl_subset_preimage_onePointRestrict (W : Set X) :
    onePointCompl W ⊆ onePointRestrict W ⁻¹' {∞} := by
  intro z hz
  induction z using OnePoint.rec with
  | infty => rfl
  | coe x => rw [mem_preimage, onePointRestrict_coe_of_notMem (coe_mem_onePointCompl.1 hz)]; rfl

omit [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] in
/-- The collapse `X⁺ → W⁺` is a map of pairs `(X⁺, X⁺ − D) → (W⁺, W⁺ − D)`. -/
theorem onePointCompl_subset_preimage_compl_onePointTrace (W D : Set X) :
    onePointCompl D ⊆ onePointRestrict W ⁻¹' (onePointTrace W D)ᶜ :=
  compl_image_subset_preimage_onePointRestrict W D

/-- **Closed excision for the collapse** (compact form): for open sets `D ⊆ W` of a locally
compact Hausdorff space `X` and a compact set `L` with `D ⊆ L ⊆ W`, the map
`Ȟⁱ(W⁺, W⁺ − D; M) → Ȟⁱ(X⁺, X⁺ − D; M)` of the collapse `X⁺ → W⁺` is bijective: both groups
are `Ȟⁱ(L, L − D; M)` by closed excision. -/
theorem bijective_cohomologyMap_onePointRestrict_of_isCompact (hW : IsOpen W) {D L : Set X}
    (hD : IsOpen D) (hL : IsCompact L) (hDL : D ⊆ L) (hLW : L ⊆ W) :
    Function.Bijective (cohomologyMap .rel M i (continuous_onePointRestrict hW)
      (punit_equivariant _) (onePointCompl_subset_preimage_compl_onePointTrace W D)).hom := by
  have := hW.locallyCompactSpace
  have : CompactSpace L := isCompact_iff_compactSpace.1 hL
  let ι : L → OnePoint X := fun t => ((t : X) : OnePoint X)
  let ι' : L → OnePoint W := fun t => ((⟨t, hLW t.2⟩ : W) : OnePoint W)
  have hι : IsClosedEmbedding ι :=
    (OnePoint.continuous_coe.comp continuous_subtype_val).isClosedEmbedding
      fun s t h => Subtype.ext (OnePoint.coe_injective h)
  have hι' : IsClosedEmbedding ι' :=
    (OnePoint.continuous_coe.comp (continuous_subtype_val.subtype_mk _)).isClosedEmbedding
      fun s t h => by
        have h' := congrArg Subtype.val (OnePoint.coe_injective (X := W) h)
        exact Subtype.ext h'
  refine bijective_cohomologyMap_of_isClosedEmbedding_comp M i (continuous_onePointRestrict hW)
    (OnePoint.isOpen_image_coe.2 hD).isClosed_compl
    (isOpen_onePointTrace hD).isClosed_compl _ hι hι'
    (fun t => onePointRestrict_coe_of_mem (hLW t.2)) ?_ ?_ (S := {t | (t : X) ∉ D}) ?_ ?_
  · refine eq_univ_of_forall fun z => ?_
    by_contra hz
    simp only [mem_union, mem_compl_iff, not_or, not_not] at hz
    obtain ⟨x, hx, rfl⟩ := hz.2
    exact hz.1 ⟨⟨x, hDL hx⟩, rfl⟩
  · refine eq_univ_of_forall fun z => ?_
    by_contra hz
    simp only [mem_union, mem_compl_iff, not_or, not_not] at hz
    obtain ⟨w, hw, rfl⟩ := hz.2
    exact hz.1 ⟨⟨w, hDL hw⟩, rfl⟩
  · ext t
    simp only [ι, mem_preimage, mem_compl_iff, mem_image, OnePoint.coe_eq_coe, exists_eq_right,
      mem_ofPred_eq]
  · ext t
    simp only [ι', mem_preimage, mem_compl_iff, mem_onePointTrace, mem_ofPred_eq]

omit [T2Space X] in
/-- **Closed neighbourhoods of `X⁺ − W`** contain `X⁺ − D` for an open set `D` with compact
closure in `W`, which can be chosen to contain a given compact set `K ⊆ W`. -/
theorem exists_onePointCompl_subset (hW : IsOpen W) {K : Set X} (hK : IsCompact K) (hKW : K ⊆ W)
    {N : Set (OnePoint X)} (hN : N ∈ 𝓝ˢ (onePointCompl W)) :
    ∃ D L : Set X, IsOpen D ∧ IsCompact L ∧ K ⊆ D ∧ D ⊆ L ∧ L ⊆ W ∧ onePointCompl D ⊆ N := by
  have hi : (∞ : OnePoint X) ∈ interior N :=
    subset_interior_iff_mem_nhdsSet.2 hN (infty_mem_onePointCompl W)
  obtain ⟨-, hK₀⟩ := (OnePoint.isOpen_iff_of_mem hi).1 isOpen_interior
  set K₀ : Set X := ((↑) ⁻¹' interior N)ᶜ
  have hK₀W : K₀ ⊆ W := fun x hx => by
    by_contra hxW
    exact hx (subset_interior_iff_mem_nhdsSet.2 hN (coe_mem_onePointCompl.2 hxW))
  obtain ⟨L, hL, hKL, hLW⟩ := exists_compact_between (hK.union hK₀) hW (union_subset hKW hK₀W)
  refine ⟨interior L, L, isOpen_interior, hL, subset_union_left.trans hKL, interior_subset, hLW,
    fun z hz => ?_⟩
  induction z using OnePoint.rec with
  | infty => exact interior_subset hi
  | coe x =>
    have hx : x ∉ interior L := coe_mem_onePointCompl.1 hz
    by_contra hxN
    exact hx (hKL (Or.inr fun h => hxN (interior_subset h)))

omit [T2Space X] in
/-- **Closed neighbourhoods of `W⁺ − D` in `W⁺`** contain `W⁺ − D₁` for an open set `D₁` of `X`
with compact closure in `D`, for open sets `D ⊆ W`. -/
theorem exists_compl_onePointTrace_subset (hW : IsOpen W) {D : Set X} (hD : IsOpen D)
    {N : Set (OnePoint W)} (hN : N ∈ 𝓝ˢ (onePointTrace W D)ᶜ) :
    ∃ D₁ L₁ : Set X, IsOpen D₁ ∧ IsCompact L₁ ∧ D₁ ⊆ L₁ ∧ L₁ ⊆ D ∧ (onePointTrace W D₁)ᶜ ⊆ N := by
  have := hW.locallyCompactSpace
  obtain ⟨D', L', hD', hL', -, hDL', hLD', hN'⟩ :=
    exists_onePointCompl_subset (X := W) (W := Subtype.val ⁻¹' D)
      (hD.preimage continuous_subtype_val) isCompact_empty (empty_subset _) hN
  refine ⟨Subtype.val '' D', Subtype.val '' L', hW.isOpenMap_subtype_val _ hD',
    hL'.image continuous_subtype_val, image_mono hDL', ?_, ?_⟩
  · rintro _ ⟨w, hw, rfl⟩
    exact hLD' hw
  · rw [onePointTrace, preimage_val_image_val]
    exact hN'

/-- `X⁺ − D` is a closed neighbourhood of `X⁺ − W` if `D` has compact closure in `W`. -/
theorem onePointCompl_mem_nhdsSet {D L : Set X} (hL : IsCompact L) (hDL : D ⊆ L)
    (hLW : L ⊆ W) : onePointCompl D ∈ 𝓝ˢ (onePointCompl W) := by
  have ho : IsOpen (((↑) : X → OnePoint X) '' L)ᶜ :=
    (hL.image OnePoint.continuous_coe).isClosed.isOpen_compl
  refine Filter.mem_of_superset (ho.mem_nhdsSet.2 fun z hz => ?_)
    (compl_subset_compl.2 (image_mono hDL))
  rintro ⟨x, hx, rfl⟩
  exact coe_mem_onePointCompl.1 hz (hLW hx)

/-- **The collapse in the cohomology of the complements** (Bredon, p. 175, the groups
`Ȟⁿ(M⁺, M⁺ − U)`): for open sets `D ⊆ W` of a locally compact Hausdorff space `X`, the map
`Ȟⁱ(W⁺, W⁺ − D; M) → Ȟⁱ(X⁺, X⁺ − D; M)` of the collapse `X⁺ → W⁺` is bijective in every degree.
By tautness both groups are direct limits over the open sets `D' ⊆ D` with compact closure in
`D`, and for those the map is a closed excision
(`Cech.bijective_cohomologyMap_onePointRestrict_of_isCompact`). -/
theorem bijective_cohomologyMap_onePointRestrict_onePointCompl (hW : IsOpen W) {D : Set X}
    (hD : IsOpen D) (hDW : D ⊆ W) :
    Function.Bijective (cohomologyMap .rel M i (continuous_onePointRestrict hW)
      (punit_equivariant _) (onePointCompl_subset_preimage_compl_onePointTrace W D)).hom := by
  have := hW.locallyCompactSpace
  have hc := continuous_onePointRestrict hW
  -- the maps of the collapse for the open sets `D' ⊆ D` with compact closure in `D`
  have hexc : ∀ {D' L' : Set X}, IsOpen D' → IsCompact L' → D' ⊆ L' → L' ⊆ D →
      Function.Bijective (cohomologyMap .rel M i hc (punit_equivariant _)
        (onePointCompl_subset_preimage_compl_onePointTrace W D')).hom := fun hD' hL' hDL' hLD =>
    bijective_cohomologyMap_onePointRestrict_of_isCompact M i hW hD' hL' hDL' (hLD.trans hDW)
  have htr : ∀ {D' D'' : Set X}, D' ⊆ D'' → (onePointTrace W D'')ᶜ ⊆ (onePointTrace W D')ᶜ :=
    fun h => compl_subset_compl.2 (image_mono (preimage_mono h))
  constructor
  · -- injectivity
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨N, ⟨_, hN⟩, z', hz'⟩ :=
      (tautSystem_id (onePointTrace W D)ᶜ).exists_restrictMap_eq M i z
    rw [← hz'] at hz ⊢
    -- a neighbourhood of `W⁺ − D` in `W⁺` contains `W⁺ − D₁`
    obtain ⟨D₁, L₁, hD₁, hL₁, hD₁L₁, hL₁D, hN₁⟩ := exists_compl_onePointTrace_subset hW hD hN
    set z₁ := (restrictMap M i hN₁).hom z' with hz₁
    have hzz : (restrictMap M i (subset_of_mem_nhdsSet hN)).hom z' =
        (restrictMap M i (htr (hD₁L₁.trans hL₁D))).hom z₁ := by
      rw [hz₁, restrictMap_restrictMap_apply]
    rw [hzz] at hz ⊢
    -- the image of `z₁` in `Ȟⁱ(X⁺, X⁺ − D₁)` vanishes near `X⁺ − D`
    have hy : (restrictMap M i (onePointCompl_mono (hD₁L₁.trans hL₁D))).hom
        ((cohomologyMap .rel M i hc (punit_equivariant _)
          (onePointCompl_subset_preimage_compl_onePointTrace W D₁)).hom z₁) = 0 := by
      rw [restrictMap_cohomologyMap_apply M i hc _ _ ((onePointCompl_mono
          (hD₁L₁.trans hL₁D)).trans (onePointCompl_subset_preimage_compl_onePointTrace W D₁)),
        ← cohomologyMap_restrictMap_apply M i hc (htr (hD₁L₁.trans hL₁D))]
      exact hz
    obtain ⟨N', ⟨_, hN'⟩, hN'N, hy'⟩ :=
      (tautSystem_id (onePointCompl D)).exists_restrictMap_eq_zero M i
        (isClosed_onePointCompl hD₁) (onePointCompl_mem_nhdsSet hL₁ hD₁L₁ hL₁D) _ hy
    obtain ⟨D₂, L₂, hD₂, hL₂, hL₁D₂, hD₂L₂, hL₂D, hN₂⟩ :=
      exists_onePointCompl_subset hD hL₁ hL₁D hN'
    have hD₁D₂ : D₁ ⊆ D₂ := hD₁L₁.trans hL₁D₂
    have hz₂ : (restrictMap M i (htr hD₁D₂)).hom z₁ = 0 := by
      refine (hexc hD₂ hL₂ hD₂L₂ hL₂D).1 ?_
      rw [map_zero, cohomologyMap_restrictMap_apply M i hc (htr hD₁D₂) _
          ((onePointCompl_mono hD₁D₂).trans
            (onePointCompl_subset_preimage_compl_onePointTrace W D₁)),
        ← restrictMap_cohomologyMap_apply M i hc (onePointCompl_mono hD₁D₂)
          (onePointCompl_subset_preimage_compl_onePointTrace W D₁),
        ← restrictMap_restrictMap_apply M i hN₂ hN'N]
      exact (congrArg _ hy').trans (map_zero _)
    rw [← restrictMap_restrictMap_apply M i (htr (hD₂L₂.trans hL₂D)) (htr hD₁D₂), hz₂, map_zero]
  · -- surjectivity
    intro x
    obtain ⟨N, ⟨-, hN⟩, y, rfl⟩ := (tautSystem_id (onePointCompl D)).exists_restrictMap_eq M i x
    obtain ⟨D₁, L₁, hD₁, hL₁, -, hD₁L₁, hL₁D, hN₁⟩ :=
      exists_onePointCompl_subset hD isCompact_empty (empty_subset D) hN
    obtain ⟨z, hz⟩ := (hexc hD₁ hL₁ hD₁L₁ hL₁D).2 ((restrictMap M i hN₁).hom y)
    refine ⟨(restrictMap M i (htr (hD₁L₁.trans hL₁D))).hom z, ?_⟩
    rw [cohomologyMap_restrictMap_apply M i hc _ _
        ((onePointCompl_mono (hD₁L₁.trans hL₁D)).trans
          (onePointCompl_subset_preimage_compl_onePointTrace W D₁)),
      ← restrictMap_cohomologyMap_apply M i hc (onePointCompl_mono (hD₁L₁.trans hL₁D))
        (onePointCompl_subset_preimage_compl_onePointTrace W D₁), hz,
      restrictMap_restrictMap_apply]

/-- **The collapse `X⁺ → W⁺`** (Bredon, p. 175): for an open set `W` of a locally compact
Hausdorff space `X`, the map `Ȟⁱ(W⁺, ∞; M) → Ȟⁱ(X⁺, X⁺ − W; M)` of the collapse of `X⁺ − W` to
`∞` is bijective in every degree. -/
theorem bijective_cohomologyMap_onePointRestrict_infty_compl (hW : IsOpen W) :
    Function.Bijective (cohomologyMap .rel M i (continuous_onePointRestrict hW)
      (punit_equivariant _) (onePointCompl_subset_preimage_onePointRestrict W)).hom := by
  have key : ∀ (S : Set (OnePoint W)) (_ : (onePointTrace W W)ᶜ = S)
      (h : onePointCompl W ⊆ onePointRestrict W ⁻¹' S),
      Function.Bijective (cohomologyMap .rel M i (continuous_onePointRestrict hW)
        (punit_equivariant _) h).hom := by
    rintro S rfl h
    exact bijective_cohomologyMap_onePointRestrict_onePointCompl M i hW hW subset_rfl
  exact key _ (compl_onePointTrace_self W) _

/-- **`Ȟⁱ(W⁺, ∞; M) ≅ Ȟⁱ(X⁺, X⁺ − W; M)`** for an open set `W` of a locally compact Hausdorff
space `X`, by the collapse `X⁺ → W⁺`. -/
def collapseEquiv (hW : IsOpen W) :
    cohomology PUnit.{1} (OnePoint W) {∞} M i ≃ₗ[R] compactCohomology X W M i :=
  LinearEquiv.ofBijective _ (bijective_cohomologyMap_onePointRestrict_infty_compl M i hW)

theorem collapseEquiv_apply (hW : IsOpen W) (x : cohomology PUnit.{1} (OnePoint W) {∞} M i) :
    collapseEquiv M i hW x = (cohomologyMap .rel M i (continuous_onePointRestrict hW)
      (punit_equivariant _) (onePointCompl_subset_preimage_onePointRestrict W)).hom x :=
  rfl

end Collapse

section EuclideanLift

/-- **`ℝⁿ` in the universe `u`**: `EuclideanSpace ℝ (ULift (Fin n))`, a model of `ℝⁿ` in the
universe of the space under consideration (Čech cohomology compares spaces of one universe). -/
abbrev EuclideanLift (n : ℕ) : Type u :=
  EuclideanSpace ℝ (ULift.{u} (Fin n))

/-- **`ℝⁿ` and its model in the universe `u`** are homeomorphic. -/
def euclideanLiftHomeomorph (n : ℕ) : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanLift.{u} n :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.ulift.{u}.symm)).toHomeomorph

theorem finrank_euclideanLift (n : ℕ) : Module.finrank ℝ (EuclideanLift.{u} n) = n := by
  simp [EuclideanLift]

variable {n : ℕ} {W : Set (EuclideanLift.{u} n)} {R : Type v} [CommRing R]

/-- Subsets of `ℝⁿ` have covering dimension at most `n`. -/
theorem coveringDim_euclideanLift_subtype_le (W : Set (EuclideanLift.{u} n)) :
    coveringDim W ≤ n := by
  refine (coveringDim_subtype_le W).trans (le_of_eq ?_)
  rw [← (euclideanLiftHomeomorph n).coveringDim_congr, coveringDim_euclideanSpace]

/-- **Vanishing above the dimension** for open subsets `W` of `ℝⁿ` (in the universe `u`):
`Ȟⁱ(W⁺, C; M) = 0` for `i > n` and every `C ⊆ W⁺`. -/
theorem subsingleton_cohomology_onePoint_euclideanLift (hW : IsOpen W) (C : Set (OnePoint W))
    (M : ModuleCat.{max u v} R) {i : ℕ} (hi : n < i) :
    Subsingleton (cohomology PUnit.{1} (OnePoint W) C M i) := by
  have := hW.locallyCompactSpace
  exact subsingleton_cohomology_of_coveringDimLE (coveringDimLE_iff_hasCoveringDimLE.2
    (hasCoveringDimLE_onePoint (coveringDim_le_iff.1 (coveringDim_euclideanLift_subtype_le W))))
    C M hi

variable (M : ModuleCat.{max u v} R)

/-- **Every ball of a connected open set `W ⊆ ℝⁿ` carries `Ȟⁿ(W⁺, ∞)`** (in the universe `u`). -/
theorem ballImage_eq_top_euclideanLift (hW : IsOpen W) (hWc : _root_.IsPreconnected W)
    {c : EuclideanLift.{u} n} {r : ℝ} (hr : 0 < r) (hB : Metric.closedBall c r ⊆ W) :
    ballImage W M n c r = ⊤ := by
  rw [← iSup_ballImage_eq_top M n hW
    fun C => subsingleton_cohomology_onePoint_euclideanLift hW C M (Nat.lt_succ_self n)]
  exact le_antisymm (le_iSup₂_of_le (f := fun (b : EuclideanLift.{u} n × ℝ)
      (_ : 0 < b.2 ∧ Metric.closedBall b.1 b.2 ⊆ W) => ballImage W M n b.1 b.2) (c, r) ⟨hr, hB⟩
      le_rfl)
    (iSup₂_le fun b hb => (ballImage_eq M n hW hWc hb.1 hr hb.2 hB).le)

/-- **`Ȟⁿ(W⁺, ∞)` is `Ȟⁿ(Sⁿ, ∞)`** for a nonempty connected open set `W ⊆ ℝⁿ` (in the universe
`u`): the collapse `(ℝⁿ)⁺ → W⁺` induces a bijection `Ȟⁿ(W⁺, ∞; M) → Ȟⁿ((ℝⁿ)⁺, ∞; M)`. -/
theorem bijective_cohomologyMap_onePointRestrict_infty_euclideanLift (hW : IsOpen W)
    (hWc : _root_.IsPreconnected W) (hne : W.Nonempty) :
    Function.Bijective (cohomologyMap .rel M n (continuous_onePointRestrict hW)
      (punit_equivariant _) (singleton_infty_subset_preimage_onePointRestrict W)).hom := by
  obtain ⟨c, hc⟩ := hne
  obtain ⟨ε, hε, hεW⟩ := Metric.isOpen_iff.1 hW c hc
  have hB : Metric.closedBall c (ε / 2) ⊆ W :=
    (Metric.closedBall_subset_ball (half_lt_self hε)).trans hεW
  have hr : 0 < ε / 2 := half_pos hε
  have h := (bijective_restrictMap_onePointBallCompl M c hr n).comp
    (bijective_cohomologyMap_onePointRestrict_ballCompl M n hW hB)
  have e : ⇑(restrictMap M n (singleton_infty_subset_onePointBallCompl c (ε / 2))).hom ∘
      ⇑(cohomologyMap .rel M n (continuous_onePointRestrict hW) (punit_equivariant _)
        (onePointBallCompl_subset_preimage_onePointRestrict W c (ε / 2))).hom =
      ⇑(cohomologyMap .rel M n (continuous_onePointRestrict hW) (punit_equivariant _)
        (singleton_infty_subset_preimage_onePointRestrict W)).hom ∘
      ⇑(restrictMap M n (singleton_infty_subset_compl_onePointTrace W
        (Metric.ball c (ε / 2)))).hom :=
    funext fun x => (cohomologyMap_onePointRestrict_restrictMap M n hW c (ε / 2) x).symm
  rw [e] at h
  have hball : Function.Bijective (restrictMap M n (singleton_infty_subset_compl_onePointTrace W
      (Metric.ball c (ε / 2)))).hom :=
    ⟨injective_restrictMap_onePointTrace M n hW hr hB,
      LinearMap.range_eq_top.1 (ballImage_eq_top_euclideanLift M hW hWc hr hB)⟩
  exact (Function.Bijective.of_comp_iff _ hball).1 h

end EuclideanLift

section CellCohomology

variable {X : Type u} [TopologicalSpace X] {n : ℕ} {U : Set X}

/-- An open `n`-cell is homeomorphic to `ℝⁿ` in the universe of `X`. -/
theorem IsOpenCell.nonempty_homeomorph (hU : IsOpenCell n U) :
    Nonempty (U ≃ₜ EuclideanLift.{u} n) :=
  let ⟨e⟩ := hU.2
  ⟨e.trans (euclideanLiftHomeomorph n)⟩

omit [TopologicalSpace X] in
/-- The extension of a homeomorphism to the one-point compactifications fixes `∞`. -/
theorem preimage_onePointCongr_singleton_infty {Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) : e.onePointCongr ⁻¹' {∞} = {∞} := by
  ext z
  induction z using OnePoint.rec with
  | infty => exact iff_of_true rfl rfl
  | coe x =>
    simp only [mem_preimage, mem_singleton_iff, OnePoint.coe_ne_infty, iff_false]
    exact OnePoint.coe_ne_infty _

variable [T2Space X] [LocallyCompactSpace X] {R : Type v} [CommRing R]
  (M : ModuleCat.{max u v} R)

/-- **The top group of a cell** (Bredon, p. 175): `Ȟⁿ(X⁺, X⁺ − U; M) ≅ M` for an open `n`-cell
`U` of a locally compact Hausdorff space `X`: the collapse `X⁺ → U⁺`
(`Cech.collapseEquiv`), a homeomorphism `U⁺ ≅ (ℝⁿ)⁺` and `Ȟⁿ((ℝⁿ)⁺, ∞; M) ≅ M`
(`Cech.onePointSphereEquiv`). -/
def cellEquiv (hU : IsOpenCell n U) : compactCohomology X U M n ≃ₗ[R] M :=
  (collapseEquiv M n hU.isOpen).symm.trans
    ((cohomologyIsoOfHomeomorph .rel M n (Classical.choice hU.nonempty_homeomorph).onePointCongr
      (preimage_onePointCongr_singleton_infty _)).toLinearEquiv.symm.trans
      (onePointSphereEquiv M (finrank_euclideanLift n)))

/-- **The cohomology of a cell vanishes outside the top degree**: `Ȟⁱ(X⁺, X⁺ − U; M) = 0` for an
open `n`-cell `U` and `i ≠ n`. -/
theorem subsingleton_compactCohomology (hU : IsOpenCell n U) {i : ℕ} (hi : i ≠ n) :
    Subsingleton (compactCohomology X U M i) := by
  have := subsingleton_cohomology_onePoint M (finrank_euclideanLift.{u} n) hi
  have := ((cohomologyIsoOfHomeomorph .rel M i
    (Classical.choice hU.nonempty_homeomorph).onePointCongr
    (preimage_onePointCongr_singleton_infty _)).toLinearEquiv.symm).subsingleton
  exact (collapseEquiv M i hU.isOpen).symm.subsingleton

omit [T2Space X] [LocallyCompactSpace X] in
/-- `X⁺ − W` along the extension of a homeomorphism `e : U ≃ₜ V` to `U⁺ ≅ V⁺`: the preimage of
`V⁺ − e(C)` is `U⁺ − C`. -/
theorem preimage_onePointCongr_onePointCompl {V : Type u} [TopologicalSpace V] (e : U ≃ₜ V)
    (C : Set X) : e.onePointCongr ⁻¹' onePointCompl (e.symm ⁻¹' (Subtype.val ⁻¹' C)) =
      (onePointTrace U C)ᶜ := by
  ext z
  induction z using OnePoint.rec with
  | infty => exact iff_of_true (infty_mem_onePointCompl _) infty_notMem_onePointTrace
  | coe x =>
    change ((e x : V) : OnePoint V) ∈ onePointCompl _ ↔ _
    rw [coe_mem_onePointCompl, mem_compl_iff, mem_onePointTrace]
    simp

/-- A square of bijections: if `g ∘ f = g' ∘ f'` with `f`, `f'`, `g'` bijective, then `g` is
bijective. -/
theorem bijective_of_comp_eq {α β γ δ : Type*} {f : α → β} {g : β → δ} {f' : α → γ}
    {g' : γ → δ} (h : ∀ a, g (f a) = g' (f' a)) (hf : Function.Bijective f)
    (hf' : Function.Bijective f') (hg' : Function.Bijective g') : Function.Bijective g := by
  have e : g ∘ f = g' ∘ f' := funext h
  exact (Function.Bijective.of_comp_iff g hf).1 (e ▸ hg'.comp hf')

/-- **Nested cells** (Bredon, p. 175): for open `n`-cells `C ⊆ U` of a locally compact Hausdorff
space `X`, the extension `Ȟⁿ(X⁺, X⁺ − C; M) → Ȟⁿ(X⁺, X⁺ − U; M)` is bijective. Through the
collapse `X⁺ → U⁺` and a homeomorphism `U ≅ ℝⁿ` it is the restriction
`Ȟⁿ((ℝⁿ)⁺, (ℝⁿ)⁺ − W; M) → Ȟⁿ((ℝⁿ)⁺, ∞; M)` for a connected open set `W ⊆ ℝⁿ`. -/
theorem bijective_extendMap_of_isOpenCell {C : Set X} (hC : IsOpenCell n C)
    (hU : IsOpenCell n U) (h : C ⊆ U) : Function.Bijective (extendMap M n h).hom := by
  have hUo := hU.isOpen
  have hc := continuous_onePointRestrict hUo
  obtain ⟨e⟩ := hU.nonempty_homeomorph
  set W' : Set (EuclideanLift.{u} n) := e.symm ⁻¹' (Subtype.val ⁻¹' C) with hW'
  have hW'o : IsOpen W' := (hC.isOpen.preimage continuous_subtype_val).preimage e.symm.continuous
  have hpre : _root_.IsPreconnected (Subtype.val ⁻¹' C : Set U) := by
    rw [← IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
      inter_eq_right.2 h]
    exact hC.isPreconnected
  have hW'c : _root_.IsPreconnected W' := by
    rw [hW', ← e.image_eq_preimage_symm]
    exact hpre.image _ e.continuous.continuousOn
  have hW'ne : W'.Nonempty := by
    obtain ⟨x, hx⟩ := hC.nonempty
    exact ⟨e ⟨x, h hx⟩, by simpa [hW'] using hx⟩
  -- `Ȟⁿ((ℝⁿ)⁺, (ℝⁿ)⁺ − W') → Ȟⁿ((ℝⁿ)⁺, ∞)` is bijective
  have hrV : Function.Bijective (restrictMap M n
      (singleton_infty_subset_onePointCompl W')).hom := by
    have hγ := bijective_cohomologyMap_onePointRestrict_infty_compl M n hW'o
    refine (Function.Bijective.of_comp_iff _ hγ).1 ?_
    have e₁ : ⇑(restrictMap M n (singleton_infty_subset_onePointCompl W')).hom ∘
        ⇑(cohomologyMap .rel M n (continuous_onePointRestrict hW'o) (punit_equivariant _)
          (onePointCompl_subset_preimage_onePointRestrict W')).hom =
        ⇑(cohomologyMap .rel M n (continuous_onePointRestrict hW'o) (punit_equivariant _)
          (singleton_infty_subset_preimage_onePointRestrict W')).hom :=
      funext fun x => restrictMap_cohomologyMap_apply M n _ _ _ _ x
    rw [e₁]
    exact bijective_cohomologyMap_onePointRestrict_infty_euclideanLift M hW'o hW'c hW'ne
  -- `Ȟⁿ(U⁺, U⁺ − C) → Ȟⁿ(U⁺, ∞)` is bijective
  have hE₁ := preimage_onePointCongr_singleton_infty e
  have hE₂ := preimage_onePointCongr_onePointCompl e C
  have hrU : Function.Bijective (restrictMap M n
      (singleton_infty_subset_compl_onePointTrace U C)).hom := by
    refine bijective_of_comp_eq (f := (cohomologyMap .rel M n e.onePointCongr.continuous
        (punit_equivariant _) hE₂.ge).hom)
      (f' := (restrictMap M n (singleton_infty_subset_onePointCompl W')).hom)
      (g' := (cohomologyMap .rel M n e.onePointCongr.continuous (punit_equivariant _)
        hE₁.ge).hom) (fun x => ?_) (bijective_cohomologyMap_homeomorph M n _ hE₂)
      hrV (bijective_cohomologyMap_homeomorph M n _ hE₁)
    rw [restrictMap_cohomologyMap_apply M n _ _ _
        ((singleton_infty_subset_compl_onePointTrace U C).trans hE₂.ge),
      cohomologyMap_restrictMap_apply]
  -- the square of the collapse `X⁺ → U⁺`
  refine bijective_of_comp_eq (f := (cohomologyMap .rel M n hc (punit_equivariant _)
      (onePointCompl_subset_preimage_compl_onePointTrace U C)).hom)
    (f' := (restrictMap M n (singleton_infty_subset_compl_onePointTrace U C)).hom)
    (g' := (cohomologyMap .rel M n hc (punit_equivariant _)
      (onePointCompl_subset_preimage_onePointRestrict U)).hom) (fun x => ?_)
    (bijective_cohomologyMap_onePointRestrict_onePointCompl M n hUo hC.isOpen h) hrU
    (bijective_cohomologyMap_onePointRestrict_infty_compl M n hUo)
  rw [extendMap, restrictMap_cohomologyMap_apply M n _ _ _
      ((onePointCompl_mono h).trans (onePointCompl_subset_preimage_compl_onePointTrace U C)),
    cohomologyMap_restrictMap_apply]

end CellCohomology

end TopComb.Cech
