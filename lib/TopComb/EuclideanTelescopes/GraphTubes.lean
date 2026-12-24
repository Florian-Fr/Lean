module

public import TopComb.EuclideanTelescopes.OpenCells
public import TopComb.EuclideanTelescopes.Telescope
public import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
public import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Topology.UrysohnsLemma

/-!
# Tubes about graphs and the telescope of a null-homotopic map

Let `U` be an open subset of a finite-dimensional normed space `E`, let `δ : U → (0, ∞)` be
continuous such that the ball of radius `δ(w)` about `w ∈ U` lies in `U`, and let `h : U → U` be a
map. Then

`e(x, y) = (h(x) + δ(h(x)) y / √(1 + ‖y‖²), x)`

is an open embedding of `U × E` in itself (`TopComb.isOpenEmbedding_graphTube`). Its image is a tube
about the graph of `h`. If `h` is homotopic to a constant, then on every compact set `e` agrees with
an open embedding of `E × E`, constructed in the same way from an extension of `h` to `E`. By
Brown's theorem on increasing unions of open cells the telescope of `e` is homeomorphic to `E × E`
(`TopComb.nonempty_homeomorph_telescope_graphTube`).
-/

@[expose] public section

noncomputable section

open Set Topology Function Metric

namespace TopComb

section Squash

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The open embedding `y ↦ y / √(1 + ‖y‖²)` of a normed space onto its open unit ball. -/
def ballSquash (y : E) : E := (√(1 + ‖y‖ ^ 2))⁻¹ • y

theorem isOpenEmbedding_ballSquash : IsOpenEmbedding (ballSquash : E → E) :=
  OpenPartialHomeomorph.univUnitBall.isOpenEmbedding rfl

theorem norm_ballSquash_lt (y : E) : ‖ballSquash y‖ < 1 :=
  mem_ball_zero_iff.1 (OpenPartialHomeomorph.univUnitBall.map_source (mem_univ y))

theorem continuous_ballSquash : Continuous (ballSquash : E → E) :=
  isOpenEmbedding_ballSquash.continuous

end Squash

section Extension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Z : Type*} [TopologicalSpace Z]

/-- **Extension of null-homotopic maps**: let `U` be open in `ℝⁿ` and let `h : U → Z` be homotopic
to a constant. For every compact set `K ⊆ U` there is a map `ℝⁿ → Z` which agrees with `h` on
`K`. -/
theorem exists_extend_of_nullhomotopic {U : Set E} (hU : IsOpen U) {h : C(U, Z)}
    (hh : h.Nullhomotopic) {K : Set U} (hK : IsCompact K) :
    ∃ H : C(E, Z), ∀ x ∈ K, H x = h x := by
  classical
  have : ProperSpace E := FiniteDimensional.proper_real E
  obtain ⟨z, ⟨F⟩⟩ := hh
  have hK' : IsCompact (Subtype.val '' K) := hK.image continuous_subtype_val
  have hKU : Subtype.val '' K ⊆ U := by
    rintro _ ⟨x, -, rfl⟩
    exact x.2
  obtain ⟨L, hL, hKL, hLU⟩ := exists_compact_between hK' hU hKU
  obtain ⟨t, ht0, ht1, ht⟩ := exists_continuous_zero_one_of_isClosed hK'.isClosed
    isOpen_interior.isClosed_compl (disjoint_compl_right_iff_subset.2 hKL)
  let t' : E → unitInterval := fun x => ⟨t x, ht x⟩
  have ht' : Continuous t' := t.continuous.subtype_mk _
  let H : E → Z := fun x => if hx : x ∈ U then F (t' x, ⟨x, hx⟩) else z
  have hHL (x) (hx : x ∉ L) : H x = z := by
    by_cases hxU : x ∈ U
    · have h1 : t' x = 1 := Subtype.ext (ht1 fun h => hx (interior_subset h))
      simp only [H, dite_eq_left hxU, h1]
      exact F.apply_one _
    · exact dite_eq_right hxU
  refine ⟨⟨H, continuous_iff_continuousAt.2 fun x => ?_⟩, fun x hx => ?_⟩
  · by_cases hxL : x ∈ L
    · have hxU := hLU hxL
      have h1 : IsOpenEmbedding (Subtype.val : U → E) := hU.isOpenEmbedding_subtypeVal
      refine (h1.continuousAt_iff (x := ⟨x, hxU⟩)).1 ?_
      have h2 : H ∘ Subtype.val = fun x : U => F (t' x, x) := by
        ext x
        exact dite_eq_left x.2
      rw [h2]
      exact (F.continuous.comp ((ht'.comp continuous_subtype_val).prodMk
        continuous_id)).continuousAt
    · refine (continuousAt_const (y := z)).congr ?_
      filter_upwards [hL.isClosed.isOpen_compl.mem_nhds hxL] with y hy
      exact (hHL y hy).symm
  · have h0 : t' x = 0 := Subtype.ext (ht0 (mem_image_of_mem _ hx))
    change H x = h x
    simp only [H, dite_eq_left x.2, h0]
    exact F.apply_zero _

end Extension

section Tube

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {B : Type*} [TopologicalSpace B]

/-- **The tube about a graph**: for maps `H : B → E` and `s : B → (0, ∞)` the map
`(b, y) ↦ (H(b) + s(b) y / √(1 + ‖y‖²), b)` is an open embedding of `B × E` in `E × B`. -/
theorem isOpenEmbedding_tube {H : B → E} {s : B → ℝ} (hH : Continuous H) (hs : Continuous s)
    (hpos : ∀ b, 0 < s b) :
    IsOpenEmbedding fun p : B × E => (H p.1 + s p.1 • ballSquash p.2, p.1) := by
  let g : B × E ≃ₜ E × B :=
    { toFun := fun p => (H p.1 + s p.1 • p.2, p.1)
      invFun := fun p => (p.2, (s p.2)⁻¹ • (p.1 - H p.2))
      left_inv := fun p => by
        simp only [add_sub_cancel_left, inv_smul_smul₀ (hpos p.1).ne']
      right_inv := fun p => by
        simp only [smul_inv_smul₀ (hpos p.2).ne', add_sub_cancel]
      continuous_toFun := by fun_prop
      continuous_invFun := by
        have : Continuous fun p : E × B => (s p.2)⁻¹ :=
          (hs.comp continuous_snd).inv₀ fun p => (hpos p.2).ne'
        fun_prop }
  exact g.isOpenEmbedding.comp (IsOpenEmbedding.id.prodMap isOpenEmbedding_ballSquash)

variable {U : Set E} {δ : U → ℝ}

theorem graphTube_mem (hδ : ∀ w, 0 < δ w) (hball : ∀ w : U, ball (w : E) (δ w) ⊆ U) (w : U)
    (y : E) : (w : E) + δ w • ballSquash y ∈ U := by
  refine hball w ?_
  rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (hδ w).le]
  exact mul_lt_of_lt_one_right (hδ w) (norm_ballSquash_lt y)

/-- **The open embedding defined by a map to an open set**: for maps `i : B → E` and `H : B → U`
the map `(b, y) ↦ (H(b) + δ(H(b)) y / √(1 + ‖y‖²), i(b))` from `B × E` to `U × E`. -/
def graphTube (hδ : ∀ w, 0 < δ w) (hball : ∀ w : U, ball (w : E) (δ w) ⊆ U) (i : B → E)
    (H : B → U) (p : B × E) : U × E :=
  (⟨(H p.1 : E) + δ (H p.1) • ballSquash p.2, graphTube_mem hδ hball _ _⟩, i p.1)

theorem isOpenEmbedding_graphTube (hU : IsOpen U) (hδ : ∀ w, 0 < δ w)
    (hball : ∀ w : U, ball (w : E) (δ w) ⊆ U) (hδc : Continuous δ) {i : B → E}
    (hi : IsOpenEmbedding i) {H : B → U} (hH : Continuous H) :
    IsOpenEmbedding (graphTube hδ hball i H) := by
  have h1 : IsOpenEmbedding (Prod.map Subtype.val id : U × E → E × E) :=
    hU.isOpenEmbedding_subtypeVal.prodMap .id
  refine .of_comp _ h1 ?_
  exact (IsOpenEmbedding.id.prodMap hi).comp (isOpenEmbedding_tube
    (continuous_subtype_val.comp hH) (hδc.comp hH) fun b => hδ _)

variable [FiniteDimensional ℝ E]

/-- **Compact sets and open cells**: if `h : U → U` is homotopic to a constant, then the image under
`graphTube Subtype.val h` of a compact set lies in the image of an open embedding of `E × E`. -/
theorem exists_cell_graphTube (hU : IsOpen U) (hδ : ∀ w, 0 < δ w)
    (hball : ∀ w : U, ball (w : E) (δ w) ⊆ U) (hδc : Continuous δ) {h : C(U, U)}
    (hh : h.Nullhomotopic) {C : Set (U × E)} (hC : IsCompact C) :
    ∃ φ : E × E → U × E, IsOpenEmbedding φ ∧
      graphTube hδ hball Subtype.val h '' C ⊆ range φ := by
  obtain ⟨H, hH⟩ := exists_extend_of_nullhomotopic hU hh (hC.image continuous_fst)
  refine ⟨graphTube hδ hball id H, isOpenEmbedding_graphTube hU hδ hball hδc .id H.continuous, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  refine ⟨((p.1 : E), p.2), ?_⟩
  simp only [graphTube, id, hH p.1 (mem_image_of_mem _ hp)]

/-- **The telescope of a null-homotopic map**: let `h : U → U` be homotopic to a constant. The
telescope of the open embedding `(x, y) ↦ (h(x) + δ(h(x)) y / √(1 + ‖y‖²), x)` of `U × E` in itself
is homeomorphic to `E × E`. -/
theorem nonempty_homeomorph_telescope_graphTube (hU : IsOpen U) (hδ : ∀ w, 0 < δ w)
    (hball : ∀ w : U, ball (w : E) (δ w) ⊆ U) (hδc : Continuous δ) {h : C(U, U)}
    (hh : h.Nullhomotopic) :
    Nonempty (E × E ≃ₜ Telescope (isOpenEmbedding_graphTube hU hδ hball hδc
      hU.isOpenEmbedding_subtypeVal h.continuous)) := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  have : LocallyCompactSpace U := hU.locallyCompactSpace
  refine nonempty_homeomorph_of_forall_compact_subset_cell fun C hC => ?_
  obtain ⟨n, hn⟩ := Telescope.exists_subset_range_stage hC
  have hC' : IsCompact (Telescope.stage _ n ⁻¹' C) := by
    rwa [(Telescope.isOpenEmbedding_stage n).isInducing.isCompact_iff,
      image_preimage_eq_of_subset hn]
  obtain ⟨φ, hφ, hCφ⟩ := exists_cell_graphTube hU hδ hball hδc hh hC'
  refine ⟨Telescope.stage _ (n + 1) ∘ φ, (Telescope.isOpenEmbedding_stage _).comp hφ,
    fun y hy => ?_⟩
  obtain ⟨x, rfl⟩ := hn hy
  obtain ⟨z, hz⟩ := hCφ (mem_image_of_mem _ hy)
  exact ⟨z, (congrArg _ hz).trans (Telescope.stage_succ n x)⟩

end Tube

end TopComb
