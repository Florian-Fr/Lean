module

public import TopComb.Polytopes.FacetGraphs
public import TopComb.Polytopes.FacetInequalities
public import TopComb.Polytopes.SimpleForms

/-!
# Truncation of a face of a polytope

A hyperplane `f = c` **cuts off the face** `L` of a polytope `P` if `f < c` at the vertices of `L`
and `f > c` at the other vertices of `P`. The truncation of `L` is the part of `P` where `f ≥ c`.

* `TopComb.Polytopes.IsFaceCut`: the definition.
* `TopComb.Polytopes.exists_isFaceCut`: every nonempty proper face can be cut off.
* `TopComb.Polytopes.IsFaceCut.isFacet_upperPart_iff`: the facets of the truncated polytope are the
  section by the hyperplane and the parts of the facets `F ≠ L` of `P`.
* `TopComb.Polytopes.IsFaceCut.exists_ge_iff`, `TopComb.Polytopes.IsFaceCut.exists_eq_iff`: a face
  `G` of `P` meets the truncated polytope if and only if `G` is not contained in `L`, and it meets
  the hyperplane if and only if in addition `G` meets `L`.
* `TopComb.Polytopes.IsSimple.mem_of_sInter_subset`: in a simple polytope a facet that contains a
  nonempty intersection of facets is one of these facets.

The truncation of a vertex is studied in `TopComb.Polytopes.VertexTruncations`.

## References

* G. Ewald, G. C. Shephard, *Stellar subdivisions of boundary complexes of convex polytopes*,
  Math. Ann. 210 (1974), 7–16.
* V. M. Buchstaber, T. E. Panov, *Toric topology*, Mathematical Surveys and Monographs 204, 2015.
-/

@[expose] public section

open Set Convex TopComb.Polytope

namespace TopComb.Polytopes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P L F G : Set E}
  {f : E →ₗ[ℝ] ℝ} {c : ℝ}

/-- The hyperplane `f = c` **cuts off the face** `L` of `P`: `L` is a nonempty proper face, `f < c`
at the vertices of `P` in `L`, and `f > c` at the vertices of `P` outside of `L`. -/
structure IsFaceCut (P L : Set E) (f : E →ₗ[ℝ] ℝ) (c : ℝ) : Prop where
  /-- `L` is a face. -/
  isFace : IsFace P L
  /-- `L` is not empty. -/
  nonempty : L.Nonempty
  /-- `L` is a proper face. -/
  ne : L ≠ P
  /-- The values at the vertices of `L` are smaller than `c`. -/
  lt : ∀ v ∈ P.extremePoints ℝ, v ∈ L → f v < c
  /-- The values at the other vertices are larger than `c`. -/
  gt : ∀ v ∈ P.extremePoints ℝ, v ∉ L → c < f v

/-- **Every nonempty proper face of a polytope can be cut off by a hyperplane.** -/
theorem exists_isFaceCut (hP : IsPolytope P) (hL : IsFace P L) (hne : L.Nonempty) (hLP : L ≠ P) :
    ∃ (f : E →ₗ[ℝ] ℝ) (c : ℝ), IsFaceCut P L f c := by
  obtain ⟨l, a, hle, rfl⟩ := exists_functional_of_isFace hL hne
  have hfin : (P.extremePoints ℝ).Finite := hP.extremePoints_finite
  let T : Set ℝ := l '' {v ∈ P.extremePoints ℝ | l v ≠ a}
  have hT : T.Finite := (hfin.subset (sep_subset _ _)).image _
  obtain ⟨b, hba, hb⟩ : ∃ b < a, ∀ t ∈ T, t < b := by
    have h : ∀ t ∈ T, t < a := by
      rintro _ ⟨v, hv, rfl⟩
      exact lt_of_le_of_ne (hle v hv.1.1) hv.2
    rcases T.eq_empty_or_nonempty with h0 | h0
    · exact ⟨a - 1, by linarith, by simp [h0]⟩
    · obtain ⟨m, hm, hmax⟩ := exists_max_image T id hT h0
      obtain ⟨b, hmb, hba⟩ := exists_between (h m hm)
      exact ⟨b, hba, fun t ht => (hmax t ht).trans_lt hmb⟩
  refine ⟨-l.toLinearMap, -b, hL, hne, hLP, fun v _ hvL => ?_, fun v hv hvL => ?_⟩
  · change -l v < -b
    rw [hvL.2]
    exact neg_lt_neg hba
  · exact neg_lt_neg (hb _ ⟨v, ⟨hv, fun h => hvL ⟨hv.1, h⟩⟩, rfl⟩)

namespace IsFaceCut

/-- The functional is smaller than `c` on `L`. -/
theorem lt_of_mem (h : IsFaceCut P L f c) (hP : IsPolytope P) {x : E} (hx : x ∈ L) : f x < c := by
  have h1 : convexHull ℝ (L.extremePoints ℝ) ⊆ {x | f x < c} := by
    refine convexHull_min (fun v hv => ?_) (convex_halfSpace_lt f.isLinear c)
    rw [h.isFace.extremePoints_eq] at hv
    exact h.lt v hv.1 hv.2
  exact h1 ((hP.of_isFace h.isFace).convexHull_extremePoints ▸ hx)

/-- A face has a point with `f > c` if and only if it is not contained in `L`. -/
theorem exists_gt_iff (h : IsFaceCut P L f c) (hP : IsPolytope P) (hG : IsFace P G) :
    (∃ x ∈ G, c < f x) ↔ ¬ G ⊆ L := by
  refine ⟨fun ⟨x, hx, hxc⟩ hGL => (h.lt_of_mem hP (hGL hx)).not_gt hxc, fun hGL => ?_⟩
  by_contra! hcon
  refine hGL ?_
  rw [(hP.of_isFace hG).convexHull_extremePoints]
  refine convexHull_min (fun v hv => ?_) (hP.of_isFace h.isFace).convex
  rw [hG.extremePoints_eq] at hv
  by_contra hvL
  exact (h.gt v hv.1 hvL).not_ge (hcon v hv.2)

/-- A face meets the truncated polytope if and only if it is not contained in `L`. -/
theorem exists_ge_iff (h : IsFaceCut P L f c) (hP : IsPolytope P) (hG : IsFace P G) :
    (∃ x ∈ G, c ≤ f x) ↔ ¬ G ⊆ L := by
  refine ⟨fun ⟨x, hx, hxc⟩ hGL => (h.lt_of_mem hP (hGL hx)).not_ge hxc, fun hGL => ?_⟩
  obtain ⟨x, hx, hxc⟩ := (h.exists_gt_iff hP hG).2 hGL
  exact ⟨x, hx, hxc.le⟩

/-- A face meets the hyperplane if and only if it meets `L` and is not contained in `L`. -/
theorem exists_eq_iff (h : IsFaceCut P L f c) (hP : IsPolytope P) (hG : IsFace P G) :
    (∃ x ∈ G, f x = c) ↔ (G ∩ L).Nonempty ∧ ¬ G ⊆ L := by
  constructor
  · rintro ⟨x, hx, hxc⟩
    refine ⟨?_, (h.exists_ge_iff hP hG).1 ⟨x, hx, hxc.ge⟩⟩
    by_contra hemp
    have h1 : convexHull ℝ (G.extremePoints ℝ) ⊆ {x | c < f x} := by
      refine convexHull_min (fun v hv => ?_) (convex_halfSpace_gt f.isLinear c)
      have hvG : v ∈ G := hv.1
      rw [hG.extremePoints_eq] at hv
      exact h.gt v hv.1 fun hvL => hemp ⟨v, hvG, hvL⟩
    exact (h1 ((hP.of_isFace hG).convexHull_extremePoints ▸ hx)).ne' hxc
  · rintro ⟨⟨x, hxG, hxL⟩, hGL⟩
    obtain ⟨y, hy, hyc⟩ := (h.exists_gt_iff hP hG).2 hGL
    obtain ⟨z, hz, hzc⟩ := ((hP.of_isFace hG).convex.linear_image f).ordConnected.out
      (mem_image_of_mem f hxG) (mem_image_of_mem f hy) ⟨(h.lt_of_mem hP hxL).le, hyc.le⟩
    exact ⟨z, hz, hzc⟩

theorem exists_gt (h : IsFaceCut P L f c) (hP : IsPolytope P) : ∃ x ∈ P, c < f x :=
  (h.exists_gt_iff hP (isFace_self P)).2 fun h' => h.ne (h.isFace.subset.antisymm h')

theorem exists_lt (h : IsFaceCut P L f c) (hP : IsPolytope P) : ∃ x ∈ P, f x < c :=
  h.nonempty.elim fun x hx => ⟨x, h.isFace.subset hx, h.lt_of_mem hP hx⟩

/-- The truncation does not change the dimension. -/
theorem affineDim_upperPart (h : IsFaceCut P L f c) (hP : IsPolytope P) :
    affineDim (upperPart P f c) = affineDim P := by
  obtain ⟨x, hx, hxc⟩ := h.exists_gt hP
  exact affineDim_inter_halfspace hP.convex hx hxc

variable [FiniteDimensional ℝ E]

/-- A facet `F ≠ L` is not contained in `L`. -/
theorem not_subset_of_isFacet (h : IsFaceCut P L f c) (hP : IsPolytope P) (hF : IsFacet P F)
    (hFL : F ≠ L) : ¬ F ⊆ L := fun hs => hFL (hF.eq_of_subset hP h.isFace h.ne hs)

/-- The part of a facet `F ≠ L` is a facet of the truncated polytope. -/
theorem isFacet_inter (h : IsFaceCut P L f c) (hP : IsPolytope P) (hF : IsFacet P F)
    (hFL : F ≠ L) : IsFacet (upperPart P f c) (F ∩ {x | c ≤ f x}) := by
  obtain ⟨x, hx, hxc⟩ := (h.exists_gt_iff hP hF.1).2 (h.not_subset_of_isFacet hP hF hFL)
  exact isFacet_inter_upperPart hP hF hx hxc

/-- Different facets other than `L` have different parts. -/
theorem injOn_inter (h : IsFaceCut P L f c) (hP : IsPolytope P) :
    InjOn (fun F => F ∩ {x | c ≤ f x}) {F | IsFacet P F ∧ F ≠ L} := by
  intro F hF G hG hFG
  obtain ⟨x, hx, hxc⟩ := (h.exists_gt_iff hP hF.1.1).2 (h.not_subset_of_isFacet hP hF.1 hF.2)
  obtain ⟨y, hy, hyc⟩ := (h.exists_gt_iff hP hG.1.1).2 (h.not_subset_of_isFacet hP hG.1 hG.2)
  exact eq_of_inter_halfspace_eq hP hF.1.1 hG.1.1 hx hxc hy hyc hFG

/-- The part of a facet is not the section by the hyperplane. -/
theorem inter_ne_level (h : IsFaceCut P L f c) (hP : IsPolytope P) (hF : IsFacet P F)
    (hFL : F ≠ L) : F ∩ {x | c ≤ f x} ≠ {x ∈ P | f x = c} := by
  obtain ⟨x, hx, hxc⟩ := (h.exists_gt_iff hP hF.1).2 (h.not_subset_of_isFacet hP hF hFL)
  intro heq
  have h1 : x ∈ {x ∈ P | f x = c} := heq ▸ ⟨hx, hxc.le⟩
  exact hxc.ne' h1.2

/-- The section by the hyperplane is a facet of the truncated polytope. -/
theorem isFacet_level (h : IsFaceCut P L f c) (hP : IsPolytope P) :
    IsFacet (upperPart P f c) {x ∈ P | f x = c} := by
  obtain ⟨x, hx, hxc⟩ := h.exists_lt hP
  obtain ⟨y, hy, hyc⟩ := h.exists_gt hP
  exact Polytopes.isFacet_level hP hx hxc hy hyc

/-- **The facets of the truncated polytope**: the section by the hyperplane, and the parts of the
facets `F ≠ L` of `P`. -/
theorem isFacet_upperPart_iff (h : IsFaceCut P L f c) (hP : IsPolytope P) :
    IsFacet (upperPart P f c) G ↔
      G = {x ∈ P | f x = c} ∨ ∃ F, IsFacet P F ∧ F ≠ L ∧ G = F ∩ {x | c ≤ f x} := by
  refine ⟨fun hG => ?_, ?_⟩
  · by_cases hy : ∃ y ∈ G, c < f y
    · obtain ⟨y, hyG, hyc⟩ := hy
      obtain ⟨F, hFP, rfl⟩ := exists_isFace_of_isFace_upperPart hP.convex hG.1 hyG hyc
      have h1 := affineDim_inter_halfspace (hP.of_isFace hFP).convex hyG.1 hyc
      have h2 := h.affineDim_upperPart hP
      have h3 := hG.2.2.2
      refine .inr ⟨F, ⟨hFP, ⟨y, hyG.1⟩, fun h => ?_, by omega⟩, ?_, rfl⟩
      · have h4 : affineDim F = affineDim P := congrArg affineDim h
        omega
      · rintro rfl
        exact (h.lt_of_mem hP hyG.1).not_gt hyc
    · push Not at hy
      have hsub : G ⊆ {z ∈ P | f z = c} := fun z hz =>
        ⟨(hG.1.subset hz).1, (hy z hz).antisymm (hG.1.subset hz).2⟩
      have hN := h.isFacet_level hP
      exact .inl (hG.eq_of_subset (isPolytope_upperPart hP f c) hN.1 hN.2.2.1 hsub)
  · rintro (rfl | ⟨F, hF, hFL, rfl⟩)
    · exact h.isFacet_level hP
    · exact h.isFacet_inter hP hF hFL

end IsFaceCut

/-- **Facets that contain an intersection of facets.** If the facet `H` of a simple polytope
contains a nonempty intersection of facets, then it is one of them. -/
theorem IsSimple.mem_of_sInter_subset [FiniteDimensional ℝ E] (hP : IsPolytope P)
    (hs : IsSimple P) {T : Set (Set E)} (hT : ∀ F ∈ T, IsFacet P F)
    (hne : (P ∩ ⋂₀ T).Nonempty) {H : Set E} (hH : IsFacet P H) (hTH : P ∩ ⋂₀ T ⊆ H) : H ∈ T := by
  obtain ⟨v, hv, hvT⟩ := exists_extremePoint_mem hP (isFace_sInter hP fun F hF => (hT F hF).1) hne
  let V : FaceLattice P := vertexFace hP hv
  obtain ⟨n, ⟨e⟩⟩ := (isSimple_iff_isBooleanPoset hP).1 hs V
    (FaceLattice.ne_bot_iff.2 (singleton_nonempty v))
  have := Fact.mk hP
  -- facets through `v` correspond to complements of points
  have key {J : Set E} (hJ : IsFacet P J) (hvJ : v ∈ J) :
      ∃ a : Fin n, e ⟨⟨J, hJ.1⟩, singleton_subset_iff.2 hvJ⟩ = {a}ᶜ := by
    have h1 : IsCoatom (⟨J, hJ.1⟩ : FaceLattice P) := hJ.isCoatom hP
    have h2 : IsCoatom (e ⟨⟨J, hJ.1⟩, singleton_subset_iff.2 hvJ⟩) := by
      rw [OrderIso.isCoatom_iff]
      refine ⟨fun h => h1.1 (congrArg Subtype.val h), fun X hX => Subtype.ext (h1.2 X.1 hX)⟩
    obtain ⟨a, ha⟩ := Set.isAtom_iff.1 (isAtom_compl.2 h2)
    exact ⟨a, by rw [← ha, compl_compl]⟩
  have hvH : v ∈ H := hTH hvT
  obtain ⟨a, ha⟩ := key hH hvH
  by_contra hHT
  let K := e.symm {a}
  have h1 : K.1.1 ⊆ P ∩ ⋂₀ T := by
    refine subset_inter K.1.2.subset (subset_sInter fun J hJ => ?_)
    have hvJ : v ∈ J := hvT.2 J hJ
    obtain ⟨b, hb⟩ := key (hT J hJ) hvJ
    have hab : a ≠ b := by
      rintro rfl
      have h3 := e.injective (ha.trans hb.symm)
      have h4 : H = J := congrArg (fun X : Set.Ici V => X.1.1) h3
      exact hHT (h4 ▸ hJ)
    have h5 : K ≤ ⟨⟨J, (hT J hJ).1⟩, singleton_subset_iff.2 hvJ⟩ := by
      rw [← e.le_iff_le, hb, e.apply_symm_apply]
      exact singleton_subset_iff.2 hab
    exact h5
  have h2 : K ≤ ⟨⟨H, hH.1⟩, singleton_subset_iff.2 hvH⟩ := h1.trans hTH
  rw [← e.le_iff_le, ha, e.apply_symm_apply] at h2
  exact h2 (mem_singleton a) rfl

/-- **The codimension of a face of a simple polytope** is the number of the facets that define
it. -/
theorem IsSimple.affineDim_sInter_add_ncard [FiniteDimensional ℝ E] (hP : IsPolytope P)
    (hs : IsSimple P) {T : Set (Set E)} (hT : ∀ F ∈ T, IsFacet P F)
    (hne : (P ∩ ⋂₀ T).Nonempty) : affineDim (P ∩ ⋂₀ T) + T.ncard = affineDim P := by
  have hface : IsFace P (P ∩ ⋂₀ T) := isFace_sInter hP fun F hF => (hT F hF).1
  have h1 := hs.ncard_facets_superset hP hface hne
  have h2 : {H | IsFacet P H ∧ P ∩ ⋂₀ T ⊆ H} = T := by
    ext H
    exact ⟨fun hH => hs.mem_of_sInter_subset hP hT hne hH.1 hH.2,
      fun hH => ⟨hT H hH, fun y hy => hy.2 H hH⟩⟩
  rw [h2] at h1
  have h3 := affineDim_mono hface.subset
  omega

/-- **The facets of a face of a simple polytope.** If the face `H` is the intersection of the facets
in `T`, then every facet `F` outside of `T` that meets `H` gives a facet `H ∩ F` of `H`. -/
theorem IsSimple.isFacet_sInter_inter [FiniteDimensional ℝ E] (hP : IsPolytope P)
    (hs : IsSimple P) {T : Set (Set E)} (hT : ∀ F ∈ T, IsFacet P F) {F : Set E} (hF : IsFacet P F)
    (hFT : F ∉ T) (hne : (P ∩ ⋂₀ T ∩ F).Nonempty) :
    IsFacet (P ∩ ⋂₀ T) (P ∩ ⋂₀ T ∩ F) := by
  have hface : IsFace P (P ∩ ⋂₀ T) := isFace_sInter hP fun F hF => (hT F hF).1
  have hins : P ∩ ⋂₀ insert F T = P ∩ ⋂₀ T ∩ F := by
    rw [sInter_insert, inter_comm F, inter_assoc]
  have hT' : ∀ G ∈ insert F T, IsFacet P G := by
    rintro G (rfl | hG)
    exacts [hF, hT G hG]
  have h1 := hs.affineDim_sInter_add_ncard hP hT (hne.mono inter_subset_left)
  have h2 := hs.affineDim_sInter_add_ncard hP hT' (hins ▸ hne)
  rw [hins, ncard_insert_of_notMem hFT ((finite_facets hP).subset hT)] at h2
  refine ⟨isFace_of_subset (hface.inter hF.1) hface inter_subset_left, hne, fun h => ?_, by omega⟩
  rw [h] at h2
  omega

/-- Different facets outside of `T` give different facets of the face defined by `T`. -/
theorem IsSimple.eq_of_sInter_inter_eq [FiniteDimensional ℝ E] (hP : IsPolytope P)
    (hs : IsSimple P) {T : Set (Set E)} (hT : ∀ F ∈ T, IsFacet P F) {F G : Set E}
    (hF : IsFacet P F) (hG : IsFacet P G) (hFT : F ∉ T) (hne : (P ∩ ⋂₀ T ∩ F).Nonempty)
    (hFG : P ∩ ⋂₀ T ∩ F = P ∩ ⋂₀ T ∩ G) : F = G := by
  have hins : P ∩ ⋂₀ insert G T = P ∩ ⋂₀ T ∩ G := by
    rw [sInter_insert, inter_comm G, inter_assoc]
  have hT' : ∀ H ∈ insert G T, IsFacet P H := by
    rintro H (rfl | hH)
    exacts [hG, hT H hH]
  refine (hs.mem_of_sInter_subset hP hT' (hins ▸ hFG ▸ hne) hF ?_).resolve_right hFT
  rw [hins, ← hFG]
  exact inter_subset_right

end TopComb.Polytopes
