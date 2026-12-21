module

public import TopComb.Cech.ConvexUnions
public import TopComb.Cech.ManifoldCells
public import TopComb.Dimension.PaperLib

/-!
# Local finiteness of the Čech cohomology of locally Euclidean spaces

Let `R` be a Noetherian ring, `M` a finitely generated `R`-module, `Y` a paracompact, locally
compact Hausdorff space and `A ⊆ Y` closed; every subset `S ⊆ Y` carries the trace `A ∩ S`. A set
`K ⊆ Y` has *finitely generated images* (`Cech.HasFiniteImages A M K`) if for every compact
neighbourhood `L` of `K` the image of the restriction `Ȟⁱ(L, A ∩ L; M) → Ȟⁱ(K, A ∩ K; M)` is
finitely generated, in every degree. This is the property behind "`M` is cohomologically locally
connected" in G. E. Bredon, *Introduction to Compact Transformation Groups*, proof of Lemma IV.10.1
(p. 218).

* `Cech.hasFiniteImages_of_subset_cell`: a compact subset `K` of an open `n`-cell `U` missing `A`
  has finitely generated images. In the coordinates of `U`, `K` has a neighbourhood inside `L`
  that is a finite union of closed balls, whose cohomology is finitely generated
  (`Cech.module_finite_cohomology_biUnion_image_convex`).
* `Cech.hasFiniteImages_of_isCompact`: every compact `K ⊆ Y` each of whose points lies in an open
  `n`-cell missing `A` has finitely generated images. `K` is a finite union of compact subsets of
  cells, and the step `K = K₁ ∪ K₂` is the Mayer–Vietoris sequence of two closed subsets on three
  levels `K ⊆ L₁'' ∪ L₂'' ⊆ L₁ ∪ L₂` of neighbourhoods (`Cech.fg_map_of_exact`): the images in
  `Ȟⁱ(L₁'') × Ȟⁱ(L₂'')` and the images from `Ȟⁱ⁻¹(L₁'' ∩ L₂'')` in `Ȟⁱ⁻¹(K₁ ∩ K₂)` are finitely
  generated (`K₁ ∩ K₂` is a union of fewer compact subsets of cells).
* `Cech.module_finite_cohomology_of_isLocallyEuclidean`: a compact Hausdorff space that is locally
  Euclidean of dimension `n` has finitely generated Čech cohomology `Ȟⁱ(X; M)` in every degree,
  zero above `n` (`Cech.subsingleton_cohomology_of_isLocallyEuclidean_of_compactSpace`), with the
  mod `p` form `Cech.module_finite_cohomology_fieldCoeff_of_isLocallyEuclidean`.
-/

@[expose] public section

noncomputable section

open Set Topology CategoryTheory

universe u v

namespace TopComb.Cech

section Algebra

variable {R : Type v} [CommRing R] [IsNoetherianRing R]

/-- **Submodules of finitely generated submodules are finitely generated** over a Noetherian
ring. -/
theorem fg_of_le_fg {V : Type*} [AddCommGroup V] [Module R V] {N N' : Submodule R V}
    (h : N' ≤ N) (hN : N.FG) : N'.FG := by
  have := isNoetherian_of_fg_of_noetherian N hN
  exact Submodule.FG.of_le_of_isNoetherian h

/-- **Images through an exact sequence**: let `D → T → B` be exact at `T` (`ker α ≤ im δ`),
`t : T → T'` linear and `S ⊆ T` a submodule over a Noetherian ring. If `α(S)` and `t(im δ)` are
finitely generated, so is `t(S)`. -/
theorem fg_map_of_exact {T B D T' : Type*} [AddCommGroup T] [AddCommGroup B] [AddCommGroup D]
    [AddCommGroup T'] [Module R T] [Module R B] [Module R D] [Module R T']
    (α : T →ₗ[R] B) (δ : D →ₗ[R] T) (hex : LinearMap.ker α ≤ LinearMap.range δ)
    (t : T →ₗ[R] T') {S : Submodule R T} (hS : (S.map α).FG)
    (hδ : (LinearMap.range (t ∘ₗ δ)).FG) : (S.map t).FG := by
  classical
  obtain ⟨g, hg⟩ := hS
  have hpre : ∀ b ∈ (g : Set B), ∃ s ∈ S, α s = b := fun b hb => by
    have : b ∈ S.map α := hg ▸ Submodule.subset_span hb
    exact this
  choose! f hfS hf using hpre
  set S₀ : Submodule R T := Submodule.span R (f '' g)
  have hle : S ≤ S₀ ⊔ LinearMap.ker α := by
    intro s hs
    have hmap : S.map α ≤ S₀.map α := by
      rw [← hg, Submodule.span_le]
      intro b hb
      exact ⟨f b, Submodule.subset_span ⟨b, hb, rfl⟩, hf b hb⟩
    obtain ⟨s₀, hs₀, he⟩ := hmap ⟨s, hs, rfl⟩
    refine Submodule.mem_sup.2 ⟨s₀, hs₀, s - s₀, ?_, add_sub_cancel _ _⟩
    rw [LinearMap.mem_ker, map_sub, he, sub_self]
  have hle' : S.map t ≤ S₀.map t ⊔ LinearMap.range (t ∘ₗ δ) := by
    refine (Submodule.map_mono hle).trans ?_
    rw [Submodule.map_sup, LinearMap.range_comp]
    exact sup_le_sup_left (Submodule.map_mono hex) _
  refine fg_of_le_fg hle' (Submodule.FG.sup ?_ hδ)
  exact (Submodule.fg_span ((g.finite_toSet.image f))).map t

end Algebra

section Images

variable {Y : Type u} [TopologicalSpace Y] (A : Set Y) {R : Type v} [CommRing R]
  (M : ModuleCat.{max u v} R)

/-- **Finitely generated images** (Bredon, p. 218, "cohomologically locally connected"): for every
compact `L ⊆ Y` with `K ⊆ int L` and every `i`, the image of the restriction
`Ȟⁱ(L, A ∩ L; M) → Ȟⁱ(K, A ∩ K; M)` is finitely generated. -/
def HasFiniteImages (K : Set Y) : Prop :=
  ∀ L : Set Y, IsCompact L → ∀ (hKL : K ⊆ interior L) (i : ℕ),
    (LinearMap.range (subsetRestrict A M i (hKL.trans interior_subset)).hom).FG

variable {A M}

theorem HasFiniteImages.congr {K K' : Set Y} (h : K = K') (hK : HasFiniteImages A M K) :
    HasFiniteImages A M K' := by
  subst h
  exact hK

/-- Images shrink along larger sets: the image from `L` lies in the image from `L' ⊆ L`. -/
theorem range_subsetRestrict_le {K L' L : Set Y} (h₁ : K ⊆ L') (h₂ : L' ⊆ L) (i : ℕ) :
    LinearMap.range (subsetRestrict A M i (h₁.trans h₂)).hom ≤
      LinearMap.range (subsetRestrict A M i h₁).hom := by
  rintro _ ⟨x, rfl⟩
  exact ⟨_, subsetRestrict_apply_apply h₁ h₂ x⟩

/-- The image along a composite of restrictions. -/
theorem range_subsetRestrict_eq_map {K L' L : Set Y} (h₁ : K ⊆ L') (h₂ : L' ⊆ L) (i : ℕ) :
    LinearMap.range (subsetRestrict A M i (h₁.trans h₂)).hom =
      (LinearMap.range (subsetRestrict A M i h₂).hom).map (subsetRestrict A M i h₁).hom := by
  rw [← LinearMap.range_comp]
  congr 1
  ext x
  exact (subsetRestrict_apply_apply h₁ h₂ x).symm

variable [IsNoetherianRing R]

/-- **Finitely generated images, from one intermediate set**: if `K ⊆ L' ⊆ L` and the image of
`Ȟⁱ(L') → Ȟⁱ(K)` is finitely generated, so is that of `Ȟⁱ(L) → Ȟⁱ(K)`. -/
theorem fg_range_subsetRestrict_of_le {K L' L : Set Y} (h₁ : K ⊆ L') (h₂ : L' ⊆ L) {i : ℕ}
    (h : (LinearMap.range (subsetRestrict A M i h₁).hom).FG) :
    (LinearMap.range (subsetRestrict A M i (h₁.trans h₂)).hom).FG :=
  fg_of_le_fg (range_subsetRestrict_le h₁ h₂ i) h

end Images

section Cells

variable {Y : Type u} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {A : Set Y}
  {R : Type v} [CommRing R] [IsNoetherianRing R] {M : ModuleCat.{max u v} R} [Module.Finite R M]
  {n : ℕ}

/-- **Compact subsets of a cell have finitely generated images**: for an open `n`-cell `U ⊆ Y`
missing the closed set `A` and a compact `K ⊆ U`, the image of `Ȟⁱ(L, A ∩ L; M) →
Ȟⁱ(K, A ∩ K; M)` is finitely generated for every compact neighbourhood `L` of `K`. -/
theorem hasFiniteImages_of_subset_cell (hA : IsClosed A) {U : Set Y} (hU : IsOpenCell n U)
    (hUA : Disjoint U A) {K : Set Y} (hK : IsCompact K) (hKU : K ⊆ U) :
    HasFiniteImages A M K := by
  intro L _ hKL i
  obtain ⟨φ, hφ, hφU⟩ := hU.exists_isOpenEmbedding
  have hKr : K ⊆ range φ := hφU ▸ hKU
  have hK' : IsCompact (φ ⁻¹' K) := (hφ.isInducing.isCompact_preimage_iff hKr).2 hK
  have hV : IsOpen (φ ⁻¹' interior L) := isOpen_interior.preimage hφ.continuous
  obtain ⟨δ, hδ, hδV⟩ := hK'.exists_cthickening_subset_open hV (preimage_mono hKL)
  obtain ⟨t, htK, htf, hcov⟩ := finite_cover_balls_of_compact hK' hδ
  set T := htf.toFinset
  set Q : Set Y := ⋃ x ∈ T, φ '' Metric.closedBall x δ with hQ
  have hKQ : K ⊆ Q := by
    intro y hy
    obtain ⟨z, rfl⟩ := hKr hy
    obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.1 (hcov hy)
    exact mem_iUnion₂.2 ⟨x, htf.mem_toFinset.2 hx, z, Metric.ball_subset_closedBall hzx, rfl⟩
  have hQL : Q ⊆ L := by
    refine iUnion₂_subset fun x hx => ?_
    rintro _ ⟨z, hz, rfl⟩
    exact interior_subset (hδV (Metric.closedBall_subset_cthickening
      (htK (htf.mem_toFinset.1 hx)) δ hz))
  have hfin := module_finite_cohomology_biUnion_image_convex M hA hφ.isEmbedding
    (hφU.symm ▸ hUA) T (fun x => Metric.closedBall x δ)
    (fun x _ => isCompact_closedBall x δ) (fun x _ => convex_closedBall x δ) i
  refine fg_range_subsetRestrict_of_le hKQ hQL ?_
  rw [LinearMap.range_eq_map]
  exact (Module.Finite.fg_top).map _

end Cells

section Unions

variable {Y : Type u} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y]
  [LocallyCompactSpace Y] {A : Set Y} {R : Type v} [CommRing R] [IsNoetherianRing R]
  {M : ModuleCat.{max u v} R} [Module.Finite R M] {n : ℕ}

/-- **Finite unions of compact subsets of cells have finitely generated images**: for compact
sets `F j`, `j ∈ s`, each contained in an open `n`-cell missing the closed set `A`, the union
`⋃ F j` has finitely generated images. The step `K₁ ∪ K₂` is the Mayer–Vietoris sequence of two
closed subsets on the levels `K₁ ∪ K₂ ⊆ L₁'' ∪ L₂'' ⊆ L₁ ∪ L₂`. -/
theorem hasFiniteImages_biUnion (hA : IsClosed A) {ι : Type*} (s : Finset ι) :
    ∀ F : ι → Set Y, (∀ j ∈ s, IsCompact (F j) ∧
      ∃ U, IsOpenCell n U ∧ Disjoint U A ∧ F j ⊆ U) →
      HasFiniteImages A M (⋃ j ∈ s, F j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro F _ L _ hKL i
    have : IsEmpty ↥(⋃ j ∈ (∅ : Finset ι), F j) := by
      simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty]
      infer_instance
    have := subsingleton_cohomology_of_isEmpty (G := PUnit.{1})
      (Subtype.val ⁻¹' A : Set ↥(⋃ j ∈ (∅ : Finset ι), F j)) .rel M i
    rw [Submodule.eq_bot_of_subsingleton (p := LinearMap.range _)]
    exact Submodule.fg_bot
  | insert a s ha ih =>
    intro F hF
    refine HasFiniteImages.congr (Finset.set_biUnion_insert a s F).symm ?_
    obtain ⟨hFa, Ua, hUa, hUaA, hFaU⟩ := hF a (Finset.mem_insert_self a s)
    have hFs : ∀ j ∈ s, IsCompact (F j) ∧ ∃ U, IsOpenCell n U ∧ Disjoint U A ∧ F j ⊆ U :=
      fun j hj => hF j (Finset.mem_insert_of_mem hj)
    choose! U hU hUA hFU using fun j hj => (hFs j hj).2
    set K₁ := F a
    set K₂ := ⋃ j ∈ s, F j
    have hK₂ : IsCompact K₂ := s.isCompact_biUnion fun j hj => (hFs j hj).1
    intro L hL hKL i
    have hK₁L : K₁ ⊆ interior L := subset_union_left.trans hKL
    have hK₂L : K₂ ⊆ interior L := subset_union_right.trans hKL
    -- the first level
    obtain ⟨L₁, hL₁, hK₁L₁, hL₁s⟩ := exists_compact_between hFa (isOpen_interior.inter hUa.isOpen)
      (subset_inter hK₁L hFaU)
    obtain ⟨L₂, hL₂, hK₂L₂, hL₂L⟩ := exists_compact_between hK₂ isOpen_interior hK₂L
    -- the second level
    obtain ⟨P₁, hP₁, hK₁P₁, hP₁L₁⟩ := exists_compact_between hFa isOpen_interior hK₁L₁
    have hG : ∀ j ∈ s, ∃ G : Set Y, IsCompact G ∧ F j ⊆ interior G ∧
        G ⊆ interior L₂ ∩ U j := fun j hj =>
      exists_compact_between (hFs j hj).1 (isOpen_interior.inter (hU j hj).isOpen)
        (subset_inter ((subset_biUnion_of_mem (u := F) hj).trans hK₂L₂) (hFU j hj))
    choose! G hGc hFG hGL using hG
    set P₂ := ⋃ j ∈ s, G j
    have hP₂ : IsCompact P₂ := s.isCompact_biUnion hGc
    have hK₂P₂ : K₂ ⊆ interior P₂ := iUnion₂_subset fun j hj =>
      (hFG j hj).trans (interior_mono (subset_biUnion_of_mem (u := G) hj))
    have hP₂L₂ : P₂ ⊆ interior L₂ := iUnion₂_subset fun j hj => (hGL j hj).trans inter_subset_left
    have hP₁c := hP₁.isClosed
    have hP₂c := hP₂.isClosed
    have hK₁c := hFa.isClosed
    have hK₂c := hK₂.isClosed
    -- the inclusions
    have hKP : K₁ ∪ K₂ ⊆ P₁ ∪ P₂ :=
      union_subset_union (hK₁P₁.trans interior_subset) (hK₂P₂.trans interior_subset)
    have hPL' : P₁ ∪ P₂ ⊆ L₁ ∪ L₂ :=
      union_subset_union (hP₁L₁.trans interior_subset) (hP₂L₂.trans interior_subset)
    have hL'L : L₁ ∪ L₂ ⊆ L :=
      union_subset ((hL₁s.trans inter_subset_left).trans interior_subset)
        (hL₂L.trans interior_subset)
    refine fg_range_subsetRestrict_of_le (hKP.trans hPL') hL'L ?_
    rw [range_subsetRestrict_eq_map hKP hPL']
    -- the images in the pieces of the second level
    have hpiece : ((LinearMap.range (subsetRestrict A M i hPL').hom).map
        (unionToProd A M i P₁ P₂)).FG := by
      refine fg_of_le_fg (N := (LinearMap.range (subsetRestrict A M i
        (hP₁L₁.trans interior_subset)).hom).prod (LinearMap.range (subsetRestrict A M i
        (hP₂L₂.trans interior_subset)).hom)) ?_ (Submodule.FG.prod ?_ ?_)
      · rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
        refine ⟨⟨(subsetRestrict A M i (subset_union_left : L₁ ⊆ L₁ ∪ L₂)).hom x, ?_⟩,
          ⟨(subsetRestrict A M i (subset_union_right : L₂ ⊆ L₁ ∪ L₂)).hom x, ?_⟩⟩
        · change _ = (subsetRestrict A M i _).hom ((subsetRestrict A M i hPL').hom x)
          rw [subsetRestrict_apply_apply, subsetRestrict_apply_apply]
        · change _ = (subsetRestrict A M i _).hom ((subsetRestrict A M i hPL').hom x)
          rw [subsetRestrict_apply_apply, subsetRestrict_apply_apply]
      · exact hasFiniteImages_of_subset_cell hA hUa hUaA hP₁
          ((hP₁L₁.trans interior_subset).trans (hL₁s.trans inter_subset_right)) L₁ hL₁ hP₁L₁ i
      · refine ih G (fun j hj => ⟨hGc j hj, U j, hU j hj, hUA j hj,
          (hGL j hj).trans inter_subset_right⟩) L₂ hL₂ hP₂L₂ i
    -- the images of the connecting maps
    cases i with
    | zero =>
      refine fg_map_of_exact (D := cohomology PUnit.{1} ↥(P₁ ∪ P₂) (Subtype.val ⁻¹' A) M 0)
        (unionToProd A M 0 P₁ P₂) 0 ?_ _ hpiece ?_
      · rw [LinearMap.ker_eq_bot.2 (injective_unionToProd_zero hA hP₁c hP₂c M)]
        exact bot_le
      · rw [LinearMap.comp_zero, LinearMap.range_zero]
        exact Submodule.fg_bot
    | succ i =>
      refine fg_map_of_exact (unionToProd A M (i + 1) P₁ P₂)
        (unionConnecting hA hP₁c hP₂c M i).hom ?_ _ hpiece ?_
      · intro x hx
        exact (exact_unionConnecting_unionToProd hA hP₁c hP₂c M i x).1 hx
      · have hinter : HasFiniteImages A M (K₁ ∩ K₂) :=
          HasFiniteImages.congr (inter_iUnion₂ _ _).symm
            (ih (fun j => F a ∩ F j) fun j hj => ⟨hFa.inter_right (hFs j hj).1.isClosed, U j,
              hU j hj, hUA j hj, inter_subset_right.trans (hFU j hj)⟩)
        have hKPi : K₁ ∩ K₂ ⊆ interior (P₁ ∩ P₂) := by
          rw [interior_inter]
          exact inter_subset_inter hK₁P₁ hK₂P₂
        have hfg := hinter (P₁ ∩ P₂) (hP₁.inter_right hP₂c) hKPi i
        refine fg_of_le_fg ?_ (hfg.map (unionConnecting hA hK₁c hK₂c M i).hom)
        rintro _ ⟨z, rfl⟩
        exact ⟨_, ⟨z, rfl⟩, (unionConnecting_naturality hA hP₁c hP₂c M i hK₁c hK₂c
          (hK₁P₁.trans interior_subset) (hK₂P₂.trans interior_subset) z).symm⟩

/-- **Compact sets covered by cells have finitely generated images** (Bredon, p. 218): a compact
`K ⊆ Y` each of whose points lies in an open `n`-cell missing the closed set `A` has finitely
generated images: the image of `Ȟⁱ(L, A ∩ L; M) → Ȟⁱ(K, A ∩ K; M)` is finitely generated for
every compact neighbourhood `L` of `K` and every `i`. -/
theorem hasFiniteImages_of_isCompact (hA : IsClosed A) {K : Set Y} (hK : IsCompact K)
    (hcell : ∀ x ∈ K, ∃ U, IsOpenCell n U ∧ Disjoint U A ∧ x ∈ U) :
    HasFiniteImages A M K := by
  classical
  choose! U hU hUA hxU using hcell
  have hN : ∀ x ∈ K, ∃ N : Set Y, IsCompact N ∧ x ∈ interior N ∧ N ⊆ U x := fun x hx =>
    exists_compact_subset (hU x hx).isOpen (hxU x hx)
  choose! N hNc hxN hNU using hN
  obtain ⟨t, htK, hcov⟩ := hK.elim_nhds_subcover N fun x hx => mem_interior_iff_mem_nhds.1
    (hxN x hx)
  have heq : (⋃ x ∈ t, K ∩ N x) = K := by
    refine Subset.antisymm (iUnion₂_subset fun _ _ => inter_subset_left) fun y hy => ?_
    obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 (hcov hy)
    exact mem_iUnion₂.2 ⟨x, hx, hy, hyx⟩
  refine HasFiniteImages.congr heq (hasFiniteImages_biUnion hA t _ fun x hx =>
    ⟨hK.inter_right (hNc x (htK x hx)).isClosed, U x, hU x (htK x hx), hUA x (htK x hx),
      inter_subset_right.trans (hNU x (htK x hx))⟩)

end Unions

section Compact

variable {X : Type u} [TopologicalSpace X] [T2Space X] [CompactSpace X] {n : ℕ}
  (hX : IsLocallyEuclidean n X) {R : Type v} [CommRing R]

omit [T2Space X] in
include hX in
/-- A compact space that is locally Euclidean is second countable (finitely many cells
cover it). -/
theorem IsLocallyEuclidean.secondCountableTopology_of_compactSpace :
    SecondCountableTopology X := by
  classical
  choose U hU hxU using hX
  obtain ⟨t, -, hcov⟩ := isCompact_univ.elim_nhds_subcover U fun x _ =>
    (hU x).isOpen.mem_nhds (hxU x)
  have : ∀ x : ↥t, SecondCountableTopology ↥(U x) := fun x =>
    (hU x).2.some.secondCountableTopology
  exact TopologicalSpace.secondCountableTopology_of_countable_cover (U := fun x : ↥t => U x)
    (fun x => (hU x).isOpen) (eq_univ_of_univ_subset fun y hy => by
      obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 (hcov hy)
      exact mem_iUnion.2 ⟨⟨x, hx⟩, hyx⟩)

include hX in
/-- **Vanishing above the dimension** for compact spaces: a compact Hausdorff space `X` that is
locally Euclidean of dimension `n` has `Ȟⁱ(X; M) = 0` for `i > n`. -/
theorem subsingleton_cohomology_of_isLocallyEuclidean_of_compactSpace
    (M : ModuleCat.{max u v} R) {i : ℕ} (hi : n < i) :
    Subsingleton (cohomology PUnit.{1} X ∅ M i) := by
  have := hX.secondCountableTopology_of_compactSpace
  exact subsingleton_cohomology_of_coveringDimLE
    (coveringDimLE_iff_hasCoveringDimLE.2 (coveringDim_le_iff.1 hX.coveringDim_le)) ∅ M hi

variable [IsNoetherianRing R]

include hX in
/-- **Compact locally Euclidean spaces have finitely generated Čech cohomology**: for a compact
Hausdorff space `X` that is locally Euclidean of dimension `n`, a Noetherian ring `R` and a
finitely generated `R`-module `M`, every `Ȟⁱ(X; M)` is finitely generated. -/
theorem module_finite_cohomology_of_isLocallyEuclidean (M : ModuleCat.{max u v} R)
    [Module.Finite R M] (i : ℕ) : Module.Finite R (cohomology PUnit.{1} X ∅ M i) := by
  have := hX.locallyCompactSpace
  have hKL : (univ : Set X) ⊆ interior univ := by rw [interior_univ]
  have h := hasFiniteImages_of_isCompact (A := (∅ : Set X)) (M := M) isClosed_empty
    isCompact_univ (fun x _ => let ⟨U, hU, hxU⟩ := hX x; ⟨U, hU, disjoint_empty _, hxU⟩)
    univ isCompact_univ hKL i
  have htop : LinearMap.range (subsetRestrict (∅ : Set X) M i
      (hKL.trans interior_subset)).hom = ⊤ :=
    LinearMap.range_eq_top.2 fun x => ⟨x, subsetRestrict_self_apply x⟩
  rw [htop] at h
  have : Module.Finite R (cohomology PUnit.{1} ↥(univ : Set X) (Subtype.val ⁻¹' ∅) M i) := ⟨h⟩
  exact Module.Finite.equiv
    (cohomologyIsoOfHomeomorph .rel M i (Homeomorph.Set.univ X).symm
      (B := (Subtype.val ⁻¹' ∅ : Set ↥(univ : Set X)))
      (by rw [preimage_empty, preimage_empty])).toLinearEquiv

include hX in
/-- **Finitely generated graded cohomology** (Bredon, p. 165) of compact locally Euclidean
spaces: `Ȟ*(X; M)` is finitely generated. -/
theorem cohomologyFG_of_isLocallyEuclidean (M : ModuleCat.{max u v} R) [Module.Finite R M] :
    CohomologyFG X ∅ M :=
  GradedFG.mk (module_finite_cohomology_of_isLocallyEuclidean hX M) fun _ hi =>
    subsingleton_cohomology_of_isLocallyEuclidean_of_compactSpace hX M hi

end Compact

section Mod

variable {X : Type u} [TopologicalSpace X] [T2Space X] [CompactSpace X] {n : ℕ}
  (hX : IsLocallyEuclidean n X) (p : ℕ) [Fact p.Prime]

include hX in
/-- **Mod `p` Čech cohomology of compact locally Euclidean spaces is finite**:
`Ȟⁱ(X; 𝔽_p)` is a finite-dimensional `𝔽_p`-vector space for every `i`. -/
theorem module_finite_cohomology_fieldCoeff_of_isLocallyEuclidean (i : ℕ) :
    Module.Finite (ZMod p) (cohomology PUnit.{1} X ∅ (Smith.fieldCoeff.{0, u} (ZMod p)) i) := by
  have : Module.Finite (ZMod p) (ULift.{u} (ZMod p)) :=
    Module.Finite.equiv ULift.moduleEquiv.symm
  exact module_finite_cohomology_of_isLocallyEuclidean hX _ i

include hX in
/-- **Finite mod `p` ranks**: `rk Ȟⁱ(X; 𝔽_p) < ∞` for a compact Hausdorff space `X` that is
locally Euclidean. -/
theorem rankENat_cohomology_fieldCoeff_lt_top (i : ℕ) :
    rankENat (ZMod p) (cohomology PUnit.{1} X ∅ (Smith.fieldCoeff.{0, u} (ZMod p)) i) < ⊤ := by
  have := module_finite_cohomology_fieldCoeff_of_isLocallyEuclidean hX p i
  exact Cardinal.toENat_lt_top.2 (Module.rank_lt_aleph0 _ _)

end Mod

end TopComb.Cech
