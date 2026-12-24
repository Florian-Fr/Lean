module

public import TopComb.TransformationGroups.SmoothSpecial.OpenPieces
public import TauCeti.Geometry.Manifold.Gluing.Basic

/-!
# Smooth structures over open subsets of the orbit space

Let `φ : M → X` be the orbit map of a `G`-space `M` onto a smooth manifold `X` with boundary. A
special piece over an open set `U ⊆ X` (`TopComb.SpecialPiece`) is a smooth special `G`-manifold `C`
with an equivariant homeomorphism `κ` of `C` onto `φ⁻¹(U)` for which `φ ∘ κ` is a smooth orbit map
onto `U`. Pieces can be restricted (`TopComb.SpecialPiece.restrict`), and a family of pieces that
are glued along smooth maps gives a piece over the union (`TopComb.SpecialPiece.nonempty_iUnion`).
This is used for Theorem VI.6.3 of G. E. Bredon, *Introduction to Compact Transformation Groups*,
Academic Press, 1972.
-/

@[expose] public section

noncomputable section

open Set Function MulAction Manifold Topology Filter TauCeti TopologicalSpace

open scoped ContDiff Manifold

namespace TopComb

universe u v

/-! ### Open invariant subsets -/

section Opens

variable {G : Type*} [Group G] {C : Type*} [TopologicalSpace C] [MulAction G C]

/-- The action on an open invariant subset. -/
@[instance_reducible]
def opensMulAction (O : Opens C) (hO : ∀ (g : G) (c : C), c ∈ O → g • c ∈ O) : MulAction G O where
  smul g c := ⟨g • c.1, hO g _ c.2⟩
  one_smul c := Subtype.ext (one_smul G c.1)
  mul_smul g g' c := Subtype.ext (mul_smul g g' c.1)

variable {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {I : ModelWithCorners ℝ EG HG}
  [TopologicalSpace G] [ChartedSpace HG G]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM} [ChartedSpace HM C]

omit [TopologicalSpace G] in
theorem isOpenPiece_opens (O : Opens C) (hO : ∀ (g : G) (c : C), c ∈ O → g • c ∈ O) :
    letI := opensMulAction O hO
    IsOpenPiece G IM (Subtype.val : O → C) :=
  letI := opensMulAction O hO
  ⟨fun _ _ ↦ rfl, Subtype.val_injective, isLocalDiffeomorph_subtype_val⟩

theorem contMDiffSMul_opens [ContMDiffSMul I IM ∞ G C] (O : Opens C)
    (hO : ∀ (g : G) (c : C), c ∈ O → g • c ∈ O) :
    letI := opensMulAction O hO
    ContMDiffSMul I IM ∞ G O := by
  let _ := opensMulAction O hO
  refine ⟨fun p ↦ ?_⟩
  refine contMDiffAt_of_comp_isLocalDiffeomorph (isLocalDiffeomorph_subtype_val (U := O))
    Subtype.val_injective ?_
  exact (contMDiff_fst.smul (contMDiff_subtype_val.comp contMDiff_snd)).contMDiffAt

end Opens

variable {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {I : ModelWithCorners ℝ EG HG}
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup I ∞ G]
  [FiniteDimensional ℝ EG] [T2Space G] [I.Boundaryless] [CompactSpace G]
  {M : Type u} [TopologicalSpace M] [MulAction G M] {X : Type*} [TopologicalSpace X] {m : ℕ}
  [ChartedSpace (EuclideanHalfSpace (m + 1)) X] {φ : M → X} {D : ℕ}

variable (I G m φ D) in
/-- **Special pieces over an open subset `U` of `X`**: a rigid special `G`-manifold `C` of dimension
`D` with an equivariant homeomorphism `κ` onto `φ⁻¹(U)`, such that the smooth functions on open
subsets of `U` are the invariant smooth functions on their preimages. -/
structure SpecialPiece (U : Set X) where
  /-- The manifold. -/
  C : Type v
  [top : TopologicalSpace C]
  [charted : ChartedSpace (EuclideanSpace ℝ (Fin D)) C]
  [manifold : IsManifold (𝓡 D) ∞ C]
  [t2 : T2Space C]
  [action : MulAction G C]
  [smooth : ContMDiffSMul I (𝓡 D) ∞ G C]
  /-- The embedding. -/
  κ : C → M
  isOpenEmbedding : IsOpenEmbedding κ
  map_smul : ∀ (g : G) c, κ (g • c) = g • κ c
  range_eq : range κ = φ ⁻¹' U
  special : IsRigidSpecialManifold I G (𝓡 D) C m
  smooth_iff : ∀ O ⊆ U, IsOpen O → ∀ f : X → ℝ,
    ContMDiffOn (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ f O ↔
      ContMDiffOn (𝓡 D) 𝓘(ℝ, ℝ) ∞ (f ∘ φ ∘ κ) ((φ ∘ κ) ⁻¹' O)

attribute [instance] SpecialPiece.top SpecialPiece.charted SpecialPiece.manifold SpecialPiece.t2
  SpecialPiece.action SpecialPiece.smooth

namespace SpecialPiece

variable {U : Set X}

theorem mem (P : SpecialPiece I G m φ D U) (c : P.C) : φ (P.κ c) ∈ U :=
  (P.range_eq.subset (mem_range_self c) :)

theorem exists_eq (P : SpecialPiece I G m φ D U) {x : M} (hx : φ x ∈ U) : ∃ c, P.κ c = x :=
  P.range_eq.superset hx

/-- **Restriction of pieces.** -/
def restrict (P : SpecialPiece I G m φ D U) (hφ : Continuous φ)
    (hφG : ∀ (g : G) x, φ (g • x) = φ x) {W : Set X} (hW : IsOpen W) (hWU : W ⊆ U) :
    SpecialPiece I G m φ D W :=
  let O : Opens P.C := ⟨(φ ∘ P.κ) ⁻¹' W, hW.preimage (hφ.comp P.isOpenEmbedding.continuous)⟩
  have hO : ∀ (g : G) (c : P.C), c ∈ O → g • c ∈ O := fun g c hc ↦ by
    change φ (P.κ (g • c)) ∈ W
    rw [P.map_smul, hφG]
    exact hc
  letI := opensMulAction O hO
  haveI := contMDiffSMul_opens (I := I) (IM := 𝓡 D) O hO
  have hval := isOpenPiece_opens (IM := 𝓡 D) O hO
  { C := O
    κ := P.κ ∘ Subtype.val
    isOpenEmbedding := P.isOpenEmbedding.comp O.2.isOpenEmbedding_subtypeVal
    map_smul := fun g c ↦ P.map_smul g c.1
    range_eq := by
      ext x
      refine ⟨?_, fun hx ↦ ?_⟩
      · rintro ⟨c, rfl⟩
        exact c.2
      · obtain ⟨c, rfl⟩ := P.exists_eq (hWU hx)
        exact ⟨⟨c, hx⟩, rfl⟩
    special := fun c ↦ (P.special c.1).imp (hval.isRegularOrbitPoint_iff c).1
      (hval.isRigidSpecialOrbitPoint_iff c).1
    smooth_iff := fun O' hO' hO'o f ↦ by
      rw [P.smooth_iff O' (hO'.trans hWU) hO'o f]
      constructor
      · intro h
        exact h.comp contMDiff_subtype_val.contMDiffOn fun c hc ↦ hc
      · intro h c hc
        have hcW : c ∈ O := hO' hc
        have hop : IsOpen ((φ ∘ P.κ) ⁻¹' O') :=
          hO'o.preimage (hφ.comp P.isOpenEmbedding.continuous)
        refine ContMDiffAt.contMDiffWithinAt ?_
        rw [← contMDiffAt_subtype_iff (U := O) (x := ⟨c, hcW⟩)]
        exact h.contMDiffAt ((hop.preimage continuous_subtype_val).mem_nhds hc) }

/-- Pieces with the same manifold and a changed embedding over the same points of `X`. -/
def changeEmbedding (P : SpecialPiece I G m φ D U) {κ' : P.C → M} (hκ' : IsOpenEmbedding κ')
    (hsmul : ∀ (g : G) c, κ' (g • c) = g • κ' c) (hr : range κ' = φ ⁻¹' U)
    (hφκ : ∀ c, φ (κ' c) = φ (P.κ c)) : SpecialPiece I G m φ D U where
  C := P.C
  κ := κ'
  isOpenEmbedding := hκ'
  map_smul := hsmul
  range_eq := hr
  special := P.special
  smooth_iff O hO hOo f := by
    have h : φ ∘ κ' = φ ∘ P.κ := funext hφκ
    rw [h]
    exact P.smooth_iff O hO hOo f

/-- **Gluing of pieces.** Pieces over the open sets `U j` that are glued along smooth maps give a
piece over the union of the `U j`. -/
theorem nonempty_iUnion [T2Space M] (hφ : Continuous φ) (hφG : ∀ (g : G) x, φ (g • x) = φ x)
    {J : Type*} {U : J → Set X} (hU : ∀ j, IsOpen (U j))
    (P : ∀ j, SpecialPiece.{u, v} I G m φ D (U j))
    (hdeck : ∀ j k (x : (P j).C) (y : (P k).C), (P j).κ x = (P k).κ y →
      ∃ T : (P j).C → (P k).C, ContMDiffAt (𝓡 D) (𝓡 D) ∞ T x ∧ (P k).κ ∘ T =ᶠ[𝓝 x] (P j).κ) :
    Nonempty (SpecialPiece.{u, u} I G m φ D (⋃ j, U j)) := by
  let O : Opens M := ⟨φ ⁻¹' ⋃ j, U j, (isOpen_iUnion hU).preimage hφ⟩
  have hO : ∀ (g : G) (x : M), x ∈ O → g • x ∈ O := fun g x hx ↦ by
    change φ (g • x) ∈ ⋃ j, U j
    rw [hφG]
    exact hx
  let _ := opensMulAction O hO
  let e : ∀ j, (P j).C → O := fun j c ↦ ⟨(P j).κ c, mem_iUnion.2 ⟨j, (P j).mem c⟩⟩
  have he : ∀ j, IsOpenEmbedding (e j) := fun j ↦
    (IsOpenEmbedding.of_comp_iff (e j) O.2.isOpenEmbedding_subtypeVal).1 (P j).isOpenEmbedding
  have hcover : ∀ x, ∃ j c, e j c = x := fun x ↦ by
    obtain ⟨j, hj⟩ := mem_iUnion.1 x.2
    obtain ⟨c, hc⟩ := (P j).exists_eq hj
    exact ⟨j, c, Subtype.ext hc⟩
  have hdeck' : ∀ j k (x : (P j).C) (y : (P k).C), e j x = e k y →
      ∃ T : (P j).C → (P k).C, ContMDiffAt (𝓡 D) (𝓡 D) ∞ T x ∧ e k ∘ T =ᶠ[𝓝 x] e j := by
    intro j k x y hxy
    obtain ⟨T, hT, hTe⟩ := hdeck j k x y (congrArg Subtype.val hxy)
    exact ⟨T, hT, hTe.mono fun z hz ↦ Subtype.ext hz⟩
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin D)) O := chartedSpaceOfIsOpenEmbedding he hcover
  have hman : IsManifold (𝓡 D) ∞ O := isManifold_chartedSpaceOfIsOpenEmbedding he hcover hdeck'
  have hloc : ∀ j, IsLocalDiffeomorph (𝓡 D) (𝓡 D) ∞ (e j) :=
    isLocalDiffeomorph_chartedSpaceOfIsOpenEmbedding he hcover hdeck'
  have hesm : ∀ j (g : G) c, e j (g • c) = g • e j c := fun j g c ↦ Subtype.ext ((P j).map_smul g c)
  have hsm : ContMDiffSMul I (𝓡 D) ∞ G O := by
    refine ⟨fun ⟨g, x⟩ ↦ ?_⟩
    obtain ⟨j, c, rfl⟩ := hcover x
    have h := hloc j c
    have h1 : ContMDiffAt (I.prod (𝓡 D)) (𝓡 D) ∞
        (fun p : G × O ↦ e j (p.1 • h.localInverse p.2)) (g, e j c) := by
      refine (hloc j).contMDiff.contMDiffAt.comp (g, e j c) ?_
      exact contMDiffAt_fst.smul
        (h.contMDiffAt_localInverse.comp (g, e j c) contMDiffAt_snd)
    refine h1.congr_of_eventuallyEq ?_
    have h2 := continuousAt_snd.preimage_mem_nhds (x := (g, e j c))
      (h.localInverse_open_source.mem_nhds h.localInverse_mem_source)
    filter_upwards [h2] with p hp
    rw [hesm, h.localInverse_right_inv hp]
  have hpiece : ∀ j, IsOpenPiece G (𝓡 D) (e j) := fun j ↦ ⟨hesm j, (he j).injective, hloc j⟩
  have hspecial : IsRigidSpecialManifold I G (𝓡 D) O m := fun x ↦ by
    obtain ⟨j, c, rfl⟩ := hcover x
    exact ((P j).special c).imp ((hpiece j).isRegularOrbitPoint_iff c).2
      ((hpiece j).isRigidSpecialOrbitPoint_iff c).2
  have hsmooth : ∀ O' ⊆ ⋃ j, U j, IsOpen O' → ∀ f : X → ℝ,
      ContMDiffOn (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ f O' ↔
        ContMDiffOn (𝓡 D) 𝓘(ℝ, ℝ) ∞ (f ∘ φ ∘ Subtype.val) ((φ ∘ (Subtype.val : O → M)) ⁻¹' O') :=
    fun O' hO' hO'o f ↦ by
    have hop : ∀ j, IsOpen (O' ∩ U j) := fun j ↦ hO'o.inter (hU j)
    constructor
    · intro h x hx
      obtain ⟨j, c, rfl⟩ := hcover x
      have h1 := ((P j).smooth_iff _ inter_subset_right (hop j) f).1 (h.mono inter_subset_left)
      have h2 : ContMDiffAt (𝓡 D) 𝓘(ℝ, ℝ) ∞ ((f ∘ φ ∘ Subtype.val) ∘ e j) c :=
        h1.contMDiffAt (((hop j).preimage (hφ.comp (P j).isOpenEmbedding.continuous)).mem_nhds
          ⟨hx, (P j).mem c⟩)
      have h3 := hloc j c
      rw [← h3.localInverse_left_inv h3.localInverse_mem_target] at h2
      refine ContMDiffAt.contMDiffWithinAt
        ((h2.comp (e j c) h3.contMDiffAt_localInverse).congr_of_eventuallyEq ?_)
      filter_upwards [h3.localInverse_eventuallyEq_right] with y hy
      exact (congrArg (f ∘ φ ∘ Subtype.val) hy).symm
    · intro h b hb
      obtain ⟨j, hj⟩ := mem_iUnion.1 (hO' hb)
      refine ((((P j).smooth_iff _ inter_subset_right (hop j) f).2 ?_).contMDiffAt
        ((hop j).mem_nhds ⟨hb, hj⟩)).contMDiffWithinAt
      exact h.comp (hloc j).contMDiff.contMDiffOn fun c hc ↦ hc.1
  exact ⟨{ C := O
           κ := Subtype.val
           isOpenEmbedding := O.2.isOpenEmbedding_subtypeVal
           map_smul := fun _ _ ↦ rfl
           range_eq := Subtype.range_val
           special := hspecial
           smooth_iff := hsmooth }⟩

/-- A family of pieces over pairwise disjoint open sets gives a piece over the union. -/
theorem nonempty_iUnion_of_disjoint [T2Space M] (hφ : Continuous φ)
    (hφG : ∀ (g : G) x, φ (g • x) = φ x) {J : Type*} {U : J → Set X} (hU : ∀ j, IsOpen (U j))
    (P : ∀ j, Nonempty (SpecialPiece.{u, v} I G m φ D (U j)))
    (hd : ∀ j k, j ≠ k → Disjoint (U j) (U k)) :
    Nonempty (SpecialPiece.{u, u} I G m φ D (⋃ j, U j)) := by
  refine nonempty_iUnion hφ hφG hU (fun j ↦ (P j).some) fun j k x y hxy ↦ ?_
  by_cases hjk : j = k
  · subst hjk
    exact ⟨id, contMDiffAt_id, Eventually.of_forall fun z ↦ rfl⟩
  · exact (disjoint_left.1 (hd j k hjk) ((P j).some.mem x) (hxy ▸ (P k).some.mem y)).elim

end SpecialPiece

end TopComb
