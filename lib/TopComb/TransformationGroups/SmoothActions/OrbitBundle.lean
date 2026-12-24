module

public import Mathlib.Geometry.Manifold.Algebra.SMul
public import TauCeti.Geometry.Manifold.Gluing.Basic
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Injective
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset

/-!
# Smooth bundles of orbits

Let a Lie group `G` act on a space `A`, and let `N` be a manifold with a transitive smooth action of
`G`; the main example is `N = G ⧸ H`. If `A` is covered by the images of equivariant open embeddings
`N × F → A`, `F` a vector space on which `G` acts trivially, whose changes of coordinates are
smooth, then `A` is a smooth manifold with a smooth action, the orbit space `B` of `A` is a smooth
manifold modelled on `F`, and `A → B` is a smooth fibre bundle with fibre `N`, whose local
trivializations are equivariant.

* `IsOrbitAtlas IN φ`: the family `φ` of maps `N × F → A` is an atlas of this kind;
* `IsOrbitAtlas.totalChartedSpace`, `IsOrbitAtlas.isManifold_total`,
  `IsOrbitAtlas.contMDiffSMul_total`: the manifold `A` and its action;
* `IsOrbitProjection G q`: the map `q : A → B` is, up to a homeomorphism, the orbit map of `A`;
* `IsOrbitAtlas.baseChartedSpace`, `IsOrbitAtlas.isManifold_base`, `IsOrbitAtlas.contMDiff_proj`:
  the manifold `B`, and the smoothness of `q`;
* `IsOrbitAtlas.exists_trivialization`: the local trivializations.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction Function Manifold TauCeti

open scoped ContDiff Manifold

namespace TopComb

/-- A diffeomorphism onto a given open set, from an injective local diffeomorphism with this
image. -/
theorem exists_diffeomorph_opens {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁} {X : Type*}
    [TopologicalSpace X] [ChartedSpace H₁ X] {E₂ : Type*} [NormedAddCommGroup E₂]
    [NormedSpace ℝ E₂] {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace H₂ Y] {f : X → Y}
    (hf : IsLocalDiffeomorph I₁ I₂ ∞ f) (hinj : Injective f) (O : TopologicalSpace.Opens Y)
    (hO : (O : Set Y) = range f) : ∃ D : X ≃ₘ^∞⟮I₁, I₂⟯ O, ∀ x, (D x : Y) = f x := by
  obtain rfl : O = hf.image := TopologicalSpace.Opens.ext hO
  exact ⟨hf.diffeomorphOfInjective hinj, hf.coe_diffeomorphOfInjective_apply hinj⟩

variable {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN]
  {HN : Type*} [TopologicalSpace HN] (IN : ModelWithCorners ℝ EN HN)
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [Group G] [MulAction G N] {A : Type*} [TopologicalSpace A] [MulAction G A]
  {J : Type*}

variable (G) in
/-- **Atlases of orbit bundles.** The maps `φ_j : N × F → A` are equivariant open embeddings, where
`G` acts trivially on `F`, their images cover `A`, and the changes of coordinates are smooth. -/
structure IsOrbitAtlas (φ : J → N × F → A) : Prop where
  /-- The maps are open embeddings. -/
  isOpenEmbedding (j : J) : IsOpenEmbedding (φ j)
  /-- The maps are equivariant. -/
  apply_smul (j : J) (g : G) (n : N) (v : F) : φ j (g • n, v) = g • φ j (n, v)
  /-- The images cover `A`. -/
  cover (a : A) : ∃ j p, φ j p = a
  /-- The changes of coordinates are smooth. -/
  exists_transition (j k : J) (p q : N × F) (h : φ j p = φ k q) :
    ∃ T : N × F → N × F, ContMDiffAt (IN.prod 𝓘(ℝ, F)) (IN.prod 𝓘(ℝ, F)) ∞ T p ∧
      φ k ∘ T =ᶠ[𝓝 p] φ j

variable (G) in
/-- The map `q : A → B` is an open quotient map whose fibres are the orbits of `A`; so `q` is, up to
a homeomorphism, the orbit map `A → A/G`. -/
structure IsOrbitProjection {B : Type*} [TopologicalSpace B] (q : A → B) : Prop where
  /-- The map is an open quotient map. -/
  isOpenQuotientMap : IsOpenQuotientMap q
  /-- The fibres are the orbits. -/
  apply_eq_iff (a b : A) : q a = q b ↔ ∃ g : G, g • a = b

namespace IsOrbitAtlas

variable {IN} {φ : J → N × F → A}

/-- The smooth structure on the total space `A` of an orbit bundle. -/
@[instance_reducible]
def totalChartedSpace (h : IsOrbitAtlas IN G φ) : ChartedSpace (ModelProd HN F) A :=
  chartedSpaceOfIsOpenEmbedding h.isOpenEmbedding h.cover

section Total

variable [IsManifold IN ∞ N] (h : IsOrbitAtlas IN G φ)

/-- The total space of an orbit bundle is a smooth manifold. -/
theorem isManifold_total :
    letI := h.totalChartedSpace
    IsManifold (IN.prod 𝓘(ℝ, F)) ∞ A :=
  isManifold_chartedSpaceOfIsOpenEmbedding h.isOpenEmbedding h.cover h.exists_transition

/-- The coordinates `φ_j : N × F → A` of an orbit bundle are local diffeomorphisms. -/
theorem isLocalDiffeomorph_total (j : J) :
    letI := h.totalChartedSpace
    IsLocalDiffeomorph (IN.prod 𝓘(ℝ, F)) (IN.prod 𝓘(ℝ, F)) ∞ (φ j) :=
  isLocalDiffeomorph_chartedSpaceOfIsOpenEmbedding h.isOpenEmbedding h.cover h.exists_transition j

/-- A map out of the total space is smooth exactly when it is smooth in all coordinates. -/
theorem contMDiff_total_iff {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {X : Type*} [TopologicalSpace X]
    [ChartedSpace H' X] {f : A → X} :
    letI := h.totalChartedSpace
    ContMDiff (IN.prod 𝓘(ℝ, F)) I' ∞ f ↔ ∀ j, ContMDiff (IN.prod 𝓘(ℝ, F)) I' ∞ (f ∘ φ j) :=
  contMDiff_iff_chartedSpaceOfIsOpenEmbedding h.isOpenEmbedding h.cover h.exists_transition

/-- `G` acts smoothly on the total space of an orbit bundle. -/
theorem contMDiffSMul_total {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {HG : Type*}
    [TopologicalSpace HG] {I : ModelWithCorners ℝ E HG} [TopologicalSpace G] [ChartedSpace HG G]
    [ContMDiffSMul I IN ∞ G N] :
    letI := h.totalChartedSpace
    ContMDiffSMul I (IN.prod 𝓘(ℝ, F)) ∞ G A := by
  let _ := h.totalChartedSpace
  refine ⟨fun p ↦ ?_⟩
  obtain ⟨g, a⟩ := p
  obtain ⟨j, y, rfl⟩ := h.cover a
  have hj := h.isLocalDiffeomorph_total j y
  have h1 : ContMDiff (I.prod (IN.prod 𝓘(ℝ, F))) (IN.prod 𝓘(ℝ, F)) ∞
      (fun p : G × N × F ↦ φ j (p.1 • p.2.1, p.2.2)) :=
    (h.isLocalDiffeomorph_total j).contMDiff.comp
      ((contMDiff_fst.smul (contMDiff_fst.comp contMDiff_snd)).prodMk
        (contMDiff_snd.comp contMDiff_snd))
  have h2 : ContMDiffAt (I.prod (IN.prod 𝓘(ℝ, F))) (I.prod (IN.prod 𝓘(ℝ, F))) ∞
      (fun p : G × A ↦ (p.1, hj.localInverse p.2)) (g, φ j y) :=
    contMDiffAt_fst.prodMk (hj.contMDiffAt_localInverse.comp (g, φ j y) contMDiffAt_snd)
  refine ((h1 _).comp (g, φ j y) h2).congr_of_eventuallyEq ?_
  filter_upwards [(continuous_snd.tendsto (g, φ j y)).eventually
    hj.localInverse_eventuallyEq_right] with p hp
  have hp' : φ j (hj.localInverse p.2) = p.2 := hp
  change p.1 • p.2 = φ j (p.1 • (hj.localInverse p.2).1, (hj.localInverse p.2).2)
  rw [h.apply_smul, hp']

end Total

section Base

variable {B : Type*} [TopologicalSpace B] {q : A → B} (h : IsOrbitAtlas IN G φ)
  (hq : IsOrbitProjection G q) (n₀ : N)

include h hq

/-- In the coordinates `φ_j` the projection `q` is the projection `N × F → F`. -/
theorem proj_apply [IsPretransitive G N] (j : J) (p : N × F) : q (φ j p) = q (φ j (n₀, p.2)) := by
  obtain ⟨g, hg⟩ := exists_smul_eq G p.1 n₀
  exact (hq.apply_eq_iff _ _).2 ⟨g, by rw [← h.apply_smul, hg]⟩

/-- Two points of a chart have the same image in `B` exactly when their second coordinates
agree. -/
theorem proj_apply_eq_iff [IsPretransitive G N] (j : J) (p p' : N × F) :
    q (φ j p) = q (φ j p') ↔ p.2 = p'.2 := by
  refine ⟨fun hp ↦ ?_, fun hp ↦ ?_⟩
  · obtain ⟨g, hg⟩ := (hq.apply_eq_iff _ _).1 hp
    rw [← Prod.mk.eta (p := p), ← h.apply_smul] at hg
    have h1 := (h.isOpenEmbedding j).injective hg
    exact (Prod.ext_iff.1 h1).2
  · rw [h.proj_apply hq p.1 j p, h.proj_apply hq p.1 j p', hp]

/-- The coordinates `v ↦ q(φ_j(n₀, v))` of the orbit space are open embeddings. -/
theorem isOpenEmbedding_base [IsPretransitive G N] (j : J) :
    IsOpenEmbedding (fun v : F ↦ q (φ j (n₀, v))) := by
  have hc : Continuous (fun v : F ↦ q (φ j (n₀, v))) :=
    hq.isOpenQuotientMap.continuous.comp ((h.isOpenEmbedding j).continuous.comp (by fun_prop))
  refine .of_continuous_injective_isOpenMap hc
    (fun v w hvw ↦ (h.proj_apply_eq_iff hq j (n₀, v) (n₀, w)).1 hvw) fun U hU ↦ ?_
  have himg : (fun v : F ↦ q (φ j (n₀, v))) '' U = q '' (φ j '' (Prod.snd ⁻¹' U)) := by
    ext b
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨_, ⟨(n₀, v), hv, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      exact ⟨p.2, hp, (h.proj_apply hq n₀ j p).symm⟩
  rw [himg]
  exact hq.isOpenQuotientMap.isOpenMap _
    ((h.isOpenEmbedding j).isOpenMap _ (hU.preimage continuous_snd))

/-- The coordinates of the orbit space cover it. -/
theorem cover_base [IsPretransitive G N] (b : B) : ∃ j v, q (φ j (n₀, v)) = b := by
  obtain ⟨a, rfl⟩ := hq.isOpenQuotientMap.surjective b
  obtain ⟨j, p, rfl⟩ := h.cover a
  exact ⟨j, p.2, (h.proj_apply hq n₀ j p).symm⟩

/-- The changes of coordinates of the orbit space are smooth. -/
theorem exists_transition_base [IsPretransitive G N] (j k : J) (v w : F)
    (hvw : q (φ j (n₀, v)) = q (φ k (n₀, w))) :
    ∃ T : F → F, ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ T v ∧
      (fun u ↦ q (φ k (n₀, u))) ∘ T =ᶠ[𝓝 v] fun u ↦ q (φ j (n₀, u)) := by
  obtain ⟨g, hg⟩ := (hq.apply_eq_iff _ _).1 hvw.symm
  rw [← h.apply_smul] at hg
  obtain ⟨T, hT, hTφ⟩ := h.exists_transition j k (n₀, v) (g • n₀, w) hg.symm
  refine ⟨fun u ↦ (T (n₀, u)).2,
    contMDiffAt_snd.comp v (hT.comp v (contMDiffAt_const.prodMk contMDiffAt_id)), ?_⟩
  have ht : Filter.Tendsto (fun u : F ↦ (n₀, u)) (𝓝 v) (𝓝 (n₀, v)) :=
    (Continuous.prodMk_right n₀).tendsto v
  filter_upwards [ht.eventually hTφ] with u hu
  have hu' : φ k (T (n₀, u)) = φ j (n₀, u) := hu
  exact (h.proj_apply hq n₀ k _).symm.trans (congrArg q hu')

omit h hq in
/-- The smooth structure on the orbit space `B` of `A`, with the coordinates
`v ↦ q(φ_j(n₀, v))`. -/
@[instance_reducible]
def baseChartedSpace [IsPretransitive G N] (h : IsOrbitAtlas IN G φ) (hq : IsOrbitProjection G q)
    (n₀ : N) : ChartedSpace F B :=
  chartedSpaceOfIsOpenEmbedding (h.isOpenEmbedding_base hq n₀) (h.cover_base hq n₀)

variable [IsPretransitive G N]

/-- The orbit space is a smooth manifold. -/
theorem isManifold_base :
    letI := h.baseChartedSpace hq n₀
    IsManifold 𝓘(ℝ, F) ∞ B :=
  isManifold_chartedSpaceOfIsOpenEmbedding (h.isOpenEmbedding_base hq n₀) (h.cover_base hq n₀)
    (h.exists_transition_base hq n₀)

/-- The coordinates of the orbit space are local diffeomorphisms. -/
theorem isLocalDiffeomorph_base (j : J) :
    letI := h.baseChartedSpace hq n₀
    IsLocalDiffeomorph 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ (fun v : F ↦ q (φ j (n₀, v))) :=
  isLocalDiffeomorph_chartedSpaceOfIsOpenEmbedding (h.isOpenEmbedding_base hq n₀)
    (h.cover_base hq n₀) (h.exists_transition_base hq n₀) j

variable [IsManifold IN ∞ N]

/-- The projection of an orbit bundle is smooth. -/
theorem contMDiff_proj :
    letI := h.totalChartedSpace
    letI := h.baseChartedSpace hq n₀
    ContMDiff (IN.prod 𝓘(ℝ, F)) 𝓘(ℝ, F) ∞ q := by
  let _ := h.totalChartedSpace
  let _ := h.baseChartedSpace hq n₀
  refine h.contMDiff_total_iff.2 fun j ↦ ?_
  have hj : q ∘ φ j = (fun v : F ↦ q (φ j (n₀, v))) ∘ Prod.snd :=
    funext fun p ↦ h.proj_apply hq n₀ j p
  rw [hj]
  exact (h.isLocalDiffeomorph_base hq n₀ j).contMDiff.comp contMDiff_snd

/-- **Orbit bundles are locally trivial.** Every point `b` of the orbit space `B` has an open
neighbourhood `W` with an equivariant diffeomorphism `q⁻¹(W) → W × N` over `W`. -/
theorem exists_trivialization (b : B) :
    letI := h.totalChartedSpace
    letI := h.baseChartedSpace hq n₀
    ∃ (W : TopologicalSpace.Opens B) (_ : b ∈ W)
      (Φ : W.comap ⟨q, hq.isOpenQuotientMap.continuous⟩ ≃ₘ^∞⟮IN.prod 𝓘(ℝ, F),
        𝓘(ℝ, F).prod IN⟯ (W × N)),
      (∀ y, ((Φ y).1 : B) = q y) ∧
        ∀ (g : G) (y y' : W.comap ⟨q, hq.isOpenQuotientMap.continuous⟩), (y' : A) = g • (y : A) →
          (Φ y').2 = g • (Φ y).2 := by
  let _ := h.totalChartedSpace
  let _ := h.baseChartedSpace hq n₀
  obtain ⟨j, v, hv⟩ := h.cover_base hq n₀ b
  let W : TopologicalSpace.Opens B :=
    ⟨range fun v : F ↦ q (φ j (n₀, v)), (h.isOpenEmbedding_base hq n₀ j).isOpen_range⟩
  have hW : ((W.comap ⟨q, hq.isOpenQuotientMap.continuous⟩ : TopologicalSpace.Opens A) : Set A) =
      range (φ j) := by
    ext a
    constructor
    · rintro ⟨u, hu⟩
      obtain ⟨g, hg⟩ := (hq.apply_eq_iff _ _).1 hu
      exact ⟨(g • n₀, u), (h.apply_smul j g n₀ u).trans hg⟩
    · rintro ⟨p, rfl⟩
      exact ⟨p.2, (h.proj_apply hq n₀ j p).symm⟩
  obtain ⟨D, hD⟩ := exists_diffeomorph_opens (h.isLocalDiffeomorph_total j)
    (h.isOpenEmbedding j).injective (W.comap ⟨q, hq.isOpenQuotientMap.continuous⟩) hW
  obtain ⟨D', hD'⟩ := exists_diffeomorph_opens (h.isLocalDiffeomorph_base hq n₀ j)
    (h.isOpenEmbedding_base hq n₀ j).injective W rfl
  have hDs : ∀ y, φ j (D.symm y) = y := fun y ↦
    (hD _).symm.trans (congrArg Subtype.val (D.apply_symm_apply y))
  refine ⟨W, ⟨v, hv⟩, (D.symm.trans (Diffeomorph.prodComm IN 𝓘(ℝ, F) N F ∞)).trans
    (D'.prodCongr (Diffeomorph.refl IN N ∞)), fun y ↦ ?_, fun g y y' hy ↦ ?_⟩
  · refine (hD' (D.symm y).2).trans ?_
    rw [← h.proj_apply hq n₀ j, hDs]
  · change (D.symm y').1 = g • (D.symm y).1
    have h1 : φ j (D.symm y') = φ j (g • (D.symm y).1, (D.symm y).2) := by
      rw [h.apply_smul, hDs, Prod.mk.eta, hDs, hy]
    exact congrArg Prod.fst ((h.isOpenEmbedding j).injective h1)

end Base

end IsOrbitAtlas

end TopComb
