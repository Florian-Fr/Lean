module

public import TopComb.Index.BoundaryDegree
public import TopComb.Homotopy.Backport.Cylinder
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.OpenEmbedding

@[expose] public section

/-!
# The difference of two degrees as a local degree on the cylinder

Let `M` be a closed connected oriented manifold of dimension `m + 1`, `V` a real inner product
space of dimension `m + 2`, and `φ, ψ : M → S(V)` continuous. The map
`F(x, t) = (1 − t) φ(x) + t ψ(x)` on the open cylinder `M × (0, 1)` has compact fibre over `0`, and
its local degree at `0` is `±(deg ψ − deg φ)`, with a sign that depends only on the orientations
(`TopComb.EquivHopf.localDegree_cylMap_eq`).

The proof applies the boundary degree of `Index/BoundaryDegree.lean` to `X = M × [0, 1]` with
`∂X = M × {0, 1}`: the map `F/|F|` carries the boundary class `∂[X, ∂X]` to the local degree times
the orientation class of `S(V)` (`TopComb.BoundaryDegree.map_boundaryClass_eq`). By Tau Ceti's
computation of the connecting morphism of the cylinder
(`TopComb.CylinderPair.singularHomologyδ_cylinderBoundaryPair`), `∂[X, ∂X] = ι₁ c − ι₀ c` for a
class `c` of `M`; restricted to a point of the top end, `∂[X, ∂X]` is a local orientation, so
`c` is a fundamental class, `c = ±[M]`, and `F/|F|` carries `∂[X, ∂X]` to `±(ψ_*[M] − φ_*[M])`.
-/

noncomputable section

open CategoryTheory Module Set Topology TauCeti Metric unitInterval
open TopComb.BoundaryDegree

namespace TopComb.EquivHopf

/-! ### The open cylinder and its collared ends -/

/-- The open interval `(0, 1)`, an open subset of `ℝ`. -/
def ioo : TopologicalSpace.Opens ℝ := ⟨Ioo 0 1, isOpen_Ioo⟩

section Geometry

variable (M : Type) [TopologicalSpace M]

/-- The inclusion of the open cylinder `M × (0, 1)` into `M × [0, 1]`. -/
def cylι : M × ioo → M × I := fun p => (p.1, ⟨p.2.1, Ioo_subset_Icc_self p.2.2⟩)

theorem continuous_cylι : Continuous (cylι M) := by
  unfold cylι; fun_prop

omit [TopologicalSpace M] in
theorem mem_range_cylι {p : M × I} : p ∈ range (cylι M) ↔ (p.2 : ℝ) ≠ 0 ∧ (p.2 : ℝ) ≠ 1 := by
  constructor
  · rintro ⟨q, rfl⟩
    exact ⟨q.2.2.1.ne', q.2.2.2.ne⟩
  · rintro ⟨h0, h1⟩
    exact ⟨(p.1, ⟨p.2.1, lt_of_le_of_ne p.2.2.1 (Ne.symm h0), lt_of_le_of_ne p.2.2.2 h1⟩), rfl⟩

omit [TopologicalSpace M] in
theorem mem_compl_range_cylι {p : M × I} :
    p ∈ (range (cylι M))ᶜ ↔ (p.2 : ℝ) = 0 ∨ (p.2 : ℝ) = 1 := by
  rw [mem_compl_iff, mem_range_cylι, not_and_or, not_not, not_not]

theorem isOpenEmbedding_cylι : IsOpenEmbedding (cylι M) := by
  have hU : IsOpen (range (cylι M)) := by
    have : range (cylι M) = {p : M × I | (p.2 : ℝ) ≠ 0} ∩ {p | (p.2 : ℝ) ≠ 1} := by
      ext p; rw [mem_range_cylι]; rfl
    rw [this]
    exact (isOpen_ne_fun (by fun_prop) continuous_const).inter
      (isOpen_ne_fun (by fun_prop) continuous_const)
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap (continuous_cylι M) ?_ ?_
  · rintro ⟨x, s⟩ ⟨y, t⟩ h
    simp only [cylι, Prod.mk.injEq, Subtype.mk.injEq] at h
    exact Prod.ext h.1 (Subtype.ext h.2)
  · -- `cylι` is a homeomorphism onto the open set of points with `t ∈ (0, 1)`.
    let e : M × ioo ≃ₜ range (cylι M) :=
      { toFun := fun p => ⟨cylι M p, p, rfl⟩
        invFun := fun q => (q.1.1, ⟨q.1.2.1, (mem_range_cylι M).1 q.2 |>.1 |> fun h =>
          lt_of_le_of_ne q.1.2.2.1 (Ne.symm h), lt_of_le_of_ne q.1.2.2.2
            ((mem_range_cylι M).1 q.2).2⟩)
        left_inv := fun p => rfl
        right_inv := fun q => rfl
        continuous_toFun := (continuous_cylι M).subtype_mk _
        continuous_invFun := by fun_prop }
    have : cylι M = Subtype.val ∘ e := rfl
    rw [this]
    exact hU.isOpenMap_subtype_val.comp e.isOpenMap

/-- The ends `M × {0, 1}` of the cylinder. -/
abbrev CylBdry := ((range (cylι M))ᶜ : Set (M × I))

/-- The collar neighbourhood of the ends, the points with `t ≠ 1/2`. -/
abbrev CylCollar := {p : M × I // (p.2 : ℝ) ≠ 1 / 2}

omit [TopologicalSpace M] in
theorem bdry_eq (b : CylBdry M) : ((b.1.2 : ℝ) = 0 ∨ (b.1.2 : ℝ) = 1) :=
  (mem_compl_range_cylι M).1 b.2

/-- The end `b.2 ∈ {0, 1}` moved inwards by `u / 2`. -/
def collarT (t u : ℝ) : ℝ := t + (1 - 2 * t) * (u / 2)

theorem collarT_mem {t u : ℝ} (ht : t = 0 ∨ t = 1) (hu : u ∈ Ico (0 : ℝ) 1) :
    collarT t u ∈ Icc (0 : ℝ) 1 ∧ collarT t u ≠ 1 / 2 := by
  obtain ⟨hu0, hu1⟩ := hu
  rcases ht with rfl | rfl <;> simp only [collarT] <;> refine ⟨⟨by linarith, by linarith⟩, ?_⟩ <;>
    intro h <;> linarith

/-- The sign `±1` of `2t − 1` off `t = 1/2`. -/
def sgnHalf (t : ℝ) : ℝ := (2 * t - 1) / |2 * t - 1|

theorem sgnHalf_eq (t : ℝ) (ht : t ≠ 1 / 2) : sgnHalf t = 1 ∨ sgnHalf t = -1 := by
  have h : 2 * t - 1 ≠ 0 := fun h => ht (by linarith)
  unfold sgnHalf
  rcases lt_or_gt_of_ne h with h' | h'
  · right; rw [abs_of_neg h', div_neg, div_self h]
  · left; rw [abs_of_pos h', div_self h]

/-- The collar `(M × {0, 1}) × [0, 1) ≃ {t ≠ 1/2}`. -/
def collarHomeomorph : CylBdry M × Ico (0 : ℝ) 1 ≃ₜ CylCollar M where
  toFun p := ⟨(p.1.1.1, ⟨collarT p.1.1.2 p.2, (collarT_mem (bdry_eq M p.1) p.2.2).1⟩),
    (collarT_mem (bdry_eq M p.1) p.2.2).2⟩
  invFun q :=
    (⟨(q.1.1, ⟨(1 + sgnHalf q.1.2) / 2, by
        rcases sgnHalf_eq _ q.2 with h | h <;> rw [h] <;> norm_num⟩),
      (mem_compl_range_cylι M).2 (by
        rcases sgnHalf_eq _ q.2 with h | h <;> simp only [h] <;> norm_num)⟩,
      ⟨1 - |1 - 2 * (q.1.2 : ℝ)|, by
        constructor
        · have := q.1.2.2.1; have := q.1.2.2.2
          rw [sub_nonneg, abs_le]; constructor <;> linarith
        · have h : 1 - 2 * (q.1.2 : ℝ) ≠ 0 := fun h => q.2 (by linarith)
          have := abs_pos.2 h; linarith⟩)
  left_inv p := by
    obtain ⟨b, u, hu0, hu1⟩ := p
    have hb := bdry_eq M b
    refine Prod.ext (Subtype.ext (Prod.ext rfl (Subtype.ext ?_))) (Subtype.ext ?_)
    · change (1 + sgnHalf (collarT (b.1.2 : ℝ) u)) / 2 = b.1.2
      rcases hb with h | h <;> rw [h] <;> simp only [sgnHalf, collarT]
      · rw [show 2 * (0 + (1 - 2 * 0) * (u / 2)) - 1 = u - 1 by ring,
          abs_of_neg (by linarith), div_neg, div_self (by linarith)]; norm_num
      · rw [show 2 * (1 + (1 - 2 * 1) * (u / 2)) - 1 = 1 - u by ring,
          abs_of_pos (by linarith), div_self (by linarith)]; norm_num
    · change 1 - |1 - 2 * collarT (b.1.2 : ℝ) u| = u
      rcases hb with h | h <;> rw [h] <;> simp only [collarT]
      · rw [show 1 - 2 * (0 + (1 - 2 * 0) * (u / 2)) = 1 - u by ring, abs_of_pos (by linarith)]
        ring
      · rw [show 1 - 2 * (1 + (1 - 2 * 1) * (u / 2)) = -(1 - u) by ring, abs_neg,
          abs_of_pos (by linarith)]
        ring
  right_inv q := by
    obtain ⟨⟨x, t⟩, ht⟩ := q
    refine Subtype.ext (Prod.ext rfl (Subtype.ext ?_))
    change collarT ((1 + sgnHalf (t : ℝ)) / 2) (1 - |1 - 2 * (t : ℝ)|) = t
    have h : 2 * (t : ℝ) - 1 ≠ 0 := fun h => ht (by linarith)
    unfold collarT sgnHalf
    rcases lt_or_gt_of_ne h with h' | h'
    · rw [abs_of_neg h', abs_of_pos (by linarith : (0 : ℝ) < 1 - 2 * t), div_neg, div_self h]
      ring
    · rw [abs_of_pos h', abs_of_neg (by linarith : 1 - 2 * (t : ℝ) < 0), div_self h]
      ring
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.prodMk (by fun_prop) ?_) _
    exact Continuous.subtype_mk (by unfold collarT; fun_prop) _
  continuous_invFun := by
    have hs : Continuous fun q : CylCollar M => sgnHalf (q.1.2 : ℝ) := by
      unfold sgnHalf
      refine Continuous.div (by fun_prop) (by fun_prop) fun q h => ?_
      exact q.2 (by have := abs_eq_zero.1 h; linarith)
    refine Continuous.prodMk ?_ ?_
    · exact Continuous.subtype_mk (Continuous.prodMk (by fun_prop)
        (Continuous.subtype_mk (by fun_prop) _)) _
    · exact Continuous.subtype_mk (by fun_prop) _

/-- **The ends of the cylinder are collared.** -/
theorem isCollared_cylBdry : IsCollared (Subtype.val : CylBdry M → M × I) := by
  refine isCollared_iff.2 ⟨fun p => ((collarHomeomorph M p : CylCollar M) : M × I), ?_, ?_⟩
  · have hU : IsOpen {p : M × I | (p.2 : ℝ) ≠ 1 / 2} :=
      isOpen_ne_fun (by fun_prop) continuous_const
    exact hU.isOpenEmbedding_subtypeVal.comp (collarHomeomorph M).isOpenEmbedding
  · intro b
    have h1 : ((collarHomeomorph M (b, ⟨0, by norm_num, by norm_num⟩) : CylCollar M) : M × I).1 =
        b.1.1 := rfl
    refine Prod.ext h1 (Subtype.ext ?_)
    change collarT (b.1.2 : ℝ) 0 = b.1.2
    simp [collarT]

end Geometry

/-! ### Local homology of images -/

section Local

variable {M N : Type} [TopologicalSpace M] [TopologicalSpace N]

/-- The image `f_* μ` restricted to a point `y` is the image of `μ` along any set containing the
fibre over `y`, under the map of pairs `f`. -/
theorem singularHomologyToLocalHomology_map (f : C(M, N)) {k : ℕ}
    (μ : ((TopCat.toSSet.obj (TopCat.of M)).homology Rℤ k : ModuleCat.{0} ℤ)) (y : N)
    {S : Set M} (h : f ⁻¹' {y} ⊆ S) :
    singularHomologyToLocalHomology Rℤ y k
        (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj Rℤ).map
          (TopCat.ofHom f) μ) =
      localHomologyMap Rℤ f h k
        (((TopPair.ofSubset (Sᶜ : Set (TopCat.of M))).singularHomologyπ
          (C := ModuleCat.{0} ℤ) Rℤ k).hom μ) := by
  have hn := congrArg (fun φ ↦ φ.hom μ)
    (TopPair.singularHomologyπ_naturality (TopPair.ofSubsetMap (X := TopCat.of M)
      (Y := TopCat.of N) (B := (Sᶜ : Set M)) (B' := ({y}ᶜ : Set N)) (TopCat.ofHom f)
      ((mapsTo_preimage _ _).mono_left (compl_subset_compl.2 h))) Rℤ k)
  erw [TopPair.ofSubsetMap_fst] at hn
  erw [singularHomologyToLocalHomology_eq_singularHomologyπ]
  rw [localHomologyMap_def]
  exact hn

end Local

/-! ### The degree difference -/

section Degree

open AlgebraicTopology TopComb.CylinderPair

variable {M E V : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {m : ℕ}
  [Fact (finrank ℝ V = m + 1 + 1)]

/-- The open cylinder `M × (0, 1)` is a manifold modelled on `E × ℝ`, with the product charts
(`prodChartedSpace`; its model `ModelProd` is the product as a type). -/
instance instChartedSpaceCyl : ChartedSpace (E × ℝ) (M × ioo) :=
  prodChartedSpace E M ℝ ioo

variable (M) in
/-- The bottom end `x ↦ (x, 0)`. -/
def end₀ : C(M, CylBdry M) :=
  ⟨fun x => ⟨(x, 0), (mem_compl_range_cylι M).2 (Or.inl rfl)⟩, by fun_prop⟩

variable (M) in
/-- The top end `x ↦ (x, 1)`. -/
def end₁ : C(M, CylBdry M) :=
  ⟨fun x => ⟨(x, 1), (mem_compl_range_cylι M).2 (Or.inr rfl)⟩, by fun_prop⟩

omit [T2Space M] [CompactSpace M] [ConnectedSpace M] in
theorem isOpenEmbedding_end₁ : IsOpenEmbedding (end₁ M) := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap (end₁ M).continuous
    (fun x y h => congrArg (fun b : CylBdry M => b.1.1) h) fun U hU => ?_
  have : end₁ M '' U = (fun b : CylBdry M => b.1.1) ⁻¹' U ∩ {b | (b.1.2 : ℝ) ≠ 0} := by
    ext b
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨hx, by simp [end₁]⟩
    · rintro ⟨hb, hb0⟩
      refine ⟨b.1.1, hb, Subtype.ext (Prod.ext rfl (Subtype.ext ?_))⟩
      exact (((bdry_eq M b).resolve_left hb0)).symm
  rw [this]
  exact (hU.preimage (by fun_prop)).inter (isOpen_ne_fun (by fun_prop) continuous_const)

omit [T2Space M] [CompactSpace M] [ConnectedSpace M] in
/-- **The connecting morphism of the cylinder** is `ι₁ − ι₀` on a class of `M` (Tau Ceti's
`singularHomologyδ_cylinderBoundaryPair`). -/
theorem exists_singularHomologyδ_eq {k : ℕ}
    (γ : ((TopPair.ofSubset ((range (cylι M))ᶜ : Set (TopCat.of (M × I)))).singularHomology Rℤ
      (k + 1) : ModuleCat.{0} ℤ)) :
    ∃ c : ((TopCat.toSSet.obj (TopCat.of M)).homology Rℤ k : ModuleCat.{0} ℤ),
      (TopPair.ofSubset ((range (cylι M))ᶜ : Set (TopCat.of (M × I)))).singularHomologyδ Rℤ
          (k + 1) k rfl γ =
        (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj Rℤ).map
            (TopCat.ofHom (end₁ M))).hom c -
          (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj Rℤ).map
            (TopCat.ofHom (end₀ M))).hom c := by
  have key : ∀ (B : Set (TopCat.of (M × I))) (hB : B = cylinderBoundary (TopCat.of M))
      (j₀ j₁ : TopCat.of M ⟶ TopCat.of B) (h₀ : ∀ x, (j₀ x).1 = (x, 0))
      (h₁ : ∀ x, (j₁ x).1 = (x, 1))
      (γ : ((TopPair.ofSubset B).singularHomology Rℤ (k + 1) : ModuleCat.{0} ℤ)),
      ∃ c : ((TopCat.toSSet.obj (TopCat.of M)).homology Rℤ k : ModuleCat.{0} ℤ),
        (TopPair.ofSubset B).singularHomologyδ Rℤ (k + 1) k rfl γ =
          (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj Rℤ).map j₁).hom c -
            (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj Rℤ).map j₀).hom
              c := by
    intro B hB j₀ j₁ h₀ h₁ γ
    subst hB
    have e₀ : j₀ = cylinderBoundaryι₀ (TopCat.of M) := by
      exact ConcreteCategory.hom_ext _ _ fun x =>
        Subtype.ext ((h₀ x).trans (cylinderBoundaryι₀_apply _ x).symm)
    have e₁ : j₁ = cylinderBoundaryι₁ (TopCat.of M) := by
      exact ConcreteCategory.hom_ext _ _ fun x =>
        Subtype.ext ((h₁ x).trans (cylinderBoundaryι₁_apply _ x).symm)
    subst e₀ e₁
    refine ⟨(singularHomologyCylinderBoundaryPairIso (TopCat.of M) Rℤ k).hom γ, ?_⟩
    exact (congrArg (fun f => f.hom γ)
      (singularHomologyδ_cylinderBoundaryPair (TopCat.of M) Rℤ k)).trans rfl
  refine key _ ?_ (TopCat.ofHom (end₀ M)) (TopCat.ofHom (end₁ M)) (fun _ => rfl) (fun _ => rfl) γ
  ext p
  change p ∈ (range (cylι M))ᶜ ↔ _
  rw [mem_compl_range_cylι, mem_cylinderBoundary]
  constructor
  · rintro (h | h)
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Subtype.ext h)
  · rintro (h | h)
    · left; rw [h]; rfl
    · right; rw [h]; rfl

omit [CompactSpace M] [ConnectedSpace M] in
/-- If `ι₁ c − ι₀ c` is a fundamental class of the ends `M × {0, 1}`, then `c` is a fundamental
class of `M`: at a point `(x, 1)` the bottom end contributes nothing, and the top end is an open
embedding. -/
theorem isFundamentalClass_of_sub {k : ℕ}
    {c : ((TopCat.toSSet.obj (TopCat.of M)).homology Rℤ k : ModuleCat.{0} ℤ)}
    (h : IsFundamentalClass
      ((((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj Rℤ).map
          (TopCat.ofHom (end₁ M))).hom c -
        (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj Rℤ).map
          (TopCat.ofHom (end₀ M))).hom c)) :
    IsFundamentalClass c := by
  rw [isFundamentalClass_iff]
  intro x
  have hx := (isFundamentalClass_iff _).1 h (end₁ M x)
  have h1 : end₁ M ⁻¹' {end₁ M x} ⊆ {x} := fun y hy =>
    (isOpenEmbedding_end₁ (M := M)).injective hy
  have h0 : end₀ M ⁻¹' {end₁ M x} ⊆ ∅ := fun y hy => by
    have := congrArg (fun b : CylBdry M => (b.1.2 : ℝ)) hy
    simp [end₀, end₁] at this
  erw [map_sub] at hx
  rw [singularHomologyToLocalHomology_map (end₁ M) c (end₁ M x) h1,
    singularHomologyToLocalHomology_map (end₀ M) c (end₁ M x) h0] at hx
  have hz : localHomologyMap Rℤ (end₀ M) h0 k = 0 := (isZero_localHomology_empty Rℤ k).eq_of_src _ _
  have hz' : ∀ y, ConcreteCategory.hom (localHomologyMap Rℤ (end₀ M) h0 k) y = 0 := fun y => by
    rw [hz]; rfl
  rw [hz', sub_zero] at hx
  erw [singularHomologyToLocalHomology_eq_singularHomologyπ]
  generalize ((TopPair.ofSubset ({x}ᶜ : Set (TopCat.of M))).singularHomologyπ
    (C := ModuleCat.{0} ℤ) Rℤ k).hom c = b at hx ⊢
  set e := (localHomologyIsoOfIsOpenEmbedding Rℤ (isOpenEmbedding_end₁ (M := M)) x k).toLinearEquiv
  have heb : e b = localHomologyMap Rℤ (end₁ M) h1 k b := by
    rw [Iso.toLinearEquiv_apply, localHomologyIsoOfIsOpenEmbedding_hom]; rfl
  rw [← heb] at hx
  have : Submodule.span ℤ {b} = Submodule.map e.symm.toLinearMap (Submodule.span ℤ {e b}) := by
    rw [Submodule.map_span, Set.image_singleton, LinearEquiv.coe_coe, e.symm_apply_apply]
  rw [this, hx, Submodule.map_top, LinearEquiv.range]

/-- The straight-line homotopy `(1 − t) φ + t ψ` on `M × [0, 1]`. -/
def cylHomotopy (φ ψ : C(M, sphere (0 : V) 1)) : C(M × I, V) :=
  ⟨fun p => (1 - (p.2 : ℝ)) • (φ p.1 : V) + (p.2 : ℝ) • (ψ p.1 : V), by fun_prop⟩

/-- **The cylinder map** `F(x, t) = (1 − t) φ(x) + t ψ(x)` on `M × (0, 1)`. -/
def cylMap (φ ψ : C(M, sphere (0 : V) 1)) : C(M × ioo, V) :=
  (cylHomotopy φ ψ).comp ⟨cylι M, continuous_cylι M⟩

omit [T2Space M] [CompactSpace M] [ConnectedSpace M] [FiniteDimensional ℝ V]
  [Fact (finrank ℝ V = m + 1 + 1)] in
theorem cylMap_apply (φ ψ : C(M, sphere (0 : V) 1)) (p : M × ioo) :
    cylMap φ ψ p = (1 - (p.2 : ℝ)) • (φ p.1 : V) + (p.2 : ℝ) • (ψ p.1 : V) := rfl

omit [T2Space M] [CompactSpace M] [ConnectedSpace M] [FiniteDimensional ℝ V]
  [Fact (finrank ℝ V = m + 1 + 1)] in
theorem cylHomotopy_ne_zero (φ ψ : C(M, sphere (0 : V) 1)) :
    ∀ z ∈ (range (cylι M))ᶜ, cylHomotopy φ ψ z ≠ 0 := by
  intro z hz
  have hφ := norm_eq_of_mem_sphere (φ z.1)
  have hψ := norm_eq_of_mem_sphere (ψ z.1)
  intro h0
  rcases (mem_compl_range_cylι M).1 hz with h | h
  · simp only [cylHomotopy, ContinuousMap.coe_mk, h, sub_zero, one_smul, zero_smul,
      add_zero] at h0
    rw [h0, norm_zero] at hφ
    norm_num at hφ
  · simp only [cylHomotopy, ContinuousMap.coe_mk, h, sub_self, one_smul, zero_smul,
      zero_add] at h0
    rw [h0, norm_zero] at hψ
    norm_num at hψ

/-- The local degree of a cylinder map with unit-length endpoint values is the difference
of the degrees of its endpoints, up to a sign determined by the orientations. -/
theorem localDegree_cylinder_eq (o : HomologicalOrientation M E (m + 1)) (hE : finrank ℝ E = m + 1)
    (oP : HomologicalOrientation (M × ioo) (E × ℝ) (m + 1 + 1))
    (hP : finrank ℝ (E × ℝ) = m + 1 + 1) (oV : HomologicalOrientation V V (m + 1 + 1))
    (oS : HomologicalOrientation (sphere (0 : V) 1) (EuclideanSpace ℝ (Fin (m + 1))) (m + 1)) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∀ (φ ψ : C(M, sphere (0 : V) 1)) (F : C(M × I, V)),
      (∀ x, F (x, 0) = (φ x : V)) → (∀ x, F (x, 1) = (ψ x : V)) →
      oP.localDegree oV hP (F.comp ⟨cylι M, continuous_cylι M⟩) 0 =
        ε * (o.degree oS hE ψ - o.degree oS hE φ) := by
  have hS : finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) = m + 1 := by simp
  have : ConnectedSpace (sphere (0 : V) 1) := connectedSpace_sphere (m := m)
  have : Nonempty (sphere (0 : V) 1) := ConnectedSpace.toNonempty
  have hι := isOpenEmbedding_cylι M
  have hf := isCollared_cylBdry M
  -- The boundary class is `ι₁ c − ι₀ c` with `c = u [M]`, `u = ±1`.
  obtain ⟨c, hc⟩ := exists_singularHomologyδ_eq (M := M) (k := m + 1)
    (oP.fundamentalClassRel hP hι (range_eq_compl_range_subtypeVal _) hf)
  have hβ : boundaryClass oP hP hι hf = _ := hc
  have hfund := isFundamentalClass_boundaryClass oP hP hι hf
  rw [hβ] at hfund
  obtain ⟨u, hu, hcu⟩ := eq_zsmul_fundamentalClass_of_isFundamentalClass o hE
    (isFundamentalClass_of_sub hfund)
  -- The sphere class is `w [S(V)]`, `w = ±1`.
  obtain ⟨w, hw, hsph⟩ := radialδ_localOrientation oV oS
  obtain ⟨e, he⟩ := (oS.isFundamentalClass_fundamentalClass hS).exists_linearEquiv_isUnit hS
    (k := ℤ) (ULift.moduleEquiv (R := ℤ) (M := ℤ))
  refine ⟨w * u, ?_, fun φ ψ F h₀ h₁ => ?_⟩
  · rcases hw with rfl | rfl <;> rcases hu with rfl | rfl <;> norm_num
  have hF : ∀ z ∈ (range (cylι M))ᶜ, F z ≠ 0 := by
    rintro ⟨x, t⟩ hz
    rcases (mem_compl_range_cylι M).1 hz with ht | ht
    · have ht' : t = 0 := Subtype.ext ht
      rw [ht', h₀]
      exact norm_ne_zero_iff.mp (by simp [norm_eq_of_mem_sphere (φ x)])
    · have ht' : t = 1 := Subtype.ext ht
      rw [ht', h₁]
      exact norm_ne_zero_iff.mp (by simp [norm_eq_of_mem_sphere (ψ x)])
  have hmap := map_boundaryClass_eq oP hP hι hf oV F hF
  set L := oP.localDegree oV hP (F.comp ⟨cylι M, continuous_cylι M⟩) 0
  change _ = L • _ at hmap
  rw [hβ, map_sub] at hmap
  -- The radial boundary map equals the prescribed unit-valued endpoint maps.
  set bm := boundaryMap (cylι M) F hF
  have e₀ : bm.comp (end₀ M) = φ := by
    ext x : 1
    apply Subtype.ext
    rw [ContinuousMap.comp_apply, coe_boundaryMap_apply]
    change ‖F (x, 0)‖⁻¹ • F (x, 0) = (φ x : V)
    simp [h₀, norm_eq_of_mem_sphere (φ x)]
  have e₁ : bm.comp (end₁ M) = ψ := by
    ext x : 1
    apply Subtype.ext
    rw [ContinuousMap.comp_apply, coe_boundaryMap_apply]
    change ‖F (x, 1)‖⁻¹ • F (x, 1) = (ψ x : V)
    simp [h₁, norm_eq_of_mem_sphere (ψ x)]
  -- `c = u [M]`, so the composite with an end `χ` carries `c` to `u (bm ∘ χ)_*[M]`.
  have hcomp : ∀ (χ : C(M, CylBdry M)),
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) (m + 1)).obj Rℤ).map
        (TopCat.ofHom bm)).hom
        ((((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) (m + 1)).obj Rℤ).map
          (TopCat.ofHom χ)).hom c) =
      u • (o.degree oS hE (bm.comp χ) • oS.fundamentalClass hS) := by
    intro χ
    rw [hcu, ← o.mapFundamentalClass_eq_degree_smul oS hE hS,
      HomologicalOrientation.mapFundamentalClass_def]
    erw [← ModuleCat.comp_apply, ← Functor.map_comp, map_zsmul]
    rfl
  rw [hcomp, hcomp, e₀, e₁] at hmap
  unfold sphereClass at hmap
  rw [hsph] at hmap
  have h2 := congrArg e hmap
  erw [map_sub, map_zsmul, map_zsmul, map_zsmul, map_zsmul, map_zsmul, map_zsmul] at h2
  simp only [smul_eq_mul] at h2
  have hne : e (oS.fundamentalClass hS) ≠ 0 := he.ne_zero
  have h3 : L * w = u * (o.degree oS hE ψ - o.degree oS hE φ) := by
    have h4 : (u * (o.degree oS hE ψ - o.degree oS hE φ) - L * w) *
        e (oS.fundamentalClass hS) = 0 := by linear_combination h2
    rcases mul_eq_zero.1 h4 with h5 | h5
    · linarith
    · exact absurd h5 hne
  have hww : w * w = 1 := by rcases hw with rfl | rfl <;> norm_num
  calc L = L * w * w := by rw [mul_assoc, hww, mul_one]
    _ = w * u * (o.degree oS hE ψ - o.degree oS hE φ) := by rw [h3]; ring

/-- **The difference of two degrees is a local degree on the cylinder.** For orientations of `M`,
of `M × (0, 1)`, of `V` and of `S(V)` there is a sign `ε = ±1` such that for all continuous
`φ, ψ : M → S(V)`, the local degree at `0` of `F(x, t) = (1 − t) φ(x) + t ψ(x)` on `M × (0, 1)` is
`ε (deg ψ − deg φ)`. -/
theorem localDegree_cylMap_eq (o : HomologicalOrientation M E (m + 1)) (hE : finrank ℝ E = m + 1)
    (oP : HomologicalOrientation (M × ioo) (E × ℝ) (m + 1 + 1))
    (hP : finrank ℝ (E × ℝ) = m + 1 + 1) (oV : HomologicalOrientation V V (m + 1 + 1))
    (oS : HomologicalOrientation (sphere (0 : V) 1) (EuclideanSpace ℝ (Fin (m + 1))) (m + 1)) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∀ φ ψ : C(M, sphere (0 : V) 1),
      oP.localDegree oV hP (cylMap φ ψ) 0 = ε * (o.degree oS hE ψ - o.degree oS hE φ) := by
  obtain ⟨ε, hε, h⟩ := localDegree_cylinder_eq o hE oP hP oV oS
  refine ⟨ε, hε, fun φ ψ => h φ ψ (cylHomotopy φ ψ) ?_ ?_⟩
  · intro x; simp [cylHomotopy]
  · intro x; simp [cylHomotopy]

end Degree

end TopComb.EquivHopf
