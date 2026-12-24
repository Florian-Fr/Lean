module

public import TauCeti.Topology.CWComplex.Classical.DeltaGenerated
public import TopComb.AdditiveInvariant.GComplex.ProductComplex
public import TopComb.AdditiveInvariant.PointedClasses.DeltaSmash
public import TopComb.GCW.Constructions

/-!
# Products and smash products of `G`-complexes for a finite group

Let `X` and `Y` be CW complexes, without a condition on the number of cells. The product
`X ×_Δ Y` in the category of delta-generated spaces is a CW complex with the products of the cells
of `X` and `Y` as cells (`DeltaProd.cwComplex`). For a discrete group `G` the product of two
`G`-complexes, with the diagonal action, is a `G`-complex, and for pointed `G`-complexes `X`, `Y`
the smash product `X ∧ Y` is a pointed `G`-complex, whose dimension is at most the sum of the
dimensions of `X` and `Y` (compare T. tom Dieck, *Transformation Groups*, II (1.4), p. 98).

* `DeltaProd.cwComplex`: the CW structure on `X ×_Δ Y`;
* `DeltaProd.isCellularAction`: the diagonal action is cellular;
* `PointedGSpace.exists_complex_deltaSmash`: the complex `X ∧ Y`;
* `PointedGSpace.deltaGeneratedSpace_of_isGComplex`: `G`-complexes are delta-generated.
-/

@[expose] public section

noncomputable section

open Set Topology Metric CategoryTheory
open Topology.RelCWComplex (cell openCell closedCell)
open scoped Pointwise

universe u

namespace TopComb

namespace DeltaProd

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  [CWComplex (univ : Set X)] [CWComplex (univ : Set Y)]

variable (X Y) in
/-- The `n`-cells of the product: pairs of a `p`-cell and a `q`-cell with `p + q = n`. -/
abbrev PairCell (n : ℕ) : Type u :=
  Σ pq : Finset.antidiagonal n, cell (univ : Set X) pq.1.1 × cell (univ : Set Y) pq.1.2

/-- The splitting of the coordinates of `ℝⁿ`. -/
def split {n : ℕ} (c : PairCell X Y n) :
    (Fin n → ℝ) ≃ᵢ (Fin c.1.1.1 → ℝ) × (Fin c.1.1.2 → ℝ) :=
  (Fin.appendIsometryOfEq (Finset.mem_antidiagonal.1 c.1.2)).symm

/-- The characteristic map of a product cell. -/
def pairMap {n : ℕ} (c : PairCell X Y n) : PartialEquiv (Fin n → ℝ) (DeltaProd X Y) :=
  (split c).toEquiv.transPartialEquiv
    ((RelCWComplex.map _ c.2.1).prod (RelCWComplex.map _ c.2.2))

theorem pairMap_source {n : ℕ} (c : PairCell X Y n) :
    (pairMap c).source = split c ⁻¹' ((RelCWComplex.map _ c.2.1).source ×ˢ
      (RelCWComplex.map _ c.2.2).source) := rfl

theorem pairMap_apply {n : ℕ} (c : PairCell X Y n) (x : Fin n → ℝ) :
    pairMap c x = (show DeltaProd X Y from (RelCWComplex.map _ c.2.1 (split c x).1,
      RelCWComplex.map _ c.2.2 (split c x).2)) := rfl

theorem image_pairMap {n : ℕ} (c : PairCell X Y n) (s : Set (Fin n → ℝ)) :
    pairMap c '' s =
      Prod.map (RelCWComplex.map _ c.2.1) (RelCWComplex.map _ c.2.2) '' (split c '' s) := by
  rw [image_image]
  rfl

theorem image_ball_pairMap {n : ℕ} (c : PairCell X Y n) :
    pairMap c '' ball 0 1 = openCell _ c.2.1 ×ˢ openCell _ c.2.2 := by
  rw [image_pairMap, split, Fin.image_ball_appendIsometryOfEq_symm, prodMap_image_prod, openCell,
    openCell]

theorem image_closedBall_pairMap {n : ℕ} (c : PairCell X Y n) :
    pairMap c '' closedBall 0 1 = closedCell _ c.2.1 ×ˢ closedCell _ c.2.2 := by
  rw [image_pairMap, split, Fin.image_closedBall_appendIsometryOfEq_symm, prodMap_image_prod,
    closedCell, closedCell]

theorem pairwiseDisjoint_pairMap :
    (univ : Set (Σ n, PairCell X Y n)).PairwiseDisjoint fun c ↦ pairMap c.2 '' ball 0 1 := by
  rintro ⟨n, ⟨⟨p, q⟩, hpq⟩, i, j⟩ - ⟨n', ⟨⟨p', q'⟩, hpq'⟩, i', j'⟩ - hne
  simp only [Function.onFun, image_ball_pairMap]
  refine disjoint_prod.2 (by_contra fun h ↦ hne ?_)
  rw [not_or] at h
  obtain ⟨rfl, hi⟩ := Sigma.mk.inj_iff.1
    (not_not.1 (mt RelCWComplex.disjoint_openCell_of_ne h.1))
  obtain ⟨rfl, hj⟩ := Sigma.mk.inj_iff.1
    (not_not.1 (mt RelCWComplex.disjoint_openCell_of_ne h.2))
  obtain rfl := eq_of_heq hi
  obtain rfl := eq_of_heq hj
  obtain rfl := (Finset.mem_antidiagonal.1 hpq).symm.trans (Finset.mem_antidiagonal.1 hpq')
  rfl

/-- The product of two ordinary cells. -/
def pairCell (a : Σ n, cell (univ : Set X) n) (b : Σ n, cell (univ : Set Y) n) :
    Σ n, PairCell X Y n :=
  ⟨a.1 + b.1, ⟨(a.1, b.1), Finset.mem_antidiagonal.2 rfl⟩, a.2, b.2⟩

theorem exists_pairCell (c : Σ n, PairCell X Y n) : ∃ a b, pairCell a b = c := by
  obtain ⟨n, ⟨⟨p, q⟩, h⟩, i, j⟩ := c
  obtain rfl := Finset.mem_antidiagonal.1 h
  exact ⟨⟨p, i⟩, ⟨q, j⟩, rfl⟩

/-- The boundary of a product cell is contained in finitely many product cells of smaller
dimension. -/
theorem mapsTo_pairMap {n : ℕ} (c : PairCell X Y n) : ∃ I : Π m, Finset (PairCell X Y m),
    MapsTo (pairMap c) (sphere 0 1) (⋃ (m < n) (d ∈ I m), pairMap d '' closedBall 0 1) := by
  classical
  obtain ⟨⟨⟨p, q⟩, hpq⟩, i, j⟩ := c
  rw [Finset.mem_antidiagonal] at hpq
  obtain ⟨I, hI⟩ := CWComplex.cellFrontier_subset_finite_closedCell p i
  obtain ⟨J, hJ⟩ := CWComplex.cellFrontier_subset_finite_closedCell q j
  let S : Finset (Σ n, cell (univ : Set X) n) := (Finset.range p).sigma I
  let T : Finset (Σ n, cell (univ : Set Y) n) := (Finset.range q).sigma J
  let U : Finset (Σ n, PairCell X Y n) := S.image (fun a ↦ pairCell a ⟨q, j⟩) ∪
    T.image fun b ↦ pairCell ⟨p, i⟩ b
  refine ⟨fun m ↦ U.preimage (Sigma.mk m) sigma_mk_injective.injOn, fun x hx ↦ ?_⟩
  rw [pairMap_apply]
  set y := split ⟨⟨(p, q), _⟩, i, j⟩ x
  have hx' : y ∈ sphere 0 1 ×ˢ closedBall 0 1 ∪ closedBall 0 1 ×ˢ sphere 0 1 := by
    rw [← Fin.image_sphere_appendIsometryOfEq_symm hpq]
    exact mem_image_of_mem _ hx
  rcases hx' with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · obtain ⟨m, hm, k, hkI, hk⟩ := by simpa using hI (mem_image_of_mem _ h₁)
    refine mem_iUnion₂.2 ⟨m + q, by omega, mem_iUnion₂.2 ⟨(pairCell ⟨m, k⟩ ⟨q, j⟩).2, ?_, ?_⟩⟩
    · exact Finset.mem_preimage.2 (Finset.mem_union_left _ (Finset.mem_image.2
        ⟨⟨m, k⟩, Finset.mem_sigma.2 ⟨Finset.mem_range.2 hm, hkI⟩, rfl⟩))
    · exact (image_closedBall_pairMap (pairCell ⟨m, k⟩ ⟨q, j⟩).2).symm.subset ⟨hk, y.2, h₂, rfl⟩
  · obtain ⟨m, hm, k, hkJ, hk⟩ := by simpa using hJ (mem_image_of_mem _ h₂)
    refine mem_iUnion₂.2 ⟨p + m, by omega, mem_iUnion₂.2 ⟨(pairCell ⟨p, i⟩ ⟨m, k⟩).2, ?_, ?_⟩⟩
    · exact Finset.mem_preimage.2 (Finset.mem_union_right _ (Finset.mem_image.2
        ⟨⟨m, k⟩, Finset.mem_sigma.2 ⟨Finset.mem_range.2 hm, hkJ⟩, rfl⟩))
    · exact (image_closedBall_pairMap (pairCell ⟨p, i⟩ ⟨m, k⟩).2).symm.subset ⟨⟨y.1, h₁, rfl⟩, hk⟩

theorem iUnion_pairMap :
    ⋃ (n : ℕ) (c : PairCell X Y n), pairMap c '' closedBall 0 1 = univ := by
  refine eq_univ_of_forall fun ⟨x, y⟩ ↦ ?_
  obtain ⟨p, i, hx⟩ := mem_iUnion₂.1 ((CWComplex.union (C := (univ : Set X))).symm.subset
    (mem_univ x))
  obtain ⟨q, j, hy⟩ := mem_iUnion₂.1 ((CWComplex.union (C := (univ : Set Y))).symm.subset
    (mem_univ y))
  refine mem_iUnion₂.2 ⟨_, (pairCell ⟨p, i⟩ ⟨q, j⟩).2, ?_⟩
  rw [image_closedBall_pairMap]
  exact ⟨hx, hy⟩

/-- A set in `X ×_Δ Y` is closed if its preimages under the products of the characteristic maps are
closed. -/
theorem isClosed_of_cells [T2Space X] [T2Space Y] {A : Set (DeltaProd X Y)}
    (h : ∀ (p q : ℕ) (i : cell (univ : Set X) p) (j : cell (univ : Set Y) q),
      IsClosed {z : closedBall (0 : Fin p → ℝ) 1 × closedBall (0 : Fin q → ℝ) 1 |
        (show DeltaProd X Y from (RelCWComplex.map p i z.1, RelCWComplex.map q j z.2)) ∈ A}) :
    IsClosed A := by
  refine (isOpen_compl_iff (s := A)).1 (continuous_Prop.1 (continuous_of' fun n x ↦ ?_))
  have h₁ : ∀ (q : ℕ) (j : cell (univ : Set Y) q),
      Continuous fun z : closedBall (0 : Fin q → ℝ) 1 × (univ : Set X) ↦
        (show DeltaProd X Y from ((z.2 : X), RelCWComplex.map q j z.1)) ∉ A := fun q j ↦ by
    refine TauCeti.continuous_prod_complex_iff.2 ⟨fun p i ↦ ?_,
      continuous_iff_continuousAt.2 fun z ↦ absurd z.2.2 (notMem_empty _)⟩
    exact (continuous_Prop.2 (isOpen_compl_iff.2 (h p q i j))).comp _root_.continuous_swap
  have h₂ : Continuous fun z : (Fin n → ℝ) × (univ : Set Y) ↦
      (show DeltaProd X Y from (x z.1, (z.2 : Y))) ∉ A := by
    refine TauCeti.continuous_prod_complex_iff.2 ⟨fun q j ↦ ?_,
      continuous_iff_continuousAt.2 fun z ↦ absurd z.2.2 (notMem_empty _)⟩
    exact (h₁ q j).comp (_root_.continuous_snd.prodMk
      ((x.continuous.comp _root_.continuous_fst).subtype_mk fun _ ↦ mem_univ _))
  exact h₂.comp (continuous_id.prodMap (Homeomorph.Set.univ Y).symm.continuous)

/-- **The product of two CW complexes in the category of delta-generated spaces** is a CW complex
with the products of the cells as cells. -/
@[instance_reducible]
def cwComplex [T2Space X] [T2Space Y] : CWComplex (univ : Set (DeltaProd X Y)) where
  cell := PairCell X Y
  map _ c := pairMap c
  source_eq _ c := by
    rw [pairMap_source, RelCWComplex.source_eq, RelCWComplex.source_eq]
    ext x
    rw [mem_preimage, mem_prod]
    exact (Fin.mem_ball_iff_appendIsometryOfEq_symm (Finset.mem_antidiagonal.1 c.1.2)).symm
  continuousOn n c := by
    have hm : ∀ x ∈ closedBall (0 : Fin n → ℝ) 1, split c x ∈ closedBall 0 1 ×ˢ closedBall 0 1 :=
      fun x hx ↦ by
        rw [← Fin.image_closedBall_appendIsometryOfEq_symm (Finset.mem_antidiagonal.1 c.1.2)]
        exact mem_image_of_mem _ hx
    have hs : Continuous fun x : closedBall (0 : Fin n → ℝ) 1 ↦ split c (x : Fin n → ℝ) :=
      (split c).continuous.comp continuous_subtype_val
    exact continuousOn_iff_continuous_domRestrict.2 (continuous_mk
      ((RelCWComplex.continuousOn _ c.2.1).comp_continuous (_root_.continuous_fst.comp hs)
        fun x ↦ (hm x x.2).1)
      ((RelCWComplex.continuousOn _ c.2.2).comp_continuous (_root_.continuous_snd.comp hs)
        fun x ↦ (hm x x.2).2))
  continuousOn_symm _ c := ((split c).symm.continuous.comp_continuousOn
    ((RelCWComplex.continuousOn_symm _ c.2.1).prodMap
      (RelCWComplex.continuousOn_symm _ c.2.2))).comp continuous_toProd.continuousOn
        fun _ h ↦ h
  pairwiseDisjoint' := pairwiseDisjoint_pairMap
  mapsTo' _ c := mapsTo_pairMap c
  closed' A _ hA := by
    refine isClosed_of_cells fun p q i j ↦ ?_
    have h := hA _ (pairCell ⟨p, i⟩ ⟨q, j⟩).2
    rw [image_closedBall_pairMap] at h
    have hc : Continuous fun z : closedBall (0 : Fin p → ℝ) 1 × closedBall (0 : Fin q → ℝ) 1 ↦
        (show DeltaProd X Y from (RelCWComplex.map p i z.1, RelCWComplex.map q j z.2)) :=
      continuous_mk
        ((RelCWComplex.continuousOn p i).domRestrict.comp _root_.continuous_fst)
        ((RelCWComplex.continuousOn q j).domRestrict.comp _root_.continuous_snd)
    convert h.preimage hc using 1
    ext z
    exact ⟨fun hz ↦ ⟨hz, ⟨(z.1 : Fin p → ℝ), z.1.2, rfl⟩, ⟨(z.2 : Fin q → ℝ), z.2.2, rfl⟩⟩,
      fun hz ↦ hz.1⟩
  union' := iUnion_pairMap

variable [T2Space X] [T2Space Y] {G : Type u} [Group G] [MulAction G X] [MulAction G Y]

/-- The diagonal action on the product of two complexes with cellular actions is cellular. -/
theorem isCellularAction (hX : IsCellularAction G (univ : Set X))
    (hY : IsCellularAction G (univ : Set Y)) :
    letI := cwComplex (X := X) (Y := Y)
    IsCellularAction G (univ : Set (DeltaProd X Y)) := by
  let _ := cwComplex (X := X) (Y := Y)
  have key : ∀ a b, openCell (C := (univ : Set (DeltaProd X Y))) _ (pairCell a b).2 =
      openCell a.1 a.2 ×ˢ openCell b.1 b.2 := fun a b ↦ image_ball_pairMap _
  refine ⟨fun g n c ↦ ?_, fun g n c ↦ ?_⟩
  · obtain ⟨a, b, h⟩ := exists_pairCell ⟨n, c⟩
    obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 h
    obtain rfl := eq_of_heq h
    obtain ⟨a', ha⟩ := hX.smul_openCell g a.1 a.2
    obtain ⟨b', hb⟩ := hY.smul_openCell g b.1 b.2
    refine ⟨(pairCell ⟨a.1, a'⟩ ⟨b.1, b'⟩).2, ?_⟩
    refine (congrArg (g • ·) (key a b)).trans ?_
    refine (smul_prod_set (X := X) (Y := Y) g _ _).trans ?_
    rw [ha, hb]
    exact (key ⟨a.1, a'⟩ ⟨b.1, b'⟩).symm
  · obtain ⟨a, b, h⟩ := exists_pairCell ⟨n, c⟩
    obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 h
    obtain rfl := eq_of_heq h
    intro h x hx
    have h' : (g • openCell a.1 a.2) ×ˢ (g • openCell b.1 b.2) =
        openCell a.1 a.2 ×ˢ openCell b.1 b.2 :=
      (smul_prod_set (X := X) (Y := Y) g _ _).symm.trans
        ((congrArg (g • ·) (key a b)).symm.trans (h.trans (key a b)))
    rw [prod_eq_prod_iff_of_nonempty
      (((openCell_nonempty' a).smul_set).prod (openCell_nonempty' b).smul_set)] at h'
    have hx' : x ∈ openCell a.1 a.2 ×ˢ openCell b.1 b.2 := (key a b).subset hx
    exact Prod.ext (hX.eq_of_smul_openCell g _ _ h'.1 _ hx'.1)
      (hY.eq_of_smul_openCell g _ _ h'.2 _ hx'.2)

end DeltaProd

namespace PointedGSpace

variable {G : Type u} [Group G] [TopologicalSpace G] [DiscreteTopology G]
  {X Y : PointedGSpace.{u} G}

/-- `G`-complexes of a discrete group are Hausdorff. -/
theorem t2Space_of_complex [ContinuousSMul G X] (K : RelGCWComplex G (univ : Set X) {X.pt}) :
    T2Space X :=
  have := K.t2Space
  (Homeomorph.Set.univ X).symm.isEmbedding.t2Space

/-- `G`-complexes of a discrete group are delta-generated. -/
theorem deltaGeneratedSpace_of_isGComplex [ContinuousSMul G X] (h : isGComplex G X) :
    DeltaGeneratedSpace X := by
  obtain ⟨K⟩ := h
  have := t2Space_of_complex K
  let _ := (K.ofPoint X.smul_pt).toCWComplex
  infer_instance

/-- The base point is a `0`-cell of the CW complex underlying a pointed `G`-complex: an open cell
which contains it consists of the base point. -/
theorem openCell_subset_of_pt_mem [ContinuousSMul G X]
    (K : RelGCWComplex G (univ : Set X) {X.pt}) :
    letI := (K.ofPoint X.smul_pt).toCWComplex
    ∀ (n : ℕ) (i : cell (univ : Set X) n), X.pt ∈ openCell n i → openCell n i ⊆ {X.pt} := by
  let _ := (K.ofPoint X.smul_pt).toCWComplex
  intro n i hi
  obtain ⟨⟨m, j⟩, hp, -⟩ := K.exists_cellsEquiv_ofPoint X.smul_pt
  have h := (K.ofPoint X.smul_pt).openCell_toCWComplex m j 1
  have hsub : openCell (C := (univ : Set X)) m
      (⟨j, ((1 : G) : G ⧸ (K.ofPoint X.smul_pt).isotropy m j)⟩ :
        (K.ofPoint X.smul_pt).OrdCell m) ⊆ {X.pt} := by
    rw [h]
    rintro _ ⟨x, hx, rfl⟩
    exact hp.subset (((K.ofPoint X.smul_pt).cells m).smul_charMap_mem_openCell j 1 hx)
  obtain ⟨y, hy⟩ := openCell_nonempty' (C := (univ : Set X)) ⟨m, (⟨j, ((1 : G) :
    G ⧸ (K.ofPoint X.smul_pt).isotropy m j)⟩ : (K.ofPoint X.smul_pt).OrdCell m)⟩
  obtain rfl := hsub hy
  have he := not_not.1 (mt RelCWComplex.disjoint_openCell_of_ne
    (not_disjoint_iff.2 ⟨_, hi, hy⟩))
  obtain ⟨rfl, he⟩ := Sigma.mk.inj_iff.1 he
  obtain rfl := eq_of_heq he
  exact hsub

/-- The product `X × Y` of two pointed `G`-complexes, formed in the category of delta-generated
spaces, as a `G`-complex. -/
def deltaProdComplex [ContinuousSMul G X] [ContinuousSMul G Y]
    (K : RelGCWComplex G (univ : Set X) {X.pt}) (L : RelGCWComplex G (univ : Set Y) {Y.pt}) :
    GCWComplex G (univ : Set (DeltaProd X Y)) :=
  have := t2Space_of_complex K
  have := t2Space_of_complex L
  letI := (K.ofPoint X.smul_pt).toCWComplex
  letI := (L.ofPoint Y.smul_pt).toCWComplex
  letI := DeltaProd.cwComplex (X := X) (Y := Y)
  have : ContinuousSMul G (DeltaProd X Y) := ⟨continuous_prod_of_discrete_left.2 fun g ↦
    continuous_const_smul g⟩
  (DeltaProd.isCellularAction (K.ofPoint X.smul_pt).isCellularAction
    (L.ofPoint Y.smul_pt).isCellularAction).toGCWComplex

/-- The wedge `X ∨ Y` is a subcomplex of `X × Y`. -/
theorem isSubcomplex_deltaWedge [ContinuousSMul G X] [ContinuousSMul G Y]
    (K : RelGCWComplex G (univ : Set X) {X.pt}) (L : RelGCWComplex G (univ : Set Y) {Y.pt}) :
    (deltaProdComplex K L).IsSubcomplex (deltaWedge X Y : Set (DeltaProd X Y)) ∅ := by
  have := t2Space_of_complex K
  have := t2Space_of_complex L
  let _ := (K.ofPoint X.smul_pt).toCWComplex
  let _ := (L.ofPoint Y.smul_pt).toCWComplex
  let _ := DeltaProd.cwComplex (X := X) (Y := Y)
  have : ContinuousSMul G (DeltaProd X Y) := ⟨continuous_prod_of_discrete_left.2 fun g ↦
    continuous_const_smul g⟩
  have h := DeltaProd.isCellularAction (K.ofPoint X.smul_pt).isCellularAction
    (L.ofPoint Y.smul_pt).isCellularAction
  refine h.isSubcomplex (subset_univ _) ?_ (fun g x hx ↦ (deltaWedge X Y).smul_mem g hx) ?_
  · exact (isClosed_singleton.preimage DeltaProd.continuous_fst).union
      (isClosed_singleton.preimage DeltaProd.continuous_snd)
  · intro n c
    obtain ⟨a, b, h⟩ := DeltaProd.exists_pairCell ⟨n, c⟩
    obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 h
    obtain rfl := eq_of_heq h
    have key : openCell (C := (univ : Set (DeltaProd X Y))) _ (DeltaProd.pairCell a b).2 =
      openCell a.1 a.2 ×ˢ openCell b.1 b.2 := DeltaProd.image_ball_pairMap _
    rintro ⟨x, hx, hx' | hx'⟩ y hy
    · refine .inl (openCell_subset_of_pt_mem K a.1 a.2 ?_ (key.subset hy).1)
      exact (congrArg (· ∈ openCell a.1 a.2) hx').mp (key.subset hx).1
    · refine .inr (openCell_subset_of_pt_mem L b.1 b.2 ?_ (key.subset hy).2)
      exact (congrArg (· ∈ openCell b.1 b.2) hx').mp (key.subset hx).2

/-- **The smash product of two pointed `G`-complexes** of a discrete group is a pointed
`G`-complex; if `X` and `Y` are finite-dimensional, then so is `X ∧ Y`. -/
theorem exists_complex_deltaSmash [ContinuousSMul G X] [ContinuousSMul G Y]
    (K : RelGCWComplex G (univ : Set X) {X.pt}) (L : RelGCWComplex G (univ : Set Y) {Y.pt}) :
    ∃ M : RelGCWComplex G (univ : Set (deltaSmash X Y)) {(deltaSmash X Y).pt},
      ∀ m n, K.skeletonLT (m + 1) = univ → L.skeletonLT (n + 1) = univ →
        M.skeletonLT (m + n + 1) = univ := by
  have := t2Space_of_complex K
  have := t2Space_of_complex L
  let _ := (K.ofPoint X.smul_pt).toCWComplex
  let _ := (L.ofPoint Y.smul_pt).toCWComplex
  let _ := DeltaProd.cwComplex (X := X) (Y := Y)
  have : ContinuousSMul G (DeltaProd X Y) := ⟨continuous_prod_of_discrete_left.2 fun g ↦
    continuous_const_smul g⟩
  have hE := isSubcomplex_deltaWedge K L
  refine ⟨RelGCWComplex.quotient hE, fun m n hm hn ↦ eq_univ_of_forall fun z ↦ ?_⟩
  have hK : (RelCWComplex.skeletonLT (univ : Set X) ((m + 1 : ℕ) : ℕ∞) : Set X) = univ :=
    ((K.ofPoint X.smul_pt).coe_skeletonLT_toRelCWComplex (m + 1)).trans hm
  have hL : (RelCWComplex.skeletonLT (univ : Set Y) ((n + 1 : ℕ) : ℕ∞) : Set Y) = univ :=
    ((L.ofPoint Y.smul_pt).coe_skeletonLT_toRelCWComplex (n + 1)).trans hn
  rcases Collapse.mk_or_pt z with ⟨p, rfl⟩ | rfl
  · refine .inl ⟨p, ?_, rfl⟩
    obtain ⟨a, ha, i, hi⟩ := CWComplex.mem_skeletonLT_iff.1 (hK.symm.subset (mem_univ p.1))
    obtain ⟨b, hb, j, hj⟩ := CWComplex.mem_skeletonLT_iff.1 (hL.symm.subset (mem_univ p.2))
    refine CWComplex.mem_skeletonLT_iff.2 ⟨a + b, ?_, (DeltaProd.pairCell ⟨a, i⟩ ⟨b, j⟩).2, ?_⟩
    · have ha' : a < m + 1 := by exact_mod_cast ha
      have hb' : b < n + 1 := by exact_mod_cast hb
      exact_mod_cast (by omega : a + b < m + n + 1)
    · exact (DeltaProd.image_ball_pairMap (DeltaProd.pairCell ⟨a, i⟩ ⟨b, j⟩).2).symm.subset ⟨hi, hj⟩
  · exact .inr rfl

end PointedGSpace

end TopComb
