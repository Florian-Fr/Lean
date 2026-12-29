module

public import TopComb.TopologicalPach.CompactField
public import TopComb.TopologicalPach.DiagonalManifoldDegree
public import TauCeti.AlgebraicTopology.Cohomology.HomotopyInvariance

/-! # The normalized supported diagonal over an arbitrary field

The diagonal pair is locally a product with a pointed manifold as fibre. On
path-connected trivializing domains the ordinary slice maps are homotopic, so
a local generator can be normalized to evaluate to one on a fixed nonzero
fundamental class. These normalized classes agree on overlaps and glue by
Mayer--Vietoris. The orientation hypothesis is precisely nonzero ordinary
top homology over the chosen coefficient field.
-/

@[expose] public section
noncomputable section
open CategoryTheory Limits Set MonoidalCategory Topology Module TauCeti AlgebraicTopology TopCat
open TopComb.HyperplaneCut TopComb.ConePair TopComb.BorelDimension

namespace TopComb.TopologicalPach

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable (R : Type) [Field R]
local notation "K" => ModuleCat.of R R

/-- The diagonal pair restricted to parameters in a subset of the first factor. -/
abbrev diagOver (M : TopCat.{0}) (S : Set M) :=
  overPair (CartesianMonoidalCategory.fst M M) (diagonalComplement M) S

/-- A pointed slice in the diagonal pair restricted to an arbitrary parameter domain. -/
def pointedSliceOver (M : TopCat.{0}) {S : Set M} (y : M) (hy : y ∈ S) :
    TopPair.ofSubset ({y}ᶜ : Set M) ⟶ diagOver M S :=
  TopPair.ofHom
    (TopCat.ofHom ⟨fun x => ⟨(y,x),hy⟩, by fun_prop⟩)
    (TopCat.ofHom ⟨fun x => ⟨(y,x.1),hy,fun he => x.2 he.symm⟩, by fun_prop⟩)
    (by ext; rfl)

theorem pointedSliceOver_comp (M : TopCat.{0}) {S T : Set M} (h : S ⊆ T)
    (y : M) (hy : y ∈ S) :
    pointedSliceOver M y hy ≫ overPairMap (Z := diagonalComplement M)
      (CartesianMonoidalCategory.fst M M) h =
    pointedSliceOver M y (h hy) := by
  apply TopPair.hom_ext_of_fst
  apply TopCat.ext
  intro z
  rw [TopPair.Hom.fst_comp, ConcreteCategory.comp_apply]
  rw [overPairMap_fst_apply]
  rfl

theorem pointedSliceOver_comp_global (M : TopCat.{0}) {S : Set M} (y : M) (hy : y ∈ S) :
    pointedSliceOver M y hy ≫ restrictPreimagePairMap
      (CartesianMonoidalCategory.fst M M) (diagonalComplement M) S =
    pointedSlice M y := by
  apply TopPair.hom_ext_of_fst
  apply TopCat.ext
  intro z
  rw [TopPair.Hom.fst_comp, ConcreteCategory.comp_apply, pointedSlice,
      TopPair.ofSubsetMap_fst_apply, restrictPreimagePairMap_fst_apply]
  rfl

/-- The slice over a singleton is isomorphic to the pointed manifold pair. -/
theorem fibreToPointed_comp_pointedSliceOver (M : TopCat.{0}) (y : M) :
    fibreToPointed M y ≫ pointedSliceOver M y (mem_singleton y) = 𝟙 _ := by
  apply TopPair.hom_ext_of_fst
  apply TopCat.ext
  intro z
  apply Subtype.ext
  change (y,(z.1 : M × M).2) = z.1
  exact Prod.ext (show (z.1 : M × M).1 = y from z.2).symm rfl

/-- Evaluation of the relative slice on a chosen ordinary homology class. -/
def diagonalOverEval {M : TopCat.{0}} {S : Set M} {d : ℕ}
    (μ : ((TopCat.toSSet.obj M).homology K d : ModuleCat.{0} R))
    (v : (diagOver M S).singularCohomology K R K d) (y : M) (hy : y ∈ S) : R :=
  M.singularKronecker R d
    ((TopPair.ofSubset ({y}ᶜ : Set M)).singularCohomologyπ K R K d
      (TopPair.singularCohomologyMap (pointedSliceOver M y hy) d v)) μ

theorem diagonalOverEval_restrict {M : TopCat.{0}} {S T : Set M} {d : ℕ}
    (μ : ((TopCat.toSSet.obj M).homology K d : ModuleCat.{0} R))
    (v : (diagOver M T).singularCohomology K R K d)
    (h : S ⊆ T) (y : M) (hy : y ∈ S) :
    diagonalOverEval R μ
      (TopPair.singularCohomologyMap
        (overPairMap (Z := diagonalComplement M) (CartesianMonoidalCategory.fst M M) h) d v)
      y hy = diagonalOverEval R μ v y (h hy) := by
  unfold diagonalOverEval
  rw [← TopPair.singularCohomologyMap_comp_apply,pointedSliceOver_comp]

theorem diagonalOverEval_smul {M : TopCat.{0}} {S : Set M} {d : ℕ}
    (μ : ((TopCat.toSSet.obj M).homology K d : ModuleCat.{0} R)) (a : R)
    (v : (diagOver M S).singularCohomology K R K d) (y : M) (hy : y ∈ S) :
    diagonalOverEval R μ (a • v) y hy = a * diagonalOverEval R μ v y hy := by
  unfold diagonalOverEval
  rw [map_smul,map_smul,map_smul]
  rfl

/-- The ordinary slice of a relative class can be evaluated by restricting its ordinary image. -/
theorem diagonalOverEval_eq_ordinary {M : TopCat.{0}} {S : Set M} {d : ℕ}
    (μ : ((TopCat.toSSet.obj M).homology K d : ModuleCat.{0} R))
    (v : (diagOver M S).singularCohomology K R K d) (y : M) (hy : y ∈ S) :
    diagonalOverEval R μ v y hy =
      M.singularKronecker R d
        (TopCat.singularCohomologyMap (TopPair.Hom.fst (pointedSliceOver M y hy)) d
          ((diagOver M S).singularCohomologyπ K R K d v)) μ := by
  unfold diagonalOverEval
  exact congrArg (fun c : M.singularCohomology K R K d => M.singularKronecker R d c μ)
    (ConcreteCategory.congr_hom
      (TopPair.singularCohomologyπ_naturality (R := K) (k := R) (M := K)
        (pointedSliceOver M y hy) d) v).symm

/-- Slice evaluation is constant along a path in the parameter domain. -/
theorem diagonalOverEval_eq_of_isPathConnected {M : TopCat.{0}} {S : Set M} {d : ℕ}
    (hS : IsPathConnected S) (μ : ((TopCat.toSSet.obj M).homology K d : ModuleCat.{0} R))
    (v : (diagOver M S).singularCohomology K R K d) {x y : M} (hx : x ∈ S) (hy : y ∈ S) :
    diagonalOverEval R μ v x hx = diagonalOverEval R μ v y hy := by
  let :=  isPathConnected_iff_pathConnectedSpace.1 hS
  let p : Path (⟨x,hx⟩ : S) ⟨y,hy⟩ := PathConnectedSpace.somePath _ _
  let f : M ⟶ (diagOver M S).fst := TopPair.Hom.fst (pointedSliceOver M x hx)
  let g : M ⟶ (diagOver M S).fst := TopPair.Hom.fst (pointedSliceOver M y hy)
  let H : f.hom.Homotopy g.hom :=
    { toFun := fun q => ⟨(((p q.1 : S) : M),q.2),(p q.1).2⟩
      continuous_toFun := by fun_prop
      map_zero_left := fun z => Subtype.ext (Prod.ext
        (congrArg Subtype.val p.source) rfl)
      map_one_left := fun z => Subtype.ext (Prod.ext
        (congrArg Subtype.val p.target) rfl) }
  rw [diagonalOverEval_eq_ordinary,diagonalOverEval_eq_ordinary]
  change M.singularKronecker R d (TopCat.singularCohomologyMap f d
    ((diagOver M S).singularCohomologyπ K R K d v)) μ =
      M.singularKronecker R d (TopCat.singularCohomologyMap g d
        ((diagOver M S).singularCohomologyπ K R K d v)) μ
  rw [TopCat.Homotopy.congr_singularCohomologyMap (f := f) (g := g) H K R K d]

variable {B E : Type} [TopologicalSpace B] [T2Space B] [CompactSpace B] [ConnectedSpace B]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E B]

omit [CompactSpace B] [ConnectedSpace B] in
/-- Over any field the cohomology of a pointed manifold is generated in its dimension. -/
theorem exists_field_pointed_pair_generator (x : B) {d : ℕ} (hd : finrank ℝ E = d) :
    ∃ g : (TopPair.ofSubset ({x}ᶜ : Set (TopCat.of B))).singularCohomology K R K d,
      IsGenerator (k := R) g := by
  let P := TopPair.ofSubset ({x}ᶜ : Set (TopCat.of B))
  let e : (P.singularHomology K d : ModuleCat.{0} R) ≃ₗ[R] R :=
    localHomologySingletonLinearEquiv K hd (LinearEquiv.refl _ _) x
  let c := P.singularCohomologyDualEquiv (k := R) d
  let g := c.symm e.toLinearMap
  have heg : e.toLinearMap ≠ 0 := by
    intro h
    have hx := congrArg (fun f : (P.singularHomology K d : ModuleCat.{0} R) →ₗ[R] R =>
      f (e.symm 1)) h
    simp at hx
  refine ⟨g,isGenerator_of (c.symm.map_ne_zero_iff.2 heg) ?_ ?_⟩
  · intro v
    refine ⟨c v (e.symm 1), c.injective ?_⟩
    rw [map_smul, show g = c.symm e.toLinearMap from rfl, LinearEquiv.apply_symm_apply]
    ext y
    change c v (e.symm 1) * e y = c v y
    have hy : y = (e y) • e.symm 1 := e.injective (by simp)
    conv_rhs => rw [hy,map_smul,smul_eq_mul,mul_comm]
  · intro m hm
    have hz := isZero_singularHomology_complSingleton_of_ne K (chartAt E x)
      (mem_chart_source E x) hd hm
    have hsub := ModuleCat.subsingleton_of_isZero hz
    exact (P.singularCohomologyDualEquiv (k := R) m).toEquiv.subsingleton

/-- Local classes with nonzero fibre restrictions exist over any product chart,
without orientability assumptions. -/
theorem exists_field_generator_over_chart {M F : TopCat.{0}} {A : Set F} {S : Set M}
    {d : ℕ} {g : (TopPair.ofSubset A).singularCohomology K R K d}
    (hg : IsGenerator (k := R) g)
    (C : PairChart A (CartesianMonoidalCategory.fst M M) (diagonalComplement M) S) :
    ∃ v : (diagOver M S).singularCohomology K R K d,
      ∀ y (hy : y ∈ S), TopPair.singularCohomologyMap
        (overPairMap (Z := diagonalComplement M) (CartesianMonoidalCategory.fst M M)
          (singleton_subset_iff.2 hy)) d v ≠ 0 := by
  have hi := (ConcreteCategory.isIso_iff_bijective _).1 (C.isIso_pairMap (k := R) d)
  obtain ⟨v, hv⟩ := hi.2 (TopPair.singularCohomologyMap (sndPair C.base A) d g)
  refine ⟨v, fun y hy h0 ↦ hg.ne_zero ?_⟩
  obtain ⟨x, hx⟩ := C.baseHomeo.surjective ⟨y, hy⟩
  obtain rfl : ((C.baseHomeo x : S) : M) = y := congrArg Subtype.val hx
  have h : fiberIncl x A ≫ C.pairMap =
      fiberChart C x ≫ overPairMap (CartesianMonoidalCategory.fst M M)
        (singleton_subset_iff.2 (C.baseHomeo x).2) :=
    TopPair.hom_ext_of_fst _ (TopCat.ext fun y ↦ by
      have h := fiberIncl_fst_apply x A y
      rw [TopPair.Hom.fst_comp, TopPair.Hom.fst_comp, ConcreteCategory.comp_apply,
        ConcreteCategory.comp_apply, h]
      exact (overPairMap_fst_apply (CartesianMonoidalCategory.fst M M) (diagonalComplement M) (singleton_subset_iff.2 (C.baseHomeo x).2)
        ⟨C.total (x, y), C.proj (x, y)⟩).symm)
  have h₁ := congrArg (TopPair.singularCohomologyMap (fiberIncl x A) d) hv
  rw [← TopPair.singularCohomologyMap_comp_apply, h, TopPair.singularCohomologyMap_comp_apply, h0,
    map_zero, ← TopPair.singularCohomologyMap_comp_apply, fiberIncl_comp_sndPair,
    TopPair.singularCohomologyMap_id] at h₁
  exact h₁.symm

/-- On a path-connected chart, scale a local generator to have degree one on all fibres. -/
theorem exists_normalized_field_over_chart {d : ℕ} (hd : finrank ℝ E = d)
    {μ : ((TopCat.toSSet.obj (TopCat.of B)).homology K d : ModuleCat.{0} R)} (hμ : μ ≠ 0)
    {x₀ : B} {g : (TopPair.ofSubset ({x₀}ᶜ : Set (TopCat.of B))).singularCohomology K R K d}
    (hg : IsGenerator (k := R) g) {S : Set B} (hS : IsPathConnected S)
    (C : PairChart ({x₀}ᶜ : Set (TopCat.of B)) (CartesianMonoidalCategory.fst (TopCat.of B)
      (TopCat.of B)) (diagonalComplement (TopCat.of B)) S) :
    ∃ v : (diagOver (TopCat.of B) S).singularCohomology K R K d,
      ∀ y (hy : y ∈ S), diagonalOverEval R μ v y hy = 1 := by
  obtain ⟨v,hv⟩ := exists_field_generator_over_chart R hg C
  obtain ⟨y,hy⟩ := hS.nonempty
  have hn : TopPair.singularCohomologyMap (pointedSliceOver (TopCat.of B) y hy) d v ≠ 0 := by
    intro hz
    apply hv y hy
    have h := congrArg (TopPair.singularCohomologyMap (fibreToPointed (TopCat.of B) y) d) hz
    rw [← TopPair.singularCohomologyMap_comp_apply,map_zero] at h
    have he : fibreToPointed (TopCat.of B) y ≫ pointedSliceOver (TopCat.of B) y hy =
        overPairMap (Z := diagonalComplement (TopCat.of B))
          (CartesianMonoidalCategory.fst (TopCat.of B) (TopCat.of B))
          (singleton_subset_iff.2 hy) := by
      rw [← pointedSliceOver_comp (TopCat.of B) (S := {y}) (T := S) (singleton_subset_iff.2 hy) y (mem_singleton y),
        ← Category.assoc, fibreToPointed_comp_pointedSliceOver, Category.id_comp]
    rwa [he] at h
  let a := diagonalOverEval R μ v y hy
  have ha : a ≠ 0 := field_point_class_eval_ne_zero R hd y hμ _ hn
  refine ⟨a⁻¹ • v, fun z hz => ?_⟩
  rw [diagonalOverEval_smul, diagonalOverEval_eq_of_isPathConnected R hS μ v hz hy]
  exact inv_mul_cancel₀ ha

/-- Two classes over a subset of a trivializing chart agree if their evaluations on
every slice agree. The degree of each slice is detected by one-dimensional local homology. -/
theorem field_over_eq_of_eval_eq {d : ℕ} (hd : finrank ℝ E = d)
    {μ : ((TopCat.toSSet.obj (TopCat.of B)).homology K d : ModuleCat.{0} R)} (hμ : μ ≠ 0)
    {x₀ : B} {g : (TopPair.ofSubset ({x₀}ᶜ : Set (TopCat.of B))).singularCohomology K R K d}
    (hg : IsGenerator (k := R) g) {S : Set B}
    (C : PairChart ({x₀}ᶜ : Set (TopCat.of B)) (CartesianMonoidalCategory.fst (TopCat.of B)
      (TopCat.of B)) (diagonalComplement (TopCat.of B)) S)
    (a b : (diagOver (TopCat.of B) S).singularCohomology K R K d)
    (hab : ∀ y (hy : y ∈ S), diagonalOverEval R μ a y hy = diagonalOverEval R μ b y hy) :
    a = b := by
  refine sub_eq_zero.1 (eq_zero_of_chart hg C _ fun y hy => ?_)
  rw [map_sub,sub_eq_zero]
  have h := field_point_class_eval_injective R hd y hμ (hab y hy)
  have he : fibreToPointed (TopCat.of B) y ≫ pointedSliceOver (TopCat.of B) y hy =
      overPairMap (Z := diagonalComplement (TopCat.of B))
        (CartesianMonoidalCategory.fst (TopCat.of B) (TopCat.of B))
        (singleton_subset_iff.2 hy) := by
    rw [← pointedSliceOver_comp (TopCat.of B) (S := {y}) (T := S) (singleton_subset_iff.2 hy) y (mem_singleton y),
      ← Category.assoc,fibreToPointed_comp_pointedSliceOver,Category.id_comp]
  simpa only [← TopPair.singularCohomologyMap_comp_apply,he] using
    congrArg (TopPair.singularCohomologyMap (fibreToPointed (TopCat.of B) y) d) h

/-- A compact connected manifold with nonzero top homology has an actual supported
diagonal class, with all point slices normalized to evaluate to one on a chosen
nonzero top homology class. No smooth or PL structure is needed. -/
theorem exists_normalized_field_manifold_diagonal_for {d : ℕ}
    (hd : finrank ℝ E = d)
    (μ : ((TopCat.toSSet.obj (TopCat.of B)).homology K d : ModuleCat.{0} R)) (hμ : μ ≠ 0) :
    ∃ D : (diagPair (TopCat.of B)).singularCohomology K R K d,
      ∀ y : B, (TopCat.of B).singularKronecker R d
        (TopCat.singularCohomologyMap (fixingFirst (TopCat.of B) (TopCat.of B) y) d
          ((diagPair (TopCat.of B)).singularCohomologyπ K R K d D)) μ = 1 := by
  classical
  obtain ⟨x₀⟩ : Nonempty B := inferInstance
  obtain ⟨V,hV⟩ := diagonal_isLocalProduct (E := E) x₀
  obtain ⟨g,hg⟩ := exists_field_pointed_pair_generator R x₀ hd
  let :=  ChartedSpace.locallyPathConnectedSpace E B
  let i : B → B := fun y => Classical.choose (show ∃ i, y ∈ V i from
    mem_iUnion.1 (hV.iUnion ▸ mem_univ y))
  have hi (y : B) : y ∈ V (i y) := Classical.choose_spec
    (show ∃ i, y ∈ V i from mem_iUnion.1 (hV.iUnion ▸ mem_univ y))
  let U : B → Set B := fun y => pathComponentIn (V (i y)) y
  have hUo (y : B) : IsOpen (U y) := (hV.isOpen _).pathComponentIn y
  have hUp (y : B) : IsPathConnected (U y) := isPathConnected_pathComponentIn (hi y)
  have hUV (y : B) : U y ⊆ V (i y) := pathComponentIn_subset
  have hU : (univ : Set B) ⊆ ⋃ y, U y :=
    fun y _ => mem_iUnion.2 ⟨y,mem_pathComponentIn_self (hi y)⟩
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover U hUo hU
  have ho (s : Finset B) : IsOpen (⋃ y ∈ s, U y) := isOpen_biUnion fun y _ => hUo y
  have norm (s : Finset B) : ∃ v : (diagOver (TopCat.of B) (⋃ y ∈ s, U y)).singularCohomology K R K d,
      ∀ y (hy : y ∈ ⋃ z ∈ s,U z), diagonalOverEval R μ v y hy = 1 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨0,fun y hy => by simp at hy⟩
    | insert j s _ ih =>
      obtain ⟨a,ha⟩ := ih
      obtain ⟨C⟩ := hV.chart (i j) (U j) (hUo j) (hUV j)
      obtain ⟨b,hb⟩ := exists_normalized_field_over_chart R hd hμ hg (hUp j) C
      have hu : (⋃ y ∈ s, U y) ∪ U j = ⋃ y ∈ insert j s, U y := by
        rw [Finset.set_biUnion_insert,union_comm]
      obtain ⟨Ci⟩ := hV.chart (i j) ((⋃ y ∈ s,U y) ∩ U j) ((ho s).inter (hUo j))
        (inter_subset_right.trans (hUV j))
      obtain ⟨v,hv₁,hv₂⟩ := exists_glue_overPair (CartesianMonoidalCategory.fst (TopCat.of B)
        (TopCat.of B)) (diagonalComplement (TopCat.of B)) hu
        ((ho s).preimage continuous_subtype_val) ((hUo j).preimage continuous_subtype_val) a b
        (field_over_eq_of_eval_eq R hd hμ hg Ci _ _ (fun y hy => by
          rw [diagonalOverEval_restrict,diagonalOverEval_restrict,ha,hb]))
      refine ⟨v,fun y hy => ?_⟩
      rcases hu.symm ▸ hy with hy' | hy'
      · have h := ha y hy'
        rw [← hv₁,diagonalOverEval_restrict] at h
        exact h
      · have h := hb y hy'
        rw [← hv₂,diagonalOverEval_restrict] at h
        exact h
  have hsu : (⋃ y ∈ s, U y) = univ := eq_univ_of_univ_subset hs
  obtain ⟨v,hv⟩ := norm s
  let q := restrictPreimagePairMap (CartesianMonoidalCategory.fst (TopCat.of B) (TopCat.of B))
    (diagonalComplement (TopCat.of B)) (⋃ y ∈ s, U y)
  have : IsIso q := isIso_restrictPreimagePairMap _ _
    (fun y => hsu.symm ▸ mem_univ y)
  obtain ⟨D,hD⟩ := ((ConcreteCategory.isIso_iff_bijective
    (TopPair.singularCohomologyMap (R := K) (k := R) (M := K) q d)).1 inferInstance).2 v
  refine ⟨D,fun y => ?_⟩
  have h := hv y (hs (mem_univ y))
  unfold diagonalOverEval at h
  rw [← hD,← TopPair.singularCohomologyMap_comp_apply,pointedSliceOver_comp_global] at h
  unfold pointedSlice at h
  rw [TopPair.singularCohomologyπ_singularCohomologyMap_ofSubsetMap] at h
  exact h

/-- Existence of the supported diagonal and its nonzero normalized fundamental cycle. -/
theorem exists_normalized_field_manifold_diagonal {d : ℕ} (hd : finrank ℝ E = d)
    (_hdpos : 0 < d)
    (hμ : ∃ μ : ((TopCat.toSSet.obj (TopCat.of B)).homology K d : ModuleCat.{0} R), μ ≠ 0) :
    ∃ (D : (diagPair (TopCat.of B)).singularCohomology K R K d)
      (μ : ((TopCat.toSSet.obj (TopCat.of B)).homology K d : ModuleCat.{0} R)),
      μ ≠ 0 ∧ ∀ y : B, (TopCat.of B).singularKronecker R d
        (TopCat.singularCohomologyMap (fixingFirst (TopCat.of B) (TopCat.of B) y) d
          ((diagPair (TopCat.of B)).singularCohomologyπ K R K d D)) μ = 1 := by
  obtain ⟨μ,hμ⟩ := hμ
  obtain ⟨D,hD⟩ := exists_normalized_field_manifold_diagonal_for R hd μ hμ
  exact ⟨D,μ,hμ,hD⟩

end TopComb.TopologicalPach
