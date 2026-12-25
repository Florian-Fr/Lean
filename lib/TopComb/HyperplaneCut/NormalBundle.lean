module

public import TopComb.HyperplaneCut.Pattern
public import TopComb.HyperplaneCut.FiberPair
public import TopComb.HyperplaneCut.ThomClass
public import TauCeti.AlgebraicTopology.Cohomology.Excision

@[expose] public section

/-!
# Configurations in one hyperplane and their normal bundle

Let `P` be a pattern on `ι` and `W` a Hausdorff space. We consider the configurations of points of
`ℝ × W` and the open set of those that are *not level*: their first coordinates are not all equal.
The level configurations form a copy of `ℝ × P.Space W`. The space `P.Normal W` of the
configurations of points of `ℝ × W` whose projections to `W` satisfy the conditions of `P` is

* an open neighbourhood of the level configurations, so the inclusion induces an isomorphism in the
  cohomology of the pairs with the configurations that are not level (`isIso_inclusion`);
* a local product over `P.Space W` with fibre `ℝ^ι`, in which the configurations that are not level
  correspond to the nonconstant vectors (`isLocalProduct_normal`).
-/

noncomputable section

open CategoryTheory Set TopCat Topology TauCeti

namespace TopComb.HyperplaneCut

namespace Pattern

variable {ι : Type} (P Q : Pattern ι) {W W' W'' : Type} [TopologicalSpace W] [TopologicalSpace W']
  [TopologicalSpace W'']

/-- The set of the configurations that are not level: the first coordinates of the points are not
all equal. -/
def notLevel (s : C(ℝ × W, W')) : Set (P.Space s) :=
  {z | Quotient.lift (fun x : P.Conf s ↦ ∃ i j, (x i).1 ≠ (x j).1) (fun x y hxy ↦ by
    obtain ⟨g, rfl⟩ := hxy
    refine propext ⟨fun ⟨i, j, h⟩ ↦ ⟨_, _, h⟩, fun ⟨i, j, h⟩ ↦ ⟨g.1 i, g.1 j, ?_⟩⟩
    simpa [Conf.smul_apply] using h) z}

@[simp] theorem proj_mem_notLevel_iff {s : C(ℝ × W, W')} (x : P.Conf s) :
    P.proj s x ∈ P.notLevel s ↔ ∃ i j, (x i).1 ≠ (x j).1 := Iff.rfl

theorem isOpen_notLevel (s : C(ℝ × W, W')) : IsOpen (P.notLevel s) := by
  refine (isOpenQuotientMap_proj P s).isQuotientMap.isOpen_preimage.1 ?_
  have h : P.proj s ⁻¹' P.notLevel s = ⋃ i, ⋃ j, {x | (x i).1 ≠ (x j).1} := by
    ext x
    simp
  rw [h]
  exact isOpen_iUnion fun i ↦ isOpen_iUnion fun j ↦
    isOpen_ne_fun (continuous_fst.comp (Conf.continuous_eval i))
      (continuous_fst.comp (Conf.continuous_eval j))

/-- The pair of the space of configurations and the subset of those that are not level. -/
abbrev levelPair (s : C(ℝ × W, W')) : TopPair.{0} :=
  TopPair.ofSubset (X := TopCat.of (P.Space s)) (P.notLevel s)

variable {P Q}

/-- The map of pairs induced by a change of the pattern and of the conditions on the points. -/
def levelMap (h : P ≤ Q) {s : C(ℝ × W, W')} {s' : C(ℝ × W, W'')}
    (hs : ∀ x y, s' x = s' y → s x = s y) : P.levelPair s ⟶ Q.levelPair s' :=
  TopPair.ofSubsetMap (ofHom (spaceMap h (ContinuousMap.id _) hs)) fun z hz ↦ by
    obtain ⟨x, rfl⟩ := proj_surjective s z
    exact hz

theorem levelMap_fst (h : P ≤ Q) {s : C(ℝ × W, W')} {s' : C(ℝ × W, W'')}
    (hs : ∀ x y, s' x = s' y → s x = s y) :
    TopPair.Hom.fst (levelMap h hs) = ofHom (spaceMap h (ContinuousMap.id _) hs) :=
  TopPair.ofSubsetMap_fst _ _

variable (P W)

/-- The configurations of points of `ℝ × W` whose projections to `W` satisfy the conditions of
`P`. -/
abbrev normalPair : TopPair.{0} := P.levelPair (ContinuousMap.snd : C(ℝ × W, W))

/-- The space of configurations of points of `ℝ × W`, with the subset of the configurations that
are not level. -/
abbrev ambientPair : TopPair.{0} := P.levelPair (ContinuousMap.id (ℝ × W))

/-- The space of configurations of points of `W`. -/
abbrev Base : Type := P.Space (ContinuousMap.id W)

/-- The projection of the normal bundle to the configurations of points of `W`. -/
def normalProj : TopCat.of (P.Space (ContinuousMap.snd : C(ℝ × W, W))) ⟶ TopCat.of (P.Base W) :=
  ofHom (spaceMap (le_refl P) ContinuousMap.snd fun _ _ e ↦ e)

theorem snd_eq_of_id_eq (x y : ℝ × W)
    (h : ContinuousMap.id (ℝ × W) x = ContinuousMap.id (ℝ × W) y) :
    (ContinuousMap.snd : C(ℝ × W, W)) x = (ContinuousMap.snd : C(ℝ × W, W)) y :=
  congrArg Prod.snd h

/-- The inclusion of the normal bundle into the space of configurations of points of `ℝ × W`. -/
def inclusion : P.normalPair W ⟶ P.ambientPair W :=
  levelMap (le_refl P) (snd_eq_of_id_eq W)

theorem inclusion_fst : TopPair.Hom.fst (P.inclusion W) =
    ofHom (spaceMap (le_refl P) (ContinuousMap.id _) (snd_eq_of_id_eq W)) :=
  TopPair.ofSubsetMap_fst _ _

theorem inclusion_fst_proj (x : P.Conf (ContinuousMap.snd : C(ℝ × W, W))) :
    TopPair.Hom.fst (P.inclusion W) (P.proj _ x) =
      P.proj (ContinuousMap.id (ℝ × W)) (confMap (le_refl P) (ContinuousMap.id _)
        (snd_eq_of_id_eq W) x) :=
  TopPair.ofSubsetMap_fst_apply _ _ _

variable [Finite ι] [T2Space W]

theorem isOpenEmbedding_inclusion : IsOpenEmbedding (TopPair.Hom.fst (P.inclusion W)) := by
  rw [inclusion, levelMap_fst]
  exact isOpenEmbedding_spaceMap (P := P) (s := ContinuousMap.snd) (s' := ContinuousMap.id (ℝ × W))
    (ContinuousMap.id _) _ .id

/-- **Excision**: the inclusion of the normal bundle induces an isomorphism in the relative
cohomology. -/
theorem isIso_inclusion {k : Type} [Field k] (n : ℕ) :
    IsIso (TopPair.singularCohomologyMap (R := ModuleCat.of k k) (k := k) (M := ModuleCat.of k k)
      (P.inclusion W) n) := by
  let U : Bool → Set (P.ambientPair W).fst := fun b ↦
    bif b then P.notLevel (ContinuousMap.id (ℝ × W)) else range (TopPair.Hom.fst (P.inclusion W))
  refine TopPair.isIso_singularCohomologyMap_of_open_cover (P.inclusion W)
    (isOpenEmbedding_inclusion P W).isEmbedding (fun z hz ↦ ?_) U (fun b ↦ ?_)
    (eq_univ_of_forall fun z ↦ ?_) (fun b ↦ ?_) n
  · obtain ⟨x, rfl⟩ := proj_surjective _ z
    obtain ⟨y, hy⟩ := hz
    have hx := hy.trans (inclusion_fst_proj P W x)
    have hx' : P.proj (ContinuousMap.id (ℝ × W)) (confMap (le_refl P) (ContinuousMap.id _)
      (snd_eq_of_id_eq W) x) ∈ P.notLevel _ := hx ▸ y.2
    exact ⟨⟨P.proj _ x, hx'⟩, rfl⟩
  · cases b
    · exact (isOpenEmbedding_inclusion P W).isOpen_range
    · exact isOpen_notLevel P _
  · obtain ⟨x, rfl⟩ := proj_surjective _ z
    by_cases hx : ∃ i j, (x i).1 ≠ (x j).1
    · exact mem_iUnion.2 ⟨true, hx⟩
    · push Not at hx
      exact mem_iUnion.2 ⟨false, P.proj _ ⟨x.1, fun i j hij e ↦
        x.2 i j hij (Prod.ext (hx i j) e)⟩, inclusion_fst_proj P W _⟩
  · cases b
    · exact Or.inr subset_rfl
    · exact Or.inl fun z hz ↦ ⟨⟨z, hz⟩, rfl⟩

/-! ### Product charts -/

section Chart

variable {W}

/-- The point of the normal bundle over the configuration `y` with the first coordinates `t`. -/
def normalPoint (y : P.Conf (ContinuousMap.id W)) (t : ι → ℝ) :
    P.Conf (ContinuousMap.snd : C(ℝ × W, W)) := ⟨fun i ↦ (t i, y i), y.2⟩

omit [Finite ι] [T2Space W] in
theorem continuous_normalPoint {X : Type} [TopologicalSpace X]
    {y : X → P.Conf (ContinuousMap.id W)} {t : X → ι → ℝ} (hy : Continuous y)
    (ht : Continuous t) : Continuous fun x ↦ P.normalPoint (y x) (t x) :=
  Conf.continuous_mk fun i ↦ ((continuous_apply i).comp ht).prodMk
    ((Conf.continuous_eval i).comp hy)

/-- The inclusion of the fibre over the orbit of `y` into the normal bundle. -/
def normalFiber (y : P.Conf (ContinuousMap.id W)) :
    TopPair.ofSubset (X := TopCat.of (ι → ℝ)) (nonconst ι) ⟶ P.normalPair W :=
  TopPair.ofSubsetMap (ofHom ⟨fun t ↦ P.proj _ (P.normalPoint y t), (P.proj _).continuous.comp
    (P.continuous_normalPoint continuous_const continuous_id)⟩) fun _ h ↦ h

variable [LocallyCompactSpace W]

/-- A local section of the covering of the configuration space of `W` through `y`. -/
abbrev localSection (y : P.Conf (ContinuousMap.id W)) :
    OpenPartialHomeomorph (P.Base W) (P.Conf (ContinuousMap.id W)) :=
  (isQuotientCoveringMap_proj P (ContinuousMap.id W)).isLocalHomeomorph.localInverseAt y

variable (y : P.Conf (ContinuousMap.id W)) {T : Set (P.Base W)} (hT : T ⊆ (P.localSection y).source)

theorem proj_section {b : P.Base W} (hb : b ∈ (P.localSection y).source) :
    P.proj _ (P.localSection y b) = b :=
  (isQuotientCoveringMap_proj P (ContinuousMap.id W)).isLocalHomeomorph.apply_localInverseAt_of_mem
    hb

omit [Finite ι] [T2Space W] [LocallyCompactSpace W] in
variable (W) in
/-- A configuration of the normal bundle consists of its projection and the first coordinates. -/
def normalHomeomorph : P.Conf (ContinuousMap.id W) × (ι → ℝ) ≃ₜ
    P.Conf (ContinuousMap.snd : C(ℝ × W, W)) where
  toFun z := P.normalPoint z.1 z.2
  invFun x := (⟨fun i ↦ (x i).2, x.2⟩, fun i ↦ (x i).1)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := P.continuous_normalPoint continuous_fst continuous_snd
  continuous_invFun := (Conf.continuous_mk fun i ↦
    continuous_snd.comp (Conf.continuous_eval i)).prodMk
      (continuous_pi fun i ↦ continuous_fst.comp (Conf.continuous_eval i))

/-- The product chart of the normal bundle over an open subset of the domain of a section. -/
def chartFun (z : T × (ι → ℝ)) : ↥(P.normalProj W ⁻¹' T) :=
  ⟨P.proj _ (P.normalPoint (P.localSection y z.1) z.2), by
    have h : P.normalProj W (P.proj _ (P.normalPoint (P.localSection y z.1) z.2)) = z.1.1 :=
      P.proj_section y (hT z.1.2)
    rw [mem_preimage, h]
    exact z.1.2⟩

theorem bijective_chartFun : Function.Bijective (P.chartFun y hT) := by
  refine ⟨fun z z' hz ↦ ?_, fun ⟨x, hx⟩ ↦ ?_⟩
  · obtain ⟨b, t⟩ := z
    obtain ⟨b', t'⟩ := z'
    have hb : b.1 = b'.1 := (P.proj_section y (hT b.2)).symm.trans
      ((congrArg (fun x ↦ P.normalProj W (Subtype.val x)) hz).trans (P.proj_section y (hT b'.2)))
    obtain rfl := Subtype.ext hb
    obtain ⟨g, hg⟩ := proj_eq_iff.1 (congrArg Subtype.val hz)
    have h₁ : g • P.localSection y b = P.localSection y b := Conf.ext fun i ↦
      congrArg Prod.snd (congrFun (congrArg Subtype.val hg) i)
    obtain rfl := Conf.eq_one_of_smul_eq h₁
    exact Prod.ext rfl (funext fun i ↦
      (congrArg Prod.fst (congrFun (congrArg Subtype.val hg) i)).symm)
  · obtain ⟨x, rfl⟩ := proj_surjective _ x
    obtain ⟨⟨y', t⟩, rfl⟩ := (P.normalHomeomorph W).surjective x
    have hy' : P.proj _ y' ∈ T := hx
    obtain ⟨g, hg⟩ := proj_eq_iff.1 (P.proj_section y (hT hy'))
    refine ⟨(⟨_, hy'⟩, fun i ↦ t (g⁻¹.1 i)), Subtype.ext (proj_eq_iff.2 ⟨g, Conf.ext fun i ↦ ?_⟩)⟩
    exact Prod.ext rfl (congrFun (congrArg Subtype.val hg) i)

include hT in
theorem isOpenEmbedding_section (hTo : IsOpen T) :
    IsOpenEmbedding fun z : T × (ι → ℝ) ↦ P.normalPoint (P.localSection y z.1) z.2 := by
  have h₁ : IsOpenEmbedding (fun b : T ↦ P.localSection y b) :=
    (P.localSection y).isOpenEmbedding_restrict.comp (f := Set.inclusion hT)
      (IsOpenEmbedding.inclusion hT (hTo.preimage continuous_subtype_val))
  exact (P.normalHomeomorph W).isOpenEmbedding.comp (h₁.prodMap IsOpenEmbedding.id)

/-- The product chart as a homeomorphism. -/
def chartHomeomorph (hTo : IsOpen T) : T × (ι → ℝ) ≃ₜ ↥(P.normalProj W ⁻¹' T) :=
  (Equiv.ofBijective _ (P.bijective_chartFun y hT)).toHomeomorphOfContinuousOpen
    (((P.proj _).continuous.comp (P.isOpenEmbedding_section y hT hTo).continuous).subtype_mk _)
    (((isOpenQuotientMap_proj P _).isOpenMap.comp
      (P.isOpenEmbedding_section y hT hTo).isOpenMap).codRestrict _)

/-- The product chart of the pair of the normal bundle and the configurations that are not
level. -/
def normalChart (hTo : IsOpen T) : PairChart (F := TopCat.of (ι → ℝ)) (nonconst ι)
    (P.normalProj W) (P.notLevel ContinuousMap.snd) T where
  base := TopCat.of T
  total := P.chartHomeomorph y hT hTo
  baseHomeo := Homeomorph.refl T
  mem_iff _ := Iff.rfl
  proj z := P.proj_section y (hT z.1.2)

theorem normalChart_fiber (hTo : IsOpen T) (b : T) :
    (P.normalChart y hT hTo).fiber b = P.normalFiber (P.localSection y b) :=
  TopPair.hom_ext_of_fst _ (TopCat.ext fun t ↦ by
    have h₁ : TopPair.Hom.fst ((P.normalChart y hT hTo).fiber b) t = _ :=
      TopPair.ofSubsetMap_fst_apply _ _ t
    have h₂ : TopPair.Hom.fst (P.normalFiber (P.localSection y b)) t = _ :=
      TopPair.ofSubsetMap_fst_apply _ _ t
    exact h₁.trans h₂.symm)

variable (W) in
/-- **The normal bundle is a local product** with the fibre pair `ℝ^ι` and the nonconstant
vectors. -/
theorem isLocalProduct_normal : IsLocalProduct (F := TopCat.of (ι → ℝ)) (nonconst ι)
    (P.normalProj W) (P.notLevel ContinuousMap.snd) fun y ↦ (P.localSection y).source where
  isOpen y := (P.localSection y).open_source
  iUnion := eq_univ_of_forall fun b ↦ by
    obtain ⟨y, rfl⟩ := proj_surjective _ b
    exact mem_iUnion.2 ⟨y, IsLocalHomeomorph.apply_self_mem_localInverseAt_source _⟩
  chart y T hTo hT := ⟨P.normalChart y hT hTo⟩

end Chart

end Pattern

end TopComb.HyperplaneCut
