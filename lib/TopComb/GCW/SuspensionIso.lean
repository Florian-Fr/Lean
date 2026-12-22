module

public import TopComb.GCW.Suspension

/-!
# The equivariant cellular suspension isomorphism

T. tom Dieck, *Transformation Groups*, II(3.9). For a discrete group, cellular suspension
induces an isomorphism of equivariant cohomology in degree `n` with the cohomology of the
relative cylinder in degree `n+1`.

We prove that the inclusion following the suspension of pairs is an excision isomorphism.
First enlarge the two ends of each pair to open collars, using the same stretching of the
interval on both sides. The collars and the open cylinder give an excisive cover. This
argument works for arbitrary pairs of skeleta, without choices of orientations of cells.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Set Topology unitInterval

universe u v w

namespace TopComb

namespace RelativeSuspension

/-- Reparametrize the interval from the identity to `t ↦ 2t − 1/2` clipped to `[0,1]`. -/
def stretch (s t : I) : I :=
  ⟨max 0 (min 1 ((t : ℝ) + s * (t - 1/2))), le_max_left ..,
    max_le zero_le_one (min_le_left ..)⟩

theorem continuous_stretch : Continuous fun p : I × I ↦ stretch p.1 p.2 := by
  unfold stretch
  fun_prop

theorem stretch_zero_left (t : I) : stretch 0 t = t := by
  apply Subtype.ext
  simp only [stretch, Set.Icc.coe_zero, zero_mul, add_zero, min_eq_right t.2.2, max_eq_right t.2.1]

theorem stretch_zero_right (s : I) : stretch s 0 = 0 := by
  apply Subtype.ext
  simp only [stretch, Set.Icc.coe_zero]
  exact max_eq_left (min_le_of_right_le (by linarith [s.2.1]))

theorem stretch_one_right (s : I) : stretch s 1 = 1 := by
  apply Subtype.ext
  simp only [stretch, Set.Icc.coe_one]
  rw [min_eq_left (by linarith [s.2.1]), max_eq_right zero_le_one]

/-- Open collars about both ends of the interval. -/
def collars : Set I := {t | (t : ℝ) < 1/4 ∨ 3/4 < (t : ℝ)}

theorem isOpen_collars : IsOpen collars :=
  (isOpen_lt continuous_subtype_val continuous_const).union
    (isOpen_lt continuous_const continuous_subtype_val)

theorem stretch_mem_collars (s : I) {t : I} (h : t ∈ collars) : stretch s t ∈ collars := by
  rcases h with h | h
  · exact Or.inl (max_lt (by norm_num) (min_lt_of_right_lt (by
      linarith [mul_nonpos_of_nonneg_of_nonpos s.2.1 (by linarith : (t : ℝ) - 1/2 ≤ 0)])))
  · exact Or.inr (lt_max_of_lt_right (lt_min (by norm_num) (by
      linarith [mul_nonneg s.2.1 (by linarith : 0 ≤ (t : ℝ) - 1/2)])))

theorem stretch_one_mem_ends {t : I} (h : t ∈ collars) : stretch 1 t = 0 ∨ stretch 1 t = 1 := by
  rcases h with h | h
  · refine Or.inl (Subtype.ext ?_)
    simp only [stretch, Set.Icc.coe_one, Set.Icc.coe_zero]
    exact max_eq_left (min_le_of_right_le (by linarith))
  · refine Or.inr (Subtype.ext ?_)
    simp only [stretch, Set.Icc.coe_one]
    rw [min_eq_left (by linarith), max_eq_right zero_le_one]

/-- A pair over the unit interval with the ends in the subspace and a lift of the stretching
homotopy preserving the subspace. -/
structure Stretching {Y : TopCat.{w}} (Q : Set Y) where
  time : C(Y, I)
  ends : ∀ y, time y = 0 ∨ time y = 1 → y ∈ Q
  move : C(I × Y, Y)
  start : ∀ y, move (0, y) = y
  proj : ∀ s y, time (move (s, y)) = stretch s (time y)
  mem : ∀ s y, y ∈ Q → move (s, y) ∈ Q

namespace Stretching

variable {Y Z : TopCat.{w}} {Q : Set Y} {S : Set Z} (a : Stretching Q) (b : Stretching S)

/-- Enlarge the subspace by the two collars. -/
def thickening : Set Y := Q ∪ a.time ⁻¹' collars

def enlarge : TopPair.ofSubset Q ⟶ TopPair.ofSubset a.thickening :=
  TopPair.ofSubsetMap (𝟙 Y) (fun _ h ↦ Or.inl h)

variable {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A] (R : A) (n : ℕ)

theorem isIso_enlarge : IsIso (TopPair.singularHomologyMap a.enlarge R n) := by
  let ρ : Y ⟶ Y := TopCat.ofHom ⟨fun y ↦ a.move (1, y), by fun_prop⟩
  let H : (TopCat.Hom.hom (𝟙 Y)).Homotopy ρ.hom :=
    { toFun := a.move
      continuous_toFun := a.move.continuous
      map_zero_left := a.start
      map_one_left := fun _ ↦ rfl }
  refine TopPair.isIso_singularHomologyMap_ofSubsetMap_id_of_homotopy
    (ρ := ρ) _ H a.mem ?_ ?_ R n
  · rintro s y (hy | hy)
    · exact Or.inl (a.mem s y hy)
    · right
      change a.time (a.move (s, y)) ∈ collars
      rw [a.proj]
      exact stretch_mem_collars s hy
  · rintro y (hy | hy)
    · exact a.mem 1 y hy
    · apply a.ends
      change a.time (a.move (1, y)) = 0 ∨ a.time (a.move (1, y)) = 1
      rw [a.proj]
      exact stretch_one_mem_ends hy

/-- An embedding of such pairs over the interval inducing a bijection off the ends is an
excision isomorphism, provided that the subspace of the source is the full preimage. -/
theorem isIso_of_cover (f : Y ⟶ Z) (hf : IsEmbedding f)
    (ht : ∀ y, b.time (f y) = a.time y) (hq : ∀ y, f y ∈ S ↔ y ∈ Q)
    (hcov : ∀ z, b.time z ≠ 0 → b.time z ≠ 1 → z ∈ range f) :
    IsIso (TopPair.singularHomologyMap
      (subsetMap f (fun y h ↦ (hq y).2 h)) R n) := by
  have ht' (y : Y) : f y ∈ b.thickening ↔ y ∈ a.thickening := by
    simp only [thickening, mem_union, mem_preimage, hq, ht]
  let F : TopPair.ofSubset Q ⟶ TopPair.ofSubset S :=
    subsetMap f (fun y h ↦ (hq y).2 h)
  let F' : TopPair.ofSubset a.thickening ⟶ TopPair.ofSubset b.thickening :=
    subsetMap f (fun y h ↦ (ht' y).2 h)
  have hF' : IsIso (TopPair.singularHomologyMap F' R n) := by
    refine TopPair.isIso_singularHomologyMap_of_open_cover R F' hf ?_
      (fun i : Bool ↦ bif i then b.time ⁻¹' collars else
        {z | b.time z ≠ 0 ∧ b.time z ≠ 1}) ?_ ?_ ?_ n
    · intro y hy
      rw [TopPair.range_ofSubset_map] at hy ⊢
      exact (ht' y).1 hy
    · intro i
      cases i
      · exact (isClosed_eq b.time.continuous (continuous_const (y := (0 : I)))).isOpen_compl.inter
          (isClosed_eq b.time.continuous (continuous_const (y := (1 : I)))).isOpen_compl
      · exact isOpen_collars.preimage b.time.continuous
    · refine eq_univ_of_forall fun z ↦ mem_iUnion.2 ?_
      by_cases h₀ : b.time z = 0
      · exact ⟨true, show b.time z ∈ collars from h₀.symm ▸ (by left; norm_num : (0 : I) ∈ collars)⟩
      by_cases h₁ : b.time z = 1
      · exact ⟨true, show b.time z ∈ collars from h₁.symm ▸ (by right; norm_num : (1 : I) ∈ collars)⟩
      exact ⟨false, h₀, h₁⟩
    · intro i
      cases i
      · exact Or.inr fun z hz ↦ hcov z hz.1 hz.2
      · left
        rw [TopPair.range_ofSubset_map]
        exact fun _ hz ↦ Or.inr hz
  have hsquare : F ≫ b.enlarge = a.enlarge ≫ F' := by
    apply TopPair.hom_ext_of_fst
    erw [TopPair.Hom.fst_comp, TopPair.Hom.fst_comp, enlarge, enlarge,
      TopPair.ofSubsetMap_fst, TopPair.ofSubsetMap_fst]
    rfl
  have := a.isIso_enlarge R n
  have := b.isIso_enlarge R n
  have : IsIso (TopPair.singularHomologyMap F R n ≫
      TopPair.singularHomologyMap b.enlarge R n) := by
    rw [← TopPair.singularHomologyMap_comp, hsquare, TopPair.singularHomologyMap_comp]
    infer_instance
  exact IsIso.of_isIso_comp_right _ (TopPair.singularHomologyMap b.enlarge R n)

end Stretching

/-- The stretching on a product pair acts only on the interval. -/
def productStretching {Y : TopCat.{w}} (Q : Set Y) :
    Stretching (Y := TopCat.of (I × Y)) (base Q) where
  time := ⟨Prod.fst, continuous_fst⟩
  ends p h := h.imp_right Or.inl
  move := ⟨fun q ↦ (stretch q.1 q.2.1, q.2.2),
    (continuous_stretch.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
      (continuous_snd.comp continuous_snd)⟩
  start p := Prod.ext (stretch_zero_left _) rfl
  proj _ _ := rfl
  mem s p hp := by
    rcases hp with h | h | h
    · exact Or.inl (by change stretch s p.1 = 0; rw [h, stretch_zero_right])
    · exact Or.inr (Or.inl (by change stretch s p.1 = 1; rw [h, stretch_one_right]))
    · exact Or.inr (Or.inr h)

end RelativeSuspension

namespace RelGCWComplex

open RelativeSuspension

variable {G X : Type u} [Group G] [TopologicalSpace G] [DiscreteTopology G] [TopologicalSpace X]
  [T2Space X] [MulAction G X] [ContinuousSMul G X] {C D : Set X}
  (K : RelGCWComplex.{u, u} G C D) (R : Type u) [CommRing R]

section Excision

/-- The cylinder skeleton consists of the two ends and the product with the preceding
skeleton. -/
theorem mem_cyl_skeleton_iff (n : ℕ) (p : GCyl X) :
    letI := K.cylinder.toRelCWComplex
    p ∈ (Topology.RelCWComplex.skeletonLT {q : GCyl X | q.2 ∈ C} ((n + 1 : ℕ) : ℕ∞) : Set _) ↔
      ((p.1 = 0 ∨ p.1 = 1) ∧ p.2 ∈ C) ∨ p.2 ∈ K.skeletonLT n := by
  let := K.cylinder.toRelCWComplex
  rw [K.cylinder.mem_skeletonLT_toRelCWComplex]
  constructor
  · rintro ((h | h) | h)
    exacts [Or.inl h, Or.inr (K.base_subset_skeletonLT _ h), Or.inr h]
  · exact fun h ↦ h.imp_left Or.inl

theorem stretch_mem_cyl_skeleton (n : ℕ) (s : I) (p : GCyl X) :
    letI := K.cylinder.toRelCWComplex
    let E := (Topology.RelCWComplex.skeletonLT {q : GCyl X | q.2 ∈ C}
      ((n + 1 : ℕ) : ℕ∞) : Set _)
    p ∈ E → GCyl.homeomorphProd.symm (stretch s p.1, p.2) ∈ E := by
  let := K.cylinder.toRelCWComplex
  dsimp only
  rw [K.mem_cyl_skeleton_iff n, K.mem_cyl_skeleton_iff n]
  rintro (⟨h | h, hp⟩ | h)
  · exact Or.inl ⟨Or.inl (by change stretch s p.1 = 0; rw [h, stretch_zero_right]), hp⟩
  · exact Or.inl ⟨Or.inr (by change stretch s p.1 = 1; rw [h, stretch_one_right]), hp⟩
  · exact Or.inr h

/-- Stretching in the interval direction preserves both cylinder skeleta. -/
def cylinderStretching (n : ℕ) : Stretching (K.cylinder.skelQ (n + 1)) := by
  let := K.cylinder.toRelCWComplex
  refine
    { time := ⟨fun p ↦ p.1.1, by fun_prop⟩
      ends := fun p h ↦ (K.mem_cyl_skeleton_iff n _).2 (Or.inl ⟨h, ?_⟩)
      move := ⟨fun p ↦ ⟨GCyl.homeomorphProd.symm (stretch p.1 p.2.1.1, p.2.1.2),
        K.stretch_mem_cyl_skeleton (n + 1) p.1 _ p.2.2⟩, ?_⟩
      start := fun p ↦ Subtype.ext (Prod.ext (stretch_zero_left _) rfl)
      proj := fun _ _ ↦ rfl
      mem := fun s p hp ↦ K.stretch_mem_cyl_skeleton n s _ hp }
  · exact K.cylinder.skeletonLT_subset _ ((K.cylinder.mem_skeletonLT_toRelCWComplex).1 p.2)
  · refine Continuous.subtype_mk (GCyl.homeomorphProd.symm.continuous.comp
      ((continuous_stretch.comp (continuous_fst.prodMk ?_)).prodMk ?_)) _
    · fun_prop
    · fun_prop

/-- The inclusion after suspension induces an isomorphism on relative homology in every degree. -/
theorem isIso_suspPairMap (n p : ℕ) :
    letI := K.toRelCWComplex
    letI := K.cylinder.toRelCWComplex
    IsIso (TopPair.singularHomologyMap (K.suspPairMap n) (ModuleCat.of R R) p) := by
  let := K.toRelCWComplex
  let := K.cylinder.toRelCWComplex
  let Y := (TauCeti.skeletonPair C n).fst
  let Z := (TauCeti.skeletonPair {q : GCyl X | q.2 ∈ C} (n + 1)).fst
  let f : TopCat.of (I × Y) ⟶ Z := TopPair.Hom.fst (K.suspPairMap n)
  have hf : IsEmbedding f := by
    exact (IsEmbedding.id.prodMap IsEmbedding.subtypeVal).codRestrict _ _
  have hq (y : I × Y) : f y ∈ K.cylinder.skelQ (n + 1) ↔ y ∈ base (K.skelQ n) := by
    erw [skelQ, mem_preimage, K.mem_cyl_skeleton_iff n]
    change (((y.1 = 0 ∨ y.1 = 1) ∧ y.2.1 ∈ C) ∨ y.2.1 ∈ K.skeletonLT n) ↔
      y.1 = 0 ∨ y.1 = 1 ∨ y.2 ∈ K.skelQ n
    have hy : y.2.1 ∈ C := K.skeletonLT_subset _ ((K.mem_skeletonLT_toRelCWComplex).1 y.2.2)
    erw [skelQ, mem_preimage, K.mem_skeletonLT_toRelCWComplex, and_iff_left hy, or_assoc]
  have hcov : ∀ z : Z, (K.cylinderStretching n).time z ≠ 0 →
      (K.cylinderStretching n).time z ≠ 1 → z ∈ range f := by
    intro z h₀ h₁
    rcases (K.mem_cyl_skeleton_iff (n + 1) _).1 z.2 with ⟨h | h, -⟩ | h
    · exact (h₀ h).elim
    · exact (h₁ h).elim
    · exact ⟨(z.1.1, ⟨z.1.2, (K.mem_skeletonLT_toRelCWComplex).2 h⟩), rfl⟩
  have h := (productStretching (K.skelQ n)).isIso_of_cover (K.cylinderStretching n)
    (ModuleCat.of R R) p f hf (fun _ ↦ rfl) hq hcov
  have he : K.suspPairMap n =
      subsetMap f (fun y hy ↦ (hq y).2 hy) ≫ (K.cylinder.skelIso (n + 1)).hom := by
    apply TopPair.hom_ext_of_fst
    erw [TopPair.Hom.fst_comp, skelIso, TopPair.ofSubsetPreimageValIso_hom_fst]
    rfl
  rw [he, TopPair.singularHomologyMap_comp, ← TopPair.singularHomologyMapIso_hom]
  infer_instance

/-- The suspension on cellular chains is an isomorphism of modules. -/
theorem isIso_cellularSuspension (n : ℕ) :
    letI := K.toRelCWComplex
    letI := K.cylinder.toRelCWComplex
    IsIso (K.cellularSuspension R n) := by
  let := K.toRelCWComplex
  let := K.cylinder.toRelCWComplex
  have := K.isIso_suspPairMap R n (n + 1)
  rw [cellularSuspension, ← TopPair.singularHomologyMapIso_inv]
  infer_instance

end Excision

section Equivariance

variable (g : G) (n : ℕ)

/-- Translation preserves the lower skeleton in the skeletal pair. -/
theorem mapsTo_skelQ_smul :
    letI := K.toRelCWComplex
    MapsTo (TauCeti.skeletonMap C C (K.isCellular_smulHom g) (n + 1)) (K.skelQ n) (K.skelQ n) := by
  let := K.toRelCWComplex
  intro x hx
  change (TauCeti.skeletonMap C C (K.isCellular_smulHom g) (n + 1)).hom.toFun x ∈ K.skelQ n
  rw [TauCeti.skeletonMap_apply]
  exact (K.mem_skeletonLT_toRelCWComplex).2 (K.smul_mem_skeletonLT g
    ((K.mem_skeletonLT_toRelCWComplex).1 hx))

theorem smul_skelIso :
    letI := K.toRelCWComplex
    TauCeti.skeletonPairMap C C (K.isCellular_smulHom g) n ≫ (K.skelIso n).inv =
      (K.skelIso n).inv ≫ subsetMap _ (K.mapsTo_skelQ_smul g n) := by
  let := K.toRelCWComplex
  apply TopPair.hom_ext_of_fst
  erw [TopPair.Hom.fst_comp, TopPair.Hom.fst_comp, skelIso,
    TopPair.ofSubsetPreimageValIso_inv_fst, TauCeti.skeletonPairMap_fst]
  rfl

theorem smul_suspPairMap :
    letI := K.toRelCWComplex
    letI := K.cylinder.toRelCWComplex
    pairMap _ (K.mapsTo_skelQ_smul g n) ≫ K.suspPairMap n =
      K.suspPairMap n ≫ TauCeti.skeletonPairMap {p : GCyl X | p.2 ∈ C}
        {p : GCyl X | p.2 ∈ C} (K.cylinder.isCellular_smulHom g) (n + 1) := by
  let := K.toRelCWComplex
  let := K.cylinder.toRelCWComplex
  apply TopPair.hom_ext_of_fst
  erw [TopPair.Hom.fst_comp, TopPair.Hom.fst_comp, TauCeti.skeletonPairMap_fst]
  ext p : 1
  change TopPair.Hom.fst (K.suspPairMap n)
    (p.1, (TauCeti.skeletonMap C C (K.isCellular_smulHom g) (n + 1)).hom.toFun p.2) =
    (TauCeti.skeletonMap _ _ (K.cylinder.isCellular_smulHom g) (n + 1 + 1)).hom.toFun
      (TopPair.Hom.fst (K.suspPairMap n) p)
  erw [TauCeti.skeletonMap_apply, TauCeti.skeletonMap_apply]
  rfl

private theorem comp_three_equivariant {A : Type*} [Category A] {X₁ X₂ X₃ X₄ : A}
    (a : X₁ ⟶ X₂) (b : X₂ ⟶ X₃) (c : X₃ ⟶ X₄)
    {g₁ : X₁ ⟶ X₁} (g₂ : X₂ ⟶ X₂) (g₃ : X₃ ⟶ X₃) {g₄ : X₄ ⟶ X₄}
    (ha : g₁ ≫ a = a ≫ g₂) (hb : g₂ ≫ b = b ≫ g₃) (hc : g₃ ≫ c = c ≫ g₄) :
    g₁ ≫ a ≫ b ≫ c = (a ≫ b ≫ c) ≫ g₄ := by
  rw [reassoc_of% ha, reassoc_of% hb, hc, Category.assoc, Category.assoc]

private theorem homologyMap_square {Y Z : TopPair.{u}} (f : Y ⟶ Z) (a : Y ⟶ Y) (b : Z ⟶ Z)
    (p : ℕ) (h : a ≫ f = f ≫ b) :
    TopPair.singularHomologyMap a (ModuleCat.of R R) p ≫
        TopPair.singularHomologyMap f (ModuleCat.of R R) p =
      TopPair.singularHomologyMap f (ModuleCat.of R R) p ≫
        TopPair.singularHomologyMap b (ModuleCat.of R R) p := by
  rw [← TopPair.singularHomologyMap_comp, ← TopPair.singularHomologyMap_comp, h]

/-- Translation acts through the second factor, so it commutes with suspension. -/
theorem cellularSuspension_equivariant :
    letI := K.toRelCWComplex
    letI := K.cylinder.toRelCWComplex
    TauCeti.cellularChainGroupMap C C (K.isCellular_smulHom g) (ModuleCat.of R R) n ≫
        K.cellularSuspension R n =
      K.cellularSuspension R n ≫ TauCeti.cellularChainGroupMap {p : GCyl X | p.2 ∈ C}
        {p : GCyl X | p.2 ∈ C} (K.cylinder.isCellular_smulHom g) (ModuleCat.of R R) (n + 1) := by
  let := K.toRelCWComplex
  let := K.cylinder.toRelCWComplex
  rw [TauCeti.cellularChainGroupMap_def, TauCeti.cellularChainGroupMap_def, cellularSuspension]
  exact comp_three_equivariant _ _ _ _ _
    (homologyMap_square R _ _ _ n (K.smul_skelIso g n))
    (suspension_naturality (ModuleCat.of R R) _ (K.mapsTo_skelQ_smul g n) n)
    (homologyMap_square R _ _ _ (n + 1) (K.smul_suspPairMap g n))

/-- The equivariant isomorphism on cellular chain groups given by the product with the
canonical class `z` and inclusion. -/
def cellularSuspensionIso :
    (K.cellularChains R).X n ≅ (K.cylinder.cellularChains R).X (n + 1) := by
  let := K.toRelCWComplex
  let := K.cylinder.toRelCWComplex
  have := K.isIso_cellularSuspension R n
  exact Rep.mkIso (Representation.Equiv.mk
    (LinearEquiv.ofBijective (K.cellularSuspension R n).hom
      (ConcreteCategory.bijective_of_isIso (K.cellularSuspension R n)))
    (fun g ↦ congrArg ModuleCat.Hom.hom (K.cellularSuspension_equivariant R g n)))

theorem cellularSuspensionIso_hom :
    letI := K.toRelCWComplex
    letI := K.cylinder.toRelCWComplex
    (K.cellularSuspensionIso R n).hom.hom.toLinearMap = (K.cellularSuspension R n).hom := rfl

theorem cellularSuspensionIso_d :
    (K.cellularSuspensionIso R (n + 1)).hom ≫ (K.cylinder.cellularChains R).d (n + 2) (n + 1) =
      -((K.cellularChains R).d (n + 1) n ≫ (K.cellularSuspensionIso R n).hom) := by
  let := K.toRelCWComplex
  let := K.cylinder.toRelCWComplex
  refine Rep.hom_ext (Representation.IntertwiningMap.toLinearMap_injective _ _ ?_)
  dsimp only
  change _ = -((K.cellularChains R).d (n + 1) n ≫ (K.cellularSuspensionIso R n).hom).hom.toLinearMap
  rw [Rep.hom_comp_toLinearMap, Rep.hom_comp_toLinearMap, cellularSuspensionIso_hom,
    cellularSuspensionIso_hom, cellularChains_d_hom, cellularChains_d_hom]
  exact congrArg ModuleCat.Hom.hom (K.cellularSuspension_d R n)

end Equivariance

end RelGCWComplex

namespace CochainSuspension

variable {A : Type u} [Category.{v} A] [Abelian A] {P Q : CochainComplex A ℕ}
    (e : ∀ n, P.X n ≅ Q.X (n + 1))
    (h : ∀ n, (e n).hom ≫ Q.d (n + 1) (n + 2) = P.d n (n + 1) ≫ (e (n + 1)).hom)
    (h₀ : IsZero (Q.X 0))

/-- At the beginning of a suspended cochain complex the term in degree zero vanishes.
The initial comparison of the short complexes therefore has an epimorphism on the left. -/
def isoZero : P.homology 0 ≅ Q.homology 1 := by
  let φ : P.sc' 0 0 1 ⟶ Q.sc' 0 1 2 :=
    ShortComplex.homMk 0 (e 0).hom (e 1).hom (by
      change (0 : P.X 0 ⟶ Q.X 0) ≫ Q.d 0 1 = P.d 0 0 ≫ (e 0).hom
      rw [zero_comp, P.shape _ _ (by simp), zero_comp]) (h 0)
  have hφ : IsIso (ShortComplex.homologyMap φ) :=
    ShortComplex.isIso_homologyMap_of_epi_of_isIso_of_mono' φ
      (h₀.epi _) (e 0).isIso_hom (inferInstanceAs (Mono (e 1).hom))
  exact P.homologyIsoSc' 0 0 1 (by simp) (ComplexShape.next_eq' _ rfl) ≪≫
    asIso (ShortComplex.homologyMap φ) ≪≫
    (Q.homologyIsoSc' 0 1 2 (ComplexShape.prev_eq' _ rfl) (ComplexShape.next_eq' _ rfl)).symm

/-- Shift cohomology by one using the comparison of three consecutive cochain groups. -/
def iso (n : ℕ) : P.homology n ≅ Q.homology (n + 1) := by
  cases n with
  | zero => exact isoZero e h h₀
  | succ n =>
    let φ : P.sc' n (n + 1) (n + 2) ≅ Q.sc' (n + 1) (n + 2) (n + 3) :=
      ShortComplex.isoMk (e n) (e (n + 1)) (e (n + 2)) (h n) (h (n + 1))
    exact P.homologyIsoSc' n (n + 1) (n + 2) (ComplexShape.prev_eq' _ rfl)
      (ComplexShape.next_eq' _ rfl) ≪≫ ShortComplex.homologyMapIso φ ≪≫
      (Q.homologyIsoSc' (n + 1) (n + 2) (n + 3) (ComplexShape.prev_eq' _ rfl)
        (ComplexShape.next_eq' _ rfl)).symm

end CochainSuspension

namespace RelGCWComplex

variable {G X : Type u} [Group G] [TopologicalSpace G] [DiscreteTopology G] [TopologicalSpace X]
  [T2Space X] [MulAction G X] [ContinuousSMul G X] {C D : Set X}
  (K : RelGCWComplex.{u, u} G C D) (R : Type u) [CommRing R]

/-- The signed product `(-1)ⁿ i_* σ_z` acting on cellular chains. -/
def signedCellularSuspensionIso (n : ℕ) :
    (K.cellularChains R).X n ≅ (K.cylinder.cellularChains R).X (n + 1) :=
  if n % 2 = 0 then K.cellularSuspensionIso R n else -(K.cellularSuspensionIso R n)

/-- The sign makes suspension commute with the differentials. -/
theorem signedCellularSuspensionIso_d (n : ℕ) :
    (K.signedCellularSuspensionIso R (n + 1)).hom ≫
        (K.cylinder.cellularChains R).d (n + 2) (n + 1) =
      (K.cellularChains R).d (n + 1) n ≫ (K.signedCellularSuspensionIso R n).hom := by
  unfold signedCellularSuspensionIso
  by_cases h : n % 2 = 0
  · rw [ite_eq_right (by omega), ite_eq_left h, Preadditive.neg_iso_hom, Preadditive.neg_comp,
      K.cellularSuspensionIso_d, neg_neg]
  · rw [ite_eq_left (by omega), ite_eq_right h, Preadditive.neg_iso_hom, Preadditive.comp_neg,
      K.cellularSuspensionIso_d]

variable (M : Rep R G)

/-- On equivariant cochains, precompose with the inverse of signed cellular suspension. -/
def cellularCochainsSuspensionIso (n : ℕ) :
    (K.cellularCochains R M).X n ≅ (K.cylinder.cellularCochains R M).X (n + 1) :=
  (Linear.homCongr R (K.signedCellularSuspensionIso R n) (Iso.refl M)).toModuleIso

theorem cellularCochainsSuspensionIso_apply (n : ℕ) (f : (K.cellularChains R).X n ⟶ M) :
    (K.cellularCochainsSuspensionIso R M n).hom f =
      (K.signedCellularSuspensionIso R n).inv ≫ f := by
  change ((K.signedCellularSuspensionIso R n).inv ≫ f) ≫ 𝟙 M = _
  rw [Category.comp_id]

theorem cellularCochainsSuspensionIso_d (n : ℕ) :
    (K.cellularCochainsSuspensionIso R M n).hom ≫
        (K.cylinder.cellularCochains R M).d (n + 1) (n + 2) =
      (K.cellularCochains R M).d n (n + 1) ≫
        (K.cellularCochainsSuspensionIso R M (n + 1)).hom := by
  ext f
  change (K.cellularChains R).X n ⟶ M at f
  change (K.cylinder.cellularChains R).d (n + 2) (n + 1) ≫
      (K.cellularCochainsSuspensionIso R M n).hom f =
    (K.cellularCochainsSuspensionIso R M (n + 1)).hom ((K.cellularChains R).d (n + 1) n ≫ f)
  rw [cellularCochainsSuspensionIso_apply, cellularCochainsSuspensionIso_apply,
    Iso.eq_inv_comp, ← Category.assoc, K.signedCellularSuspensionIso_d,
    Category.assoc, Iso.hom_inv_id_assoc]

omit [DiscreteTopology G] [T2Space X] in
/-- There are no relative cells in dimension zero in the cylinder. -/
theorem isEmpty_cylinder_cell_zero : IsEmpty (K.cylinder.cell 0) := by
  refine ⟨fun j ↦ ?_⟩
  let c := K.cylinder.cells 0
  have hm := c.charMap_mem j (CubeDisk.center 0)
  change c.charMap j (CubeDisk.center 0) ∈ K.cylSkeletonLT 1 at hm
  rw [K.cylSkeletonLT_one] at hm
  exact c.charMap_notMem_base j (CubeDisk.center 0) (by simp) hm

/-- Degree-zero equivariant cochains of the relative cylinder vanish. -/
theorem isZero_cylinder_cellularCochains_zero :
    IsZero ((K.cylinder.cellularCochains R M).X 0) := by
  have := K.isEmpty_cylinder_cell_zero
  rw [IsZero.iff_id_eq_zero]
  ext f
  exact (K.cylinder.isZero_cellularChains_X_of_isEmpty R 0).eq_of_src f 0

/-- **tom Dieck II(3.9).** Cellular suspension induces
`𝔥ⁿ_G(X,A;M) ≅ 𝔥ⁿ⁺¹_G(X*,A*;M)` for discrete `G`, in every degree and with coefficients
in any representation `M` over a commutative ring. -/
def cellularCohomologySuspensionIso (n : ℕ) :
    K.cellularCohomology R M n ≅ K.cylinder.cellularCohomology R M (n + 1) :=
  CochainSuspension.iso (K.cellularCochainsSuspensionIso R M)
    (K.cellularCochainsSuspensionIso_d R M) (K.isZero_cylinder_cellularCochains_zero R M) n

end RelGCWComplex

end TopComb
