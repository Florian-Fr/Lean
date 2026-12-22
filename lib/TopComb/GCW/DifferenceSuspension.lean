module

public import TopComb.GCW.DifferenceHomotopy

/-!
# Computing the difference cochain by suspension

The chain difference after extending the homotopy is the negative of the obstruction
on the cylinder pulled back by cellular suspension. The minus sign belongs to the choice
`∂z = [1] - [0]` and the convention `δd = c(a) - c(b)`. First work only on the boundary
of the product pair so neither endpoint map needs to extend beyond the n-skeleton.
-/

@[expose] public section

noncomputable section

open CategoryTheory Set Topology unitInterval

universe u

namespace TopComb.RelGCWComplex

open RelativeSuspension PairDifference

variable (R : Type u) [CommRing R]

/-- Compare a map of the boundary with a map extending its restriction to the bottom
and sides. The relative difference at the top computes the signed suspended obstruction. -/
theorem suspension_boundary_difference {T : TopCat.{u}} (Q : Set T)
    {Y : Type u} [TopologicalSpace Y] (F : (pair Q).fst ⟶ TopCat.of Y)
    (H : (pair Q).snd ⟶ TopCat.of Y)
    (he : (TauCeti.TopTriple.innerPair.obj (triple Q)).map ≫ (pair Q).map ≫ F =
      (TauCeti.TopTriple.innerPair.obj (triple Q)).map ≫ H) (n : ℕ) :
    TopPair.singularHomologyMap (topInner Q) (ModuleCat.of R R) n ≫
        HomologicalComplex.homologyMap
          (chains R _ ((pair Q).map ≫ F) H he) n =
      -(suspension Q (ModuleCat.of R R) n ≫
        (pair Q).singularHomologyδ (ModuleCat.of R R) (n + 1) n rfl ≫
        SSet.homologyMap (TopCat.toSSet.map H) (ModuleCat.of R R) n) := by
  have e := suspension_triple_δ Q (ModuleCat.of R R) n
  rw [TauCeti.TopTriple.singularHomologyδ_eq_comp_singularHomologyπ (triple Q) (ModuleCat.of R R) (n + 1) n] at e
  have hz : (pair Q).singularHomologyδ (ModuleCat.of R R) (n + 1) n rfl ≫
      SSet.homologyMap (TopCat.toSSet.map (pair Q).map) (ModuleCat.of R R) n = 0 :=
    TopPair.singularHomologyδ_comp _ _ _ _
  have he' := π_homology R (P := TauCeti.TopTriple.innerPair.obj (triple Q))
    ((pair Q).map ≫ F) H he n
  erw [← e, Category.assoc, Category.assoc, he', Preadditive.comp_sub,
    Functor.map_comp, SSet.homologyMap_comp, ← Category.assoc, hz, Limits.zero_comp,
    zero_sub, Preadditive.comp_neg]
  rfl

namespace SkeletonGMap.BelowHomotopy

variable {G X : Type u} [Group G] [TopologicalSpace G] [DiscreteTopology G] [TopologicalSpace X]
  [T2Space X] [MulAction G X] [ContinuousSMul G X] {C D : Set X}
  {K : RelGCWComplex.{u, u} G C D} {Y : Type u} [TopologicalSpace Y]
  [MulAction G Y] [ContinuousSMul G Y] {n : ℕ} {a b : SkeletonGMap K (Y := Y) n}

/-- The boundary map has the two given ends and the prescribed homotopy down the sides. -/
def IsBoundary (k : a.BelowHomotopy b) :
    letI := K.toRelCWComplex
    ((pair (K.skelQ n)).snd ⟶ TopCat.of Y) → Prop :=
  letI := K.toRelCWComplex
  fun H ↦ botBase (K.skelQ n) ≫ H = a.top ∧ topBase (K.skelQ n) ≫ H = b.top ∧
    ∀ (t : I) (x : K.skelQ n),
      H ⟨(t, x.1), Or.inr (Or.inr x.2)⟩ =
        k.homotopy (t, ⟨x.1.1, (K.mem_skeletonLT_toRelCWComplex).1 x.2⟩)

omit [ContinuousSMul G Y] in
/-- The two endpoints and lower homotopy always glue, including when the endpoint
maps are defined only on the n-skeleton. -/
theorem exists_boundary (k : a.BelowHomotopy b) :
    letI := K.toRelCWComplex
    ∃ H : (pair (K.skelQ n)).snd ⟶ TopCat.of Y, k.IsBoundary H := by
  classical
  let := K.toRelCWComplex
  let Q := K.skelQ n
  let S := (pair Q).snd
  let H : S → Y := fun z ↦ if h : z.1.2 ∈ Q then
    k.homotopy (z.1.1, ⟨z.1.2.1, (K.mem_skeletonLT_toRelCWComplex).1 h⟩)
    else if z.1.1 = 0 then a.top z.1.2 else b.top z.1.2
  have hl : ∀ (z : S) (h : z.1.2 ∈ Q),
      H z = k.homotopy (z.1.1, ⟨z.1.2.1, (K.mem_skeletonLT_toRelCWComplex).1 h⟩) :=
    fun z h ↦ dite_eq_left h
  have h₀ : ∀ z : S, z.1.1 = 0 → H z = a.top z.1.2 := by
    intro z e
    by_cases h : z.1.2 ∈ Q
    · rw [hl z h, e]
      exact k.homotopy.map_zero_left _
    · simp only [H, h, ↓reduceDIte, e, ↓reduceIte]
  have h₁ : ∀ z : S, z.1.1 = 1 → H z = b.top z.1.2 := by
    intro z e
    by_cases h : z.1.2 ∈ Q
    · rw [hl z h, e]
      exact k.homotopy.map_one_left _
    · simp only [H, h, ↓reduceDIte, e, one_ne_zero, ↓reduceIte]
  have ct : Continuous (fun z : S ↦ z.1.1) := continuous_fst.comp continuous_subtype_val
  have cx : Continuous (fun z : S ↦ z.1.2) := continuous_snd.comp continuous_subtype_val
  have hside : ContinuousOn H {z : S | z.1.2 ∈ Q} := by
    apply continuousOn_iff_continuous_domRestrict.2
    exact (k.homotopy.continuous.comp
      (f := fun z : ↥{z : S | z.1.2 ∈ Q} ↦
        (z.1.1.1, (⟨z.1.1.2.1, (K.mem_skeletonLT_toRelCWComplex).1 z.2⟩ : K.skeletonLT n)))
      ((ct.comp continuous_subtype_val).prodMk
        ((continuous_subtype_val.comp (cx.comp continuous_subtype_val)).subtype_mk _))).congr
        fun z ↦ (hl _ z.2).symm
  have cl (t : I) : IsClosed {z : S | z.1.1 = t} := isClosed_singleton.preimage ct
  have cq : IsClosed {z : S | z.1.2 ∈ Q} := by
    have eq : {z : S | z.1.2 ∈ Q} = {z : S | z.1.2.1 ∈ K.skeletonLT n} :=
      Set.ext fun z ↦ K.mem_skeletonLT_toRelCWComplex
    rw [eq]
    exact (K.isClosed_skeletonLT n).preimage (continuous_subtype_val.comp cx)
  have hbot : ContinuousOn H {z : S | z.1.1 = 0} :=
    (a.top.hom.continuous.comp cx).continuousOn.congr h₀
  have htop : ContinuousOn H {z : S | z.1.1 = 1} :=
    (b.top.hom.continuous.comp cx).continuousOn.congr h₁
  have hc : Continuous H := continuousOn_univ.1
    ((hbot.union_of_isClosed (htop.union_of_isClosed hside (cl 1) cq)
      (cl 0) ((cl 1).union cq)).mono fun z _ ↦ z.2)
  exact ⟨TopCat.ofHom ⟨H, hc⟩, by ext x; exact h₀ _ rfl, by ext x; exact h₁ _ rfl,
    fun _ x ↦ hl _ x.2⟩

/-- The signed suspension formula on the product of skeletal pairs. -/
theorem difference_suspension (k : a.BelowHomotopy b) :
    letI := K.toRelCWComplex
    ∀ (H : (pair (K.skelQ n)).snd ⟶ TopCat.of Y), k.IsBoundary H →
    (k.difference R).hom.toLinearMap =
      (-(TopPair.singularHomologyMap (K.skelIso n).inv (ModuleCat.of R R) n ≫
        suspension (K.skelQ n) (ModuleCat.of R R) n ≫
        (pair (K.skelQ n)).singularHomologyδ (ModuleCat.of R R) (n + 1) n rfl ≫
        SSet.homologyMap (TopCat.toSSet.map H) (ModuleCat.of R R) n)).hom := by
  let := K.toRelCWComplex
  intro H hH
  obtain ⟨h₀, h₁, hl⟩ := hH
  obtain ⟨f, hfb, F, hF, -⟩ := k.exists_lift (c := a) (fun _ _ ↦ rfl)
  let Q := K.skelQ n
  let L : (pair Q).fst ⟶ TopCat.of Y :=
    TopCat.ofHom ⟨fun p ↦ F (p.1, ⟨p.2.1, (K.mem_skeletonLT_toRelCWComplex).1 p.2.2⟩),
      F.continuous.comp (by fun_prop)⟩
  have he : (TauCeti.TopTriple.innerPair.obj (triple Q)).map ≫ (pair Q).map ≫ L =
      (TauCeti.TopTriple.innerPair.obj (triple Q)).map ≫ H := by
    ext z
    rcases z with ⟨⟨t, x⟩, ht | hx⟩
    · change t = 0 at ht
      subst t
      exact (F.map_zero_left _).trans (ConcreteCategory.congr_hom h₀ x).symm
    · exact (hF t ⟨x.1, (K.mem_skeletonLT_toRelCWComplex).1 hx⟩).trans (hl t ⟨x, hx⟩).symm
  have et : TopPair.Hom.fst ((K.skelIso n).inv ≫ topInner Q) = topBase Q := by
    erw [TopPair.Hom.fst_comp, skelIso, TopPair.ofSubsetPreimageValIso_inv_fst, Category.id_comp]
    rfl
  have ep := precomp_homology R ((K.skelIso n).inv ≫ topInner Q) ((pair Q).map ≫ L) H he
    f.top b.top (map_comp_top_eq hfb) (by rw [et]; ext x; exact F.map_one_left _)
    (by rw [et]; exact h₁) n
  rw [TopPair.singularHomologyMap_comp, Category.assoc,
    suspension_boundary_difference, Preadditive.comp_neg] at ep
  rw [k.difference_eq R hfb F hF, differenceCochain_hom]
  exact congrArg ModuleCat.Hom.hom ep.symm

/-- For endpoint maps defined on the whole space, this is the negative pullback
of the cylinder obstruction along the equivariant cellular suspension isomorphism. -/
theorem difference_cylinder (k : a.BelowHomotopy b)
    (h : SkeletonGMap K.cylinder (Y := Y) n)
    (he : letI := K.toRelCWComplex
          letI := K.cylinder.toRelCWComplex
          k.IsBoundary (TopPair.Hom.snd (K.suspPairMap n) ≫ h.top)) :
    k.difference R =
      -((K.cellularSuspensionIso R n).hom ≫ K.cylinder.obstructionCochain R h) := by
  let := K.toRelCWComplex
  let := K.cylinder.toRelCWComplex
  refine Rep.hom_ext (Representation.IntertwiningMap.toLinearMap_injective _ _ ?_)
  have e := k.difference_suspension R _ he
  have hn := TopPair.singularHomologyδ_naturality (f := K.suspPairMap n)
    (R := ModuleCat.of R R) (n := n + 1) (m := n)
  erw [Functor.map_comp, SSet.homologyMap_comp, ← Category.assoc _ _
    (SSet.homologyMap (TopCat.toSSet.map h.top) (ModuleCat.of R R) n), hn,
    Category.assoc] at e
  exact e

end SkeletonGMap.BelowHomotopy

section Extension

variable {G X : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G] [TopologicalSpace X]
  [T2Space X] [MulAction G X] [ContinuousSMul G X] {C D : Set X}
  {K : RelGCWComplex.{0, 0} G C D} {Y : Type} [TopologicalSpace Y] [MulAction G Y]
  [ContinuousSMul G Y] {m : ℕ} {a b : SkeletonGMap K (Y := Y) (m + 2)}

/-- When both ends are defined on the whole complex, vanishing of the difference
cochain characterizes extension of the cylinder map over the next skeleton.
Freeness is required only on the cells being crossed. -/
theorem SkeletonGMap.BelowHomotopy.difference_eq_zero_iff_cylinder_extension {y₀ : Y}
    (hY : ∀ i < m + 2, Subsingleton (HomotopyGroup (Fin i) Y y₀))
    (hfree : ∀ j, K.cylinder.isotropy (m + 3) j = ⊥)
    (k : a.BelowHomotopy b) (h : SkeletonGMap K.cylinder (Y := Y) (m + 2))
    (he : letI := K.toRelCWComplex
          letI := K.cylinder.toRelCWComplex
          k.IsBoundary (TopPair.Hom.snd (K.suspPairMap (m + 2)) ≫ h.top)) :
    k.difference ℤ = 0 ↔
      ∃ h' : SkeletonGMap K.cylinder (Y := Y) (m + 3),
        ∀ x : K.cylinder.skeletonLT (m + 3),
          h'.toFun ⟨x.1, K.cylinder.skeletonLT_subset_succ (m + 3) x.2⟩ = h.toFun x := by
  rw [← K.cylinder.obstructionCochain_eq_zero_iff_exists_extend hY hfree h,
    k.difference_cylinder ℤ h he, neg_eq_zero]
  exact ⟨fun e ↦ (cancel_epi (K.cellularSuspensionIso ℤ (m + 2)).hom).1
    (e.trans Limits.comp_zero.symm), fun e ↦ by rw [e, Limits.comp_zero]⟩

end Extension

end TopComb.RelGCWComplex
