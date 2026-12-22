module

public import TopComb.GCW.RealizationCylinder

/-!
# Classification by the relative homotopy obstruction

Fix an equivariant map on the n-skeleton and keep its values on the base. For an
n-dimensional relative complex with free relative cells and an (n−1)-connected target,
n at least two, taking the difference against the fixed map gives a bijection from
equivariant homotopy classes relative to the base to equivariant cellular cohomology
in degree n. Here the coefficients are integral homology of the target.
-/

@[expose] public section

noncomputable section

open CategoryTheory Set Topology unitInterval

namespace TopComb.RelGCWComplex.SkeletonGMap

variable {G X : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G] [TopologicalSpace X]
  [T2Space X] [MulAction G X] [ContinuousSMul G X] {C D : Set X}
  {K : RelGCWComplex.{0, 0} G C D} {Y : Type} [TopologicalSpace Y]
  [MulAction G Y] [ContinuousSMul G Y]

section Relative

variable {n : ℕ} {a b c : SkeletonGMap K (Y := Y) n}

/-- Equivariant homotopy relative to the base. -/
def HomotopicRel (a b : SkeletonGMap K (Y := Y) n) : Prop :=
  ∃ F : a.toFun.Homotopy b.toFun, a.IsEquivariant b F ∧
    ∀ (t : I) (x : D), F (t, ⟨x.1, K.base_subset_skeletonLT _ x.2⟩) = a.baseMap x

omit [DiscreteTopology G] [T2Space X] [ContinuousSMul G Y] [ContinuousSMul G X] in
theorem HomotopicRel.refl (a : SkeletonGMap K (Y := Y) n) : a.HomotopicRel a :=
  ⟨.refl _, fun γ _ x ↦ a.map_smul γ x, fun _ _ ↦ rfl⟩

omit [DiscreteTopology G] [T2Space X] [ContinuousSMul G Y] [ContinuousSMul G X] in
theorem HomotopicRel.baseMap_eq (h : a.HomotopicRel b) : a.baseMap = b.baseMap := by
  obtain ⟨F, -, hF⟩ := h
  exact ContinuousMap.ext fun x ↦ (hF 1 x).symm.trans (F.map_one_left _)

omit [DiscreteTopology G] [T2Space X] [ContinuousSMul G Y] [ContinuousSMul G X] in
theorem HomotopicRel.symm (h : a.HomotopicRel b) : b.HomotopicRel a := by
  have e := h.baseMap_eq
  obtain ⟨F, hF, hf⟩ := h
  exact ⟨F.symm, fun γ t x ↦ hF γ (unitInterval.symm t) x, fun t x ↦
    (hf (unitInterval.symm t) x).trans (DFunLike.congr_fun e x)⟩

omit [DiscreteTopology G] [T2Space X] [ContinuousSMul G Y] [ContinuousSMul G X] in
theorem HomotopicRel.trans (h : a.HomotopicRel b) (h' : b.HomotopicRel c) :
    a.HomotopicRel c := by
  have e := h.baseMap_eq
  obtain ⟨F, hF, hf⟩ := h
  obtain ⟨H, hH, hh⟩ := h'
  refine ⟨F.trans H, ?_, ?_⟩
  · intro γ t x
    rw [ContinuousMap.Homotopy.trans_apply, ContinuousMap.Homotopy.trans_apply]
    split_ifs
    exacts [hF γ _ x, hH γ _ x]
  · intro t x
    rw [ContinuousMap.Homotopy.trans_apply]
    split_ifs
    exacts [hf _ x, (hh _ x).trans (DFunLike.congr_fun e x).symm]

/-- The equivalence relation on the extensions of a fixed base map. -/
def relSetoid (a : SkeletonGMap K (Y := Y) n) :
    Setoid {b : SkeletonGMap K (Y := Y) n // b.baseMap = a.baseMap} where
  r b c := b.1.HomotopicRel c.1
  iseqv := ⟨fun b ↦ .refl b.1, fun h ↦ HomotopicRel.symm h,
    fun h h' ↦ HomotopicRel.trans h h'⟩

/-- Equivariant homotopy classes of maps relative to the base, with prescribed
restriction equal to that of `a`. -/
abbrev RelativeClasses (a : SkeletonGMap K (Y := Y) n) := Quotient a.relSetoid

/-- The relative class of an extension. -/
def relativeClass (a b : SkeletonGMap K (Y := Y) n) (e : a.baseMap = b.baseMap) :
    a.RelativeClasses :=
  Quotient.mk a.relSetoid ⟨b, e.symm⟩

end Relative

section Classification

variable [Nonempty Y] {m : ℕ}
  (hY : ∀ k < m + 2, ∀ y : Y, Subsingleton (HomotopyGroup (Fin k) Y y))
  (hfree : ∀ x ∈ C, x ∉ D → MulAction.stabilizer G x = ⊥)
  (hX : C ⊆ K.skeletonLT (m + 3))
  {a b c : SkeletonGMap K (Y := Y) (m + 2)}

include hY hfree hX

/-- Relative difference with the constant homotopy on the base. -/
def gammaRel (e : a.baseMap = b.baseMap) :
    K.cellularCohomology ℤ (homologyRep G ℤ Y (m + 2)) (m + 2) :=
  (K.exists_belowHomotopy_rel hfree hY a b e).choose.gamma hX

/-- Any lower homotopy fixed on the base computes the same relative difference. -/
theorem gammaRel_eq (e : a.baseMap = b.baseMap) (k : a.BelowHomotopy b)
    (hk : ∀ t x, k.atBase t x = a.baseMap x) :
    gammaRel hY hfree hX e = k.gamma hX := by
  let he := K.exists_belowHomotopy_rel hfree hY a b e
  exact BelowHomotopy.gamma_eq_of_eqOnBase hY hfree hX he.choose k
    fun t x ↦ (he.choose_spec t x).trans (hk t x).symm

theorem gammaRel_zero_iff (e : a.baseMap = b.baseMap) :
    gammaRel hY hfree hX e = 0 ↔ a.HomotopicRel b := by
  let he := K.exists_belowHomotopy_rel hfree hY a b e
  refine (BelowHomotopy.gamma_zero_iff hY hfree hX he.choose).trans ?_
  unfold HomotopicRel
  exact exists_congr fun F ↦ and_congr_right fun _ ↦
    forall_congr' fun t ↦ forall_congr' fun x ↦
      ⟨fun H ↦ H.trans (he.choose_spec t x), fun H ↦ H.trans (he.choose_spec t x).symm⟩

theorem gammaRel_add (e : a.baseMap = b.baseMap) (e' : b.baseMap = c.baseMap) :
    gammaRel hY hfree hX (e.trans e') = gammaRel hY hfree hX e + gammaRel hY hfree hX e' := by
  obtain ⟨k, hk⟩ := K.exists_belowHomotopy_rel hfree hY a b e
  obtain ⟨l, hl⟩ := K.exists_belowHomotopy_rel hfree hY b c e'
  have ht : ∀ t x, (k.trans l).atBase t x = a.baseMap x := by
    intro t x
    unfold BelowHomotopy.atBase BelowHomotopy.trans
    dsimp only
    rw [ContinuousMap.Homotopy.trans_apply]
    split_ifs
    exacts [hk _ x, (hl _ x).trans (DFunLike.congr_fun e x).symm]
  rw [gammaRel_eq hY hfree hX (e.trans e') _ ht, gammaRel_eq hY hfree hX e k hk,
    gammaRel_eq hY hfree hX e' l hl, BelowHomotopy.gamma_trans]

/-- Equality of two differences against a fixed map detects relative homotopy. -/
theorem gammaRel_eq_iff (e : a.baseMap = b.baseMap) (e' : a.baseMap = c.baseMap) :
    gammaRel hY hfree hX e = gammaRel hY hfree hX e' ↔ b.HomotopicRel c := by
  have he := gammaRel_add hY hfree hX e (e.symm.trans e')
  rw [← gammaRel_zero_iff hY hfree hX (e.symm.trans e'), he, eq_comm, add_eq_left]

/-- The relative difference as a map on classes. -/
def classification (a : SkeletonGMap K (Y := Y) (m + 2)) :
    a.RelativeClasses → K.cellularCohomology ℤ (homologyRep G ℤ Y (m + 2)) (m + 2) :=
  Quotient.lift (fun b ↦ gammaRel hY hfree hX b.2.symm)
    (fun b c h ↦ (gammaRel_eq_iff hY hfree hX b.2.symm c.2.symm).2 h)

/-- **II(3.17), evaluation.** The class of `b` maps to the relative difference
against `a`. -/
theorem classification_apply (e : a.baseMap = b.baseMap) :
    classification hY hfree hX a (a.relativeClass b e) = gammaRel hY hfree hX e := rfl

/-- **II(3.17), classification.** The relative equivariant homotopy classes are in
bijection with degree-n equivariant cohomology. -/
theorem classification_bijective (a : SkeletonGMap K (Y := Y) (m + 2)) :
    Function.Bijective (classification hY hfree hX a) := by
  constructor
  · intro x y
    refine Quotient.inductionOn₂ x y ?_
    intro b c h
    exact Quotient.sound ((gammaRel_eq_iff hY hfree hX b.2.symm c.2.symm).1 h)
  · intro v
    let k := BelowHomotopy.constant (a := a) (b := a) (fun _ _ ↦ rfl)
    obtain ⟨b, hb, l, he, hl⟩ := BelowHomotopy.realize_gamma hY
      (K.isotropy_eq_bot_of_free hfree _) hX k v
    have e : a.baseMap = b.baseMap :=
      ContinuousMap.ext fun x ↦ (hb _ (K.base_subset_skeletonLT _ x.2)).symm
    exact ⟨a.relativeClass b e, (gammaRel_eq hY hfree hX e l
      fun t x ↦ he (t, ⟨x.1, K.base_subset_skeletonLT _ x.2⟩)).trans hl⟩

end Classification

end TopComb.RelGCWComplex.SkeletonGMap
