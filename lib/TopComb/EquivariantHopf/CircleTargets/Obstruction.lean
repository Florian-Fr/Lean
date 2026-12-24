module

public import TopComb.EquivariantHopf.CircleTargets.HurewiczTarget
public import TopComb.GCW.RealizationImage
public import TopComb.GCW.RealizationSequence

/-!
# Obstruction theory for targets in degree one and higher

The results of `TopComb.GCW.RealizationExact`, `RealizationCylinder`, `RealizationRelative` and
`RealizationImage`, which require an `(n - 1)`-connected target and `n ≥ 2`, are proved here for all
targets in the sense of `TopComb.HurewiczTarget` and `n ≥ 1`. The new case is `n = 1`, for path
connected targets with commutative fundamental group. T. tom Dieck, *Transformation Groups*,
II(3.10)–(3.17), for a discrete group `G`, with coefficients `Hₙ(Y; ℤ)`:

* `HurewiczTarget.exists_extend_iff`: a `G`-map `h : Xₙ → Y` extends over `Xₙ₊₁` if and only if
  `c^{n+1}(h) = 0` (3.11);
* `HurewiczTarget.obstructionClass_eq_zero_iff`, `HurewiczTarget.obstructionOnRange_exact`: the
  exact sequence (3.10);
* `HurewiczTarget.realize_difference`: every cochain is a difference (3.13)(iv);
* `HurewiczTarget.gammaExtended_eq_of_eqOnBase`, `gammaExtended_zero_iff`,
  `realize_gammaExtended`: the relative obstruction (3.16);
* `HurewiczTarget.exists_classification`: homotopy classes relative to the base are classified
  by the cohomology in degree `n` (3.17).
-/

@[expose] public section

noncomputable section

open CategoryTheory Set Topology unitInterval

namespace TopComb.HurewiczTarget

open RelGCWComplex RelGCWComplex.SkeletonGMap RelGCWComplex.PairDifference

variable {G X : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G] [TopologicalSpace X]
  [T2Space X] [MulAction G X] [ContinuousSMul G X] {C D : Set X}
  {K : RelGCWComplex.{0, 0} G C D} {Y : Type} [TopologicalSpace Y]
  [MulAction G Y] [ContinuousSMul G Y] {n : ℕ}

section Absolute

variable (hY : HurewiczTarget Y n)

include hY

/-! ### Realization of cochains -/

section Realization

variable [Nonempty Y] (hfree : ∀ j, K.isotropy n j = ⊥)

include hfree

/-- **Realization, varying the first map.** -/
theorem realize_difference_left (a : SkeletonGMap K (Y := Y) n)
    (c : (K.cellularChains ℤ).X n ⟶ homologyRep G ℤ Y n) :
    ∃ b : SkeletonGMap K (Y := Y) n, ∃ e : b.EqOnBelow a, K.differenceCochain ℤ b a e = c := by
  choose f h hf using fun j ↦ hY.exists_diskValue (a.onDisk j)
    (c.hom (K.cellularBasis ℤ _ (K.representativeCell _ j)))
  obtain ⟨b, e, hb⟩ := a.glue_disks hfree f h
  refine ⟨b, e, cochain_ext_representatives fun j ↦ ?_⟩
  refine (SkeletonGMap.differenceCochain_onDisk e j).trans ?_
  have he := e.onDisk j
  exact (show diskValue (b.onDisk j) (a.onDisk j) he = diskValue (f j) (a.onDisk j) (h j) by
    have hbj := hb j
    revert he
    rw [hbj]
    exact fun _ ↦ rfl).trans (hf j)

/-- **Realization, varying the second map.** -/
theorem realize_difference_right (a : SkeletonGMap K (Y := Y) n)
    (c : (K.cellularChains ℤ).X n ⟶ homologyRep G ℤ Y n) :
    ∃ b : SkeletonGMap K (Y := Y) n, ∃ e : a.EqOnBelow b, K.differenceCochain ℤ a b e = c := by
  obtain ⟨b, e, hd⟩ := hY.realize_difference_left hfree a (-c)
  have e' : a.EqOnBelow b := fun x hx ↦ (e x hx).symm
  have he := differenceCochain_add ℤ e' e (fun _ _ ↦ rfl)
  have h₀ := BelowHomotopy.difference_refl ℤ a
  erw [BelowHomotopy.difference_constant] at h₀
  rw [hd, h₀, ← sub_eq_add_neg] at he
  exact ⟨b, e', sub_eq_zero.mp he⟩

/-- **II(3.13)(iv), realization with a specified lower homotopy**, in all degrees `n ≥ 1`. -/
theorem realize_difference {a b : SkeletonGMap K (Y := Y) n} (k : a.BelowHomotopy b)
    (c : (K.cellularChains ℤ).X n ⟶ homologyRep G ℤ Y n) :
    ∃ b' : SkeletonGMap K (Y := Y) n, b'.EqOnBelow b ∧
      ∃ k' : a.BelowHomotopy b', (∀ z, k'.homotopy z = k.homotopy z) ∧ k'.difference ℤ = c := by
  obtain ⟨f, hfb, F, hF, -⟩ := k.exists_lift (c := a) (fun _ _ ↦ rfl)
  obtain ⟨b', hfb', hd⟩ := hY.realize_difference_right hfree f c
  have e : b'.EqOnBelow b := fun x hx ↦ (hfb' x hx).symm.trans (hfb x hx)
  let k' : a.BelowHomotopy b' := {
    homotopy := {
      toContinuousMap := k.homotopy.toContinuousMap
      map_zero_left := k.homotopy.map_zero_left
      map_one_left := fun x ↦ (k.homotopy.map_one_left x).trans (e x.1 x.2).symm }
    map_smul := k.map_smul }
  exact ⟨b', e, k', fun _ ↦ rfl, (k'.difference_eq ℤ hfb' F hF).trans hd⟩

end Realization

/-! ### Exactness -/

section Exactness

variable (hs : ∀ j, K.isotropy (n + 1) j = ⊥)

include hs

/-- **II(3.11), exactness**, in all degrees `n ≥ 1`: a `G`-map `h : Xₙ → Y` extends to a `G`-map
`Xₙ₊₁ → Y` if and only if its obstruction cochain vanishes. The `(n + 1)`-cells are free. -/
theorem exists_extend_iff (h : SkeletonGMap K (Y := Y) n) :
    K.obstructionCochain ℤ h = 0 ↔ h.Extendable := by
  refine ⟨fun hc ↦ ?_, fun hh ↦ hh.obstruction_zero⟩
  have hnull : ∀ j : K.cell (n + 1), letI := K.toRelCWComplex
      (TauCeti.cellAttachingMap (C := C)
        (⟨j, ((1 : G) : G ⧸ K.isotropy (n + 1) j)⟩ : K.OrdCell (n + 1)) ≫
          h.top).hom.Nullhomotopic := fun j ↦ by
    let := K.toRelCWComplex
    refine hY.nullhomotopic _ ?_
    have h1 := K.obstructionCochain_basis ℤ h ⟨j, ((1 : G) : G ⧸ K.isotropy (n + 1) j)⟩
    rw [hc] at h1
    exact h1.symm
  choose k hk using fun j ↦ K.exists_cubeDisk_extension h j (hnull j)
  exact K.exists_extend_of_cubeDisk_extension hs h k hk

variable [Nonempty Y] (hn : ∀ j, K.isotropy n j = ⊥)

include hn

/-- **II(3.10), representatives.** The obstruction class vanishes exactly when the restriction to
the lower skeleton extends over the next skeleton. -/
theorem obstructionClass_eq_zero_iff (a : SkeletonGMap K (Y := Y) n) :
    K.obstructionClass ℤ a = 0 ↔
      ∃ b : SkeletonGMap K (Y := Y) (n + 1), a.EqOnBelow b.restrictSucc := by
  constructor
  · intro h
    obtain ⟨c, hc⟩ := (K.obstructionClass_eq_zero_iff ℤ a).1 h
    obtain ⟨a', e, hd⟩ := hY.realize_difference_right hn a c
    have h₀ : K.obstructionCochain ℤ a' = 0 := by
      have ht := K.obstructionCochain_sub_eq ℤ a a' e
      rw [hd, hc] at ht
      exact sub_eq_self.mp ht
    obtain ⟨b, hb⟩ := (hY.exists_extend_iff hs a').1 h₀
    exact ⟨b, fun x hx ↦ (e x hx).trans (hb ⟨x, K.skeletonLT_subset_succ n hx⟩).symm⟩
  · rintro ⟨b, he⟩
    exact (K.obstructionClass_eq_of_belowHomotopy ℤ (.constant he)).trans
      (K.obstructionClass_restrictSucc ℤ b)

/-- **II(3.10)** for classes on the lower skeleton. -/
theorem obstructionOnImage_exact (q : K.RestrictionImage Y n) :
    K.obstructionOnImage ℤ Y n q = 0 ↔
      ∃ b : SkeletonGMap K (Y := Y) (n + 1), K.restrictClass b = q := by
  constructor
  · induction q using Quotient.inductionOn with
    | _ a =>
      intro h
      obtain ⟨b, e⟩ := (hY.obstructionClass_eq_zero_iff hs hn a).1 h
      exact ⟨b, Eq.symm (Quotient.sound (show Nonempty (a.BelowHomotopy b.restrictSucc)
        from ⟨.constant e⟩))⟩
  · rintro ⟨b, rfl⟩
    exact K.obstructionOnImage_restrict ℤ b

end Exactness

omit hY in
/-- **II(3.10)** on the image of restriction on homotopy classes, for `n = m + 1 ≥ 1`. -/
theorem obstructionOnRange_exact {m : ℕ} (hY : HurewiczTarget Y (m + 1)) [Nonempty Y]
    (hs : ∀ j, K.isotropy (m + 2) j = ⊥) (hn : ∀ j, K.isotropy (m + 1) j = ⊥)
    (q : range (K.skeletalRestriction Y m)) :
    K.obstructionOnRange Y m q = 0 ↔ q ∈ range (K.restrictionToRange Y m) := by
  unfold obstructionOnRange
  rw [hY.obstructionOnImage_exact hs hn]
  constructor
  · rintro ⟨b, hb⟩
    exact ⟨Quotient.mk _ b, (K.restrictionRangeEquiv Y m).eq_symm_apply.mp hb⟩
  · rintro ⟨y, rfl⟩
    refine Quotient.inductionOn y ?_
    intro b
    exact ⟨b, (K.restrictionRangeEquiv Y m).eq_symm_apply.mpr rfl⟩

/-- **The primary obstruction sequence, p. 119**, in all degrees `n ≥ 1`. -/
theorem primaryObstruction_exact [Nonempty Y]
    (hfree : ∀ x ∈ C, x ∉ D → MulAction.stabilizer G x = ⊥)
    (f : C(D, Y)) (hf : ∀ (γ : G) (x : D), f ⟨γ • x.1, K.smul_mem_base γ x.2⟩ = γ • f x) :
    K.primaryObstruction hfree hY.connected ℤ f hf = 0 ↔
      ∃ b : SkeletonGMap K (Y := Y) (n + 1), b.baseMap = f := by
  constructor
  · intro h
    obtain ⟨a, rfl⟩ := K.exists_skeletal_extension hfree hY.connected f hf
    rw [K.primaryObstruction_eq hfree hY.connected ℤ _ hf a rfl] at h
    obtain ⟨b, e⟩ := (hY.obstructionClass_eq_zero_iff
      (K.isotropy_eq_bot_of_free hfree _) (K.isotropy_eq_bot_of_free hfree _) a).1 h
    exact ⟨b, ContinuousMap.ext fun x ↦ (e _ (K.base_subset_skeletonLT _ x.2)).symm⟩
  · rintro ⟨b, hb⟩
    exact K.primaryObstruction_zero_of_extension hfree hY.connected ℤ f hf b hb

end Absolute

/-! ### The relative obstruction -/

section Relative

variable {m : ℕ} (hY : HurewiczTarget Y (m + 1)) [Nonempty Y]
  (hfree : ∀ x ∈ C, x ∉ D → MulAction.stabilizer G x = ⊥)
  {a b c : SkeletonGMap K (Y := Y) (m + 1)}

include hY hfree

/-- **II(3.16), independence**, on a complex of dimension at most `n = m + 1`. -/
theorem gamma_eq_of_eqOnBase (hX : C ⊆ K.skeletonLT (m + 2)) (k l : a.BelowHomotopy b)
    (h : ∀ t x, k.atBase t x = l.atBase t x) : k.gamma hX = l.gamma hX := by
  obtain ⟨f, hf⟩ := k.exists_traces hX
  obtain ⟨g, hg⟩ := l.exists_traces hX
  exact (BelowHomotopy.gamma_eq_iff_cylinder hX k l f g hf.isBoundary hg.isBoundary).2
    (K.cylinder.obstructionClass_eq_of_free ℤ (cylinder_free hfree) hY.connected f g
      (hf.eq_base hg hX h))

/-- **II(3.16), vanishing criterion**, on a complex of dimension at most `n = m + 1`. -/
theorem gamma_zero_iff (hX : C ⊆ K.skeletonLT (m + 2)) (k : a.BelowHomotopy b) :
    k.gamma hX = 0 ↔ ∃ F : a.toFun.Homotopy b.toFun, a.IsEquivariant b F ∧
      ∀ (t : I) (x : D), F (t, ⟨x.1, K.base_subset_skeletonLT _ x.2⟩) = k.atBase t x := by
  constructor
  · intro hz
    obtain ⟨f, hf⟩ := k.exists_traces hX
    have ho := (BelowHomotopy.gamma_zero_iff_cylinder hX k f hf.isBoundary).1 hz
    have hcf := cylinder_free hfree
    obtain ⟨g, e⟩ := (hY.obstructionClass_eq_zero_iff
      (K.cylinder.isotropy_eq_bot_of_free hcf _) (K.cylinder.isotropy_eq_bot_of_free hcf _) f).1 ho
    have eh : ∀ p (hp : p ∈ cylBase (C := C) (D := D)),
        g.toFun ⟨p, K.cylinder.base_subset_skeletonLT _ hp⟩ =
          f.toFun ⟨p, K.cylinder.base_subset_skeletonLT _ hp⟩ :=
      fun p hp ↦ (e p (K.cylinder.base_subset_skeletonLT _ hp)).symm
    let F : a.toFun.Homotopy b.toFun := {
      toFun := fun z ↦ g.toFun ⟨(z.1, z.2.1), .inr z.2.2⟩
      continuous_toFun := g.toFun.continuous.comp
        ((GCyl.homeomorphProd.symm.continuous.comp
          (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _)
      map_zero_left := fun x ↦ (eh (0, x.1) (.inl ⟨.inl rfl, K.skeletonLT_subset _ x.2⟩)).trans
        (hf.bot x)
      map_one_left := fun x ↦ (eh (1, x.1) (.inl ⟨.inr rfl, K.skeletonLT_subset _ x.2⟩)).trans
        (hf.top x) }
    exact ⟨F, fun γ t x ↦ g.map_smul γ ⟨(t, x.1), .inr x.2⟩,
      fun t x ↦ (eh (t, x.1) (.inr x.2)).trans
        (hf.side t ⟨x.1, K.base_subset_skeletonLT _ x.2⟩)⟩
  · rintro ⟨F, hF, hb⟩
    let l := restrictHomotopy F hF
    exact (hY.gamma_eq_of_eqOnBase hfree hX k l (fun t x ↦ (hb t x).symm)).trans
      (l.gamma_zero_of_difference_zero hX (l.difference_zero_of_extends ℤ F (fun _ _ ↦ rfl)))

/-- **II(3.16), independence**, with cells of higher dimension. -/
theorem gammaExtended_eq_of_eqOnBase (k l : a.BelowHomotopy b)
    (ha : a.Extendable) (hb : b.Extendable) (he : ∀ t x, k.atBase t x = l.atBase t x) :
    k.gammaExtended ha hb = l.gammaExtended ha hb := by
  apply K.injective_truncationMap _ m
  rw [BelowHomotopy.gammaExtended_restrict, BelowHomotopy.gammaExtended_restrict]
  exact hY.gamma_eq_of_eqOnBase (K.truncated_free hfree _) (K.truncated_full _) _ _ he

/-- **II(3.16), vanishing criterion**, with cells of higher dimension. -/
theorem gammaExtended_zero_iff (k : a.BelowHomotopy b) (ha : a.Extendable) (hb : b.Extendable) :
    k.gammaExtended ha hb = 0 ↔ ∃ F : a.toFun.Homotopy b.toFun, a.IsEquivariant b F ∧
      ∀ (t : I) (x : D), F (t, ⟨x.1, K.base_subset_skeletonLT _ x.2⟩) = k.atBase t x := by
  rw [← (K.injective_truncationMap (homologyRep G ℤ Y (m + 1)) m).eq_iff,
    BelowHomotopy.gammaExtended_restrict, map_zero,
    hY.gamma_zero_iff (K.truncated_free hfree _) (K.truncated_full _)]
  constructor
  · rintro ⟨F, hF, hf⟩
    let g : C(K.skeletonLT (m + 2), (K.truncated (m + 1)).skeletonLT (m + 2)) :=
      ⟨inclusion (K.truncated_full _), continuous_inclusion _⟩
    exact ⟨F.compContinuousMap g, fun γ t x ↦ hF γ t (g x), hf⟩
  · rintro ⟨F, hF, hf⟩
    let g := (K.truncationMap (m + 1)).onSkeletonLT (m + 2)
    exact ⟨F.compContinuousMap g, fun γ t x ↦ hF γ t (g x), hf⟩

/-- **II(3.16), realization**, with cells of higher dimension. -/
theorem realize_gammaExtended (k : a.BelowHomotopy b) (ha : a.Extendable)
    (v : K.cellularCohomology ℤ (homologyRep G ℤ Y (m + 1)) (m + 1)) :
    ∃ b' : SkeletonGMap K (Y := Y) (m + 1), b'.EqOnBelow b ∧
      ∃ (k' : a.BelowHomotopy b') (hb' : b'.Extendable),
        (∀ z, k'.homotopy z = k.homotopy z) ∧ k'.gammaExtended ha hb' = v := by
  let L := K.cellularCochains ℤ (homologyRep G ℤ Y (m + 1))
  obtain ⟨z, rfl⟩ := L.moduleCat_homologyπ_surjective (m + 1) v
  obtain ⟨b', e, k', he, hd⟩ := hY.realize_difference (K.isotropy_eq_bot_of_free hfree _)
    k (L.iCycles (m + 1) z)
  have hc : K.obstructionCochain ℤ b' = 0 := by
    have hs := (k'.coboundary_difference ℤ).symm
    rw [ha.obstruction_zero, hd, zero_sub] at hs
    exact neg_eq_zero.mp (hs.trans (L.moduleCat_d_iCycles_apply _ (m + 2) z))
  have hb' : b'.Extendable := (hY.exists_extend_iff (K.isotropy_eq_bot_of_free hfree _) b').1 hc
  refine ⟨b', e, k', hb', he, ?_⟩
  unfold BelowHomotopy.gammaExtended
  dsimp only
  congr 1
  apply L.moduleCat_iCycles_injective
  erw [L.iCycles_moduleCatCyclesMk]
  exact hd

/-- The difference of two extendable maps with the same restriction to the base, computed with a
lower homotopy which is constant on the base. -/
def relativeDifference (ha : a.Extendable) (hb : b.Extendable) (e : a.baseMap = b.baseMap) :
    K.cellularCohomology ℤ (homologyRep G ℤ Y (m + 1)) (m + 1) :=
  (K.exists_belowHomotopy_rel hfree hY.connected a b e).choose.gammaExtended ha hb

/-- Any lower homotopy which is constant on the base computes the relative difference. -/
theorem relativeDifference_eq (ha : a.Extendable) (hb : b.Extendable)
    (e : a.baseMap = b.baseMap) (k : a.BelowHomotopy b) (hk : ∀ t x, k.atBase t x = a.baseMap x) :
    hY.relativeDifference hfree ha hb e = k.gammaExtended ha hb := by
  let he := K.exists_belowHomotopy_rel hfree hY.connected a b e
  exact hY.gammaExtended_eq_of_eqOnBase hfree he.choose k ha hb
    fun t x ↦ (he.choose_spec t x).trans (hk t x).symm

theorem relativeDifference_zero_iff (ha : a.Extendable) (hb : b.Extendable)
    (e : a.baseMap = b.baseMap) :
    hY.relativeDifference hfree ha hb e = 0 ↔ a.HomotopicRel b := by
  let he := K.exists_belowHomotopy_rel hfree hY.connected a b e
  refine (hY.gammaExtended_zero_iff hfree he.choose ha hb).trans ?_
  unfold HomotopicRel
  exact exists_congr fun F ↦ and_congr_right fun _ ↦
    forall_congr' fun t ↦ forall_congr' fun x ↦
      ⟨fun H ↦ H.trans (he.choose_spec t x), fun H ↦ H.trans (he.choose_spec t x).symm⟩

theorem relativeDifference_add (ha : a.Extendable) (hb : b.Extendable) (hc : c.Extendable)
    (e : a.baseMap = b.baseMap) (e' : b.baseMap = c.baseMap) :
    hY.relativeDifference hfree ha hc (e.trans e') =
      hY.relativeDifference hfree ha hb e + hY.relativeDifference hfree hb hc e' := by
  obtain ⟨k, hk⟩ := K.exists_belowHomotopy_rel hfree hY.connected a b e
  obtain ⟨l, hl⟩ := K.exists_belowHomotopy_rel hfree hY.connected b c e'
  have ht : ∀ t x, (k.trans l).atBase t x = a.baseMap x := by
    intro t x
    unfold BelowHomotopy.atBase BelowHomotopy.trans
    dsimp only
    rw [ContinuousMap.Homotopy.trans_apply]
    split_ifs
    exacts [hk _ x, (hl _ x).trans (DFunLike.congr_fun e x).symm]
  rw [hY.relativeDifference_eq hfree ha hc (e.trans e') _ ht,
    hY.relativeDifference_eq hfree ha hb e k hk, hY.relativeDifference_eq hfree hb hc e' l hl,
    BelowHomotopy.gammaExtended_trans k l ha hb hc]

/-- **II(3.17)**, in all degrees `n = m + 1 ≥ 1`. Fix an extendable map `a` on the `n`-skeleton.
The relative difference against `a` identifies the classes, relative to the base, of the extendable
maps with the restriction of `a` with the equivariant cohomology in degree `n`. If the complex has
dimension at most `n`, every map on the `n`-skeleton is extendable. -/
theorem exists_classification (ha : a.Extendable) :
    ∃ Φ : a.ExtendableClasses ≃ K.cellularCohomology ℤ (homologyRep G ℤ Y (m + 1)) (m + 1),
      ∀ b : {b : SkeletonGMap K (Y := Y) (m + 1) // b.baseMap = a.baseMap ∧ b.Extendable},
        Φ (Quotient.mk a.extendableSetoid b) =
          hY.relativeDifference hfree ha b.2.2 b.2.1.symm := by
  have key (b c : {b : SkeletonGMap K (Y := Y) (m + 1) // b.baseMap = a.baseMap ∧ b.Extendable}) :
      hY.relativeDifference hfree ha b.2.2 b.2.1.symm =
        hY.relativeDifference hfree ha c.2.2 c.2.1.symm ↔ b.1.HomotopicRel c.1 := by
    have he := hY.relativeDifference_add hfree ha b.2.2 c.2.2 b.2.1.symm (b.2.1.trans c.2.1.symm)
    rw [← hY.relativeDifference_zero_iff hfree b.2.2 c.2.2 (b.2.1.trans c.2.1.symm), he, eq_comm,
      add_eq_left]
  refine ⟨Equiv.ofBijective (Quotient.lift
    (fun b ↦ hY.relativeDifference hfree ha b.2.2 b.2.1.symm) fun b c h ↦ (key b c).2 h)
    ⟨?_, fun v ↦ ?_⟩, fun _ ↦ rfl⟩
  · intro x y
    refine Quotient.inductionOn₂ x y ?_
    intro b c h
    exact Quotient.sound ((key b c).1 h)
  · let k := BelowHomotopy.constant (a := a) (b := a) (fun _ _ ↦ rfl)
    obtain ⟨b, hb, l, hb', he, hl⟩ := hY.realize_gammaExtended hfree k ha v
    have e : a.baseMap = b.baseMap :=
      ContinuousMap.ext fun x ↦ (hb _ (K.base_subset_skeletonLT _ x.2)).symm
    exact ⟨Quotient.mk a.extendableSetoid ⟨b, e.symm, hb'⟩,
      (hY.relativeDifference_eq hfree ha hb' e l
        fun t x ↦ he (t, ⟨x.1, K.base_subset_skeletonLT _ x.2⟩)).trans hl⟩

end Relative

end TopComb.HurewiczTarget
