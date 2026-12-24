module

public import TopComb.GCW.ObstructionLie.Theory

/-!
# Relative differences and the classification of maps over the component group

T. tom Dieck, *Transformation Groups*, II(3.16) and (3.17), for a topological group `G`, a
path-connected normal subgroup `N` with discrete quotient, and an obstruction theory with
coefficients in a module over the group ring of `G/N`.

For two `G`-maps `a, b : Xₙ → Y` which extend over `Xₙ₊₁`, and a `G`-homotopy `k` between their
restrictions to `Xₙ₋₁`, the difference cochain is a cocycle. Its class
`γ(a, k, b) ∈ 𝔥ⁿ_G(X, A; M)` has the properties listed in (3.16). If `Y` is `(n - 1)`-connected
and `G` acts freely on `X ∖ A`, it depends only on the restriction of `k` to `A`, and it vanishes if
and only if this restriction extends to a `G`-homotopy from `a` to `b`. This gives the bijection
(3.17) between `G`-homotopy classes relative to `A` and `𝔥ⁿ_G(X, A; M)`. If the dimension of
`(X, A)` is at most `n`, then every `G`-map on `Xₙ = X` extends over `Xₙ₊₁`, which is the case in
the book.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Set Topology unitInterval

namespace TopComb

open RelGCWComplex RelGCWComplex.SkeletonGMap

/-- The shift isomorphism on the class of a cocycle in positive degree. -/
theorem CochainSuspension.iso_homologyπ {R : Type} [CommRing R]
    {P Q : CochainComplex (ModuleCat.{0} R) ℕ} (e : ∀ n, P.X n ≅ Q.X (n + 1))
    (h : ∀ n, (e n).hom ≫ Q.d (n + 1) (n + 2) = P.d n (n + 1) ≫ (e (n + 1)).hom)
    (h₀ : IsZero (Q.X 0)) (n : ℕ) (z : P.cycles (n + 1)) (w : Q.cycles (n + 2))
    (hw : Q.iCycles (n + 2) w = (e (n + 1)).hom (P.iCycles (n + 1) z)) :
    (CochainSuspension.iso e h h₀ (n + 1)).hom (P.homologyπ (n + 1) z) =
      Q.homologyπ (n + 2) w := by
  let i := P.isoSc' n (n + 1) (n + 2) (ComplexShape.prev_eq' _ rfl) (ComplexShape.next_eq' _ rfl)
  let j := Q.isoSc' (n + 1) (n + 2) (n + 3) (ComplexShape.prev_eq' _ rfl)
    (ComplexShape.next_eq' _ rfl)
  let φ : P.sc' n (n + 1) (n + 2) ≅ Q.sc' (n + 1) (n + 2) (n + 3) :=
    ShortComplex.isoMk (e n) (e (n + 1)) (e (n + 2)) (h n) (h (n + 1))
  let ψ : P.sc (n + 1) ⟶ Q.sc (n + 2) := i.hom ≫ φ.hom ≫ j.inv
  have hi : (CochainSuspension.iso e h h₀ (n + 1)).hom = ShortComplex.homologyMap ψ := by
    refine Eq.trans ?_ ((ShortComplex.homologyMap_comp i.hom (φ.hom ≫ j.inv)).trans
      (congrArg _ (ShortComplex.homologyMap_comp φ.hom j.inv))).symm
    rfl
  have hc : ShortComplex.cyclesMap ψ z = w := by
    apply Q.moduleCat_iCycles_injective
    rw [hw]
    refine (ConcreteCategory.congr_hom (ShortComplex.cyclesMap_i ψ) z).trans ?_
    have h₂ : ψ.τ₂ = (e (n + 1)).hom :=
      (Category.id_comp _).trans (Category.comp_id _)
    exact congrArg (fun f ↦ (ConcreteCategory.hom f) (P.iCycles (n + 1) z)) h₂
  rw [hi, ← hc]
  exact ConcreteCategory.congr_hom (ShortComplex.homologyπ_naturality ψ) z

/-- On a complex of dimension at most `n` every map on the `n`-skeleton is extendable. -/
theorem RelGCWComplex.SkeletonGMap.extendable_of_subset {G : Type} [Group G] [TopologicalSpace G]
    {X : Type} [TopologicalSpace X] [MulAction G X] {C D : Set X} {K : RelGCWComplex.{0, 0} G C D}
    {Y : Type} [TopologicalSpace Y] [MulAction G Y] {n : ℕ} (hX : C ⊆ K.skeletonLT (n + 1))
    (a : SkeletonGMap K (Y := Y) n) : a.Extendable :=
  ⟨⟨a.toFun.comp ⟨inclusion ((K.skeletonLT_subset (n + 2)).trans hX), continuous_inclusion _⟩,
    fun γ x ↦ a.map_smul γ ⟨x.1, hX (K.skeletonLT_subset _ x.2)⟩⟩, fun _ ↦ rfl⟩

namespace ObstructionTheory

variable {G : Type} [Group G] [TopologicalSpace G] {N : Subgroup G} [N.Normal]
  [PathConnectedSpace N] {X : Type} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  {C D : Set X} {K : RelGCWComplex.{0, 0} G C D} {Y : Type} [TopologicalSpace Y] [MulAction G Y]

section Class

variable {n : ℕ} (T : ObstructionTheory N Y n) {a b c : SkeletonGMap K (Y := Y) n}

/-- The difference cochain of two extendable maps is a cocycle. -/
theorem d_difference_eq_zero (k : a.BelowHomotopy b) (ha : a.Extendable) (hb : b.Extendable) :
    (K.componentChains ℤ N).d (n + 1) n ≫ T.difference k = 0 := by
  rw [T.d_difference, T.cochain_eq_zero ha, T.cochain_eq_zero hb, sub_zero]

/-- **The class** `γ(a, k, b) ∈ 𝔥ⁿ_G(X, A; M)` of the difference cochain. -/
def gamma (k : a.BelowHomotopy b) (ha : a.Extendable) (hb : b.Extendable) :
    K.componentCohomology ℤ N T.coeff n :=
  let L := K.componentCochains ℤ N T.coeff
  L.homologyπ n (L.moduleCatCyclesMk (n := n) (T.difference k) (n + 1) (by simp)
    (T.d_difference_eq_zero k ha hb))

/-- The class `γ(a, k, b)` vanishes if the difference cochain vanishes. -/
theorem gamma_eq_zero_of_difference (k : a.BelowHomotopy b) (ha : a.Extendable)
    (hb : b.Extendable) (h : T.difference k = 0) : T.gamma k ha hb = 0 := by
  let L := K.componentCochains ℤ N T.coeff
  have hc : L.moduleCatCyclesMk (n := n) (T.difference k) (n + 1) (by simp)
      (T.d_difference_eq_zero k ha hb) = 0 := by
    apply L.moduleCat_iCycles_injective
    erw [L.iCycles_moduleCatCyclesMk, map_zero]
    exact h
  exact (congrArg (L.homologyπ n) hc).trans (map_zero _)

/-- **II(3.16)(i).** -/
theorem gamma_refl (ha : a.Extendable) :
    T.gamma (BelowHomotopy.constant (a := a) (b := a) fun _ _ ↦ rfl) ha ha = 0 :=
  T.gamma_eq_zero_of_difference _ ha ha
    (T.difference_eq_zero _ (.refl _) (fun γ _ x ↦ a.map_smul γ x) fun _ _ ↦ rfl)

/-- **II(3.16)(iii).** -/
theorem gamma_symm (k : a.BelowHomotopy b) (ha : a.Extendable) (hb : b.Extendable) :
    T.gamma k.symm hb ha = -T.gamma k ha hb := by
  let L := K.componentCochains ℤ N T.coeff
  unfold gamma
  dsimp only
  erw [← map_neg (L.homologyπ n).hom]
  congr 1
  apply L.moduleCat_iCycles_injective
  erw [map_neg, L.iCycles_moduleCatCyclesMk, L.iCycles_moduleCatCyclesMk]
  exact T.difference_symm k

/-- **II(3.16)(ii).** -/
theorem gamma_trans (k : a.BelowHomotopy b) (l : b.BelowHomotopy c)
    (ha : a.Extendable) (hb : b.Extendable) (hc : c.Extendable) :
    T.gamma (k.trans l) ha hc = T.gamma k ha hb + T.gamma l hb hc := by
  let L := K.componentCochains ℤ N T.coeff
  unfold gamma
  dsimp only
  erw [← map_add (L.homologyπ n).hom]
  congr 1
  apply L.moduleCat_iCycles_injective
  erw [map_add, L.iCycles_moduleCatCyclesMk, L.iCycles_moduleCatCyclesMk,
    L.iCycles_moduleCatCyclesMk]
  exact T.difference_trans k l

/-- **II(3.16)(vi).** Naturality for cellular `G`-maps. -/
theorem gamma_precomp {X' : Type} [TopologicalSpace X'] [MulAction G X'] [ContinuousSMul G X']
    {C' D' : Set X'} {K' : RelGCWComplex.{0, 0} G C' D'} (k : a.BelowHomotopy b)
    (ha : a.Extendable) (hb : b.Extendable) (f : CellularGMap K' K) :
    f.componentCohomologyMap ℤ N T.coeff n (T.gamma k ha hb) =
      T.gamma (k.precomp f) (ha.precomp f) (hb.precomp f) := by
  unfold CellularGMap.componentCohomologyMap gamma
  dsimp only
  erw [← ModuleCat.comp_apply, HomologicalComplex.homologyπ_naturality, ModuleCat.comp_apply]
  congr 1
  apply HomologicalComplex.moduleCat_iCycles_injective
  erw [HomologicalComplex.moduleCat_iCycles_cyclesMap_apply,
    HomologicalComplex.iCycles_moduleCatCyclesMk, HomologicalComplex.iCycles_moduleCatCyclesMk]
  exact (T.difference_precomp k f).symm

/-- **II(3.16)(iv).** Every class in degree `n` is the difference against a second extendable map,
with the prescribed homotopy on `Xₙ₋₁`. -/
theorem exists_gamma_eq [Nonempty Y] (hn : ∀ j, K.isotropy n j = ⊥)
    (hs : ∀ j, K.isotropy (n + 1) j = ⊥) (k : a.BelowHomotopy b) (ha : a.Extendable)
    (v : K.componentCohomology ℤ N T.coeff n) :
    ∃ b' : SkeletonGMap K (Y := Y) n, b'.EqOnBelow b ∧
      ∃ (k' : a.BelowHomotopy b') (hb' : b'.Extendable),
        (∀ z, k'.homotopy z = k.homotopy z) ∧ T.gamma k' ha hb' = v := by
  let L := K.componentCochains ℤ N T.coeff
  obtain ⟨z, rfl⟩ := L.moduleCat_homologyπ_surjective n v
  obtain ⟨b', e, k', he, hd⟩ := T.realize hn k (L.iCycles n z)
  have hc : T.cochain b' = 0 := by
    have hs := (T.d_difference k').symm
    rw [T.cochain_eq_zero ha, hd, zero_sub] at hs
    exact neg_eq_zero.mp (hs.trans (L.moduleCat_d_iCycles_apply _ (n + 1) z))
  have hb' : b'.Extendable := T.extendable hs hc
  refine ⟨b', e, k', hb', he, ?_⟩
  unfold gamma
  dsimp only
  congr 1
  apply L.moduleCat_iCycles_injective
  erw [L.iCycles_moduleCatCyclesMk]
  exact hd

end Class

section Cylinder

variable {m : ℕ} (T : ObstructionTheory N Y (m + 1)) {a b : SkeletonGMap K (Y := Y) (m + 1)}

/-- Two differences agree exactly when the obstruction classes on the relative cylinder agree. -/
theorem gamma_eq_iff_cylinder (k l : a.BelowHomotopy b) (ha : a.Extendable) (hb : b.Extendable)
    (f g : SkeletonGMap K.cylinder (Y := Y) (m + 1)) (hf : k.Traces f) (hg : l.Traces g) :
    T.gamma k ha hb = T.gamma l ha hb ↔ T.obstructionClass f = T.obstructionClass g := by
  let L := K.componentCochains ℤ N T.coeff
  unfold gamma
  dsimp only
  erw [L.moduleCat_homologyπ_eq_iff (CochainComplex.prev_nat_succ m),
    L.iCycles_moduleCatCyclesMk, L.iCycles_moduleCatCyclesMk, T.difference_cylinder k f hf,
    T.difference_cylinder l g hg, neg_sub_neg, ← neg_sub, ← Preadditive.comp_sub,
    T.obstructionClass_eq_iff]
  exact K.coboundary_iff_componentSuspension ℤ N _

/-- The class of the difference corresponds to the obstruction to extending the map on the relative
cylinder. -/
theorem gamma_eq_zero_iff_cylinder (k : a.BelowHomotopy b) (ha : a.Extendable)
    (hb : b.Extendable) (f : SkeletonGMap K.cylinder (Y := Y) (m + 1)) (hf : k.Traces f) :
    T.gamma k ha hb = 0 ↔ T.obstructionClass f = 0 := by
  let L := K.componentCochains ℤ N T.coeff
  unfold gamma
  dsimp only
  erw [← map_zero (L.homologyπ (m + 1)).hom,
    L.moduleCat_homologyπ_eq_iff (CochainComplex.prev_nat_succ m), L.iCycles_moduleCatCyclesMk,
    map_zero, sub_zero, T.difference_cylinder k f hf, T.obstructionClass_eq_zero_iff_coboundary]
  exact K.coboundary_iff_componentSuspension ℤ N _

/-- **The definition of `γ` in the book.** The suspension isomorphism (3.9) sends the class of the
difference to the obstruction class of the map on the relative cylinder, up to the sign
`(-1)ⁿ⁺¹`, `n = m + 1`, which comes from the sign in the suspension of chains. -/
theorem suspension_gamma (k : a.BelowHomotopy b) (ha : a.Extendable) (hb : b.Extendable)
    (f : SkeletonGMap K.cylinder (Y := Y) (m + 1)) (hf : k.Traces f) :
    (K.componentCohomologySuspensionIso ℤ N T.coeff (m + 1)).hom (T.gamma k ha hb) =
      if m % 2 = 0 then T.obstructionClass f else -T.obstructionClass f := by
  let L' := K.cylinder.componentCochains ℤ N T.coeff
  let w : L'.cycles (m + 2) := L'.moduleCatCyclesMk (n := m + 2) (T.cochain f) (m + 3) (by simp)
    (T.d_cochain f)
  have hs : (K.componentCochainsSuspensionIso ℤ N T.coeff (m + 1)).hom (T.difference k) =
      if m % 2 = 0 then T.cochain f else -T.cochain f := by
    rw [componentCochainsSuspensionIso_apply, T.difference_cylinder k f hf]
    unfold signedComponentSuspensionIso
    by_cases h : m % 2 = 0
    · rw [ite_eq_right (by omega), ite_eq_left h, Preadditive.neg_iso_inv,
        Preadditive.neg_comp_neg, Iso.inv_hom_id_assoc]
    · rw [ite_eq_left (by omega), ite_eq_right h, Preadditive.comp_neg, Iso.inv_hom_id_assoc]
  have hw : (if m % 2 = 0 then T.obstructionClass f else -T.obstructionClass f) =
      L'.homologyπ (m + 2) (if m % 2 = 0 then w else -w) := by
    split_ifs
    · rfl
    · exact (map_neg (L'.homologyπ (m + 2)).hom w).symm
  rw [hw]
  refine CochainSuspension.iso_homologyπ _ _ _ m _ _ ?_
  erw [HomologicalComplex.iCycles_moduleCatCyclesMk]
  refine Eq.trans ?_ hs.symm
  split_ifs
  · exact L'.iCycles_moduleCatCyclesMk _ _ _ _ _
  · exact (map_neg (L'.iCycles (m + 2)).hom w).trans
      (congrArg _ (L'.iCycles_moduleCatCyclesMk _ _ _ _ _))

end Cylinder

section Free

variable [ContinuousSMul G Y] [Nonempty Y] {m : ℕ} (T : ObstructionTheory N Y (m + 1))
  {a b c : SkeletonGMap K (Y := Y) (m + 1)}
  (hfree : ∀ x ∈ C, x ∉ D → MulAction.stabilizer G x = ⊥)
  (hY : ∀ k < m + 1, ∀ y : Y, Subsingleton (HomotopyGroup (Fin k) Y y))

include hfree hY

private theorem gamma_eq_of_atBase_aux (hX : C ⊆ K.skeletonLT (m + 2)) (k l : a.BelowHomotopy b)
    (ha : a.Extendable) (hb : b.Extendable) (h : ∀ t x, k.atBase t x = l.atBase t x) :
    T.gamma k ha hb = T.gamma l ha hb := by
  obtain ⟨f, hf⟩ := k.exists_cylinderMap hX
  obtain ⟨g, hg⟩ := l.exists_cylinderMap hX
  refine (T.gamma_eq_iff_cylinder k l ha hb f g hf hg).2 ?_
  obtain ⟨j, -⟩ := K.cylinder.exists_belowHomotopy_rel (cylinder_free hfree) hY f g
    (ContinuousMap.ext fun x ↦ hf.eq_base hg hX h x.1 x.2)
  exact T.obstructionClass_eq_of_belowHomotopy j

/-- **II(3.16), independence.** The class of the difference depends only on the restriction of the
homotopy to `A`. -/
theorem gamma_eq_of_atBase (k l : a.BelowHomotopy b) (ha : a.Extendable) (hb : b.Extendable)
    (h : ∀ t x, k.atBase t x = l.atBase t x) : T.gamma k ha hb = T.gamma l ha hb := by
  apply K.injective_componentCohomologyMap_truncationMap ℤ N _ m
  rw [T.gamma_precomp, T.gamma_precomp]
  exact T.gamma_eq_of_atBase_aux (K.truncated_free hfree _) hY (K.truncated_full _) _ _ _ _ h

private theorem gamma_eq_zero_iff_aux (hX : C ⊆ K.skeletonLT (m + 2)) (k : a.BelowHomotopy b)
    (ha : a.Extendable) (hb : b.Extendable) :
    T.gamma k ha hb = 0 ↔ ∃ F : a.toFun.Homotopy b.toFun, a.IsEquivariant b F ∧
      ∀ (t : I) (x : D), F (t, ⟨x.1, K.base_subset_skeletonLT _ x.2⟩) = k.atBase t x := by
  constructor
  · intro hz
    obtain ⟨f, hf⟩ := k.exists_cylinderMap hX
    have ho := (T.gamma_eq_zero_iff_cylinder k ha hb f hf).1 hz
    have hcf := cylinder_free hfree
    obtain ⟨g, e⟩ := (T.obstructionClass_eq_zero_iff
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
  · rintro ⟨F, hF, hb'⟩
    let l := restrictHomotopy F hF
    exact (T.gamma_eq_of_atBase hfree hY k l ha hb fun t x ↦ (hb' t x).symm).trans
      (T.gamma_eq_zero_of_difference l ha hb (T.difference_eq_zero l F hF fun _ _ ↦ rfl))

/-- **II(3.16), vanishing.** The class `γ(a, k, b)` vanishes if and only if the restriction of `k`
to `A` extends to a `G`-homotopy from `a` to `b` on `Xₙ`. -/
theorem gamma_eq_zero_iff (k : a.BelowHomotopy b) (ha : a.Extendable) (hb : b.Extendable) :
    T.gamma k ha hb = 0 ↔ ∃ F : a.toFun.Homotopy b.toFun, a.IsEquivariant b F ∧
      ∀ (t : I) (x : D), F (t, ⟨x.1, K.base_subset_skeletonLT _ x.2⟩) = k.atBase t x := by
  rw [← (K.injective_componentCohomologyMap_truncationMap ℤ N T.coeff m).eq_iff, T.gamma_precomp,
    map_zero,
    T.gamma_eq_zero_iff_aux (K.truncated_free hfree _) hY (K.truncated_full _)]
  constructor
  · rintro ⟨F, hF, hf⟩
    let g : C(K.skeletonLT (m + 2), (K.truncated (m + 1)).skeletonLT (m + 2)) :=
      ⟨inclusion (K.truncated_full _), continuous_inclusion _⟩
    exact ⟨F.compContinuousMap g, fun γ t x ↦ hF γ t (g x), hf⟩
  · rintro ⟨F, hF, hf⟩
    let g := (K.truncationMap (m + 1)).onSkeletonLT (m + 2)
    exact ⟨F.compContinuousMap g, fun γ t x ↦ hF γ t (g x), hf⟩

/-- **The element** `γ(a, b) ∈ 𝔥ⁿ_G(X, A; M)` of two extendable maps which agree on `A`, defined
with a homotopy on `Xₙ₋₁` which is constant on `A`. -/
def relativeGamma (ha : a.Extendable) (hb : b.Extendable) (e : a.baseMap = b.baseMap) :
    K.componentCohomology ℤ N T.coeff (m + 1) :=
  T.gamma (K.exists_belowHomotopy_rel hfree hY a b e).choose ha hb

/-- Every homotopy on `Xₙ₋₁` which is constant on `A` computes `γ(a, b)`. -/
theorem relativeGamma_eq (ha : a.Extendable) (hb : b.Extendable) (e : a.baseMap = b.baseMap)
    (k : a.BelowHomotopy b) (hk : ∀ t x, k.atBase t x = a.baseMap x) :
    T.relativeGamma hfree hY ha hb e = T.gamma k ha hb := by
  let he := K.exists_belowHomotopy_rel hfree hY a b e
  exact T.gamma_eq_of_atBase hfree hY he.choose k ha hb
    fun t x ↦ (he.choose_spec t x).trans (hk t x).symm

/-- `γ(a, b) = 0` if and only if `a` and `b` are `G`-homotopic relative to `A`. -/
theorem relativeGamma_eq_zero_iff (ha : a.Extendable) (hb : b.Extendable)
    (e : a.baseMap = b.baseMap) :
    T.relativeGamma hfree hY ha hb e = 0 ↔ a.HomotopicRel b := by
  let he := K.exists_belowHomotopy_rel hfree hY a b e
  refine (T.gamma_eq_zero_iff hfree hY he.choose ha hb).trans ?_
  unfold HomotopicRel
  exact exists_congr fun F ↦ and_congr_right fun _ ↦
    forall_congr' fun t ↦ forall_congr' fun x ↦
      ⟨fun H ↦ H.trans (he.choose_spec t x), fun H ↦ H.trans (he.choose_spec t x).symm⟩

/-- The elements `γ(a, b)` are additive: `γ(a, c) = γ(a, b) + γ(b, c)`. -/
theorem relativeGamma_add (ha : a.Extendable) (hb : b.Extendable) (hc : c.Extendable)
    (e : a.baseMap = b.baseMap) (e' : b.baseMap = c.baseMap) :
    T.relativeGamma hfree hY ha hc (e.trans e') =
      T.relativeGamma hfree hY ha hb e + T.relativeGamma hfree hY hb hc e' := by
  obtain ⟨k, hk⟩ := K.exists_belowHomotopy_rel hfree hY a b e
  obtain ⟨l, hl⟩ := K.exists_belowHomotopy_rel hfree hY b c e'
  have ht : ∀ t x, (k.trans l).atBase t x = a.baseMap x := by
    intro t x
    unfold BelowHomotopy.atBase BelowHomotopy.trans
    dsimp only
    rw [ContinuousMap.Homotopy.trans_apply]
    split_ifs
    exacts [hk _ x, (hl _ x).trans (DFunLike.congr_fun e x).symm]
  rw [T.relativeGamma_eq hfree hY ha hc (e.trans e') _ ht,
    T.relativeGamma_eq hfree hY ha hb e k hk, T.relativeGamma_eq hfree hY hb hc e' l hl,
    T.gamma_trans k l ha hb hc]

/-- **II(3.17).** Fix a `G`-map `a` on `Xₙ`, `n = m + 1`, which extends over `Xₙ₊₁`. The
assignment `[b] ↦ γ(a, b)` is a bijection from the `G`-homotopy classes relative to `A` of
extendable `G`-maps on `Xₙ` which agree with `a` on `A` onto `𝔥ⁿ_G(X, A; M)`. If the dimension of
`(X, A)` is at most `n`, every map on `Xₙ` is extendable. -/
theorem exists_classification (ha : a.Extendable) :
    ∃ Φ : a.ExtendableClasses ≃ K.componentCohomology ℤ N T.coeff (m + 1),
      ∀ b : {b : SkeletonGMap K (Y := Y) (m + 1) // b.baseMap = a.baseMap ∧ b.Extendable},
        Φ (Quotient.mk a.extendableSetoid b) =
          T.relativeGamma hfree hY ha b.2.2 b.2.1.symm := by
  have key (b c : {b : SkeletonGMap K (Y := Y) (m + 1) // b.baseMap = a.baseMap ∧ b.Extendable}) :
      T.relativeGamma hfree hY ha b.2.2 b.2.1.symm =
        T.relativeGamma hfree hY ha c.2.2 c.2.1.symm ↔ b.1.HomotopicRel c.1 := by
    have he := T.relativeGamma_add hfree hY ha b.2.2 c.2.2 b.2.1.symm (b.2.1.trans c.2.1.symm)
    rw [← T.relativeGamma_eq_zero_iff hfree hY b.2.2 c.2.2 (b.2.1.trans c.2.1.symm), he, eq_comm,
      add_eq_left]
  refine ⟨Equiv.ofBijective (Quotient.lift
    (fun b ↦ T.relativeGamma hfree hY ha b.2.2 b.2.1.symm) fun b c h ↦ (key b c).2 h)
    ⟨?_, fun v ↦ ?_⟩, fun _ ↦ rfl⟩
  · intro x y
    refine Quotient.inductionOn₂ x y ?_
    intro b c h
    exact Quotient.sound ((key b c).1 h)
  · let k := BelowHomotopy.constant (a := a) (b := a) (fun _ _ ↦ rfl)
    obtain ⟨b, hb, l, hb', he, hl⟩ := T.exists_gamma_eq (K.isotropy_eq_bot_of_free hfree _)
      (K.isotropy_eq_bot_of_free hfree _) k ha v
    have e : a.baseMap = b.baseMap :=
      ContinuousMap.ext fun x ↦ (hb _ (K.base_subset_skeletonLT _ x.2)).symm
    exact ⟨Quotient.mk a.extendableSetoid ⟨b, e.symm, hb'⟩,
      (T.relativeGamma_eq hfree hY ha hb' e l
        fun t x ↦ he (t, ⟨x.1, K.base_subset_skeletonLT _ x.2⟩)).trans hl⟩

end Free

end ObstructionTheory

end TopComb
