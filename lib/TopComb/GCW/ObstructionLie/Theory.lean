module

public import TopComb.GCW.ObstructionLie.CylinderMaps
public import TopComb.GCW.RealizationSequence

/-!
# Obstruction theories over the component group

T. tom Dieck, *Transformation Groups*, II(3.10)–(3.15), for a topological group `G` with a
path-connected normal subgroup `N` such that `G/N` is discrete. The arguments of the book which
lead from (3.11)–(3.14) to the exact sequence (3.10) and to the primary obstruction use only the
following data for a `G`-space `Y` and a degree `n`:

* a module over the group ring of `G/N`, the coefficients;
* for each `G`-map `a : Xₙ → Y` an obstruction cocycle of degree `n + 1`, which vanishes if and only
  if `a` extends over free cells of dimension `n + 1`;
* for each `G`-homotopy `k` between the restrictions of `a` and `b` to `Xₙ₋₁` a difference cochain
  `d(a, k, b)` of degree `n` with the properties (3.13) and (3.14).

`TopComb.ObstructionTheory` collects these data, and the consequences are proved here once. The two
constructions, with coefficients `Hₙ(Y)` and `πₙ(Y)`, are in
`TopComb.GCW.ObstructionLie.HomologyTheory` and `TopComb.GCW.ObstructionLie.HomotopyTheory`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Set Topology unitInterval

namespace TopComb

open RelGCWComplex RelGCWComplex.SkeletonGMap

variable {G : Type} [Group G] [TopologicalSpace G]

/-- Obstruction cocycles and difference cochains in degree `n` for equivariant maps into `Y`, with
coefficients in a module over the group ring of the component group `G/N`. -/
structure ObstructionTheory (N : Subgroup G) [N.Normal] [PathConnectedSpace N] (Y : Type)
    [TopologicalSpace Y] [MulAction G Y] (n : ℕ) where
  /-- The coefficients. -/
  coeff : Rep.{0} ℤ (G ⧸ N)
  /-- The obstruction cocycle of a `G`-map on `Xₙ`. -/
  cochain {X : Type} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] {C D : Set X}
    {K : RelGCWComplex.{0, 0} G C D} (a : SkeletonGMap K (Y := Y) n) :
    (K.componentChains ℤ N).X (n + 1) ⟶ coeff
  /-- The difference cochain of two `G`-maps on `Xₙ` and a `G`-homotopy on `Xₙ₋₁`. -/
  difference {X : Type} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] {C D : Set X}
    {K : RelGCWComplex.{0, 0} G C D} {a b : SkeletonGMap K (Y := Y) n} (k : a.BelowHomotopy b) :
    (K.componentChains ℤ N).X n ⟶ coeff
  /-- (3.12). -/
  d_cochain {X : Type} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] {C D : Set X}
    {K : RelGCWComplex.{0, 0} G C D} (a : SkeletonGMap K (Y := Y) n) :
    (K.componentChains ℤ N).d (n + 2) (n + 1) ≫ cochain a = 0
  /-- Naturality of the obstruction cocycle for cellular maps. -/
  cochain_precomp {X X' : Type} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
    [TopologicalSpace X'] [MulAction G X'] [ContinuousSMul G X'] {C D : Set X} {C' D' : Set X'}
    {K : RelGCWComplex.{0, 0} G C D} {K' : RelGCWComplex.{0, 0} G C' D'}
    (a : SkeletonGMap K (Y := Y) n) (f : CellularGMap K' K) :
    cochain (a.precomp f) = f.componentMapApp ℤ N (n + 1) ≫ cochain a
  /-- Naturality of the difference cochain for cellular maps. -/
  difference_precomp {X X' : Type} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
    [TopologicalSpace X'] [MulAction G X'] [ContinuousSMul G X'] {C D : Set X} {C' D' : Set X'}
    {K : RelGCWComplex.{0, 0} G C D} {K' : RelGCWComplex.{0, 0} G C' D'}
    {a b : SkeletonGMap K (Y := Y) n} (k : a.BelowHomotopy b) (f : CellularGMap K' K) :
    difference (k.precomp f) = f.componentMapApp ℤ N n ≫ difference k
  /-- (3.11), first half. -/
  cochain_eq_zero {X : Type} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
    {C D : Set X} {K : RelGCWComplex.{0, 0} G C D} {a : SkeletonGMap K (Y := Y) n}
    (ha : a.Extendable) : cochain a = 0
  /-- (3.11), second half. -/
  extendable {X : Type} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
    {C D : Set X} {K : RelGCWComplex.{0, 0} G C D} (hs : ∀ j, K.isotropy (n + 1) j = ⊥)
    {a : SkeletonGMap K (Y := Y) n} (ha : cochain a = 0) : a.Extendable
  /-- (3.14). -/
  d_difference {X : Type} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
    {C D : Set X} {K : RelGCWComplex.{0, 0} G C D} {a b : SkeletonGMap K (Y := Y) n}
    (k : a.BelowHomotopy b) :
    (K.componentChains ℤ N).d (n + 1) n ≫ difference k = cochain a - cochain b
  /-- (3.13)(i), for all homotopies which extend over `Xₙ`. -/
  difference_eq_zero {X : Type} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
    {C D : Set X} {K : RelGCWComplex.{0, 0} G C D} {a b : SkeletonGMap K (Y := Y) n}
    (k : a.BelowHomotopy b) (F : a.toFun.Homotopy b.toFun) (hG : a.IsEquivariant b F)
    (hF : k.Extends F) : difference k = 0
  /-- (3.13)(iii). -/
  difference_symm {X : Type} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
    {C D : Set X} {K : RelGCWComplex.{0, 0} G C D} {a b : SkeletonGMap K (Y := Y) n}
    (k : a.BelowHomotopy b) : difference k.symm = -difference k
  /-- (3.13)(ii). -/
  difference_trans {X : Type} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
    {C D : Set X} {K : RelGCWComplex.{0, 0} G C D} {a b c : SkeletonGMap K (Y := Y) n}
    (k : a.BelowHomotopy b) (l : b.BelowHomotopy c) :
    difference (k.trans l) = difference k + difference l
  /-- The difference cochain is the desuspended obstruction cocycle of the map defined by the two
  ends and the homotopy on the relative cylinder. The sign comes from the orientation of the
  suspension. -/
  difference_cylinder {X : Type} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
    {C D : Set X} {K : RelGCWComplex.{0, 0} G C D} {a b : SkeletonGMap K (Y := Y) n}
    (k : a.BelowHomotopy b) (f : SkeletonGMap K.cylinder (Y := Y) n) (hf : k.Traces f) :
    difference k = -((K.componentSuspensionIso ℤ N n).hom ≫ cochain f)
  /-- (3.13)(iv). -/
  realize [Nonempty Y] {X : Type} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
    {C D : Set X} {K : RelGCWComplex.{0, 0} G C D} (hn : ∀ j, K.isotropy n j = ⊥)
    {a b : SkeletonGMap K (Y := Y) n} (k : a.BelowHomotopy b)
    (c : (K.componentChains ℤ N).X n ⟶ coeff) :
    ∃ b' : SkeletonGMap K (Y := Y) n, b'.EqOnBelow b ∧
      ∃ k' : a.BelowHomotopy b', (∀ z, k'.homotopy z = k.homotopy z) ∧ difference k' = c

namespace ObstructionTheory

variable {N : Subgroup G} [N.Normal] [PathConnectedSpace N] {X : Type} [TopologicalSpace X]
  [MulAction G X] [ContinuousSMul G X] {C D : Set X} {K : RelGCWComplex.{0, 0} G C D}
  {Y : Type} [TopologicalSpace Y] [MulAction G Y] {n : ℕ} (T : ObstructionTheory N Y n)

/-! ### The obstruction class -/

/-- **The obstruction class** `c^{n+1}(a) ∈ 𝔥ⁿ⁺¹_G(X, A; M)` of a `G`-map `a : Xₙ → Y`. -/
def obstructionClass (a : SkeletonGMap K (Y := Y) n) :
    K.componentCohomology ℤ N T.coeff (n + 1) :=
  let L := K.componentCochains ℤ N T.coeff
  L.homologyπ (n + 1) (L.moduleCatCyclesMk (n := n + 1) (T.cochain a) (n + 2) (by simp)
    (T.d_cochain a))

/-- Two obstruction classes agree exactly when the cocycles differ by a coboundary. -/
theorem obstructionClass_eq_iff (a b : SkeletonGMap K (Y := Y) n) :
    T.obstructionClass a = T.obstructionClass b ↔
      ∃ c : (K.componentChains ℤ N).X n ⟶ T.coeff,
        (K.componentChains ℤ N).d (n + 1) n ≫ c = T.cochain a - T.cochain b := by
  unfold obstructionClass
  dsimp only
  erw [HomologicalComplex.moduleCat_homologyπ_eq_iff _ (CochainComplex.prev_nat_succ n),
    HomologicalComplex.iCycles_moduleCatCyclesMk, HomologicalComplex.iCycles_moduleCatCyclesMk]
  rfl

/-- The obstruction class vanishes exactly when the cocycle is a coboundary. -/
theorem obstructionClass_eq_zero_iff_coboundary (a : SkeletonGMap K (Y := Y) n) :
    T.obstructionClass a = 0 ↔ ∃ c : (K.componentChains ℤ N).X n ⟶ T.coeff,
      (K.componentChains ℤ N).d (n + 1) n ≫ c = T.cochain a := by
  let L := K.componentCochains ℤ N T.coeff
  unfold obstructionClass
  dsimp only
  erw [← map_zero (L.homologyπ (n + 1)).hom, L.moduleCat_homologyπ_eq_iff
    (CochainComplex.prev_nat_succ n), L.iCycles_moduleCatCyclesMk, map_zero, sub_zero]
  rfl

/-- The obstruction class depends only on the `G`-homotopy class of the restriction to `Xₙ₋₁`. -/
theorem obstructionClass_eq_of_belowHomotopy {a b : SkeletonGMap K (Y := Y) n}
    (k : a.BelowHomotopy b) : T.obstructionClass a = T.obstructionClass b :=
  (T.obstructionClass_eq_iff a b).2 ⟨T.difference k, T.d_difference k⟩

omit [ContinuousSMul G X] in
/-- The restriction of a `G`-map on the next skeleton is extendable. -/
theorem restrictSucc_extendable (b : SkeletonGMap K (Y := Y) (n + 1)) :
    b.restrictSucc.Extendable := ⟨b, fun _ ↦ rfl⟩

/-- The obstruction class of the restriction of a map on `Xₙ₊₁` vanishes. -/
theorem obstructionClass_restrictSucc (b : SkeletonGMap K (Y := Y) (n + 1)) :
    T.obstructionClass b.restrictSucc = 0 :=
  (T.obstructionClass_eq_zero_iff_coboundary _).2
    ⟨0, comp_zero.trans (T.cochain_eq_zero (restrictSucc_extendable b)).symm⟩

/-- **Naturality of the obstruction class** for cellular `G`-maps. -/
theorem obstructionClass_precomp {X' : Type} [TopologicalSpace X'] [MulAction G X']
    [ContinuousSMul G X'] {C' D' : Set X'} {K' : RelGCWComplex.{0, 0} G C' D'}
    (a : SkeletonGMap K (Y := Y) n) (f : CellularGMap K' K) :
    f.componentCohomologyMap ℤ N T.coeff (n + 1) (T.obstructionClass a) =
      T.obstructionClass (a.precomp f) := by
  unfold CellularGMap.componentCohomologyMap obstructionClass
  dsimp only
  erw [← ModuleCat.comp_apply, HomologicalComplex.homologyπ_naturality, ModuleCat.comp_apply]
  congr 1
  apply HomologicalComplex.moduleCat_iCycles_injective
  erw [HomologicalComplex.moduleCat_iCycles_cyclesMap_apply,
    HomologicalComplex.iCycles_moduleCatCyclesMk, HomologicalComplex.iCycles_moduleCatCyclesMk]
  exact (T.cochain_precomp a f).symm

/-! ### The exact sequence (3.10) -/

section Exact

/-- **II(3.11).** A `G`-map on `Xₙ` extends over free cells of dimension `n + 1` if and only if its
obstruction cocycle vanishes. -/
theorem cochain_eq_zero_iff (hs : ∀ j, K.isotropy (n + 1) j = ⊥)
    (a : SkeletonGMap K (Y := Y) n) : T.cochain a = 0 ↔ a.Extendable :=
  ⟨T.extendable hs, T.cochain_eq_zero⟩

/-- **II(3.10), representatives.** The obstruction class of `a` vanishes if and only if the
restriction of `a` to `Xₙ₋₁` extends over `Xₙ₊₁`. -/
theorem obstructionClass_eq_zero_iff [Nonempty Y] (hs : ∀ j, K.isotropy (n + 1) j = ⊥)
    (hn : ∀ j, K.isotropy n j = ⊥) (a : SkeletonGMap K (Y := Y) n) :
    T.obstructionClass a = 0 ↔
      ∃ b : SkeletonGMap K (Y := Y) (n + 1), a.EqOnBelow b.restrictSucc := by
  constructor
  · intro h
    obtain ⟨c, hc⟩ := (T.obstructionClass_eq_zero_iff_coboundary a).1 h
    obtain ⟨a', e, k', -, hd⟩ :=
      T.realize hn (BelowHomotopy.constant (a := a) (b := a) fun _ _ ↦ rfl) c
    have h₀ : T.cochain a' = 0 := by
      have ht := T.d_difference k'
      rw [hd, hc] at ht
      exact sub_eq_self.mp ht.symm
    obtain ⟨b, hb⟩ := T.extendable hs h₀
    exact ⟨b, fun x hx ↦ (e x hx).symm.trans
      (hb ⟨x, K.skeletonLT_subset_succ n hx⟩).symm⟩
  · rintro ⟨b, he⟩
    exact (T.obstructionClass_eq_of_belowHomotopy (.constant he)).trans
      (T.obstructionClass_restrictSucc b)

/-- The obstruction on the image of the restriction from `Xₙ` to `Xₙ₋₁`. -/
def onImage : K.RestrictionImage Y n → K.componentCohomology ℤ N T.coeff (n + 1) :=
  Quotient.lift T.obstructionClass fun _ _ ⟨k⟩ ↦ T.obstructionClass_eq_of_belowHomotopy k

/-- **II(3.10)** for classes of restrictions to `Xₙ₋₁`. -/
theorem onImage_exact [Nonempty Y] (hs : ∀ j, K.isotropy (n + 1) j = ⊥)
    (hn : ∀ j, K.isotropy n j = ⊥) (q : K.RestrictionImage Y n) :
    T.onImage q = 0 ↔ ∃ b : SkeletonGMap K (Y := Y) (n + 1), K.restrictClass b = q := by
  constructor
  · induction q using Quotient.inductionOn with
    | _ a =>
      intro h
      obtain ⟨b, e⟩ := (T.obstructionClass_eq_zero_iff hs hn a).1 h
      exact ⟨b, Eq.symm (Quotient.sound (show Nonempty (a.BelowHomotopy b.restrictSucc)
        from ⟨.constant e⟩))⟩
  · rintro ⟨b, rfl⟩
    exact T.obstructionClass_restrictSucc b

variable {m : ℕ} (T : ObstructionTheory N Y (m + 1))

/-- The map `c^{n+1} : Im([Xₙ, Y]_G → [Xₙ₋₁, Y]_G) → 𝔥ⁿ⁺¹_G(X, A; M)`, for `n = m + 1`. -/
def onRange : range (K.skeletalRestriction Y m) → K.componentCohomology ℤ N T.coeff (m + 2) :=
  fun q ↦ T.onImage ((K.restrictionRangeEquiv Y m).symm q)

/-- The value on the restriction of a `G`-map is its obstruction class. -/
theorem onRange_restriction (a : SkeletonGMap K (Y := Y) (m + 1)) :
    T.onRange ⟨Quotient.mk (K.skeletalSetoid Y m) a.restrictSucc,
      Quotient.mk (K.skeletalSetoid Y (m + 1)) a, rfl⟩ = T.obstructionClass a := by
  change T.onImage ((K.restrictionRangeEquiv Y m).symm ((K.restrictionRangeEquiv Y m)
    (Quotient.mk (K.belowSetoid Y (m + 1)) a))) = _
  rw [Equiv.symm_apply_apply]
  rfl

/-- **II(3.10).** The sequence
`[Xₙ₊₁, Y]_G → Im([Xₙ, Y]_G → [Xₙ₋₁, Y]_G) → 𝔥ⁿ⁺¹_G(X, A; M)` is exact, for `n = m + 1`. -/
theorem onRange_exact [Nonempty Y] (hs : ∀ j, K.isotropy (m + 2) j = ⊥)
    (hn : ∀ j, K.isotropy (m + 1) j = ⊥) (q : range (K.skeletalRestriction Y m)) :
    T.onRange q = 0 ↔ q ∈ range (K.restrictionToRange Y m) := by
  unfold onRange
  rw [T.onImage_exact hs hn]
  constructor
  · rintro ⟨b, hb⟩
    exact ⟨Quotient.mk _ b, (K.restrictionRangeEquiv Y m).eq_symm_apply.mp hb⟩
  · rintro ⟨y, rfl⟩
    refine Quotient.inductionOn y ?_
    intro b
    exact ⟨b, (K.restrictionRangeEquiv Y m).eq_symm_apply.mpr rfl⟩

end Exact

/-! ### The primary obstruction -/

section Primary

variable [ContinuousSMul G Y] [Nonempty Y]
  (hfree : ∀ x ∈ C, x ∉ D → MulAction.stabilizer G x = ⊥)
  (hY : ∀ k < n, ∀ y : Y, Subsingleton (HomotopyGroup (Fin k) Y y))

variable (K) in
/-- **The primary obstruction** `γ[f] ∈ 𝔥ⁿ⁺¹_G(X, A; M)` to extending a `G`-map `f : A → Y`. -/
def primaryObstruction (f : C(D, Y))
    (hf : ∀ (γ : G) (x : D), f ⟨γ • x.1, K.smul_mem_base γ x.2⟩ = γ • f x) :
    K.componentCohomology ℤ N T.coeff (n + 1) :=
  T.obstructionClass (K.exists_skeletal_extension hfree hY f hf).choose

/-- Any extension over `Xₙ` computes the primary obstruction. -/
theorem primaryObstruction_eq (f : C(D, Y))
    (hf : ∀ (γ : G) (x : D), f ⟨γ • x.1, K.smul_mem_base γ x.2⟩ = γ • f x)
    (a : SkeletonGMap K (Y := Y) n) (ha : a.baseMap = f) :
    T.primaryObstruction K hfree hY f hf = T.obstructionClass a := by
  let E := K.exists_skeletal_extension hfree hY f hf
  obtain ⟨k, -⟩ := K.exists_belowHomotopy_rel hfree hY E.choose a (E.choose_spec.trans ha.symm)
  exact T.obstructionClass_eq_of_belowHomotopy k

/-- The primary obstruction depends only on the `G`-homotopy class of `f`. -/
theorem primaryObstruction_eq_of_homotopy (f g : C(D, Y))
    (hf : ∀ (γ : G) (x : D), f ⟨γ • x.1, K.smul_mem_base γ x.2⟩ = γ • f x)
    (hg : ∀ (γ : G) (x : D), g ⟨γ • x.1, K.smul_mem_base γ x.2⟩ = γ • g x)
    (H : f.Homotopy g) (hG : ∀ (γ : G) (t : I) (x : D),
      H (t, ⟨γ • x.1, K.smul_mem_base γ x.2⟩) = γ • H (t, x)) :
    T.primaryObstruction K hfree hY f hf = T.primaryObstruction K hfree hY g hg := by
  obtain ⟨a, rfl⟩ := K.exists_skeletal_extension hfree hY f hf
  obtain ⟨b, rfl⟩ := K.exists_skeletal_extension hfree hY g hg
  obtain ⟨k, -⟩ := K.exists_belowHomotopy hfree hY a b H hG
  rw [T.primaryObstruction_eq hfree hY _ hf a rfl, T.primaryObstruction_eq hfree hY _ hg b rfl]
  exact T.obstructionClass_eq_of_belowHomotopy k

/-- **The primary obstruction sequence, p. 119–120.** The primary obstruction vanishes if and only
if the `G`-map on `A` extends over `Xₙ₊₁`. -/
theorem primaryObstruction_eq_zero_iff (f : C(D, Y))
    (hf : ∀ (γ : G) (x : D), f ⟨γ • x.1, K.smul_mem_base γ x.2⟩ = γ • f x) :
    T.primaryObstruction K hfree hY f hf = 0 ↔
      ∃ b : SkeletonGMap K (Y := Y) (n + 1), b.baseMap = f := by
  constructor
  · intro h
    obtain ⟨a, rfl⟩ := K.exists_skeletal_extension hfree hY f hf
    rw [T.primaryObstruction_eq hfree hY _ hf a rfl] at h
    obtain ⟨b, e⟩ := (T.obstructionClass_eq_zero_iff
      (K.isotropy_eq_bot_of_free hfree _) (K.isotropy_eq_bot_of_free hfree _) a).1 h
    exact ⟨b, ContinuousMap.ext fun x ↦ (e _ (K.base_subset_skeletonLT _ x.2)).symm⟩
  · rintro ⟨b, hb⟩
    exact (T.primaryObstruction_eq hfree hY _ hf b.restrictSucc hb).trans
      (T.obstructionClass_restrictSucc b)

end Primary

end ObstructionTheory

end TopComb
