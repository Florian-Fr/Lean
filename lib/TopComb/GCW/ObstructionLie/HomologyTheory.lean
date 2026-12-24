module

public import TopComb.GCW.ObstructionLie.PairHomomorphisms
public import TopComb.GCW.ObstructionLie.RepresentativeDisks
public import TopComb.GCW.ObstructionLie.Classification
public import TopComb.EquivariantHopf.CircleTargets.HurewiczTarget
public import TopComb.GCW.RealizationNaturality

/-!
# Obstruction theory with homology coefficients over the component group

T. tom Dieck, *Transformation Groups*, II(3.10)–(3.17), for a topological group `G`, a
path-connected normal subgroup `N` with discrete quotient, and coefficients `Hₙ(Y; ℤ)`.

* The action of `G` on `Hₙ(Y; ℤ)` factors through `G/N`, because translations by elements of a
  path are homotopic (`TopComb.homologyCoefficients`).
* For a `G`-map `a : Xₙ → Y` the obstruction cocycle is
  `Hₙ₊₁(Xₙ₊₁, Xₙ) → Hₙ(Xₙ) → Hₙ(Y)` (`TopComb.HomologyObstruction.cochain`). For a `G`-homotopy
  `k` on `Xₙ₋₁` the difference cochain is the difference of the chain maps of `a`, transported along
  `k`, and of `b` (`TopComb.HomologyObstruction.difference`).
* If `Y` is a `TopComb.HurewiczTarget` in degree `n ≥ 1`, for example `(n - 1)`-connected and
  `n ≥ 2`, or path connected with commutative fundamental group and `n = 1`, these data form an
  obstruction theory (`TopComb.HurewiczTarget.obstructionTheory`).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Set Topology unitInterval TauCeti

namespace TopComb

open RelGCWComplex RelGCWComplex.SkeletonGMap RelGCWComplex.PairDifference

/-! ### Coefficients -/

section Coefficients

variable {G : Type} [Group G] [TopologicalSpace G] (N : Subgroup G) [N.Normal]
  [PathConnectedSpace N] (Y : Type) [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]

omit [N.Normal] in
/-- Elements of `N` act trivially on the homology of a `G`-space. -/
theorem homologyRep_eq_one (n : ℕ) (g : G) (hg : g ∈ N) : (homologyRep G ℤ Y n).ρ g = 1 := by
  let p : Path g 1 := ((PathConnectedSpace.somePath (⟨g, hg⟩ : N) 1).map continuous_subtype_val)
  let F : TopCat.Homotopy (smulTop G Y g) (smulTop G Y 1) := {
    toFun := fun z ↦ p z.1 • z.2
    continuous_toFun := (p.continuous.comp continuous_fst).smul continuous_snd
    map_zero_left := fun y ↦ congrArg (· • y) p.source
    map_one_left := fun y ↦ congrArg (· • y) p.target }
  rw [← map_one (homologyRep G ℤ Y n).ρ]
  exact congrArg ModuleCat.Hom.hom
    ((F.toSSet.chainComplexMap (ModuleCat.of ℤ ℤ)).homologyMap_eq n)

/-- **The coefficients** `Hₙ(Y; ℤ)` as a module over the group ring of `G/N`. -/
def homologyCoefficients (n : ℕ) : Rep.{0} ℤ (G ⧸ N) :=
  Rep.of (QuotientGroup.lift N (homologyRep G ℤ Y n).ρ (homologyRep_eq_one N Y n))

/-- The coset of `g` acts on the homology of `Y` by the translation with `g`. -/
theorem homologyCoefficients_ρ (n : ℕ) (g : G) :
    (homologyCoefficients N Y n).ρ (g : G ⧸ N) =
      (SSet.homologyMap (TopCat.toSSet.map (smulTop G Y g)) (ModuleCat.of ℤ ℤ) n).hom := rfl

variable {Y} in
/-- A `G`-map induces a homomorphism of coefficient modules. -/
def homologyCoefficientsMap {Y' : Type} [TopologicalSpace Y'] [MulAction G Y'] [ContinuousSMul G Y']
    (f : C(Y, Y')) (hf : ∀ (g : G) y, f (g • y) = g • f y) (n : ℕ) :
    homologyCoefficients N Y n ⟶ homologyCoefficients N Y' n :=
  Rep.ofHom {
    toLinearMap := (homologyRepMap ℤ f hf n).hom.toLinearMap
    isIntertwining' := fun q ↦ by
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      exact (homologyRepMap ℤ f hf n).hom.isIntertwining' g }

end Coefficients

namespace HomologyObstruction

variable {G X : Type} [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]
  [ContinuousSMul G X] {C D : Set X} {K : RelGCWComplex.{0, 0} G C D} {Y : Type}
  [TopologicalSpace Y] [MulAction G Y] {n : ℕ} {a b c d : SkeletonGMap K (Y := Y) n}

/-! ### Homomorphisms on the skeletal pairs -/

/-- The homomorphism `Hₙ₊₁(Xₙ₊₁, Xₙ) → Hₙ(Xₙ) → Hₙ(Y)` of a map on `Xₙ`. -/
def cochainHom (a : SkeletonGMap K (Y := Y) n) : K.skeletalModule ℤ (n + 1) ⟶
    (TopCat.toSSet.obj (TopCat.of Y)).homology (ModuleCat.of ℤ ℤ) n :=
  boundaryHom (K.filteredPair (n + 1)) a.toHom n

/-- The homomorphism `Hₙ(Xₙ, Xₙ₋₁) → Hₙ(Y)` of two maps which agree on `Xₙ₋₁`. -/
def constantHom (a b : SkeletonGMap K (Y := Y) n) (e : a.EqOnBelow b) :
    K.skeletalModule ℤ n ⟶ (TopCat.toSSet.obj (TopCat.of Y)).homology (ModuleCat.of ℤ ℤ) n :=
  differenceMap (K.filteredPair n) a.toHom b.toHom e.comp_eq n

omit [ContinuousSMul G X] in
/-- The differential of the cellular complex through the homology of the skeleton. -/
theorem skeletalBoundary_eq_comp (n : ℕ) : K.skeletalBoundary ℤ n =
    subspaceBoundary (K.filteredPair (n + 1)) n ≫
      SSet.homologyMap (TopCat.toSSet.map (𝟙 (K.filteredPair n).fst)) (ModuleCat.of ℤ ℤ) n ≫
        ambientProjection (K.filteredPair n) n := by
  rw [CategoryTheory.Functor.map_id, SSet.homologyMap_id]
  erw [Category.id_comp]
  rfl

omit [ContinuousSMul G X] in
/-- The obstruction homomorphism vanishes on boundaries. -/
theorem skeletalBoundary_cochainHom (a : SkeletonGMap K (Y := Y) n) :
    K.skeletalBoundary ℤ (n + 1) ≫ cochainHom a = 0 := by
  have h := ambientProjection_boundaryHom (P := K.filteredPair (n + 1)) a.toHom n
  have h' : K.skeletalBoundary ℤ (n + 1) = subspaceBoundary (K.filteredPair (n + 2)) (n + 1) ≫
    ambientProjection (K.filteredPair (n + 1)) (n + 1) := rfl
  rw [h']
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h).trans comp_zero)

omit [ContinuousSMul G X] in
/-- The homomorphism on `Hₙ₊₁(Xₙ₊₁, Xₙ)` vanishes for a map which extends to `Xₙ₊₁`. -/
theorem cochainHom_eq_zero (ha : a.Extendable) : cochainHom a = 0 := by
  obtain ⟨b, hb⟩ := ha
  have hfac : a.toHom = (K.filteredPair (n + 1)).map ≫ b.toHom := by
    ext x
    exact (hb _).symm
  exact (congrArg (boundaryHom (K.filteredPair (n + 1)) · n) hfac).trans
    (boundaryHom_extends (P := K.filteredPair (n + 1)) b.toHom n)

omit [ContinuousSMul G X] in
/-- Homotopic maps on `Xₙ` give the same homomorphism on `Hₙ₊₁(Xₙ₊₁, Xₙ)`. -/
theorem cochainHom_eq_of_homotopy (H : a.toFun.Homotopy b.toFun) :
    cochainHom a = cochainHom b :=
  boundaryHom_homotopy (P := K.filteredPair (n + 1)) H n

omit [ContinuousSMul G X] in
/-- The boundary followed by the difference of maps which agree on `Xₙ₋₁` is the difference of the
obstruction homomorphisms. -/
theorem skeletalBoundary_constantHom (e : a.EqOnBelow b) :
    K.skeletalBoundary ℤ n ≫ constantHom a b e = cochainHom a - cochainHom b := by
  rw [skeletalBoundary_eq_comp]
  exact boundary_differenceMap (P := K.filteredPair n) (Q := K.filteredPair (n + 1)) (𝟙 _)
    a.toHom b.toHom e.comp_eq n

omit [ContinuousSMul G X] in
/-- Differences of maps which agree on `Xₙ₋₁` are additive. -/
theorem constantHom_add (hab : a.EqOnBelow b) (hbc : b.EqOnBelow c) (hac : a.EqOnBelow c) :
    constantHom a b hab + constantHom b c hbc = constantHom a c hac :=
  differenceMap_add (P := K.filteredPair n) a.toHom b.toHom c.toHom hab.comp_eq hbc.comp_eq n

omit [ContinuousSMul G X] in
/-- The difference of a map with itself vanishes. -/
theorem constantHom_self (a : SkeletonGMap K (Y := Y) n) :
    constantHom a a (fun _ _ ↦ rfl) = 0 :=
  differenceMap_self (P := K.filteredPair n) a.toHom n

omit [ContinuousSMul G X] in
/-- The difference of maps which agree on `Xₙ₋₁` is invariant under homotopies which agree on
`Xₙ₋₁`. -/
theorem constantHom_transport (hab : a.EqOnBelow b) (hcd : c.EqOnBelow d)
    (F : a.toFun.Homotopy c.toFun) (H : b.toFun.Homotopy d.toFun)
    (h : ∀ (t : I) (x : K.skeletonLT n), F (t, ⟨x.1, K.skeletonLT_subset_succ n x.2⟩) =
      H (t, ⟨x.1, K.skeletonLT_subset_succ n x.2⟩)) :
    constantHom a b hab = constantHom c d hcd :=
  PairDifference.transport (K.filteredPair n) a.toHom b.toHom c.toHom d.toHom hab.comp_eq
    hcd.comp_eq F H h n

section Precomp

variable {X' : Type} [TopologicalSpace X'] [MulAction G X'] [ContinuousSMul G X']
  {C' D' : Set X'} {K' : RelGCWComplex.{0, 0} G C' D'}

omit [ContinuousSMul G X] in
/-- Naturality of the obstruction homomorphism in the relative complex. -/
theorem cochainHom_precomp (a : SkeletonGMap K (Y := Y) n) (f : CellularGMap K' K) :
    cochainHom (a.precomp f) =
      TopPair.singularHomologyMap (f.onFiltration (n + 1)) (ModuleCat.of ℤ ℤ) (n + 1) ≫
        cochainHom a :=
  (boundaryHom_precomp (f.onFiltration (n + 1)) a.toHom n).symm

omit [ContinuousSMul G X] in
/-- Naturality in the relative complex of the difference of maps which agree on `Xₙ₋₁`. -/
theorem constantHom_precomp (e : a.EqOnBelow b) (f : CellularGMap K' K) :
    constantHom (a.precomp f) (b.precomp f) (e.precomp f) =
      TopPair.singularHomologyMap (f.onFiltration n) (ModuleCat.of ℤ ℤ) n ≫ constantHom a b e :=
  (differenceMap_precomp (f.onFiltration n) a.toHom b.toHom e.comp_eq (e.precomp f).comp_eq
    n).symm

end Precomp

section Postcomp

variable {Y' : Type} [TopologicalSpace Y'] [MulAction G Y'] (f : C(Y, Y'))
  (hf : ∀ (γ : G) y, f (γ • y) = γ • f y)

omit [ContinuousSMul G X] in
/-- Naturality of the obstruction homomorphism in the target. -/
theorem cochainHom_postcomp (a : SkeletonGMap K (Y := Y) n) :
    cochainHom (postcomp K a f hf) = cochainHom a ≫
      SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom f)) (ModuleCat.of ℤ ℤ) n :=
  boundaryHom_postcomp (P := K.filteredPair (n + 1)) a.toHom (TopCat.ofHom f) n

omit [ContinuousSMul G X] in
/-- Naturality in the target of the difference of maps which agree on `Xₙ₋₁`. -/
theorem constantHom_postcomp (e : a.EqOnBelow b) :
    constantHom (postcomp K a f hf) (postcomp K b f hf) (e.postcomp f hf) =
      constantHom a b e ≫
        SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom f)) (ModuleCat.of ℤ ℤ) n :=
  differenceMap_postcomp (P := K.filteredPair n) a.toHom b.toHom (TopCat.ofHom f) e.comp_eq
    (e.postcomp f hf).comp_eq n

end Postcomp

section Shift

variable [ContinuousConstSMul G Y]

/-- A translation on `Xₙ` followed by a `G`-map is the `G`-map followed by the translation on `Y`.
-/
theorem shift_toHom (a : SkeletonGMap K (Y := Y) n) (g : G) :
    TopPair.Hom.fst (K.shiftPair n g) ≫ a.toHom = a.toHom ≫ smulTop G Y g := by
  rw [shiftPair_fst]
  ext x
  exact a.map_smul g x

/-- The obstruction homomorphism commutes with the translations. -/
theorem cochainHom_shift (a : SkeletonGMap K (Y := Y) n) (g : G) :
    TopPair.singularHomologyMap (K.shiftPair (n + 1) g) (ModuleCat.of ℤ ℤ) (n + 1) ≫
        cochainHom a = cochainHom a ≫
      SSet.homologyMap (TopCat.toSSet.map (smulTop G Y g)) (ModuleCat.of ℤ ℤ) n := by
  refine (boundaryHom_precomp (K.shiftPair (n + 1) g) a.toHom n).trans (Eq.trans ?_
    (boundaryHom_postcomp (P := K.filteredPair (n + 1)) a.toHom (smulTop G Y g) n))
  refine congrArg (boundaryHom (K.filteredPair (n + 1)) · n) ?_
  rw [K.shiftPair_snd]
  exact shift_toHom a g

/-- The difference of maps which agree on `Xₙ₋₁` commutes with the translations. -/
theorem constantHom_shift (e : a.EqOnBelow b) (g : G) :
    TopPair.singularHomologyMap (K.shiftPair n g) (ModuleCat.of ℤ ℤ) n ≫ constantHom a b e =
      constantHom a b e ≫
        SSet.homologyMap (TopCat.toSSet.map (smulTop G Y g)) (ModuleCat.of ℤ ℤ) n := by
  have h₂ : (K.filteredPair n).map ≫ a.toHom ≫ smulTop G Y g =
      (K.filteredPair n).map ≫ b.toHom ≫ smulTop G Y g := by
    ext x
    exact congrArg (g • ·) (e x.1 x.2)
  refine Eq.trans ?_ (differenceMap_postcomp (P := K.filteredPair n) a.toHom b.toHom
    (smulTop G Y g) e.comp_eq h₂ n)
  exact precomp_homology ℤ (K.shiftPair n g) a.toHom b.toHom e.comp_eq _ _ h₂
    (shift_toHom a g) (shift_toHom b g) n

end Shift

/-! ### Arbitrary homotopies -/

section Difference

variable [ContinuousSMul G Y]

/-- The difference homomorphism of a homotopy `k` on `Xₙ₋₁`: transport `a` along `k` and compare
with `b`. -/
def differenceHom (k : a.BelowHomotopy b) :
    K.skeletalModule ℤ n ⟶ (TopCat.toSSet.obj (TopCat.of Y)).homology (ModuleCat.of ℤ ℤ) n :=
  let E := k.exists_lift (c := a) (fun _ _ ↦ rfl)
  constantHom E.choose b E.choose_spec.1

/-- Every extension of the homotopy computes the difference. -/
theorem differenceHom_eq (k : a.BelowHomotopy b) (h : c.EqOnBelow b)
    (F : a.toFun.Homotopy c.toFun) (hF : k.Extends F) :
    differenceHom k = constantHom c b h := by
  let E := k.exists_lift (c := a) (fun _ _ ↦ rfl)
  obtain ⟨H, hH, -⟩ := E.choose_spec.2
  have he : E.choose.EqOnBelow c := fun x hx ↦ (E.choose_spec.1 x hx).trans (h x hx).symm
  have e := constantHom_transport (a := a) (b := a) (fun _ _ ↦ rfl) he H F
    fun t x ↦ (hH t x).trans (hF t x).symm
  change constantHom E.choose b E.choose_spec.1 = _
  rw [← constantHom_add he h, ← e, constantHom_self, zero_add]

/-- The difference homomorphism vanishes if the homotopy on `Xₙ₋₁` extends to `Xₙ`. -/
theorem differenceHom_eq_zero (k : a.BelowHomotopy b) (F : a.toFun.Homotopy b.toFun)
    (hF : k.Extends F) : differenceHom k = 0 :=
  (differenceHom_eq k (c := b) (fun _ _ ↦ rfl) F hF).trans (constantHom_self b)

/-- The difference homomorphism of the reversed homotopy is the negative. -/
theorem differenceHom_symm (k : a.BelowHomotopy b) : differenceHom k.symm = -differenceHom k := by
  obtain ⟨f, hfb, F, hF, -⟩ := k.exists_lift (c := a) (fun _ _ ↦ rfl)
  obtain ⟨g, hga, H, hH, -⟩ := k.symm.exists_lift (c := b) (fun _ _ ↦ rfl)
  have hag : a.EqOnBelow g := fun x hx ↦ (hga x hx).symm
  have e := constantHom_transport hfb hag F.symm H
    fun t x ↦ (hF (unitInterval.symm t) x).trans (hH t x).symm
  rw [differenceHom_eq k.symm hga H hH, differenceHom_eq k hfb F hF, e]
  exact eq_neg_of_add_eq_zero_left
    ((constantHom_add hga hag (fun _ _ ↦ rfl)).trans (constantHom_self g))

/-- The difference homomorphism is additive for the concatenation of homotopies. -/
theorem differenceHom_trans (k : a.BelowHomotopy b) (l : b.BelowHomotopy c) :
    differenceHom (k.trans l) = differenceHom k + differenceHom l := by
  obtain ⟨f, hfb, F, hF, -⟩ := k.exists_lift (c := a) (fun _ _ ↦ rfl)
  obtain ⟨g, hgc, H, hH, -⟩ := l.exists_lift (c := b) (fun _ _ ↦ rfl)
  obtain ⟨p, hpc, P, hP, -⟩ := l.exists_lift hfb
  have hpg : p.EqOnBelow g := fun x hx ↦ (hpc x hx).trans (hgc x hx).symm
  have e := constantHom_transport hfb hpg P H fun t x ↦ (hP t x).trans (hH t x).symm
  have he : (k.trans l).Extends (F.trans P) := by
    intro t x
    change (F.trans P) _ = (k.homotopy.trans l.homotopy) _
    rw [ContinuousMap.Homotopy.trans_apply, ContinuousMap.Homotopy.trans_apply]
    split_ifs
    exacts [hF _ x, hP _ x]
  rw [differenceHom_eq (k.trans l) hpc (F.trans P) he, differenceHom_eq k hfb F hF,
    differenceHom_eq l hgc H hH, e, constantHom_add hpg hgc hpc]

/-- The boundary followed by the difference homomorphism is the difference of the obstruction
homomorphisms. -/
theorem skeletalBoundary_differenceHom (k : a.BelowHomotopy b) :
    K.skeletalBoundary ℤ n ≫ differenceHom k = cochainHom a - cochainHom b := by
  obtain ⟨f, hfb, F, hF, -⟩ := k.exists_lift (c := a) (fun _ _ ↦ rfl)
  rw [differenceHom_eq k hfb F hF, skeletalBoundary_constantHom, cochainHom_eq_of_homotopy F]

/-- Naturality of the difference homomorphism in the relative complex. -/
theorem differenceHom_precomp {X' : Type} [TopologicalSpace X'] [MulAction G X']
    [ContinuousSMul G X'] {C' D' : Set X'} {K' : RelGCWComplex.{0, 0} G C' D'}
    (k : a.BelowHomotopy b) (f : CellularGMap K' K) :
    differenceHom (k.precomp f) =
      TopPair.singularHomologyMap (f.onFiltration n) (ModuleCat.of ℤ ℤ) n ≫ differenceHom k := by
  obtain ⟨g, e, H, hH, -⟩ := k.exists_lift (c := a) (fun _ _ ↦ rfl)
  let F := H.compContinuousMap (f.onSkeletonLT (n + 1))
  have he : (k.precomp f).Extends F := fun t x ↦ hH t (f.onSkeletonLT n x)
  rw [differenceHom_eq (k.precomp f) (e.precomp f) F he, differenceHom_eq k e H hH,
    constantHom_precomp]

/-- Naturality of the difference homomorphism in the target. -/
theorem differenceHom_postcomp {Y' : Type} [TopologicalSpace Y'] [MulAction G Y']
    [ContinuousSMul G Y'] (k : a.BelowHomotopy b) (f : C(Y, Y'))
    (hf : ∀ (γ : G) y, f (γ • y) = γ • f y) :
    differenceHom (k.postcomp f hf) = differenceHom k ≫
      SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom f)) (ModuleCat.of ℤ ℤ) n := by
  obtain ⟨g, e, H, hH, -⟩ := k.exists_lift (c := a) (fun _ _ ↦ rfl)
  let F := (ContinuousMap.Homotopy.refl f).comp H
  have he : (k.postcomp f hf).Extends F := fun t x ↦ congrArg f (hH t x)
  rw [differenceHom_eq (k.postcomp f hf) (e.postcomp f hf) F he, differenceHom_eq k e H hH,
    constantHom_postcomp]

/-- The difference is the negative of the desuspended obstruction on the relative cylinder. -/
theorem differenceHom_cylinder (k : a.BelowHomotopy b)
    (f : SkeletonGMap K.cylinder (Y := Y) n) (hf : k.Traces f) :
    differenceHom k = -(K.skeletalSuspension ℤ n ≫ cochainHom f) := by
  obtain ⟨g, hgb, F, hF, -⟩ := k.exists_lift (c := a) (fun _ _ ↦ rfl)
  let Q := K.lowerStage n
  let H : (RelativeSuspension.pair Q).snd ⟶ TopCat.of Y :=
    TopPair.Hom.snd (K.cylinderInclusion n) ≫ f.toHom
  let L : (RelativeSuspension.pair Q).fst ⟶ TopCat.of Y := TopCat.ofHom F.toContinuousMap
  have he : (TauCeti.TopTriple.innerPair.obj (RelativeSuspension.triple Q)).map ≫
      (RelativeSuspension.pair Q).map ≫ L =
        (TauCeti.TopTriple.innerPair.obj (RelativeSuspension.triple Q)).map ≫ H := by
    ext z
    rcases z with ⟨⟨t, x⟩, ht | hx⟩
    · change t = 0 at ht
      subst t
      exact (F.map_zero_left _).trans (hf.bot x).symm
    · exact (hF t ⟨x.1, hx⟩).trans (hf.side t ⟨x.1, hx⟩).symm
  have et : TopPair.Hom.fst ((K.lowerStageIso n).inv ≫ RelativeSuspension.topInner Q) =
      RelativeSuspension.topBase Q := by
    erw [TopPair.Hom.fst_comp, K.lowerStageIso_inv_fst, Category.id_comp]
    rfl
  have ep := precomp_homology ℤ ((K.lowerStageIso n).inv ≫ RelativeSuspension.topInner Q)
    ((RelativeSuspension.pair Q).map ≫ L) H he g.toHom b.toHom hgb.comp_eq
    (by rw [et]; ext x; exact F.map_one_left _) (by rw [et]; ext x; exact hf.top x) n
  rw [TopPair.singularHomologyMap_comp, Category.assoc, suspension_boundary_difference,
    Preadditive.comp_neg] at ep
  rw [differenceHom_eq k hgb F hF]
  refine ep.symm.trans (congrArg Neg.neg ?_)
  have hn := boundaryHom_precomp (K.cylinderInclusion n) f.toHom n
  unfold skeletalSuspension cochainHom
  refine Eq.trans ?_ ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hn)))).symm
  rfl

/-! ### Values on characteristic disks -/

section Disks

variable [IsTopologicalGroup G]

omit [ContinuousSMul G Y] in
/-- **II(3.11), cellular description.** The obstruction homomorphism sends the class of the
characteristic disk of a representative cell to the class of the attaching sphere followed by
`a`. -/
theorem cochainHom_classOfDisk (a : SkeletonGMap K (Y := Y) n) (j : K.cell (n + 1)) :
    cochainHom a (K.classOfDisk (K.translatedDisk (n + 1) j 1)) =
      sphereValue (a.onAttachingSphere j) := by
  have h₁ := boundaryHom_precomp (K.translatedDisk (n + 1) j 1) a.toHom n
  have h₂ := singularHomologyDiskBoundaryPairIso_inv_comp_singularHomologyδ.{0}
    (ModuleCat.of ℤ ℤ) n
  have h₃ := congrArg (fun φ ↦ φ ≫ SSet.homologyMap (TopCat.toSSet.map (a.onAttachingSphere j))
    (ModuleCat.of ℤ ℤ) n) h₂
  have h₄ := congrArg (fun φ ↦ (singularHomologyDiskBoundaryPairIso.{0} (ModuleCat.of ℤ ℤ)
    (n + 1)).inv ≫ φ) h₁
  have h₅ := h₄.trans ((Category.assoc _ _ _).symm.trans h₃)
  exact ConcreteCategory.congr_hom h₅ (1 : ℤ)

omit [ContinuousSMul G Y] in
/-- The difference homomorphism sends the class of the characteristic disk of a representative cell
to the difference of the two maps on this disk. -/
theorem constantHom_classOfDisk (e : a.EqOnBelow b) (j : K.cell n) :
    constantHom a b e (K.classOfDisk (K.translatedDisk n j 1)) =
      diskValue (a.onCell j) (b.onCell j) (e.onCell j) :=
  ConcreteCategory.congr_hom (precomp_homology ℤ (K.translatedDisk n j 1) a.toHom b.toHom
    e.comp_eq (a.onCell j) (b.onCell j) (e.onCell j) rfl rfl n)
    ((singularHomologyDiskBoundaryPairIso.{0} (ModuleCat.of ℤ ℤ) n).inv 1)

end Disks

/-! ### Equivariant cochains -/

section Cochains

variable (N : Subgroup G) [N.Normal] [PathConnectedSpace N]

/-- **II(3.11).** The obstruction cochain `Hₙ₊₁(Xₙ₊₁, Xₙ) → Hₙ(Y)` over the component group. -/
def cochain (a : SkeletonGMap K (Y := Y) n) :
    (K.componentChains ℤ N).X (n + 1) ⟶ homologyCoefficients N Y n :=
  Rep.ofHom {
    toLinearMap := (cochainHom a).hom
    isIntertwining' := fun q ↦ by
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      exact congrArg ModuleCat.Hom.hom (cochainHom_shift a g) }

/-- **The difference cochain** `d(a, k, b) : Hₙ(Xₙ, Xₙ₋₁) → Hₙ(Y)` over the component group. -/
def difference (k : a.BelowHomotopy b) :
    (K.componentChains ℤ N).X n ⟶ homologyCoefficients N Y n :=
  Rep.ofHom {
    toLinearMap := (differenceHom k).hom
    isIntertwining' := fun q ↦ by
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      exact congrArg ModuleCat.Hom.hom (constantHom_shift
        (k.exists_lift (c := a) (fun _ _ ↦ rfl)).choose_spec.1 g) }

/-- Morphisms of representations are equal if the underlying linear maps are. -/
theorem hom_ext_linear {H : Type} [Group H] {A B : Rep.{0} ℤ H} {f g : A ⟶ B}
    (h : f.hom.toLinearMap = g.hom.toLinearMap) : f = g :=
  Rep.hom_ext (Representation.IntertwiningMap.toLinearMap_injective _ _ h)

end Cochains

end Difference

end HomologyObstruction

namespace HurewiczTarget

open HomologyObstruction

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (N : Subgroup G)
  [N.Normal] [DiscreteTopology (G ⧸ N)] [PathConnectedSpace N] {Y : Type} [TopologicalSpace Y]
  [MulAction G Y] [ContinuousSMul G Y] {n : ℕ} (hY : HurewiczTarget Y n)

include hY in
/-- **II(3.11), exactness**: vanishing of the obstruction cochain gives an extension over free
cells. -/
theorem extendable_of_cochainHom {X : Type} [TopologicalSpace X] [MulAction G X]
    [ContinuousSMul G X] {C D : Set X} {K : RelGCWComplex.{0, 0} G C D}
    (hs : ∀ j, K.isotropy (n + 1) j = ⊥) {a : SkeletonGMap K (Y := Y) n}
    (ha : cochainHom a = 0) : a.Extendable := by
  refine a.extendable_of_nullhomotopic hs fun j ↦ hY.nullhomotopic _ ?_
  rw [← cochainHom_classOfDisk, ha]
  rfl

include hY in
/-- Every equivariant cochain on free cells is the difference of a given map and a second map with
the same restriction to `Xₙ₋₁`. -/
theorem exists_constantHom_eq [Nonempty Y] {X : Type} [TopologicalSpace X] [MulAction G X]
    [ContinuousSMul G X] {C D : Set X} {K : RelGCWComplex.{0, 0} G C D}
    (hn : ∀ j, K.isotropy n j = ⊥) (a : SkeletonGMap K (Y := Y) n)
    (c : (K.componentChains ℤ N).X n ⟶ homologyCoefficients N Y n) :
    ∃ b : SkeletonGMap K (Y := Y) n, ∃ e : a.EqOnBelow b,
      (constantHom a b e).hom = c.hom.toLinearMap := by
  choose f h hf using fun j ↦ hY.exists_diskValue (a.onCell j)
    (-(c.hom.toLinearMap (K.classOfDisk (K.translatedDisk n j 1))))
  obtain ⟨b, e, hb⟩ := a.exists_onCell_eq hn f h
  have e' : a.EqOnBelow b := fun x hx ↦ (e x hx).symm
  refine ⟨b, e', ?_⟩
  let c' : (K.componentChains ℤ N).X n ⟶ homologyCoefficients N Y n := Rep.ofHom {
    toLinearMap := (constantHom a b e').hom
    isIntertwining' := fun q ↦ by
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      exact congrArg ModuleCat.Hom.hom (constantHom_shift _ g) }
  have key : c' = c := by
    refine K.componentCochain_ext N fun j ↦ ?_
    have h₁ : constantHom b a e (K.classOfDisk (K.translatedDisk n j 1)) =
        -(c.hom.toLinearMap (K.classOfDisk (K.translatedDisk n j 1))) := by
      refine (constantHom_classOfDisk e j).trans (Eq.trans ?_ (hf j))
      have he := e.onCell j
      change diskValue (b.onCell j) (a.onCell j) he = _
      revert he
      rw [hb j]
      exact fun _ ↦ rfl
    have h₂ : constantHom a b e' = -constantHom b a e := eq_neg_of_add_eq_zero_left
      ((constantHom_add e' e fun _ _ ↦ rfl).trans (constantHom_self a))
    change constantHom a b e' _ = _
    rw [h₂]
    exact (congrArg Neg.neg h₁).trans (neg_neg _)
  exact congrArg (fun f ↦ f.hom.toLinearMap) key

/-- **The obstruction theory with coefficients** `Hₙ(Y; ℤ)` over the group ring of `G/N`, for a
target in the sense of the Hurewicz theorem and `n ≥ 1`. -/
def obstructionTheory : ObstructionTheory N Y n where
  coeff := homologyCoefficients N Y n
  cochain a := HomologyObstruction.cochain N a
  difference k := HomologyObstruction.difference N k
  d_cochain a := by
    rw [componentChains_d_eq]
    exact hom_ext_linear (congrArg ModuleCat.Hom.hom (skeletalBoundary_cochainHom a))
  cochain_precomp a f := hom_ext_linear (congrArg ModuleCat.Hom.hom (cochainHom_precomp a f))
  difference_precomp k f :=
    hom_ext_linear (congrArg ModuleCat.Hom.hom (differenceHom_precomp k f))
  cochain_eq_zero ha := hom_ext_linear (congrArg ModuleCat.Hom.hom (cochainHom_eq_zero ha))
  extendable hs _ ha := hY.extendable_of_cochainHom hs
    (ModuleCat.hom_ext (congrArg (fun f ↦ f.hom.toLinearMap) ha))
  d_difference k := by
    rw [componentChains_d_eq]
    exact hom_ext_linear (congrArg ModuleCat.Hom.hom (skeletalBoundary_differenceHom k))
  difference_eq_zero k F _ hF :=
    hom_ext_linear (congrArg ModuleCat.Hom.hom (differenceHom_eq_zero k F hF))
  difference_symm k := hom_ext_linear (congrArg ModuleCat.Hom.hom (differenceHom_symm k))
  difference_trans k l := hom_ext_linear (congrArg ModuleCat.Hom.hom (differenceHom_trans k l))
  difference_cylinder k f hf :=
    hom_ext_linear (congrArg ModuleCat.Hom.hom (differenceHom_cylinder k f hf))
  realize hn a b k c := by
    obtain ⟨f, hfb, F, hF, -⟩ := k.exists_lift (c := a) (fun _ _ ↦ rfl)
    obtain ⟨b', hfb', hd⟩ := hY.exists_constantHom_eq N hn f c
    have e : b'.EqOnBelow b := fun x hx ↦ (hfb' x hx).symm.trans (hfb x hx)
    let k' : a.BelowHomotopy b' := {
      homotopy := {
        toContinuousMap := k.homotopy.toContinuousMap
        map_zero_left := k.homotopy.map_zero_left
        map_one_left := fun x ↦ (k.homotopy.map_one_left x).trans (e x.1 x.2).symm }
      map_smul := k.map_smul }
    exact ⟨b', e, k', fun _ ↦ rfl, hom_ext_linear
      ((congrArg ModuleCat.Hom.hom (differenceHom_eq k' hfb' F hF)).trans hd)⟩

end HurewiczTarget

end TopComb
