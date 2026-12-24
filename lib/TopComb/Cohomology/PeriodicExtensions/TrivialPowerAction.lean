module

public import TopComb.Cohomology.PeriodicExtensions.BorelPairLocalization
public import TopComb.Cohomology.PeriodicExtensions.GysinLinear

/-!
# Circle spaces with a trivial action of a finite subgroup

Let `W` be a circle space on which the group of the `p`-th roots of unity acts trivially, `p ≥ 1`,
and let `M` be a module over a ring `K` with `p = 0` in `K`. Then the multiplication by the class
`t ∈ H²(W_{S¹}; K)` is injective on `H^*(W_{S¹}, B_{S¹}; M)` for every invariant subset `B`. For the
proof let `S(p)` be the circle with the action `λ · u = λᵖ u`. The projection
`(S(p) × W)_{S¹} → W_{S¹}` is a circle bundle with Euler class `p t = 0`, and `S(p) × W` is
isomorphic to the product of `S(p)` with the space `W` with the trivial action. The statement is
used for the restriction in T. tom Dieck, *Transformation Groups* (de Gruyter 1987), III.(4.9),
p. 199.

* `TopComb.PeriodicExtensions.PowerCircle`: the circle space `S(p)`;
* `TopComb.PeriodicExtensions.injective_rel_powerProj`,
  `TopComb.PeriodicExtensions.injective_mulT_power`: the circle bundle;
* `TopComb.PeriodicExtensions.injective_mulT_trivial`: the trivial action;
* `TopComb.PeriodicExtensions.injective_mulT_of_roots`: the result.
-/

@[expose] public section

noncomputable section

open CategoryTheory Set Topology MulAction TauCeti
open TopComb.PairLocalization (H R pull rel)
open TopComb.RelativeDouble (pair orbitSet relCup pairMap mk_mem_orbitSet mapsTo_orbitSet)
open TopComb.CirclePeriodicity (mulT)

namespace TopComb.PeriodicExtensions

/-! ### The circle with the power action -/

/-- The circle `S(p)` with the action `λ · u = λᵖ u`. -/
def PowerCircle (_p : ℕ) : Type := Circle

section PowerCircle

variable (p : ℕ)

instance : TopologicalSpace (PowerCircle p) := inferInstanceAs (TopologicalSpace Circle)

instance : MulAction Circle (PowerCircle p) :=
  (MulAction.compHom Circle (powMonoidHom p : Circle →* Circle) : MulAction Circle Circle)

/-- The action on `S(p)`. -/
theorem powerCircle_smul (c : Circle) (u : PowerCircle p) :
    c • u = (c ^ p * (show Circle from u) : Circle) := rfl

instance : ContinuousSMul Circle (PowerCircle p) :=
  ⟨((continuous_fst.pow p).mul continuous_snd : Continuous fun w : Circle × Circle ↦ w.1 ^ p * w.2)⟩

end PowerCircle

/-! ### Homeomorphisms of pairs and classes -/

/-- A homeomorphism of pairs induces isomorphisms in relative cohomology. -/
theorem bijective_rel_homeomorph {K : Type} [CommRing K] (M : ModuleCat.{0} K) {Z Z' : Type}
    [TopologicalSpace Z] [TopologicalSpace Z'] {B : Set Z} {B' : Set Z'} (h : Z ≃ₜ Z')
    (hB : ∀ z, h z ∈ B' ↔ z ∈ B) (n : ℕ) :
    Function.Bijective (rel M (pairMap (h : C(Z, Z')) fun z hz ↦ (hB z).2 hz) n) := by
  have hs : MapsTo (h.symm : C(Z', Z)) B' B := fun z hz ↦ (hB _).1 (by
    change h (h.symm z) ∈ B'
    rwa [h.apply_symm_apply])
  refine Function.bijective_iff_has_inverse.2 ⟨rel M (pairMap (h.symm : C(Z', Z)) hs) n,
    fun x ↦ ?_, fun x ↦ ?_⟩
  · refine (rel_pairMap_comp M hs _ n x).trans ?_
    have he : (h : C(Z, Z')).comp (h.symm : C(Z', Z)) = ContinuousMap.id Z' :=
      ContinuousMap.ext h.apply_symm_apply
    simp only [he]
    exact rel_pairMap_id M _ n x
  · refine (rel_pairMap_comp M _ hs n x).trans ?_
    have he : (h.symm : C(Z', Z)).comp (h : C(Z, Z')) = ContinuousMap.id Z :=
      ContinuousMap.ext h.symm_apply_apply
    simp only [he]
    exact rel_pairMap_id M _ n x

/-- The class `t` of a circle space is natural for equivariant maps. -/
theorem baseChern_borelOf (K : Type) [CommRing K] {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] [MulAction Circle X] [MulAction Circle Y] (f : C(X, Y))
    (hf : ∀ (g : Circle) x, f (g • x) = g • f x) :
    cohomologyMap (TopCat.ofHom (borelOf f hf)) 2 (CircleBorel.baseChern K Y) =
      CircleBorel.baseChern K X := by
  rw [CircleBorel.baseChern, CircleBorel.baseChern]
  refine (classMap_classMap (TopCat.ofHom (borelOf f hf))
    (TopCat.ofHom (CircleBorel.baseProj Y)) (circleChern K)).trans ?_
  exact congrArg (fun q ↦ cohomologyMap q 2 (circleChern K))
    (TopCat.ext fun z ↦ Quotient.inductionOn z fun _ ↦ rfl)

/-- An equivariant map carries the parts of the Borel constructions into each other. -/
theorem mapsTo_borelOf {G X Y : Type} [Group G] [TopologicalSpace G] [TopologicalSpace X]
    [TopologicalSpace Y] [MulAction G X] [MulAction G Y] {A : SubMulAction G X}
    {B : SubMulAction G Y} (f : C(X, Y)) (hf : ∀ (g : G) x, f (g • x) = g • f x)
    (h : ∀ x ∈ A, f x ∈ B) : MapsTo (borelOf f hf) (borelPart A) (borelPart B) := by
  intro z hz
  induction z using Quotient.inductionOn with | _ z
  exact mk_mem_borelPart.2 (h _ (mk_mem_borelPart.1 hz))

/-! ### The circle bundle over the Borel construction -/

section Bundle

variable (p : ℕ) {V : Type} [TopologicalSpace V] [MulAction Circle V] [ContinuousSMul Circle V]

omit [ContinuousSMul Circle V] in
variable (V) in
/-- The Borel construction of `S(p) × V`, the total space of a circle bundle over `V_{S¹}`. -/
def PowerBorel : Type := BorelQuotient Circle (PowerCircle p × V)

omit [ContinuousSMul Circle V] in
instance : TopologicalSpace (PowerBorel p V) :=
  inferInstanceAs (TopologicalSpace (BorelQuotient Circle (PowerCircle p × V)))

omit [ContinuousSMul Circle V] in
/-- The class of `(e, u, v)`. -/
def powerMk (w : MilnorJoin Circle × Circle × V) : PowerBorel p V :=
  Quotient.mk (orbitRel Circle (MilnorJoin Circle × PowerCircle p × V)) w

omit [TopologicalSpace V] [ContinuousSMul Circle V] in
/-- The relation `[λ e, λᵖ u, λ v] = [e, u, v]`. -/
theorem powerMk_smul (c : Circle) (e : MilnorJoin Circle) (u : Circle) (v : V) :
    powerMk p (c • e, c ^ p * u, c • v) = powerMk p (e, u, v) :=
  Quotient.sound ⟨c, rfl⟩

omit [ContinuousSMul Circle V] in
/-- The action of the circle on the total space, `μ [e, u, v] = [e, μ⁻¹ u, v]`. -/
instance : MulAction Circle (PowerBorel p V) where
  smul c := Quotient.lift (fun w : MilnorJoin Circle × PowerCircle p × V ↦
      powerMk p (w.1, (c⁻¹ * (show Circle from w.2.1) : Circle), w.2.2)) (by
    rintro _ w ⟨a, rfl⟩
    refine Eq.trans ?_ (powerMk_smul p a w.1 (c⁻¹ * (show Circle from w.2.1)) w.2.2)
    exact congrArg (fun u ↦ powerMk p (a • w.1, u, a • w.2.2))
      (mul_left_comm c⁻¹ (a ^ p) (show Circle from w.2.1)))
  one_smul y := Quotient.inductionOn y fun w ↦
    congrArg (fun u ↦ powerMk p (w.1, u, w.2.2)) (by rw [inv_one, one_mul])
  mul_smul a b y := Quotient.inductionOn y fun w ↦
    congrArg (fun u ↦ powerMk p (w.1, u, w.2.2)) (by rw [mul_inv, mul_assoc])

omit [TopologicalSpace V] [ContinuousSMul Circle V] in
/-- The action on classes. -/
theorem smul_powerMk (c : Circle) (e : MilnorJoin Circle) (u : Circle) (v : V) :
    c • powerMk p (e, u, v) = powerMk p (e, c⁻¹ * u, v) := rfl

/-- The projection onto the total space is an open quotient map. -/
theorem isOpenQuotientMap_powerMk : IsOpenQuotientMap (powerMk p (V := V)) :=
  isOpenQuotientMap_quotientMk (Γ := Circle) (T := MilnorJoin Circle × PowerCircle p × V)

instance : ContinuousSMul Circle (PowerBorel p V) := by
  refine ⟨((IsOpenQuotientMap.id.prodMap
    (isOpenQuotientMap_powerMk p (V := V))).isQuotientMap.continuous_iff).2 ?_⟩
  refine (isOpenQuotientMap_powerMk p (V := V)).continuous.comp
    (f := fun w : Circle × MilnorJoin Circle × Circle × V ↦
      (w.2.1, w.1⁻¹ * w.2.2.1, w.2.2.2)) ?_
  fun_prop

omit [ContinuousSMul Circle V] in
/-- The projection of the circle bundle, `[e, u, v] ↦ [e, v]`. -/
def powerProj : C(PowerBorel p V, BorelQuotient Circle V) :=
  borelOf (X := PowerCircle p × V) ContinuousMap.snd fun _ _ ↦ rfl

omit [ContinuousSMul Circle V] in
/-- The projection of the circle bundle on classes. -/
theorem powerProj_mk (w : MilnorJoin Circle × Circle × V) :
    powerProj p (powerMk p w) = Quotient.mk _ (w.1, w.2.2) := rfl

omit [ContinuousSMul Circle V] in
/-- The fibres of the projection are the orbits of the circle action on the total space. -/
theorem powerProj_eq_iff {y y' : PowerBorel p V} :
    powerProj p y = powerProj p y' ↔ ∃ c : Circle, c • y' = y := by
  constructor
  · intro h
    induction y using Quotient.inductionOn with | _ w
    induction y' using Quotient.inductionOn with | _ w'
    obtain ⟨a, ha⟩ := Quotient.exact h
    have h₁ : a • w'.1 = w.1 := congrArg Prod.fst ha
    have h₂ : a • w'.2.2 = w.2.2 := congrArg Prod.snd ha
    let u : Circle := w.2.1
    let u' : Circle := w'.2.1
    refine ⟨(u⁻¹ * (a ^ p * u')), ?_⟩
    change powerMk p (w'.1, (u⁻¹ * (a ^ p * u'))⁻¹ * u', w'.2.2) = powerMk p (w.1, u, w.2.2)
    rw [← powerMk_smul p a, h₁, h₂]
    congr 3
    rw [mul_inv, mul_inv, inv_inv, ← mul_assoc, ← mul_assoc, mul_left_comm, mul_assoc,
      mul_assoc, inv_mul_cancel, mul_one, inv_mul_cancel_left]
  · rintro ⟨c, rfl⟩
    exact Quotient.inductionOn y' fun _ ↦ rfl

/-- The projection of the circle bundle is an open quotient map. -/
theorem isOpenQuotientMap_powerProj : IsOpenQuotientMap (powerProj p (V := V)) := by
  have hq : IsOpenQuotientMap (Quotient.mk (orbitRel Circle (MilnorJoin Circle × V))) :=
    isOpenQuotientMap_quotientMk
  refine ⟨hq.surjective.forall.2 fun w ↦ ⟨powerMk p (w.1, 1, w.2), rfl⟩,
    (powerProj p).continuous, fun U hU ↦ ?_⟩
  have h : powerProj p '' U = Quotient.mk (orbitRel Circle (MilnorJoin Circle × V)) ''
      ((fun w : MilnorJoin Circle × Circle × V ↦ (w.1, w.2.2)) '' (powerMk p ⁻¹' U)) := by
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨w, rfl⟩ := (isOpenQuotientMap_powerMk p (V := V)).surjective y
      exact ⟨_, ⟨w, hy, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      exact ⟨powerMk p w, hw, rfl⟩
  rw [h]
  exact hq.isOpenMap _ ((IsOpenMap.id.prodMap isOpenMap_snd) _
    (hU.preimage (isOpenQuotientMap_powerMk p (V := V)).continuous))

/-- The orbit space of the total space is the Borel construction of `V`. -/
def powerBase : orbitRel.Quotient Circle (PowerBorel p V) ≃ₜ BorelQuotient Circle V :=
  (Equiv.ofBijective (Quotient.lift (powerProj p) fun _ _ h ↦ (powerProj_eq_iff p).2 h)
    ⟨fun a b ↦ Quotient.inductionOn₂ a b fun _ _ h ↦ Quotient.sound ((powerProj_eq_iff p).1 h),
      fun z ↦ by
        obtain ⟨y, hy⟩ := (isOpenQuotientMap_powerProj p (V := V)).surjective z
        exact ⟨Quotient.mk _ y, hy⟩⟩).toHomeomorphOfContinuousOpen
    ((powerProj p).continuous.quotient_lift _) fun U hU ↦ by
      have h := (isOpenQuotientMap_powerProj p (V := V)).isOpenMap _
        (hU.preimage (continuous_quotient_mk' (s := orbitRel Circle (PowerBorel p V))))
      convert h using 1
      ext z
      constructor
      · rintro ⟨y, hy, rfl⟩
        induction y using Quotient.inductionOn with | _ y
        exact ⟨y, hy, rfl⟩
      · rintro ⟨y, hy, rfl⟩
        exact ⟨Quotient.mk _ y, hy, rfl⟩

/-- The power map of the circle as a homomorphism. -/
abbrev powerHom : Circle →ₜ* Circle := (ContinuousMonoidHom.id Circle) ^ p

/-- The equivariant map of the total space to `ES¹`, `[e, u, v] ↦ u⁻¹ E(pow)(e)`. -/
def powerMap : C(PowerBorel p V, MilnorJoin Circle) where
  toFun := Quotient.lift (fun w : MilnorJoin Circle × PowerCircle p × V ↦
      (show Circle from w.2.1)⁻¹ • MilnorJoin.mapHom (powerHom p) w.1) (by
    rintro _ w ⟨a, rfl⟩
    change (a ^ p * (show Circle from w.2.1))⁻¹ • MilnorJoin.mapHom (powerHom p) (a • w.1) = _
    rw [MilnorJoin.mapHom_smul, smul_smul, ContinuousMonoidHom.pow_apply, mul_inv_rev, mul_assoc]
    exact congrArg (fun c : Circle ↦ c • MilnorJoin.mapHom (powerHom p) w.1)
      ((congrArg _ (inv_mul_cancel _)).trans (mul_one _)))
  continuous_toFun := by
    refine Continuous.quotient_lift ?_ _
    exact (((continuous_fst.comp continuous_snd : Continuous
      fun w : MilnorJoin Circle × Circle × V ↦ w.2.1).inv).smul
        ((MilnorJoin.mapHom (powerHom p)).continuous.comp continuous_fst))

omit [ContinuousSMul Circle V] in
/-- The map to `ES¹` is equivariant. -/
theorem powerMap_smul (c : Circle) (y : PowerBorel p V) :
    powerMap p (c • y) = c • powerMap p y := by
  induction y using Quotient.inductionOn with | _ w
  change (c⁻¹ * (show Circle from w.2.1))⁻¹ • MilnorJoin.mapHom (powerHom p) w.1 = c •
    (show Circle from w.2.1)⁻¹ • MilnorJoin.mapHom (powerHom p) w.1
  rw [mul_inv, inv_inv, mul_smul]

/-- **The Euler class** of the circle bundle is `p t`. It is zero if `p = 0` in `K`. -/
theorem chern_powerMap (K : Type) [CommRing K] (hK : (p : K) = 0) :
    CircleNumeration.chern K (powerMap p (V := V)) (powerMap_smul p) = 0 := by
  have hm : TopCat.ofHom (MilnorJoin.onOrbits (powerMap p (V := V)) (powerMap_smul p)) =
      TopCat.ofHom ((borelBase Circle V).comp (powerBase p (V := V) : C(_, _))) ≫
        TopCat.ofHom (classifyingMap (powerHom p)) := by
    refine TopCat.ext fun z ↦ Quotient.inductionOn z fun y ↦ Quotient.inductionOn y fun w ↦ ?_
    exact Quotient.sound ⟨(show Circle from w.2.1)⁻¹, rfl⟩
  have hc : cohomologyMap (TopCat.ofHom (classifyingMap (powerHom p))) 2 (circleChern K) = 0 := by
    have h := characterChern_pow K (ContinuousMonoidHom.id Circle) p
    rw [← Nat.cast_smul_eq_nsmul K, hK, zero_smul] at h
    exact h
  change cohomologyMap (TopCat.ofHom (MilnorJoin.onOrbits _ _)) 2 (circleChern K) = 0
  rw [hm, ← classMap_classMap, hc, map_zero]

variable {K : Type} [CommRing K] (M : ModuleCat.{0} K) (B : SubMulAction Circle V)

omit [TopologicalSpace V] [ContinuousSMul Circle V] in
/-- The invariant subset `S(p) × B`. -/
def powerPart : SubMulAction Circle (PowerCircle p × V) where
  carrier := {x | x.2 ∈ B}
  smul_mem' c _ hx := B.smul_mem c hx

omit [ContinuousSMul Circle V] in
/-- The part of the total space over `B`. -/
def powerTotalPart : SubMulAction Circle (PowerBorel p V) where
  carrier := borelPart (powerPart p B)
  smul_mem' c y hy := by
    induction y using Quotient.inductionOn with | _ w
    exact mk_mem_borelPart.2 (mk_mem_borelPart.1 hy : w.2 ∈ powerPart p B)

omit [ContinuousSMul Circle V] in
/-- The projection of the circle bundle carries the parts over `B` into each other. -/
theorem mapsTo_powerProj :
    MapsTo (powerProj p (V := V)) (borelPart (powerPart p B)) (borelPart B) :=
  mapsTo_borelOf _ _ fun _ h ↦ h

/-- The parts over `B` of the orbit space and of the Borel construction correspond. -/
theorem powerBase_mem (z : orbitRel.Quotient Circle (PowerBorel p V)) :
    powerBase p z ∈ borelPart B ↔ z ∈ orbitSet (powerTotalPart p B) := by
  induction z using Quotient.inductionOn with | _ y
  induction y using Quotient.inductionOn with | _ w
  refine Iff.trans ?_ (mk_mem_orbitSet (powerTotalPart p B)).symm
  exact mk_mem_borelPart.trans
    (mk_mem_borelPart (A := powerPart p B) (z := w)).symm

/-- **The projection of the circle bundle** is injective in relative cohomology if `p = 0`
in `K`. -/
theorem injective_rel_powerProj (hK : (p : K) = 0) (n : ℕ) :
    Function.Injective (rel M (pairMap (powerProj p (V := V)) (mapsTo_powerProj p B)) n) := by
  have h₁ := injective_relProj_of_chern M (powerMap p (V := V)) (powerMap_smul p)
    (powerTotalPart p B) (chern_powerMap p K hK) n
  have h₂ := bijective_rel_homeomorph M (powerBase p (V := V)) (powerBase_mem p B) n
  refine fun x y hxy ↦ h₂.1 (h₁ ?_)
  refine (rel_pairMap_comp M (mapsTo_orbitSet (powerTotalPart p B)) _ n x).trans
    (Eq.trans ?_ (rel_pairMap_comp M (mapsTo_orbitSet (powerTotalPart p B)) _ n y).symm)
  exact hxy

/-- **Products on the circle bundle**: if the multiplication by `t` is injective on
`H^*(V_{S¹}, B_{S¹}; M)` and `p = 0` in `K`, then it is injective on the relative cohomology of the
Borel construction of `S(p) × V`. -/
theorem injective_mulT_power (hK : (p : K) = 0)
    (ht : ∀ n, Function.Injective (relCup M (borelPart B) (CircleBorel.baseChern K V) n (n + 2)
      (add_comm 2 n))) (n : ℕ) :
    Function.Injective (relCup M (borelPart (powerPart p B))
      (CircleBorel.baseChern K (PowerCircle p × V)) n (n + 2) (add_comm 2 n)) := by
  let κ : C(orbitRel.Quotient Circle (PowerBorel p V), BorelQuotient Circle V) :=
    (powerBase p (V := V) : C(_, _))
  let e := cohomologyMap (TopCat.ofHom κ) 2 (CircleBorel.baseChern K V)
  have he : cohomologyMap (orbitProj (PowerBorel p V)) 2 e =
      CircleBorel.baseChern K (PowerCircle p × V) :=
    (classMap_classMap (orbitProj (PowerBorel p V)) (TopCat.ofHom κ)
      (CircleBorel.baseChern K V)).trans
        (baseChern_borelOf K (X := PowerCircle p × V) ContinuousMap.snd fun _ _ ↦ rfl)
  have hκ (r : ℕ) := bijective_rel_homeomorph M (powerBase p (V := V)) (powerBase_mem p B) r
  have h := injective_relCup_total M (powerMap p (V := V)) (powerMap_smul p)
    (powerTotalPart p B) (chern_powerMap p K hK) e (fun r ↦ ?_) n
  · have h' : Function.Injective (relCup M (powerTotalPart p B : Set (PowerBorel p V))
        (cohomologyMap (orbitProj (PowerBorel p V)) 2 e) n (n + 2) (add_comm 2 n)) := h
    rw [he] at h'
    exact h'
  · refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
    obtain ⟨y, rfl⟩ := (hκ r).2 x
    have h₁ := (rel_relCup M κ (fun z hz ↦ (powerBase_mem p B z).2 hz)
      (CircleBorel.baseChern K V) r (r + 2) (add_comm 2 r) y).trans hx
    have h₂ := (hκ (r + 2)).1 (h₁.trans (map_zero _).symm)
    rw [ht r (h₂.trans (map_zero _).symm), map_zero]

end Bundle

/-! ### The trivial action -/

section Trivial

/-- The space `W` with the trivial action of the circle. -/
def TrivialCircle (W : Type) : Type := W

variable {W : Type} [TopologicalSpace W]

instance : TopologicalSpace (TrivialCircle W) := inferInstanceAs (TopologicalSpace W)

instance : MulAction Circle (TrivialCircle W) where
  smul _ w := w
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

instance : ContinuousSMul Circle (TrivialCircle W) := ⟨continuous_snd⟩

variable {K : Type} [CommRing K] (M : ModuleCat.{0} K)

/-- For the trivial action of the circle the multiplication by `t` is injective, since the
restriction to the fibre has a section. -/
theorem injective_mulT_trivial (B : SubMulAction Circle (TrivialCircle W)) (n : ℕ) :
    Function.Injective (mulT M B n) := by
  obtain ⟨π, ψ, hπ, -, h₂, h₃, -⟩ := CirclePeriodicity.exists_gysin M B
  let q : C(BorelQuotient Circle (TrivialCircle W), TrivialCircle W) :=
    ⟨Quotient.lift (fun w : MilnorJoin Circle × TrivialCircle W ↦ w.2) (by
      rintro _ w ⟨a, rfl⟩
      rfl), continuous_snd.quotient_lift _⟩
  have hq : MapsTo q (borelPart B) (B : Set (TrivialCircle W)) := by
    intro z hz
    induction z using Quotient.inductionOn with | _ w
    exact mk_mem_borelPart.1 hz
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
  obtain ⟨y, rfl⟩ := (h₃ n x).1 hx
  refine (h₂ n y).2 ⟨rel M (pairMap q hq) (n + 1) y, ?_⟩
  refine (CirclePeriodicity.bijective_totalProj M (B : Set (TrivialCircle W)) (n + 1)).1 ?_
  refine (hπ (n + 1) _).trans ?_
  exact rel_pairMap_comp M (mapsTo_orbitSet (CirclePeriodicity.total B)) hq (n + 1) y

end Trivial

/-! ### Trivial action of the roots of unity -/

section Roots

variable {p : ℕ} (hp : p ≠ 0) {W : Type} [TopologicalSpace W] [MulAction Circle W]
  [ContinuousSMul Circle W] (hW : ∀ c : Circle, c ^ p = 1 → ∀ w : W, c • w = w)

/-- A `p`-th root of a point of the circle. -/
def circleRoot (u : Circle) : Circle := (exists_circle_pow_eq hp u).choose

/-- The defining property of the root. -/
theorem circleRoot_pow (u : Circle) : circleRoot hp u ^ p = u :=
  (exists_circle_pow_eq hp u).choose_spec

include hW in
omit [TopologicalSpace W] [ContinuousSMul Circle W] in
/-- The action of the root `z` of `zᵖ` does not depend on the choice of the root. -/
theorem circleRoot_smul (z : Circle) (w : W) : circleRoot hp (z ^ p) • w = z • w := by
  have h := hW (z⁻¹ * circleRoot hp (z ^ p)) (by
    rw [mul_pow, circleRoot_pow, inv_pow, inv_mul_cancel]) w
  rw [mul_smul, inv_smul_eq_iff] at h
  exact h

include hW in
/-- The action of the roots, `(u, w) ↦ u^{1/p} w`, is continuous. -/
theorem continuous_circleRoot_smul :
    Continuous fun x : Circle × W ↦ circleRoot hp x.1 • x.2 := by
  have hc : IsProperMap fun z : Circle ↦ z ^ p := (continuous_pow p).isProperMap
  have hq : IsQuotientMap (Prod.map (fun z : Circle ↦ z ^ p) (id : W → W)) :=
    (hc.prodMap isProperMap_id).isClosedMap.isQuotientMap
      ((continuous_pow p).prodMap continuous_id)
      (Function.Surjective.prodMap (exists_circle_pow_eq hp) Function.surjective_id)
  refine hq.continuous_iff.2 ?_
  exact (continuous_smul (M := Circle) (X := W)).congr fun x ↦ (circleRoot_smul hp hW x.1 x.2).symm

/-- The untwisting map `S(p) × W → S(p) × W`, `(u, w) ↦ (u, u^{1/p} w)`, from the trivial to the
given action on `W`. -/
def untwist : C(PowerCircle p × TrivialCircle W, PowerCircle p × W) :=
  ⟨fun x ↦ (x.1, circleRoot hp (show Circle from x.1) • (show W from x.2)),
    continuous_fst.prodMk (continuous_circleRoot_smul hp hW)⟩

/-- The inverse `(u, w) ↦ (u, (u⁻¹)^{1/p} w)` of the untwisting map. -/
def retwist : C(PowerCircle p × W, PowerCircle p × TrivialCircle W) :=
  ⟨fun x ↦ (x.1, circleRoot hp (show Circle from x.1)⁻¹ • x.2),
    continuous_fst.prodMk ((continuous_circleRoot_smul hp hW).comp
      (f := fun x : Circle × W ↦ (x.1⁻¹, x.2)) (by fun_prop))⟩

/-- The untwisting map is equivariant. -/
theorem untwist_smul (c : Circle) (x : PowerCircle p × TrivialCircle W) :
    untwist hp hW (c • x) = c • untwist hp hW x := by
  obtain ⟨u, w⟩ := x
  obtain ⟨z, rfl⟩ := exists_circle_pow_eq hp (show Circle from u)
  let w' : W := w
  refine Prod.ext rfl ?_
  change circleRoot hp (c ^ p * z ^ p) • w' = c • circleRoot hp (z ^ p) • w'
  rw [← mul_pow, circleRoot_smul hp hW, circleRoot_smul hp hW, mul_smul]

/-- The untwisting map has a right inverse. -/
theorem untwist_retwist (x : PowerCircle p × W) : untwist hp hW (retwist hp hW x) = x := by
  obtain ⟨u, w⟩ := x
  obtain ⟨z, rfl⟩ := exists_circle_pow_eq hp (show Circle from u)
  refine Prod.ext rfl ?_
  change circleRoot hp (z ^ p) • circleRoot hp (z ^ p)⁻¹ • w = w
  rw [← inv_pow, circleRoot_smul hp hW, circleRoot_smul hp hW, smul_inv_smul]

/-- The inverse of the untwisting map is equivariant. -/
theorem retwist_smul (c : Circle) (x : PowerCircle p × W) :
    retwist hp hW (c • x) = c • retwist hp hW x := by
  obtain ⟨u, w⟩ := x
  obtain ⟨z, rfl⟩ := exists_circle_pow_eq hp (show Circle from u)
  refine Prod.ext rfl ?_
  change circleRoot hp (c ^ p * z ^ p)⁻¹ • c • w = circleRoot hp (z ^ p)⁻¹ • w
  rw [← mul_pow, ← inv_pow, ← inv_pow, circleRoot_smul hp hW, circleRoot_smul hp hW, mul_inv,
    mul_smul, smul_comm, inv_smul_smul]

variable {K : Type} [CommRing K] (M : ModuleCat.{0} K) (B : SubMulAction Circle W)

include hp hW

/-- **Injectivity of the multiplication by `t`.** Let the group of the `p`-th roots of unity act
trivially on the circle space `W` and let `p = 0` in `K`. Then the multiplication by `t` is
injective on `H^*(W_{S¹}, B_{S¹}; M)`. -/
theorem injective_mulT_of_roots (hK : (p : K) = 0) (n : ℕ) :
    Function.Injective (mulT M B n) := by
  let B₀ : SubMulAction Circle (TrivialCircle W) :=
    { carrier := (B : Set W)
      smul_mem' := fun _ _ h ↦ h }
  let f := borelOf (untwist hp hW) (untwist_smul hp hW)
  let g := borelOf (retwist hp hW) (retwist_smul hp hW)
  have hf : MapsTo f (borelPart (powerPart p B₀)) (borelPart (powerPart p B)) :=
    mapsTo_borelOf _ _ fun x hx ↦ B.smul_mem _ hx
  have hg : MapsTo g (borelPart (powerPart p B)) (borelPart (powerPart p B₀)) :=
    mapsTo_borelOf _ _ fun x hx ↦ B.smul_mem _ hx
  have hfg : f.comp g = ContinuousMap.id _ := ContinuousMap.ext fun z ↦
    Quotient.inductionOn z fun w ↦ congrArg (fun x ↦ Quotient.mk _ (w.1, x))
      (untwist_retwist hp hW w.2)
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
  let c := pairMap (powerProj p (V := W)) (mapsTo_powerProj p B)
  let x₁ := rel M (pairMap f hf) n (rel M c n x)
  have hx₁ : relCup M (borelPart (powerPart p B₀))
      (CircleBorel.baseChern K (PowerCircle p × TrivialCircle W)) n (n + 2) (add_comm 2 n) x₁
        = 0 := by
    have h₁ := rel_relCup M (powerProj p (V := W)) (mapsTo_powerProj p B)
      (CircleBorel.baseChern K W) n (n + 2) (add_comm 2 n) x
    have h₂ := rel_relCup M f hf (CircleBorel.baseChern K (PowerCircle p × W)) n (n + 2)
      (add_comm 2 n) (rel M c n x)
    have h₃ : cohomologyMap (TopCat.ofHom (powerProj p (V := W))) 2 (CircleBorel.baseChern K W) =
        CircleBorel.baseChern K (PowerCircle p × W) :=
      baseChern_borelOf K (X := PowerCircle p × W) ContinuousMap.snd fun _ _ ↦ rfl
    have h₄ : cohomologyMap (TopCat.ofHom f) 2 (CircleBorel.baseChern K (PowerCircle p × W)) =
        CircleBorel.baseChern K (PowerCircle p × TrivialCircle W) := baseChern_borelOf K _ _
    rw [h₃] at h₁
    rw [h₄] at h₂
    refine h₂.symm.trans ((congrArg _ (h₁.symm.trans ?_)).trans (map_zero _))
    exact (congrArg _ hx).trans (map_zero _)
  have hx₂ : x₁ = 0 := injective_mulT_power p M B₀ hK (injective_mulT_trivial M B₀) n
    (hx₁.trans (map_zero _).symm)
  have hx₃ : rel M c n x = 0 := by
    have h := (rel_pairMap_comp M hg hf n (rel M c n x)).symm.trans
      ((congrArg (rel M (pairMap g hg) n) hx₂).trans (map_zero _))
    simp only [hfg] at h
    exact (rel_pairMap_id M _ n _).symm.trans h
  exact injective_rel_powerProj p M B hK n (hx₃.trans (map_zero _).symm)

end Roots

end TopComb.PeriodicExtensions
