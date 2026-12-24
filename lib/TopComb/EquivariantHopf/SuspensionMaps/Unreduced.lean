module

public import TopComb.GCW.HopfTheorem.GSuspension

/-!
# The unreduced suspension of a `G`-space

Let `X` be a `G`-space. The unreduced suspension `σX` is the quotient of `I × X` in which `0 × X`
and `1 × X` are identified to a point each, with `σ∅ = S⁰`. The two points are fixed under `G`.
T. tom Dieck, *Transformation Groups*, p. 129.

We construct `σX` by gluing `I × X` to the two poles along `{0, 1} × X`, so that `σ∅` consists of
the two poles.

* `TopComb.GUSuspension X`, with the points `GUSuspension.mk t x` and `GUSuspension.pole b`.
* `TopComb.GUSuspension.lift`, `TopComb.GUSuspension.lift₂`: maps and homotopies on `σX`.
* `TopComb.GUSuspension.height`: the function `[t, x] ↦ t`.
* `TopComb.GUSuspension.map`: the map `σf` for a `G`-map `f`.
-/

@[expose] public section

noncomputable section

open Set Topology unitInterval

namespace TopComb

/-- The two poles of an unreduced suspension; the pole `false` lies at the height `0`, the pole
`true` at the height `1`. The group acts trivially. -/
structure SuspensionPole where
  /-- Whether the pole is the one of height `1`. -/
  top : Bool

namespace SuspensionPole

instance : TopologicalSpace SuspensionPole := ⊥

instance : DiscreteTopology SuspensionPole := ⟨rfl⟩

instance (G : Type) [Group G] : MulAction G SuspensionPole where
  smul _ p := p
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

instance (G : Type) [Group G] [TopologicalSpace G] : ContinuousSMul G SuspensionPole :=
  ⟨continuous_snd⟩

end SuspensionPole

/-- The subset `{0, 1} × X` of `I × X`. -/
def suspensionEnds (X : Type) : Set (GCyl X) := {p | p.1 = 0 ∨ p.1 = 1}

open Classical in
/-- The map from `{0, 1} × X` to the poles. -/
def suspensionEndsMap (X : Type) (p : suspensionEnds X) : SuspensionPole := ⟨decide (p.1.1 = 1)⟩

theorem isEquivariantGluing_suspension (G X : Type) [Group G] [MulAction G X] :
    AdjunctionSpace.IsEquivariantGluing G (suspensionEnds X) (suspensionEndsMap X) :=
  ⟨fun _ _ h ↦ h, fun _ _ ↦ rfl⟩

/-- The **unreduced suspension** `σX`. -/
def GUSuspension (X : Type) : Type := AdjunctionSpace (suspensionEnds X) (suspensionEndsMap X)

namespace GUSuspension

variable {G : Type} [Group G] {X : Type}

instance [TopologicalSpace X] : TopologicalSpace (GUSuspension X) :=
  inferInstanceAs (TopologicalSpace (AdjunctionSpace (suspensionEnds X) (suspensionEndsMap X)))

instance [MulAction G X] : MulAction G (GUSuspension X) :=
  AdjunctionSpace.mulAction (isEquivariantGluing_suspension G X)

/-- The point `[t, x]` of `σX`. -/
def mk (t : I) (x : X) : GUSuspension X := AdjunctionSpace.inl (show GCyl X from (t, x))

variable (X) in
/-- The poles of `σX`. The pole of height `0` is the base point. -/
def pole (b : Bool) : GUSuspension X := AdjunctionSpace.inr ⟨b⟩

theorem mk_zero (x : X) : mk 0 x = pole X false :=
  (AdjunctionSpace.inl_eq_inr_of_mem (A := suspensionEnds X) (f := suspensionEndsMap X)
    (x := ((0, x) : I × X)) (.inl rfl)).trans (congrArg (fun b ↦ pole X b)
      (decide_eq_false zero_ne_one))

theorem mk_one (x : X) : mk 1 x = pole X true :=
  (AdjunctionSpace.inl_eq_inr_of_mem (A := suspensionEnds X) (f := suspensionEndsMap X)
    (x := ((1, x) : I × X)) (.inr rfl)).trans (congrArg (fun b ↦ pole X b) (decide_eq_true rfl))

theorem mk_or_pole (z : GUSuspension X) : (∃ t x, mk t x = z) ∨ ∃ b, pole X b = z := by
  rcases AdjunctionSpace.inl_or_inr z with ⟨p, h⟩ | ⟨⟨b⟩, h⟩
  exacts [.inl ⟨p.1, p.2, h⟩, .inr ⟨b, h⟩]

/-- Two functions on `σX` agree if they agree on the points `[t, x]` and on the poles. -/
theorem hom_ext {Y : Type*} {f g : GUSuspension X → Y} (h : ∀ t x, f (mk t x) = g (mk t x))
    (hp : ∀ b, f (pole X b) = g (pole X b)) : f = g :=
  AdjunctionSpace.hom_ext (fun p ↦ h p.1 p.2) fun p ↦ hp p.top

section Action

variable [MulAction G X]

theorem smul_mk (g : G) (t : I) (x : X) : g • mk t x = mk t (g • x) := rfl

theorem smul_pole (g : G) (b : Bool) : g • pole X b = pole X b := rfl

instance [TopologicalSpace X] [TopologicalSpace G] [LocallyCompactSpace G] [ContinuousSMul G X] :
    ContinuousSMul G (GUSuspension X) :=
  AdjunctionSpace.continuousSMul (isEquivariantGluing_suspension G X)

end Action

variable [TopologicalSpace X]

theorem continuous_mk : Continuous fun p : I × X ↦ mk p.1 p.2 :=
  AdjunctionSpace.continuous_inl.comp GCyl.homeomorphProd.symm.continuous

@[fun_prop]
theorem continuous_mk_comp {T : Type*} [TopologicalSpace T] {t : T → I} {x : T → X}
    (ht : Continuous t) (hx : Continuous x) : Continuous fun z ↦ mk (t z) (x z) :=
  continuous_mk.comp (ht.prodMk hx)

/-- A function on `W × σX`, for locally compact `W`, is continuous if it is continuous on
`W × (I × X)` and on the poles. -/
theorem continuous_prod_iff {W Y : Type*} [TopologicalSpace W] [LocallyCompactSpace W]
    [TopologicalSpace Y] {f : W × GUSuspension X → Y} :
    Continuous f ↔ (Continuous fun p : W × I × X ↦ f (p.1, mk p.2.1 p.2.2)) ∧
      ∀ b, Continuous fun w ↦ f (w, pole X b) := by
  refine AdjunctionSpace.continuous_prod_iff.trans (and_congr ⟨fun h ↦ ?_, fun h ↦ ?_⟩ ?_)
  · exact h.comp (continuous_id.prodMap GCyl.homeomorphProd.symm.continuous)
  · exact h.comp (continuous_id.prodMap GCyl.homeomorphProd.continuous)
  · refine ⟨fun h b ↦ h.comp (continuous_id.prodMk continuous_const), fun h ↦ ?_⟩
    exact continuous_prod_of_discrete_right.2 fun p ↦ h p.top

/-- A function on `σX` is continuous if it is continuous on `I × X`. -/
theorem continuous_iff {Y : Type*} [TopologicalSpace Y] {f : GUSuspension X → Y} :
    Continuous f ↔ Continuous fun p : I × X ↦ f (mk p.1 p.2) := by
  refine ⟨fun h ↦ h.comp continuous_mk, fun h ↦ ?_⟩
  have h1 : Continuous fun p : Unit × GUSuspension X ↦ f p.2 :=
    continuous_prod_iff.2 ⟨h.comp continuous_snd, fun b ↦
      (continuous_const : Continuous fun _ : Unit ↦ f (pole X b))⟩
  exact h1.comp (continuous_const.prodMk continuous_id : Continuous fun z ↦ (((), z) : Unit × _))

section Lift

variable {Y : Type} [TopologicalSpace Y]

/-- The function on `σX` given by a function on `I × X` and the values on the poles. -/
def liftFun (F : I × X → Y) (y : Bool → Y) (h0 : ∀ x, F (0, x) = y false)
    (h1 : ∀ x, F (1, x) = y true) : GUSuspension X → Y :=
  Quot.lift (Sum.elim (fun p : GCyl X ↦ F (p.1, p.2)) fun p ↦ y p.top) (by
    classical
    rintro _ _ ⟨⟨⟨t, x⟩, hp⟩⟩
    rcases hp with (rfl : t = 0) | (rfl : t = 1)
    · exact (h0 x).trans (congrArg y (decide_eq_false zero_ne_one).symm)
    · exact (h1 x).trans (congrArg y (decide_eq_true rfl).symm))

/-- The map on `σX` given by a map on `I × X` and the values on the poles. -/
def lift (F : C(I × X, Y)) (y : Bool → Y) (h0 : ∀ x, F (0, x) = y false)
    (h1 : ∀ x, F (1, x) = y true) : C(GUSuspension X, Y) :=
  ⟨liftFun F y h0 h1, continuous_iff.2 F.continuous⟩

@[simp]
theorem lift_mk (F : C(I × X, Y)) (y : Bool → Y) (h0 h1) (t : I) (x : X) :
    lift F y h0 h1 (mk t x) = F (t, x) := rfl

@[simp]
theorem lift_pole (F : C(I × X, Y)) (y : Bool → Y) (h0 h1) (b : Bool) :
    lift F y h0 h1 (pole X b) = y b := rfl

/-- The homotopy on `σX` given by a homotopy on `I × X` and paths for the poles. -/
def lift₂ (F : C(I × I × X, Y)) (y : Bool → C(I, Y)) (h0 : ∀ s x, F (s, 0, x) = y false s)
    (h1 : ∀ s x, F (s, 1, x) = y true s) : C(I × GUSuspension X, Y) :=
  ⟨fun p ↦ liftFun (fun x ↦ F (p.1, x)) (fun b ↦ y b p.1) (h0 p.1) (h1 p.1) p.2,
    continuous_prod_iff.2 ⟨F.continuous, fun b ↦ (y b).continuous⟩⟩

@[simp]
theorem lift₂_mk (F : C(I × I × X, Y)) (y : Bool → C(I, Y)) (h0 h1) (s t : I) (x : X) :
    lift₂ F y h0 h1 (s, mk t x) = F (s, t, x) := rfl

@[simp]
theorem lift₂_pole (F : C(I × I × X, Y)) (y : Bool → C(I, Y)) (h0 h1) (s : I) (b : Bool) :
    lift₂ F y h0 h1 (s, pole X b) = y b s := rfl

end Lift

/-- The height `[t, x] ↦ t`. -/
def height : C(GUSuspension X, I) :=
  lift ContinuousMap.fst (fun b ↦ bif b then 1 else 0) (fun _ ↦ rfl) fun _ ↦ rfl

@[simp]
theorem height_mk (t : I) (x : X) : height (mk t x) = t := rfl

theorem height_pole (b : Bool) : height (pole X b) = bif b then 1 else 0 := rfl

theorem height_eq_zero_iff {z : GUSuspension X} : height z = 0 ↔ z = pole X false := by
  rcases mk_or_pole z with ⟨t, x, rfl⟩ | ⟨b, rfl⟩
  · refine ⟨fun h ↦ ?_, fun h ↦ (congrArg height h).trans rfl⟩
    rw [height_mk] at h
    rw [h, mk_zero]
  · cases b
    · exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
    · refine ⟨fun h ↦ absurd h one_ne_zero, fun h ↦ ?_⟩
      exact (congrArg height h).trans rfl

theorem height_eq_one_iff {z : GUSuspension X} : height z = 1 ↔ z = pole X true := by
  rcases mk_or_pole z with ⟨t, x, rfl⟩ | ⟨b, rfl⟩
  · refine ⟨fun h ↦ ?_, fun h ↦ (congrArg height h).trans rfl⟩
    rw [height_mk] at h
    rw [h, mk_one]
  · cases b
    · refine ⟨fun h ↦ absurd h zero_ne_one, fun h ↦ ?_⟩
      exact (congrArg height h).trans rfl
    · exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩

omit [TopologicalSpace X] in
/-- Outside the poles the coordinates are determined. -/
theorem mk_eq_mk_iff {t t' : I} {x x' : X} (h0 : t ≠ 0) (h1 : t ≠ 1) :
    mk t x = mk t' x' ↔ t = t' ∧ x = x' := by
  refine (AdjunctionSpace.inl_eq_inl_iff (A := suspensionEnds X) (x := ((t, x) : I × X))
    (not_or.2 ⟨h0, h1⟩)).trans ?_
  exact Prod.mk.injEq _ _ _ _ ▸ Iff.rfl

variable [MulAction G X]

theorem height_smul (g : G) (z : GUSuspension X) : height (g • z) = height z := by
  rcases mk_or_pole z with ⟨t, x, rfl⟩ | ⟨b, rfl⟩ <;> rfl

section Map

variable {Y Z : Type} [TopologicalSpace Y] [MulAction G Y] [TopologicalSpace Z] [MulAction G Z]

/-- The **suspension** `σf : σX → σY`, `[t, x] ↦ [t, f(x)]`, of a `G`-map `f`. -/
def map (f : GMap G X Y) : GMap G (GUSuspension X) (GUSuspension Y) :=
  ⟨lift ⟨fun p ↦ mk p.1 (f.1 p.2), by fun_prop⟩ (pole Y) (fun _ ↦ mk_zero _) fun _ ↦ mk_one _,
    fun g z ↦ by
    rcases mk_or_pole z with ⟨t, x, rfl⟩ | ⟨b, rfl⟩
    · exact congrArg (mk t) (f.2 g x)
    · rfl⟩

@[simp]
theorem map_mk (f : GMap G X Y) (t : I) (x : X) : (map f).1 (mk t x) = mk t (f.1 x) := rfl

@[simp]
theorem map_pole (f : GMap G X Y) (b : Bool) : (map f).1 (pole X b) = pole Y b := rfl

theorem height_map (f : GMap G X Y) (z : GUSuspension X) : height ((map f).1 z) = height z := by
  rcases mk_or_pole z with ⟨t, x, rfl⟩ | ⟨b, rfl⟩ <;> rfl

/-- The construction is compatible with `G`-homotopies. -/
theorem isPointedGHomotopic_map {f f' : GMap G X Y} (h : IsGHomotopic G f.1 f'.1) :
    IsPointedGHomotopic G (pole X false) (pole Y false) (map f).1 (map f').1 := by
  obtain ⟨F, hG, h0, h1⟩ := h
  refine ⟨lift₂ ⟨fun p ↦ mk p.2.1 (F (p.1, p.2.2)), by fun_prop⟩ (fun b ↦ .const _ (pole Y b))
    (fun _ _ ↦ mk_zero _) (fun _ _ ↦ mk_one _), fun g s z ↦ ?_, fun _ ↦ rfl, fun z ↦ ?_, fun z ↦ ?_⟩
  · rcases mk_or_pole z with ⟨t, x, rfl⟩ | ⟨b, rfl⟩
    · exact congrArg (mk t) (hG g s x)
    · rfl
  · rcases mk_or_pole z with ⟨t, x, rfl⟩ | ⟨b, rfl⟩
    · exact congrArg (mk t) (h0 x)
    · rfl
  · rcases mk_or_pole z with ⟨t, x, rfl⟩ | ⟨b, rfl⟩
    · exact congrArg (mk t) (h1 x)
    · rfl

end Map

end GUSuspension

end TopComb
