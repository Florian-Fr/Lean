module

public import TopComb.GCW.HopfTheorem.Pointed
public import TopComb.GCW.BorelCofibration
public import TopComb.GCW.Cylinder
public import TopComb.GCW.Quotient
public import Mathlib.Analysis.Convex.Topology

/-!
# The suspension of a pointed `G`-space and sums of maps

Let `A` be a `G`-space with a fixed point `a₀`. T. tom Dieck, *Transformation Groups*, p. 129.

* `TopComb.GSuspension ha`: the suspension `ΣA = S¹ ∧ A`, as the quotient of `I × A` by
  `{0, 1} × A ∪ I × a₀`. The point `q(t, a)` is `TopComb.GSuspension.q ha t a`.
* `TopComb.GSuspension.lift`, `TopComb.GSuspension.lift₂`: maps and homotopies on `ΣA`.
* `TopComb.GSuspension.reparam`: the self-maps `q(t, a) ↦ q(θ(t), a)`.
* `TopComb.GSuspension.add`, `TopComb.GSuspension.neg`: the sum and the inverse of pointed `G`-maps
  `ΣA → Y`, with the reparametrizations `t ↦ min(1, 3t)` and `t ↦ max(0, 3t - 2)`.
* `TopComb.GSuspension.complex`: if `A` is a pointed `G`-complex, `ΣA` is a `G`-complex;
  `TopComb.GSuspension.isGCofibration`: the inclusion of its base point is a `G`-cofibration.
* `TopComb.GSuspension.map`: the map induced by a pointed `G`-map.
-/

@[expose] public section

noncomputable section

open Set Topology unitInterval

namespace TopComb

/-! ### Reparametrizations of the interval -/

/-- The function `t ↦ min(1, 3t)` on `I`. -/
def rampUp : C(I, I) := ⟨fun t ↦ projIcc 0 1 zero_le_one (3 * (t : ℝ)),
  continuous_projIcc.comp (by fun_prop)⟩

/-- The function `t ↦ max(0, 3t - 2)` on `I`. -/
def rampDown : C(I, I) := ⟨fun t ↦ projIcc 0 1 zero_le_one (3 * (t : ℝ) - 2),
  continuous_projIcc.comp (by fun_prop)⟩

theorem rampUp_zero : rampUp 0 = 0 := projIcc_of_le_left zero_le_one (by simp)

theorem rampUp_eq_one {t : I} (ht : (1 : ℝ) / 3 ≤ t) : rampUp t = 1 :=
  projIcc_of_right_le zero_le_one (by linarith)

theorem rampDown_eq_zero {t : I} (ht : (t : ℝ) ≤ 2 / 3) : rampDown t = 0 :=
  projIcc_of_le_left zero_le_one (by linarith)

theorem rampDown_one : rampDown 1 = 1 := projIcc_of_right_le zero_le_one (by norm_num)

/-- The convex combination `(1 - s) x + s y` in `I`. -/
def convexI : C(I × I × I, I) :=
  ⟨fun p ↦ ⟨(1 - (p.1 : ℝ)) * p.2.1 + p.1 * p.2.2, by
    obtain ⟨⟨s, hs0, hs1⟩, ⟨x, hx0, hx1⟩, ⟨y, hy0, hy1⟩⟩ := p
    constructor
    · change 0 ≤ (1 - s) * x + s * y
      have := mul_nonneg (sub_nonneg.2 hs1) hx0
      have := mul_nonneg hs0 hy0
      linarith
    · change (1 - s) * x + s * y ≤ 1
      nlinarith⟩, by fun_prop⟩

theorem convexI_zero (x y : I) : convexI (0, x, y) = x := Subtype.ext (by simp [convexI])

theorem convexI_one (x y : I) : convexI (1, x, y) = y := Subtype.ext (by simp [convexI])

theorem convexI_self (s x : I) : convexI (s, x, x) = x := Subtype.ext (by simp [convexI]; ring)

variable {G : Type} [Group G] {A : Type} [MulAction G A] [TopologicalSpace A] {a₀ : A}

omit [TopologicalSpace A] in
/-- The invariant subset `{0, 1} × A ∪ I × a₀` of `I × A`. -/
def suspensionBase (ha : ∀ g : G, g • a₀ = a₀) : SubMulAction G (GCyl A) where
  carrier := RelGCWComplex.cylBase (C := univ) (D := {a₀})
  smul_mem' g _ hp := hp.imp id fun h ↦ (congrArg (g • ·) h).trans (ha g)

/-- The **suspension** `ΣA = S¹ ∧ A` of a `G`-space with a fixed base point. -/
abbrev GSuspension (ha : ∀ g : G, g • a₀ = a₀) : Type := Collapse (suspensionBase ha)

namespace GSuspension

variable (ha : ∀ g : G, g • a₀ = a₀)

/-- The point `q(t, a)` of the suspension. -/
def q (t : I) (a : A) : GSuspension ha := Collapse.mk _ (GCyl.homeomorphProd.symm (t, a))

/-- The base point of the suspension. -/
abbrev pt : GSuspension ha := Collapse.pt _

theorem q_eq_pt_iff {t : I} {a : A} : q ha t a = pt ha ↔ (t = 0 ∨ t = 1) ∨ a = a₀ :=
  Collapse.mk_eq_pt_iff.trans ⟨fun h ↦ h.imp And.left id, fun h ↦ h.imp (⟨·, trivial⟩) id⟩

theorem q_zero (a : A) : q ha 0 a = pt ha := (q_eq_pt_iff ha).2 (.inl (.inl rfl))

theorem q_one (a : A) : q ha 1 a = pt ha := (q_eq_pt_iff ha).2 (.inl (.inr rfl))

theorem q_base (t : I) : q ha t a₀ = pt ha := (q_eq_pt_iff ha).2 (.inr rfl)

theorem q_of_mem {t : I} (ht : t = 0 ∨ t = 1) (a : A) : q ha t a = pt ha :=
  (q_eq_pt_iff ha).2 (.inl ht)

theorem smul_q (g : G) (t : I) (a : A) : g • q ha t a = q ha t (g • a) := rfl

omit [TopologicalSpace A] in
theorem smul_pt (g : G) : g • pt ha = pt ha := rfl

theorem exists_q (z : GSuspension ha) : ∃ t a, q ha t a = z := by
  rcases Collapse.mk_or_pt z with ⟨p, hp⟩ | rfl
  · exact ⟨p.1, p.2, hp⟩
  · exact ⟨0, a₀, q_zero ha a₀⟩

theorem continuous_q : Continuous fun p : I × A ↦ q ha p.1 p.2 :=
  Collapse.continuous_mk.comp GCyl.homeomorphProd.symm.continuous

@[fun_prop]
theorem continuous_q_comp {T : Type} [TopologicalSpace T] {t : T → I} {a : T → A}
    (ht : Continuous t) (h : Continuous a) : Continuous fun x ↦ q ha (t x) (a x) :=
  (continuous_q ha).comp (ht.prodMk h)

theorem isClosed_iff {S : Set (GSuspension ha)} :
    IsClosed S ↔ IsClosed {p : I × A | q ha p.1 p.2 ∈ S} :=
  Collapse.isClosed_iff.trans GCyl.isClosed_toProdSet.symm

theorem continuous_iff {Y : Type} [TopologicalSpace Y] {f : GSuspension ha → Y} :
    Continuous f ↔ Continuous fun p : I × A ↦ f (q ha p.1 p.2) := by
  refine ⟨fun h ↦ h.comp (continuous_q ha), fun h ↦ continuous_iff_isClosed.2 fun S hS ↦ ?_⟩
  exact (isClosed_iff ha).2 (hS.preimage h)

/-- A function on `I × ΣA` is continuous if it is continuous on `I × (I × A)`. -/
theorem continuous_prod_iff {Y : Type} [TopologicalSpace Y] {f : I × GSuspension ha → Y} :
    Continuous f ↔ Continuous fun p : I × I × A ↦ f (p.1, q ha p.2.1 p.2.2) := by
  constructor
  · exact fun h ↦ h.comp (continuous_fst.prodMk ((continuous_q ha).comp continuous_snd))
  intro h
  have h1 (z : GSuspension ha) : Continuous fun s : I ↦ f (s, z) := by
    obtain ⟨t, a, rfl⟩ := exists_q ha z
    exact h.comp (by fun_prop : Continuous fun s : I ↦ (s, t, a))
  let c : C(I × A, C(I, Y)) := ContinuousMap.curry
    ⟨fun p : (I × A) × I ↦ f (p.2, q ha p.1.1 p.1.2),
      h.comp (by fun_prop : Continuous fun p : (I × A) × I ↦ (p.2, p.1.1, p.1.2))⟩
  let F : C(GSuspension ha, C(I, Y)) :=
    ⟨fun z ↦ ⟨fun s ↦ f (s, z), h1 z⟩, (continuous_iff ha).2 c.continuous⟩
  exact (ContinuousEval.continuous_eval.comp
    ((F.continuous.comp continuous_snd).prodMk continuous_fst) :
      Continuous fun p : I × GSuspension ha ↦ F p.2 p.1)

/-- The preimage of the base point is closed. -/
theorem isClosed_suspensionBase (ha₀ : IsClosed ({a₀} : Set A)) :
    IsClosed {p : I × A | q ha p.1 p.2 = pt ha} := by
  have : {p : I × A | q ha p.1 p.2 = pt ha} =
      ({p | p.1 = 0} ∪ {p | p.1 = 1}) ∪ {p | p.2 ∈ ({a₀} : Set A)} := by
    ext p
    exact q_eq_pt_iff ha
  rw [this]
  exact ((isClosed_eq continuous_fst continuous_const).union
    (isClosed_eq continuous_fst continuous_const)).union (ha₀.preimage continuous_snd)

section Lift

variable {Y : Type} [TopologicalSpace Y] {y₀ : Y}

/-- The function on `ΣA` given by a function on `I × A`. -/
def liftFun (F : I × A → Y) (y₀ : Y)
    (hF : ∀ t a, (t = 0 ∨ t = 1) ∨ a = a₀ → F (t, a) = y₀) : GSuspension ha → Y :=
  Quot.lift (Sum.elim (fun p : GCyl A ↦ F (p.1, p.2)) fun _ ↦ y₀) (by
    rintro _ _ ⟨⟨p, hp⟩⟩
    exact hF p.1 p.2 (hp.imp And.left id))

omit [TopologicalSpace Y] in
theorem liftFun_q (F : I × A → Y) (hF : ∀ t a, (t = 0 ∨ t = 1) ∨ a = a₀ → F (t, a) = y₀) (t : I)
    (a : A) : liftFun ha F y₀ hF (q ha t a) = F (t, a) := rfl

omit [TopologicalSpace A] [TopologicalSpace Y] in
theorem liftFun_pt (F : I × A → Y) (hF : ∀ t a, (t = 0 ∨ t = 1) ∨ a = a₀ → F (t, a) = y₀) :
    liftFun ha F y₀ hF (pt ha) = y₀ := rfl

/-- The map on `ΣA` given by a map on `I × A`. -/
def lift (F : C(I × A, Y)) (y₀ : Y) (hF : ∀ t a, (t = 0 ∨ t = 1) ∨ a = a₀ → F (t, a) = y₀) :
    C(GSuspension ha, Y) :=
  ⟨liftFun ha F y₀ hF, (continuous_iff ha).2 F.continuous⟩

/-- The homotopy on `ΣA` given by a homotopy on `I × A`. -/
def lift₂ (F : C(I × I × A, Y)) (y₀ : Y)
    (hF : ∀ s t a, (t = 0 ∨ t = 1) ∨ a = a₀ → F (s, t, a) = y₀) : C(I × GSuspension ha, Y) :=
  ⟨fun p ↦ liftFun ha (fun x ↦ F (p.1, x)) y₀ (hF p.1) p.2,
    (continuous_prod_iff ha).2 F.continuous⟩

variable [MulAction G Y]

/-- A pointed homotopy through `G`-maps on `ΣA`, from a homotopy on `I × A`. -/
theorem isPointedGHomotopic_of_lift {f f' : C(GSuspension ha, Y)}
    (F : C(I × I × A, Y)) (hF : ∀ s t a, (t = 0 ∨ t = 1) ∨ a = a₀ → F (s, t, a) = y₀)
    (hG : ∀ (g : G) s t a, F (s, t, g • a) = g • F (s, t, a))
    (h0 : ∀ t a, F (0, t, a) = f (q ha t a)) (h1 : ∀ t a, F (1, t, a) = f' (q ha t a)) :
    IsPointedGHomotopic G (pt ha) y₀ f f' := by
  refine ⟨lift₂ ha F y₀ hF, fun g s z ↦ ?_, fun _ ↦ rfl, fun z ↦ ?_, fun z ↦ ?_⟩
  · obtain ⟨t, a, rfl⟩ := exists_q ha z
    exact hG g s t a
  · obtain ⟨t, a, rfl⟩ := exists_q ha z
    exact h0 t a
  · obtain ⟨t, a, rfl⟩ := exists_q ha z
    exact h1 t a

end Lift

section Reparam

/-- The self-map `q(t, a) ↦ q(θ(t), a)` of `ΣA`, for `θ` with `θ(0), θ(1) ∈ {0, 1}`. -/
def reparam (θ : C(I, I)) (h0 : θ 0 = 0 ∨ θ 0 = 1) (h1 : θ 1 = 0 ∨ θ 1 = 1) :
    GMap G (GSuspension ha) (GSuspension ha) :=
  ⟨lift ha ⟨fun p ↦ q ha (θ p.1) p.2, by fun_prop⟩ (pt ha) (by
        rintro t a ((rfl | rfl) | rfl)
        exacts [q_of_mem ha h0 a, q_of_mem ha h1 a, q_base ha _]), fun g z ↦ by
    obtain ⟨t, a, rfl⟩ := exists_q ha z
    rfl⟩

theorem reparam_q (θ : C(I, I)) (h0 h1) (t : I) (a : A) :
    (reparam ha θ h0 h1).1 (q ha t a) = q ha (θ t) a := rfl

theorem reparam_pt (θ : C(I, I)) (h0 h1) : (reparam ha θ h0 h1).1 (pt ha) = pt ha := rfl

/-- A reparametrization which fixes the end points is homotopic to the identity. -/
theorem isPointedGHomotopic_reparam (θ : C(I, I)) (h0 : θ 0 = 0) (h1 : θ 1 = 1) :
    IsPointedGHomotopic G (pt ha) (pt ha) (ContinuousMap.id _)
      (reparam ha θ (.inl h0) (.inr h1)).1 := by
  refine isPointedGHomotopic_of_lift ha (y₀ := pt ha)
    ⟨fun p ↦ q ha (convexI (p.1, p.2.1, θ p.2.1)) p.2.2, by fun_prop⟩
    ?_ (fun _ _ _ _ ↦ rfl) (fun t a ↦ ?_) fun t a ↦ ?_
  · rintro s t a ((rfl | rfl) | rfl)
    · change q ha (convexI (s, 0, θ 0)) a = _
      rw [h0, convexI_self, q_zero]
    · change q ha (convexI (s, 1, θ 1)) a = _
      rw [h1, convexI_self, q_one]
    · exact q_base ha _
  · change q ha (convexI (0, t, θ t)) a = _
    rw [convexI_zero]
    rfl
  · change q ha (convexI (1, t, θ t)) a = _
    rw [convexI_one]
    rfl

end Reparam

section Sum

variable {Y : Type} [TopologicalSpace Y] [MulAction G Y] {y₀ : Y}

omit [MulAction G Y] in
/-- The glued function is continuous. -/
theorem continuous_glue {T : Type} [TopologicalSpace T] {τ : T → I} (hτ : Continuous τ)
    {u v : T × GSuspension ha → Y} {x : T → A} (y : T → Y)
    (hu : ∀ c, u (c, pt ha) = y c) (hv : ∀ c, v (c, pt ha) = y c)
    (hu' : Continuous fun c ↦ u (c, q ha (rampUp (τ c)) (x c)))
    (hv' : Continuous fun c ↦ v (c, q ha (rampDown (τ c)) (x c))) :
    Continuous fun c ↦ if (τ c : ℝ) ≤ 1 / 2 then u (c, q ha (rampUp (τ c)) (x c)) else
      v (c, q ha (rampDown (τ c)) (x c)) := by
  refine Continuous.if_le hu' hv' (by fun_prop) continuous_const fun c hc ↦ ?_
  rw [rampUp_eq_one (by rw [hc]; norm_num), rampDown_eq_zero (by rw [hc]; norm_num), q_one,
    q_zero, hu, hv]

/-- The **sum** `f + f'` of pointed `G`-maps `ΣA → Y`: it is `f(q(min(1, 3t), a))` for `t ≤ 1/2`,
and `f'(q(max(0, 3t - 2), a))` for `t ≥ 1/2`. -/
def add (f f' : PointedGMap G (pt ha) y₀) : PointedGMap G (pt ha) y₀ :=
  ⟨lift ha ⟨fun p ↦ if (p.1 : ℝ) ≤ 1 / 2 then f.1 (q ha (rampUp p.1) p.2) else
        f'.1 (q ha (rampDown p.1) p.2),
      continuous_glue ha (u := fun c ↦ f.1 c.2) (v := fun c ↦ f'.1 c.2) continuous_fst
        (fun _ ↦ y₀) (fun _ ↦ f.2.2) (fun _ ↦ f'.2.2)
        (by fun_prop) (by fun_prop)⟩ y₀ (by
      rintro t a h
      change (if (t : ℝ) ≤ 1 / 2 then f.1 (q ha (rampUp t) a) else
        f'.1 (q ha (rampDown t) a)) = y₀
      rcases h with (rfl | rfl) | rfl
      · rw [ite_eq_left (by simp), rampUp_zero, q_zero, f.2.2]
      · rw [ite_eq_right (by norm_num), rampDown_one, q_one, f'.2.2]
      · rw [q_base, q_base, f.2.2, f'.2.2, ite_self]),
    fun g z ↦ by
      obtain ⟨t, a, rfl⟩ := exists_q ha z
      change (if (t : ℝ) ≤ 1 / 2 then f.1 (g • q ha (rampUp t) a) else
        f'.1 (g • q ha (rampDown t) a)) = g • if (t : ℝ) ≤ 1 / 2 then _ else _
      rw [f.2.1, f'.2.1, ← smul_ite]
      rfl, rfl⟩

theorem add_of_le (f f' : PointedGMap G (pt ha) y₀) {t : I} (ht : (t : ℝ) ≤ 1 / 2) (a : A) :
    (add ha f f').1 (q ha t a) = f.1 (q ha (rampUp t) a) :=
  ite_eq_left ht

theorem add_of_not_le (f f' : PointedGMap G (pt ha) y₀) {t : I} (ht : ¬ (t : ℝ) ≤ 1 / 2) (a : A) :
    (add ha f f').1 (q ha t a) = f'.1 (q ha (rampDown t) a) :=
  ite_eq_right ht

/-- The sum is compatible with pointed `G`-homotopy. -/
theorem isPointedGHomotopic_add {f₀ f₁ f₀' f₁' : PointedGMap G (pt ha) y₀}
    (h : IsPointedGHomotopic G (pt ha) y₀ f₀.1 f₁.1)
    (h' : IsPointedGHomotopic G (pt ha) y₀ f₀'.1 f₁'.1) :
    IsPointedGHomotopic G (pt ha) y₀ (add ha f₀ f₀').1 (add ha f₁ f₁').1 := by
  obtain ⟨F, hG, hF, h0, h1⟩ := h
  obtain ⟨F', hG', hF', h0', h1'⟩ := h'
  refine isPointedGHomotopic_of_lift ha (y₀ := y₀)
    ⟨fun p ↦ if (p.2.1 : ℝ) ≤ 1 / 2 then F (p.1, q ha (rampUp p.2.1) p.2.2) else
        F' (p.1, q ha (rampDown p.2.1) p.2.2),
      continuous_glue ha (T := I × I × A) (τ := fun p ↦ p.2.1) (x := fun p ↦ p.2.2)
        (u := fun c ↦ F (c.1.1, c.2)) (v := fun c ↦ F' (c.1.1, c.2)) (by fun_prop)
        (fun _ ↦ y₀) (fun c ↦ hF _) (fun c ↦ hF' _)
        (by fun_prop) (by fun_prop)⟩
    ?_ (fun g s t a ↦ ?_) (fun t a ↦ ?_) fun t a ↦ ?_
  · intro s t a h
    change (if (t : ℝ) ≤ 1 / 2 then F (s, q ha (rampUp t) a) else
      F' (s, q ha (rampDown t) a)) = y₀
    have hb : F (s, pt ha) = y₀ := hF s
    have hb' : F' (s, pt ha) = y₀ := hF' s
    rcases h with (rfl | rfl) | rfl
    · rw [ite_eq_left (by simp), rampUp_zero, q_zero, hb]
    · rw [ite_eq_right (by norm_num), rampDown_one, q_one, hb']
    · rw [q_base, q_base, hb, hb', ite_self]
  · change (if (t : ℝ) ≤ 1 / 2 then F (s, g • q ha (rampUp t) a) else
      F' (s, g • q ha (rampDown t) a)) = g • if (t : ℝ) ≤ 1 / 2 then _ else _
    rw [hG, hG', ← smul_ite]
  · exact congrArg₂ (fun u v ↦ if (t : ℝ) ≤ 1 / 2 then u else v) (h0 _) (h0' _)
  · exact congrArg₂ (fun u v ↦ if (t : ℝ) ≤ 1 / 2 then u else v) (h1 _) (h1' _)

/-- The **inverse** `q(t, a) ↦ f(q(1 - t, a))` of a pointed `G`-map. -/
def neg (f : PointedGMap G (pt ha) y₀) : PointedGMap G (pt ha) y₀ :=
  (f.toGMap.comp (reparam ha ⟨σ, continuous_symm⟩ (.inr symm_zero) (.inl symm_one))).toPointed f.2.2

theorem isPointedGHomotopic_neg {f₀ f₁ : PointedGMap G (pt ha) y₀}
    (h : IsPointedGHomotopic G (pt ha) y₀ f₀.1 f₁.1) :
    IsPointedGHomotopic G (pt ha) y₀ (neg ha f₀).1 (neg ha f₁).1 := by
  obtain ⟨F, hG, hF, h0, h1⟩ := h
  let r := reparam ha ⟨σ, continuous_symm⟩ (.inr symm_zero) (.inl symm_one)
  exact ⟨F.comp ⟨fun p ↦ (p.1, r.1 p.2), by fun_prop⟩, fun g t z ↦
    (congrArg (fun z ↦ F (t, z)) (r.2 g z)).trans (hG g t _), fun t ↦ hF t,
    fun z ↦ h0 _, fun z ↦ h1 _⟩

/-- The constant map, for a fixed point `y₀`. -/
def zero (hy : y₀ ∈ MulAction.fixedPoints G Y) : PointedGMap G (pt ha) y₀ :=
  ⟨ContinuousMap.const _ y₀, fun g _ ↦ (hy g).symm, rfl⟩

/-- The sum `f + (-f)` is pointed `G`-homotopic to the constant map. -/
theorem isPointedGHomotopic_add_neg (hy : y₀ ∈ MulAction.fixedPoints G Y)
    (f : PointedGMap G (pt ha) y₀) :
    IsPointedGHomotopic G (pt ha) y₀ (zero ha hy).1 (add ha f (neg ha f)).1 := by
  -- the function `t ↦ min(1, 3t)` for `t ≤ 1/2`, and `t ↦ 1 - max(0, 3t - 2)` for `t ≥ 1/2`
  let τ : C(I, I) := ⟨fun t ↦ if (t : ℝ) ≤ 1 / 2 then rampUp t else σ (rampDown t), by
    refine Continuous.if_le (by fun_prop) (by fun_prop) (by fun_prop) continuous_const
      fun t ht ↦ ?_
    rw [rampUp_eq_one (by rw [ht]; norm_num), rampDown_eq_zero (by rw [ht]; norm_num), symm_zero]⟩
  have hτ0 : τ 0 = 0 := (ite_eq_left (by simp)).trans rampUp_zero
  have hτ1 : τ 1 = 0 := (ite_eq_right (by norm_num)).trans (by rw [rampDown_one, symm_one])
  refine isPointedGHomotopic_of_lift ha (y₀ := y₀)
    ⟨fun p ↦ f.1 (q ha (convexI (p.1, 0, τ p.2.1)) p.2.2),
      by fun_prop⟩ ?_ (fun g s t a ↦ ?_)
    (fun t a ↦ ?_) fun t a ↦ ?_
  · rintro s t a ((rfl | rfl) | rfl)
    · change f.1 (q ha (convexI (s, 0, τ 0)) a) = _
      rw [hτ0, convexI_self, q_zero, f.2.2]
    · change f.1 (q ha (convexI (s, 0, τ 1)) a) = _
      rw [hτ1, convexI_self, q_zero, f.2.2]
    · exact (congrArg _ (q_base ha _)).trans f.2.2
  · exact f.2.1 g (q ha _ a)
  · change f.1 (q ha (convexI (0, 0, τ t)) a) = _
    rw [convexI_zero, q_zero, f.2.2]
    rfl
  · change f.1 (q ha (convexI (1, 0, τ t)) a) = _
    rw [convexI_one]
    by_cases ht : (t : ℝ) ≤ 1 / 2
    · rw [add_of_le ha _ _ ht, show τ t = rampUp t from ite_eq_left ht]
    · rw [add_of_not_le ha _ _ ht, show τ t = σ (rampDown t) from ite_eq_right ht]
      rfl

/-- The sum of pointed `G`-homotopy classes. -/
scoped instance : Add (PointedGHomotopySet G (pt ha) y₀) :=
  ⟨Quotient.map₂ (add ha) fun _ _ h _ _ h' ↦ isPointedGHomotopic_add ha h h'⟩

/-- The inverse of a pointed `G`-homotopy class. -/
scoped instance : Neg (PointedGHomotopySet G (pt ha) y₀) :=
  ⟨Quotient.map (neg ha) fun _ _ h ↦ isPointedGHomotopic_neg ha h⟩

theorem mk_add (f f' : PointedGMap G (pt ha) y₀) :
    PointedGHomotopySet.mk G (add ha f f') = .mk G f + .mk G f' := rfl

theorem mk_neg (f : PointedGMap G (pt ha) y₀) :
    PointedGHomotopySet.mk G (neg ha f) = -.mk G f := rfl

end Sum

section Map

variable {B : Type} [MulAction G B] [TopologicalSpace B] {b₀ : B} (hb : ∀ g : G, g • b₀ = b₀)

/-- The map `Σi : ΣB → ΣA` induced by a pointed `G`-map `i : B → A`. -/
def map (i : GMap G B A) (hi : i.1 b₀ = a₀) : GMap G (GSuspension hb) (GSuspension ha) :=
  ⟨lift hb ⟨fun p ↦ q ha p.1 (i.1 p.2), by fun_prop⟩ (pt ha)
    fun t b h ↦ (q_eq_pt_iff ha).2 (h.imp id fun h ↦ (congrArg _ h).trans hi), fun g z ↦ by
    obtain ⟨t, b, rfl⟩ := exists_q hb z
    exact congrArg (q ha t) (i.2 g b)⟩

theorem map_q (i : GMap G B A) (hi : i.1 b₀ = a₀) (t : I) (b : B) :
    (map ha hb i hi).1 (q hb t b) = q ha t (i.1 b) := rfl

/-- The suspension of a closed embedding is a closed embedding. -/
theorem isClosedEmbedding_map (i : GMap G B A) (hi : i.1 b₀ = a₀) (h : IsClosedEmbedding i.1)
    (ha₀ : IsClosed ({a₀} : Set A)) : IsClosedEmbedding (map ha hb i hi).1 := by
  refine .of_continuous_injective_isClosedMap (map ha hb i hi).1.continuous ?_ fun S hS ↦ ?_
  · intro z z' hz
    obtain ⟨t, b, rfl⟩ := exists_q hb z
    obtain ⟨t', b', rfl⟩ := exists_q hb z'
    rw [map_q, map_q] at hz
    have hpt {t : I} {b : B} (h' : q ha t (i.1 b) = pt ha) : q hb t b = pt hb :=
      (q_eq_pt_iff hb).2 (((q_eq_pt_iff ha).1 h').imp id fun h' ↦ h.injective (h'.trans hi.symm))
    by_cases h1 : q ha t (i.1 b) = pt ha
    · rw [hpt h1, hpt (hz.symm.trans h1)]
    · have h2 := (Collapse.mk_eq_mk_iff fun h' ↦ h1 (Collapse.mk_of_mem h')).1 hz
      obtain rfl : t = t' := congrArg Prod.fst h2
      rw [h.injective (congrArg Prod.snd h2)]
  · rw [isClosed_iff]
    have hc := (IsClosedEmbedding.id.prodMap h).isClosedMap _ ((isClosed_iff hb).1 hS)
    have hE := isClosed_suspensionBase ha ha₀
    have key (p : I × A) (hp : q ha p.1 p.2 ≠ pt ha) :
        q ha p.1 p.2 ∈ (map ha hb i hi).1 '' S ↔
          p ∈ Prod.map id i.1 '' {p : I × B | q hb p.1 p.2 ∈ S} := by
      constructor
      · rintro ⟨z, hz, hzp⟩
        obtain ⟨t, b, rfl⟩ := exists_q hb z
        have h2 := (Collapse.mk_eq_mk_iff fun h' ↦ hp (Collapse.mk_of_mem h')).1 hzp.symm
        exact ⟨(t, b), hz, h2.symm⟩
      · rintro ⟨⟨t, b⟩, hz, rfl⟩
        exact ⟨_, hz, rfl⟩
    by_cases hS' : pt hb ∈ S
    · convert hc.union hE using 1
      ext p
      by_cases hp : q ha p.1 p.2 = pt ha
      · exact iff_of_true ⟨_, hS', hp.symm⟩ (.inr hp)
      · exact (key p hp).trans ⟨.inl, fun h ↦ h.resolve_right hp⟩
    · convert hc using 1
      ext p
      by_cases hp : q ha p.1 p.2 = pt ha
      · refine iff_of_false ?_ ?_
        · rintro ⟨z, hz, hzp⟩
          obtain ⟨t, b, rfl⟩ := exists_q hb z
          refine hS' ?_
          rwa [show q hb t b = pt hb from (q_eq_pt_iff hb).2 (((q_eq_pt_iff ha).1
            (hzp.trans hp)).imp id fun h' ↦ h.injective (h'.trans hi.symm))] at hz
        · rintro ⟨⟨t, b⟩, hz, rfl⟩
          refine hS' ?_
          change q hb t b ∈ S at hz
          rwa [show q hb t b = pt hb from (q_eq_pt_iff hb).2 (((q_eq_pt_iff ha).1
            hp).imp id fun h' ↦ h.injective (h'.trans hi.symm))] at hz
      · exact key p hp

variable {Y : Type} [TopologicalSpace Y] [MulAction G Y] {y₀ : Y}

/-- Restriction along `Σi : ΣB → ΣA`. -/
def restrict (i : GMap G B A) (hi : i.1 b₀ = a₀) (f : PointedGMap G (pt ha) y₀) :
    PointedGMap G (pt hb) y₀ := (f.toGMap.comp (map ha hb i hi)).toPointed f.2.2

/-- Restriction is compatible with sums. -/
theorem restrict_add (i : GMap G B A) (hi : i.1 b₀ = a₀) (f f' : PointedGMap G (pt ha) y₀) :
    restrict ha hb i hi (add ha f f') =
      add hb (restrict ha hb i hi f) (restrict ha hb i hi f') := by
  refine Subtype.ext (ContinuousMap.ext fun z ↦ ?_)
  obtain ⟨t, b, rfl⟩ := exists_q hb z
  rfl

/-- Restriction is compatible with inverses. -/
theorem restrict_neg (i : GMap G B A) (hi : i.1 b₀ = a₀) (f : PointedGMap G (pt ha) y₀) :
    restrict ha hb i hi (neg ha f) = neg hb (restrict ha hb i hi f) := by
  refine Subtype.ext (ContinuousMap.ext fun z ↦ ?_)
  obtain ⟨t, b, rfl⟩ := exists_q hb z
  rfl

end Map

/-- Distinct points of `I × A` have distinct images outside the base point. -/
theorem q_injOn {p p' : I × A} (h : q ha p.1 p.2 = q ha p'.1 p'.2) (hp : q ha p.1 p.2 ≠ pt ha) :
    p = p' :=
  (Collapse.mk_eq_mk_iff fun h' ↦ hp (Collapse.mk_of_mem h')).1 h

/-- Saturated open subsets of `I × A` have open images. -/
theorem isOpen_image_q {S : Set (I × A)} (hS : IsOpen S)
    (hsat : ∀ p ∈ S, ∀ p', q ha p.1 p.2 = q ha p'.1 p'.2 → p' ∈ S) :
    IsOpen {z | ∃ p ∈ S, q ha p.1 p.2 = z} := by
  rw [← isClosed_compl_iff, isClosed_iff]
  convert hS.isClosed_compl using 1
  ext p
  exact not_congr ⟨fun ⟨p', hp', h⟩ ↦ hsat p' hp' p h, fun h ↦ ⟨p, h, rfl⟩⟩

/-- Two points of `I × A` which are separated by saturated open sets. -/
theorem separated_of_isOpen {U V : Set (I × A)} (hU : IsOpen U) (hV : IsOpen V)
    (hd : Disjoint U V) (hU' : ∀ p ∈ U, q ha p.1 p.2 ≠ pt ha)
    (hV' : (∀ p ∈ V, q ha p.1 p.2 ≠ pt ha) ∨ ∀ p, q ha p.1 p.2 = pt ha → p ∈ V)
    {p p' : I × A} (hp : p ∈ U) (hp' : p' ∈ V) :
    ∃ U' V', IsOpen U' ∧ IsOpen V' ∧ q ha p.1 p.2 ∈ U' ∧ q ha p'.1 p'.2 ∈ V' ∧ Disjoint U' V' := by
  refine ⟨_, _, isOpen_image_q ha hU fun x hx x' h ↦ ?_, isOpen_image_q ha hV fun x hx x' h ↦ ?_,
    ⟨p, hp, rfl⟩, ⟨p', hp', rfl⟩, disjoint_left.2 ?_⟩
  · rwa [← q_injOn ha h (hU' x hx)]
  · by_cases hx' : q ha x.1 x.2 = pt ha
    · rcases hV' with h1 | h1
      exacts [absurd hx' (h1 x hx), h1 x' (h.symm.trans hx')]
    · rwa [← q_injOn ha h hx']
  · rintro _ ⟨x, hx, rfl⟩ ⟨x', hx', h⟩
    rw [← q_injOn ha h.symm (hU' x hx)] at hx'
    exact hd.le_bot ⟨hx, hx'⟩

instance [T2Space A] : T2Space (GSuspension ha) := by
  -- a point outside the base point can be separated from the base point
  have hsep (z : GSuspension ha) (hz : z ≠ pt ha) :
      ∃ U V, IsOpen U ∧ IsOpen V ∧ z ∈ U ∧ pt ha ∈ V ∧ Disjoint U V := by
    obtain ⟨t, a, rfl⟩ := exists_q ha z
    have h0 : t ≠ 0 := fun h ↦ hz (q_of_mem ha (.inl h) a)
    have h1 : t ≠ 1 := fun h ↦ hz (q_of_mem ha (.inr h) a)
    have hb : a ≠ a₀ := fun h ↦ hz ((q_eq_pt_iff ha).2 (.inr h))
    obtain ⟨J₀, J₀', hJ₀, hJ₀', ht₀, h0', hd₀⟩ := t2_separation h0
    obtain ⟨J₁, J₁', hJ₁, hJ₁', ht₁, h1', hd₁⟩ := t2_separation h1
    obtain ⟨O, O', hO, hO', haO, hbO', hd⟩ := t2_separation hb
    let V : Set (I × A) := {p | (p.1 ∈ J₀' ∨ p.1 ∈ J₁') ∨ p.2 ∈ O'}
    have hbV (p : I × A) (h : q ha p.1 p.2 = pt ha) : p ∈ V := by
      rcases (q_eq_pt_iff ha).1 h with (h | h) | h
      · exact .inl (.inl (h ▸ h0'))
      · exact .inl (.inr (h ▸ h1'))
      · exact .inr (h ▸ hbO')
    let W : Set (I × A) := {p | (p.1 ∈ J₀ ∧ p.1 ∈ J₁) ∧ p.2 ∈ O}
    have hWV : Disjoint W V := disjoint_left.2 fun p h1 h2 ↦ by
      rcases h2 with (h2 | h2) | h2
      exacts [hd₀.le_bot ⟨h1.1.1, h2⟩, hd₁.le_bot ⟨h1.1.2, h2⟩, hd.le_bot ⟨h1.2, h2⟩]
    have h := separated_of_isOpen ha (U := W) (V := V) (((hJ₀.preimage continuous_fst).inter
        (hJ₁.preimage continuous_fst)).inter (hO.preimage continuous_snd))
      (((hJ₀'.preimage continuous_fst).union (hJ₁'.preimage continuous_fst)).union
        (hO'.preimage continuous_snd)) hWV (fun p hp h ↦ hWV.le_bot ⟨hp, hbV p h⟩) (.inr hbV)
      (p := (t, a)) (p' := (0, a₀)) ⟨⟨ht₀, ht₁⟩, haO⟩ (hbV _ (q_zero ha _))
    rwa [q_zero ha a₀] at h
  refine ⟨fun z z' hzz ↦ ?_⟩
  by_cases hz : z = pt ha
  · subst hz
    obtain ⟨U, V, hU, hV, h1, h2, h3⟩ := hsep z' hzz.symm
    exact ⟨V, U, hV, hU, h2, h1, h3.symm⟩
  by_cases hz' : z' = pt ha
  · subst hz'
    exact hsep z hz
  have hE : IsOpen {p : I × A | q ha p.1 p.2 ≠ pt ha} := by
    rw [← isClosed_compl_iff]
    convert isClosed_suspensionBase ha isClosed_singleton using 1
    ext p
    exact not_not
  obtain ⟨t, a, rfl⟩ := exists_q ha z
  obtain ⟨t', a', rfl⟩ := exists_q ha z'
  obtain ⟨U, V, hU, hV, h1, h2, h3⟩ :=
    t2_separation (show (t, a) ≠ (t', a') from fun h ↦
      hzz (congrArg (fun p : I × A ↦ q ha p.1 p.2) h))
  exact separated_of_isOpen ha (hU.inter hE) (hV.inter hE)
    (h3.mono inter_subset_left inter_subset_left) (fun _ h ↦ h.2) (.inl fun _ h ↦ h.2)
    (p := (t, a)) (p' := (t', a')) ⟨h1, hz⟩ ⟨h2, hz'⟩

section Complex

variable [TopologicalSpace G] [ContinuousSMul G A]
  (K : RelGCWComplex.{0, 0} G (univ : Set A) {a₀})

/-- If `(A, a₀)` is a relative `G`-complex, so is `(ΣA, pt)`. Its cells outside the base point are
the products of the cells of `A` with `I` (tom Dieck II(1.11) and II(1.13)). -/
def relComplex : RelGCWComplex.{0, 0} G (univ : Set (GSuspension ha)) {pt ha} :=
  let K' : RelGCWComplex.{0, 0} G (univ : Set (GCyl A))
    (RelGCWComplex.cylBase (C := univ) (D := {a₀})) := K.cylinder
  RelGCWComplex.quotient K'.isSubcomplex_base

/-- **The suspension of a pointed `G`-complex** is a `G`-complex. The pointed `G`-complex `A` is
given as a relative `G`-complex `(A, a₀)`; the base point becomes a `0`-cell of type `G/G`. -/
def complex : RelGCWComplex.{0, 0} G (univ : Set (GSuspension ha)) ∅ :=
  (relComplex ha K).ofPoint (smul_pt ha)

include K in
/-- The inclusion of the base point of `ΣA` is a `G`-cofibration. -/
theorem isGCofibration [LocallyCompactSpace G] :
    IsGCofibration G ({pt ha} : Set (GSuspension ha)) :=
  (relComplex ha K).isGCofibration

end Complex

end GSuspension

end TopComb
