module

public import TopComb.EquivariantHomotopy.Suspension.MapsRel
public import TopComb.TransformationGroups.SmashProduct

/-!
# Smash products and spaces of pointed maps

Let `(S, s₀)` be a locally compact pointed `G`-space. For pointed `G`-spaces `(X, x₀)`, `(B, b₀)`
this file provides

* `TopComb.PointedMaps`: the space `Ω^S B` of pointed maps `S → B` with the compact-open topology
  and the action `(g · f)(s) = g f(g⁻¹ s)`;
* `TopComb.smashAdjEquiv`: the bijection between pointed `G`-maps `S ∧ X → B` and pointed `G`-maps
  `X → Ω^S B`, and `TopComb.smashAdjClasses`: the induced bijection
  `[S ∧ X, B]⁰_G ≅ [X, Ω^S B]⁰_G` of sets of pointed `G`-homotopy classes;
* `TopComb.smashClasses`: the map `[X, Y]⁰_G → [S ∧ X, S ∧ Y]⁰_G`, `[f] ↦ [id ∧ f]`;
* `TopComb.smashUnit`: the pointed `G`-map `η : Y → Ω^S (S ∧ Y)` adjoint to the identity, and the
  compatibility of the three maps (`TopComb.smashAdjClasses_smashClasses`).

For `S = S^V`, the one-point compactification of a representation `V`, these are the suspension
map `Σ^V`, the loop space `Ω^V` and the diagram after (2.8) of T. tom Dieck, *Transformation
Groups*, de Gruyter, 1987, Section II.2, p. 107–108.
-/

@[expose] public section

noncomputable section

open Set Topology unitInterval

namespace TopComb

variable {G : Type*} [Group G] {S X Y B : Type*} [TopologicalSpace S] [TopologicalSpace X]
  [TopologicalSpace Y] [TopologicalSpace B] [MulAction G S] [MulAction G X] [MulAction G Y]
  [MulAction G B] {s₀ : S} {x₀ : X} {y₀ : Y} {b₀ : B}

/-! ### The space of pointed maps -/

/-- The space of pointed maps `(S, s₀) → (B, b₀)`, with the compact-open topology. The base points
are fixed by `G`, so that `G` acts by `(g · f)(s) = g f(g⁻¹ s)`. -/
def PointedMaps (_ : ∀ g : G, g • s₀ = s₀) (_ : ∀ g : G, g • b₀ = b₀) : Type _ :=
  RelMaps ({s₀} : Set S) fun _ ↦ b₀

namespace PointedMaps

variable {hs₀ : ∀ g : G, g • s₀ = s₀} {hb₀ : ∀ g : G, g • b₀ = b₀}

instance : TopologicalSpace (PointedMaps hs₀ hb₀) :=
  inferInstanceAs (TopologicalSpace (RelMaps ({s₀} : Set S) fun _ ↦ b₀))

instance : CoeFun (PointedMaps hs₀ hb₀) fun _ ↦ S → B := ⟨fun f ↦ f.1⟩

theorem continuous_coe (f : PointedMaps hs₀ hb₀) : Continuous f := f.1.continuous

@[simp]
theorem apply_base (f : PointedMaps hs₀ hb₀) : f s₀ = b₀ := f.2 rfl

@[ext]
theorem ext {f f' : PointedMaps hs₀ hb₀} (h : ∀ s, f s = f' s) : f = f' :=
  Subtype.ext (ContinuousMap.ext h)

/-- A pointed map as an element of the space of pointed maps. -/
def ofMap (f : C(S, B)) (hf : f s₀ = b₀) : PointedMaps hs₀ hb₀ :=
  ⟨f, fun _ hs ↦ (congrArg f hs).trans hf⟩

@[simp]
theorem ofMap_apply (f : C(S, B)) (hf : f s₀ = b₀) (s : S) :
    (ofMap f hf : PointedMaps hs₀ hb₀) s = f s := rfl

/-- The constant map to the base point. -/
def const : PointedMaps hs₀ hb₀ := ofMap (ContinuousMap.const S b₀) rfl

@[simp]
theorem const_apply (s : S) : (const : PointedMaps hs₀ hb₀) s = b₀ := rfl

section Action

variable [ContinuousConstSMul G S] [ContinuousConstSMul G B]

/-- The action `(g · f)(s) = g f(g⁻¹ s)` on the space of pointed maps (tom Dieck, *Transformation
Groups*, p. 107–108). -/
instance : MulAction G (PointedMaps hs₀ hb₀) where
  smul g f := ofMap ⟨fun s ↦ g • f (g⁻¹ • s),
    (f.continuous_coe.comp (continuous_const_smul g⁻¹)).const_smul g⟩ (by
      change g • f (g⁻¹ • s₀) = b₀
      rw [hs₀, apply_base, hb₀])
  one_smul f := ext fun s ↦ by
    change (1 : G) • f ((1 : G)⁻¹ • s) = f s
    rw [inv_one, one_smul, one_smul]
  mul_smul g h f := ext fun s ↦ by
    change (g * h) • f ((g * h)⁻¹ • s) = g • h • f (h⁻¹ • g⁻¹ • s)
    rw [mul_inv_rev, mul_smul, mul_smul]

@[simp]
theorem smul_apply (g : G) (f : PointedMaps hs₀ hb₀) (s : S) : (g • f) s = g • f (g⁻¹ • s) := rfl

theorem smul_const (g : G) : g • (const : PointedMaps hs₀ hb₀) = const :=
  ext fun _ ↦ hb₀ g

/-- A pointed map is fixed by `H` if and only if it is an `H`-map. -/
theorem mem_fixedPoints_iff {H : Subgroup G} {f : PointedMaps hs₀ hb₀} :
    f ∈ MulAction.fixedPoints H (PointedMaps hs₀ hb₀) ↔ ∀ h ∈ H, ∀ s, f (h • s) = h • f s := by
  constructor
  · intro hf h hh s
    have h1 := congrArg (fun f : PointedMaps hs₀ hb₀ ↦ f (h • s)) (hf ⟨h, hh⟩)
    change h • f (h⁻¹ • h • s) = f (h • s) at h1
    rw [inv_smul_smul] at h1
    exact h1.symm
  · intro hf h
    refine ext fun s ↦ ?_
    change (h : G) • f ((h : G)⁻¹ • s) = f s
    rw [← hf h h.2, smul_inv_smul]

end Action

section Curry

variable {T : Type*} [TopologicalSpace T]

/-- A continuous family of pointed maps is continuous in the family variable. -/
theorem continuous_mk {φ : T → PointedMaps hs₀ hb₀}
    (h : Continuous fun p : T × S ↦ φ p.1 p.2) : Continuous φ :=
  Continuous.subtype_mk (ContinuousMap.curry ⟨_, h⟩).continuous _

/-- Evaluation is continuous, for locally compact `S`. -/
theorem continuous_apply [LocallyCompactSpace S] {φ : T → PointedMaps hs₀ hb₀} (h : Continuous φ)
    {ψ : T → S} (hψ : Continuous ψ) : Continuous fun t ↦ φ t (ψ t) :=
  (continuous_subtype_val.comp h).eval hψ

instance [TopologicalSpace G] [IsTopologicalGroup G] [ContinuousSMul G S] [ContinuousSMul G B]
    [LocallyCompactSpace S] : ContinuousSMul G (PointedMaps hs₀ hb₀) where
  continuous_smul := by
    refine continuous_mk ?_
    change Continuous fun p : (G × PointedMaps hs₀ hb₀) × S ↦ p.1.1 • p.1.2 (p.1.1⁻¹ • p.2)
    exact (continuous_fst.comp continuous_fst).smul (continuous_apply
      (continuous_snd.comp continuous_fst)
      ((continuous_fst.comp continuous_fst).inv.smul continuous_snd))

end Curry

end PointedMaps

/-! ### The adjunction -/

section Adjunction

variable (hs₀ : ∀ g : G, g • s₀ = s₀) (hx₀ : ∀ g : G, g • x₀ = x₀) (hy₀ : ∀ g : G, g • y₀ = y₀)
  (hb₀ : ∀ g : G, g • b₀ = b₀)

/-- The map `id ∧ f : S ∧ X → S ∧ Y` of a pointed `G`-map `f : X → Y`. -/
def smashMap (f : PointedEquivariantMap G X Y x₀ y₀) :
    PointedEquivariantMap G (Smash hs₀ hx₀) (Smash hs₀ hy₀) Smash.base Smash.base :=
  ⟨Collapse.descendEquivariant (y₀ := (Smash.base : Smash hs₀ hy₀))
    { toFun := fun p ↦ Smash.mk p.1 (f.1 p.2)
      continuous_toFun := Collapse.continuous_mk.comp
        (continuous_fst.prodMk (f.1.continuous.comp continuous_snd))
      map_smul' := fun g p ↦ congrArg (Smash.mk (g • p.1)) (f.1.map_smul g p.2) }
    Smash.smul_base (by
      rintro ⟨s, x⟩ (h | h)
      · obtain rfl : s = s₀ := h
        exact Smash.mk_left _
      · obtain rfl : x = x₀ := h
        exact (congrArg (Smash.mk s) f.2).trans (Smash.mk_right s)), rfl⟩

@[simp]
theorem smashMap_mk (f : PointedEquivariantMap G X Y x₀ y₀) (s : S) (x : X) :
    (smashMap hs₀ hx₀ hy₀ f).1 (Smash.mk s x) = Smash.mk s (f.1 x) := rfl

/-- **The suspension map** `[X, Y]⁰_G → [S ∧ X, S ∧ Y]⁰_G`, `[f] ↦ [id ∧ f]` (tom Dieck,
*Transformation Groups*, (2.8), p. 107, for `S = S^V`). -/
def smashClasses : PointedEquivariantHomotopyClasses G X Y x₀ y₀ →
    PointedEquivariantHomotopyClasses G (Smash hs₀ hx₀) (Smash hs₀ hy₀) Smash.base Smash.base :=
  Quotient.map (smashMap hs₀ hx₀ hy₀) (by
    rintro f₀ f₁ ⟨K, hK⟩
    refine ⟨Collapse.descendHomotopy (y₀ := (Smash.base : Smash hs₀ hy₀))
      { toFun := fun p ↦ Smash.mk p.2.1 (K (p.1, p.2.2))
        continuous_toFun := Collapse.continuous_mk.comp (by fun_prop)
        map_zero_left := fun p ↦ congrArg (Smash.mk p.1) (K.apply_zero p.2)
        map_one_left := fun p ↦ congrArg (Smash.mk p.1) (K.apply_one p.2)
        prop' := fun t g p ↦ congrArg (Smash.mk (g • p.1)) (K.map_smul t g p.2) }
      Smash.smul_base ?_ rfl rfl, fun t ↦ rfl⟩
    rintro t ⟨s, x⟩ (h | h)
    · obtain rfl : s = s₀ := h
      exact Smash.mk_left _
    · obtain rfl : x = x₀ := h
      exact (congrArg (Smash.mk s) (hK t)).trans (Smash.mk_right s))

@[simp]
theorem smashClasses_mk (f : PointedEquivariantMap G X Y x₀ y₀) :
    smashClasses hs₀ hx₀ hy₀ (.mk f) = .mk (smashMap hs₀ hx₀ hy₀ f) := rfl

variable [ContinuousConstSMul G S] [ContinuousConstSMul G B]

/-- The pointed `G`-map `X → Ω^S B` adjoint to a pointed `G`-map `S ∧ X → B`. -/
def smashCurry (F : PointedEquivariantMap G (Smash hs₀ hx₀) B Smash.base b₀) :
    PointedEquivariantMap G X (PointedMaps hs₀ hb₀) x₀ PointedMaps.const :=
  ⟨{  toFun := fun x ↦ PointedMaps.ofMap ⟨fun s ↦ F.1 (Smash.mk s x),
          F.1.continuous.comp (Collapse.continuous_mk.comp (by fun_prop))⟩
          ((congrArg F.1 (Smash.mk_left x)).trans F.2)
      continuous_toFun := PointedMaps.continuous_mk
        (F.1.continuous.comp (Collapse.continuous_mk.comp continuous_swap))
      map_smul' := fun g x ↦ PointedMaps.ext fun s ↦ by
        change F.1 (Smash.mk s (g • x)) = g • F.1 (Smash.mk (g⁻¹ • s) x)
        rw [← F.1.map_smul, Smash.smul_mk, smul_inv_smul] },
    PointedMaps.ext fun s ↦ (congrArg F.1 (Smash.mk_right s)).trans F.2⟩

@[simp]
theorem smashCurry_apply (F : PointedEquivariantMap G (Smash hs₀ hx₀) B Smash.base b₀) (x : X)
    (s : S) : (smashCurry hs₀ hx₀ hb₀ F).1 x s = F.1 (Smash.mk s x) := rfl

/-- The pointed `G`-map `S ∧ X → B` adjoint to a pointed `G`-map `X → Ω^S B`, for locally compact
`S`. -/
def smashUncurry [LocallyCompactSpace S]
    (f : PointedEquivariantMap G X (PointedMaps hs₀ hb₀) x₀ PointedMaps.const) :
    PointedEquivariantMap G (Smash hs₀ hx₀) B Smash.base b₀ :=
  ⟨Collapse.descendEquivariant (y₀ := b₀)
    { toFun := fun p ↦ f.1 p.2 p.1
      continuous_toFun := PointedMaps.continuous_apply (f.1.continuous.comp continuous_snd)
        continuous_fst
      map_smul' := fun g p ↦ by
        change f.1 (g • p.2) (g • p.1) = g • f.1 p.2 p.1
        rw [f.1.map_smul, PointedMaps.smul_apply, inv_smul_smul] } hb₀ (by
      rintro ⟨s, x⟩ (h | h)
      · obtain rfl : s = s₀ := h
        exact PointedMaps.apply_base _
      · obtain rfl : x = x₀ := h
        exact congrArg (fun w : PointedMaps hs₀ hb₀ ↦ w s) f.2), rfl⟩

@[simp]
theorem smashUncurry_mk [LocallyCompactSpace S]
    (f : PointedEquivariantMap G X (PointedMaps hs₀ hb₀) x₀ PointedMaps.const) (s : S) (x : X) :
    (smashUncurry hs₀ hx₀ hb₀ f).1 (Smash.mk s x) = f.1 x s := rfl

/-- Pointed `G`-maps `S ∧ X → B` correspond to pointed `G`-maps `X → Ω^S B`. -/
def smashAdjEquiv [LocallyCompactSpace S] :
    PointedEquivariantMap G (Smash hs₀ hx₀) B Smash.base b₀ ≃
      PointedEquivariantMap G X (PointedMaps hs₀ hb₀) x₀ PointedMaps.const where
  toFun := smashCurry hs₀ hx₀ hb₀
  invFun := smashUncurry hs₀ hx₀ hb₀
  left_inv F := by
    refine Subtype.ext (EquivariantMap.ext fun z ↦ ?_)
    induction z using Collapse.induction with
    | hmk p => rfl
    | hpt => exact F.2.symm
  right_inv f := Subtype.ext (EquivariantMap.ext fun x ↦ PointedMaps.ext fun s ↦ rfl)

theorem smashCurry_homotopic_iff [LocallyCompactSpace S]
    (F₀ F₁ : PointedEquivariantMap G (Smash hs₀ hx₀) B Smash.base b₀) :
    PointedEquivariantHomotopic (smashCurry hs₀ hx₀ hb₀ F₀) (smashCurry hs₀ hx₀ hb₀ F₁) ↔
      PointedEquivariantHomotopic F₀ F₁ := by
  constructor
  · rintro ⟨K, hK⟩
    refine ⟨Collapse.descendHomotopy (y₀ := b₀)
      { toFun := fun p ↦ K (p.1, p.2.2) p.2.1
        continuous_toFun := PointedMaps.continuous_apply (K.continuous.comp (by fun_prop))
          (by fun_prop)
        map_zero_left := fun p ↦ congrArg (fun w : PointedMaps hs₀ hb₀ ↦ w p.1) (K.apply_zero p.2)
        map_one_left := fun p ↦ congrArg (fun w : PointedMaps hs₀ hb₀ ↦ w p.1) (K.apply_one p.2)
        prop' := fun t g p ↦ by
          have h := congrArg (fun w : PointedMaps hs₀ hb₀ ↦ w (g • p.1)) (K.map_smul t g p.2)
          refine h.trans ?_
          change g • K (t, p.2) (g⁻¹ • g • p.1) = _
          rw [inv_smul_smul]
          rfl } hb₀ ?_ F₀.2 F₁.2, fun t ↦ rfl⟩
    rintro t ⟨s, x⟩ (h | h)
    · obtain rfl : s = s₀ := h
      exact PointedMaps.apply_base _
    · obtain rfl : x = x₀ := h
      exact congrArg (fun w : PointedMaps hs₀ hb₀ ↦ w s) (hK t)
  · rintro ⟨K, hK⟩
    refine ⟨{
        toFun := fun p ↦ PointedMaps.ofMap ⟨fun s ↦ K (p.1, Smash.mk s p.2),
          K.continuous.comp (continuous_const.prodMk (Collapse.continuous_mk.comp (by fun_prop)))⟩
          ((congrArg (fun z ↦ K (p.1, z)) (Smash.mk_left p.2)).trans (hK p.1))
        continuous_toFun := PointedMaps.continuous_mk (K.continuous.comp
          (Continuous.prodMk (by fun_prop) (Collapse.continuous_mk.comp (by fun_prop))))
        map_zero_left := fun x ↦ PointedMaps.ext fun s ↦ K.apply_zero _
        map_one_left := fun x ↦ PointedMaps.ext fun s ↦ K.apply_one _
        prop' := fun t g x ↦ PointedMaps.ext fun s ↦ ?_ }, fun t ↦ PointedMaps.ext fun s ↦ ?_⟩
    · change K (t, Smash.mk s (g • x)) = g • K (t, Smash.mk (g⁻¹ • s) x)
      rw [← K.map_smul, Smash.smul_mk, smul_inv_smul]
    · exact (congrArg (fun z ↦ K (t, z)) (Smash.mk_right s)).trans (hK t)

/-- **The adjunction** `[S ∧ X, B]⁰_G ≅ [X, Ω^S B]⁰_G` (tom Dieck, *Transformation Groups*,
p. 108, for `S = S^V`). -/
def smashAdjClasses [LocallyCompactSpace S] :
    PointedEquivariantHomotopyClasses G (Smash hs₀ hx₀) B Smash.base b₀ ≃
      PointedEquivariantHomotopyClasses G X (PointedMaps hs₀ hb₀) x₀ PointedMaps.const :=
  Quotient.congr (smashAdjEquiv hs₀ hx₀ hb₀) fun F₀ F₁ ↦
    (smashCurry_homotopic_iff hs₀ hx₀ hb₀ F₀ F₁).symm

@[simp]
theorem smashAdjClasses_mk [LocallyCompactSpace S]
    (F : PointedEquivariantMap G (Smash hs₀ hx₀) B Smash.base b₀) :
    smashAdjClasses hs₀ hx₀ hb₀ (.mk F) = .mk (smashCurry hs₀ hx₀ hb₀ F) := rfl

variable [ContinuousConstSMul G (Smash hs₀ hy₀)]

/-- **The unit** `η : Y → Ω^S (S ∧ Y)`, the pointed `G`-map adjoint to the identity of `S ∧ Y`:
`η(y)(s) = s ∧ y`. -/
def smashUnit : PointedEquivariantMap G Y
    (PointedMaps hs₀ (Smash.smul_base : ∀ g : G, g • (Smash.base : Smash hs₀ hy₀) = Smash.base))
    y₀ PointedMaps.const :=
  smashCurry hs₀ hy₀ Smash.smul_base ⟨EquivariantMap.id G _, rfl⟩

@[simp]
theorem smashUnit_apply (y : Y) (s : S) : (smashUnit hs₀ hy₀).1 y s = Smash.mk s y := rfl

/-- The map `[X, Y]⁰_G → [X, Z]⁰_G` induced by a pointed `G`-map `Y → Z`. -/
def pointedPostcomp {Z : Type*} [TopologicalSpace Z] [MulAction G Z] {z₀ : Z}
    (h : PointedEquivariantMap G Y Z y₀ z₀) :
    PointedEquivariantHomotopyClasses G X Y x₀ y₀ →
      PointedEquivariantHomotopyClasses G X Z x₀ z₀ :=
  Quotient.map (fun f ↦ ⟨h.1.comp f.1, (congrArg h.1 f.2).trans h.2⟩) (by
    rintro f₀ f₁ ⟨K, hK⟩
    exact ⟨{
      toFun := fun p ↦ h.1 (K p)
      continuous_toFun := h.1.continuous.comp K.continuous
      map_zero_left := fun x ↦ congrArg h.1 (K.apply_zero x)
      map_one_left := fun x ↦ congrArg h.1 (K.apply_one x)
      prop' := fun t g x ↦ (congrArg h.1 (K.map_smul t g x)).trans (h.1.map_smul g _) },
      fun t ↦ (congrArg h.1 (hK t)).trans h.2⟩)

/-- **The triangle after (2.8)**: under the adjunction, the suspension map is composition with the
unit `η : Y → Ω^S (S ∧ Y)`. -/
theorem smashAdjClasses_smashClasses [LocallyCompactSpace S]
    (c : PointedEquivariantHomotopyClasses G X Y x₀ y₀) :
    smashAdjClasses hs₀ hx₀ Smash.smul_base (smashClasses hs₀ hx₀ hy₀ c) =
      pointedPostcomp (smashUnit hs₀ hy₀) c := by
  induction c using Quotient.inductionOn with | _ f => rfl

/-- The suspension map is bijective if and only if composition with `η` is bijective, and similarly
for injectivity and surjectivity. -/
theorem smashClasses_eq [LocallyCompactSpace S] :
    smashClasses (X := X) (Y := Y) hs₀ hx₀ hy₀ =
      (smashAdjClasses hs₀ hx₀ Smash.smul_base).symm ∘ pointedPostcomp (smashUnit hs₀ hy₀) :=
  funext fun c ↦ ((Equiv.symm_apply_eq _).2
    (smashAdjClasses_smashClasses hs₀ hx₀ hy₀ c).symm).symm

end Adjunction

end TopComb
