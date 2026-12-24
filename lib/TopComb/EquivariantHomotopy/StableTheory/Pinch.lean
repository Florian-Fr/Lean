module

public import TopComb.EquivariantHomotopy.Stable.SphereSum
public import Mathlib.Algebra.Group.MinimalAxioms
public import Mathlib.GroupTheory.EckmannHilton

/-!
# Sums of maps on smash products

Let `S` be a pointed `G`-space. A *pinch* of `S` is a pair of pointed `G`-maps `a, b : S → S` such
that for each `s` one of the points `a(s)`, `b(s)` is the base point; it is the same as a pointed
`G`-map `S → S ∨ S` (`TopComb.Pinch`). A pinch defines a sum `f + g` of two pointed `G`-maps
`f, g : S ∧ X → B`: it is `f(a(s) ∧ x)` where `b(s)` is the base point, and `g(b(s) ∧ x)` where
`a(s)` is the base point (`TopComb.pinchAdd`).

If `a` and `b` are homotopic to the identity, then the constant map is a unit for the sum on the
homotopy set `[S ∧ X, B]⁰_G`. Two such pinches which commute define the same sum, and this sum is
commutative and associative, by the argument of Eckmann and Hilton
(`TopComb.DoublePinch.addCommGroup`). For `S = S^V` with `dim V^G ≥ 2` this is the group structure
of T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, p. 140.
-/

@[expose] public section

noncomputable section

open Set Topology unitInterval

namespace TopComb

variable {G : Type*} [Group G] {S S' S'' X X' B B' : Type*} [TopologicalSpace S]
  [TopologicalSpace S'] [TopologicalSpace S''] [TopologicalSpace X] [TopologicalSpace X']
  [TopologicalSpace B] [TopologicalSpace B'] [MulAction G S] [MulAction G S'] [MulAction G S'']
  [MulAction G X] [MulAction G X'] [MulAction G B] [MulAction G B'] {s₀ : S} {s₀' : S'}
  {s₀'' : S''} {x₀ : X} {x₀' : X'} {b₀ : B} {b₀' : B'}

/-! ### Maps and homotopies out of a smash product -/

namespace Smash

/-- The pointed `G`-map `S ∧ X → B`, `s ∧ x ↦ F(s, x)`, of a map `F : S × X → B` which is constant
on the wedge. -/
def desc (hs₀ : ∀ g : G, g • s₀ = s₀) (hx₀ : ∀ g : G, g • x₀ = x₀) (hb₀ : ∀ g : G, g • b₀ = b₀)
    (F : S → X → B) (hF : Continuous fun p : S × X ↦ F p.1 p.2)
    (hG : ∀ (g : G) s x, F (g • s) (g • x) = g • F s x) (hs : ∀ x, F s₀ x = b₀)
    (hx : ∀ s, F s x₀ = b₀) :
    PointedEquivariantMap G (Smash hs₀ hx₀) B Smash.base b₀ :=
  ⟨Collapse.descendEquivariant ⟨⟨fun p ↦ F p.1 p.2, hF⟩, fun g p ↦ hG g p.1 p.2⟩ hb₀ (by
    rintro ⟨s, x⟩ (h | h)
    · obtain rfl : s = s₀ := h
      exact hs x
    · obtain rfl : x = x₀ := h
      exact hx s), rfl⟩

@[simp]
theorem desc_mk (hs₀ : ∀ g : G, g • s₀ = s₀) (hx₀ : ∀ g : G, g • x₀ = x₀)
    (hb₀ : ∀ g : G, g • b₀ = b₀) (F : S → X → B) (hF hG hs hx) (s : S) (x : X) :
    (desc hs₀ hx₀ hb₀ F hF hG hs hx).1 (mk s x) = F s x := rfl

variable {hs₀ : ∀ g : G, g • s₀ = s₀} {hx₀ : ∀ g : G, g • x₀ = x₀}

/-- Two pointed `G`-maps on `S ∧ X` are homotopic if there is a homotopy on `S × X` which is
constant on the wedge. -/
theorem homotopic_of (hb₀ : ∀ g : G, g • b₀ = b₀)
    {f₀ f₁ : PointedEquivariantMap G (Smash hs₀ hx₀) B Smash.base b₀} (F : I → S → X → B)
    (hF : Continuous fun p : I × (S × X) ↦ F p.1 p.2.1 p.2.2)
    (hG : ∀ (g : G) t s x, F t (g • s) (g • x) = g • F t s x) (hs : ∀ t x, F t s₀ x = b₀)
    (hx : ∀ t s, F t s x₀ = b₀) (h0 : ∀ s x, F 0 s x = f₀.1 (mk s x))
    (h1 : ∀ s x, F 1 s x = f₁.1 (mk s x)) : PointedEquivariantHomotopic f₀ f₁ :=
  ⟨Collapse.descendHomotopy
    { toFun := fun p ↦ F p.1 p.2.1 p.2.2
      continuous_toFun := hF
      map_zero_left := fun p ↦ h0 p.1 p.2
      map_one_left := fun p ↦ h1 p.1 p.2
      prop' := fun t g p ↦ hG g t p.1 p.2 } hb₀ (by
      rintro t ⟨s, x⟩ (h | h)
      · obtain rfl : s = s₀ := h
        exact hs t x
      · obtain rfl : x = x₀ := h
        exact hx t s) f₀.2 f₁.2, fun _ ↦ rfl⟩

/-- Two pointed `G`-maps on `S ∧ X` which agree on the points `s ∧ x` are equal. -/
theorem map_ext {f₀ f₁ : PointedEquivariantMap G (Smash hs₀ hx₀) B Smash.base b₀}
    (h : ∀ s x, f₀.1 (mk s x) = f₁.1 (mk s x)) : f₀ = f₁ := by
  refine Subtype.ext (EquivariantMap.ext fun z ↦ ?_)
  induction z using Collapse.induction with
  | hmk p => exact h p.1 p.2
  | hpt => exact f₀.2.trans f₁.2.symm

theorem continuous_map_mk (f : PointedEquivariantMap G (Smash hs₀ hx₀) B Smash.base b₀) :
    Continuous fun p : S × X ↦ f.1 (mk p.1 p.2) :=
  f.1.continuous.comp Collapse.continuous_mk

theorem map_mk_left (f : PointedEquivariantMap G (Smash hs₀ hx₀) B Smash.base b₀) (x : X) :
    f.1 (mk s₀ x) = b₀ :=
  (congrArg f.1 (mk_left x)).trans f.2

theorem map_mk_right (f : PointedEquivariantMap G (Smash hs₀ hx₀) B Smash.base b₀) (s : S) :
    f.1 (mk s x₀) = b₀ :=
  (congrArg f.1 (mk_right s)).trans f.2

end Smash

/-- The identity as a pointed `G`-map. -/
def PointedEquivariantMap.id (G : Type*) [Group G] {S : Type*} [TopologicalSpace S]
    [MulAction G S] (s₀ : S) : PointedEquivariantMap G S S s₀ s₀ := ⟨EquivariantMap.id G S, rfl⟩

@[simp]
theorem PointedEquivariantMap.id_apply (s : S) : (PointedEquivariantMap.id G s₀).1 s = s := rfl

/-- The constant map to the base point. -/
def PointedEquivariantMap.const (s₀ : S) (hb₀ : ∀ g : G, g • b₀ = b₀) :
    PointedEquivariantMap G S B s₀ b₀ := ⟨EquivariantMap.constOfFixed G S b₀ hb₀, rfl⟩

@[simp]
theorem PointedEquivariantMap.const_apply (hb₀ : ∀ g : G, g • b₀ = b₀) (s : S) :
    (PointedEquivariantMap.const s₀ hb₀).1 s = b₀ := rfl

section Left

variable (hs₀ : ∀ g : G, g • s₀ = s₀) (hs₀' : ∀ g : G, g • s₀' = s₀')
  (hx₀ : ∀ g : G, g • x₀ = x₀)

/-- The map `α ∧ id : S ∧ X → S' ∧ X` of a pointed `G`-map `α : S → S'`. -/
def smashLeft (α : PointedEquivariantMap G S S' s₀ s₀') :
    PointedEquivariantMap G (Smash hs₀ hx₀) (Smash hs₀' hx₀) Smash.base Smash.base :=
  Smash.desc hs₀ hx₀ Smash.smul_base (fun s x ↦ Smash.mk (α.1 s) x)
    (Collapse.continuous_mk.comp ((α.1.continuous.comp continuous_fst).prodMk continuous_snd))
    (fun g s x ↦ congrArg (fun s ↦ (Smash.mk s (g • x) : Smash hs₀' hx₀)) (α.1.map_smul g s))
    (fun x ↦ (congrArg (fun s ↦ (Smash.mk s x : Smash hs₀' hx₀)) α.2).trans (Smash.mk_left x))
    fun _ ↦ Smash.mk_right _

@[simp]
theorem smashLeft_mk (α : PointedEquivariantMap G S S' s₀ s₀') (s : S) (x : X) :
    (smashLeft hs₀ hs₀' hx₀ α).1 (Smash.mk s x) = Smash.mk (α.1 s) x := rfl

theorem smashLeft_homotopic {α β : PointedEquivariantMap G S S' s₀ s₀'}
    (h : PointedEquivariantHomotopic α β) :
    PointedEquivariantHomotopic (smashLeft hs₀ hs₀' hx₀ α) (smashLeft hs₀ hs₀' hx₀ β) := by
  obtain ⟨K, hK⟩ := h
  refine Smash.homotopic_of Smash.smul_base (fun t s x ↦ Smash.mk (K (t, s)) x)
    (Collapse.continuous_mk.comp (by fun_prop)) (fun g t s x ↦ ?_) (fun t x ↦ ?_)
    (fun t s ↦ Smash.mk_right _) (fun s x ↦ ?_) fun s x ↦ ?_
  · exact congrArg (fun s ↦ (Smash.mk s (g • x) : Smash hs₀' hx₀)) (K.map_smul t g s)
  · exact (congrArg (fun s ↦ (Smash.mk s x : Smash hs₀' hx₀)) (hK t)).trans (Smash.mk_left x)
  · exact congrArg (fun s ↦ (Smash.mk s x : Smash hs₀' hx₀)) (K.apply_zero s)
  · exact congrArg (fun s ↦ (Smash.mk s x : Smash hs₀' hx₀)) (K.apply_one s)

end Left

/-! ### Pinches -/

variable (G) in
/-- **A pinch** of a pointed `G`-space `S`: two pointed `G`-maps `a, b : S → S` such that for each
`s` the point `a(s)` or the point `b(s)` is the base point. -/
structure Pinch (s₀ : S) where
  /-- The first map. -/
  left : PointedEquivariantMap G S S s₀ s₀
  /-- The second map. -/
  right : PointedEquivariantMap G S S s₀ s₀
  disj : ∀ s, left.1 s = s₀ ∨ right.1 s = s₀

namespace Pinch

variable (P : Pinch G s₀)

open scoped Classical in
/-- The function which is `f(a(s))` where `b(s)` is the base point and `g(b(s))` elsewhere. -/
def glue {C : Type*} (f g : S → C) (s : S) : C :=
  if P.right.1 s = s₀ then f (P.left.1 s) else g (P.right.1 s)

theorem glue_of_right {C : Type*} {f g : S → C} {s : S} (h : P.right.1 s = s₀) :
    P.glue f g s = f (P.left.1 s) := ite_eq_left h

theorem glue_of_left {C : Type*} {c₀ : C} {f g : S → C} (hf : f s₀ = c₀) (hg : g s₀ = c₀) {s : S}
    (h : P.left.1 s = s₀) : P.glue f g s = g (P.right.1 s) := by
  by_cases h' : P.right.1 s = s₀
  · rw [glue_of_right P h', h, h', hf, hg]
  · exact ite_eq_right h'

omit [MulAction G B] in
theorem continuous_glue (hS : IsClosed ({s₀} : Set S)) {T : Type*} [TopologicalSpace T]
    {f g : T → S → B} (hf : Continuous fun p : T × S ↦ f p.1 p.2)
    (hg : Continuous fun p : T × S ↦ g p.1 p.2) (hf₀ : ∀ t, f t s₀ = b₀)
    (hg₀ : ∀ t, g t s₀ = b₀) : Continuous fun p : T × S ↦ P.glue (f p.1) (g p.1) p.2 := by
  have h1 : IsClosed {p : T × S | P.right.1 p.2 = s₀} :=
    hS.preimage (P.right.1.continuous.comp continuous_snd)
  have h2 : IsClosed {p : T × S | P.left.1 p.2 = s₀} :=
    hS.preimage (P.left.1.continuous.comp continuous_snd)
  rw [← continuousOn_univ]
  refine ContinuousOn.mono (ContinuousOn.union_of_isClosed ?_ ?_ h1 h2)
    fun p _ ↦ (P.disj p.2).symm
  · refine ContinuousOn.congr (f := fun p : T × S ↦ f p.1 (P.left.1 p.2)) ?_
      fun p hp ↦ glue_of_right P hp
    exact (hf.comp (continuous_fst.prodMk
      (P.left.1.continuous.comp continuous_snd))).continuousOn
  · refine ContinuousOn.congr (f := fun p : T × S ↦ g p.1 (P.right.1 p.2)) ?_
      fun p hp ↦ glue_of_left P (hf₀ p.1) (hg₀ p.1) hp
    exact (hg.comp (continuous_fst.prodMk
      (P.right.1.continuous.comp continuous_snd))).continuousOn

theorem glue_base {C : Type*} {c₀ : C} (hs₀ : P.right.1 s₀ = s₀) {f g : S → C} (hf : f s₀ = c₀) :
    P.glue f g s₀ = c₀ := by
  rw [glue_of_right P hs₀, P.left.2, hf]

/-- A map which sends the base point to the base point commutes with gluing. -/
theorem map_glue {C C' : Type*} (k : C → C') (f g : S → C) (s : S) :
    k (P.glue f g s) = P.glue (fun s ↦ k (f s)) (fun s ↦ k (g s)) s := by
  by_cases h : P.right.1 s = s₀
  · rw [glue_of_right P h, glue_of_right P h]
  · exact (congrArg k (ite_eq_right h)).trans (ite_eq_right h).symm

theorem glue_congr {C : Type*} {f g f' g' : S → C} (hf : ∀ s, f s = f' s) (hg : ∀ s, g s = g' s)
    (s : S) :
    P.glue f g s = P.glue f' g' s := by
  rw [funext hf, funext hg]

end Pinch

/-! ### The sum of two maps -/

section Add

variable (P : Pinch G s₀) (hS : IsClosed ({s₀} : Set S)) {hs₀ : ∀ g : G, g • s₀ = s₀}
  {hx₀ : ∀ g : G, g • x₀ = x₀} (hb₀ : ∀ g : G, g • b₀ = b₀)

/-- **The sum** of two pointed `G`-maps `S ∧ X → B` with respect to a pinch `(a, b)` of `S`:
`(f + g)(s ∧ x) = f(a(s) ∧ x)` if `b(s)` is the base point, and `g(b(s) ∧ x)` if `a(s)` is the base
point. -/
def pinchAdd (f g : PointedEquivariantMap G (Smash hs₀ hx₀) B Smash.base b₀) :
    PointedEquivariantMap G (Smash hs₀ hx₀) B Smash.base b₀ :=
  Smash.desc hs₀ hx₀ hb₀ (fun s x ↦ P.glue (fun s ↦ f.1 (Smash.mk s x))
      (fun s ↦ g.1 (Smash.mk s x)) s)
    ((P.continuous_glue (b₀ := b₀) hS (T := X) (f := fun x s ↦ f.1 (Smash.mk s x))
      (g := fun x s ↦ g.1 (Smash.mk s x))
      ((Smash.continuous_map_mk f).comp continuous_swap)
      ((Smash.continuous_map_mk g).comp continuous_swap) (Smash.map_mk_left f)
      (Smash.map_mk_left g)).comp continuous_swap)
    (fun k s x ↦ by
      rcases P.disj s with h | h
      · have h' : P.left.1 (k • s) = s₀ := by rw [P.left.1.map_smul, h, hs₀]
        rw [P.glue_of_left (Smash.map_mk_left f _) (Smash.map_mk_left g _) h,
          P.glue_of_left (Smash.map_mk_left f _) (Smash.map_mk_left g _) h', P.right.1.map_smul,
          ← g.1.map_smul]
        rfl
      · have h' : P.right.1 (k • s) = s₀ := by rw [P.right.1.map_smul, h, hs₀]
        rw [P.glue_of_right h, P.glue_of_right h', P.left.1.map_smul, ← f.1.map_smul]
        rfl)
    (fun x ↦ P.glue_base P.right.2 (Smash.map_mk_left f x)) fun s ↦ by
      rcases P.disj s with h | h
      · rw [P.glue_of_left (Smash.map_mk_left f _) (Smash.map_mk_left g _) h,
          Smash.map_mk_right]
      · rw [P.glue_of_right h, Smash.map_mk_right]

theorem pinchAdd_mk (f g : PointedEquivariantMap G (Smash hs₀ hx₀) B Smash.base b₀) (s : S)
    (x : X) : (pinchAdd P hS hb₀ f g).1 (Smash.mk s x) =
      P.glue (fun s ↦ f.1 (Smash.mk s x)) (fun s ↦ g.1 (Smash.mk s x)) s := rfl

theorem pinchAdd_of_right (f g : PointedEquivariantMap G (Smash hs₀ hx₀) B Smash.base b₀) {s : S}
    (h : P.right.1 s = s₀) (x : X) :
    (pinchAdd P hS hb₀ f g).1 (Smash.mk s x) = f.1 (Smash.mk (P.left.1 s) x) :=
  P.glue_of_right (f := fun s ↦ f.1 (Smash.mk s x)) (g := fun s ↦ g.1 (Smash.mk s x)) h

theorem pinchAdd_of_left (f g : PointedEquivariantMap G (Smash hs₀ hx₀) B Smash.base b₀) {s : S}
    (h : P.left.1 s = s₀) (x : X) :
    (pinchAdd P hS hb₀ f g).1 (Smash.mk s x) = g.1 (Smash.mk (P.right.1 s) x) :=
  P.glue_of_left (f := fun s ↦ f.1 (Smash.mk s x)) (g := fun s ↦ g.1 (Smash.mk s x))
    (Smash.map_mk_left f x) (Smash.map_mk_left g x) h

theorem pinchAdd_homotopic {f₀ f₁ g₀ g₁ : PointedEquivariantMap G (Smash hs₀ hx₀) B Smash.base b₀}
    (hf : PointedEquivariantHomotopic f₀ f₁) (hg : PointedEquivariantHomotopic g₀ g₁) :
    PointedEquivariantHomotopic (pinchAdd P hS hb₀ f₀ g₀) (pinchAdd P hS hb₀ f₁ g₁) := by
  obtain ⟨K, hK⟩ := hf
  obtain ⟨L, hL⟩ := hg
  have hK0 : ∀ t x, K (t, Smash.mk s₀ x) = b₀ := fun t x ↦ by rw [Smash.mk_left, hK]
  have hL0 : ∀ t x, L (t, Smash.mk s₀ x) = b₀ := fun t x ↦ by rw [Smash.mk_left, hL]
  have hc : ∀ {φ ψ : EquivariantMap G (Smash hs₀ hx₀) B} (K : EquivariantHomotopy φ ψ),
      Continuous fun p : (I × X) × S ↦ K (p.1.1, Smash.mk p.2 p.1.2) := fun K ↦
    K.continuous.comp ((continuous_fst.comp continuous_fst).prodMk
      (Collapse.continuous_mk.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst))))
  refine Smash.homotopic_of hb₀ (fun t s x ↦ P.glue (fun s ↦ K (t, Smash.mk s x))
      (fun s ↦ L (t, Smash.mk s x)) s) ?_ (fun k t s x ↦ ?_)
    (fun t x ↦ P.glue_base P.right.2 (hK0 t x)) (fun t s ↦ ?_) (fun s x ↦ ?_) fun s x ↦ ?_
  · exact (P.continuous_glue (b₀ := b₀) hS (T := I × X)
      (f := fun p s ↦ K (p.1, Smash.mk s p.2)) (g := fun p s ↦ L (p.1, Smash.mk s p.2))
      (hc K) (hc L) (fun p ↦ hK0 p.1 p.2) fun p ↦ hL0 p.1 p.2).comp
      ((continuous_fst.prodMk (continuous_snd.comp continuous_snd)).prodMk
        (continuous_fst.comp continuous_snd))
  · rcases P.disj s with h | h
    · have h' : P.left.1 (k • s) = s₀ := by rw [P.left.1.map_smul, h, hs₀]
      rw [P.glue_of_left (hK0 t _) (hL0 t _) h, P.glue_of_left (hK0 t _) (hL0 t _) h',
        P.right.1.map_smul, ← L.map_smul]
      rfl
    · have h' : P.right.1 (k • s) = s₀ := by rw [P.right.1.map_smul, h, hs₀]
      rw [P.glue_of_right h, P.glue_of_right h', P.left.1.map_smul, ← K.map_smul]
      rfl
  · rcases P.disj s with h | h
    · rw [P.glue_of_left (hK0 t _) (hL0 t _) h, Smash.mk_right, hL]
    · rw [P.glue_of_right h, Smash.mk_right, hK]
  · exact P.glue_congr (fun s ↦ K.apply_zero _) (fun s ↦ L.apply_zero _) s
  · exact P.glue_congr (fun s ↦ K.apply_one _) (fun s ↦ L.apply_one _) s

/-- The sum on the homotopy set `[S ∧ X, B]⁰_G` with respect to a pinch of `S`. -/
def pinchAddClasses (c d : PointedEquivariantHomotopyClasses G (Smash hs₀ hx₀) B Smash.base b₀) :
    PointedEquivariantHomotopyClasses G (Smash hs₀ hx₀) B Smash.base b₀ :=
  Quotient.map₂ (pinchAdd P hS hb₀) (fun _ _ h _ _ h' ↦ pinchAdd_homotopic P hS hb₀ h h') c d

theorem pinchAddClasses_mk (f g : PointedEquivariantMap G (Smash hs₀ hx₀) B Smash.base b₀) :
    pinchAddClasses P hS hb₀ (.mk f) (.mk g) = .mk (pinchAdd P hS hb₀ f g) := rfl

/-- The sum is natural: `k ∘ (f + g) ∘ (id ∧ α) = k f (id ∧ α) + k g (id ∧ α)`. -/
theorem comp_pinchAdd_comp {hx₀' : ∀ g : G, g • x₀' = x₀'} (hb₀' : ∀ g : G, g • b₀' = b₀')
    (k : PointedEquivariantMap G B B' b₀ b₀') (α : PointedEquivariantMap G X' X x₀' x₀)
    (f g : PointedEquivariantMap G (Smash hs₀ hx₀) B Smash.base b₀) :
    k.comp ((pinchAdd P hS hb₀ f g).comp (smashMap hs₀ hx₀' hx₀ α)) =
      pinchAdd P hS hb₀' (k.comp (f.comp (smashMap hs₀ hx₀' hx₀ α)))
        (k.comp (g.comp (smashMap hs₀ hx₀' hx₀ α))) := by
  refine Smash.map_ext fun s x ↦ ?_
  rcases P.disj s with h | h
  · rw [pinchAdd_of_left P hS hb₀' _ _ h]
    exact congrArg k.1 (pinchAdd_of_left P hS hb₀ f g h (α.1 x))
  · rw [pinchAdd_of_right P hS hb₀' _ _ h]
    exact congrArg k.1 (pinchAdd_of_right P hS hb₀ f g h (α.1 x))

/-- The class of the constant map. -/
def zeroClass (s₀ : S) (hb₀ : ∀ g : G, g • b₀ = b₀) :
    PointedEquivariantHomotopyClasses G S B s₀ b₀ := .mk (.const s₀ hb₀)

/-- The class of the constant map is a unit if `a` and `b` are homotopic to the identity. -/
theorem isUnital_pinchAddClasses (hl : PointedEquivariantHomotopic P.left (.id G s₀))
    (hr : PointedEquivariantHomotopic P.right (.id G s₀)) :
    EckmannHilton.IsUnital (pinchAddClasses (hs₀ := hs₀) (hx₀ := hx₀) P hS hb₀)
      (zeroClass Smash.base hb₀) := by
  have hid : ∀ f : PointedEquivariantMap G (Smash hs₀ hx₀) B Smash.base b₀,
      f.comp (smashLeft hs₀ hs₀ hx₀ (.id G s₀)) = f := fun f ↦ Smash.map_ext fun _ _ ↦ rfl
  have hL : ∀ c, pinchAddClasses (hs₀ := hs₀) (hx₀ := hx₀) P hS hb₀ (zeroClass Smash.base hb₀) c =
      c := fun c ↦ by
    induction c using Quotient.inductionOn with
    | h f =>
    refine Quotient.sound ?_
    have h1 : pinchAdd P hS hb₀ (.const Smash.base hb₀) f =
        f.comp (smashLeft hs₀ hs₀ hx₀ P.right) := Smash.map_ext fun s x ↦ by
      rcases P.disj s with h | h
      · exact pinchAdd_of_left P hS hb₀ _ _ h x
      · refine (pinchAdd_of_right P hS hb₀ _ _ h x).trans ?_
        rw [PointedEquivariantMap.comp_apply, smashLeft_mk, h, Smash.map_mk_left]
        rfl
    change PointedEquivariantHomotopic (pinchAdd P hS hb₀ (.const Smash.base hb₀) f) f
    rw [h1]
    have h2 := (PointedEquivariantHomotopic.refl f).comp (smashLeft_homotopic hs₀ hs₀ hx₀ hr)
    rwa [hid] at h2
  have hR : ∀ c, pinchAddClasses (hs₀ := hs₀) (hx₀ := hx₀) P hS hb₀ c (zeroClass Smash.base hb₀) =
      c := fun c ↦ by
    induction c using Quotient.inductionOn with
    | h f =>
    refine Quotient.sound ?_
    have h1 : pinchAdd P hS hb₀ f (.const Smash.base hb₀) =
        f.comp (smashLeft hs₀ hs₀ hx₀ P.left) := Smash.map_ext fun s x ↦ by
      rcases P.disj s with h | h
      · refine (pinchAdd_of_left P hS hb₀ _ _ h x).trans ?_
        rw [PointedEquivariantMap.comp_apply, smashLeft_mk, h, Smash.map_mk_left]
        rfl
      · exact pinchAdd_of_right P hS hb₀ _ _ h x
    change PointedEquivariantHomotopic (pinchAdd P hS hb₀ f (.const Smash.base hb₀)) f
    rw [h1]
    have h2 := (PointedEquivariantHomotopic.refl f).comp (smashLeft_homotopic hs₀ hs₀ hx₀ hl)
    rwa [hid] at h2
  exact { left_id := hL, right_id := hR }

/-- **Interchange**: the sums of two commuting pinches satisfy
`(f + g) +' (h + k) = (f +' h) + (g +' k)`. -/
theorem pinchAdd_interchange (P' : Pinch G s₀)
    (hll : ∀ s, P.left.1 (P'.left.1 s) = P'.left.1 (P.left.1 s))
    (hlr : ∀ s, P.left.1 (P'.right.1 s) = P'.right.1 (P.left.1 s))
    (hrl : ∀ s, P.right.1 (P'.left.1 s) = P'.left.1 (P.right.1 s))
    (hrr : ∀ s, P.right.1 (P'.right.1 s) = P'.right.1 (P.right.1 s))
    (f g h k : PointedEquivariantMap G (Smash hs₀ hx₀) B Smash.base b₀) :
    pinchAdd P' hS hb₀ (pinchAdd P hS hb₀ f g) (pinchAdd P hS hb₀ h k) =
      pinchAdd P hS hb₀ (pinchAdd P' hS hb₀ f h) (pinchAdd P' hS hb₀ g k) := by
  refine Smash.map_ext fun s x ↦ ?_
  rcases P.disj s with h1 | h1 <;> rcases P'.disj s with h2 | h2
  · rw [pinchAdd_of_left P' hS hb₀ _ _ h2, pinchAdd_of_left P hS hb₀ _ _ h1,
      pinchAdd_of_left P hS hb₀ _ _ (by rw [hlr, h1, P'.right.2]),
      pinchAdd_of_left P' hS hb₀ _ _ (by rw [← hrl, h2, P.right.2]), hrr]
  · rw [pinchAdd_of_right P' hS hb₀ _ _ h2, pinchAdd_of_left P hS hb₀ _ _ h1,
      pinchAdd_of_left P hS hb₀ _ _ (by rw [hll, h1, P'.left.2]),
      pinchAdd_of_right P' hS hb₀ _ _ (by rw [← hrr, h2, P.right.2]), hrl]
  · rw [pinchAdd_of_left P' hS hb₀ _ _ h2, pinchAdd_of_right P hS hb₀ _ _ h1,
      pinchAdd_of_right P hS hb₀ _ _ (by rw [hrr, h1, P'.right.2]),
      pinchAdd_of_left P' hS hb₀ _ _ (by rw [← hll, h2, P.left.2]), hlr]
  · rw [pinchAdd_of_right P' hS hb₀ _ _ h2, pinchAdd_of_right P hS hb₀ _ _ h1,
      pinchAdd_of_right P hS hb₀ _ _ (by rw [hrl, h1, P'.left.2]),
      pinchAdd_of_right P' hS hb₀ _ _ (by rw [← hlr, h2, P.left.2]), hll]

end Add

/-! ### Double pinches and the group structure -/

variable (G) in
/-- **A double pinch** of `S`: two commuting pinches, whose maps are homotopic to the identity, and
a map `n : S → S` such that the sum of the identity and `n` with respect to the first pinch is
null-homotopic. These data define a group structure on `[S ∧ X, B]⁰_G`. -/
structure DoublePinch (s₀ : S) where
  /-- The first pinch. -/
  fst : Pinch G s₀
  /-- The second pinch. -/
  snd : Pinch G s₀
  fst_left : PointedEquivariantHomotopic fst.left (.id G s₀)
  fst_right : PointedEquivariantHomotopic fst.right (.id G s₀)
  snd_left : PointedEquivariantHomotopic snd.left (.id G s₀)
  snd_right : PointedEquivariantHomotopic snd.right (.id G s₀)
  left_left : ∀ s, fst.left.1 (snd.left.1 s) = snd.left.1 (fst.left.1 s)
  left_right : ∀ s, fst.left.1 (snd.right.1 s) = snd.right.1 (fst.left.1 s)
  right_left : ∀ s, fst.right.1 (snd.left.1 s) = snd.left.1 (fst.right.1 s)
  right_right : ∀ s, fst.right.1 (snd.right.1 s) = snd.right.1 (fst.right.1 s)
  /-- The inversion. -/
  inv : PointedEquivariantMap G S S s₀ s₀
  /-- The sum of the identity and the inversion. -/
  fold : PointedEquivariantMap G S S s₀ s₀
  fold_of_right : ∀ s, fst.right.1 s = s₀ → fold.1 s = fst.left.1 s
  fold_of_left : ∀ s, fst.left.1 s = s₀ → fold.1 s = inv.1 (fst.right.1 s)
  fold_homotopic : ∀ hs₀ : ∀ g : G, g • s₀ = s₀, PointedEquivariantHomotopic fold (.const s₀ hs₀)

namespace DoublePinch

variable (D : DoublePinch G s₀) (hS : IsClosed ({s₀} : Set S)) (hs₀ : ∀ g : G, g • s₀ = s₀)
  (hx₀ : ∀ g : G, g • x₀ = x₀) (hb₀ : ∀ g : G, g • b₀ = b₀)

/-- The two sums of a double pinch agree and satisfy the law of interchange. -/
theorem interchange (a b c d : PointedEquivariantHomotopyClasses G (Smash hs₀ hx₀) B
    Smash.base b₀) :
    pinchAddClasses D.fst hS hb₀ (pinchAddClasses D.snd hS hb₀ a b)
        (pinchAddClasses D.snd hS hb₀ c d) =
      pinchAddClasses D.snd hS hb₀ (pinchAddClasses D.fst hS hb₀ a c)
        (pinchAddClasses D.fst hS hb₀ b d) := by
  induction a using Quotient.inductionOn with
  | h a =>
  induction b using Quotient.inductionOn with
  | h b =>
  induction c using Quotient.inductionOn with
  | h c =>
  induction d using Quotient.inductionOn with
  | h d =>
  exact congrArg PointedEquivariantHomotopyClasses.mk (pinchAdd_interchange D.fst hS hb₀ D.snd
    D.left_left D.left_right D.right_left D.right_right a c b d).symm

/-- The class of `f ∘ (n ∧ id)` is the inverse of the class of `f`. -/
def negClasses (hs₀ : ∀ g : G, g • s₀ = s₀) (hx₀ : ∀ g : G, g • x₀ = x₀) :
    PointedEquivariantHomotopyClasses G (Smash hs₀ hx₀) B Smash.base b₀ →
      PointedEquivariantHomotopyClasses G (Smash hs₀ hx₀) B Smash.base b₀ :=
  Quotient.map (fun f ↦ f.comp (smashLeft hs₀ hs₀ hx₀ D.inv))
    fun _ _ h ↦ h.comp (PointedEquivariantHomotopic.refl _)

theorem add_negClasses (c : PointedEquivariantHomotopyClasses G (Smash hs₀ hx₀) B Smash.base b₀) :
    pinchAddClasses D.fst hS hb₀ c (D.negClasses hs₀ hx₀ c) = zeroClass Smash.base hb₀ := by
  induction c using Quotient.inductionOn with
  | h f =>
  refine Quotient.sound ?_
  have h1 : pinchAdd D.fst hS hb₀ f (f.comp (smashLeft hs₀ hs₀ hx₀ D.inv)) =
      f.comp (smashLeft hs₀ hs₀ hx₀ D.fold) := Smash.map_ext fun s x ↦ by
    rcases D.fst.disj s with h | h
    · rw [pinchAdd_of_left D.fst hS hb₀ _ _ h, PointedEquivariantMap.comp_apply,
        PointedEquivariantMap.comp_apply, smashLeft_mk, smashLeft_mk, D.fold_of_left s h]
    · rw [pinchAdd_of_right D.fst hS hb₀ _ _ h, PointedEquivariantMap.comp_apply, smashLeft_mk,
        D.fold_of_right s h]
  have h2 : f.comp (smashLeft hs₀ hs₀ hx₀ (.const s₀ hs₀)) = .const Smash.base hb₀ :=
    Smash.map_ext fun s x ↦ Smash.map_mk_left f x
  change PointedEquivariantHomotopic (pinchAdd D.fst hS hb₀ f _) (.const Smash.base hb₀)
  rw [h1, ← h2]
  exact (PointedEquivariantHomotopic.refl f).comp
    (smashLeft_homotopic hs₀ hs₀ hx₀ (D.fold_homotopic hs₀))

/-- **The group structure** on `[S ∧ X, B]⁰_G` defined by a double pinch of `S` (T. tom Dieck,
*Transformation Groups*, p. 140, for `S = S^V` with `dim V^G ≥ 2`). -/
abbrev addCommGroup :
    AddCommGroup (PointedEquivariantHomotopyClasses G (Smash hs₀ hx₀) B Smash.base b₀) :=
  have h₁ := isUnital_pinchAddClasses (hs₀ := hs₀) (hx₀ := hx₀) D.fst hS hb₀ D.fst_left
    D.fst_right
  have h₂ := isUnital_pinchAddClasses (hs₀ := hs₀) (hx₀ := hx₀) D.snd hS hb₀ D.snd_left
    D.snd_right
  have hcomm := (EckmannHilton.mul_comm h₂ h₁ fun a b c d ↦ (D.interchange hS hs₀ hx₀ hb₀ a c b
      d).symm).comm
  letI : Add (PointedEquivariantHomotopyClasses G (Smash hs₀ hx₀) B Smash.base b₀) :=
    ⟨pinchAddClasses D.fst hS hb₀⟩
  letI : Zero (PointedEquivariantHomotopyClasses G (Smash hs₀ hx₀) B Smash.base b₀) :=
    ⟨zeroClass Smash.base hb₀⟩
  letI : Neg (PointedEquivariantHomotopyClasses G (Smash hs₀ hx₀) B Smash.base b₀) :=
    ⟨D.negClasses hs₀ hx₀⟩
  { AddGroup.ofLeftAxioms (EckmannHilton.mul_assoc h₂ h₁ fun a b c d ↦
        (D.interchange hS hs₀ hx₀ hb₀ a c b d).symm).assoc h₁.left_id
      fun c ↦ (hcomm _ _).trans (D.add_negClasses hS hs₀ hx₀ hb₀ c) with
    add_comm := hcomm }

end DoublePinch

end TopComb
