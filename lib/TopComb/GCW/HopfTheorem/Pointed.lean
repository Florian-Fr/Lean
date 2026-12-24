module

public import TopComb.GCW.WhiteheadSets
public import TopComb.EquivariantHomotopy.PointedCoinduction
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Pointed `G`-homotopy sets

Let `X` be a `G`-space with a fixed point `x₀` whose inclusion is a `G`-cofibration. T. tom Dieck,
*Transformation Groups*, pp. 129–130.

* `TopComb.PointedGHomotopySet.forget`: the forgetful map `[X, Y]⁰_G → [X, Y]_G`.
* `TopComb.PointedGHomotopySet.bijective_forget`: the forgetful map is bijective if `Y^G` is simply
  connected (II(4.15)).
* `TopComb.exists_collapsing_map`: there is a `G`-map `X → X` which is pointed `G`-homotopic to the
  identity and constant in a neighbourhood of `x₀`.
-/

@[expose] public section

noncomputable section

open Set Topology unitInterval

namespace TopComb

variable {G : Type} [Group G] {X Y : Type} [MulAction G X] [MulAction G Y] [TopologicalSpace X]
  [TopologicalSpace Y]

section Conversion

variable {x₀ : X} {y₀ : Y}

/-- The underlying `G`-map of a pointed `G`-map. -/
abbrev PointedGMap.toGMap (f : PointedGMap G x₀ y₀) : GMap G X Y := ⟨f.1, f.2.1⟩

/-- A `G`-map with `f(x₀) = y₀` as a pointed `G`-map. -/
abbrev GMap.toPointed (f : GMap G X Y) (h : f.1 x₀ = y₀) : PointedGMap G x₀ y₀ := ⟨f.1, f.2, h⟩

end Conversion

namespace IsPointedGHomotopic

variable {x₀ : X} {y₀ : Y} {φ ψ : C(X, Y)}

theorem isGHomotopic (h : IsPointedGHomotopic G x₀ y₀ φ ψ) : IsGHomotopic G φ ψ := by
  obtain ⟨F, hG, -, h0, h1⟩ := h
  exact ⟨F, hG, h0, h1⟩

theorem comp_left {Z : Type} [MulAction G Z] [TopologicalSpace Z] {z₀ : Z}
    (h : IsPointedGHomotopic G x₀ y₀ φ ψ) (α : GMap G Y Z) (hα : α.1 y₀ = z₀) :
    IsPointedGHomotopic G x₀ z₀ (α.1.comp φ) (α.1.comp ψ) := by
  obtain ⟨F, hG, hF, h0, h1⟩ := h
  exact ⟨α.1.comp F, fun g t x ↦ (congrArg α.1 (hG g t x)).trans (α.2 g _),
    fun t ↦ (congrArg α.1 (hF t)).trans hα, fun x ↦ congrArg α.1 (h0 x),
    fun x ↦ congrArg α.1 (h1 x)⟩

theorem comp_right {Z : Type} [MulAction G Z] [TopologicalSpace Z] {z₀ : Z}
    (h : IsPointedGHomotopic G x₀ y₀ φ ψ) (β : GMap G Z X) (hβ : β.1 z₀ = x₀) :
    IsPointedGHomotopic G z₀ y₀ (φ.comp β.1) (ψ.comp β.1) := by
  obtain ⟨F, hG, hF, h0, h1⟩ := h
  exact ⟨F.comp ⟨fun p ↦ (p.1, β.1 p.2), by fun_prop⟩,
    fun g t z ↦ (congrArg (fun x ↦ F (t, x)) (β.2 g z)).trans (hG g t _),
    fun t ↦ (congrArg (fun x ↦ F (t, x)) hβ).trans (hF t), fun z ↦ h0 _, fun z ↦ h1 _⟩

end IsPointedGHomotopic

namespace PointedGHomotopySet

variable {x₀ : X} {y₀ : Y}

theorem mk_surjective : Function.Surjective (mk G : PointedGMap G x₀ y₀ → _) :=
  Quotient.mk_surjective

theorem mk_eq_mk_iff {f f' : PointedGMap G x₀ y₀} :
    mk G f = mk G f' ↔ IsPointedGHomotopic G x₀ y₀ f.1 f'.1 :=
  Quotient.eq

/-- The forgetful map `[X, Y]⁰_G → [X, Y]_G`. -/
def forget : PointedGHomotopySet G x₀ y₀ → GHomotopySet G X Y :=
  Quotient.map PointedGMap.toGMap fun _ _ h ↦ h.isGHomotopic

end PointedGHomotopySet

variable [TopologicalSpace G] [ContinuousSMul G Y] {x₀ : X} {y₀ : Y}

/-- If `Y^G` is path connected, every `G`-map is `G`-homotopic to a pointed one. -/
theorem exists_pointed_of_isGCofibration (hX : IsGCofibration G ({x₀} : Set X))
    (hy : y₀ ∈ MulAction.fixedPoints G Y) [PathConnectedSpace (MulAction.fixedPoints G Y)]
    (f : GMap G X Y) : ∃ f' : PointedGMap G x₀ y₀, IsGHomotopic G f.1 f'.1 := by
  have hx (g : G) : g • x₀ = x₀ := hX.2.1 g x₀ rfl
  have hfx : f.1 x₀ ∈ MulAction.fixedPoints G Y := fun g ↦ by rw [← f.2, hx]
  let γ : Path (⟨f.1 x₀, hfx⟩ : MulAction.fixedPoints G Y) ⟨y₀, hy⟩ :=
    PathConnectedSpace.somePath _ _
  obtain ⟨F, hG, h0, hF⟩ := hX.2.2 Y f.1 (fun p ↦ γ p.1) f.2 (by fun_prop)
    (fun g t _ _ ↦ ((γ t).2 g).symm) (by
      rintro _ rfl
      exact congrArg Subtype.val γ.source)
  refine ⟨⟨F.comp ⟨fun x ↦ (1, x), by fun_prop⟩, fun g x ↦ hG g 1 x, ?_⟩,
    F, hG, h0, fun _ ↦ rfl⟩
  exact (hF 1 x₀ rfl).trans (congrArg Subtype.val γ.target)

/-- If `Y^G` is simply connected, `G`-homotopic pointed maps are pointed `G`-homotopic. -/
theorem IsGHomotopic.isPointedGHomotopic (hX : IsGCofibration G ({x₀} : Set X))
    [SimplyConnectedSpace (MulAction.fixedPoints G Y)] {f f' : C(X, Y)} (h : IsGHomotopic G f f')
    (hf : f x₀ = y₀) (hf' : f' x₀ = y₀) : IsPointedGHomotopic G x₀ y₀ f f' := by
  obtain ⟨H, hG, h0, h1⟩ := h
  have hx (g : G) : g • x₀ = x₀ := hX.2.1 g x₀ rfl
  have hHx (t : I) : H (t, x₀) ∈ MulAction.fixedPoints G Y := fun g ↦ by rw [← hG, hx]
  have hy : y₀ ∈ MulAction.fixedPoints G Y := by
    rw [← hf, ← h0]
    exact hHx 0
  let ω : Path (⟨y₀, hy⟩ : MulAction.fixedPoints G Y) ⟨y₀, hy⟩ :=
    { toFun := fun t ↦ ⟨H (t, x₀), hHx t⟩
      continuous_toFun := by fun_prop
      source' := Subtype.ext ((h0 x₀).trans hf)
      target' := Subtype.ext ((h1 x₀).trans hf') }
  obtain ⟨κ⟩ : ω.Homotopic (Path.refl _) := SimplyConnectedSpace.paths_homotopic _ _
  let H' : C(X, C(I, Y)) := (H.comp ⟨Prod.swap, continuous_swap⟩).curry
  let k : C(I, C(I, Y)) :=
    ((⟨Subtype.val, continuous_subtype_val⟩ : C(MulAction.fixedPoints G Y, Y)).comp
      κ.toContinuousMap).curry
  obtain ⟨E, hEG, hE0, hE⟩ := hX.2.2 C(I, Y) H' (fun p ↦ k p.1)
    (fun g x ↦ ContinuousMap.ext fun t ↦ hG g t x) (by fun_prop)
    (fun g s _ _ ↦ ContinuousMap.ext fun t ↦ ((κ (s, t)).2 g).symm) (by
      rintro _ rfl
      refine ContinuousMap.ext fun t ↦ ?_
      exact congrArg Subtype.val (κ.apply_zero t))
  have hE' (s t : I) : E (s, x₀) t = κ (s, t) := congrArg (fun c : C(I, Y) ↦ c t) (hE s x₀ rfl)
  have hs0 (s : I) : E (s, x₀) 0 = y₀ := (hE' s 0).trans (congrArg Subtype.val (κ.source s))
  have hs1 (s : I) : E (s, x₀) 1 = y₀ := (hE' s 1).trans (congrArg Subtype.val (κ.target s))
  have h1t (t : I) : E (1, x₀) t = y₀ := (hE' 1 t).trans (congrArg Subtype.val (κ.apply_one t))
  have hE0' (x : X) (t : I) : E (0, x) t = H (t, x) := congrArg (fun c : C(I, Y) ↦ c t) (hE0 x)
  have hGE (g : G) (s : I) (x : X) (t : I) : E (s, g • x) t = g • E (s, x) t :=
    congrArg (fun c : C(I, Y) ↦ c t) (hEG g s x)
  -- the homotopy along the three other edges of the square
  let e (t : I) : C(X, Y) := ⟨fun x ↦ E (1, x) t, by fun_prop⟩
  have a : IsPointedGHomotopic G x₀ y₀ f (e 0) :=
    ⟨⟨fun p ↦ E p 0, by fun_prop⟩, fun g s x ↦ hGE g s x 0, hs0,
      fun x ↦ (hE0' x 0).trans (h0 x), fun _ ↦ rfl⟩
  have b : IsPointedGHomotopic G x₀ y₀ (e 0) (e 1) :=
    ⟨⟨fun p ↦ E (1, p.2) p.1, by fun_prop⟩, fun g s x ↦ hGE g 1 x s, h1t, fun _ ↦ rfl,
      fun _ ↦ rfl⟩
  have c : IsPointedGHomotopic G x₀ y₀ f' (e 1) :=
    ⟨⟨fun p ↦ E p 1, by fun_prop⟩, fun g s x ↦ hGE g s x 1, hs1,
      fun x ↦ (hE0' x 1).trans (h1 x), fun _ ↦ rfl⟩
  exact (a.trans b).trans c.symm

/-- **tom Dieck II(4.15).** If the inclusion of the base point of `X` is a `G`-cofibration and `Y^G`
is simply connected, the forgetful map `[X, Y]⁰_G → [X, Y]_G` is bijective. -/
theorem PointedGHomotopySet.bijective_forget (hX : IsGCofibration G ({x₀} : Set X))
    (hy : y₀ ∈ MulAction.fixedPoints G Y) [SimplyConnectedSpace (MulAction.fixedPoints G Y)] :
    Function.Bijective (forget : PointedGHomotopySet G x₀ y₀ → GHomotopySet G X Y) := by
  constructor
  · intro a b h
    obtain ⟨f, rfl⟩ := mk_surjective a
    obtain ⟨f', rfl⟩ := mk_surjective b
    exact mk_eq_mk_iff.2 (IsGHomotopic.isPointedGHomotopic hX (Quotient.exact h) f.2.2 f'.2.2)
  · intro a
    obtain ⟨f, rfl⟩ := Quotient.mk_surjective a
    obtain ⟨f', h⟩ := exists_pointed_of_isGCofibration hX hy f
    exact ⟨mk G f', Quotient.sound h.symm⟩

omit [TopologicalSpace X] [TopologicalSpace G] in
/-- The subspace `0 × X ∪ I × x₀` of the cylinder, for a fixed point `x₀`. -/
def whisker (hx : ∀ g : G, g • x₀ = x₀) : SubMulAction G (GCyl X) where
  carrier := {p | p.1 = 0 ∨ p.2 = x₀}
  smul_mem' g _ hp := hp.imp id fun h ↦ (congrArg (g • ·) h).trans (hx g)

variable [ContinuousSMul G X]

instance (hx : ∀ g : G, g • x₀ = x₀) : ContinuousSMul G (whisker hx) :=
  ⟨(continuous_fst.smul (continuous_subtype_val.comp continuous_snd)).subtype_mk _⟩

/-- If the inclusion of `x₀` is a `G`-cofibration, there is a `G`-map `X → X`, pointed
`G`-homotopic to the identity, which maps a neighbourhood of `x₀` to `x₀`. -/
theorem exists_collapsing_map (hX : IsGCofibration G ({x₀} : Set X)) :
    ∃ h : GMap G X X, IsPointedGHomotopic G x₀ x₀ (ContinuousMap.id X) h.1 ∧
      ∃ W : Set X, IsOpen W ∧ x₀ ∈ W ∧ ∀ x ∈ W, h.1 x = x₀ := by
  have hx (g : G) : g • x₀ = x₀ := hX.2.1 g x₀ rfl
  let f₀ : C(X, whisker hx) := ⟨fun x ↦ ⟨GCyl.homeomorphProd.symm (0, x), .inl rfl⟩,
    (GCyl.homeomorphProd.symm.continuous.comp (by fun_prop)).subtype_mk _⟩
  let φ : I × X → whisker hx := fun p ↦ ⟨GCyl.homeomorphProd.symm (p.1, x₀), .inr rfl⟩
  have hφ : Continuous φ := (GCyl.homeomorphProd.symm.continuous.comp (by fun_prop)).subtype_mk _
  obtain ⟨Φ, hΦG, hΦ0, hΦ⟩ := hX.2.2 (whisker hx) f₀ φ (fun _ _ ↦ rfl) hφ.continuousOn
    (fun g t _ _ ↦ Subtype.ext (Prod.ext rfl (hx g).symm)) (by
      rintro _ rfl
      rfl)
  have hsnd : Continuous fun m : whisker hx ↦ (m : GCyl X).2 :=
    (continuous_snd (X := I) (Y := X)).comp continuous_subtype_val
  have hfst : Continuous fun m : whisker hx ↦ (m : GCyl X).1 :=
    (continuous_fst (X := I) (Y := X)).comp continuous_subtype_val
  let F : C(I × X, X) := ⟨fun p ↦ (Φ p : GCyl X).2, hsnd.comp Φ.continuous⟩
  have hFG (g : G) (t : I) (x : X) : F (t, g • x) = g • F (t, x) :=
    congrArg (fun m : whisker hx ↦ (m : GCyl X).2) (hΦG g t x)
  refine ⟨⟨F.comp ⟨fun x ↦ (1, x), by fun_prop⟩, fun g x ↦ hFG g 1 x⟩,
    ⟨F, hFG, fun t ↦ congrArg (fun m : whisker hx ↦ (m : GCyl X).2) (hΦ t x₀ rfl),
      fun x ↦ congrArg (fun m : whisker hx ↦ (m : GCyl X).2) (hΦ0 x), fun _ ↦ rfl⟩,
    {x | (Φ (1, x) : GCyl X).1 ≠ 0}, ?_, ?_, fun x hx ↦ (Φ (1, x)).2.resolve_left hx⟩
  · exact isOpen_ne.preimage (hfst.comp (Φ.continuous.comp (by fun_prop)))
  · have h1 : (Φ (1, x₀) : GCyl X).1 = 1 :=
      congrArg (fun m : whisker hx ↦ (m : GCyl X).1) (hΦ 1 x₀ rfl)
    rw [mem_ofPred_eq, h1]
    exact one_ne_zero

end TopComb
