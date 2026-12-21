module

public import TopComb.TransformationGroups.Coinduction
public import Mathlib.Topology.Homotopy.Basic

/-!
# Pointed `G`-homotopy sets and coinduction

`PointedGHomotopySet G A a₀ B b₀ = [A, B]^G_0`: the pointed `G`-maps `(A, a₀) → (B, b₀)` up to
`G`-homotopy relative to the base point. For a subgroup `H ⊆ G`, a pointed `G`-space `A` and a
pointed `H`-space `B` (base points fixed by the groups), the coinduced space
`Top_H(G, B)` (`Coinduced H B`, pointed by the constant map) satisfies

  `[res_H A, B]^H_0 ≅ [A, Top_H(G, B)]^G_0`

(`coinducedPointedHomotopyEquiv`): the bijection `F ↦ (a ↦ F(a)(e))` of I(4.11) of
T. tom Dieck, *Transformation Groups* (de Gruyter 1987) preserves base points and carries
homotopies to homotopies. This is display II(6.10) of the book (p. 147), stated there for finite
`G`. Here `G` is any group, acting on `A` by homeomorphisms.
-/

@[expose] public section

noncomputable section

open Set Topology unitInterval

namespace TopComb

universe u v w

variable (G : Type u) [Group G] {A : Type v} {B : Type w} [TopologicalSpace A]
  [TopologicalSpace B] [MulAction G A] [MulAction G B]

/-- Pointed `G`-maps `(A, a₀) → (B, b₀)`. -/
def PointedGMap (a₀ : A) (b₀ : B) : Type _ :=
  {φ : C(A, B) // (∀ (g : G) x, φ (g • x) = g • φ x) ∧ φ a₀ = b₀}

/-- Two maps are **pointed `G`-homotopic** if they are joined by a homotopy through pointed
`G`-maps. -/
def IsPointedGHomotopic (a₀ : A) (b₀ : B) (φ ψ : C(A, B)) : Prop :=
  ∃ F : C(I × A, B), (∀ (g : G) t x, F (t, g • x) = g • F (t, x)) ∧ (∀ t, F (t, a₀) = b₀) ∧
    (∀ x, F (0, x) = φ x) ∧ ∀ x, F (1, x) = ψ x

namespace IsPointedGHomotopic

variable {G} {a₀ : A} {b₀ : B}

theorem refl (φ : PointedGMap G a₀ b₀) : IsPointedGHomotopic G a₀ b₀ φ.1 φ.1 :=
  ⟨φ.1.comp ContinuousMap.snd, fun g _ x ↦ φ.2.1 g x, fun _ ↦ φ.2.2, fun _ ↦ rfl, fun _ ↦ rfl⟩

theorem symm {φ ψ : C(A, B)} (h : IsPointedGHomotopic G a₀ b₀ φ ψ) :
    IsPointedGHomotopic G a₀ b₀ ψ φ := by
  obtain ⟨F, hG, hb, h0, h1⟩ := h
  refine ⟨F.comp ⟨fun p ↦ (σ p.1, p.2), by fun_prop⟩, fun g t x ↦ hG g _ x, fun t ↦ hb _,
    fun x ↦ ?_, fun x ↦ ?_⟩
  · simpa using h1 x
  · simpa using h0 x

theorem trans {φ ψ χ : C(A, B)} (h : IsPointedGHomotopic G a₀ b₀ φ ψ)
    (h' : IsPointedGHomotopic G a₀ b₀ ψ χ) : IsPointedGHomotopic G a₀ b₀ φ χ := by
  obtain ⟨F, hG, hb, h0, h1⟩ := h
  obtain ⟨F', hG', hb', h0', h1'⟩ := h'
  let K : φ.Homotopy ψ := { toContinuousMap := F, map_zero_left := h0, map_one_left := h1 }
  let K' : ψ.Homotopy χ := { toContinuousMap := F', map_zero_left := h0', map_one_left := h1' }
  let L := K.trans K'
  refine ⟨L.toContinuousMap, fun g t x ↦ ?_, fun t ↦ ?_, fun x ↦ L.apply_zero x,
    fun x ↦ L.apply_one x⟩
  · change L (t, g • x) = g • L (t, x)
    simp only [L, ContinuousMap.Homotopy.trans_apply]
    split_ifs
    · exact hG g _ x
    · exact hG' g _ x
  · change L (t, a₀) = b₀
    simp only [L, ContinuousMap.Homotopy.trans_apply]
    split_ifs
    · exact hb _
    · exact hb' _

end IsPointedGHomotopic

/-- Pointed `G`-homotopy as a setoid on pointed `G`-maps. -/
def pointedGHomotopySetoid (a₀ : A) (b₀ : B) : Setoid (PointedGMap G a₀ b₀) where
  r φ ψ := IsPointedGHomotopic G a₀ b₀ φ.1 ψ.1
  iseqv := ⟨IsPointedGHomotopic.refl, IsPointedGHomotopic.symm, IsPointedGHomotopic.trans⟩

/-- The set `[A, B]^G_0` of pointed `G`-homotopy classes of pointed `G`-maps. -/
def PointedGHomotopySet (a₀ : A) (b₀ : B) : Type _ := Quotient (pointedGHomotopySetoid G a₀ b₀)

/-- The class of a pointed `G`-map in `[A, B]^G_0`. -/
def PointedGHomotopySet.mk {a₀ : A} {b₀ : B} (φ : PointedGMap G a₀ b₀) :
    PointedGHomotopySet G a₀ b₀ :=
  Quotient.mk _ φ

/-! ### Coinduction -/

variable {G} (H : Subgroup G) {C : Type w} [TopologicalSpace C] [MulAction H C]

/-- The base point of `Top_H(G, C)`: the constant map at an `H`-fixed point. -/
def Coinduced.constPt (c₀ : C) (hc₀ : ∀ h : H, h • c₀ = c₀) : Coinduced H C :=
  ⟨fun _ ↦ c₀, fun h _ ↦ (hc₀ h).symm⟩

variable [ContinuousConstSMul G A] {a₀ : A} {c₀ : C} (hc₀ : ∀ h : H, h • c₀ = c₀)

/-- The `G`-homotopy `(t, a) ↦ (g ↦ K(t, g a))` into `Top_H(G, C)` of an `H`-homotopy `K`. -/
def extendHomotopy (K : C(I × A, C)) (hK : ∀ (h : H) t x, K (t, (h : G) • x) = h • K (t, x)) :
    C(I × A, Coinduced H C) :=
  ⟨fun p ↦ ⟨fun g ↦ K (p.1, g • p.2), fun h g ↦ by
      rw [mul_smul, hK]⟩,
    Coinduced.continuous_iff.2 fun g ↦ K.continuous.comp
      (continuous_fst.prodMk ((continuous_const_smul g).comp continuous_snd))⟩

theorem extendHomotopy_apply (K : C(I × A, C))
    (hK : ∀ (h : H) t x, K (t, (h : G) • x) = h • K (t, x)) (t : I) (x : A) (g : G) :
    extendHomotopy H K hK (t, x) g = K (t, g • x) :=
  rfl

theorem extendHomotopy_smul (K : C(I × A, C))
    (hK : ∀ (h : H) t x, K (t, (h : G) • x) = h • K (t, x)) (g : G) (t : I) (x : A) :
    extendHomotopy H K hK (t, g • x) = g • extendHomotopy H K hK (t, x) :=
  Coinduced.ext fun y ↦ by
    simp only [extendHomotopy_apply, Coinduced.smul_apply, mul_smul]

omit [ContinuousConstSMul G A] in
/-- The `H`-homotopy `(t, a) ↦ F(t, a)(e)` of a `G`-homotopy `F` into `Top_H(G, C)`. -/
def restrictHomotopy (F : C(I × A, Coinduced H C)) : C(I × A, C) :=
  ⟨fun p ↦ F p 1, (Coinduced.continuous_apply 1).comp F.continuous⟩

omit [ContinuousConstSMul G A] in
theorem restrictHomotopy_smul (F : C(I × A, Coinduced H C))
    (hF : ∀ (g : G) t x, F (t, g • x) = g • F (t, x)) (h : H) (t : I) (x : A) :
    restrictHomotopy H F (t, (h : G) • x) = h • restrictHomotopy H F (t, x) := by
  change F (t, (h : G) • x) 1 = h • F (t, x) 1
  rw [hF, Coinduced.smul_apply, one_mul, ← mul_one (h : G), Coinduced.map_mul]

/-- **Coinduction on pointed homotopy sets** (tom Dieck, *Transformation Groups*, II(6.10)):
`[res_H A, C]^H_0 ≅ [A, Top_H(G, C)]^G_0`, sending the class of `f` to the class of
`a ↦ (g ↦ f(g a))`, for a base point `a₀` fixed by `G` and `c₀` fixed by `H`. -/
theorem exists_coinducedPointedHomotopyEquiv (ha₀ : ∀ g : G, g • a₀ = a₀) :
    ∃ e : PointedGHomotopySet H a₀ c₀ ≃
        PointedGHomotopySet G a₀ (Coinduced.constPt H c₀ hc₀),
      ∀ f : PointedGMap H a₀ c₀, ∃ F : PointedGMap G a₀ (Coinduced.constPt H c₀ hc₀),
        e (PointedGHomotopySet.mk H f) = PointedGHomotopySet.mk G F ∧
          ∀ x g, F.1 x g = f.1 (g • x) := by
  -- the maps on pointed equivariant maps, through the homotopy constructions at constant time
  have hf : ∀ f : PointedGMap H a₀ c₀, ∀ (h : H) (t : I) (x : A),
      (f.1.comp ContinuousMap.snd) (t, (h : G) • x) = h • (f.1.comp ContinuousMap.snd) (t, x) :=
    fun f h _ x ↦ f.2.1 h x
  let ext : PointedGMap H a₀ c₀ → PointedGMap G a₀ (Coinduced.constPt H c₀ hc₀) := fun f ↦
    ⟨(extendHomotopy H (f.1.comp ContinuousMap.snd) (hf f)).comp
      ⟨fun x ↦ ((0 : I), x), by fun_prop⟩,
      ⟨fun g x ↦ extendHomotopy_smul H _ (hf f) g 0 x, Coinduced.ext fun g ↦ by
        change f.1 (g • a₀) = c₀
        rw [ha₀, f.2.2]⟩⟩
  let res : PointedGMap G a₀ (Coinduced.constPt H c₀ hc₀) → PointedGMap H a₀ c₀ := fun F ↦
    ⟨(restrictHomotopy H (F.1.comp ContinuousMap.snd)).comp ⟨fun x ↦ ((0 : I), x), by fun_prop⟩,
      ⟨fun h x ↦ restrictHomotopy_smul H _ (fun g _ x ↦ F.2.1 g x) h 0 x, by
        change F.1 a₀ 1 = c₀
        rw [F.2.2]
        rfl⟩⟩
  have hext : ∀ f₁ f₂ : PointedGMap H a₀ c₀, IsPointedGHomotopic H a₀ c₀ f₁.1 f₂.1 →
      IsPointedGHomotopic G a₀ (Coinduced.constPt H c₀ hc₀) (ext f₁).1 (ext f₂).1 := by
    rintro f₁ f₂ ⟨K, hK, hb, h0, h1⟩
    refine ⟨extendHomotopy H K hK, fun g t x ↦ extendHomotopy_smul H K hK g t x,
      fun t ↦ Coinduced.ext fun g ↦ ?_, fun x ↦ Coinduced.ext fun g ↦ ?_,
      fun x ↦ Coinduced.ext fun g ↦ ?_⟩
    · change K (t, g • a₀) = c₀
      rw [ha₀, hb]
    · exact h0 (g • x)
    · exact h1 (g • x)
  have hres : ∀ F₁ F₂ : PointedGMap G a₀ (Coinduced.constPt H c₀ hc₀),
      IsPointedGHomotopic G a₀ (Coinduced.constPt H c₀ hc₀) F₁.1 F₂.1 →
      IsPointedGHomotopic H a₀ c₀ (res F₁).1 (res F₂).1 := by
    rintro F₁ F₂ ⟨K, hK, hb, h0, h1⟩
    refine ⟨restrictHomotopy H K, fun h t x ↦ restrictHomotopy_smul H K hK h t x, fun t ↦ ?_,
      fun x ↦ ?_, fun x ↦ ?_⟩
    · change K (t, a₀) 1 = c₀
      rw [hb]
      rfl
    · change K (0, x) 1 = F₁.1 x 1
      rw [h0]
    · change K (1, x) 1 = F₂.1 x 1
      rw [h1]
  have hresext : ∀ f, res (ext f) = f := fun f ↦ Subtype.ext <| ContinuousMap.ext fun x ↦ by
    change f.1 ((1 : G) • x) = f.1 x
    rw [one_smul]
  have hextres : ∀ F, ext (res F) = F := fun F ↦ Subtype.ext <| ContinuousMap.ext fun x ↦
    Coinduced.ext fun g ↦ by
      change F.1 (g • x) 1 = F.1 x g
      rw [F.2.1, Coinduced.smul_apply, one_mul]
  let e : PointedGHomotopySet H a₀ c₀ ≃ PointedGHomotopySet G a₀ (Coinduced.constPt H c₀ hc₀) :=
    { toFun := Quotient.map ext hext
      invFun := Quotient.map res hres
      left_inv := fun q ↦ Quotient.inductionOn q fun f ↦ by
        change Quotient.mk _ (res (ext f)) = Quotient.mk _ f
        rw [hresext]
      right_inv := fun q ↦ Quotient.inductionOn q fun F ↦ by
        change Quotient.mk _ (ext (res F)) = Quotient.mk _ F
        rw [hextres] }
  exact ⟨e, fun f ↦ ⟨ext f, rfl, fun _ _ ↦ rfl⟩⟩

end TopComb
