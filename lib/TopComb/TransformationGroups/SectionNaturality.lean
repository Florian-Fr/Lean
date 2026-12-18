module

public import TopComb.TransformationGroups.OrbitTypeBundle

/-!
# Naturality of the sections of Theorem II.5.13

G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972), Theorem
II.5.13 (p. 90), puts the equivariant maps `f : X → Y` in natural one-one correspondence with the
sections `f̄` of `Y^H ×_K X^H → X^H / K` (`K = N(H) ⧸ H`), characterized by
`f̄(K(x)) = [f(x), x]` for `x ∈ X^H` (`exists_equivariantMap_equiv_section`). The characterization
determines the correspondence; this file shows that any correspondences with this
characterization commute with equivariant maps of `Y` and of `X`.

* `fixedMap`: the map `Y^H → Y'^H` induced by an equivariant map `φ : Y → Y'`;
* `balancedProductMap`: the map `E ×_K A → E' ×_K A'`, `[e, a] ↦ [u(e), v(a)]`;
* `orbitRelQuotientMap`: the map `A / K → A' / K` of orbit spaces induced by a `K`-equivariant
  map;
* `section_eq_of_mk_eq`: the characterization determines the correspondence;
* `section_comp_left`: naturality in `Y`, `e_{Y'}(φ ∘ f) = (φ^H ×_K id) ∘ e_Y(f)`;
* `section_comp_right`: naturality in `X`, `(id ×_K ψ^H) ∘ e_{X'}(f ∘ ψ) = e_X(f) ∘ ψ̄`.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction Function TauCeti

namespace TopComb

/-! ### Maps of balanced products and of orbit spaces -/

section Maps

variable {K : Type*} [Group K] {E E' A A' : Type*} [MulAction K E] [MulAction K E']
  [MulAction K A] [MulAction K A']

/-- **The map of balanced products induced by equivariant maps.** For `K`-equivariant maps
`u : E → E'` and `v : A → A'`, the map `E ×_K A → E' ×_K A'`, `[e, a] ↦ [u(e), v(a)]`. -/
def balancedProductMap (u : E → E') (hu : ∀ (k : K) e, u (k • e) = k • u e) (v : A → A')
    (hv : ∀ (k : K) a, v (k • a) = k • v a) : BalancedProduct K E A → BalancedProduct K E' A' :=
  Quotient.map' (Prod.map u v) fun _ _ ⟨k, hk⟩ =>
    ⟨k, by rw [← hk]; exact Prod.ext (hu k _).symm (hv k _).symm⟩

@[simp]
theorem balancedProductMap_mk (u : E → E') (hu : ∀ (k : K) e, u (k • e) = k • u e) (v : A → A')
    (hv : ∀ (k : K) a, v (k • a) = k • v a) (e : E) (a : A) :
    balancedProductMap u hu v hv (BalancedProduct.mk K e a) = BalancedProduct.mk K (u e) (v a) :=
  rfl

/-- **Continuity of the map of balanced products.** The map `[e, a] ↦ [u(e), v(a)]` is continuous
for continuous `u` and `v`. -/
theorem continuous_balancedProductMap [TopologicalSpace E] [TopologicalSpace E']
    [TopologicalSpace A] [TopologicalSpace A'] {u : E → E'} (hu : ∀ (k : K) e, u (k • e) = k • u e)
    {v : A → A'} (hv : ∀ (k : K) a, v (k • a) = k • v a) (hu' : Continuous u)
    (hv' : Continuous v) : Continuous (balancedProductMap u hu v hv) :=
  (hu'.prodMap hv').quotient_map' _

/-- **The map of orbit spaces induced by an equivariant map.** For a `K`-equivariant map
`v : A → A'`, the map `A / K → A' / K`, `K(a) ↦ K(v(a))`. -/
def orbitRelQuotientMap (v : A → A') (hv : ∀ (k : K) a, v (k • a) = k • v a) :
    orbitRel.Quotient K A → orbitRel.Quotient K A' :=
  Quotient.map' v fun _ _ ⟨k, hk⟩ => ⟨k, by rw [← hk, hv]⟩

@[simp]
theorem orbitRelQuotientMap_mk (v : A → A') (hv : ∀ (k : K) a, v (k • a) = k • v a) (a : A) :
    orbitRelQuotientMap v hv (Quotient.mk _ a) = Quotient.mk _ (v a) :=
  rfl

/-- **Continuity of the map of orbit spaces.** The map `K(a) ↦ K(v(a))` is continuous for
continuous `v`. -/
theorem continuous_orbitRelQuotientMap [TopologicalSpace A] [TopologicalSpace A'] {v : A → A'}
    (hv : ∀ (k : K) a, v (k • a) = k • v a) (hv' : Continuous v) :
    Continuous (orbitRelQuotientMap v hv) :=
  hv'.quotient_map' _

end Maps

/-! ### Maps of fixed sets -/

section Fixed

variable {G : Type*} [Group G] (H : Subgroup G) {Y Y' : Type*} [MulAction G Y] [MulAction G Y']

/-- **The map of fixed sets induced by an equivariant map.** For an equivariant map
`φ : Y → Y'`, the map `Y^H → Y'^H`, `y ↦ φ(y)`. -/
def fixedMap (φ : Y → Y') (hφ : ∀ (g : G) y, φ (g • y) = g • φ y) :
    fixedSubMulAction H Y → fixedSubMulAction H Y' :=
  fun y => ⟨φ y, fun h hh => by rw [← hφ, y.2 h hh]⟩

@[simp]
theorem coe_fixedMap (φ : Y → Y') (hφ : ∀ (g : G) y, φ (g • y) = g • φ y)
    (y : fixedSubMulAction H Y) : (fixedMap H φ hφ y : Y') = φ y :=
  rfl

/-- **The map of fixed sets is `K`-equivariant.** The map `Y^H → Y'^H` induced by an equivariant
map commutes with the action of `K = N(H) ⧸ H`. -/
theorem fixedMap_smul (φ : Y → Y') (hφ : ∀ (g : G) y, φ (g • y) = g • φ y)
    (k : NormalizerQuotient H) (y : fixedSubMulAction H Y) :
    fixedMap H φ hφ (k • y) = k • fixedMap H φ hφ y := by
  induction k using QuotientGroup.induction_on with | H n =>
  exact Subtype.ext (hφ (n : G) (y : Y))

/-- **Continuity of the map of fixed sets.** The map `Y^H → Y'^H` induced by a continuous
equivariant map is continuous. -/
theorem continuous_fixedMap [TopologicalSpace Y] [TopologicalSpace Y'] {φ : Y → Y'}
    (hφ : ∀ (g : G) y, φ (g • y) = g • φ y) (hφ' : Continuous φ) :
    Continuous (fixedMap H φ hφ) :=
  (hφ'.comp continuous_subtype_val).subtype_mk _

end Fixed

/-! ### Naturality -/

section Naturality

variable {G : Type*} [Group G] {H : Subgroup G} {X : Type*} [TopologicalSpace X] [MulAction G X]
  {Y : Type*} [TopologicalSpace Y] [MulAction G Y]

/-- **The characterization of Theorem II.5.13 determines the sections.** Two maps `e₁`, `e₂`
sending equivariant maps `f : X → Y` to maps `X^H / K → Y^H ×_K X^H` with
`e f (K(x)) = [f(x), x]` for `x ∈ X^H` agree. -/
theorem section_eq_of_mk_eq
    (e₁ e₂ : {f : C(X, Y) // ∀ (g : G) (x : X), f (g • x) = g • f x} →
      C(orbitRel.Quotient (NormalizerQuotient H) (fixedSubMulAction H X),
        BalancedProduct (NormalizerQuotient H) (fixedSubMulAction H Y) (fixedSubMulAction H X)))
    (he₁ : ∀ f (x : fixedSubMulAction H X) (y : fixedSubMulAction H Y), (y : Y) = f.1 x →
      e₁ f (Quotient.mk _ x) = BalancedProduct.mk _ y x)
    (he₂ : ∀ f (x : fixedSubMulAction H X) (y : fixedSubMulAction H Y), (y : Y) = f.1 x →
      e₂ f (Quotient.mk _ x) = BalancedProduct.mk _ y x) : e₁ = e₂ := by
  funext f
  refine ContinuousMap.ext fun q => ?_
  induction q using Quotient.inductionOn with | h x =>
  let y : fixedSubMulAction H Y := ⟨f.1 x, fun h hh => by rw [← f.2, x.2 h hh]⟩
  rw [he₁ f x y rfl, he₂ f x y rfl]

/-- **Naturality in `Y` of the sections of Theorem II.5.13** (Bredon, *Introduction to Compact
Transformation Groups*, Theorem II.5.13 (p. 90)). Let `e_Y` and `e_{Y'}` send equivariant maps
`f : X → Y` and `X → Y'` to maps `X^H / K → Y^H ×_K X^H` and `X^H / K → Y'^H ×_K X^H` with
`e f (K(x)) = [f(x), x]` for `x ∈ X^H`. For an equivariant map `φ : Y → Y'`,
`e_{Y'}(φ ∘ f) = (φ^H ×_K id) ∘ e_Y f`. -/
theorem section_comp_left {Y' : Type*} [TopologicalSpace Y'] [MulAction G Y']
    (eY : {f : C(X, Y) // ∀ (g : G) (x : X), f (g • x) = g • f x} →
      C(orbitRel.Quotient (NormalizerQuotient H) (fixedSubMulAction H X),
        BalancedProduct (NormalizerQuotient H) (fixedSubMulAction H Y) (fixedSubMulAction H X)))
    (heY : ∀ f (x : fixedSubMulAction H X) (y : fixedSubMulAction H Y), (y : Y) = f.1 x →
      eY f (Quotient.mk _ x) = BalancedProduct.mk _ y x)
    (eY' : {f : C(X, Y') // ∀ (g : G) (x : X), f (g • x) = g • f x} →
      C(orbitRel.Quotient (NormalizerQuotient H) (fixedSubMulAction H X),
        BalancedProduct (NormalizerQuotient H) (fixedSubMulAction H Y') (fixedSubMulAction H X)))
    (heY' : ∀ f (x : fixedSubMulAction H X) (y : fixedSubMulAction H Y'), (y : Y') = f.1 x →
      eY' f (Quotient.mk _ x) = BalancedProduct.mk _ y x)
    (φ : C(Y, Y')) (hφ : ∀ (g : G) (y : Y), φ (g • y) = g • φ y)
    (f : {f : C(X, Y) // ∀ (g : G) (x : X), f (g • x) = g • f x}) :
    ⇑(eY' ⟨φ.comp f.1, fun g x => by rw [ContinuousMap.comp_apply, f.2, hφ]; rfl⟩) =
      balancedProductMap (fixedMap H φ hφ) (fixedMap_smul H φ hφ) id (fun _ _ => rfl) ∘ eY f := by
  funext q
  induction q using Quotient.inductionOn with | h x =>
  let y : fixedSubMulAction H Y := ⟨f.1 x, fun h hh => by rw [← f.2, x.2 h hh]⟩
  rw [heY' _ x (fixedMap H φ hφ y) rfl, comp_apply, heY f x y rfl]
  rfl

/-- **Naturality in `X` of the sections of Theorem II.5.13** (Bredon, *Introduction to Compact
Transformation Groups*, Theorem II.5.13 (p. 90)). Let `e_X` and `e_{X'}` send equivariant maps
`f : X → Y` and `X' → Y` to maps `X^H / K → Y^H ×_K X^H` and `X'^H / K → Y^H ×_K X'^H` with
`e f (K(x)) = [f(x), x]` for `x` in the fixed set. For an equivariant map `ψ : X' → X`,
`(id ×_K ψ^H) ∘ e_{X'}(f ∘ ψ) = e_X f ∘ ψ̄`, where `ψ̄ : X'^H / K → X^H / K` is induced by
`ψ`. -/
theorem section_comp_right {X' : Type*} [TopologicalSpace X'] [MulAction G X']
    (eX : {f : C(X, Y) // ∀ (g : G) (x : X), f (g • x) = g • f x} →
      C(orbitRel.Quotient (NormalizerQuotient H) (fixedSubMulAction H X),
        BalancedProduct (NormalizerQuotient H) (fixedSubMulAction H Y) (fixedSubMulAction H X)))
    (heX : ∀ f (x : fixedSubMulAction H X) (y : fixedSubMulAction H Y), (y : Y) = f.1 x →
      eX f (Quotient.mk _ x) = BalancedProduct.mk _ y x)
    (eX' : {f : C(X', Y) // ∀ (g : G) (x : X'), f (g • x) = g • f x} →
      C(orbitRel.Quotient (NormalizerQuotient H) (fixedSubMulAction H X'),
        BalancedProduct (NormalizerQuotient H) (fixedSubMulAction H Y) (fixedSubMulAction H X')))
    (heX' : ∀ f (x : fixedSubMulAction H X') (y : fixedSubMulAction H Y), (y : Y) = f.1 x →
      eX' f (Quotient.mk _ x) = BalancedProduct.mk _ y x)
    (ψ : C(X', X)) (hψ : ∀ (g : G) (x : X'), ψ (g • x) = g • ψ x)
    (f : {f : C(X, Y) // ∀ (g : G) (x : X), f (g • x) = g • f x}) :
    balancedProductMap id (fun _ _ => rfl) (fixedMap H ψ hψ) (fixedMap_smul H ψ hψ) ∘
        eX' ⟨f.1.comp ψ, fun g x => by rw [ContinuousMap.comp_apply, hψ, f.2]; rfl⟩ =
      eX f ∘ orbitRelQuotientMap (fixedMap H ψ hψ) (fixedMap_smul H ψ hψ) := by
  funext q
  induction q using Quotient.inductionOn with | h x =>
  let y : fixedSubMulAction H Y := ⟨f.1 (ψ x), fun h hh => by
    rw [← f.2, ← hψ, x.2 h hh]⟩
  rw [comp_apply, heX' _ x y rfl, comp_apply, orbitRelQuotientMap_mk,
    heX f (fixedMap H ψ hψ x) y rfl]
  rfl

end Naturality

end TopComb
