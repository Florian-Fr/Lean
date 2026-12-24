module

public import TopComb.TransformationGroups.AssociatedBundle
public import TopComb.TransformationGroups.TwistedProduct
import Mathlib.Tactic.Group

/-!
# Twisted products and maps of associated bundles: exercises of Chapter II

Exercises 8 and 9 of Chapter II of G. E. Bredon, *Introduction to Compact Transformation Groups*
(Academic Press, 1972), p. 113.

* `TopComb.twistedProdHomeomorph`: for a `G`-space `X` and a subgroup `H`, the equivalence of
  `G`-spaces `G ×_H X ≅ (G/H) × X`, `[g, x] ↦ (gH, g x)`, with the diagonal action on
  `(G/H) × X` (Exercise II.9).
* `TopComb.HasEquivariantCharts.productMapEquivMapOver`: for a principal `G`-bundle `p : W → B`
  and `G`-spaces `A`, `A'`, passage to orbit spaces is a one-one correspondence between the
  equivariant maps `ψ : A × W → A' × W` commuting with the projections to `W` and the maps
  `ψ' : A ×_G W → A' ×_G W` over `B` (Exercise II.8, first part).
* `TopComb.MapG`: the space `Map(A, A')` with the compact-open topology and the action
  `(g f)(a) = g f(g⁻¹ a)` (the book's `(g f)(a) = f(a g) g⁻¹` for right actions);
  `TopComb.productMapEquivFamily`: for locally compact `A` the exponential law is a one-one
  correspondence between the maps `ψ` above and the equivariant maps `ψ'' : W → Map(A, A')`
  (Exercise II.8, second part).
-/

@[expose] public section

noncomputable section

open Set Topology Function MulAction TauCeti

namespace TopComb

/-! ### Exercise II.9: `G ×_H X ≅ (G/H) × X` -/

section TwistedProd

variable {G : Type*} [Group G] (H : Subgroup G) (X : Type*) [MulAction G X]

/-- The map `G ×_H X → (G/H) × X`, `[g, x] ↦ (gH, g x)`. -/
def twistedProdFun : TwistedProduct H X → (G ⧸ H) × X :=
  TwistedProduct.lift (fun g x => ((g : G ⧸ H), g • x)) fun g h x => by
    refine Prod.ext (QuotientGroup.eq.2 (by simp)) ?_
    show (g * h) • x = g • (h : G) • x
    rw [mul_smul]

theorem twistedProdFun_mk (g : G) (x : X) :
    twistedProdFun H X (TwistedProduct.mk g x) = ((g : G ⧸ H), g • x) :=
  TwistedProduct.lift_mk _ _ g x

/-- The map `(G/H) × X → G ×_H X`, `(gH, y) ↦ [g, g⁻¹ y]`. -/
def twistedProdInv (z : (G ⧸ H) × X) : TwistedProduct H X :=
  Quotient.liftOn' z.1 (fun g => TwistedProduct.mk g (g⁻¹ • z.2)) fun g g' hgg => by
    have hh : g⁻¹ * g' ∈ H := QuotientGroup.leftRel_apply.1 hgg
    show TwistedProduct.mk g (g⁻¹ • z.2) = TwistedProduct.mk g' (g'⁻¹ • z.2)
    rw [show g' = g * ((⟨g⁻¹ * g', hh⟩ : H) : G) by simp, TwistedProduct.mk_mul_smul]
    congr 1
    show g⁻¹ • z.2 = (g⁻¹ * g') • (g * (g⁻¹ * g'))⁻¹ • z.2
    rw [smul_smul]
    congr 1
    group

variable [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace X] [ContinuousSMul G X]

/-- **The twisted product `G ×_H X` of a `G`-space** (Bredon, *Introduction to Compact
Transformation Groups*, Chapter II, Exercise 9 (p. 113)). For a `G`-space `X` and a subgroup
`H`, `[g, x] ↦ (gH, g x)` is a homeomorphism `G ×_H X ≅ (G/H) × X`, equivariant for the diagonal
action on `(G/H) × X` (`TopComb.twistedProdHomeomorph_smul`). -/
def twistedProdHomeomorph : TwistedProduct H X ≃ₜ (G ⧸ H) × X where
  toFun := twistedProdFun H X
  invFun := twistedProdInv H X
  left_inv := TwistedProduct.ind fun g x => by
    rw [twistedProdFun_mk]
    show TwistedProduct.mk g (g⁻¹ • g • x) = TwistedProduct.mk g x
    rw [inv_smul_smul]
  right_inv z := by
    obtain ⟨q, y⟩ := z
    induction q using QuotientGroup.induction_on with | H g =>
    show twistedProdFun H X (TwistedProduct.mk g (g⁻¹ • y)) = _
    rw [twistedProdFun_mk, smul_inv_smul]
  continuous_toFun := TwistedProduct.continuous_lift
    ((QuotientGroup.continuous_mk.comp continuous_fst).prodMk
      (continuous_fst.smul continuous_snd))
  continuous_invFun := by
    have hq : IsQuotientMap (Prod.map (QuotientGroup.mk : G → G ⧸ H) (id : X → X)) :=
      (QuotientGroup.isOpenQuotientMap_mk.prodMap IsOpenQuotientMap.id).isQuotientMap
    rw [hq.continuous_iff]
    exact TwistedProduct.continuous_mk'.comp
      (continuous_fst.prodMk (continuous_fst.inv.smul continuous_snd))

theorem twistedProdHomeomorph_mk (g : G) (x : X) :
    twistedProdHomeomorph H X (TwistedProduct.mk g x) = ((g : G ⧸ H), g • x) :=
  twistedProdFun_mk H X g x

theorem twistedProdHomeomorph_smul (g : G) (z : TwistedProduct H X) :
    twistedProdHomeomorph H X (g • z) = g • twistedProdHomeomorph H X z := by
  induction z using TwistedProduct.ind with | hp g' x =>
  rw [TwistedProduct.smul_mk, twistedProdHomeomorph_mk, twistedProdHomeomorph_mk, Prod.smul_mk,
    MulAction.Quotient.smul_mk, smul_eq_mul, mul_smul]

end TwistedProd

/-! ### Exercise II.8: equivariant maps over `W` and maps over `B` -/

section MapsOver

variable {G A A' W B : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace A] [MulAction G A] [ContinuousSMul G A]
  [TopologicalSpace A'] [MulAction G A'] [ContinuousSMul G A']
  [TopologicalSpace W] [MulAction G W] [TopologicalSpace B] {p : W → B}

/-- The equivariant maps `ψ : A × W → A' × W` commuting with the projections to `W`, for the
actions `g (a, w) = (g a, g w)`. -/
def ProductMapOver (G A A' W : Type*) [Group G] [TopologicalSpace A] [MulAction G A]
    [TopologicalSpace A'] [MulAction G A'] [TopologicalSpace W] [MulAction G W] : Type _ :=
  {ψ : C(A × W, A' × W) // (∀ (g : G) z, ψ (g • z) = g • ψ z) ∧ ∀ z, (ψ z).2 = z.2}

/-- The maps `A ×_G W → A' ×_G W` over `B`. -/
def BalancedMapOver (G A A' W : Type*) {B : Type*} [Group G] [TopologicalSpace A] [MulAction G A]
    [TopologicalSpace A'] [MulAction G A'] [TopologicalSpace W] [MulAction G W] (p : W → B) :
    Type _ :=
  {φ : C(BalancedProduct G A W, BalancedProduct G A' W) //
    ∀ z, balancedProj G A' p (φ z) = balancedProj G A p z}

omit [TopologicalSpace G] [IsTopologicalGroup G] [ContinuousSMul G A] [TopologicalSpace A]
  [TopologicalSpace W] in
theorem mk_smul_smul (g : G) (a : A) (w : W) :
    BalancedProduct.mk G (g • a) (g • w) = BalancedProduct.mk G a w :=
  Quotient.sound ⟨g, rfl⟩

/-- The map of orbit spaces `A ×_G W → A' ×_G W`, `[a, w] ↦ [ψ(a, w)]`. -/
def balancedMapOfProductMap (ψ : ProductMapOver G A A' W) :
    C(BalancedProduct G A W, BalancedProduct G A' W) :=
  ⟨Quotient.lift (fun z => BalancedProduct.mk G (ψ.1 z).1 (ψ.1 z).2) fun z z' hzz => by
      obtain ⟨g, rfl⟩ := mem_orbit_iff.1 (orbitRel_apply.1 hzz)
      show BalancedProduct.mk G (ψ.1 (g • z')).1 (ψ.1 (g • z')).2 = _
      rw [ψ.2.1]
      exact mk_smul_smul g _ _,
    continuous_quot_lift _ (continuous_quot_mk.comp ψ.1.continuous)⟩

omit [TopologicalSpace G] [IsTopologicalGroup G] [ContinuousSMul G A] [ContinuousSMul G A'] in
theorem balancedMapOfProductMap_mk (ψ : ProductMapOver G A A' W) (a : A) (w : W) :
    balancedMapOfProductMap ψ (BalancedProduct.mk G a w) =
      BalancedProduct.mk G (ψ.1 (a, w)).1 w := by
  show BalancedProduct.mk G (ψ.1 (a, w)).1 (ψ.1 (a, w)).2 = _
  rw [ψ.2.2]

namespace HasEquivariantCharts

variable (h : HasEquivariantCharts G p)
include h

/-- The map of orbit spaces `A ×_G W → A' ×_G W` induced by an equivariant `ψ`. -/
def orbitMapOfProductMap (ψ : ProductMapOver G A A' W) : BalancedMapOver G A A' W p :=
  ⟨balancedMapOfProductMap ψ, fun z => by
    obtain ⟨⟨a, w⟩, rfl⟩ := Quotient.exists_rep z
    change balancedProj G A' p (balancedMapOfProductMap ψ (BalancedProduct.mk G a w)) =
      balancedProj G A p (BalancedProduct.mk G a w)
    rw [balancedMapOfProductMap_mk, h.proj_balancedProj_mk, h.proj_balancedProj_mk]⟩

omit [IsTopologicalGroup G] [ContinuousSMul G A] [ContinuousSMul G A'] in
theorem orbitMapOfProductMap_mk (ψ : ProductMapOver G A A' W) (a : A) (w : W) :
    (h.orbitMapOfProductMap ψ).1 (BalancedProduct.mk G a w) =
      BalancedProduct.mk G (ψ.1 (a, w)).1 w :=
  balancedMapOfProductMap_mk ψ a w

/-- The first coordinate `Φ(a, w)` of the map `A × W → A' × W` of a map `φ` over `B`:
`φ [a, w] = [Φ(a, w), w]`. -/
def productMapCoord (φ : BalancedMapOver G A A' W p) (z : A × W) : A' :=
  (h.pullbackHomeomorph.symm ⟨(z.2, φ.1 (BalancedProduct.mk G z.1 z.2)), by
    rw [φ.2, h.proj_balancedProj_mk]⟩).1

omit [ContinuousSMul G A] in
theorem mk_productMapCoord (φ : BalancedMapOver G A A' W p) (a : A) (w : W) :
    BalancedProduct.mk G (h.productMapCoord φ (a, w)) w = φ.1 (BalancedProduct.mk G a w) :=
  h.mk_pullbackHomeomorph_symm _

omit [ContinuousSMul G A] in
theorem continuous_productMapCoord (φ : BalancedMapOver G A A' W p) :
    Continuous (h.productMapCoord φ) :=
  continuous_fst.comp (h.pullbackHomeomorph.symm.continuous.comp
    ((continuous_snd.prodMk (φ.1.continuous.comp continuous_quot_mk)).subtype_mk _))

/-- The equivariant map `(a, w) ↦ (Φ(a, w), w)` of a map `φ` over `B`. -/
def productMapOfOrbitMap (φ : BalancedMapOver G A A' W p) : ProductMapOver G A A' W :=
  ⟨⟨fun z => (h.productMapCoord φ z, z.2),
      (h.continuous_productMapCoord φ).prodMk continuous_snd⟩, fun g z => by
    refine Prod.ext (h.eq_of_mk_eq (x := g • z.2) ?_) rfl
    change BalancedProduct.mk G (h.productMapCoord φ (g • z.1, g • z.2)) (g • z.2) =
      BalancedProduct.mk G (g • h.productMapCoord φ z) (g • z.2)
    rw [mk_productMapCoord, mk_smul_smul, mk_smul_smul, ← mk_productMapCoord]
    , fun _ => rfl⟩

/-- **Equivariant maps over `W` and maps over `B`** (Bredon, *Introduction to Compact
Transformation Groups*, Chapter II, Exercise 8 (p. 113), first part). For a principal `G`-bundle
`p : W → B` and `G`-spaces `A`, `A'`, passage to orbit spaces is a one-one correspondence between
the equivariant maps `ψ : A × W → A' × W` commuting with the projections onto `W` and the maps
`ψ' : A ×_G W → A' ×_G W` over `B`: `ψ' [a, w] = [ψ(a, w)]`. -/
def productMapEquivMapOver : ProductMapOver G A A' W ≃ BalancedMapOver G A A' W p where
  toFun := h.orbitMapOfProductMap
  invFun := h.productMapOfOrbitMap
  left_inv ψ := by
    refine Subtype.ext (ContinuousMap.ext fun z => Prod.ext ?_ (ψ.2.2 z).symm)
    refine h.eq_of_mk_eq (x := z.2) ?_
    show BalancedProduct.mk G (h.productMapCoord _ (z.1, z.2)) z.2 = _
    rw [mk_productMapCoord, orbitMapOfProductMap_mk]
  right_inv φ := by
    refine Subtype.ext (ContinuousMap.ext fun z => ?_)
    induction z using Quotient.inductionOn with | h z =>
    show (h.orbitMapOfProductMap _).1 (BalancedProduct.mk G z.1 z.2) = _
    rw [orbitMapOfProductMap_mk]
    exact h.mk_productMapCoord φ z.1 z.2

omit [ContinuousSMul G A] in
theorem productMapEquivMapOver_apply (ψ : ProductMapOver G A A' W) (a : A) (w : W) :
    (h.productMapEquivMapOver ψ).1 (BalancedProduct.mk G a w) =
      BalancedProduct.mk G (ψ.1 (a, w)).1 w :=
  h.orbitMapOfProductMap_mk ψ a w

end HasEquivariantCharts

end MapsOver

/-! ### The space `Map(A, A')` with the action of `G` -/

/-- The space `Map(A, A')` of maps `A → A'` with the compact-open topology, as a space with the
action `(g f)(a) = g f(g⁻¹ a)` of `G` (Bredon, *Introduction to Compact Transformation Groups*,
Chapter II, Exercise 8 (p. 113): `(g f)(a) = f(a g) g⁻¹` for right actions on `A` and `A'`). -/
@[ext]
structure MapG (G A A' : Type*) [TopologicalSpace A] [TopologicalSpace A'] where
  /-- The underlying map `A → A'`. -/
  toMap : C(A, A')

namespace MapG

variable {G A A' : Type*} [TopologicalSpace A] [TopologicalSpace A']

instance : TopologicalSpace (MapG G A A') :=
  TopologicalSpace.induced MapG.toMap inferInstance

theorem continuous_toMap : Continuous (MapG.toMap : MapG G A A' → C(A, A')) :=
  continuous_induced_dom

theorem continuous_mk : Continuous (MapG.mk : C(A, A') → MapG G A A') :=
  continuous_induced_rng.2 continuous_id

instance [T2Space A'] : T2Space (MapG G A A') :=
  (IsEmbedding.mk (isInducing_iff _ |>.2 rfl) fun _ _ h => MapG.ext h).t2Space

variable [Group G] [MulAction G A] [MulAction G A'] [ContinuousConstSMul G A]
  [ContinuousConstSMul G A']

instance : SMul G (MapG G A A') where
  smul g f := ⟨⟨fun a => g • f.toMap (g⁻¹ • a),
    (continuous_const_smul _).comp (f.toMap.continuous.comp (continuous_const_smul _))⟩⟩

theorem smul_toMap_apply (g : G) (f : MapG G A A') (a : A) :
    (g • f).toMap a = g • f.toMap (g⁻¹ • a) :=
  rfl

instance : MulAction G (MapG G A A') where
  one_smul f := by
    ext a
    simp [smul_toMap_apply]
  mul_smul g g' f := by
    ext a
    simp [smul_toMap_apply, mul_smul]

instance [TopologicalSpace G] [IsTopologicalGroup G] [ContinuousSMul G A] [ContinuousSMul G A']
    [LocallyCompactSpace A] : ContinuousSMul G (MapG G A A') where
  continuous_smul := by
    let k : C((G × MapG G A A') × A, A') :=
      ⟨fun q => q.1.1 • q.1.2.toMap (q.1.1⁻¹ • q.2),
        (continuous_fst.comp continuous_fst).smul
          ((continuous_toMap.comp (continuous_snd.comp continuous_fst)).eval
            ((continuous_fst.comp continuous_fst).inv.smul continuous_snd))⟩
    exact continuous_mk.comp k.curry.continuous

end MapG

section Exponential

variable {G A A' W : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace A] [MulAction G A] [ContinuousSMul G A]
  [TopologicalSpace A'] [MulAction G A'] [ContinuousSMul G A']
  [TopologicalSpace W] [MulAction G W]

/-- The map `W → Map(A, A')`, `w ↦ (a ↦ first coordinate of ψ(a, w))`. -/
def familyOfProductMap (ψ : ProductMapOver G A A' W) : C(W, MapG G A A') :=
  MapG.continuous_mk.comp (ContinuousMap.curry ⟨fun q : W × A => (ψ.1 (q.2, q.1)).1,
    continuous_fst.comp (ψ.1.continuous.comp continuous_swap)⟩).continuous |> fun hc =>
    ⟨_, hc⟩

omit [TopologicalSpace G] [IsTopologicalGroup G] [ContinuousSMul G A] [ContinuousSMul G A'] in
theorem familyOfProductMap_apply (ψ : ProductMapOver G A A' W) (w : W) (a : A) :
    (familyOfProductMap ψ w).toMap a = (ψ.1 (a, w)).1 :=
  rfl

/-- **The exponential law for equivariant maps over `W`** (Bredon, *Introduction to Compact
Transformation Groups*, Chapter II, Exercise 8 (p. 113), second part). For locally compact `A`,
`ψ ↦ ψ''`, `ψ''(w)(a) = first coordinate of ψ(a, w)`, is a one-one correspondence between the
equivariant maps `ψ : A × W → A' × W` commuting with the projections onto `W` and the
equivariant maps `ψ'' : W → Map(A, A')`. -/
def productMapEquivFamily [LocallyCompactSpace A] :
    ProductMapOver G A A' W ≃ {F : C(W, MapG G A A') // ∀ (g : G) w, F (g • w) = g • F w} where
  toFun ψ := ⟨familyOfProductMap ψ, fun g w => by
    ext a
    rw [MapG.smul_toMap_apply, familyOfProductMap_apply, familyOfProductMap_apply]
    have := congrArg Prod.fst (ψ.2.1 g (g⁻¹ • a, w))
    rw [Prod.smul_mk, smul_inv_smul] at this
    exact this.trans (Prod.smul_fst _ _)⟩
  invFun F := ⟨⟨fun z => ((F.1 z.2).toMap z.1, z.2),
      (MapG.continuous_toMap.comp (F.1.continuous.comp continuous_snd)).eval continuous_fst
        |>.prodMk continuous_snd⟩, fun g z => by
    refine Prod.ext ?_ rfl
    show (F.1 (g • z.2)).toMap (g • z.1) = g • (F.1 z.2).toMap z.1
    rw [F.2, MapG.smul_toMap_apply, inv_smul_smul], fun _ => rfl⟩
  left_inv ψ := Subtype.ext (ContinuousMap.ext fun z => Prod.ext rfl (ψ.2.2 z).symm)
  right_inv F := Subtype.ext (ContinuousMap.ext fun w => rfl)

omit [IsTopologicalGroup G] in
theorem productMapEquivFamily_apply [LocallyCompactSpace A] (ψ : ProductMapOver G A A' W)
    (w : W) (a : A) : ((productMapEquivFamily ψ).1 w).toMap a = (ψ.1 (a, w)).1 :=
  rfl

end Exponential

end TopComb
