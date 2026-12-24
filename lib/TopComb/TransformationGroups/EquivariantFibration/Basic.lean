module

public import PaperLib.Topology.BorsukUlam.EquivariantHomotopy
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.Algebra.MulAction
public import Mathlib.GroupTheory.GroupAction.SubMulAction
public import TauCeti.Topology.Homotopy.HurewiczFibration.Basic

/-!
# Equivariant fibrations

A `G`-map `p : E → B` is a **`G`-fibration** if it has the homotopy lifting property for all
`G`-spaces `X`: for `G`-maps `f : X → E` and `φ : X × [0, 1] → B` with `φ(x, 0) = p f(x)` there is
a `G`-map `Φ : X × [0, 1] → E` with `p Φ = φ` and `Φ(x, 0) = f(x)`
(T. tom Dieck, *Transformation Groups*, Section I.7, p. 53). The group `G` acts trivially on
`[0, 1]`. As elsewhere in the library, homotopies are maps on `[0, 1] × X`.

The test spaces of `TopComb.IsEquivariantFibration.{w} p` are the `G`-spaces in the universe `w`.
The choice of `w` matters little: a map which is a `G`-fibration for the test spaces in the
universe of `E × C([0, 1], B)` has an equivariant lifting function
(`TopComb.isEquivariantFibration_iff_exists_liftingFunction`), and a `G`-map with an equivariant
lifting function is a `G`-fibration for the test spaces in every universe
(`TopComb.isEquivariantFibration_of_liftingFunction`).

## Main results

* `TopComb.IsEquivariantFibration.comp`, `prodMap`, `pullbackFst`, `restrictPreimage`,
  `congr`: composites, products, pull-backs, restrictions over `G`-subsets of the base, and
  replacement by an isomorphic map.
* `TopComb.isEquivariantFibration_fst`: projections `B × F → B`.
* `TopComb.IsEquivariantFibration.restrictSubgroup`: a `G`-fibration is an `H`-fibration for every
  subgroup `H`.
* `TopComb.IsEquivariantFibration.isHurewiczFibration_fixedPoints`: the map `p^H : E^H → B^H` of
  fixed point sets of a `G`-fibration is a (Hurewicz) fibration.
-/

@[expose] public section

open Set Topology unitInterval

universe w w' u v u' v'

namespace TopComb

section Definition

variable {G : Type*} [Group G] {E : Type u} {B : Type v} [TopologicalSpace E] [TopologicalSpace B]
  [MulAction G E] [MulAction G B]

/-- The **equivariant homotopy lifting property** of a `G`-map `p : E → B` for a `G`-space `X`: a
`G`-homotopy `φ : [0, 1] × X → B` whose start is `p ∘ f` for a `G`-map `f : X → E` is `p ∘ Φ` for a
`G`-homotopy `Φ : [0, 1] × X → E` with start `f`. -/
def HasEquivariantHomotopyLifting (p : EquivariantMap G E B) (X : Type w) [TopologicalSpace X]
    [MulAction G X] : Prop :=
  ∀ (f : EquivariantMap G X E) (φ : C(I × X, B)),
    (∀ (g : G) t x, φ (t, g • x) = g • φ (t, x)) → (∀ x, φ (0, x) = p (f x)) →
      ∃ Φ : C(I × X, E), (∀ (g : G) t x, Φ (t, g • x) = g • Φ (t, x)) ∧
        (∀ z, p (Φ z) = φ z) ∧ ∀ x, Φ (0, x) = f x

/-- A `G`-map `p : E → B` is a **`G`-fibration**, for test spaces in the universe `w`, if it has
the equivariant homotopy lifting property for all `G`-spaces `X` in `Type w`
(tom Dieck, *Transformation Groups*, p. 53). -/
def IsEquivariantFibration.{w₀, u₀, v₀} {G : Type*} [Group G] [TopologicalSpace G] {E : Type u₀}
    {B : Type v₀} [TopologicalSpace E] [TopologicalSpace B] [MulAction G E] [MulAction G B]
    (p : EquivariantMap G E B) : Prop :=
  ∀ (X : Type w₀) [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X],
    HasEquivariantHomotopyLifting p X

end Definition

/-! ### Lifting functions -/

section LiftingFunction

variable {G : Type*} [Group G] {E : Type u} {B : Type v} [TopologicalSpace E] [TopologicalSpace B]
  [MulAction G E] [MulAction G B]

/-- The mapping path space `{(e, w) | w(0) = p(e)}` of a `G`-map `p : E → B`, as a `G`-invariant
subset of `E × C([0, 1], B)`, where `G` acts on paths pointwise. -/
def mappingPathSub [ContinuousConstSMul G B] (p : EquivariantMap G E B) :
    SubMulAction G (E × C(I, B)) where
  carrier := {z | z.2 0 = p z.1}
  smul_mem' g z hz := by
    change g • z.2 0 = p (g • z.1)
    rw [p.map_smul, show z.2 0 = p z.1 from hz]

/-- A pair `(e, w)` lies in the mapping path space of `p` when `w` starts at `p e`. -/
theorem mem_mappingPathSub [ContinuousConstSMul G B] {p : EquivariantMap G E B}
    {z : E × C(I, B)} : z ∈ mappingPathSub p ↔ z.2 0 = p z.1 :=
  Iff.rfl

variable [TopologicalSpace G]

/-- A `G`-map with an equivariant lifting function, a `G`-map which assigns to a point `e` and a
path `w` starting at `p(e)` a lift of `w` starting at `e`, is a `G`-fibration, for test spaces in
every universe. -/
theorem isEquivariantFibration_of_liftingFunction [ContinuousConstSMul G B]
    [ContinuousConstSMul G E] (p : EquivariantMap G E B)
    (Λ : EquivariantMap G (mappingPathSub p) C(I, E))
    (hΛ : ∀ z, Λ z 0 = z.1.1 ∧ ∀ t, p (Λ z t) = z.1.2 t) : IsEquivariantFibration.{w} p := by
  intro X _ _ _ f φ hφ h0
  -- the point `(f x, φ(-, x))` of the mapping path space
  let c : C(X, mappingPathSub p) :=
    ⟨fun x => ⟨(f x, (φ.comp ⟨Prod.swap, continuous_swap⟩).curry x), h0 x⟩,
      (f.continuous.prodMk (ContinuousMap.continuous _)).subtype_mk _⟩
  have hc (g : G) (x : X) : c (g • x) = g • c x :=
    Subtype.ext (Prod.ext (f.map_smul g x) (ContinuousMap.ext fun t => hφ g t x))
  refine ⟨⟨fun z => Λ (c z.2) z.1, ?_⟩, fun g t x => ?_, fun z => (hΛ _).2 _, fun x => (hΛ _).1⟩
  · exact (Λ.continuous.comp (c.continuous.comp continuous_snd)).eval continuous_fst
  · change Λ (c (g • x)) t = g • Λ (c x) t
    rw [hc, Λ.map_smul]
    rfl

/-- **Equivariant lifting functions.** A `G`-map `p : E → B` of `G`-spaces is a `G`-fibration, for
test spaces in the universe of its mapping path space, exactly when it has an equivariant lifting
function. -/
theorem isEquivariantFibration_iff_exists_liftingFunction [ContinuousSMul G B] [ContinuousSMul G E]
    (p : EquivariantMap G E B) :
    IsEquivariantFibration.{max u v} p ↔ ∃ Λ : EquivariantMap G (mappingPathSub p) C(I, E),
      ∀ z, Λ z 0 = z.1.1 ∧ ∀ t, p (Λ z t) = z.1.2 t := by
  refine ⟨fun h => ?_, fun ⟨Λ, hΛ⟩ => isEquivariantFibration_of_liftingFunction p Λ hΛ⟩
  obtain ⟨Φ, hΦe, hΦp, hΦ0⟩ := h (mappingPathSub p)
    ⟨⟨fun z => z.1.1, by fun_prop⟩, fun _ _ => rfl⟩
    ⟨fun z => z.2.1.2 z.1, by fun_prop⟩ (fun _ _ _ => rfl) (fun z => z.2)
  exact ⟨⟨(Φ.comp ⟨Prod.swap, continuous_swap⟩).curry,
    fun g z => ContinuousMap.ext fun t => hΦe g t z⟩, fun z => ⟨hΦ0 z, fun t => hΦp (t, z)⟩⟩

/-- A `G`-fibration for test spaces in the universe of `E` and `B` is one for test spaces in every
universe. -/
theorem IsEquivariantFibration.up [ContinuousSMul G B] [ContinuousSMul G E]
    {p : EquivariantMap G E B} (hp : IsEquivariantFibration.{max u v} p) :
    IsEquivariantFibration.{w} p := by
  obtain ⟨Λ, hΛ⟩ := (isEquivariantFibration_iff_exists_liftingFunction p).1 hp
  exact isEquivariantFibration_of_liftingFunction p Λ hΛ

/-- A `G`-fibration for test spaces in a universe is one for every smaller universe. -/
theorem IsEquivariantFibration.down {p : EquivariantMap G E B}
    (hp : IsEquivariantFibration.{max w w'} p) : IsEquivariantFibration.{w} p := by
  intro X _ _ _ f φ hφ h0
  have : ContinuousSMul G (ULift.{w'} X) := ⟨continuous_uliftUp.comp
    (continuous_fst.smul (continuous_uliftDown.comp continuous_snd))⟩
  obtain ⟨Φ, hΦe, hΦp, hΦ0⟩ := hp (ULift.{w'} X)
    ⟨⟨fun x => f x.down, f.continuous.comp continuous_uliftDown⟩, fun g x => f.map_smul g x.down⟩
    ⟨fun z => φ (z.1, z.2.down), by fun_prop⟩ (fun g t x => hφ g t x.down) (fun x => h0 x.down)
  exact ⟨⟨fun z => Φ (z.1, ⟨z.2⟩), by fun_prop⟩, fun g t x => hΦe g t ⟨x⟩,
    fun z => hΦp (z.1, ⟨z.2⟩), fun x => hΦ0 ⟨x⟩⟩

end LiftingFunction

/-! ### Closure properties -/

section Closure

variable {G : Type*} [Group G] {E : Type u} {B : Type v} [TopologicalSpace E]
  [TopologicalSpace B] [MulAction G E] [MulAction G B] {E' : Type u'} {B' : Type v'}
  [TopologicalSpace E'] [TopologicalSpace B'] [MulAction G E'] [MulAction G B']

/-- The product of two `G`-maps. -/
def _root_.EquivariantMap.prodMap (p : EquivariantMap G E B) (q : EquivariantMap G E' B') :
    EquivariantMap G (E × E') (B × B') :=
  ⟨p.toContinuousMap.prodMap q.toContinuousMap,
    fun g z => Prod.ext (p.map_smul g z.1) (q.map_smul g z.2)⟩

/-- The value of a product of two `G`-maps. -/
@[simp]
theorem _root_.EquivariantMap.prodMap_apply (p : EquivariantMap G E B) (q : EquivariantMap G E' B')
    (z : E × E') : p.prodMap q z = (p z.1, q z.2) :=
  rfl

/-- The fibre product `B' ×_B E = {(b, e) | h(b) = p(e)}` of two `G`-maps `h : B' → B` and
`p : E → B`, as a `G`-invariant subset of `B' × E`. -/
def equivariantFiberProduct (h : EquivariantMap G B' B) (p : EquivariantMap G E B) :
    SubMulAction G (B' × E) where
  carrier := {z | h z.1 = p z.2}
  smul_mem' g z hz := by
    change h (g • z.1) = p (g • z.2)
    rw [h.map_smul, p.map_smul, show h z.1 = p z.2 from hz]

/-- Membership in the fibre product. -/
theorem mem_equivariantFiberProduct {h : EquivariantMap G B' B} {p : EquivariantMap G E B}
    {z : B' × E} : z ∈ equivariantFiberProduct h p ↔ h z.1 = p z.2 :=
  Iff.rfl

/-- The **pull-back** `B' ×_B E → B'` of a `G`-map `p : E → B` along a `G`-map `h : B' → B`. -/
def equivariantPullbackFst (h : EquivariantMap G B' B) (p : EquivariantMap G E B) :
    EquivariantMap G (equivariantFiberProduct h p) B' :=
  ⟨⟨fun z => z.1.1, by fun_prop⟩, fun _ _ => rfl⟩

/-- The value of the pull-back of `p` at a point `(b, e)`. -/
@[simp]
theorem equivariantPullbackFst_apply (h : EquivariantMap G B' B) (p : EquivariantMap G E B)
    (z : equivariantFiberProduct h p) : equivariantPullbackFst h p z = z.1.1 :=
  rfl

/-- The preimage of a `G`-invariant subset of `B` under a `G`-map `p : E → B`. -/
def equivariantPreimage (p : EquivariantMap G E B) (A : SubMulAction G B) : SubMulAction G E where
  carrier := p ⁻¹' A
  smul_mem' g e he := by
    rw [mem_preimage, p.map_smul]
    exact A.smul_mem g he

/-- Membership in the preimage of a `G`-invariant subset. -/
@[simp]
theorem mem_equivariantPreimage {p : EquivariantMap G E B} {A : SubMulAction G B} {e : E} :
    e ∈ equivariantPreimage p A ↔ p e ∈ A :=
  Iff.rfl

/-- The **restriction** `p⁻¹(A) → A` of a `G`-map `p : E → B` over a `G`-invariant subset `A` of
`B`. -/
def _root_.EquivariantMap.restrictPreimage (p : EquivariantMap G E B) (A : SubMulAction G B) :
    EquivariantMap G (equivariantPreimage p A) A :=
  ⟨⟨fun e => ⟨p e, e.2⟩, (p.continuous.comp continuous_subtype_val).subtype_mk _⟩,
    fun g e => Subtype.ext (p.map_smul g e)⟩

/-- The value of the restriction of `p` over `A`. -/
@[simp]
theorem _root_.EquivariantMap.coe_restrictPreimage (p : EquivariantMap G E B) (A : SubMulAction G B)
    (e : equivariantPreimage p A) : (p.restrictPreimage A e : B) = p e :=
  rfl

variable [TopologicalSpace G]

namespace IsEquivariantFibration

/-- Composites of `G`-fibrations are `G`-fibrations. -/
theorem comp {q : EquivariantMap G B B'} {p : EquivariantMap G E B}
    (hq : IsEquivariantFibration.{w} q) (hp : IsEquivariantFibration.{w} p) :
    IsEquivariantFibration.{w} (q.comp p) := by
  intro X _ _ _ f φ hφ h0
  obtain ⟨Ψ, hΨe, hΨp, hΨ0⟩ := hq X (p.comp f) φ hφ h0
  obtain ⟨Φ, hΦe, hΦp, hΦ0⟩ := hp X f Ψ hΨe hΨ0
  exact ⟨Φ, hΦe, fun z => (congrArg q (hΦp z)).trans (hΨp z), hΦ0⟩

/-- The product of two `G`-fibrations is a `G`-fibration. -/
theorem prodMap {p : EquivariantMap G E B} {q : EquivariantMap G E' B'}
    (hp : IsEquivariantFibration.{w} p) (hq : IsEquivariantFibration.{w} q) :
    IsEquivariantFibration.{w} (p.prodMap q) := by
  intro X _ _ _ f φ hφ h0
  obtain ⟨Φ, hΦe, hΦp, hΦ0⟩ := hp X ⟨⟨fun x => (f x).1, by fun_prop⟩, fun g x => by
    change (f (g • x)).1 = _; rw [f.map_smul]; rfl⟩ ⟨fun z => (φ z).1, by fun_prop⟩
    (fun g t x => congrArg Prod.fst (hφ g t x)) (fun x => congrArg Prod.fst (h0 x))
  obtain ⟨Ψ, hΨe, hΨp, hΨ0⟩ := hq X ⟨⟨fun x => (f x).2, by fun_prop⟩, fun g x => by
    change (f (g • x)).2 = _; rw [f.map_smul]; rfl⟩ ⟨fun z => (φ z).2, by fun_prop⟩
    (fun g t x => congrArg Prod.snd (hφ g t x)) (fun x => congrArg Prod.snd (h0 x))
  exact ⟨Φ.prodMk Ψ, fun g t x => Prod.ext (hΦe g t x) (hΨe g t x),
    fun z => Prod.ext (hΦp z) (hΨp z), fun x => Prod.ext (hΦ0 x) (hΨ0 x)⟩

/-- Pull-backs of `G`-fibrations along `G`-maps are `G`-fibrations. -/
theorem pullbackFst {p : EquivariantMap G E B} (hp : IsEquivariantFibration.{w} p)
    (h : EquivariantMap G B' B) : IsEquivariantFibration.{w} (equivariantPullbackFst h p) := by
  intro X _ _ _ f φ hφ h0
  obtain ⟨Φ, hΦe, hΦp, hΦ0⟩ := hp X ⟨⟨fun x => (f x).1.2, by fun_prop⟩, fun g x => by
    change (f (g • x)).1.2 = _; rw [f.map_smul]; rfl⟩ (h.toContinuousMap.comp φ)
    (fun g t x => (congrArg h (hφ g t x)).trans (h.map_smul g _))
    (fun x => (congrArg h (h0 x)).trans (f x).2)
  refine ⟨⟨fun z => ⟨(φ z, Φ z), (hΦp z).symm⟩, by fun_prop⟩, fun g t x => ?_, fun _ => rfl,
    fun x => ?_⟩
  · exact Subtype.ext (Prod.ext (hφ g t x) (hΦe g t x))
  · exact Subtype.ext (Prod.ext (h0 x) (hΦ0 x))

/-- The restriction of a `G`-fibration over a `G`-invariant subset of its base is a
`G`-fibration. -/
theorem restrictPreimage {p : EquivariantMap G E B} (hp : IsEquivariantFibration.{w} p)
    (A : SubMulAction G B) :
    IsEquivariantFibration.{w} (p.restrictPreimage A) := by
  intro X _ _ _ f φ hφ h0
  obtain ⟨Φ, hΦe, hΦp, hΦ0⟩ := hp X ⟨⟨fun x => (f x : E), by fun_prop⟩, fun g x => by
    change (f (g • x) : E) = _; rw [f.map_smul]; rfl⟩ ⟨fun z => (φ z : B), by fun_prop⟩
    (fun g t x => congrArg Subtype.val (hφ g t x)) (fun x => congrArg Subtype.val (h0 x))
  exact ⟨⟨fun z => ⟨Φ z, by rw [mem_equivariantPreimage, hΦp]; exact (φ z).2⟩, by fun_prop⟩,
    fun g t x => Subtype.ext (hΦe g t x), fun z => Subtype.ext (hΦp z),
    fun x => Subtype.ext (hΦ0 x)⟩

/-- A `G`-map which corresponds to a `G`-fibration under `G`-homeomorphisms of the total spaces and
of the bases is a `G`-fibration. -/
theorem congr {p : EquivariantMap G E B} (hp : IsEquivariantFibration.{w} p)
    {q : EquivariantMap G E' B'} (a : EquivariantHomeomorph G E' E)
    (b : EquivariantHomeomorph G B' B) (hab : ∀ e, p (a e) = b (q e)) :
    IsEquivariantFibration.{w} q := by
  intro X _ _ _ f φ hφ h0
  have ha (g : G) (e : E) : a.toHomeomorph.symm (g • e) = g • a.toHomeomorph.symm e := by
    apply a.toHomeomorph.injective
    rw [Homeomorph.apply_symm_apply]
    exact ((a.map_smul g _).trans (congrArg (g • ·) (a.toHomeomorph.apply_symm_apply e))).symm
  obtain ⟨Φ, hΦe, hΦp, hΦ0⟩ := hp X ⟨⟨fun x => a (f x), by fun_prop⟩, fun g x => by
    change a (f (g • x)) = g • a (f x); rw [f.map_smul, a.map_smul]⟩ ⟨fun z => b (φ z), by fun_prop⟩
    (fun g t x => (congrArg b (hφ g t x)).trans (b.map_smul g _))
    (fun x => (congrArg b (h0 x)).trans (hab (f x)).symm)
  refine ⟨⟨fun z => a.toHomeomorph.symm (Φ z), by fun_prop⟩, fun g t x => ?_, fun z => ?_,
    fun x => ?_⟩
  · exact (congrArg _ (hΦe g t x)).trans (ha g _)
  · apply b.toHomeomorph.injective
    refine (hab _).symm.trans (Eq.trans ?_ (hΦp z))
    exact congrArg p (a.toHomeomorph.apply_symm_apply _)
  · exact (congrArg _ (hΦ0 x)).trans (a.toHomeomorph.symm_apply_apply _)

end IsEquivariantFibration

/-- The projection `B × F → B` is a `G`-fibration for all `G`-spaces `B` and `F`. -/
theorem isEquivariantFibration_fst (G : Type*) [Group G] [TopologicalSpace G] (B : Type v)
    (F : Type u') [TopologicalSpace B] [TopologicalSpace F] [MulAction G B] [MulAction G F] :
    IsEquivariantFibration.{w}
      (⟨⟨Prod.fst, continuous_fst⟩, fun _ _ => rfl⟩ : EquivariantMap G (B × F) B) := by
  intro X _ _ _ f φ hφ h0
  refine ⟨⟨fun z => (φ z, (f z.2).2), by fun_prop⟩, fun g t x => ?_, fun _ => rfl, fun x => ?_⟩
  · exact Prod.ext (hφ g t x) ((congrArg Prod.snd (f.map_smul g x) :))
  · exact Prod.ext (h0 x) rfl

end Closure

/-! ### Subgroups and fixed points -/

section Subgroups

variable {G : Type*} [Group G] [TopologicalSpace G] {E : Type u} {B : Type v} [TopologicalSpace E]
  [TopologicalSpace B] [MulAction G E] [MulAction G B] [ContinuousSMul G E] [ContinuousSMul G B]

/-- A `G`-fibration is an `H`-fibration for every subgroup `H` of `G` (tom Dieck, *Transformation
Groups*, Exercise I.(7.5).4 (ii)). An equivariant lifting function for `G` is one for `H`. -/
theorem IsEquivariantFibration.restrictSubgroup {p : EquivariantMap G E B}
    (hp : IsEquivariantFibration.{max u v} p) (H : Subgroup G) :
    IsEquivariantFibration.{w} (p.restrictSubgroup H) := by
  obtain ⟨Λ, hΛ⟩ := (isEquivariantFibration_iff_exists_liftingFunction p).1 hp
  exact isEquivariantFibration_of_liftingFunction (p.restrictSubgroup H)
    ⟨⟨fun z => Λ ⟨z.1, z.2⟩, Λ.continuous.comp (continuous_subtype_val.subtype_mk _)⟩,
      fun h z => Λ.map_smul (h : G) ⟨z.1, z.2⟩⟩ fun z => hΛ ⟨z.1, z.2⟩

omit [TopologicalSpace G] [ContinuousSMul G E] [ContinuousSMul G B] in
/-- A `G`-map takes points fixed by a subgroup `H` to points fixed by `H`. -/
theorem _root_.EquivariantMap.apply_mem_fixedPoints (p : EquivariantMap G E B) {H : Subgroup G}
    {e : E} (he : e ∈ MulAction.fixedPoints H E) : p e ∈ MulAction.fixedPoints H B := fun h =>
  (p.map_smul (h : G) e).symm.trans (congrArg p (he h))

/-- The map `p^H : E^H → B^H` of the fixed point sets of a subgroup `H` defined by a `G`-fibration
`p : E → B` is a fibration in the ordinary sense (tom Dieck, *Transformation Groups*, Exercise
I.(7.5).4 (i)). -/
theorem IsEquivariantFibration.isHurewiczFibration_fixedPoints {p : EquivariantMap G E B}
    (hp : IsEquivariantFibration.{max u v} p) (H : Subgroup G) :
    TauCeti.IsHurewiczFibration.{w} fun e : MulAction.fixedPoints H E =>
      (⟨p e, p.apply_mem_fixedPoints e.2⟩ : MulAction.fixedPoints H B) := by
  obtain ⟨Λ, hΛ⟩ := (isEquivariantFibration_iff_exists_liftingFunction p).1 hp
  refine TauCeti.isHurewiczFibration_iff.2 ⟨by fun_prop, fun X _ => ?_⟩
  intro f φ h0
  let c : C(X, mappingPathSub p) :=
    ⟨fun x => ⟨((f x : E), ⟨fun t => (φ (t, x) : B), by fun_prop⟩),
      congrArg Subtype.val (h0 x)⟩, by
      refine (Continuous.prodMk (by fun_prop) ?_).subtype_mk _
      apply ContinuousMap.continuous_of_continuous_uncurry
      simp only [ContinuousMap.coe_mk]
      fun_prop⟩
  have hc (h : H) (x : X) : (h : G) • c x = c x :=
    Subtype.ext (Prod.ext ((f x).2 h) (ContinuousMap.ext fun t => (φ (t, x)).2 h))
  have hfix (z : I × X) : Λ (c z.2) z.1 ∈ MulAction.fixedPoints H E := fun h => by
    change (h : G) • Λ (c z.2) z.1 = _
    conv_rhs => rw [← hc h z.2, Λ.map_smul]
    rfl
  refine ⟨⟨fun z => ⟨Λ (c z.2) z.1, hfix z⟩, Continuous.subtype_mk
    ((Λ.continuous.comp (c.continuous.comp continuous_snd)).eval continuous_fst) _⟩, ?_, ?_⟩
  · exact funext fun z => Subtype.ext ((hΛ (c z.2)).2 z.1)
  · exact fun x => Subtype.ext (hΛ (c x)).1

end Subgroups

end TopComb
