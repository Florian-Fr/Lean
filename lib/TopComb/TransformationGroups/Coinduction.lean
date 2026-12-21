module

public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Constructions
public import PaperLib.Topology.BorsukUlam.EquivariantHomotopy

/-!
# Coinduction and pull-backs of `G`-spaces

Two constructions of T. tom Dieck, *Transformation Groups* (de Gruyter, 1987), Section I.4:

* `Coinduced H X`: the multiplicative induction `m_H^G X = Top_H(G, X)` of an `H`-space `X`, the
  `H`-maps `f : G → X` (`f(h x) = h f(x)`) with the topology of pointwise convergence and the
  action `(g f)(x) = f(x g)` ((4.10)); for an open subgroup `H` the action is continuous
  (`Coinduced.continuousSMul`); `Coinduced.equiv`: `G`-maps `Y → m_H^G X` correspond to `H`-maps
  `Y → X` ((4.11)), by `F ↦ (y ↦ F(y)(e))`;
* `fiberProduct f g`: the pull-back `{(x, y) | f x = g y}` of two `G`-maps to a `G`-space, a
  `G`-subspace of `X × Y`; `pullbackPushforwardHomeomorph`: for a pull-back square of `G`-spaces
  `C = A ×_B D` and a `G`-space `X` over `A`, the pull-back along `p : D → B` of `X` regarded over
  `B` is `X ×_A C` regarded over `D` ((4.5), `p^* f_* = F_* P^*`).
-/

@[expose] public section

noncomputable section

open Set Function Topology

namespace TopComb

/-! ### Multiplicative induction -/

section Coinduction

variable {G : Type*} [Group G] (H : Subgroup G) (X : Type*) [MulAction H X]

/-- The coinduced space `m_H^G X = Top_H(G, X)` (tom Dieck, *Transformation Groups*, (4.10)): the
maps `f : G → X` with `f(h x) = h f(x)` for `h ∈ H`. -/
structure Coinduced where
  /-- The underlying map `G → X`. -/
  toFun : G → X
  map_mul' : ∀ (h : H) (x : G), toFun (h * x) = h • toFun x

namespace Coinduced

variable {H X}

instance : CoeFun (Coinduced H X) fun _ => G → X :=
  ⟨Coinduced.toFun⟩

@[ext]
theorem ext {f f' : Coinduced H X} (h : ∀ x, f x = f' x) : f = f' := by
  cases f
  cases f'
  congr
  exact funext h

theorem map_mul (f : Coinduced H X) (h : H) (x : G) : f (h * x) = h • f x :=
  f.map_mul' h x

/-- The action of `G` on `m_H^G X` by right translation: `(g f)(x) = f(x g)`. -/
instance : MulAction G (Coinduced H X) where
  smul g f := ⟨fun x => f (x * g), fun h x => by
    show f (h * x * g) = h • f (x * g)
    rw [mul_assoc]
    exact f.map_mul h (x * g)⟩
  one_smul f := ext fun x => by
    show f (x * 1) = f x
    rw [mul_one]
  mul_smul g g' f := ext fun x => by
    show f (x * (g * g')) = f (x * g * g')
    rw [mul_assoc]

@[simp]
theorem smul_apply (g : G) (f : Coinduced H X) (x : G) : (g • f) x = f (x * g) :=
  rfl

/-- The topology of pointwise convergence on `m_H^G X`. -/
instance [TopologicalSpace X] : TopologicalSpace (Coinduced H X) :=
  TopologicalSpace.induced Coinduced.toFun Pi.topologicalSpace

variable [TopologicalSpace X]

theorem continuous_apply (x : G) : Continuous fun f : Coinduced H X => f x :=
  (_root_.continuous_apply x).comp continuous_induced_dom

theorem continuous_iff {Y : Type*} [TopologicalSpace Y] {F : Y → Coinduced H X} :
    Continuous F ↔ ∀ x : G, Continuous fun y => F y x :=
  continuous_induced_rng.trans continuous_pi_iff

/-- **`m_H^G X` is a `G`-space** (tom Dieck, *Transformation Groups*, (4.10)): for an open
subgroup `H` of a topological group `G` and an `H`-space `X`, the action of `G` on the
coinduced space is continuous. -/
theorem continuousSMul [TopologicalSpace G] [IsTopologicalGroup G] [ContinuousSMul H X]
    (hH : IsOpen (H : Set G)) : ContinuousSMul G (Coinduced H X) := by
  refine ⟨continuous_iff.2 fun x => continuous_iff_continuousAt.2 fun p => ?_⟩
  obtain ⟨g₀, f₀⟩ := p
  -- near `g₀`, `x g = h(g) (x g₀)` with `h(g) = x g g₀⁻¹ x⁻¹ ∈ H`
  let c : G → G := fun g => x * g * g₀⁻¹ * x⁻¹
  have hc : Continuous c := by fun_prop
  let W : Set (G × Coinduced H X) := (c ⁻¹' (H : Set G)) ×ˢ univ
  have hWo : IsOpen W := (hH.preimage hc).prod isOpen_univ
  have hW : (g₀, f₀) ∈ W := ⟨by simp [c], mem_univ _⟩
  refine ContinuousOn.continuousAt ?_ (hWo.mem_nhds hW)
  rw [continuousOn_iff_continuous_domRestrict]
  have hk : Continuous fun q : W => (⟨c q.1.1, q.2.1⟩ : H) :=
    (hc.comp (continuous_fst.comp continuous_subtype_val)).subtype_mk _
  have hcont : Continuous fun q : W => (⟨c q.1.1, q.2.1⟩ : H) • q.1.2 (x * g₀) :=
    hk.smul ((continuous_apply (x * g₀)).comp (continuous_snd.comp continuous_subtype_val))
  refine hcont.congr fun q => ?_
  show _ = q.1.2 (x * q.1.1)
  rw [← map_mul]
  congr 1
  simp [c, mul_assoc]

/-- The `H`-map `Y → X`, `y ↦ F(y)(e)`, of a `G`-map `F : Y → m_H^G X`. -/
def restrictCoinduced {Y : Type*} [TopologicalSpace Y] [MulAction G Y]
    (F : EquivariantMap G Y (Coinduced H X)) : EquivariantMap H Y X :=
  ⟨⟨fun y => F y 1, (continuous_apply 1).comp F.continuous⟩, fun h y => by
    show F ((h : G) • y) 1 = h • F y 1
    rw [F.map_smul, smul_apply, one_mul, ← mul_one (h : G), map_mul]⟩

/-- The `G`-map `Y → m_H^G X`, `y ↦ (g ↦ f(g y))`, of an `H`-map `f : Y → X`. -/
def extendCoinduced {Y : Type*} [TopologicalSpace Y] [MulAction G Y] [TopologicalSpace G]
    [ContinuousSMul G Y] (f : EquivariantMap H Y X) : EquivariantMap G Y (Coinduced H X) :=
  ⟨⟨fun y => ⟨fun g => f (g • y), fun h g => by
      show f (((h : G) * g) • y) = h • f (g • y)
      rw [mul_smul]
      exact f.map_smul h (g • y)⟩,
    continuous_iff.2 fun g => f.continuous.comp (continuous_const_smul g)⟩,
    fun g y => ext fun x => by
      show f (x • g • y) = f ((x * g) • y)
      rw [mul_smul]⟩

/-- **Coinduction is right adjoint to restriction** (tom Dieck, *Transformation Groups*, (4.11)):
`G`-maps `Y → m_H^G X` correspond to `H`-maps `Y → X`, by `F ↦ (y ↦ F(y)(e))` with inverse
`f ↦ (y ↦ (g ↦ f(g y)))`. -/
def equiv {Y : Type*} [TopologicalSpace Y] [MulAction G Y] [TopologicalSpace G]
    [ContinuousSMul G Y] : EquivariantMap G Y (Coinduced H X) ≃ EquivariantMap H Y X where
  toFun := restrictCoinduced
  invFun := extendCoinduced
  left_inv F := DFunLike.ext _ _ fun y => ext fun x => by
    show F (x • y) 1 = F y x
    rw [F.map_smul, smul_apply, one_mul]
  right_inv f := DFunLike.ext _ _ fun y => by
    show f ((1 : G) • y) = f y
    rw [one_smul]

theorem equiv_apply {Y : Type*} [TopologicalSpace Y] [MulAction G Y] [TopologicalSpace G]
    [ContinuousSMul G Y] (F : EquivariantMap G Y (Coinduced H X)) (y : Y) :
    equiv F y = F y 1 :=
  rfl

theorem equiv_symm_apply {Y : Type*} [TopologicalSpace Y] [MulAction G Y] [TopologicalSpace G]
    [ContinuousSMul G Y] (f : EquivariantMap H Y X) (y : Y) (g : G) :
    equiv.symm f y g = f (g • y) :=
  rfl

end Coinduced

end Coinduction

/-! ### Pull-backs of `G`-spaces -/

section FiberProduct

variable {G : Type*} [Group G] {X Y B : Type*} [MulAction G X] [MulAction G Y] [MulAction G B]

/-- The pull-back `X ×_B Y = {(x, y) | f x = g y}` of `G`-maps `f : X → B` and `g : Y → B`, a
`G`-subspace of `X × Y`. -/
def fiberProduct (f : X → B) (g : Y → B) (hf : ∀ (a : G) (x : X), f (a • x) = a • f x)
    (hg : ∀ (a : G) (y : Y), g (a • y) = a • g y) : SubMulAction G (X × Y) where
  carrier := {p | f p.1 = g p.2}
  smul_mem' a p hp := by
    change f (a • p.1) = g (a • p.2)
    rw [hf, hg]
    exact congrArg (a • ·) hp

theorem mem_fiberProduct {f : X → B} {g : Y → B} {hf : ∀ (a : G) (x : X), f (a • x) = a • f x}
    {hg : ∀ (a : G) (y : Y), g (a • y) = a • g y} {p : X × Y} :
    p ∈ fiberProduct f g hf hg ↔ f p.1 = g p.2 :=
  Iff.rfl

variable {A D : Type*} [MulAction G A] [MulAction G D] {f : A → B} {p : D → B}
  (hf : ∀ (a : G) (x : A), f (a • x) = a • f x)
  (hp : ∀ (a : G) (y : D), p (a • y) = a • p y) {q : X → A}
  (hq : ∀ (a : G) (x : X), q (a • x) = a • q x)

/-- The projection `P : A ×_B D → A`. -/
def fiberProductFst : fiberProduct f p hf hp → A := fun c => c.1.1

/-- The projection `F : A ×_B D → D`. -/
def fiberProductSnd : fiberProduct f p hf hp → D := fun c => c.1.2

theorem fiberProductFst_smul (a : G) (c : fiberProduct f p hf hp) :
    fiberProductFst hf hp (a • c) = a • fiberProductFst hf hp c :=
  rfl

include hf hq in
theorem comp_smul_of_smul (a : G) (x : X) : (f ∘ q) (a • x) = a • (f ∘ q) x := by
  simp [hq, hf]

variable [TopologicalSpace X] [TopologicalSpace A] [TopologicalSpace D]

/-- **Pull-back and push-forward commute** (tom Dieck, *Transformation Groups*, (4.5),
`p^* f_* = F_* P^*`): for the pull-back square `C = A ×_B D` of `f : A → B` and `p : D → B` and a
`G`-space `X` over `A` (`q : X → A`), the pull-back `X ×_B D` of `X → A → B` along `p` and the
pull-back `X ×_A C` of `X` along `P : C → A` are `G`-homeomorphic over `D`, by
`(x, d) ↦ (x, (q x, d))`. -/
def pullbackPushforwardHomeomorph (hqc : Continuous q) :
    fiberProduct (f ∘ q) p (comp_smul_of_smul hf hq) hp ≃ₜ
      fiberProduct q (fiberProductFst hf hp) hq (fiberProductFst_smul hf hp) where
  toFun z := ⟨(z.1.1, ⟨(q z.1.1, z.1.2), z.2⟩), rfl⟩
  invFun w := ⟨(w.1.1, w.1.2.1.2), show f (q w.1.1) = p w.1.2.1.2 from
    (congrArg f (show q w.1.1 = w.1.2.1.1 from w.2)).trans w.1.2.2⟩
  left_inv z := rfl
  right_inv w := Subtype.ext (Prod.ext rfl (Subtype.ext (Prod.ext w.2 rfl)))
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_fst.comp continuous_subtype_val |>.prodMk ?_) _
    exact Continuous.subtype_mk ((hqc.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_snd.comp continuous_subtype_val)) _
  continuous_invFun := Continuous.subtype_mk ((continuous_fst.comp continuous_subtype_val).prodMk
    (continuous_snd.comp (continuous_subtype_val.comp
      (continuous_snd.comp continuous_subtype_val)))) _

theorem pullbackPushforwardHomeomorph_smul (hqc : Continuous q) (a : G)
    (z : fiberProduct (f ∘ q) p (comp_smul_of_smul hf hq) hp) :
    pullbackPushforwardHomeomorph hf hp hq hqc (a • z) =
      a • pullbackPushforwardHomeomorph hf hp hq hqc z :=
  Subtype.ext (Prod.ext rfl (Subtype.ext (Prod.ext (hq a z.1.1) rfl)))

theorem pullbackPushforwardHomeomorph_snd (hqc : Continuous q)
    (z : fiberProduct (f ∘ q) p (comp_smul_of_smul hf hq) hp) :
    fiberProductSnd hf hp (pullbackPushforwardHomeomorph hf hp hq hqc z).1.2 = z.1.2 :=
  rfl

end FiberProduct

end TopComb
