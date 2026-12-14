module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.Topology.UnitInterval

@[expose] public section

/-!
# Unit spheres, fibrations, linking

A unit `n`-sphere in `ℝ^d` is given by its center `c` and the `(n + 1)`-dimensional linear
subspace `W` parallel to its affine plane `P = c + W`; its points are the `x ∈ c + W` with
`‖x − c‖ = 1`.

* `UnitSphere.carrier`: the points of the sphere; `UnitSphere.affinePlane`: its plane `P`.
* `IsFibration E n F`: the unit `n`-spheres `F p`, `p ∈ E`, partition `E` (each `p` lies on
  `F p`, `F p ⊆ E`, and `F q = F p` for `q ∈ F p`), and the sphere through `p` depends
  continuously on `p`: its center and the orthogonal projection onto its subspace are continuous
  on `E`.
* `UnitSphere.IsParam S e`: `e` is a linear isometry `ℝ^{n+1} → ℝ^d` onto the subspace of `S`, so
  that `x ↦ c + e x` parametrizes `S` by the unit sphere of `ℝ^{n+1}`.
* `NullhomotopicIn f A`: the map `f : X → ℝ^d` is null-homotopic in `ℝ^d ∖ A`.
* `Linked S₁ S₂`: the spheres are disjoint and some parametrization of `S₁` by the unit sphere of
  `ℝ^{n+1}` is not null-homotopic in `ℝ^d ∖ S₂`.
* `IsInterlaced S₁ S₂`: `S₂` meets the plane `P₁` of `S₁` exactly once inside `S₁`
  (`‖x − c₁‖ < 1`) and exactly once outside `S₁` (`‖x − c₁‖ > 1`).
-/

noncomputable section

open Set

namespace UnitSphereFib

/-- Euclidean space `ℝ^d`. -/
abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable {d n : ℕ}

/-- A unit `n`-sphere in `ℝ^d`: a center and an `(n + 1)`-dimensional linear subspace. -/
structure UnitSphere (d n : ℕ) where
  /-- The center of the sphere. -/
  center : Euc d
  /-- The linear subspace parallel to the plane of the sphere. -/
  plane : Submodule ℝ (Euc d)
  finrank_plane : Module.finrank ℝ plane = n + 1

namespace UnitSphere

/-- The points of the unit sphere `S`: the `x` with `x − c ∈ W` and `‖x − c‖ = 1`. -/
def carrier (S : UnitSphere d n) : Set (Euc d) :=
  {x | x - S.center ∈ S.plane ∧ ‖x - S.center‖ = 1}

/-- The affine `(n + 1)`-plane `c + W` containing the sphere `S`. -/
def affinePlane (S : UnitSphere d n) : Set (Euc d) :=
  {x | x - S.center ∈ S.plane}

theorem mem_carrier {S : UnitSphere d n} {x : Euc d} :
    x ∈ S.carrier ↔ x - S.center ∈ S.plane ∧ ‖x - S.center‖ = 1 := Iff.rfl

theorem mem_affinePlane {S : UnitSphere d n} {x : Euc d} :
    x ∈ S.affinePlane ↔ x - S.center ∈ S.plane := Iff.rfl

theorem carrier_subset_affinePlane (S : UnitSphere d n) : S.carrier ⊆ S.affinePlane :=
  fun _ hx => hx.1

/-- `e : ℝ^{n+1} → ℝ^d` is a linear isometry onto the subspace of `S`, so that `x ↦ c + e x`,
`‖x‖ = 1`, parametrizes `S`. -/
def IsParam (S : UnitSphere d n) (e : Euc (n + 1) →ₗᵢ[ℝ] Euc d) : Prop :=
  LinearMap.range e.toLinearMap = S.plane

/-- The parametrization `x ↦ c + e x` of the sphere `S` by the unit sphere of `ℝ^{n+1}`. -/
def param (S : UnitSphere d n) (e : Euc (n + 1) →ₗᵢ[ℝ] Euc d) :
    C(Metric.sphere (0 : Euc (n + 1)) 1, Euc d) where
  toFun x := S.center + e x
  continuous_toFun := continuous_const.add (e.continuous.comp continuous_subtype_val)

theorem param_apply (S : UnitSphere d n) (e : Euc (n + 1) →ₗᵢ[ℝ] Euc d)
    (x : Metric.sphere (0 : Euc (n + 1)) 1) : S.param e x = S.center + e x := rfl

end UnitSphere

/-- A **unit `n`-sphere fibration** of `E ⊆ ℝ^d`: `F p` is the unit `n`-sphere through `p`; the
spheres partition `E`; and the sphere through `p` depends continuously on `p`, that is, its
center and the orthogonal projection onto its subspace are continuous on `E`. -/
structure IsFibration (E : Set (Euc d)) (n : ℕ) (F : Euc d → UnitSphere d n) : Prop where
  mem : ∀ p ∈ E, p ∈ (F p).carrier
  subset : ∀ p ∈ E, (F p).carrier ⊆ E
  eq_of_mem : ∀ p ∈ E, ∀ q ∈ (F p).carrier, F q = F p
  continuousOn_center : ContinuousOn (fun p => (F p).center) E
  continuousOn_proj :
    ContinuousOn (fun p => ((F p).plane.starProjection : Euc d →L[ℝ] Euc d)) E

/-- The map `f : X → ℝ^d` is **null-homotopic in `ℝ^d ∖ A`**: there is a homotopy from `f` to a
constant map that avoids `A`. -/
def NullhomotopicIn {X : Type*} [TopologicalSpace X] (f : C(X, Euc d)) (A : Set (Euc d)) :
    Prop :=
  ∃ H : C(unitInterval × X, Euc d), (∀ x, H (0, x) = f x) ∧ (∃ c, ∀ x, H (1, x) = c) ∧
    ∀ t x, H (t, x) ∉ A

/-- The unit spheres `S₁`, `S₂` are **linked**: they are disjoint, and some parametrization of
`S₁` by the unit sphere of `ℝ^{n+1}` is not null-homotopic in `ℝ^d ∖ S₂`. -/
def Linked (S₁ S₂ : UnitSphere d n) : Prop :=
  Disjoint S₁.carrier S₂.carrier ∧
    ∃ e, S₁.IsParam e ∧ ¬ NullhomotopicIn (S₁.param e) S₂.carrier

/-- `S₂` meets the plane of `S₁` exactly once inside `S₁` and exactly once outside `S₁`. -/
def IsInterlaced (S₁ S₂ : UnitSphere d n) : Prop :=
  (∃! x, x ∈ S₂.carrier ∧ x ∈ S₁.affinePlane ∧ ‖x - S₁.center‖ < 1) ∧
    ∃! x, x ∈ S₂.carrier ∧ x ∈ S₁.affinePlane ∧ 1 < ‖x - S₁.center‖

namespace IsFibration

variable {E : Set (Euc d)} {F : Euc d → UnitSphere d n}

/-- Two fibers that meet are equal. -/
theorem eq_of_mem_of_mem (hF : IsFibration E n F) {p q x : Euc d} (hp : p ∈ E) (hq : q ∈ E)
    (hxp : x ∈ (F p).carrier) (hxq : x ∈ (F q).carrier) : F p = F q :=
  (hF.eq_of_mem p hp x hxp).symm.trans (hF.eq_of_mem q hq x hxq)

end IsFibration

end UnitSphereFib
