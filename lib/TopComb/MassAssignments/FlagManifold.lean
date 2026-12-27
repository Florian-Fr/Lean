module

public import TopComb.StiefelWhitney.UniversalBundle

/-!
# Grassmannians and flag manifolds as spaces of subspaces

Let `V` be a real inner product space of finite dimension.

* `MassAssignments.Plane V l`: the Grassmannian of the `l`-dimensional subspaces of `V`, with the
  topology in which `W` depends continuously on a parameter if and only if the orthogonal projection
  onto `W` does. It is homeomorphic to the space `ProjectionBundle.Grassmannian V l` of the
  orthogonal projections of rank `l` (`Plane.homeomorph`);
* `MassAssignments.FlagManifold V n`: for numbers `n r`, `r : Fin k`, the space of the flags
  `W 0 ≤ W 1 ≤ ⋯ ≤ W (k - 1)` of subspaces of `V` with `dim (W r) = n r`;
* `Plane.Sphere V l`, `FlagManifold.Sphere V n r`: the spaces of the pairs of a plane `W`, or of a
  flag, and a unit vector in `W`, respectively in the member `W r` of the flag;
* `FlagManifold.taut n r`: the vector bundle over the flag manifold with the fibre `W r`.
-/

@[expose] public section

noncomputable section

open Module Topology
open scoped RealInnerProductSpace

namespace TopComb.MassAssignments

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-! ### Planes -/

variable (V) in
/-- **The Grassmannian** of the `l`-dimensional subspaces of `V`. -/
def Plane (l : ℕ) : Type := {W : Submodule ℝ V // finrank ℝ W = l}

namespace Plane

variable {l : ℕ}

instance : CoeOut (Plane V l) (Submodule ℝ V) := ⟨Subtype.val⟩

/-- A subspace of dimension `l` as a point of the Grassmannian. -/
def of (W : Submodule ℝ V) (h : finrank ℝ W = l) : Plane V l := ⟨W, h⟩

omit [FiniteDimensional ℝ V] in
@[simp] theorem coe_of (W : Submodule ℝ V) (h : finrank ℝ W = l) :
    (of W h : Submodule ℝ V) = W := rfl

omit [FiniteDimensional ℝ V] in
theorem finrank_eq (W : Plane V l) : finrank ℝ (W : Submodule ℝ V) = l := W.2

/-- The topology of the Grassmannian is induced by the map from subspaces to orthogonal projections.
-/
instance : TopologicalSpace (Plane V l) :=
  .induced (fun W => (W : Submodule ℝ V).starProjection) inferInstance

theorem isInducing_starProjection :
    IsInducing fun W : Plane V l => (W : Submodule ℝ V).starProjection := ⟨rfl⟩

theorem continuous_starProjection :
    Continuous fun W : Plane V l => (W : Submodule ℝ V).starProjection :=
  isInducing_starProjection.continuous

theorem continuous_iff {A : Type*} [TopologicalSpace A] {f : A → Plane V l} :
    Continuous f ↔ Continuous fun a => (f a : Submodule ℝ V).starProjection :=
  isInducing_starProjection.continuous_iff

variable (V l) in
/-- The tautological bundle over the Grassmannian, with the fibre `W` over the plane `W`. -/
def taut : ProjectionBundle (Plane V l) V where
  pr := ⟨fun W => (W : Submodule ℝ V).starProjection, continuous_starProjection⟩
  idem W v := (W : Submodule ℝ V).starProjection_eq_self_iff.2
    ((W : Submodule ℝ V).starProjection_apply_mem v)
  symm W v w := (W : Submodule ℝ V).starProjection_isSymmetric v w

@[simp] theorem fiber_taut (W : Plane V l) : (taut V l).fiber W = W :=
  Submodule.ext fun _ => ((taut V l).mem_fiber).trans
    (W : Submodule ℝ V).starProjection_eq_self_iff

theorem hasRank_taut : (taut V l).HasRank l := fun W => by rw [fiber_taut, W.finrank_eq]

/-- The fibres of a bundle of rank `l` as a continuous family of planes. -/
def ofBundle {X : Type} [TopologicalSpace X] {E : ProjectionBundle X V} (h : E.HasRank l) :
    C(X, Plane V l) where
  toFun x := ⟨E.fiber x, h x⟩
  continuous_toFun := by
    refine continuous_iff.2 (E.pr.continuous.congr fun x => ContinuousLinearMap.ext fun v => ?_)
    refine ((E.fiber x).eq_starProjection_of_mem_of_inner_eq_zero (E.pr_mem x v) ?_).symm
    intro w hw
    rw [inner_sub_left, E.symm, E.mem_fiber.1 hw, sub_self]

@[simp] theorem coe_ofBundle {X : Type} [TopologicalSpace X] {E : ProjectionBundle X V}
    (h : E.HasRank l) (x : X) : (ofBundle h x : Submodule ℝ V) = E.fiber x := rfl

theorem pullback_ofBundle {X : Type} [TopologicalSpace X] {E : ProjectionBundle X V}
    (h : E.HasRank l) : (taut V l).pullback (ofBundle h) = E :=
  ProjectionBundle.ext_fiber fun x => fiber_taut (ofBundle h x)

/-- The Grassmannian as the space of the orthogonal projections of rank `l`. -/
def homeomorph : Plane V l ≃ₜ ProjectionBundle.Grassmannian V l where
  toFun := (hasRank_taut (V := V)).classify
  invFun := ofBundle ProjectionBundle.hasRank_universal
  left_inv W := Subtype.ext (fiber_taut W)
  right_inv p := by
    refine ProjectionBundle.Grassmannian.ext fun v => ?_
    exact DFunLike.congr_fun (DFunLike.congr_fun (congrArg ProjectionBundle.pr
      (pullback_ofBundle (ProjectionBundle.hasRank_universal (V := V) (r := l)))) p) v
  continuous_toFun := ContinuousMap.continuous _
  continuous_invFun := ContinuousMap.continuous _

variable (V l) in
/-- The space of the pairs of an `l`-dimensional subspace `W` of `V` and a unit vector `v ∈ W`. -/
def Sphere : Type := {p : Plane V l × V // p.2 ∈ (p.1 : Submodule ℝ V) ∧ ‖p.2‖ = 1}

instance : TopologicalSpace (Sphere V l) :=
  inferInstanceAs (TopologicalSpace {_p : Plane V l × V // _})

/-- A point of the unit sphere of a plane. -/
def point (W : Plane V l) (v : Metric.sphere (0 : (W : Submodule ℝ V)) 1) : Sphere V l :=
  ⟨(W, (v : (W : Submodule ℝ V))), (v : (W : Submodule ℝ V)).2, mem_sphere_zero_iff_norm.1 v.2⟩

end Plane

/-! ### Flags -/

variable {k : ℕ}

variable (V) in
/-- **The flag manifold** of the flags `W 0 ≤ W 1 ≤ ⋯ ≤ W (k - 1)` of subspaces of `V` of the
dimensions `n 0, …, n (k - 1)`. -/
def FlagManifold (n : Fin k → ℕ) : Type :=
  {W : ∀ r, Plane V (n r) // ∀ r s, r ≤ s → (W r : Submodule ℝ V) ≤ W s}

namespace FlagManifold

variable {n : Fin k → ℕ}

instance : TopologicalSpace (FlagManifold V n) :=
  inferInstanceAs (TopologicalSpace {_W : ∀ r, Plane V (n r) // _})

/-- The member `W r` of a flag. -/
def space (W : FlagManifold V n) (r : Fin k) : Submodule ℝ V := W.1 r

omit [FiniteDimensional ℝ V] in
theorem finrank_space (W : FlagManifold V n) (r : Fin k) : finrank ℝ (W.space r) = n r := (W.1 r).2

omit [FiniteDimensional ℝ V] in
theorem space_mono (W : FlagManifold V n) : Monotone W.space := fun r s h => W.2 r s h

variable (V n) in
/-- The member `W r` as a point of the Grassmannian. -/
def plane (r : Fin k) : C(FlagManifold V n, Plane V (n r)) :=
  ⟨fun W => W.1 r, (continuous_apply r).comp continuous_subtype_val⟩

variable (V n) in
/-- The vector bundle over the flag manifold with the fibre `W r` over the flag `W`. -/
def taut (r : Fin k) : ProjectionBundle (FlagManifold V n) V :=
  (Plane.taut V (n r)).pullback (plane V n r)

@[simp] theorem fiber_taut (r : Fin k) (W : FlagManifold V n) :
    (taut V n r).fiber W = W.space r := Plane.fiber_taut (W.1 r)

theorem hasRank_taut (r : Fin k) : (taut V n r).HasRank (n r) := Plane.hasRank_taut.pullback _

/-- An increasing sequence of bundles as a continuous family of flags. -/
def ofBundles {X : Type} [TopologicalSpace X] {E : Fin k → ProjectionBundle X V}
    (h : ∀ r, (E r).HasRank (n r)) (hE : ∀ r s, r ≤ s → ∀ x, (E r).fiber x ≤ (E s).fiber x) :
    C(X, FlagManifold V n) where
  toFun x := ⟨fun r => Plane.ofBundle (h r) x, fun r s hrs => hE r s hrs x⟩
  continuous_toFun := (continuous_pi fun r => (Plane.ofBundle (h r)).continuous).subtype_mk _

@[simp] theorem space_ofBundles {X : Type} [TopologicalSpace X] {E : Fin k → ProjectionBundle X V}
    (h : ∀ r, (E r).HasRank (n r)) (hE : ∀ r s, r ≤ s → ∀ x, (E r).fiber x ≤ (E s).fiber x)
    (x : X) (r : Fin k) : (ofBundles h hE x).space r = (E r).fiber x := rfl

theorem pullback_ofBundles {X : Type} [TopologicalSpace X] {E : Fin k → ProjectionBundle X V}
    (h : ∀ r, (E r).HasRank (n r)) (hE : ∀ r s, r ≤ s → ∀ x, (E r).fiber x ≤ (E s).fiber x)
    (r : Fin k) : (taut V n r).pullback (ofBundles h hE) = E r :=
  ProjectionBundle.ext_fiber fun x => fiber_taut r (ofBundles h hE x)

variable (V n) in
/-- The space of the pairs of a flag `W` and a unit vector `v ∈ W r`. -/
def Sphere (r : Fin k) : Type := {p : FlagManifold V n × V // p.2 ∈ p.1.space r ∧ ‖p.2‖ = 1}

instance (r : Fin k) : TopologicalSpace (Sphere V n r) :=
  inferInstanceAs (TopologicalSpace {_p : FlagManifold V n × V // _})

/-- A point of the unit sphere of the member `W r` of a flag. -/
def point (W : FlagManifold V n) (r : Fin k) (v : Metric.sphere (0 : W.space r) 1) :
    Sphere V n r :=
  ⟨(W, (v : W.space r)), (v : W.space r).2, mem_sphere_zero_iff_norm.1 v.2⟩

end FlagManifold

end TopComb.MassAssignments
