module

public import TopComb.CW.SphereWedge
public import TopComb.Index.Conn
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Basic
import PaperLib.AlgebraicTopology.Duality.HurewiczWhitehead
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.CWComplex.Basic
import TauCeti.Topology.Homotopy.Extension.Ball
import TopComb.CellAction.GIndex
import TopComb.Homotopy.Sphere

/-!
# Connectivity through extensions of maps of spheres

`TopComb.ConnGE X k` says that the homotopy groups of `X` vanish up to degree `k`, with the
conventions for `k ≤ 0`.

* `connGE_iff_forall_extension`: `X` is `k`-connected if and only if every map from the boundary
  sphere of the unit ball of dimension `j ≤ k + 1` to `X` extends to the ball. For `j = 0` the
  sphere is empty and the ball is a point, and the condition says that `X` is nonempty.
* `connGE_sphere_iff`: the sphere `S^d` is `k`-connected if and only if `k ≤ d - 1`.
* `contractibleSpace_realization_iff_of_dim_le`: a simplicial complex of dimension at most `d` is
  contractible if and only if it is `d`-connected.
* `connGE_iff_homotopyEquiv_sphereWedge`: a simplicial complex of dimension at most `d` is
  `(d - 1)`-connected if and only if it is homotopy equivalent to a wedge of spheres of
  dimension `d`.

## References

* A. Björner, *Topological methods*, Handbook of Combinatorics, 1995, (9.10) and (9.19).
-/

@[expose] public section

open Metric Set TopologicalSpace
open scoped ContinuousMap Topology.Homotopy

namespace TopComb.SimplicialTopology

variable {X : Type*} [TopologicalSpace X]

/-! ### Extensions of maps of spheres -/

/-- Every continuous map from the boundary sphere of the unit ball of dimension `j` to `X` extends
to a continuous map on the ball. -/
def SphereMapsExtend (X : Type*) [TopologicalSpace X] (j : ℕ) : Prop :=
  ∀ f : C(sphere (0 : EuclideanSpace ℝ (Fin j)) 1, X),
    ∃ g : C(closedBall (0 : EuclideanSpace ℝ (Fin j)) 1, X),
      ∀ y : sphere (0 : EuclideanSpace ℝ (Fin j)) 1, g ⟨y, sphere_subset_closedBall y.2⟩ = f y

theorem sphereMapsExtend_iff {j : ℕ} : SphereMapsExtend X j ↔
    ∀ f : C(sphere (0 : EuclideanSpace ℝ (Fin j)) 1, X), f.Nullhomotopic :=
  forall_congr' fun f => (ContinuousMap.nullhomotopic_iff_exists_extension_closedBall f).symm

theorem sphereMapsExtend_zero_iff : SphereMapsExtend X 0 ↔ Nonempty X := by
  have he : IsEmpty (sphere (0 : EuclideanSpace ℝ (Fin 0)) 1) :=
    ⟨fun y => by simpa [Subsingleton.elim y.1 0] using y.2⟩
  constructor
  · intro h
    obtain ⟨g, -⟩ := h ⟨fun y => he.elim y, continuous_of_const fun y => he.elim y⟩
    exact ⟨g ⟨0, by simp⟩⟩
  · rintro ⟨x⟩ f
    exact ⟨ContinuousMap.const _ x, fun y => he.elim y⟩

private theorem eq_or_eq_neg (y : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) :
    y.1 0 = 1 ∨ y.1 0 = -1 := by
  have h := y.2
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one] at h
  simpa using h

theorem sphereMapsExtend_one_iff [Nonempty X] : SphereMapsExtend X 1 ↔ PathConnectedSpace X := by
  constructor
  · intro h
    refine ⟨‹_›, fun a b => ?_⟩
    let e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    have he : ‖e‖ = 1 := by simp [e]
    let f : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 → X := fun y => if 0 < y.1 0 then a else b
    have hf : Continuous f := by
      have hc : Continuous fun y : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 => y.1 0 := by fun_prop
      refine Continuous.if (fun y hy => ?_) continuous_const continuous_const
      have := frontier_lt_subset_eq continuous_const hc hy
      rcases eq_or_eq_neg y with h | h <;> simp [h] at this
    obtain ⟨g, hg⟩ := h ⟨f, hf⟩
    have hball : PathConnectedSpace (closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) :=
      isPathConnected_iff_pathConnectedSpace.1
        ((convex_closedBall _ _).isPathConnected ⟨0, by simp⟩)
    have h1 := hg ⟨e, by simp [he]⟩
    have h2 := hg ⟨-e, by simp [he]⟩
    have h1' : f ⟨e, by simp [he]⟩ = a := by simp [f, e]
    have h2' : f ⟨-e, by simp [he]⟩ = b := by simp [f, e]
    have hj := (hball.joined ⟨e, by simp [he]⟩ ⟨-e, by simp [he]⟩).map g.continuous
    have e1 := h1.trans h1'
    have e2 := h2.trans h2'
    rwa [e1, e2] at hj
  · intro h
    refine sphereMapsExtend_iff.2 fun f => ?_
    have hconn : ConnectedCover.ConnectedBelow X 1 := ⟨h, fun n h0 h1 => by omega⟩
    exact ConnectedCover.null hconn (Nat.lt_succ_self 0) f

theorem sphereMapsExtend_iff_subsingleton {n : ℕ} [NeZero n] : SphereMapsExtend X (n + 1) ↔
    ∀ x, Subsingleton (HomotopyGroup (Fin n) X x) := by
  rw [sphereMapsExtend_iff]
  constructor
  · intro h x
    have key : ∀ a : HomotopyGroup (Fin n) X x, a = 1 := by
      intro a
      induction a using Quotient.inductionOn with | h p => ?_
      exact (HomotopyGroup.mk_eq_one_iff_nullhomotopic_toSphere p).2 (h _)
    exact ⟨fun a b => (key a).trans (key b).symm⟩
  · intro h f
    exact nullhomotopic_of_subsingleton_homotopyGroup (by simp) f h

/-- **Connectivity through extensions.** A space `X` is `k`-connected if and only if for every
`j ≤ k + 1` every continuous map from the boundary sphere of the unit ball of dimension `j` to `X`
extends to the ball. -/
theorem connGE_iff_forall_extension {k : ℤ} :
    ConnGE X k ↔ ∀ j : ℕ, (j : ℤ) ≤ k + 1 → SphereMapsExtend X j := by
  constructor
  · intro h j hj
    match j with
    | 0 => exact sphereMapsExtend_zero_iff.2 (h.nonempty (by omega))
    | 1 =>
      have := h.nonempty (by omega)
      exact sphereMapsExtend_one_iff.2 (h.pathConnectedSpace (by omega))
    | n + 2 =>
      exact sphereMapsExtend_iff_subsingleton.2 fun x => (h (n + 2) hj).2 x (n + 1) (by omega)
  · intro h m hm
    match m with
    | 0 => exact (isConnBelow_zero X).2 (sphereMapsExtend_zero_iff.1 (h 0 hm))
    | m + 1 =>
      have hne : Nonempty X := sphereMapsExtend_zero_iff.1 (h 0 (by omega))
      have hpc : PathConnectedSpace X := sphereMapsExtend_one_iff.1 (h 1 (by omega))
      refine ⟨hne, fun x n hn => ?_⟩
      rcases n with _ | n
      · exact ((isConnBelow_one_iff X).2 ⟨hne, hpc⟩).2 x 0 (by omega)
      · exact sphereMapsExtend_iff_subsingleton.1 (h (n + 2) (by omega)) x

/-- A retract of a `k`-connected space is `k`-connected. -/
theorem connGE_of_retract {Y : Type*} [TopologicalSpace Y] (i : C(Y, X)) (r : C(X, Y))
    (h : ∀ y, r (i y) = y) {k : ℤ} (hX : ConnGE X k) : ConnGE Y k := by
  refine connGE_iff_forall_extension.2 fun j hj f => ?_
  obtain ⟨g, hg⟩ := connGE_iff_forall_extension.1 hX j hj (i.comp f)
  exact ⟨r.comp g, fun y => by
    rw [ContinuousMap.comp_apply, hg, ContinuousMap.comp_apply, h]⟩

/-! ### Spheres -/

theorem not_connGE_sphere (d : ℕ) : ¬ ConnGE (Examples.Sphere d) d := by
  rw [connGE_natCast_iff]
  match d with
  | 0 => exact not_isNConnected_zero_sphere_zero
  | n + 1 => exact not_isNConnected_succ_sphere n

/-- **The connectivity of spheres.** The sphere `S^d` is `k`-connected if and only if
`k ≤ d - 1`. -/
theorem connGE_sphere_iff {d : ℕ} {k : ℤ} : ConnGE (Examples.Sphere d) k ↔ k ≤ d - 1 := by
  constructor
  · intro h
    by_contra hk
    exact not_connGE_sphere d (h.mono (by omega))
  · intro h
    exact (connGE_sub_one_iff.2 (Examples.isConnBelow_sphere d)).mono h

/-! ### Wedges of spheres and complexes of bounded dimension -/

/-- A wedge of spheres of dimension `d` is `(d - 1)`-connected. -/
theorem connGE_sphereWedge (J : Type) (d : ℕ) :
    ConnGE (TopCat.sphereWedge.{0} fun _ : J => d) ((d : ℤ) - 1) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact connGE_neg_one_iff.2 ⟨TauCeti.WedgeSum.base _⟩
  · have h := connGE_natCast_iff.2 (TopCat.isNConnected_sphereWedge_const J hd)
    exact h.mono (by omega)

/-- A nonempty wedge of spheres of dimension `d` is not `d`-connected. -/
theorem not_connGE_sphereWedge (J : Type) [Nonempty J] (d : ℕ) :
    ¬ ConnGE (TopCat.sphereWedge.{0} fun _ : J => d) d := by
  classical
  intro h
  obtain ⟨j⟩ := ‹Nonempty J›
  let b := TopCat.sphereBasepoint.{0} d
  have h1 : ConnGE (TopCat.sphere.{0} d) d :=
    connGE_of_retract (TauCeti.WedgeSum.incl (fun _ : J => b) j)
      (TauCeti.WedgeSum.lift (x := fun _ : J => b)
        (fun i => if i = j then ContinuousMap.id _ else ContinuousMap.const _ b) b
        fun i => by split_ifs <;> rfl)
      (fun y => by rw [TauCeti.WedgeSum.lift_incl, ite_eq_left rfl]; rfl) h
  exact not_connGE_sphere d (h1.of_homeomorph Homeomorph.ulift.symm)

section Complex

variable {ι : Type} {K : AbstractSimplicialComplex ι} {d : ℕ}

/-- **Highly connected complexes are wedges of spheres.** A simplicial complex `K` of dimension at
most `d` is `(d - 1)`-connected if and only if it is homotopy equivalent to a wedge of spheres of
dimension `d`. -/
theorem connGE_iff_homotopyEquiv_sphereWedge (hK : ∀ σ ∈ K, σ.card ≤ d + 1) :
    ConnGE K.Realization ((d : ℤ) - 1) ↔
      ∃ J : Type, Nonempty (K.Realization ≃ₕ TopCat.sphereWedge.{0} fun _ : J => d) := by
  constructor
  · intro h
    let _ : LinearOrder ι := IsWellOrder.linearOrder WellOrderingRel
    let _ := K.realizationCWComplex
    refine exists_homotopyEquiv_sphereWedge_univ (fun m hm => ⟨fun c => ?_⟩) h
    have := hK _ (K.realizationCellEquiv m c).1.2
    rw [(K.realizationCellEquiv m c).2] at this
    omega
  · rintro ⟨J, ⟨e⟩⟩
    exact (connGE_sphereWedge J d).of_homotopyEquiv e

/-- **Contractibility in terms of connectivity.** A simplicial complex of dimension at most `d` is
contractible if and only if it is `d`-connected. -/
theorem contractibleSpace_realization_iff_of_dim_le (hK : ∀ σ ∈ K, σ.card ≤ d + 1) :
    ContractibleSpace K.Realization ↔ ConnGE K.Realization d := by
  refine ⟨fun _ => connGE_of_contractibleSpace _, fun h => ?_⟩
  obtain ⟨J, ⟨e⟩⟩ := (connGE_iff_homotopyEquiv_sphereWedge hK).1 (h.mono (by omega))
  have hJ : IsEmpty J := by
    by_contra hJ
    rw [not_isEmpty_iff] at hJ
    exact not_connGE_sphereWedge J d (h.of_homotopyEquiv e.symm)
  have := TopCat.contractibleSpace_sphereWedge_of_isEmpty (fun _ : J => d)
  exact e.contractibleSpace

end Complex

end TopComb.SimplicialTopology
