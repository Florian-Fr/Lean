/-
This file is modified. Source: qinz1yang/differential-geometry at revision
260d78bde1734eea2c25ed8b015c254d680f481f. The changes are listed in
`Vendor/DifferentialGeometry/MODIFICATIONS.md`: connectivity of a pair in Newman's theorem.
-/
module

public import Mathlib.Topology.Homotopy.Path
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import DifferentialGeometry.Topology.Engulfing.Newman.Data.NewmanGlobalData
public import DifferentialGeometry.Topology.Engulfing.Newman.Induction.NewmanInduction
public import DifferentialGeometry.Topology.Engulfing.Newman.Membrane.NewmanMembrane
public import DifferentialGeometry.Topology.Homotopy.PathConnected

@[expose] public section

namespace DifferentialGeometry.Topology.Engulfing

open Set Metric _root_.Geometry _root_.Topology
open scoped ContinuousMap

variable {M : Type*} [TopologicalSpace M]

/-- The pair `(M, U)` is `p`-connected and `U` is nonempty: every point of `M` can be joined to `U`,
and every map of a disk of dimension `k + 1 ≤ p` with boundary in `U` deforms into `U` relative to
the boundary, in the form of a `DiskMembrane`. -/
structure NewmanConnectivity (M : Type*) [TopologicalSpace M] (U : Set M) (p : ℕ) : Prop where
  nonempty : U.Nonempty
  joined : ∀ x : M, ∃ y ∈ U, Joined x y
  compress : ∀ k : ℕ, k + 1 ≤ p → ∀ f : C(Disk (k + 1), M),
    (∀ x ∈ diskSphere (k + 1), f x ∈ U) → Nonempty (DiskMembrane f U)

/-- The pair is `p`-connected if the homotopy groups of `M` vanish up to degree `p` and those of `U`
up to degree `p - 1`. -/
theorem NewmanConnectivity.of_nullhomotopic {U : Set M} {p : ℕ} (hne : U.Nonempty)
    (ambient : ∀ k : ℕ, k ≤ p →
      ∀ f : C(sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1, M), f.Nullhomotopic)
    (inside : ∀ k : ℕ, k + 1 ≤ p →
      ∀ f : C(sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1, U), f.Nullhomotopic) :
    NewmanConnectivity M U p := by
  have : Nonempty M := hne.to_subtype.map Subtype.val
  have := pathConnectedSpace_of_nullhomotopic_sphere_zero (ambient 0 (Nat.zero_le p))
  obtain ⟨y, hy⟩ := hne
  exact ⟨⟨y, hy⟩, fun x => ⟨y, hy, PathConnectedSpace.joined x y⟩, fun k hk f hf =>
    exists_diskMembrane_of_nullhomotopic f U hf (inside k hk) (ambient (k + 1) hk)⟩

theorem NewmanConnectivity.image {N : Type*} [TopologicalSpace N] {U : Set M} {p : ℕ}
    (h : NewmanConnectivity M U p) (e : M ≃ₜ N) : NewmanConnectivity N (e '' U) p := by
  refine ⟨h.nonempty.image e, fun x => ?_, fun k hk f hf => ?_⟩
  · obtain ⟨y, hy, hxy⟩ := h.joined (e.symm x)
    exact ⟨e y, mem_image_of_mem e hy, by simpa using hxy.map e.continuous⟩
  · obtain ⟨m⟩ := h.compress k hk ((e.symm : C(N, M)).comp f) (fun x hx => by
      obtain ⟨y, hy, hyx⟩ := hf x hx
      change e.symm (f x) ∈ U
      rwa [← hyx, e.symm_apply_apply])
    exact ⟨⟨(e : C(M, N)).comp m.map,
      fun x => (congrArg e (m.base_eq x)).trans (e.apply_symm_apply (f x)),
      fun x => mem_image_of_mem e (m.roof_mem x)⟩⟩

theorem NewmanConnectivity.mono {U : Set M} {p r : ℕ}
    (h : NewmanConnectivity M U p) (hrp : r ≤ p) : NewmanConnectivity M U r :=
  ⟨h.nonempty, h.joined, fun k hk => h.compress k (hk.trans hrp)⟩

section Problem

variable (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [MetricSpace M]

structure NewmanProblem (n p q : ℕ) where
  source : SimplicialComplex ℝ E
  fixed : SimplicialComplex ℝ E
  target : SimplicialComplex ℝ E
  source_finite : source.faces.Finite
  fixed_subcomplex : fixed.faces ⊆ source.faces
  target_subcomplex : target.faces ⊆ source.faces
  source_dimension : ∀ s ∈ source.faces, s.card ≤ p + 2
  target_dimension : ∀ s ∈ target.faces, s.card ≤ p + 1
  map : C(source.space, M)
  fixed_injective : InjOn map (Subtype.val ⁻¹' fixed.space)
  obstacle : Set M
  openSet : Set M
  obstacle_closed : IsClosed obstacle
  open_openSet : IsOpen openSet
  obstacle_subset : obstacle ⊆ openSet
  localData : hasAdaptedPiecewiseLinearCharts source fixed map obstacle n p
  codimension : p + 3 ≤ n
  connectivity : NewmanConnectivity M openSet p
  decomposition : engulfingDecomposition source target map openSet q

variable {E M}

def NewmanProblem.conclusion {n p q : ℕ} (P : NewmanProblem E M n p q) (ε : ℝ) : Prop :=
  newmanConclusion P.source P.fixed P.target P.map P.obstacle P.openSet ε

end Problem

variable (M : Type*) [MetricSpace M]

def relativeNewmanAt (n p q : ℕ) : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
    ∀ P : NewmanProblem E M n p q, ∀ ε : ℝ, 0 < ε → P.conclusion ε

theorem relativeNewmanAt_zero (n p : ℕ) : relativeNewmanAt M n p 0 := by
  intro E _ _ _ P ε hε
  exact newmanConclusion_of_zero_complexity P.source P.fixed P.target P.map
    P.obstacle_subset P.decomposition.to_outsideDimension hε

def singleSimplexNewmanAt (n p q : ℕ) : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
    ∀ P : NewmanProblem E M n p (q + 1), ∀ s : Finset E,
      s ∈ P.target.faces → s.card = q + 1 →
      (∀ t ∈ P.target.faces, t ≠ s →
        ∀ x : P.source.space, x.1 ∈ convexHull ℝ (t : Set E) → P.map x ∈ P.openSet) →
      Disjoint (P.map '' (Subtype.val ⁻¹' convexHull ℝ (s : Set E))) P.obstacle →
      ∀ ε : ℝ, 0 < ε → P.conclusion ε

theorem singleSimplexNewmanAt_of_lt {n p q : ℕ} (hpq : p < q) :
    singleSimplexNewmanAt M n p q := by
  intro E _ _ _ P s hs hcard
  have hdim := P.target_dimension s hs
  omega

end DifferentialGeometry.Topology.Engulfing
