module

public import DifferentialGeometry.Topology.Homology.Spheres.SphereTopology
public import TopComb.Connectivity.Glue
public import TopComb.Connectivity.Skeleton
public import TopComb.CW.MaximalTree
public import TopComb.SimplicialTopology.ConesAndSuspensions
public import TopComb.SimplicialTopology.SphereExtensions

/-!
# Section 9: homotopy and connectivity

A. Björner, *Topological methods*, item 9.10, p. 1846.

A space `T` is `k`-connected, for an integer `k`, if `ConnGE T k` holds. `item_9_10_connected` and
`item_9_10_connected_low` say that this is the printed notion for nonempty spaces and for `k < 0`.
-/

@[expose] public section

open Metric Topology
open scoped ContinuousMap Topology.Homotopy
open TopComb TopComb.SimplicialTopology

namespace TopologicalMethods

/-! ### Homotopy equivalence -/

section Homotopy

variable {T T' : Type*} [TopologicalSpace T] [TopologicalSpace T']

/-- **9.10** (p. 1846), homotopic maps: `f₀ ∼ f₁` if there is a map `F : T₁ × [0, 1] → T₂` with
`F(t, 0) = f₀(t)` and `F(t, 1) = f₁(t)`. -/
theorem item_9_10_homotopic (f₀ f₁ : C(T, T')) : f₀.Homotopic f₁ ↔
    ∃ F : C(T × unitInterval, T'), (∀ t, F (t, 0) = f₀ t) ∧ ∀ t, F (t, 1) = f₁ t := by
  constructor
  · rintro ⟨H⟩
    exact ⟨H.toContinuousMap.comp ⟨Prod.swap, continuous_swap⟩, H.apply_zero, H.apply_one⟩
  · rintro ⟨F, h0, h1⟩
    exact ⟨⟨F.comp ⟨Prod.swap, continuous_swap⟩, h0, h1⟩⟩

/-- **9.10** (p. 1846), homotopy equivalent spaces: there are maps `f₁ : T₁ → T₂` and
`f₂ : T₂ → T₁` such that both compositions are homotopic to the identity. -/
theorem item_9_10_homotopy_equivalent : Nonempty (T ≃ₕ T') ↔
    ∃ (f₁ : C(T, T')) (f₂ : C(T', T)),
      (f₂.comp f₁).Homotopic (.id T) ∧ (f₁.comp f₂).Homotopic (.id T') :=
  ⟨fun ⟨e⟩ => ⟨e.toFun, e.invFun, e.left_inv, e.right_inv⟩, fun ⟨f, g, h, h'⟩ => ⟨⟨f, g, h, h'⟩⟩⟩

/-- **9.10** (p. 1846), contractible spaces: the spaces homotopy equivalent to a point. -/
theorem item_9_10_contractible : ContractibleSpace T ↔ Nonempty (T ≃ₕ Unit) :=
  ⟨fun h => h.hequiv_unit', fun h => ⟨h⟩⟩

end Homotopy

/-! ### Spheres and balls -/

/-- **9.10** (p. 1846), the unit sphere in `ℝ^0` is empty, the unit sphere in `ℝ^1` has two points,
and the unit ball in `ℝ^0` is a point. -/
theorem item_9_10_low_dimensions :
    sphere (0 : EuclideanSpace ℝ (Fin 0)) 1 = ∅ ∧
      (sphere (0 : EuclideanSpace ℝ (Fin 1)) 1).ncard = 2 ∧
        closedBall (0 : EuclideanSpace ℝ (Fin 0)) 1 = {0} := by
  refine ⟨?_, ?_, ?_⟩
  · ext x
    simp [Subsingleton.elim x 0]
  · rw [← Nat.card_coe_set_eq]
    exact (Nat.card_congr DifferentialGeometry.Topology.Homology.Spheres.sphere0Equiv).trans
      (Nat.card_fin 2)
  · ext x
    simp [Subsingleton.elim x 0]

/-- **9.10** (p. 1846): `S^a * S^b` is homeomorphic to `S^(a+b+1)`. -/
theorem item_9_10_join_spheres (a b : ℕ) :
    Nonempty (QuotientJoin (sphere (0 : EuclideanSpace ℝ (Fin (a + 1))) 1)
      (sphere (0 : EuclideanSpace ℝ (Fin (b + 1))) 1) ≃ₜ
        sphere (0 : EuclideanSpace ℝ (Fin (a + b + 1 + 1))) 1) :=
  ⟨QuotientJoin.sphereHomeomorph a b⟩

/-- **9.10** (p. 1846): `B^a * B^b` and `B^a * S^b` are homeomorphic to `B^(a+b+1)`. -/
theorem item_9_10_join_balls (a b : ℕ) :
    Nonempty (QuotientJoin (closedBall (0 : EuclideanSpace ℝ (Fin a)) 1)
      (closedBall (0 : EuclideanSpace ℝ (Fin b)) 1) ≃ₜ
        closedBall (0 : EuclideanSpace ℝ (Fin (a + b + 1))) 1) ∧
    Nonempty (QuotientJoin (closedBall (0 : EuclideanSpace ℝ (Fin a)) 1)
      (sphere (0 : EuclideanSpace ℝ (Fin (b + 1))) 1) ≃ₜ
        closedBall (0 : EuclideanSpace ℝ (Fin (a + b + 1))) 1) :=
  ⟨nonempty_ballJoinBallHomeomorph a b, nonempty_ballJoinSphereHomeomorph a b⟩

/-! ### Connectivity -/

section Connectivity

variable {T T' : Type*} [TopologicalSpace T] [TopologicalSpace T']

/-- **9.10** (p. 1846), `k`-connected spaces: a nonempty space `T` is `k`-connected if and only if
for `0 ≤ i ≤ k` each map `f : S^i → T` extends to a map from the ball `B^(i+1)` to `T`. -/
theorem item_9_10_connected [Nonempty T] (k : ℕ) :
    ConnGE T k ↔ ∀ i ≤ k, ∀ f : C(sphere (0 : EuclideanSpace ℝ (Fin (i + 1))) 1, T),
      ∃ g : C(closedBall (0 : EuclideanSpace ℝ (Fin (i + 1))) 1, T),
        ∀ y : sphere (0 : EuclideanSpace ℝ (Fin (i + 1))) 1,
          g ⟨y, sphere_subset_closedBall y.2⟩ = f y := by
  rw [connGE_iff_forall_extension]
  constructor
  · intro h i hi
    exact h (i + 1) (by push_cast; omega)
  · intro h j hj
    match j with
    | 0 => exact sphereMapsExtend_zero_iff.2 inferInstance
    | i + 1 => exact h i (by push_cast at hj; omega)

/-- **9.10** (p. 1846), the degenerate cases: a space is `(-1)`-connected if and only if it is
nonempty, and every space is `k`-connected for `k ≤ -2`. For `k ≥ -1` a `k`-connected space is
nonempty. -/
theorem item_9_10_connected_low : (ConnGE T (-1) ↔ Nonempty T) ∧ (∀ k ≤ -2, ConnGE T k) ∧
    ∀ k ≥ -1, ConnGE T k → Nonempty T :=
  ⟨connGE_neg_one_iff, fun _ hk => connGE_of_le_neg_two hk, fun _ hk h => h.nonempty hk⟩

/-- **9.10** (p. 1846): a space is `0`-connected if and only if it is arcwise connected. -/
theorem item_9_10_zero_connected : ConnGE T 0 ↔ PathConnectedSpace T :=
  connGE_zero_iff

/-- **9.10** (p. 1846): being `k`-connected is a homotopy invariant. -/
theorem item_9_10_invariance (e : T ≃ₕ T') (k : ℤ) : ConnGE T k ↔ ConnGE T' k :=
  connGE_congr e

/-- **9.10** (p. 1846): the sphere `S^d` is `(d - 1)`-connected and not `d`-connected. -/
theorem item_9_10_sphere (d : ℕ) :
    ConnGE (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) (d - 1) ∧
      ¬ ConnGE (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) d :=
  ⟨connGE_sphere_iff.2 le_rfl, not_connGE_sphere d⟩

/-- **9.10** (p. 1846): the ball `B^d` is contractible. -/
theorem item_9_10_ball (d : ℕ) :
    ContractibleSpace (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) :=
  (convex_closedBall _ _).contractibleSpace ⟨0, by simp⟩

/-- **9.10** (p. 1846): a simplicial complex is contractible if and only if it is `k`-connected for
all `k ≥ 0`. -/
theorem item_9_10_contractible_complex {V : Type*} (K : AbstractSimplicialComplex V) :
    ContractibleSpace K.Realization ↔ ∀ k : ℕ, ConnGE K.Realization k := by
  classical
  let _ : LinearOrder V := linearOrderOfSTO WellOrderingRel
  let _ := K.realizationCWComplex
  rw [contractibleSpace_iff_forall_connGE]
  exact ⟨fun h k => h k, fun h k => (h k.toNat).mono (Int.self_le_toNat k)⟩

/-- **9.10** (p. 1846): a simplicial complex of dimension at most `d` is contractible if and only if
it is `k`-connected for `0 ≤ k ≤ d`. -/
theorem item_9_10_contractible_dim {V : Type} (K : AbstractSimplicialComplex V) (d : ℕ)
    (hK : ∀ σ ∈ K, σ.card ≤ d + 1) :
    ContractibleSpace K.Realization ↔ ∀ k ≤ d, ConnGE K.Realization (k : ℤ) := by
  rw [contractibleSpace_realization_iff_of_dim_le hK]
  exact ⟨fun h k hk => h.mono (by exact_mod_cast hk), fun h => h d le_rfl⟩

/-- **9.10** (p. 1846): a simplicial complex is `k`-connected if and only if its `(k + 1)`-skeleton
is `k`-connected, for `k ≥ -1`. Here `m` is `k + 1`. -/
theorem item_9_10_skeleton {V : Type*} (K : AbstractSimplicialComplex V) (m : ℕ) :
    ConnGE K.Realization (m - 1) ↔ ConnGE (K.skeleton m).Realization (m - 1) := by
  rw [connGE_sub_one_iff, connGE_sub_one_iff]
  exact isConnBelow_realization_iff_skeleton K m

/-! ### Homotopy groups -/

/-- **9.10** (p. 1846), the homotopy group `π_i(T, x)` for `i ≥ 1` is the set of classes of maps
`S^i → T` that send the base point of the sphere to `x`, up to homotopies that fix the base point.
The base point used here is the last standard basis vector. -/
theorem item_9_10_homotopy_group (i : ℕ) (hi : 1 ≤ i) (x : T) :
    ∃ c : {f : C(sphere (0 : EuclideanSpace ℝ (Fin (i + 1))) 1, T) //
        f (TauCeti.sphereNorthPole i) = x} → HomotopyGroup (Fin i) T x,
      Function.Surjective c ∧ ∀ f g, c f = c g ↔
        f.1.HomotopicRel g.1 {TauCeti.sphereNorthPole i} := by
  have : NeZero i := ⟨by omega⟩
  refine ⟨fun f => (HomotopyGroup.sphereEquiv i T x).symm (Quotient.mk _ f),
    (Equiv.surjective _).comp Quotient.mk_surjective, fun f g => ?_⟩
  rw [(Equiv.injective _).eq_iff]
  exact (Quotient.eq (r := TauCeti.pointedHomotopySetoid _ x)).trans
    TauCeti.pointedHomotopySetoid_iff

/-- **9.10** (p. 1846), the set `π_0(T, x)` is the set of path components of `T`. -/
theorem item_9_10_pi_zero (x : T) : Nonempty (HomotopyGroup (Fin 0) T x ≃ ZerothHomotopy T) :=
  ⟨HomotopyGroup.pi0EquivZerothHomotopy⟩

/-- **9.10** (p. 1846): the group `π_i(T, x)` is Abelian for `i ≥ 2`. -/
theorem item_9_10_abelian (i : ℕ) (x : T) (a b : HomotopyGroup (Fin (i + 2)) T x) :
    a * b = b * a :=
  mul_comm a b

/-- **9.10** (p. 1846): a nonempty space `T` is `k`-connected if and only if `π_i(T, x) = 0` for all
`0 ≤ i ≤ k` and all `x ∈ T`. -/
theorem item_9_10_homotopy_groups [Nonempty T] (k : ℕ) :
    ConnGE T k ↔ ∀ i ≤ k, ∀ x : T, Subsingleton (HomotopyGroup (Fin i) T x) := by
  rw [connGE_natCast_iff, TopologicalSpace.isNConnected_iff]
  exact and_iff_right inferInstance

/-- **9.10** (p. 1846): a space is `1`-connected if and only if it is arcwise connected and simply
connected, that is, `π_1(T, x) = 0` for all `x ∈ T`. This is the notion `SimplyConnectedSpace`,
which includes that the space is arcwise connected. -/
theorem item_9_10_one_connected :
    (ConnGE T 1 ↔ PathConnectedSpace T ∧ ∀ x : T, Subsingleton (HomotopyGroup (Fin 1) T x)) ∧
      (ConnGE T 1 ↔ SimplyConnectedSpace T) := by
  constructor
  · constructor
    · intro h
      have := h.nonempty (by omega)
      exact ⟨h.pathConnectedSpace (by omega),
        (item_9_10_homotopy_groups 1).1 (by exact_mod_cast h) 1 le_rfl⟩
    · rintro ⟨h, h1⟩
      have := h.nonempty
      have h0 := (item_9_10_homotopy_groups 0).1 (connGE_zero_iff.2 h)
      refine (item_9_10_homotopy_groups 1).2 fun i hi => ?_
      interval_cases i
      exacts [h0 0 le_rfl, h1]
  · rw [← isConnBelow_two_iff_simplyConnectedSpace, ← connGE_sub_one_iff]
    norm_num

end Connectivity

end TopologicalMethods
