module

public import TopComb.TransformationGroups.EquivariantJoinMapsBasic
public import TopComb.LensSpace.JoinDegree
public import TauCeti.AlgebraicTopology.Sphere.PointedMap
public import TauCeti.AlgebraicTopology.Sphere.HomotopyGroup

@[expose] public section

/-!
# Joining two fixed points of a circle action

Let the circle group act on a space `M` with fixed points `x` and `y` which are joined by a path.

* `TopComb.JoinedOverDisk.joinedOverSphere`: if `x` and `y` are joined over the disk `D(n)`, then
  they are joined over the sphere `S(n + 1)`: an equivariant map on `S(n) × I` which extends to
  `D(n) × I` extends equivariantly to `S(n + 1) × I`, by `(v, c) ↦ c Φ(c⁻¹ v)`
  (G. E. Bredon, *Introduction to Compact Transformation Groups*, p. 364).
* `TopComb.joinedOverSphere_of_subsingleton`: `x` and `y` are joined over `S(n)`, `n ≥ 1`, if
  `π_{2j}(M) = 0` for `1 ≤ j < n`. This is the topological part of Theorem VI.10.2 for the circle
  group.
-/

noncomputable section

open Metric Set Topology unitInterval

namespace TopComb

variable {H M : Type*} [TopologicalSpace M] [Group H] [TopologicalSpace H] [MulAction H M]
  [ContinuousSMul H M] {n : ℕ} {x y : M}

/-- **Extension of a circle equivariant map to the next sphere** (G. E. Bredon, *Introduction to
Compact Transformation Groups*, p. 364). The circle acts on `M` through a homomorphism `w` to a
group `H`. -/
theorem JoinedOverDisk.joinedOverSphere {w : UnitC →* H} (hw : Continuous w)
    (h : JoinedOverDisk (fun c : UnitC => c) (fun c z => w c • z) n x y)
    (hx : ∀ c, w c • x = x) (hy : ∀ c, w c • y = y) :
    JoinedOverSphere (fun c : UnitC => c) (fun c z => w c • z) (n + 1) x y := by
  obtain ⟨Φ, hΦ, h0, h1⟩ := h
  let f : C(CDisk n × UnitC × I, M) :=
    ⟨fun p => w p.2.1 • Φ (p.2.1⁻¹ • p.1, p.2.2), by fun_prop⟩
  have hf : ∀ v c t, f (v, c, t) = w c • Φ (c⁻¹ • v, t) := fun _ _ _ => rfl
  have hS : ∀ (v : CDisk n) c t, ‖(v : EuclideanSpace ℂ (Fin n))‖ = 1 →
      f (v, c, t) = Φ (v, t) := fun v c t hv => by
    obtain ⟨v, rfl⟩ := exists_sphereToDisk hv
    rw [hf, ← sphereToDisk_smul, hΦ, ← mul_smul, ← map_mul, mul_inv_cancel, map_one, one_smul]
  obtain ⟨F, hF⟩ := exists_descend_diskJoin (.id UnitC) Function.surjective_id f
    (fun v c d t hv => (hS v c t hv).trans (hS v d t hv).symm)
    (fun v c d t hcd => by rw [show c = d from hcd])
  have hF' : ∀ v c t, F (diskJoinMap n (v, c), t) = f (v, c, t) := hF
  refine ⟨F, fun c z t => ?_, fun z => ?_, fun z => ?_⟩
  · obtain ⟨⟨v, d⟩, rfl⟩ := diskJoinMap_surjective z
    rw [← diskJoinMap_smul, hF', hF', hf, hf]
    change w (c * d) • Φ ((c * d)⁻¹ • c • v, t) = w c • w d • Φ (d⁻¹ • v, t)
    rw [← mul_smul (w c), ← map_mul, smul_smul_disk, mul_inv_rev, inv_mul_cancel_right]
  · obtain ⟨⟨v, d⟩, rfl⟩ := diskJoinMap_surjective z
    rw [hF', hf, h0, hx]
  · obtain ⟨⟨v, d⟩, rfl⟩ := diskJoinMap_surjective z
    rw [hF', hf, h1, hy]

/-- **Joining two fixed points of a circle action**: if `x` and `y` are joined by a path and
`π_{2j}(M) = 0` for `1 ≤ j < n`, then there is an equivariant map of the suspension of the unit
sphere of `ℂⁿ` to `M` which sends the vertices to `x` and `y` (G. E. Bredon, *Introduction to
Compact Transformation Groups*, Theorem VI.10.2 (p. 355), for the circle group). -/
theorem joinedOverSphere_of_subsingleton {w : UnitC →* H} (hw : Continuous w)
    (hx : ∀ c, w c • x = x) (hy : ∀ c, w c • y = y) (h : Joined x y) (hn : 1 ≤ n)
    (hM : ∀ j, 1 ≤ j → j < n → ∀ z : M, Subsingleton (HomotopyGroup (Fin (2 * j)) M z)) :
    JoinedOverSphere (fun c : UnitC => c) (fun c z => w c • z) n x y := by
  induction n, hn using Nat.le_induction with
  | base => exact (JoinedOverDisk.of_path _ _ h.somePath).joinedOverSphere hw hx hy
  | succ n hn ih =>
    exact ((ih fun j h1 h2 => hM j h1 (h2.trans n.lt_succ_self)).joinedOverDisk (by omega)
      (hM n hn n.lt_succ_self)).joinedOverSphere hw hx hy

end TopComb
