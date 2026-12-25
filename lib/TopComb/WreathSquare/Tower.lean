module

public import TopComb.WreathSquare.TopClass
public import TopComb.Cohomology.PathConnectedDegreeZero

@[expose] public section

/-!
# Iterated spaces `(X × X × S^k)/±`

The tower of spaces `WreathTower k 0 = pt` and
`WreathTower k (m + 1) = (WreathTower k m × WreathTower k m × S^k)/±`. For `d = k + 1` they are
the orbit spaces of the products of `2^m - 1` spheres `S^{d-1}` under the Sylow 2-subgroups of the
symmetric groups on `2^m` letters (P. V. M. Blagojević, F. R. Cohen, M. C. Crabb, W. Lück, G. M.
Ziegler, *Equivariant cohomology of configuration spaces mod 2* (2021), arXiv:2004.12350, Section
2). `WreathTower k 1` is `ℝP^k` (`homeomorphOne`).

The properties of `WreathSquare X k` that pass from `X` give by induction on `m`:
`WreathTower k m` is compact, Hausdorff, second countable, path-connected and nonempty, and with
`N = topDegree k m = k (2^m - 1)`

* `Hⁱ(WreathTower k m; 𝔽₂) = 0` for `i > N` (`subsingleton_cohomology`);
* every `Hⁱ(WreathTower k m; 𝔽₂)` is finite dimensional (`finite_cohomology`);
* `H^N(WreathTower k m; 𝔽₂)` has dimension one (`finrank_cohomology_top`); its nonzero element is
  `topClass k m` (`topClass_ne_zero`, `eq_topClass_iff_ne_zero`).

The theorem on the top class takes the form `mono_cup_eq_topClass`: if `u` has degree `2N` and
restricts to `a × a` on a fibre, for `a = topClass k m`, then `f^k ⌣ u = topClass k (m + 1)`.
-/

noncomputable section

namespace TopComb

open Height Topology Examples Module
open TopComb.Postnikov (pull)

/-- The spaces of the tower together with their topology. -/
def wreathTowerTop (k : ℕ) : ℕ → TopCat.{0}
  | 0 => TopCat.of PUnit
  | m + 1 => TopCat.of (WreathSquare (wreathTowerTop k m) k)

/-- **The iterated spaces**: `WreathTower k 0` is a point and `WreathTower k (m + 1)` is
`(WreathTower k m × WreathTower k m × S^k)/±`. -/
def WreathTower (k m : ℕ) : Type := wreathTowerTop k m

namespace WreathTower

variable (k m : ℕ)

instance : TopologicalSpace (WreathTower k m) :=
  inferInstanceAs (TopologicalSpace (wreathTowerTop k m))

instance : Unique (WreathTower k 0) := inferInstanceAs (Unique PUnit)

/-- The space `WreathTower k (m + 1)` is `WreathSquare (WreathTower k m) k`. -/
theorem succ_eq : WreathTower k (m + 1) = WreathSquare (WreathTower k m) k := rfl

instance : CompactSpace (WreathTower k m) := by
  induction m with
  | zero => exact Finite.compactSpace
  | succ m ih => exact inferInstanceAs (CompactSpace (WreathSquare (WreathTower k m) k))

instance : T2Space (WreathTower k m) := by
  induction m with
  | zero => infer_instance
  | succ m ih => exact inferInstanceAs (T2Space (WreathSquare (WreathTower k m) k))

instance : SecondCountableTopology (WreathTower k m) := by
  induction m with
  | zero => exact inferInstanceAs (SecondCountableTopology PUnit)
  | succ m ih => exact inferInstanceAs (SecondCountableTopology (WreathSquare (WreathTower k m) k))

instance : PathConnectedSpace (WreathTower k m) := by
  induction m with
  | zero => exact inferInstanceAs (PathConnectedSpace PUnit)
  | succ m ih => exact inferInstanceAs (PathConnectedSpace (WreathSquare (WreathTower k m) k))

/-- `WreathTower k 1` is the real projective space `ℝP^k`. -/
def homeomorphOne : WreathTower k 1 ≃ₜ RP k := WreathSquare.homeomorphProjective (WreathTower k 0) k

/-- The top degree `k (2^m - 1)` of the cohomology of `WreathTower k m`. -/
def topDegree : ℕ := k * (2 ^ m - 1)

@[simp] theorem topDegree_zero : topDegree k 0 = 0 := by simp [topDegree]

theorem topDegree_succ : topDegree k (m + 1) = 2 * topDegree k m + k := by
  have h : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have h2 : 2 ^ (m + 1) - 1 = 2 * (2 ^ m - 1) + 1 := by omega
  rw [topDegree, topDegree, h2]
  ring

theorem add_two_mul_topDegree : k + 2 * topDegree k m = topDegree k (m + 1) := by
  rw [topDegree_succ, add_comm]

/-- `Hⁱ(WreathTower k m; 𝔽₂) = 0` for `i > k (2^m - 1)`. -/
theorem subsingleton_cohomology (i : ℕ) (hi : topDegree k m < i) :
    Subsingleton (H (WreathTower k m) i) := by
  induction m generalizing i with
  | zero =>
    exact ModuleCat.subsingleton_of_isZero
      (TauCeti.isZero_singularCohomology_of_contractibleSpace R F R (TopCat.of PUnit) (by omega))
  | succ m ih =>
    rw [topDegree_succ] at hi
    exact WreathSquare.subsingleton_cohomology ih i hi

/-- The groups `Hⁱ(WreathTower k m; 𝔽₂)` are finite dimensional. -/
theorem finite_cohomology (i : ℕ) : Module.Finite F (H (WreathTower k m) i) := by
  induction m generalizing i with
  | zero =>
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · exact Module.Finite.equiv (cohomologyZeroEquiv (TopCat.of (WreathTower k 0)) R).symm
    · have := subsingleton_cohomology k 0 i (by rwa [topDegree_zero])
      infer_instance
  | succ m ih => exact WreathSquare.finite_cohomology ih i

/-- `H^N(WreathTower k m; 𝔽₂)` has dimension one, for `N = k (2^m - 1)`. -/
theorem finrank_cohomology_top : finrank F (H (WreathTower k m) (topDegree k m)) = 1 := by
  induction m with
  | zero =>
    rw [topDegree_zero]
    exact (cohomologyZeroEquiv (TopCat.of (WreathTower k 0)) R).finrank_eq.trans (finrank_self F)
  | succ m ih =>
    rw [topDegree_succ]
    exact WreathSquare.finrank_cohomology_top (subsingleton_cohomology k m)
      (finite_cohomology k m) ih

instance nontrivial_cohomology_top : Nontrivial (H (WreathTower k m) (topDegree k m)) :=
  Module.nontrivial_of_finrank_pos (one_pos.trans_eq (finrank_cohomology_top k m).symm)

/-- The nonzero class of `H^N(WreathTower k m; 𝔽₂)`, `N = k (2^m - 1)`. -/
def topClass : H (WreathTower k m) (topDegree k m) := (exists_ne 0).choose

theorem topClass_ne_zero : topClass k m ≠ 0 := (exists_ne 0).choose_spec

variable {k m}

/-- `topClass k m` is the only nonzero class of its degree. -/
theorem eq_topClass_iff_ne_zero {v : H (WreathTower k m) (topDegree k m)} :
    v = topClass k m ↔ v ≠ 0 := by
  refine ⟨fun h ↦ h ▸ topClass_ne_zero k m, fun hv ↦ ?_⟩
  obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one (finrank_cohomology_top k m)
    (topClass_ne_zero k m) v
  rcases bit c with rfl | rfl
  · exact absurd (hc.symm.trans (zero_smul _ _)) hv
  · exact hc.symm.trans (one_smul _ _)

/-- **The top class of the next space of the tower.** Let `u` be a class of degree `2N`,
`N = k (2^m - 1)`, of `WreathTower k (m + 1)` whose restriction to a fibre is `a × a` for the
nonzero class `a = topClass k m`. Then `f^k ⌣ u` is the nonzero class of the top degree `2N + k`.
-/
theorem mono_cup_eq_topClass {u : H (WreathSquare (WreathTower k m) k) (2 * topDegree k m)}
    {s : Sphere k} (hu : pull (WreathSquare.fibre (WreathTower k m) s) R (2 * topDegree k m) u =
      cross (two_mul (topDegree k m)).symm (topClass k m) (topClass k m))
    (h : k + 2 * topDegree k m = topDegree k (m + 1)) :
    cup h (mono (WreathSquare.firstClass (WreathTower k m) k) k) u = topClass k (m + 1) := by
  have h1 := WreathSquare.mono_cup_ne_zero (subsingleton_cohomology k m)
    (topClass_ne_zero k m) hu h
  exact (eq_topClass_iff_ne_zero (k := k) (m := m + 1)).mpr h1

end WreathTower

end TopComb
