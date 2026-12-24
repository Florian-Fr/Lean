module

public import TopComb.Homotopy.MooreSpaces.Compression
import PaperLib.AlgebraicTopology.Sphere.HopfClassification
import TauCeti.Geometry.Sphere.LinearIsometry
import TopComb.Homotopy.FiniteGeneration.Serre
import TauCeti.AlgebraicTopology.Cohomology.Sphere.Basic

/-!
# Moore spaces with finite homotopy groups and maps `S^{2q-1} → S^q`

Let `q ≥ 2` and let `ψ : S^q → S^q` have degree `± 2`. The mapping cone of an iterate `ψ^r` is a
Moore space: a simply connected space whose reduced integral homology is cyclic of order `2^r` in
degree `q`.

* `TopComb.MooreSpace.exists_card_homotopyGroup_cone`: all homotopy groups of the mapping cone of
  a map of degree `± 2^r` are finite of order a power of `2`.
* `TopComb.MooreSpace.exists_finite_model`: there are such cones `Y`, `Y'` and a map `c : Y → Y'`
  which is the identity on `S^q` such that every composite `S^{2q-1} → Y → Y'` is homotopic to a
  map into `S^q ⊆ Y'`, the group `H^{2q}(Y'; ℤ/2)` is zero, and `H^q(Y'; ℤ/2)` contains a class
  with nonzero restriction to `S^q`.
-/

@[expose] public section

noncomputable section

open Set Topology CategoryTheory TauCeti Metric Module

namespace TopComb.MooreSpace

variable {k : ℕ}

/-- **Finite homotopy groups of Moore spaces.** Let `q ≥ 2` and let `f : S^q → S^q` be a map of
degree `± 2^r`. All homotopy groups of the mapping cone of `f` in positive degrees are finite of
order a power of `2`. -/
theorem exists_card_homotopyGroup_cone (f : C(unitSphere (k + 2), unitSphere (k + 2))) {r : ℕ}
    (hf : f.sphereDegree.natAbs = 2 ^ r) (y : cone f) (i : ℕ) :
    ∃ n, Nat.card (HomotopyGroup (Fin (i + 1)) (cone f) y) = 2 ^ n := by
  have := simplyConnectedSpace_cone (m := k + 1) f (by omega)
  have h0 : f.sphereDegree ≠ 0 := fun h ↦ by
    rw [h] at hf
    exact (pow_ne_zero r two_ne_zero) hf.symm
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h := finite_homotopyGroup_of_forall_isPrimary_homology (p := 2) (N := i + 1)
    (fun j _ ↦ finite_homology_cone (m := k + 1) f (by omega) h0 j) (fun j _ x ↦ ⟨r, by
      have h1 := zsmul_homology_cone_eq_zero (m := k + 1) f h0 j x
      rw [← hf, ← natCast_zsmul]
      rcases Int.natAbs_eq f.sphereDegree with h2 | h2
      · rwa [← h2]
      · rw [h2, neg_zsmul, neg_eq_zero] at h1
        exact h1⟩) y i le_rfl
  have := h.1
  exact IsPGroup.iff_card.1 h.2

/-- There is a self-map of `S^q`, `q ≥ 2`, of degree `± 2` with a fixed point. -/
theorem exists_degree_two (k : ℕ) :
    ∃ (ψ : C(unitSphere (k + 2), unitSphere (k + 2))) (s : unitSphere (k + 2)),
      ψ s = s ∧ ψ.sphereDegree.natAbs = 2 := by
  obtain ⟨ψ, hψ⟩ := ContinuousMap.surjective_sphereDegree_euclideanSpace (n := k + 2) (by omega) 2
  obtain ⟨s⟩ := nonempty_sphere (k + 2)
  obtain ⟨e, he⟩ := Sphere.exists_homeomorph_apply_eq (ψ s) s
  let e₁ : C(unitSphere (k + 2), unitSphere (k + 2)) := e
  let e₂ : C(unitSphere (k + 2), unitSphere (k + 2)) := e.symm
  have h : e₁.sphereDegree * e₂.sphereDegree = 1 := by
    rw [← ContinuousMap.sphereDegree_comp, show e₁.comp e₂ = ContinuousMap.id _ from
      ContinuousMap.ext e.apply_symm_apply, ContinuousMap.sphereDegree_id]
  refine ⟨e₁.comp ψ, s, he, ?_⟩
  rw [ContinuousMap.sphereDegree_comp, hψ, Int.natAbs_mul,
    Int.isUnit_iff_natAbs_eq.1 (IsUnit.of_mul_eq_one _ h)]
  rfl

theorem natAbs_sphereDegree_iter {ψ : C(unitSphere (k + 2), unitSphere (k + 2))}
    (hψ : ψ.sphereDegree.natAbs = 2) (M : ℕ) : (iter ψ M).sphereDegree.natAbs = 2 ^ M := by
  induction M with
  | zero =>
    rw [show iter ψ 0 = ContinuousMap.id _ from rfl, ContinuousMap.sphereDegree_id]
    rfl
  | succ M ih =>
    rw [← comp_iter, ContinuousMap.sphereDegree_comp, Int.natAbs_mul, hψ, ih, pow_succ']

/-- The group `H^m(S^m; K)`, `m ≥ 1`, is not zero for a nontrivial ring `K`. -/
theorem nontrivial_cohomology_sphere (K : Type) [CommRing K] [Nontrivial K] (m : ℕ) :
    Nontrivial (CohomologyGroup K (TopCat.of (unitSphere (m + 1))) (m + 1)) := by
  let e := singularCohomologyTopCatSphereEquiv K (ModuleCat.of K K) m
  have h : e.symm (1 : K) ≠ 0 := fun h ↦
    one_ne_zero (α := K) (((e.apply_symm_apply (1 : K)).symm.trans (congrArg e h)).trans
      (map_zero e))
  obtain ⟨v, hv⟩ := (bijective_cohomologyMap (sphereHomeomorph (m + 1)).toHomotopyEquiv K
    (m + 1)).2 (e.symm (1 : K))
  refine ⟨v, 0, fun hv0 ↦ h (hv.symm.trans ?_)⟩
  rw [hv0]
  exact map_zero _

/-- **Spaces with finite homotopy groups for maps `S^{2q-1} → S^q`.** Let `q = k + 2 ≥ 2`. There are
spaces `Y` and `Y'`, maps `c : Y → Y'`, `g : S^q → Y` and a class `w ∈ H^q(Y'; ℤ/2)` such that

* `Y` is simply connected and its homotopy groups are finite of order a power of `2`;
* for every map `h : S^{2q-1} → Y` the map `c ∘ h` is homotopic to `c ∘ g ∘ b` for some
  `b : S^{2q-1} → S^q`;
* `H^i(Y'; ℤ/2) = 0` for `i > q + 1`, and the image of `w` in `H^q(S^q; ℤ/2)` is not zero. -/
theorem exists_finite_model (k : ℕ) :
    ∃ (Y Y' : Type) (_ : TopologicalSpace Y) (_ : TopologicalSpace Y') (c : C(Y, Y'))
      (g : C(unitSphere (k + 2), Y)) (w : CohomologyGroup (ZMod 2) (TopCat.of Y') (k + 2)),
      SimplyConnectedSpace Y ∧
      (∀ (y : Y) (i : ℕ), ∃ n, Nat.card (HomotopyGroup (Fin (i + 1)) Y y) = 2 ^ n) ∧
      (∀ h : C(unitSphere (2 * k + 2 + 1), Y), ∃ b : C(unitSphere (2 * k + 2 + 1),
        unitSphere (k + 2)), (c.comp h).Homotopic ((c.comp g).comp b)) ∧
      (∀ i, k + 2 ≤ i → Subsingleton (CohomologyGroup (ZMod 2) (TopCat.of Y') (i + 2))) ∧
      cohomologyMap (TopCat.ofHom (c.comp g)) (k + 2) w ≠ 0 := by
  obtain ⟨ψ, s, hs, hψ⟩ := exists_degree_two k
  obtain ⟨M, hM⟩ := exists_coneMap_comp_homotopic hs
  have hd : (ψ.comp (iter ψ M)).sphereDegree.natAbs = 2 ^ (M + 1) := by
    rw [comp_iter, natAbs_sphereDegree_iter hψ]
  have h0 : (ψ.sphereDegree : ZMod 2) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).2 (Int.natCast_dvd.2 (dvd_of_eq hψ.symm))
  have := nontrivial_cohomology_sphere (ZMod 2) (k + 1)
  obtain ⟨u, hu⟩ := exists_ne (0 : CohomologyGroup (ZMod 2)
    (TopCat.of (unitSphere (k + 2))) (k + 2))
  obtain ⟨w, hw⟩ := exists_cohomology_cone_base_eq (m := k + 1) ψ (ZMod 2) h0 u
  have hb : (coneMap ψ (iter ψ M)).comp (base _) = base ψ :=
    ContinuousMap.ext (coneMap_base ψ (iter ψ M))
  refine ⟨cone (ψ.comp (iter ψ M)), cone ψ, inferInstance, inferInstance, coneMap ψ (iter ψ M),
    base _, w, simplyConnectedSpace_cone (m := k + 1) _ (by omega),
    fun y i ↦ exists_card_homotopyGroup_cone _ hd y i, fun h ↦ ?_,
    fun i hi ↦ subsingleton_cohomology_cone (m := k + 1) ψ (ZMod 2) hi, ?_⟩
  · rw [hb]
    exact hM h
  · rw [hb]
    exact fun h ↦ hu (hw.symm.trans h)

end TopComb.MooreSpace
