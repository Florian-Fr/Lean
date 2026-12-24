module

public import TopComb.GCW.HopfTheorem.CohomologySum
public import TauCeti.AlgebraicTopology.Sphere.HomotopyGroup
public import TauCeti.AlgebraicTopology.Sphere.SimplyConnected
public import TauCeti.Topology.Homotopy.HomotopyGroup.Homeomorph
public import Mathlib.Topology.Compactification.OnePoint.Sphere

/-!
# The degree of a self-map

Let `U` be a space with `Hⁿ(U; ℤ) ≅ ℤ`. A self-map `f` of `U` acts on `Hⁿ(U; ℤ)` as multiplication
by an integer, the degree of `f`. It does not depend on the choice of a generator.

* `TopComb.selfMapDegree n f`: the degree of `f : U → U`.
* `TopComb.selfMapDegree_id`, `TopComb.selfMapDegree_comp`,
  `TopComb.selfMapDegree_eq_of_homotopic`, `TopComb.selfMapDegree_eq_of_semiconj`: its properties.
* `TopComb.selfMapDegree_eq_add`: the degree of a map which is the sum of two maps with disjoint
  supports.
* `TopComb.nonempty_orientation_onePoint` and the theorems before it: the one-point
  compactification `S^W` of a real vector space `W` of dimension `n ≥ 2` is `(n - 1)`-connected, and
  `πₙ(S^W)` and `Hⁿ(S^W; ℤ)` are infinite cyclic.
-/

@[expose] public section

noncomputable section

open Set Topology Module OnePoint TauCeti

namespace TopComb

section Degree

variable {U V : Type} [TopologicalSpace U] [TopologicalSpace V] {n : ℕ}

/-- A self-map acts on an infinite cyclic cohomology group as multiplication by its degree. -/
theorem integralPullback_self (o : CohomologyOrientation U n) (f : C(U, U))
    (u : integralCohomology U n) : integralPullback f n u = mapDegree o o f • u := by
  conv_lhs => rw [o.eq_smul_generator u]
  rw [map_zsmul, mapDegree_spec o o, smul_comm, ← o.eq_smul_generator u]

/-- The degree of a self-map does not depend on the orientation. -/
theorem mapDegree_self_congr (o o' : CohomologyOrientation U n) (f : C(U, U)) :
    mapDegree o o f = mapDegree o' o' f := by
  conv_lhs => rw [mapDegree, integralPullback_self o' f]
  rw [map_zsmul, CohomologyOrientation.generator, LinearEquiv.apply_symm_apply, smul_eq_mul,
    mul_one]

open Classical in
/-- **The degree of a self-map** of a space `U` with `Hⁿ(U; ℤ) ≅ ℤ`: the integer `d` such that
`f^*` is multiplication by `d` on `Hⁿ(U; ℤ)`. If `Hⁿ(U; ℤ)` is not infinite cyclic, the value
is `0`. -/
def selfMapDegree (n : ℕ) (f : C(U, U)) : ℤ :=
  if h : Nonempty (CohomologyOrientation U n) then mapDegree h.some h.some f else 0

theorem selfMapDegree_eq (o : CohomologyOrientation U n) (f : C(U, U)) :
    selfMapDegree n f = mapDegree o o f := by
  have h : Nonempty (CohomologyOrientation U n) := ⟨o⟩
  rw [selfMapDegree, dite_eq_left h]
  exact mapDegree_self_congr _ _ f

theorem selfMapDegree_id (h : Nonempty (CohomologyOrientation U n)) :
    selfMapDegree n (ContinuousMap.id U) = 1 := by
  rw [selfMapDegree_eq h.some, mapDegree_id]

/-- The degree of a composite is the product of the degrees. -/
theorem selfMapDegree_comp (g f : C(U, U)) :
    selfMapDegree n (g.comp f) = selfMapDegree n g * selfMapDegree n f := by
  by_cases h : Nonempty (CohomologyOrientation U n)
  · obtain ⟨o⟩ := h
    rw [selfMapDegree_eq o, selfMapDegree_eq o, selfMapDegree_eq o, mapDegree_comp o o o]
  · rw [selfMapDegree, dite_eq_right h, selfMapDegree, dite_eq_right h, zero_mul]

/-- Homotopic maps have the same degree. -/
theorem selfMapDegree_eq_of_homotopic {f g : C(U, U)} (h : f.Homotopic g) :
    selfMapDegree n f = selfMapDegree n g := by
  by_cases h' : Nonempty (CohomologyOrientation U n)
  · obtain ⟨o⟩ := h'
    rw [selfMapDegree_eq o, selfMapDegree_eq o, mapDegree_eq_of_homotopic o o h]
  · rw [selfMapDegree, dite_eq_right h', selfMapDegree, dite_eq_right h']

/-- Self-maps which correspond to each other under a homeomorphism have the same degree. -/
theorem selfMapDegree_eq_of_semiconj (h : U ≃ₜ V) {f : C(U, U)} {g : C(V, V)}
    (hfg : ∀ x, h (f x) = g (h x)) : selfMapDegree n f = selfMapDegree n g := by
  by_cases hU : Nonempty (CohomologyOrientation U n)
  · obtain ⟨o⟩ := hU
    rw [selfMapDegree_eq o, selfMapDegree_eq (o.congr h)]
    have h1 : (h : C(U, V)).comp f = g.comp (h : C(U, V)) := ContinuousMap.ext hfg
    have h2 := congrArg (mapDegree o (o.congr h)) h1
    rw [mapDegree_comp o o, mapDegree_comp o (o.congr h)] at h2
    have h3 : mapDegree o (o.congr h) (h : C(U, V)) = 1 := by
      rw [mapDegree, ← CohomologyOrientation.congr_apply, CohomologyOrientation.generator,
        LinearEquiv.apply_symm_apply]
    rwa [h3, one_mul, mul_one] at h2
  · have hV : ¬ Nonempty (CohomologyOrientation V n) := fun hV ↦ hU (hV.map fun o ↦ o.congr h.symm)
    rw [selfMapDegree, dite_eq_right hU, selfMapDegree, dite_eq_right hV]

/-- **The degree of a sum of maps** with disjoint supports `E₁` and `E₂`. -/
theorem selfMapDegree_eq_add (hn : 0 < n) {E₁ E₂ : Set U} (h₁ : IsClosed E₁) (h₂ : IsClosed E₂)
    (h : Disjoint E₁ E₂) {f f₁ f₂ : C(U, U)} {y : U} (hf₁ : ∀ x ∉ E₂, f x = f₁ x ∧ f₂ x = y)
    (hf₂ : ∀ x ∉ E₁, f x = f₂ x ∧ f₁ x = y) :
    selfMapDegree n f = selfMapDegree n f₁ + selfMapDegree n f₂ := by
  by_cases h' : Nonempty (CohomologyOrientation U n)
  · obtain ⟨o⟩ := h'
    rw [selfMapDegree_eq o, selfMapDegree_eq o, selfMapDegree_eq o]
    exact mapDegree_eq_add hn o o h₁ h₂ h hf₁ hf₂
  · rw [selfMapDegree, dite_eq_right h', selfMapDegree, dite_eq_right h', selfMapDegree,
      dite_eq_right h', add_zero]

/-- The degree of a constant map is `0`, for `n > 0`. -/
theorem selfMapDegree_const (hn : 0 < n) (y : U) :
    selfMapDegree n (ContinuousMap.const U y) = 0 := by
  have h := selfMapDegree_eq_add hn (E₁ := ∅) (E₂ := ∅) isClosed_empty isClosed_empty
    (disjoint_empty _) (f := ContinuousMap.const U y) (f₁ := ContinuousMap.const U y)
    (f₂ := ContinuousMap.const U y) (y := y) (fun _ _ ↦ ⟨rfl, rfl⟩) fun _ _ ↦ ⟨rfl, rfl⟩
  omega

end Degree

/-! ### The one-point compactification of a vector space -/

section Sphere

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] {m : ℕ}

/-- The one-point compactification of a vector space of dimension `m + 2` is a sphere of dimension
`m + 2`. -/
def onePointSphereHomeomorph (hW : finrank ℝ W = m + 2) :
    OnePoint W ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 3))) 1 :=
  onePointEquivSphereOfFinrankEq (by rw [hW, Fintype.card_fin])

theorem subsingleton_homotopyGroup_onePoint (hW : finrank ℝ W = m + 2) {k : ℕ} (hk : k < m + 2)
    (x : OnePoint W) : Subsingleton (HomotopyGroup (Fin k) (OnePoint W) x) :=
  (HomotopyGroup.homeomorphEquiv (N := Fin k) (onePointSphereHomeomorph hW) x).subsingleton_congr.2
    (subsingleton_homotopyGroup_sphere_of_lt (n := m + 2) finrank_euclideanSpace_fin
      (by simpa using hk) _)

theorem nonempty_homotopyGroup_onePoint_mulEquiv (hW : finrank ℝ W = m + 2) (x : OnePoint W) :
    Nonempty (HomotopyGroup (Fin (m + 2)) (OnePoint W) x ≃* Multiplicative ℤ) :=
  ⟨(HomotopyGroup.homeomorphMulEquivOfEq (onePointSphereHomeomorph hW) rfl).trans
    (AddEquiv.toMultiplicativeRight
      (homotopyGroupSphereAddEquiv (EuclideanSpace.basisFun (Fin (m + 3)) ℝ) _))⟩

/-- For a real vector space `W` of dimension `n ≥ 2` the group `Hⁿ(S^W; ℤ)` is infinite cyclic. -/
theorem nonempty_orientation_onePoint (hW : 2 ≤ finrank ℝ W) :
    Nonempty (CohomologyOrientation (OnePoint W) (finrank ℝ W)) := by
  obtain ⟨m, hm⟩ : ∃ m, finrank ℝ W = m + 2 := ⟨finrank ℝ W - 2, by omega⟩
  obtain ⟨i⟩ := nonempty_homotopyGroup_onePoint_mulEquiv hm ∞
  rw [hm]
  exact nonempty_cohomologyOrientation
    (fun k hk ↦ subsingleton_homotopyGroup_onePoint hm hk ∞) i

/-- For a real vector space `W` of dimension at least `2` the sphere `S^W` is simply connected. -/
theorem simplyConnectedSpace_onePoint (hW : 2 ≤ finrank ℝ W) :
    SimplyConnectedSpace (OnePoint W) := by
  obtain ⟨m, hm⟩ : ∃ m, finrank ℝ W = m + 2 := ⟨finrank ℝ W - 2, by omega⟩
  exact (onePointSphereHomeomorph hm).toHomotopyEquiv.simplyConnectedSpace

end Sphere

end TopComb
