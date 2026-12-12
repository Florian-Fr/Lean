module

public import TopComb.Index.Basic

@[expose] public section

/-!
# Odd maps to spheres with a dimension-zero convention

`OddSphereMap τ n` is a continuous odd map to the unit sphere of `ℝⁿ`. This includes
`n = 0`, when such a map exists exactly for an empty domain. For positive `n` it agrees
with the usual sphere index predicate. This convention is used in Theorems 3 and 4 of
arXiv:2106.14677.
-/

noncomputable section

namespace TopComb

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A continuous odd map to the unit sphere of `ℝⁿ`, including its empty sphere at `n = 0`. -/
def OddSphereMap (τ : X → X) (n : ℕ) : Prop :=
  ∃ u : C(X, EuclideanSpace ℝ (Fin n)),
    (∀ x, ‖u x‖ = 1) ∧ ∀ x, u (τ x) = -u x

@[simp] theorem oddSphereMap_succ_iff {τ : X → X} {n : ℕ} :
    OddSphereMap τ (n + 1) ↔ IndexLE τ n := Iff.rfl

/-- The empty domain admits an odd map to every sphere, including the empty sphere. -/
theorem OddSphereMap.of_isEmpty [IsEmpty X] (τ : X → X) (n : ℕ) :
    OddSphereMap τ n :=
  ⟨⟨isEmptyElim, continuous_of_discreteTopology⟩, isEmptyElim, isEmptyElim⟩

/-- The unit sphere of the zero vector space is empty. -/
theorem OddSphereMap.isEmpty {τ : X → X} (h : OddSphereMap τ 0) : IsEmpty X := by
  obtain ⟨u, hu, _⟩ := h
  refine ⟨fun x => ?_⟩
  have hz : u x = 0 := Subsingleton.elim _ _
  simpa only [hz, norm_zero, zero_ne_one] using hu x

@[simp] theorem oddSphereMap_zero_iff {τ : X → X} : OddSphereMap τ 0 ↔ IsEmpty X :=
  ⟨OddSphereMap.isEmpty, fun _ => OddSphereMap.of_isEmpty τ 0⟩

/-- Pull an odd sphere map back along a continuous equivariant map. -/
theorem OddSphereMap.pullback {τ : X → X} {σ : Y → Y} {n : ℕ}
    (h : OddSphereMap σ n) (f : C(X, Y)) (hf : ∀ x, f (τ x) = σ (f x)) :
    OddSphereMap τ n := by
  obtain ⟨u, hu, ho⟩ := h
  exact ⟨u.comp f, fun x => hu (f x), fun x => by simp [hf, ho]⟩

/-- An odd unit vector cannot lie over a fixed point of the involution. -/
theorem OddSphereMap.ne_fixed {τ : X → X} {n : ℕ} (h : OddSphereMap τ n) (x : X) :
    τ x ≠ x := by
  obtain ⟨u, hu, ho⟩ := h
  intro hx
  have hz : u x = 0 := by
    ext i
    have he := congrArg (fun v : EuclideanSpace ℝ (Fin n) => v i) (ho x)
    rw [hx] at he
    exact CharZero.eq_neg_self_iff.mp he
  have hnorm := hu x
  simp only [hz, norm_zero, zero_ne_one] at hnorm

/-- At a positive target dimension this is the usual mapping index predicate. -/
theorem OddSphereMap.indexLE {τ : X → X} {n : ℕ} (h : OddSphereMap τ n) (hn : 1 ≤ n) :
    IndexLE τ (n - 1) := by
  cases n with
  | zero => omega
  | succ n => exact oddSphereMap_succ_iff.mp h

/-- Normalize a continuous nonzero odd vector map. -/
theorem oddSphereMap_of_nonzero {τ : X → X} {n : ℕ}
    (u : C(X, EuclideanSpace ℝ (Fin n)))
    (hn : ∀ x, u x ≠ 0) (ho : ∀ x, u (τ x) = -u x) : OddSphereMap τ n := by
  refine ⟨⟨fun x => NormedSpace.normalize (u x), ?_⟩, ?_, ?_⟩
  · exact (u.continuous.norm.inv₀ (fun x => norm_ne_zero_iff.mpr (hn x))).smul u.continuous
  · exact fun x => NormedSpace.norm_normalize_eq_one_iff.mpr (hn x)
  · intro x
    change NormedSpace.normalize (u (τ x)) = -NormedSpace.normalize (u x)
    simp [ho, NormedSpace.normalize]

/-- Nonvanishing continuous odd coordinates give an odd map to the unit sphere. -/
theorem oddSphereMap_of_coordinates {τ : X → X} {n : ℕ} (u : Fin n → X → ℝ)
    (hc : ∀ i, Continuous (u i)) (ho : ∀ i x, u i (τ x) = -u i x)
    (hn : ∀ x, ∃ i, u i x ≠ 0) : OddSphereMap τ n := by
  let f : C(X, EuclideanSpace ℝ (Fin n)) :=
    ⟨fun x => WithLp.toLp 2 (fun i => u i x), by fun_prop⟩
  apply oddSphereMap_of_nonzero f
  · intro x h
    obtain ⟨i, hi⟩ := hn x
    exact hi (congrArg (fun z : EuclideanSpace ℝ (Fin n) => z i) h)
  · intro x
    ext i
    exact ho i x

/-- An odd map to the unit sphere of `ℝⁿ` bounds the mapping index by `n - 1`. -/
theorem OddSphereMap.index_le {τ : X → X} {n : ℕ} (h : OddSphereMap τ n) :
    index τ ≤ (((n : ℝ) - 1 : ℝ) : WithTop ℝ) := by
  cases n with
  | zero =>
    let := h.isEmpty
    simpa using (index_empty τ).le
  | succ n =>
    exact (oddSphereMap_succ_iff.mp h).index_le (by simp)

end TopComb
