import SphericalRips.RipsSpecPolar
import SphericalRips.RipsSepBound

/-!
# The separation estimate (MW4) on `S²`, and the second clause of `HasPolarTiling`

Manuscript, §`sec:stationary`, (MW4) = Mémoli–Wang, arXiv:2609.33009v2, Lemma 5.2 for `m = 2`:
distinct points of positive stressed degree in a stressed configuration on `S²` at diameter
`arccos (-a)` satisfy `-a ≤ ⟪x, y⟫ ≤ 4a²/(1-a) - 1`. It is the case `m = 2`, `b = D` of
`IsStressedSet.separation` (module `RipsSepBound`), whose proof is self-contained.

* `IsStressedSet.mw4`: (MW4) for positively stressed sets, for every `a < 1/2` (i.e. every
  diameter below `ζ₁ = 2π/3`).
* `stressedSupport_mw4`: (MW4) as stated in the manuscript, for the points of positive stressed
  degree of a stationary configuration (any labels).
* `hasPolarTiling_clause_mw4`: the second clause of the named proposition `HasPolarTiling`
  (module `RipsSpecPolar`), which is therefore a theorem.
* `HasKatzAreaTiling`: `HasPolarTiling` without its (MW4) clause, i.e. Katz's count and the
  area tiling; `hasPolarTiling_iff_katzArea` shows that the two named propositions are
  equivalent, so every result conditional on `HasPolarTiling` holds under `HasKatzAreaTiling`
  (e.g. `hasPolarPartition_of_katzArea`).
-/

noncomputable section

open Finset Real
open scoped RealInnerProductSpace

namespace SphericalRips

/-- **(MW4)** (Mémoli–Wang, Lemma 5.2, `m = 2`), for positively stressed sets of `S²`: at pair
bound `-a` with `a < 1/2`, distinct points satisfy `-a ≤ ⟪y, z⟫ ≤ 4a²/(1-a) - 1`. -/
theorem IsStressedSet.mw4 {S : Finset (Eu 3)} {a : ℝ} (hS : IsStressedSet S a) (ha : a < 1 / 2)
    {y z : Eu 3} (hy : y ∈ S) (hz : z ∈ S) (hne : y ≠ z) :
    -a ≤ ⟪y, z⟫ ∧ ⟪y, z⟫ ≤ 4 * a ^ 2 / (1 - a) - 1 := by
  refine ⟨hS.2.2.1 y hy z hz hne, ?_⟩
  have h := (IsStressedSet.separation (m := 2) (by norm_num) hS le_rfl (by push_cast; linarith)).2
    y hy z hz hne
  have e : 2 * ((2 : ℕ) : ℝ) * a ^ 2 / (1 - (((2 : ℕ) : ℝ) - 1) * a) - 1 =
      4 * a ^ 2 / (1 - a) - 1 := by push_cast; ring_nf
  rwa [e] at h

/-- **(MW4)** as stated in the manuscript: if `x, y` are distinct points of positive stressed
degree in a stressed configuration on `S²` at diameter `arccos (-a)` (`a < 1/2`), then
`-a ≤ ⟪x, y⟫ ≤ 4a²/(1-a) - 1`. -/
theorem stressedSupport_mw4 {ι : Type*} [Fintype ι] (x : ι → Eu 3) (hx : IsUnit x) {a : ℝ}
    (ha1 : -1 < a) (ha : a < 1 / 2) (hb : PairBound x a) {w : ι → ι → ℝ} (hw : IsStress x a w)
    (hw0 : w ≠ 0) {y z : Eu 3} (hy : y ∈ stressedSupport x w) (hz : z ∈ stressedSupport x w)
    (hne : y ≠ z) : -a ≤ ⟪y, z⟫ ∧ ⟪y, z⟫ ≤ 4 * a ^ 2 / (1 - a) - 1 :=
  (isStressedSet_stressedSupport x hx (by linarith) hb hw hw0).mw4 ha hy hz hne

/-- **The second clause of `HasPolarTiling` is a theorem** ((MW4) in the range `1/3 ≤ a < 1/2`
of the named proposition). -/
theorem hasPolarTiling_clause_mw4 : ∀ (S : Finset (Eu 3)) (a : ℝ), 1 / 3 ≤ a → a < 1 / 2 →
    IsStressedSet S a → ∀ y ∈ S, ∀ z ∈ S, y ≠ z → ⟪y, z⟫ ≤ 4 * a ^ 2 / (1 - a) - 1 :=
  fun _ _ _ ha hS _ hy _ hz hne => (hS.mw4 ha hy hz hne).2

/-- `HasPolarTiling` without its (MW4) clause: Katz's count of tight pairs and the tiling of
`S²` by the polar triangles (the first and third clauses of the named proposition; see the
docstring of `HasPolarTiling`). -/
def HasKatzAreaTiling : Prop :=
  ∀ (S : Finset (Eu 3)) (a : ℝ), 1 / 3 ≤ a → a < 1 / 2 → IsStressedSet S a →
    (∑ x ∈ S, (tightNbrs S a x).card = 4 * S.card - 4) ∧
    ∀ R : (x : S) → PolarRep S a x, ∑ x : S, ∑ i, triArea a ((R x).gap i) = 4 * π

/-- **`HasPolarTiling` reduces to Katz's count and the area tiling**: its (MW4) clause is proved
(`hasPolarTiling_clause_mw4`). -/
theorem hasPolarTiling_iff_katzArea : HasPolarTiling ↔ HasKatzAreaTiling := by
  constructor
  · intro hT S a h13 h12 hS
    obtain ⟨hK, -, hA⟩ := hT S a h13 h12 hS
    exact ⟨hK, hA⟩
  · intro hT S a h13 h12 hS
    obtain ⟨hK, hA⟩ := hT S a h13 h12 hS
    exact ⟨hK, hasPolarTiling_clause_mw4 S a h13 h12 hS, hA⟩

theorem hasPolarTiling_of_katzArea (h : HasKatzAreaTiling) : HasPolarTiling :=
  hasPolarTiling_iff_katzArea.mpr h

/-- The polar partition data from Katz's count and the area tiling alone. -/
theorem hasPolarPartition_of_katzArea (h : HasKatzAreaTiling) : HasPolarPartition :=
  hasPolarPartition_of_tiling (hasPolarTiling_of_katzArea h)

end SphericalRips
