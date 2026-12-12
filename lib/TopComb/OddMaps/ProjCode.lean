module

public import TopComb.Rips.Angular
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Order.Lattice
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section

/-!
# Optimal projective codes

The optimal separation `p_m(ℝP^d)` of `m` projective points, with compact attainment by sphere
lifts. The definition agrees with the paper's for `m ≥ 2`. For `m ≤ 1`, the defining real set is
unbounded and the real `sSup` convention gives zero, rather than the extended value infinity.

From the formalization of arXiv:2106.14677 (`papers/2106.14677`): the projective codes of its
Section 1.
-/

noncomputable section
open Set Topology
namespace TopComb.OddMaps
open Rips Examples InnerProductGeometry

variable {d : ℕ}

theorem continuous_theta : Continuous (fun p : S d × S d => θ p.1 p.2) := by
  simp_rw [angle_formula]
  fun_prop

theorem continuous_sep : Continuous (fun p : S d × S d => sep p.1 p.2) := by
  simp_rw [sep, neg_right]
  exact continuous_theta.min (continuous_const.sub continuous_theta)

theorem sep_nonneg (x y : S d) : 0 ≤ sep x y :=
  le_min (angle_nonneg _ _) (angle_nonneg _ _)

theorem sep_le_pi_div_two (x y : S d) : sep x y ≤ Real.pi / 2 := by
  have h₁ : sep x y ≤ θ x y := min_le_left _ _
  have h₂ : sep x y ≤ Real.pi - θ x y := by
    simpa only [sep, neg_right] using (min_le_right (θ x y) (θ x (-y)))
  linarith

/-- The optimal projective separation `p_m(ℝP^d)` of arXiv:2106.14677, Section 1. The real
convention is meaningful for `m ≥ 2`; for `m ≤ 1` it returns zero. -/
def projCode (d m : ℕ) : ℝ :=
  sSup {ε | 0 < ε ∧ ∃ x : Fin m → RP d, ∀ i j, i ≠ j → ε ≤ pdist (x i) (x j)}

theorem projCode_nonneg (d m : ℕ) : 0 ≤ projCode d m :=
  Real.sSup_nonneg fun _ h => h.1.le

private theorem code_separation_le {m : ℕ} (hm : 2 ≤ m) {ε : ℝ}
    (hε : ∃ x : Fin m → RP d, ∀ i j, i ≠ j → ε ≤ pdist (x i) (x j)) :
    ε ≤ Real.pi / 2 := by
  obtain ⟨x, hx⟩ := hε
  let i : Fin m := ⟨0, by omega⟩
  let j : Fin m := ⟨1, by omega⟩
  have hij : i ≠ j := by simp [i, j]
  exact (hx i j hij).trans (sep_le_pi_div_two _ _)

theorem projCode_le_pi_div_two (d : ℕ) {m : ℕ} (hm : 2 ≤ m) :
    projCode d m ≤ Real.pi / 2 :=
  Real.sSup_le (fun _ h => code_separation_le hm h.2) (by positivity)

private theorem code_bdd (d : ℕ) {m : ℕ} (hm : 2 ≤ m) :
    BddAbove {ε | 0 < ε ∧ ∃ x : Fin m → RP d,
      ∀ i j, i ≠ j → ε ≤ pdist (x i) (x j)} :=
  ⟨Real.pi / 2, fun _ h => code_separation_le hm h.2⟩

/-- Any sphere-lifted code gives a lower bound on optimal projective separation. -/
theorem le_projCode_of_lifted_code {d m : ℕ} (hm : 2 ≤ m) {α : ℝ}
    (x : Fin m → S d) (hx : ∀ i j, i ≠ j → α ≤ sep (x i) (x j)) :
    α ≤ projCode d m := by
  by_cases hα : 0 < α
  · apply le_csSup (code_bdd d hm)
    refine ⟨hα, fun i => projection d (x i), fun i j hij => ?_⟩
    simpa only [pdist_proj] using hx i j hij
  · exact (le_of_not_gt hα).trans (projCode_nonneg d m)

/-- The supremum defining a projective code is attained by lifts on the sphere ("by
compactness", arXiv:2106.14677, Section 1). -/
theorem exists_lifted_code (d : ℕ) {m : ℕ} (hm : 2 ≤ m) :
    ∃ x : Fin m → S d, ∀ i j, i ≠ j → projCode d m ≤ sep (x i) (x j) := by
  classical
  let pairs : Finset (Fin m × Fin m) := Finset.univ.filter (fun p => p.1 ≠ p.2)
  have hpairs : pairs.Nonempty := by
    refine ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), ?_⟩
    simp [pairs]
  let f : (Fin m → S d) → ℝ := fun x =>
    pairs.inf' hpairs (fun p => sep (x p.1) (x p.2))
  have hf : Continuous f := by
    have hq (p : Fin m × Fin m) : Continuous (fun y : Fin m → S d => sep (y p.1) (y p.2)) := by
      simp_rw [sep, angle_formula]
      fun_prop
    exact Continuous.finset_inf'_apply hpairs (fun p _ => hq p)
  have : Nonempty (S d) := sphere_nonempty d
  obtain ⟨x, _, hx⟩ := isCompact_univ.exists_isMaxOn (Set.univ_nonempty) hf.continuousOn
  refine ⟨x, fun i j hij => ?_⟩
  have hs : projCode d m ≤ f x := by
    apply Real.sSup_le
    · rintro ε ⟨_, y, hy⟩
      have h : ε ≤ f (fun i => rep (y i)) := by
        apply Finset.le_inf'
        intro p hp
        exact hy p.1 p.2 (Finset.mem_filter.mp hp).2
      exact h.trans (@hx (fun i => rep (y i)) (Set.mem_univ _))
    · apply Finset.le_inf'
      intro p _
      exact sep_nonneg _ _
  exact hs.trans (Finset.inf'_le (fun p : Fin m × Fin m => sep (x p.1) (x p.2))
    (show (i, j) ∈ pairs by simp [pairs, hij]))

theorem le_packing_of_le_projCode {d m : ℕ} (hm : 2 ≤ m) {α : ℝ} (hα : 0 < α)
    (h : α ≤ projCode d m) : m ≤ packing d α := by
  classical
  obtain ⟨x, hx⟩ := exists_lifted_code d hm
  let y : Fin m → RP d := fun i => projection d (x i)
  have hy : ∀ i j, i ≠ j → α ≤ pdist (y i) (y j) := by
    intro i j hij
    rw [pdist_proj]
    exact h.trans (hx i j hij)
  have hi : Function.Injective y := by
    intro i j he
    by_contra hij
    have hh := hy i j hij
    rw [he] at hh
    exact (not_le_of_gt hα) (hh.trans (pdist_self _))
  let C : Finset (RP d) := Finset.univ.image y
  have hC : Packed α C := by
    intro a ha b hb hab
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb
    exact hy i j (fun h => hab (congrArg y h))
  have hc : C.card = m := by simp [C, Finset.card_image_of_injective _ hi]
  exact le_csSup (packed_bdd d hα) ⟨C, hC, hc⟩

/-- Conversely, a packing of at least two points bounds the optimal code separation below.
The cardinality hypothesis is necessary because the real-valued convention at `m ≤ 1` is zero. -/
theorem le_projCode_of_le_packing {d m : ℕ} (hm : 2 ≤ m) {α : ℝ} (hα : 0 < α)
    (h : m ≤ packing d α) : α ≤ projCode d m := by
  classical
  obtain ⟨C, hC, hc⟩ := packing_attained d hα
  obtain ⟨D, hDC, hd⟩ := Finset.exists_subset_card_eq (show m ≤ C.card by omega)
  let e : Fin m ≃ D := (Finset.equivFinOfCardEq hd).symm
  apply le_csSup (code_bdd d hm)
  refine ⟨hα, fun i => (e i).val, fun i j hij => ?_⟩
  apply hC _ (hDC (e i).property) _ (hDC (e j).property)
  intro he
  exact hij (e.injective (Subtype.ext he))

end TopComb.OddMaps
