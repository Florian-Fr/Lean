module

public import TopComb.Prime.Regular
public import TopComb.Volovikov.Assembly
public import Mathlib.Topology.MetricSpace.HausdorffDistance

@[expose] public section

/-!
# Constrained zero sums

The constraint lemma of P. V. M. Blagojević, F. Frick, G. M. Ziegler, *Barycenters of points that
are constrained to a polytope skeleton* (arXiv:1411.4417, Theorem 5), for prime powers as remarked
there: an `(n−2)`-connected `𝔖_n`-invariant set `Q` of `n`-tuples, each of which has a coordinate
in a closed set `F`, contains a tuple with all coordinates in `F`.

The proof is the constraint method of arXiv:1411.4417 and arXiv:1510.07984. The map
`x ↦ (dist(xᵢ, F) − (1/n) ∑ⱼ dist(xⱼ, F))ᵢ` is an `𝔖_n`-map `Q → W_n`. By Volovikov's theorem
(`not_isNConnected_of_map_Wne` with `Volovikov.not_equivariant_of_isNConnected`) it has a zero. At a
zero all distances are equal, and one of them is `0`.

* `exists_mem_forall_mem_of_constraint`: the lemma, with a point of `Q` as conclusion;
* `exists_sum_eq_zero_of_constraint`: the printed form, for `Q` inside `W_n^{⊕d}`.
-/

noncomputable section

open Finset Metric

namespace TopComb

namespace Constraint

variable {E : Type} [NormedAddCommGroup E] {n : ℕ}

/-- The restriction of `tupAct` to an invariant set `Q`, as an action on the subtype. -/
abbrev mulAction (Q : Set (Fin n → E))
    (hinv : ∀ (π : Equiv.Perm (Fin n)), ∀ x ∈ Q, tupAct π x ∈ Q) :
    MulAction (Equiv.Perm (Fin n)) Q where
  smul π x := ⟨tupAct π x, hinv π x x.2⟩
  one_smul _ := rfl
  mul_smul π σ x := Subtype.ext (tupAct_mul π σ x.1)

/-- The constraint map: the distances of the coordinates to `F`, minus their mean. -/
def distMap (F : Set E) (x : Fin n → E) : Fin n → Fin 1 → ℝ :=
  fun i _ => infDist (x i) F - (n : ℝ)⁻¹ * ∑ j, infDist (x j) F

theorem continuous_distMap (F : Set E) : Continuous (distMap (n := n) F) := by
  unfold distMap
  fun_prop

theorem distMap_mem_W (F : Set E) (x : Fin n → E) : distMap F x ∈ W n 1 := by
  show ∑ i, distMap F x i = 0
  funext k
  simp only [distMap, Finset.sum_apply, Pi.zero_apply, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · field_simp
    ring

theorem distMap_tupAct (F : Set E) (π : Equiv.Perm (Fin n)) (x : Fin n → E) :
    distMap F (tupAct π x) = tupAct π (distMap F x) := by
  funext i k
  simp only [distMap, tupAct]
  congr 2
  exact Equiv.sum_comp π.symm (fun j => infDist (x j) F)

/-- At a zero of the constraint map with one coordinate in `F`, all coordinates are in `F`. -/
theorem forall_mem_of_distMap_eq_zero {F : Set E} (hF : IsClosed F) {x : Fin n → E}
    (h0 : distMap F x = 0) {i₀ : Fin n} (hi₀ : x i₀ ∈ F) (i : Fin n) : x i ∈ F := by
  have heq : ∀ j, infDist (x j) F = (n : ℝ)⁻¹ * ∑ j, infDist (x j) F := fun j => by
    have := congrFun (congrFun h0 j) 0
    simp only [distMap, Pi.zero_apply] at this
    linarith
  have h₀ : infDist (x i₀) F = 0 := infDist_zero_of_mem hi₀
  rw [hF.mem_iff_infDist_zero ⟨_, hi₀⟩, heq i, ← heq i₀, h₀]

end Constraint

open Constraint in
/-- **Constrained zero sums** (arXiv:1411.4417, Theorem 5, for prime powers as remarked after it;
the constraint method of P. V. M. Blagojević, F. Frick, G. M. Ziegler). An `(n−2)`-connected
`𝔖_n`-invariant set `Q` of `n`-tuples, each of which has a coordinate in the closed set `F`,
contains a tuple with all coordinates in `F`. -/
theorem exists_mem_forall_mem_of_constraint {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {n : ℕ} (hn : IsPrimePow n) {F : Set E} (hF : IsClosed F)
    {Q : Set (Fin n → E)} (hinv : ∀ (π : Equiv.Perm (Fin n)), ∀ x ∈ Q, tupAct π x ∈ Q)
    (hconn : TopologicalSpace.IsNConnected (n - 2) Q) (hQF : ∀ x ∈ Q, ∃ i, x i ∈ F) :
    ∃ x ∈ Q, ∀ i, x i ∈ F := by
  let _ : MulAction (Equiv.Perm (Fin n)) Q := mulAction Q hinv
  have : ContinuousConstSMul (Equiv.Perm (Fin n)) Q :=
    ⟨fun π => ((continuous_tupAct π).comp continuous_subtype_val).subtype_mk
      (fun x => hinv π x x.2)⟩
  by_contra hne
  push Not at hne
  have hg : Continuous fun x : Q => distMap F (x : Fin n → E) :=
    (continuous_distMap F).comp continuous_subtype_val
  have hge : ∀ (π : Equiv.Perm (Fin n)) (x : Q),
      distMap F ((π • x : Q) : Fin n → E) = tupAct π (distMap F (x : Fin n → E)) :=
    fun π x => distMap_tupAct F π x.1
  have hgW : ∀ x : Q, distMap F (x : Fin n → E) ∈ Wne n 1 := by
    intro x
    show distMap F x.1 ∈ W n 1 ∧ distMap F x.1 ≠ 0
    refine ⟨distMap_mem_W F x.1, fun h0 => ?_⟩
    obtain ⟨i₀, hi₀⟩ := hQF x x.2
    obtain ⟨i, hi⟩ := hne x x.2
    exact hi (forall_mem_of_distMap_eq_zero hF h0 hi₀ i)
  have hconn' : TopologicalSpace.IsNConnected ((n - 1) * 1 - 1) Q := by
    rwa [Nat.mul_one, Nat.sub_sub]
  exact not_isNConnected_of_map_Wne hn (Volovikov.not_equivariant_of_isNConnected n 1) hg hgW hge
    hconn'

/-- **Constrained zero sums**, the form printed in arXiv:1411.4417, Theorem 5 (for prime powers,
as remarked there; constraint method of P. V. M. Blagojević, F. Frick, G. M. Ziegler): if an
`(n−2)`-connected `𝔖_n`-invariant set `Q` of `n`-tuples with sum zero has a coordinate in the
closed set `F` at each of its points, then there are `n` points of `F` with sum zero. -/
theorem exists_sum_eq_zero_of_constraint {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {n : ℕ} (hn : IsPrimePow n) {F : Set E} (hF : IsClosed F)
    {Q : Set (Fin n → E)} (hinv : ∀ (π : Equiv.Perm (Fin n)), ∀ x ∈ Q, tupAct π x ∈ Q)
    (hconn : TopologicalSpace.IsNConnected (n - 2) Q) (hQW : ∀ x ∈ Q, ∑ i, x i = 0)
    (hQF : ∀ x ∈ Q, ∃ i, x i ∈ F) :
    ∃ x : Fin n → E, (∀ i, x i ∈ F) ∧ ∑ i, x i = 0 := by
  obtain ⟨x, hxQ, hxF⟩ := exists_mem_forall_mem_of_constraint hn hF hinv hconn hQF
  exact ⟨x, hxF, hQW x hxQ⟩

end TopComb
