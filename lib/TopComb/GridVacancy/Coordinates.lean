module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Finite
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Barycentric coordinates for configurations

Configurations with disjoint carriers can be recognized coordinatewise.
In particular each occupied vertex belongs to exactly one particle.
-/

@[expose] public section

noncomputable section

open AbstractSimplicialComplex Finset
open scoped Classical

namespace TopComb.GridVacancy

variable {V : Type} {K : AbstractSimplicialComplex V} {α : Type} {n m : ℕ}

/-- A particle at each label with pairwise disjoint supports. -/
abbrev Layout (K : AbstractSimplicialComplex V) (α : Type) :=
  {f : α → K.Realization // ∀ i j, i ≠ j → ∀ v, (f i).val v = 0 ∨ (f j).val v = 0}

theorem unique (x : Layout K α) {i j : α} {v : V}
    (hi : (x.val i).val v ≠ 0) (hj : (x.val j).val v ≠ 0) : i = j := by
  by_contra h
  exact hj ((x.property i j h v).resolve_left hi)

theorem active (x : K.Realization) : ∃ v : V, x.val v ≠ 0 := by
  obtain ⟨v,hv⟩ := (K.isRelLowerSet_faces (K.support_mem x)).1
  exact ⟨v,Finsupp.mem_support_iff.mp hv⟩

theorem compact [Fintype V] : CompactSpace (Layout K α) := by
  let : CompactSpace K.Realization :=
    K.compactSpace_realization_of_finite_faces (Set.toFinite _)
  unfold Layout
  apply (isCompact_iff_compactSpace (s := {f : α → K.Realization | ∀ i j, i ≠ j →
    ∀ v, (f i).val v = 0 ∨ (f j).val v = 0})).mp
  apply IsClosed.isCompact
  simp only [Set.ofPred_forall,Set.ofPred_or]
  refine isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
    isClosed_iInter fun v => ?_
  have hc (l : α) : Continuous fun f : α → K.Realization => (f l).val v :=
    (continuous_apply v).comp ((continuous_realization_coe K).comp (continuous_apply l))
  exact (isClosed_eq (hc i) continuous_const).union (isClosed_eq (hc j) continuous_const)

variable [Fintype V]

theorem total (x : K.Realization) : ∑ v, x.val v = 1 := by
  have h := Realization.sum_eq_one K x
  rwa [Finsupp.sum_fintype _ _ (by simp)] at h

theorem realize (x : K.Realization) (f : V → ℝ)
    (hn : ∀ v, 0 ≤ f v) (hs : ∑ v, f v = 1)
    (hz : ∀ v, x.val v = 0 → f v = 0) :
    ∃ y : K.Realization, ∀ v, y.val v = f v := by
  let y := Finsupp.equivFunOnFinite.symm f
  have hy (v : V) : y v = f v := by simp [y]
  refine ⟨⟨y,mem_realization_iff.mpr ⟨x.val.support,K.support_mem x,?_⟩⟩,hy⟩
  rw [coe_image]
  apply mem_standardSimplex_iff.mpr
  refine ⟨by simpa only [hy] using hn,?_,?_⟩
  · rw [Finsupp.sum_fintype _ _ (by simp)]
    simpa only [hy] using hs
  intro v hv
  rw [Finsupp.mem_support_iff] at hv ⊢
  rw [hy] at hv
  exact mt (hz v) hv

end TopComb.GridVacancy
