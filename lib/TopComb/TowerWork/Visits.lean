module

public import TopComb.TowerWork.Components
public import Mathlib.Data.List.Dedup

/-!
# Records visited by Collapse and Generator

For each incoming Hasse edge the two records of variable length are
the active simplex list and the retained forest. Testing one occurrence
of each candidate suffices for the same greedy result.
-/

@[expose] public section

noncomputable section

open CategoryTheory Module TopComb.PersistenceModules TopComb.PosetTowers
open scoped Classical

universe u

namespace TopComb.TowerWork

open TopComb.TowerBases TopComb.ForestResolution

variable {P : Type u} [PartialOrder P] {k : Type} [Field k] {X : Diagram P k}
variable [Finite P] (A : Presentation X)

omit [Finite P] in
theorem dedup {U : Type u} [AddCommGroup U] [Module k U] (M : Submodule k U)
    (L : List U) : greedy M L.dedup = greedy M L := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : x ∈ xs
    · have hm : M.mkQ x ∈ Submodule.span k (M.mkQ '' greedy M xs) := by
        rw [greedy_span]
        exact Submodule.subset_span ⟨x,h,rfl⟩
      rw [List.dedup_cons_of_mem h,ih,greedy]
      exact (ite_eq_left hm).symm
    rw [List.dedup_cons_of_notMem h,greedy,greedy,ih]

omit [Finite P] in
theorem compact_scan (s : P) :
    TowerBases.born A.R s = greedy (rad (ker A.R.α) s) (A.order s).dedup := by
  rw [dedup,A.scanned]

/-- One incoming entry for each simplex at each predecessor. -/
abbrev Entries (s : P) := Σ t : {t // t ⋖ s}, A.basis.index t.val

/-- The edges sent by all predecessors, before identifying repeated edge labels. -/
abbrev Sent (s : P) := Σ t : {t // t ⋖ s}, A.F.tree t.val

omit [Finite P] in
theorem indices (s : P) : Finite (A.basis.index s) := by
  have := A.R.graded.pointwise s
  have : Module.Finite k (X.obj s) :=
    Module.Finite.of_surjective (A.R.α.app s).hom (A.R.onto s)
  exact (A.basis.basis s).linearIndependent.finite

theorem entry_bound (s : P) :
    Nat.card (Entries A s) ≤ TowerSize.incoming s * generators A.basis := by
  let _ := Fintype.ofFinite {t // t ⋖ s}
  have := indices A
  unfold Entries
  rw [Nat.card_sigma]
  refine (Finset.sum_le_sum fun t _ => simplex_bound A.graphic t.val).trans ?_
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]
  exact le_rfl

theorem sent_bound (s : P) :
    Nat.card (Sent A s) ≤ TowerSize.incoming s * generators A.basis := by
  let _ := Fintype.ofFinite {t // t ⋖ s}
  have := A.R.rel.finite
  unfold Sent
  rw [Nat.card_sigma,generators_eq A.graphic]
  refine (Finset.sum_le_sum fun t _ => A.F.size A.R.graded t.val).trans ?_
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]
  exact le_rfl

theorem test_bound (s : P) : (A.order s).dedup.length ≤ Nat.card (Entries A s) := by
  have := indices A
  let _ := Fintype.ofFinite {t // t ⋖ s}
  let _ := fun t => Fintype.ofFinite (A.basis.index t)
  let f (j : Entries A s) := A.reps.incoming j.1.property j.2
  have he (v : (A.order s).dedup.toFinset) : ∃ j, f j = v.val := by
    have hx : v.val ∈ A.reps.candidates s := by
      rw [← A.candidates]
      exact List.mem_dedup.mp (List.mem_toFinset.mp v.property)
    obtain ⟨_,t,h,i,hi⟩ := hx
    exact ⟨⟨⟨t,h⟩,i⟩,hi.symm⟩
  choose g hg using he
  have hinj : Function.Injective g := by
    intro x y h
    exact Subtype.ext ((hg x).symm.trans ((congrArg f h).trans (hg y)))
  have h := Nat.card_le_card_of_injective _ hinj
  rwa [Nat.card_eq_fintype_card,Fintype.card_coe,List.toFinset_card_of_nodup
    (List.nodup_dedup _)] at h

/-- Number of grade and edge headers, generator slots, incoming simplex
records and forest edges, candidate tests, and retained forest edges. -/
def visits (s : P) : ℕ :=
  1 + TowerSize.incoming s + generators A.basis + Nat.card (Entries A s) +
    Nat.card (Sent A s) + (A.order s).dedup.length + Nat.card (A.F.tree s)

theorem visits_bound (s : P) {n : ℕ} (hn : 1 ≤ n) (hg : generators A.basis ≤ n) :
    visits A s ≤ 4 * n * (1 + TowerSize.incoming s) := by
  have h₁ := entry_bound A s
  have h₂ := sent_bound A s
  have h₃ := test_bound A s
  have h₄ := A.F.size A.R.graded s
  rw [← generators_eq A.graphic] at h₄
  have h₅ := Nat.mul_le_mul_left (TowerSize.incoming s) hg
  have h₆ := Nat.mul_le_mul_left (TowerSize.incoming s) hn
  unfold visits
  nlinarith only [hn,hg,h₁,h₂,h₃,h₄,h₅,h₆, Nat.zero_le n]

end TopComb.TowerWork
