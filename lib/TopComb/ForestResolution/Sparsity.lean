module

public import TopComb.ForestResolution.RelRel

/-!
# Counting the columns and entries of RelRel

Every relation born at the current grade is in its forest, by minimality
of the first presentation. Each discarded edge therefore comes from a
predecessor forest. This gives the bound in §4.3 without reduction.
-/

@[expose] public section

noncomputable section

open CategoryTheory Module TopComb.PersistenceModules TopComb.PosetTowers
open scoped Classical

universe u

namespace TopComb.ForestResolution

variable {P : Type u} [PartialOrder P] {k : Type} [Field k]
variable {X Y Z : Diagram P k}
open TopComb.TowerBases

namespace Forest

variable {B : Grading Y} {p : Y ⟶ X} (F : Forest B p)
variable {s t : P} {i : B.Labels}

theorem coefficient_zero (hi : i ∉ F.tree s) (x : X.obj s) :
    B.columns.coord s i (F.solve s x) = 0 := by
  suffices h : Submodule.span k (unit B s '' F.tree s) ≤ LinearMap.ker (B.columns.coord s i) from
    LinearMap.mem_ker.mp (h (F.supported s x))
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨j,hj,rfl⟩
  apply LinearMap.mem_ker.mpr
  rw [unit]
  split
  · rename_i h
    by_cases ha : B.birth i ≤ s
    · rw [B.columns.coord_of_mem ha]
      change (B.columns.basis s).coord ⟨i,ha⟩ (B.columns.basis s ⟨j,h⟩) = _
      rw [Basis.coord_apply,Basis.repr_self,Finsupp.single_apply]
      split
      · rename_i he
        exact (hi ((show j = i from congrArg Subtype.val he) ▸ hj)).elim
      rfl
    rw [B.columns.coord_of_notMem ha,LinearMap.zero_apply]
  · exact map_zero _

variable [Finite P]

theorem retained (hk : LinearMap.ker (p.app s).hom ≤ rad Y s) (hi : B.birth i = s) :
    i ∈ F.tree s := by
  by_contra hn
  have hz := LinearMap.mem_ker.mp (coord_rad B i hi (hk (F.project_mem s (unit B s i))))
  rw [project_eq,map_sub,F.coefficient_zero hn,sub_zero,B.columns.coord_of_mem hi.le,
    unit_eq B hi.le] at hz
  change (B.columns.basis s).coord ⟨i,hi.le⟩ (B.columns.basis s ⟨i,hi.le⟩) = 0 at hz
  rw [Basis.coord_apply,Basis.repr_self,Finsupp.single_eq_same] at hz
  exact one_ne_zero hz

/-- Fundamental cycles have support in the tree plus the chord. -/
theorem support_cycle (s : P) (e : F.chords s) (i : B.Labels)
    (hi : i ∉ insert e.val (F.tree s)) :
    B.columns.coord s i (F.cycle s e).val = 0 := by
  have hn : i ≠ e.val ∧ i ∉ F.tree s := by simpa using hi
  change B.columns.coord s i (F.project s (unit B s e.val)) = 0
  have he := F.present e.property.1
  rw [project_eq,map_sub,F.coefficient_zero hn.2,sub_zero,unit_eq B he]
  by_cases ha : B.birth i ≤ s
  · rw [B.columns.coord_of_mem ha]
    change (B.columns.basis s).coord ⟨i,ha⟩ (B.columns.basis s ⟨e.val,he⟩) = _
    rw [Basis.coord_apply,Basis.repr_self,Finsupp.single_apply]
    split
    · rename_i h
      exact (hn.1 (congrArg Subtype.val h).symm).elim
    rfl
  rw [B.columns.coord_of_notMem ha,LinearMap.zero_apply]

theorem chords_bound (A : Grading X) (s : P) (hk : LinearMap.ker (p.app s).hom ≤ rad Y s) :
    Nat.card (F.chords s) ≤ TowerSize.incoming s * Nat.card A.Labels := by
  have := B.finite
  let I := {t : P // t ⋖ s}
  let _ := Fintype.ofFinite I
  let _ := fun t : I => Fintype.ofFinite (F.tree t.val)
  let J := Σ t : I, F.tree t.val
  have he (x : F.chords s) : ∃ a : J, a.2.val = x.val := by
    rcases x.property.1 with hb | ⟨t,ht,hx⟩
    · exact (x.property.2 (F.retained hk hb)).elim
    exact ⟨⟨⟨t,ht⟩,x.val,hx⟩,rfl⟩
  choose a ha using he
  have hinj : Function.Injective a := by
    intro x y h
    exact Subtype.ext ((ha x).symm.trans (h.symm ▸ ha y))
  refine (Nat.card_le_card_of_injective a hinj).trans ?_
  unfold J
  rw [Nat.card_sigma]
  refine (Finset.sum_le_sum fun i _ => F.size A i.val).trans ?_
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]
  exact le_rfl

/-- Theorem 25(2) for the unreduced output, with constant one. -/
theorem relRel_bound (A : Grading X) (hk : ∀ s, LinearMap.ker (p.app s).hom ≤ rad Y s) :
    Nat.card F.grade.Labels ≤ Nat.card A.Labels * TowerSize.edges P := by
  have := B.finite
  let _ := Fintype.ofFinite P
  change Nat.card (Σ s, F.chords s) ≤ _
  rw [Nat.card_sigma]
  refine (Finset.sum_le_sum fun i _ => F.chords_bound A i (hk i)).trans ?_
  rw [← Finset.sum_mul, TowerSize.sum_incoming, mul_comm]

end Forest

end TopComb.ForestResolution
