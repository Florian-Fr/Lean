module

public import TopComb.TowerBases.Domination
public import TopComb.TowerBases.Scan

/-!
# Minimality by numbers of elementary summands

Definitions 13–15 and Proposition 16 of arXiv:2505.08755 through term two.
The cover criterion implies comparison inequalities with every other
partial resolution. The inequalities hold at each birth grade separately.
-/

@[expose] public section

noncomputable section

open CategoryTheory Module TopComb.PersistenceModules TopComb.PosetTowers
open scoped Classical

universe u

namespace TopComb.TowerBases

variable {P : Type u} [PartialOrder P] {k : Type} [Field k]
variable {X Y Z : Diagram P k}

theorem count_le (A : Grading X) (B : Grading Y) {f : X ⟶ Y} (h : Onto f) (s : P) :
    Nat.card {i // B.birth i = s} ≤ Nat.card {i // A.birth i = s} := by
  have := A.finite
  let _ := Fintype.ofFinite {i // A.birth i = s}
  have ht := finrank_range_le_card (R := k) (birthVector f A s)
  change finrank k (Submodule.span k (Set.range (birthVector f A s))) ≤ _ at ht
  rw [top_unique (birth_span h A s),finrank_top] at ht
  rw [label_count B, Nat.card_eq_fintype_card]
  exact ht

theorem total_le (A : Grading X) (B : Grading Y) {f : X ⟶ Y} (h : Onto f) [Finite P] :
    Nat.card B.Labels ≤ Nat.card A.Labels := by
  have := A.finite
  have := B.finite
  let _ := Fintype.ofFinite P
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv B.birth),
    ← Nat.card_congr (Equiv.sigmaFiberEquiv A.birth),Nat.card_sigma,Nat.card_sigma]
  exact Finset.sum_le_sum fun s _ => count_le A B h s

variable [Finite P] {R S : Resolution X}

theorem Minimal.onto (h : Minimal R) (W : Over S R) :
    Onto W.a ∧ Onto W.b ∧ Onto W.c := by
  obtain ⟨U⟩ := over R S
  let F := U.thenMap W
  obtain ⟨u,v,hu,hv,hw⟩ := homotopy F
  have hp (s : P) (x : R.R.obj s) : (R.p.app s).hom x ∈ rad R.G s :=
    h.1 s (LinearMap.mem_ker.mpr (R.first.zero s x))
  have hq (s : P) (x : R.RR.obj s) : (R.q.app s).hom x ∈ rad R.R s :=
    h.2.1 s (LinearMap.mem_ker.mpr (R.second.zero s x))
  refine ⟨onto_mod _ fun s x => ⟨(U.a.app s).hom x,?_⟩,
    onto_mod _ fun s x => ⟨(U.b.app s).hom x,?_⟩,
    onto_mod _ fun s x => ⟨(U.c.app s).hom x,?_⟩⟩
  · change (F.a.app s).hom x - x ∈ _
    rw [← hu]
    exact hp s _
  · change (F.b.app s).hom x - x ∈ _
    have hx := (rad R.R s).add_mem (hq s ((v.app s).hom x)) (preserves_rad u s (hp s x))
    rwa [hv,sub_add_cancel] at hx
  · change (F.c.app s).hom x - x ∈ _
    have hx := (rad R.RR s).add_mem (h.2.2 s (hw s x)) (preserves_rad v s (hq s x))
    rwa [sub_add_cancel] at hx

/-- The graded Betti numbers at any specified birth grade are minimal. -/
theorem Minimal.graded_le (h : Minimal R) (S : Resolution X) (s : P) :
    Nat.card {i // R.graded.birth i = s} ≤ Nat.card {i // S.graded.birth i = s} ∧
    Nat.card {i // R.rel.birth i = s} ≤ Nat.card {i // S.rel.birth i = s} ∧
    Nat.card {i // R.syz.birth i = s} ≤ Nat.card {i // S.syz.birth i = s} := by
  obtain ⟨W⟩ := over S R
  obtain ⟨a,b,c⟩ := h.onto W
  exact ⟨count_le _ _ a s,count_le _ _ b s,count_le _ _ c s⟩

/-- Minimal numbers of summands as in Definition 13. -/
theorem Minimal.summands (h : Minimal R) (S : Resolution X) :
    Nat.card R.graded.Labels ≤ Nat.card S.graded.Labels ∧
    Nat.card R.rel.Labels ≤ Nat.card S.rel.Labels ∧
    Nat.card R.syz.Labels ≤ Nat.card S.syz.Labels := by
  obtain ⟨W⟩ := over S R
  obtain ⟨a,b,c⟩ := h.onto W
  exact ⟨total_le _ _ a,total_le _ _ b,total_le _ _ c⟩

end TopComb.TowerBases
