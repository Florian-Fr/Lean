module

public import TopComb.Connectivity.Join
public import PaperLib.AlgebraicTopology.SimplicialComplex.SimplicialQuotient
public import Mathlib.Algebra.Group.Action.Sigma

/-!
# Chessboard graphs for forbidden matchings

The two-column chessboard complex is connected when it has at least three rows. Its joins
provide the configuration spaces for the matching case of Hell's theorem, Theorem 3.3 of
arXiv:1710.09434.
-/

@[expose] public section

noncomputable section

open Finset TopologicalSpace

namespace TopComb

/-- The chessboard complex: a face uses each column and each row at most once. On the rows
`Fin (N + 1)` this is the complex `sigmaCx r N (fun _ => 0)` of `Spaces/Chessboard.lean`; here
the rows form an arbitrary type. -/
def chessboardCx (A : Type) (r : ℕ) : AbstractSimplicialComplex (Σ _ : A, Fin r) where
  faces := {σ | σ.Nonempty ∧
    (∀ v ∈ σ, ∀ w ∈ σ, v.1 = w.1 → v = w) ∧
    (∀ v ∈ σ, ∀ w ∈ σ, v.2 = w.2 → v = w)}
  isRelLowerSet_faces := by
    rintro σ ⟨hne, hcol, hrow⟩
    exact ⟨hne, fun τ hτσ hτ => ⟨hτ,
      fun v hv w hw => hcol v (hτσ hv) w (hτσ hw),
      fun v hv w hw => hrow v (hτσ hv) w (hτσ hw)⟩⟩
  singleton_mem v := by
    refine ⟨singleton_nonempty _, ?_, ?_⟩ <;>
      intro x hx y hy _ <;> simp only [mem_singleton] at hx hy <;> exact hx.trans hy.symm

theorem mem_chessboardCx_iff {A : Type} {r : ℕ} {σ : Finset (Σ _ : A, Fin r)} :
    σ ∈ chessboardCx A r ↔ σ.Nonempty ∧
      (∀ v ∈ σ, ∀ w ∈ σ, v.1 = w.1 → v = w) ∧
      (∀ v ∈ σ, ∀ w ∈ σ, v.2 = w.2 → v = w) := Iff.rfl

theorem pair_mem_chessboardCx {A : Type} [DecidableEq A] {r : ℕ} {a b : A} {i j : Fin r}
    (hab : a ≠ b) (hij : i ≠ j) :
    ({⟨a, i⟩, ⟨b, j⟩} : Finset (Σ _ : A, Fin r)) ∈ chessboardCx A r := by
  classical
  refine ⟨insert_nonempty .., ?_, ?_⟩
  · intro v hv w hw h
    simp only [mem_insert, mem_singleton] at hv hw
    rcases hv with rfl | rfl <;> rcases hw with rfl | rfl
    · rfl
    · exact (hab h).elim
    · exact (hab h.symm).elim
    · rfl
  · intro v hv w hw h
    simp only [mem_insert, mem_singleton] at hv hw
    rcases hv with rfl | rfl <;> rcases hw with rfl | rfl
    · rfl
    · exact (hij h).elim
    · exact (hij h.symm).elim
    · rfl

theorem exists_fin_ne_pair {r : ℕ} (hr : 3 ≤ r) (i j : Fin r) :
    ∃ k : Fin r, k ≠ i ∧ k ≠ j := by
  classical
  have hcard : ({i, j} : Finset (Fin r)).card < (univ : Finset (Fin r)).card := by
    have hle := card_insert_le i {j}
    simp only [card_singleton, card_univ, Fintype.card_fin] at hle ⊢
    omega
  obtain ⟨k, -, hk⟩ := exists_mem_notMem_of_card_lt_card hcard
  exact ⟨k, by simpa only [mem_insert, mem_singleton, not_or] using hk⟩

/-- The chessboard graph with at least two columns and three rows is connected. This is the
graph-connectivity ingredient in the matching case of Theorem 3.3 of arXiv:1710.09434. -/
theorem isConnBelow_one_chessboardCx {A : Type} [Finite A] [Nontrivial A] {r : ℕ}
    (hr : 3 ≤ r) : IsConnBelow 1 (chessboardCx A r).Realization := by
  classical
  have : Nonempty (Fin r) := ⟨⟨0, by omega⟩⟩
  have : Nonempty (Σ _ : A, Fin r) := ⟨⟨Classical.choice inferInstance, ⟨0, by omega⟩⟩⟩
  apply isConnBelow_one_of_connected_graph
  have hedge {a b : A} {i j : Fin r} (hab : a ≠ b) (hij : i ≠ j) :
      VertexComponents.ofVertex (chessboardCx A r) ⟨a, i⟩ =
        VertexComponents.ofVertex (chessboardCx A r) ⟨b, j⟩ :=
    Quot.sound (pair_mem_chessboardCx hab hij)
  have hsame : ∀ (a : A) (i j : Fin r),
      VertexComponents.ofVertex (chessboardCx A r) ⟨a, i⟩ =
        VertexComponents.ofVertex (chessboardCx A r) ⟨a, j⟩ := by
    intro a i j
    obtain ⟨b, hb⟩ := exists_ne a
    obtain ⟨k, hki, hkj⟩ := exists_fin_ne_pair hr i j
    exact (hedge hb.symm hki.symm).trans (hedge hb hkj)
  rintro ⟨a, i⟩ ⟨b, j⟩
  by_cases hab : a = b
  · subst b
    exact hsame a i j
  · obtain ⟨k, hki, -⟩ := exists_fin_ne_pair hr i i
    exact (hedge hab hki.symm).trans (hsame b k j)

/-- A chessboard complex on one or two columns contributes respectively zero or one to the
connectivity below. This is the factor estimate in Theorem 3.3 of arXiv:1710.09434. -/
theorem isConnBelow_chessboardCx {A : Type} [Fintype A] [Nonempty A] {r : ℕ}
    (hr : 3 ≤ r) (hA : Fintype.card A ≤ 2) :
    IsConnBelow (Fintype.card A - 1) (chessboardCx A r).Realization := by
  classical
  by_cases h : Fintype.card A ≤ 1
  · rw [Nat.sub_eq_zero_of_le h]
    obtain ⟨a⟩ := ‹Nonempty A›
    exact (isConnBelow_zero _).2 ⟨(chessboardCx A r).vertex ⟨a, ⟨0, by omega⟩⟩⟩
  · have : Nontrivial A := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
    rw [show Fintype.card A - 1 = 1 by omega]
    exact isConnBelow_one_chessboardCx hr

/-- Relabeling the rows acts simplicially on a chessboard complex. -/
instance chessboardCx_isSimplicialAction {A : Type} {r : ℕ} {G : Type*}
    [Group G] [MulAction G (Fin r)] : (chessboardCx A r).IsSimplicialAction G := by
  refine ⟨fun g σ hσ => ?_⟩
  refine ⟨hσ.1.map, ?_, ?_⟩
  · intro v hv w hw h
    obtain ⟨v', hv', rfl⟩ := mem_map.1 hv
    obtain ⟨w', hw', rfl⟩ := mem_map.1 hw
    exact congrArg (g • ·) (hσ.2.1 v' hv' w' hw' h)
  · intro v hv w hw h
    obtain ⟨v', hv', rfl⟩ := mem_map.1 hv
    obtain ⟨w', hw', rfl⟩ := mem_map.1 hw
    exact congrArg (g • ·) (hσ.2.2 v' hv' w' hw' (MulAction.injective g h))

end TopComb
