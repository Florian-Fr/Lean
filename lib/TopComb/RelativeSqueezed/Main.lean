module

public import TopComb.RelativeSqueezed.Antichain

/-!
# Relative squeezed balls and spheres

Theorem 3.1 and Lemma 3.14 of I. Novik and H. Zheng, arXiv:2104.04476.
-/

@[expose] public section

noncomputable section

open Finset TopComb.ManyNeighborly PreAbstractSimplicialComplex TopComb.StellarMoves
open PaperLib.PreAbstractSimplicialComplex

namespace TopComb.RelativeSqueezed

variable {n k : ℕ} {X Y Z T : Finset ℕ} {I J : Finset (Finset ℕ)}

variable {S S' : Finset (Finset ℕ)}

/-- **Theorem 3.1(1)**, PL ball and stackedness clauses. -/
theorem stacked (hs : Family n k S) (he : S.Nonempty) (hk : 1 ≤ k) (hn : 2*k ≤ n) :
    (ball n k S).IsCombinatorialBall (2*k-1) ∧
      ∀ T ∈ ball n k S, T.card ≤ k → T ∈ (ball n k S).pseudomanifoldBoundary (2*k-1) := by
  rw [hs.difference hk]
  exact (ideal_lower _ _ _).relative_ball (hs.nonempty he) hk hn

/-- **Theorem 3.1(2)**. The relative squeezed sphere determines the ball. -/
theorem determined (hs : Family n k S) (hs' : Family n k S')
    (he : S.Nonempty) (he' : S'.Nonempty) (hk : 1 ≤ k) (hn : 2*k ≤ n)
    (h : (ball n k S).pseudomanifoldBoundary (2*k-1) =
      (ball n k S').pseudomanifoldBoundary (2*k-1)) :
    ball n k S = ball n k S' := by
  rw [hs.difference hk,hs'.difference hk] at h ⊢
  exact same_boundary (ideal_lower _ _ _) (ideal_lower _ _ _) (hs.nonempty he)
    (hs'.nonempty he') hk hn h

theorem Family.wide (hs : Family n k S) (hn : 2*k ≤ n)
    (h : ∃ X ∈ S, Cap n k X) : Wide n k (ideal n k S) := by
  obtain ⟨X,hx,hc⟩ := h
  exact fun _ hy h₀ => mem_ideal.mpr ⟨hy,X,hx,cap_above hc (hs.tag _ hx) hy hn h₀⟩

/-- **Lemma 3.14**. Neighborliness on the specified set of labels. -/
theorem neighborly (hs : Family n k S) (hk : 1 ≤ k) (hn : 2*k ≤ n)
    (h : ∃ X ∈ S, Cap n k X) (ht : T ⊆ Icc 1 n) (hne : T.Nonempty) (hc : T.card ≤ k-1) :
    T ∈ ball n k S := by
  have hp := card_pos.mpr hne
  have he : S.Nonempty := let ⟨X,hx,_⟩ := h; ⟨X,hx⟩
  rw [hs.difference hk]
  exact (hs.wide hn h).neighbor (ideal_lower _ _ _) (hs.nonempty he) (by omega) hn ht hne hc

/-- **Theorem 3.1(1)**, vertex clause. The restriction `k ≥ 2` excludes the
single edge, whose vertex set can be smaller than the prescribed interval. -/
theorem vertices (hs : Family n k S) (hk : 2 ≤ k) (hn : 2*k ≤ n)
    (h : ∃ X ∈ S, Cap n k X) (v : ℕ) : {v} ∈ ball n k S ↔ v ∈ Icc 1 n := by
  constructor
  · rw [hs.difference (by omega)]
    intro hv
    obtain ⟨_,X,hx,hs'⟩ := mem_body.mp hv
    exact mem_Icc.mpr (ground ((ideal_lower _ _ _).tag _ (mem_layer.mp hx).1)
      (singleton_subset_iff.mp hs'))
  exact fun hv => neighborly hs (by omega) hn h (singleton_subset_iff.mpr hv)
    (singleton_nonempty _) (by simp; omega)

/-- The boundary in Definition 3.2 is a PL sphere. -/
theorem boundary_sphere (hs : Family n k S) (he : S.Nonempty) (hk : 1 ≤ k) (hn : 2*k ≤ n) :
    ((ball n k S).pseudomanifoldBoundary (2*k-1)).IsCombinatorialSphere (2*k-2) := by
  have hb := (stacked hs he hk hn).1
  have h := IsCombinatorialBall.isCombinatorialSphere_pseudomanifoldBoundary hb (by omega)
  exact h

end TopComb.RelativeSqueezed
