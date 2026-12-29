module

public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Data.Fintype.Powerset

/-! # Corridors of pure complexes, arXiv:1603.06238 -/

@[expose] public section
noncomputable section
namespace TopComb.Corridor
open Finset SimpleGraph

variable {V : Type} [DecidableEq V] {d L : ℕ}

/-- Two facets have a common ridge. Equality is permitted. -/
def Touch (A B : Finset V) : Prop :=
  ∃ a ∈ A, ∃ b ∈ B, A.erase a = B.erase b

theorem Touch.symm {A B : Finset V} (h : Touch A B) : Touch B A := by
  obtain ⟨a,ha,b,hb,he⟩ := h
  exact ⟨b,hb,a,ha,he.symm⟩

theorem touch_of_subset {A B : Finset V} {a : V} (ha : a ∈ A) (hc : #A = #B)
    (h : A.erase a ⊆ B) : Touch A B := by
  obtain ⟨b,hb,he⟩ := exists_eq_insert_iff.mpr ⟨h, by
    rw [card_erase_add_one ha,hc]⟩
  subst B
  exact ⟨a,ha,b,mem_insert_self ..,(erase_insert hb).symm⟩

/-- A pure family of facets of cardinality `d`, using the entire vertex set. -/
def Pure (K : Set (Finset V)) (d : ℕ) : Prop :=
  (∀ A ∈ K, #A = d) ∧ ∀ v : V, ∃ A ∈ K, v ∈ A

/-- The dual graph of a family of facets. -/
def dual (K : Set (Finset V)) : SimpleGraph K where
  Adj A B := A ≠ B ∧ Touch A.val B.val
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- A strongly connected pure complex with exactly two facets at each ridge. -/
def Closed (K : Set (Finset V)) (d : ℕ) : Prop :=
  Pure K d ∧ (dual K).Connected ∧
    ∀ A ∈ K, ∀ x ∈ A, ∃! B, B ∈ K ∧ B ≠ A ∧ A.erase x ⊆ B

/-- A path in the Johnson graph with no chords. -/
structure Path (F : ℕ → Finset V) (d L : ℕ) : Prop where
  size : ∀ i ≤ L, #(F i) = d
  step : ∀ i < L, F i ≠ F (i+1) ∧ Touch (F i) (F (i+1))
  far : ∀ i j, i+1 < j → j ≤ L → ¬ Touch (F i) (F j)

variable {K : Set (Finset V)}

theorem reachable {A B : K} (h : Touch A.val B.val) : (dual K).Reachable A B := by
  by_cases he : A = B
  · subst B; exact .rfl
  · exact Adj.reachable (G := dual K) ⟨he,h⟩

/-- Lower bound from a height changing by at most one along every edge. -/
theorem diam_ge [Fintype V] (hc : (dual K).Connected) (g : K → ℕ)
    (h : ∀ A B, (dual K).Adj A B → g B ≤ g A + 1)
    (A B : K) (ha : g A = 0) (hb : g B = L) : L ≤ (dual K).diam := by
  have : Nonempty K := ⟨A⟩
  have aux {U W : K} (p : (dual K).Walk U W) : g W ≤ g U + p.length := by
    induction p with
    | nil => simp
    | cons hadj q ih =>
      rw [Walk.length_cons]
      have := h _ _ hadj
      omega
  obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist A B
  have := aux p
  rw [ha,hb,zero_add,hp] at this
  exact this.trans (dist_le_diam (connected_iff_ediam_ne_top.mp hc))

/-- A shortest path between two farthest facets is a corridor. -/
theorem extract (hc : (dual K).Connected) (hs : ∀ A ∈ K, #A = d) :
    ∃ F : ℕ → Finset V, Path F d (dual K).diam := by
  have := hc.nonempty
  obtain ⟨u,v,hv⟩ := (dual K).exists_dist_eq_diam
  obtain ⟨p,hp⟩ := hc.exists_walk_length_eq_dist u v
  rw [← hv, ← hp]
  refine ⟨fun i => (p.getVert i).val, fun i _ => hs _ (p.getVert i).property, ?_, ?_⟩
  · intro i hi
    have ht : (dual K).Adj (p.getVert i) (p.getVert (i+1)) := p.adj_getVert_succ hi
    exact ⟨fun h => ht.1 (Subtype.ext h),ht.2⟩
  · intro i j hij hj h
    have hl : (dual K).dist (p.getVert i) (p.getVert j) ≤ 1 := by
      by_cases he : p.getVert i = p.getVert j
      · simp [he]
      exact (dist_eq_one_iff_adj.mpr (show (dual K).Adj _ _ from ⟨he,h⟩)).le
    have h₁ := dist_le (p.take i)
    have h₂ := dist_le (p.drop j)
    rw [Walk.take_length] at h₁
    rw [Walk.drop_length] at h₂
    have h₃ := hc.dist_triangle (u := u) (v := p.getVert i) (w := p.getVert j)
    have h₄ := hc.dist_triangle (u := u) (v := p.getVert j) (w := v)
    omega

end TopComb.Corridor
