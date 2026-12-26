module

public import TopComb.Leray.JoinNumber
public import TopComb.Leray.TopologicalHelly

/-!
# Examples: Leray numbers of simplices and their boundaries

* `TopComb.Examples.lerayNumber_simplex`: a simplex has Leray number `0`;
* `TopComb.Examples.lerayNumber_boundary_simplex`: the boundary of the simplex with `n + 1` vertices
  has Leray number `n`; it is a sphere of dimension `n - 1`;
* `TopComb.Examples.lerayNumber_join_boundary_simplex`: the join of the boundaries of simplices with
  `m + 1` and `n + 1` vertices, a sphere of dimension `m + n - 1`, has Leray number `m + n`;
* `TopComb.Examples.iInter_Ioo_nonempty`: finitely many open intervals that meet pairwise have a
  common point, as the case `d = 1` of the topological Helly theorem.
-/

@[expose] public section

open Finset TopComb.Leray

namespace TopComb.Examples

variable {α β : Type*} [LinearOrder α] [LinearOrder β]

/-- A simplex has Leray number `0`. -/
theorem lerayNumber_simplex (R : Type*) [CommRing R] (τ : Finset α) :
    lerayNumber R {ρ : Finset α | ρ ⊆ τ} = 0 :=
  le_antisymm (by
    exact_mod_cast ((isCollapsible_simplex 0 τ).isLeray (R := R)
      fun _ _ hba ha => hba.trans ha).lerayNumber_le) zero_le

theorem isLowerSet_ne_univ {γ : Type*} [Fintype γ] :
    IsLowerSet {ρ : Finset γ | ρ ≠ univ} := fun _ _ hba ha hb =>
  ha (eq_univ_of_forall fun x => hba (hb ▸ mem_univ x))

/-- The boundary of the simplex with `n + 1` vertices has Leray number `n`. -/
theorem lerayNumber_boundary_simplex (R : Type*) [CommRing R] [Nontrivial R] [Fintype α] {n : ℕ}
    (hn : Fintype.card α = n + 1) : lerayNumber R {ρ : Finset α | ρ ≠ univ} = n := by
  refine le_antisymm (lerayNumber_le_iff.2 (isLeray_of_card_le fun s hs => ?_)) ?_
  · have := (card_lt_iff_ne_univ s).2 hs
    omega
  · refine le_iInf₂ fun d hd => ?_
    by_contra hlt
    have hlt' : d < n := by exact_mod_cast not_le.1 hlt
    -- by the Helly property the full set of vertices would be a face
    refine hd.mem_of_forall_card_le (W := univ) (fun s _ hs => ?_) rfl
    rintro rfl
    rw [card_univ, hn] at hs
    omega

/-- The join of the boundaries of the simplices with `m + 1` and `n + 1` vertices has Leray number
`m + n`. -/
theorem lerayNumber_join_boundary_simplex (K : Type*) [Field K] [Fintype α] [Fintype β] {m n : ℕ}
    (hm : Fintype.card α = m + 1) (hn : Fintype.card β = n + 1) :
    lerayNumber K (join {ρ : Finset α | ρ ≠ univ} {ρ : Finset β | ρ ≠ univ}) = m + n := by
  have hα : Nonempty α := Fintype.card_pos_iff.1 (by omega)
  have hβ : Nonempty β := Fintype.card_pos_iff.1 (by omega)
  rw [lerayNumber_join isLowerSet_ne_univ isLowerSet_ne_univ
    ⟨∅, univ_nonempty.ne_empty.symm⟩ ⟨∅, univ_nonempty.ne_empty.symm⟩,
    lerayNumber_boundary_simplex K hm, lerayNumber_boundary_simplex K hn]

/-- Finitely many open intervals such that every two of them meet have a common point. -/
theorem iInter_Ioo_nonempty {ι : Type*} [Finite ι] (a b : ι → ℝ)
    (h : ∀ i j, (Set.Ioo (a i) (b i) ∩ Set.Ioo (a j) (b j)).Nonempty) :
    (⋂ i, Set.Ioo (a i) (b i)).Nonempty := by
  classical
  refine topological_helly (fun i => isOpen_Ioo) (fun s _ hs =>
    (convex_iInter₂ (𝕜 := ℝ) fun i _ => convex_Ioo (a i) (b i)).contractibleSpace hs) fun s hs => ?_
  rw [Module.finrank_self] at hs
  -- a set with at most two elements is contained in `{i, j}`
  rcases s.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
  · exact ⟨0, by simp⟩
  have h1 : #(s.erase i) ≤ 1 := by rw [card_erase_of_mem hi]; omega
  obtain ⟨j, hj⟩ : ∃ j, s.erase i ⊆ {j} := by
    rcases (s.erase i).eq_empty_or_nonempty with h2 | ⟨j, hj⟩
    · exact ⟨i, h2 ▸ empty_subset _⟩
    · exact ⟨j, fun x hx => mem_singleton.2 (card_le_one.1 h1 x hx j hj)⟩
  obtain ⟨x, hxi, hxj⟩ := h i j
  refine ⟨x, Set.mem_iInter₂.2 fun k hk => ?_⟩
  by_cases hki : k = i
  · exact hki ▸ hxi
  · exact mem_singleton.1 (hj (mem_erase.2 ⟨hki, hk⟩)) ▸ hxj

end TopComb.Examples
