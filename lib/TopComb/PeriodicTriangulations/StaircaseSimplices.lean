module

public import TopComb.PeriodicTriangulations.Standard
public import Mathlib.Data.Fin.Tuple.Sort

/-!
# The simplices of the standard triangulation as faces of staircase simplices

In the standard triangulation of `ℝⁿ` each unit cube `v + [0, 1]ⁿ`, `v ∈ ℤⁿ`, is divided into `n!`
simplices, one for each permutation `π` of the coordinates, with the vertices
`v, v + e_{π(1)}, v + e_{π(1)} + e_{π(2)}, …, v + e_{π(1)} + ⋯ + e_{π(n)}`
(`staircaseVertex v π`). The simplices of the complex `standardTriangulation n`, which is defined by
a condition on pairs of vertices, are exactly the nonempty faces of these simplices
(`mem_standardTriangulation_iff_exists_staircase`).
-/

@[expose] public section

noncomputable section

open Finset

namespace TopComb.PeriodicTriangulations

variable {n : ℕ}

/-- The vertices `v + e_{π(1)} + ⋯ + e_{π(k)}`, `0 ≤ k ≤ n`, of a staircase simplex. -/
def staircaseVertex (v : Fin n → ℤ) (π : Equiv.Perm (Fin n)) (k : Fin (n + 1)) : Fin n → ℤ :=
  v + ∑ j with j.castSucc < k, Pi.single (π j) 1

theorem staircaseVertex_apply (v : Fin n → ℤ) (π : Equiv.Perm (Fin n)) (k : Fin (n + 1))
    (i : Fin n) : staircaseVertex v π k i = v i + if (π.symm i).castSucc < k then 1 else 0 := by
  rw [staircaseVertex, Pi.add_apply, Finset.sum_apply]
  congr 1
  have : ∀ j, (Pi.single (π j) 1 : Fin n → ℤ) i = if π.symm i = j then 1 else 0 := fun j => by
    rw [Pi.single_apply]
    exact if_congr (by rw [Equiv.symm_apply_eq]) rfl rfl
  simp_rw [this]
  rw [sum_ite_eq]
  simp

theorem staircaseVertex_le {v : Fin n → ℤ} {π : Equiv.Perm (Fin n)} {k l : Fin (n + 1)}
    (h : k ≤ l) : staircaseVertex v π k ≤ staircaseVertex v π l ∧
      staircaseVertex v π l ≤ staircaseVertex v π k + 1 := by
  simp only [Pi.le_def, Pi.add_apply, Pi.one_apply, staircaseVertex_apply, ← forall_and]
  intro i
  have : (π.symm i).castSucc < k → (π.symm i).castSucc < l := fun h' => h'.trans_le h
  split_ifs <;> omega

/-- A staircase simplex has `n + 1` different vertices. -/
theorem injective_staircaseVertex (v : Fin n → ℤ) (π : Equiv.Perm (Fin n)) :
    Function.Injective (staircaseVertex v π) := by
  have key : ∀ k l : Fin (n + 1), k < l → staircaseVertex v π k ≠ staircaseVertex v π l := by
    intro k l hkl h
    have hk : k.val < n := by have := l.isLt; have : k.val < l.val := hkl; omega
    have h' := congrFun h (π ⟨k, hk⟩)
    rw [staircaseVertex_apply, staircaseVertex_apply, Equiv.symm_apply_apply] at h'
    have h₁ : ¬ (⟨k, hk⟩ : Fin n).castSucc < k := lt_irrefl _
    have h₂ : (⟨k, hk⟩ : Fin n).castSucc < l := hkl
    rw [ite_eq_right h₁, ite_eq_left h₂] at h'
    omega
  intro k l h
  rcases lt_trichotomy k l with hkl | hkl | hkl
  exacts [absurd h (key k l hkl), hkl, absurd h.symm (key l k hkl)]

/-- An initial segment of `Fin n` is determined by its number of elements. -/
theorem mem_iff_lt_card_of_isLowerSet {J : Finset (Fin n)} (hJ : ∀ i j, i ≤ j → j ∈ J → i ∈ J)
    (j : Fin n) : j ∈ J ↔ j.val < #J := by
  constructor
  · intro hj
    have := card_le_card (fun i hi => hJ i j (Finset.mem_Iic.1 hi) hj : Finset.Iic j ⊆ J)
    rw [Fin.card_Iic] at this
    omega
  · intro hj
    by_contra hj'
    have : J ⊆ Finset.Iio j := fun i hi => Finset.mem_Iio.2 (not_le.1 fun h => hj' (hJ j i h hi))
    have := card_le_card this
    rw [Fin.card_Iio] at this
    omega

/-- **The simplices of the standard triangulation are the nonempty faces of the staircase
simplices** `[v, v + e_{π(1)}, …, v + e_{π(1)} + ⋯ + e_{π(n)}]`, where `v ∈ ℤⁿ` and `π` is a
permutation. This is the description of the standard triangulation in Section 3 of
arXiv:2509.22333. -/
theorem mem_standardTriangulation_iff_exists_staircase {s : Finset (Fin n → ℤ)} :
    s ∈ standardTriangulation n ↔
      s.Nonempty ∧ ∃ v π, s ⊆ univ.image (staircaseVertex v π) := by
  constructor
  · intro hs
    refine ⟨hs.1, ?_⟩
    obtain ⟨v, hv, hmin⟩ := s.exists_minimal hs.1
    have hle : ∀ u ∈ s, v ≤ u := fun u hu => (le_total_of_mem hs hv hu).elim id fun h => hmin hu h
    have hval : ∀ u ∈ s, ∀ i, u i = v i ∨ u i = v i + 1 := fun u hu i => by
      have : v i ≤ u i := hle u hu i
      have := sub_le_one hs hu hv i
      omega
    let f : Fin n → ℕ := fun i => #{u ∈ s | u i = v i + 1}
    -- the sets of the points with large `i`-th coordinate are nested
    have hf : ∀ u ∈ s, ∀ i j, u i = v i + 1 → f i ≤ f j → u j = v j + 1 := by
      intro u hu i j hi hij
      by_contra hj
      have hj' : u j = v j := (hval u hu j).resolve_right hj
      refine absurd hij (not_le.2 (card_lt_card ⟨fun w hw => ?_, fun h => ?_⟩))
      · obtain ⟨hws, hwj⟩ := mem_filter.1 hw
        refine mem_filter.2 ⟨hws, ?_⟩
        rcases le_total_of_mem hs hu hws with h | h
        · have : u i ≤ w i := h i
          rcases hval w hws i with h' | h' <;> omega
        · have : w j ≤ u j := h j
          omega
      · exact hj (mem_filter.1 (h (mem_filter.2 ⟨hu, hi⟩))).2
    let g : Fin n → ℕᵒᵈ := fun i => OrderDual.toDual (f i)
    let π := Tuple.sort g
    have hπ : ∀ i j, i ≤ j → f (π j) ≤ f (π i) := fun i j hij => Tuple.monotone_sort g hij
    refine ⟨v, π, fun u hu => mem_image.2 ?_⟩
    let J : Finset (Fin n) := {j | u (π j) = v (π j) + 1}
    have hJ : ∀ j, j ∈ J ↔ u (π j) = v (π j) + 1 := fun j => by simp [J]
    have hlow : ∀ i j, i ≤ j → j ∈ J → i ∈ J := fun i j hij hj =>
      (hJ i).2 (hf u hu (π j) (π i) ((hJ j).1 hj) (hπ i j hij))
    have hcard : #J < n + 1 := Nat.lt_succ_of_le ((card_le_univ J).trans_eq (Fintype.card_fin n))
    refine ⟨⟨#J, hcard⟩, mem_univ _, funext fun i => ?_⟩
    have h₁ := mem_iff_lt_card_of_isLowerSet hlow (π.symm i)
    rw [hJ, Equiv.apply_symm_apply] at h₁
    rw [staircaseVertex_apply]
    have h₂ : (π.symm i).castSucc < (⟨#J, hcard⟩ : Fin (n + 1)) ↔ u i = v i + 1 := h₁.symm
    rcases hval u hu i with h | h
    · rw [ite_eq_right fun h' => by have := h₂.1 h'; omega, h, add_zero]
    · rw [ite_eq_left (h₂.2 h), h]
  · rintro ⟨hne, v, π, hs⟩
    refine ⟨hne, fun u hu w hw => ?_⟩
    obtain ⟨k, -, rfl⟩ := mem_image.1 (hs hu)
    obtain ⟨l, -, rfl⟩ := mem_image.1 (hs hw)
    exact (le_total k l).imp staircaseVertex_le staircaseVertex_le

end TopComb.PeriodicTriangulations
