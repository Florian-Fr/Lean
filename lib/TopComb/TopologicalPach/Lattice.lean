module

public import TopComb.TopologicalPach.Flats
public import TopComb.TopologicalPach.Pach

/-! # The incidence bound for a graded lattice, Theorem 2.1 of arXiv:1610.05053 -/

@[expose] public section
noncomputable section
namespace TopComb.TopologicalPach
open Finset
open scoped Classical

variable {P : Type} [SemilatticeSup P] [BoundedOrder P] {d n m : ℕ}

/-- The topological Pach number admits a box whose labels in every common
proper principal ideal are blocked by at most `d` points. -/
theorem pach_blocks [NeZero n] [Finite P] {rk : P → ℕ} (hrk : StrictMono rk)
    (hb : rk ⊥ = 0) (ht : rk ⊤ = d+1) (a : Vert d n → P) (ha : ∀ v, a v ≠ ⊥) :
    ∃ (v : Fin (d+1) → Fin (number d n) → Fin n) (T : Finset (Vert d n)),
      (∀ i, Function.Injective (v i)) ∧ #T ≤ d ∧
      ∀ c : P, c ≠ ⊤ → (∀ i, ∃ j, a (i, v i j) ≤ c) → ∃ w ∈ T, a w ≤ c := by
  obtain ⟨f, hf, hu⟩ := ideal_map hrk hb ht (complex d n) a ha
  obtain ⟨u, v, hv, hm⟩ := guaranteed_number d f hf
  obtain ⟨T, hT, he⟩ := hu u
  refine ⟨v, T, hv, hT, fun c hc h => ?_⟩
  choose g hg using h
  obtain ⟨x, hsub, hx⟩ := (mem_filter.mp (mem_boxArrays.mp hm g)).2
  apply he c hc x hx
  rintro ⟨i,j⟩ hij
  have heq : v i (g i) = j := mem_transversal.mp (hsub hij)
  subst j
  exact hg i

/-- If a sample hitting each group must hit the blocking set, the largest
number of misses in one group bounds the size of the sample space. -/
theorem blocking_count {X : Type} (C : Finset X) (B : Vert d n → Finset X)
    (v : Fin (d+1) → Fin m → Fin n) (T : Finset (Vert d n)) {b : ℕ}
    (hB : ∀ w, #(B w) ≤ b)
    (hh : ∀ x ∈ C, (∀ i, ∃ j, x ∈ B (i, v i j)) → ∃ w ∈ T, x ∈ B w) :
    ∃ i, #C ≤ #T * b + (d+1) * #{x ∈ C | ∀ j, x ∉ B (i, v i j)} := by
  let M (i) := {x ∈ C | ∀ j, x ∉ B (i, v i j)}
  obtain ⟨i, _, hi⟩ := exists_max_image univ (fun i => #(M i)) univ_nonempty
  refine ⟨i, ?_⟩
  have hs : C ⊆ T.biUnion B ∪ univ.biUnion M := by
    intro x hx
    by_cases h : ∀ i, ∃ j, x ∈ B (i, v i j)
    · exact mem_union_left _ (mem_biUnion.mpr (hh x hx h))
    push Not at h
    obtain ⟨k, hk⟩ := h
    exact mem_union_right _ (mem_biUnion.mpr ⟨k, mem_univ _, mem_filter.mpr ⟨hx, hk⟩⟩)
  apply (card_le_card hs).trans
  refine card_union_le _ _ |>.trans (Nat.add_le_add
    (card_biUnion_le_card_mul _ _ _ (fun w _ => hB w)) ?_)
  simpa using card_biUnion_le_card_mul univ M #(M i) hi

/-- Members of `C` above some member of `S`. -/
def neighbors (C S : Finset P) : Finset P := {c ∈ C | ∃ a ∈ S, a ≤ c}

/-- **Theorem 2.1** of arXiv:1610.05053, with witnesses for the two extrema
and after multiplication by `d+1`. Here `A` and `C` can be any sets at ranks
`1` and `d`, respectively. -/
theorem lattice_bound [Finite P] [NeZero n] {rk : P → ℕ} (hrk : StrictMono rk)
    (hb : rk ⊥ = 0) (ht : rk ⊤ = d+1) (A C : Finset P)
    (ha : ∀ a ∈ A, rk a = 1) (hc : ∀ c ∈ C, rk c = d) (hn : n * (d+1) ≤ #A) :
    ∃ S ⊆ A, #S = number d n ∧ ∃ a ∈ A,
      (d+1) * #(neighbors C S) ≤ d * (#(neighbors C {a}) + #C) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Vert d n) (β := A)
    (by simpa [Vert, Fintype.card_prod, mul_comm] using hn)
  let a (w) := (e w).val
  have hA (w) : a w ∈ A := (e w).property
  obtain ⟨v, T, hv, hT, h⟩ := pach_blocks hrk hb ht a (fun w he => by
    have h₁ := ha _ (hA w)
    rw [he, hb] at h₁
    contradiction)
  obtain ⟨z,hz,hmax⟩ := exists_max_image A (fun z => #(neighbors C {z})) ⟨_, hA (0,0)⟩
  obtain ⟨i, hi⟩ := blocking_count C (fun w => neighbors C {a w}) v T
    (fun w => hmax _ (hA w)) fun c hcc hhit => by
      have he : c ≠ ⊤ := fun e => by have := hc c hcc; rw [e, ht] at this; omega
      simp [neighbors, hcc] at hhit ⊢
      simpa using h c he hhit
  let b (j) := a (i, v i j)
  let S := univ.image b
  refine ⟨S, ?_, ?_, z, hz, ?_⟩
  · exact image_subset_iff.mpr fun j _ => hA _
  · have inj : Function.Injective b := fun j k he =>
      hv i (congrArg Prod.snd (e.injective (Subtype.ext he)))
    simp [S, card_image_of_injective _ inj]
  have heq : {x ∈ C | ∀ j, x ∉ neighbors C {a (i, v i j)}} = C \ neighbors C S := by
    ext x
    by_cases hx : x ∈ C <;> simp [neighbors, S, b, hx]
  have hs : neighbors C S ⊆ C := filter_subset _ _
  rw [heq, card_sdiff_of_subset hs] at hi
  have hle := Nat.mul_le_mul_right #(neighbors C {z}) hT
  rw [Nat.mul_sub_left_distrib] at hi
  have := Nat.mul_le_mul_left (d+1) (card_le_card hs)
  rw [Nat.mul_add, Nat.add_mul, one_mul]
  rw [Nat.add_mul, one_mul, Nat.add_mul, one_mul] at hi this
  omega

end TopComb.TopologicalPach
