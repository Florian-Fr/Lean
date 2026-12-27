module

public import TopComb.ConfigurationCohomology.ForestPartition
public import TopComb.PartitionLatticeRepresentation.ForestSpan

/-!
# Forests with the greatest number of edges in the blocks of a partition

Let `π` be a partition of `{0, …, n - 1}` with `j` blocks. A forest in the sense of
`TopComb.ConfigurationCohomology.Forest` is a function `g` with `i ≤ g i` such that `g i` lies in
the block of `i`; the edges are the pairs `i`, `g i` with `g i ≠ i`. A forest has at most `n - j`
edges, and it has `n - j` edges if and only if `g i ≠ i` for every `i` that is not the greatest
element of its block.

## Main results

* `edgeCount_eq_iff`: the characterization of the forests with `n - j` edges.
* `natCard_topForest`: their number is `∏ (|B| - 1)!`, where `B` runs through the blocks.
* `blockProd_mem_pathSpan`: for elements `α i j` with the relations `IsArnoldSystem`, the product
  over the edges in one block is a combination of the products along paths through the block.
-/

@[expose] public section

noncomputable section

open Finset TopComb.ConfigurationCohomology
open scoped Nat

namespace TopComb.PartitionRep

variable {n : ℕ} (σ : Setoid (Fin n))

/-- The condition on the value `j = g i` for a forest `g` with the greatest number of edges: `j` is
an element of the block of `i` with `i ≤ j`, and `j = i` only if `i` is the greatest element. -/
def TopEdge (i j : Fin n) : Prop := σ i j ∧ i ≤ j ∧ (j = i → ∀ k, σ i k → k ≤ i)

theorem card_greatest : Nat.card {i : Fin n // ∀ k, σ i k → k ≤ i} = Nat.card (Quotient σ) := by
  classical
  refine Nat.card_congr (Equiv.ofBijective (fun i => Quotient.mk σ i.1)
    ⟨fun i j h => ?_, fun q => ?_⟩)
  · have h := Quotient.exact h
    exact Subtype.ext (le_antisymm (j.2 _ (σ.symm h)) (i.2 _ h))
  · induction q using Quotient.inductionOn with
    | h i =>
      obtain ⟨m, hm, hmax⟩ := (univ.filter fun k => σ i k).exists_max_image id
        ⟨i, mem_filter.2 ⟨mem_univ _, σ.refl i⟩⟩
      have hm := (mem_filter.1 hm).2
      exact ⟨⟨m, fun k hk => hmax k (mem_filter.2 ⟨mem_univ _, σ.trans hm hk⟩)⟩,
        Quotient.sound (σ.symm hm)⟩

theorem edgeCount_eq_iff {g : Fin n → Fin n} (hg : (∀ i, i ≤ g i) ∧ ∀ i, σ i (g i)) :
    edgeCount g = n - Nat.card (Quotient σ) ↔ ∀ i, TopEdge σ i (g i) := by
  classical
  let M : Finset (Fin n) := univ.filter fun i => ∀ k, σ i k → k ≤ i
  have hM : M.card = Nat.card (Quotient σ) := by
    rw [← card_greatest, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hMc : Mᶜ.card = n - Nat.card (Quotient σ) := by rw [card_compl, Fintype.card_fin, hM]
  have hsub : (univ.filter fun i => g i ≠ i) ⊆ Mᶜ := fun i hi => by
    rw [mem_compl]
    exact fun h => (mem_filter.1 hi).2 (le_antisymm ((mem_filter.1 h).2 _ (hg.2 i)) (hg.1 i))
  rw [← hMc]
  constructor
  · intro h i
    refine ⟨hg.2 i, hg.1 i, fun hi => ?_⟩
    have := eq_of_subset_of_card_le hsub (le_of_eq h.symm)
    by_contra hne
    have hi' : i ∈ (univ.filter fun i => g i ≠ i) := by
      rw [this, mem_compl]
      exact fun h => hne (mem_filter.1 h).2
    exact (mem_filter.1 hi').2 hi
  · intro h
    refine congrArg card (hsub.antisymm fun i hi => mem_filter.2 ⟨mem_univ _, fun e => ?_⟩)
    exact (mem_compl.1 hi) (mem_filter.2 ⟨mem_univ _, (h i).2.2 e⟩)

theorem card_topEdge [DecidableRel σ] (i : Fin n) : Nat.card {j // TopEdge σ i j} =
    max 1 ((univ.filter fun j => σ i j).filter (i < ·)).card := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  by_cases h : ∀ k, σ i k → k ≤ i
  · have h₁ : (univ.filter fun j => TopEdge σ i j) = {i} := by
      ext j
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      exact ⟨fun hj => le_antisymm (h _ hj.1) hj.2.1, fun hj => by
        subst hj
        exact ⟨σ.refl _, le_rfl, fun _ => h⟩⟩
    have h₂ : ((univ.filter fun j => σ i j).filter (i < ·)) = ∅ :=
      filter_eq_empty_iff.2 fun j hj => (h j (mem_filter.1 hj).2).not_gt
    rw [h₁, h₂]
    rfl
  · have h₁ : (univ.filter fun j => TopEdge σ i j) =
        ((univ.filter fun j => σ i j).filter (i < ·)) := by
      ext j
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨fun hj => ⟨hj.1, lt_of_le_of_ne hj.2.1 fun e => h (hj.2.2 e.symm)⟩,
        fun hj => ⟨hj.1, hj.2.le, fun e => absurd e hj.2.ne'⟩⟩
    rw [h₁, max_eq_right]
    push Not at h
    obtain ⟨k, hk, hik⟩ := h
    exact card_pos.2 ⟨k, mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, hk⟩, hik⟩⟩

/-- **The number of the forests with the greatest number of edges** in the blocks of a partition is
the product of the numbers `(|B| - 1)!` over the blocks `B`. -/
theorem natCard_topForest [Fintype (Quotient σ)] :
    Nat.card {g : Fin n → Fin n // ∀ i, TopEdge σ i (g i)} =
      ∏ q : Quotient σ, (Nat.card {i // Quotient.mk σ i = q} - 1)! := by
  classical
  rw [Nat.card_congr (Equiv.subtypePiEquivPi (p := fun i j => TopEdge σ i j)), Nat.card_pi,
    ← prod_fiberwise univ (Quotient.mk σ)]
  refine prod_congr rfl fun q _ => ?_
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← factorial_eq_prod_card]
  refine prod_congr rfl fun i hi => ?_
  rw [card_topEdge]
  congr 3
  ext j
  simp only [mem_filter, mem_univ, true_and] at hi ⊢
  rw [← hi, Quotient.eq]
  exact ⟨σ.symm, σ.symm⟩

/-! ### The product over the edges in one block -/

variable {ι : Type*} {A : Type*} [Ring A] {ε : ℤˣ} {π : Setoid ι} {α : ι → ι → A}
  {R : Type*} [CommRing R] [Algebra R A]

/-- The factor of the vertex `i` in the product of a forest `g`. -/
def edgeFactor (α : ι → ι → A) (f : Fin n ≃ ι) (g : Fin n → Fin n) (i : Fin n) : A :=
  if g i = i then 1 else α (f i) (f (g i))

/-- **The product over the edges in one block** of a forest with the greatest number of edges is a
combination of the products along the paths through this block that begin at its last element. -/
theorem blockProd_mem_pathSpan (h : IsArnoldSystem ε π α) (f : Fin n ≃ ι) {g : Fin n → Fin n}
    (hg : ∀ i, TopEdge (π.comap f) i (g i)) {i₀ m : Fin n} {L : List (Fin n)}
    (hL : (L ++ [m]).Pairwise (· < ·)) (hmem : ∀ i, i ∈ L ++ [m] ↔ π.comap f i₀ i) :
    ((L ++ [m]).map (edgeFactor α f g)).prod ∈ pathSpan α R (f m) (L.map f) := by
  have : Countable ι := f.symm.injective.countable
  have hsplit := List.pairwise_append.1 hL
  have hm : π.comap f i₀ m := (hmem m).1 (by simp)
  have hgm : g m = m := by
    have h₁ : g m ∈ L ++ [m] := (hmem _).2 ((π.comap f).trans hm (hg m).1)
    rcases List.mem_append.1 h₁ with h₁ | h₁
    · exact absurd (hsplit.2.2 _ h₁ m (by simp)) (hg m).2.1.not_gt
    · simpa using h₁
  have hne (a) (ha : a ∈ L) : g a ≠ a := fun e =>
    ((hg a).2.2 e m ((π.comap f).trans ((π.comap f).symm ((hmem a).1 (by simp [ha]))) hm)).not_gt
      (hsplit.2.2 a ha m (by simp))
  have h₁ : ((L ++ [m]).map (edgeFactor α f g)).prod =
      ((L.map f).map fun a => α a (f (g (f.symm a)))).prod := by
    rw [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton, edgeFactor,
      ite_eq_left hgm, mul_one, List.map_map]
    congr 1
    refine List.map_congr_left fun a ha => ?_
    rw [edgeFactor, ite_eq_right (hne a ha), Function.comp_apply, Equiv.symm_apply_apply]
  have hrel (x) (hx : x ∈ f m :: L.map f) : ∃ i, f i = x ∧ π.comap f i₀ i := by
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨m, rfl, hm⟩
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
      exact ⟨i, rfl, (hmem i).1 (by simp [hi])⟩
  rw [h₁]
  refine prod_mem_pathSpan h ?_ (fun x hx x' hx' => ?_) fun L₁ a L₂ e => ?_
  · rw [← List.map_cons]
    refine List.Nodup.map f.injective ?_
    have : (m :: L).Perm (L ++ [m]) := (List.perm_append_singleton m L).symm
    exact this.nodup_iff.2 (hL.imp fun h => h.ne)
  · obtain ⟨i, rfl, hi⟩ := hrel x hx
    obtain ⟨i', rfl, hi'⟩ := hrel x' hx'
    exact (π.comap f).trans ((π.comap f).symm hi) hi'
  · obtain ⟨M₁, M₂, rfl, rfl, h₂⟩ := List.map_eq_append_iff.1 e
    obtain ⟨b, M₃, rfl, rfl, rfl⟩ := List.map_eq_cons_iff.1 h₂
    rw [Equiv.symm_apply_apply]
    have hb : b ∈ M₁ ++ b :: M₃ := by simp
    have hgb : g b ∈ (M₁ ++ b :: M₃) ++ [m] :=
      (hmem _).2 ((π.comap f).trans ((hmem b).1 (by simp)) (hg b).1)
    have hlt : b < g b := lt_of_le_of_ne (hg b).2.1 (hne b hb).symm
    have hM := (List.pairwise_append.1 hsplit.1).2.2
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      at hgb
    rcases hgb with (h₃ | h₃ | h₃) | h₃
    · exact absurd (hM _ h₃ b (by simp)) hlt.not_gt
    · exact absurd h₃ hlt.ne'
    · exact List.mem_cons_of_mem _ (List.mem_map_of_mem h₃)
    · rw [h₃]
      exact List.mem_cons_self

end TopComb.PartitionRep
