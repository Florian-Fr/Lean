module

public import TopComb.TolerantTverberg.Dimension.Interfaces
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Basic.Sign.Basic
public import Mathlib.Data.Fintype.BigOperators

/-!
# Extensions of a candidate center and their facets

Lemmas for the proof of Proposition B.5. Let `C` be a candidate center with one part of `s` vertices
and `r - 1` parts of `s + 1` vertices, and let `v` be a vertex outside `C`.

* `isTuple_update_insert`: adding `v` to the part with `s` vertices gives a balanced tuple.
* `piFinset_update_insert`: the vertex tuples of this balanced tuple.
* `image_facets_injOn`: the unordered tuple of facets determines the removed vertices.

The numbering is that of arXiv:2612.30206.
-/

@[expose] public section

noncomputable section

open Finset TopComb

open scoped Nat

namespace TopComb.TolerantTverberg.Dimension

section Signs

variable {r N s : ℕ}

theorem posSign_eq_one_or (A : Finset (Fin (N + 1))) (w : Fin (N + 1)) :
    posSign A w = 1 ∨ posSign A w = -1 := neg_one_pow_eq_or ℤ _

theorem facetSign_eq_one_or (A : Fin r → Finset (Fin (N + 1))) (w : Fin r → Fin (N + 1)) :
    facetSign A w = 1 ∨ facetSign A w = -1 := by
  unfold facetSign
  induction (univ : Finset (Fin r)) using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    rw [prod_insert hi]
    rcases ih with h | h <;> rcases posSign_eq_one_or (A i) (w i) with h' | h' <;> simp [h, h']

/-- For pairwise disjoint sets with at least two elements the unordered tuple of facets
`A_i ∖ {w_i}` determines the vertices `w_i ∈ A_i`. -/
theorem image_facets_injOn {A : Fin r → Finset (Fin (N + 1))}
    (hA : Pairwise fun i j => Disjoint (A i) (A j)) (h2 : ∀ i, 2 ≤ #(A i)) :
    Set.InjOn (fun w => univ.image (facets A w)) (Fintype.piFinset A : Set (Fin r → _)) := by
  intro w hw w' hw' h
  have hw := Fintype.mem_piFinset.1 (mem_coe.1 hw)
  have hw' := Fintype.mem_piFinset.1 (mem_coe.1 hw')
  funext i
  have h1 : facets A w i ∈ univ.image (facets A w') := by
    rw [← show univ.image (facets A w) = univ.image (facets A w') from h]
    exact mem_image_of_mem _ (mem_univ i)
  obtain ⟨j, -, hj⟩ := mem_image.1 h1
  obtain ⟨u, hu⟩ : (facets A w i).Nonempty := by
    rw [← card_pos, facets, card_erase_of_mem (hw i)]
    have := h2 i
    omega
  obtain rfl : i = j := by
    by_contra hij
    rw [← hj] at hu
    have h3 : u ∈ facets A w i := hj ▸ hu
    exact disjoint_left.1 (hA hij) (mem_of_mem_erase h3) (mem_of_mem_erase hu)
  by_contra hne
  have h3 : w i ∈ facets A w' i := mem_erase.2 ⟨hne, hw i⟩
  rw [hj] at h3
  exact notMem_erase _ _ h3

/-- The tuples `w` with `w_i ∈ A_i`, where `A` arises from `C` by adding `v` to `C_{i₀}`, are those
with `w_i ∈ C_i` and those with `w_{i₀} = v`. -/
theorem piFinset_update_insert {C : Fin r → Finset (Fin (N + 1))} {i₀ : Fin r} {v : Fin (N + 1)}
    (hv : v ∉ C i₀) :
    Fintype.piFinset (Function.update C i₀ (insert v (C i₀))) =
      (Fintype.piFinset C).disjUnion (Fintype.piFinset (Function.update C i₀ {v}))
        (disjoint_left.2 fun w h h' => hv (by
          have h1 := Fintype.mem_piFinset.1 h' i₀
          rw [Function.update_self, mem_singleton] at h1
          exact h1 ▸ Fintype.mem_piFinset.1 h i₀)) := by
  ext w
  simp only [mem_disjUnion, Fintype.mem_piFinset]
  constructor
  · intro h
    have h0 := h i₀
    rw [Function.update_self, mem_insert] at h0
    rcases h0 with h0 | h0
    · refine Or.inr fun i => ?_
      by_cases hi : i = i₀
      · subst hi; simpa using h0
      · have := h i
        rw [Function.update_of_ne hi] at this ⊢
        exact this
    · refine Or.inl fun i => ?_
      by_cases hi : i = i₀
      · subst hi; exact h0
      · have := h i
        rwa [Function.update_of_ne hi] at this
  · rintro (h | h) i
    · by_cases hi : i = i₀
      · subst hi
        rw [Function.update_self]
        exact mem_insert_of_mem (h i)
      · rw [Function.update_of_ne hi]
        exact h i
    · have := h i
      by_cases hi : i = i₀
      · subst hi
        rw [Function.update_self, mem_singleton] at this
        rw [Function.update_self, this]
        exact mem_insert_self _ _
      · rw [Function.update_of_ne hi] at this ⊢
        exact this

/-- `∏ #C_i = s (s + 1)^{r - 1}` for the sets of type (B.3). -/
theorem card_piFinset_of_type {C : Fin r → Finset (Fin (N + 1))} {i₀ : Fin r} {a b : ℕ}
    (h0 : #(C i₀) = a) (h1 : ∀ i ≠ i₀, #(C i) = b) :
    #(Fintype.piFinset C) = a * b ^ (r - 1) := by
  rw [Fintype.card_piFinset, ← mul_prod_erase _ _ (mem_univ i₀), h0,
    prod_congr rfl fun i hi => h1 i (ne_of_mem_erase hi), prod_const,
    card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]

/-- An outside vertex added to the short part of a family of type (B.3) gives a balanced tuple. -/
theorem isTuple_update_insert {C : Fin r → Finset (Fin (N + 1))} {i₀ : Fin r} {v : Fin (N + 1)}
    (hd : Pairwise fun i j => Disjoint (C i) (C j)) (h0 : #(C i₀) = s)
    (h1 : ∀ i ≠ i₀, #(C i) = s + 1) (hv : ∀ i, v ∉ C i) :
    IsTuple (s + 1) (Function.update C i₀ (insert v (C i₀))) := by
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · by_cases hi : i = i₀
    · subst hi
      rw [Function.update_self, card_insert_of_notMem (hv i), h0]
    · rw [Function.update_of_ne hi, h1 i hi]
  · change Disjoint _ _
    by_cases hi : i = i₀
    · subst hi
      rw [Function.update_self, Function.update_of_ne hij.symm, disjoint_insert_left]
      exact ⟨hv j, hd hij⟩
    · by_cases hj : j = i₀
      · subst hj
        rw [Function.update_self, Function.update_of_ne hij, disjoint_insert_right]
        exact ⟨hv i, hd hij⟩
      · rw [Function.update_of_ne hi, Function.update_of_ne hj]
        exact hd hij

end Signs

end TopComb.TolerantTverberg.Dimension
