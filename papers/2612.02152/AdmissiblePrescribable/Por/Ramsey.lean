module

public import Mathlib.Order.Fin.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Combinatorics.Pigeonhole

@[expose] public section

/-!
# Finite Ramsey theorem for hypergraphs

* `ramsey_finset k C n`: for every finite set of colours `C` there is `N` such that for every
  colouring `χ` of the finite subsets of `ℕ` and every `A : Finset ℕ` with at least `N`
  elements there is an `n`-subset `H ⊆ A` all of whose `k`-subsets have the same colour.
* `ramsey_fin k C n`: the same statement for colourings of the `k`-subsets of `Fin m`, written as
  order embeddings `Fin k ↪o Fin m`; the homogeneous set is an order embedding `Fin n ↪o Fin m`.

The proof of `ramsey_finset` is by induction on `k`. For the step `k → k + 1` we run a greedy
construction on states `(X, S, f)`: at each step `x := min S` is moved to `X`, and `S` is replaced
by a large subset of `S \ {x}` on which the colouring `T ↦ χ (insert x T)` of `k`-sets is constant
with colour `f x` (induction hypothesis). Afterwards every `(k + 1)`-set whose least element is
`x ∈ X` has colour `f x`, and a pigeonhole argument on `f` finishes the proof.
-/

noncomputable section

open Finset

namespace AdmissiblePrescribable

section Greedy

variable {C : Type*}

/-- Lower bounds for the greedy construction: `iterBound R j` elements suffice for `j` more
steps. -/
def iterBound (R : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => R (iterBound R j) + 1

/-- Invariant of the greedy construction: `X, S ⊆ A`, `X` lies below `S`, and every
`(k + 1)`-subset of `X ∪ S` with least element `x ∈ X` has colour `f x`. -/
def RamseyGood (k : ℕ) (χ : Finset ℕ → C) (A X S : Finset ℕ) (f : ℕ → C) : Prop :=
  X ⊆ A ∧ S ⊆ A ∧ (∀ a ∈ X, ∀ b ∈ S, a < b) ∧
    ∀ x ∈ X, ∀ U ⊆ X ∪ S, U.card = k + 1 → x ∈ U → (∀ u ∈ U, x ≤ u) → χ U = f x

/-- One step of the greedy construction. -/
theorem ramseyGood_step {k : ℕ} {χ : Finset ℕ → C} {A X S H : Finset ℕ} {f : ℕ → C}
    (hg : RamseyGood k χ A X S f) (hS : S.Nonempty) (hHS : H ⊆ S.erase (S.min' hS)) (c : C)
    (hc : ∀ T ⊆ H, T.card = k → χ (insert (S.min' hS) T) = c) :
    RamseyGood k χ A (insert (S.min' hS) X) H (Function.update f (S.min' hS) c) := by
  obtain ⟨hXA, hSA, hXS, hU⟩ := hg
  set x := S.min' hS with hxdef
  have hx : x ∈ S := min'_mem S hS
  have hHS' : H ⊆ S := hHS.trans (erase_subset _ _)
  have hxH : ∀ b ∈ H, x < b := by
    intro b hb
    have hb' := hHS hb
    exact lt_of_le_of_ne (min'_le S b (mem_of_mem_erase hb')) (ne_of_mem_erase hb').symm
  refine ⟨insert_subset (hSA hx) hXA, hHS'.trans hSA, ?_, ?_⟩
  · intro a ha b hb
    rcases mem_insert.mp ha with rfl | ha
    · exact hxH b hb
    · exact hXS a ha b (hHS' hb)
  · intro y hy U hUsub hUcard hyU hymin
    rcases mem_insert.mp hy with rfl | hy
    · rw [Function.update_self]
      have hUH : U.erase x ⊆ H := by
        intro u hu
        have hu' := hUsub (mem_of_mem_erase hu)
        rcases mem_union.mp hu' with hu' | hu'
        · rcases mem_insert.mp hu' with rfl | hu'
          · exact absurd rfl (ne_of_mem_erase hu)
          · exact absurd (hymin u (mem_of_mem_erase hu)) (not_le.mpr (hXS u hu' _ hx))
        · exact hu'
      have := hc (U.erase x) hUH (by rw [card_erase_of_mem hyU, hUcard]; rfl)
      rwa [insert_erase hyU] at this
    · have hyx : y ≠ x := fun h => lt_irrefl x (h ▸ hXS y hy x hx)
      rw [Function.update_of_ne hyx]
      refine hU y hy U (fun u hu => ?_) hUcard hyU hymin
      rcases mem_union.mp (hUsub hu) with hu' | hu'
      · rcases mem_insert.mp hu' with rfl | hu'
        · exact mem_union_right _ hx
        · exact mem_union_left _ hu'
      · exact mem_union_right _ (hHS' hu')

/-- Iterating the greedy step `j` times. -/
theorem ramseyGood_iter {k : ℕ} (R : ℕ → ℕ)
    (hR : ∀ n, ∀ A : Finset ℕ, R n ≤ A.card → ∀ χ : Finset ℕ → C,
      ∃ H ⊆ A, H.card = n ∧ ∃ c : C, ∀ T ⊆ H, T.card = k → χ T = c)
    (χ : Finset ℕ → C) (A : Finset ℕ) (j : ℕ) :
    ∀ X S (f : ℕ → C), RamseyGood k χ A X S f → iterBound R j ≤ S.card →
      ∃ X' S' f', RamseyGood k χ A X' S' f' ∧ X'.card = X.card + j := by
  induction j with
  | zero => exact fun X S f hg _ => ⟨X, S, f, hg, rfl⟩
  | succ j ih =>
    intro X S f hg hcard
    simp only [iterBound] at hcard
    have hS : S.Nonempty := card_pos.mp (by omega)
    have hx : S.min' hS ∈ S := min'_mem S hS
    obtain ⟨H, hHS, hHcard, c, hc⟩ := hR (iterBound R j) (S.erase (S.min' hS))
      (by rw [card_erase_of_mem hx]; omega) (fun T => χ (insert (S.min' hS) T))
    have hg' := ramseyGood_step hg hS hHS c hc
    have hxX : S.min' hS ∉ X := fun h => lt_irrefl _ (hg.2.2.1 _ h _ hx)
    obtain ⟨X', S', f', hg'', hX'⟩ := ih _ _ _ hg' hHcard.ge
    refine ⟨X', S', f', hg'', ?_⟩
    rw [hX', card_insert_of_notMem hxX]
    omega

end Greedy

/-- **Finite Ramsey theorem** for `k`-uniform hypergraphs on finite subsets of `ℕ`. -/
theorem ramsey_finset (k : ℕ) (C : Type*) [Fintype C] (n : ℕ) :
    ∃ N, ∀ A : Finset ℕ, N ≤ A.card → ∀ χ : Finset ℕ → C,
      ∃ H ⊆ A, H.card = n ∧ ∃ c : C, ∀ T ⊆ H, T.card = k → χ T = c := by
  induction k generalizing n with
  | zero =>
    refine ⟨n, fun A hA χ => ?_⟩
    obtain ⟨H, hHA, hH⟩ := exists_subset_card_eq hA
    exact ⟨H, hHA, hH, χ ∅, fun T _ hT => by rw [card_eq_zero.mp hT]⟩
  | succ k ih =>
    classical
    choose R hR using ih
    refine ⟨iterBound R (Fintype.card C * n), fun A hA χ => ?_⟩
    have hg0 : RamseyGood k χ A ∅ A (fun _ => χ ∅) :=
      ⟨empty_subset _, Subset.rfl, by simp, by simp⟩
    obtain ⟨X, S, f, ⟨hXA, -, -, hU⟩, hX⟩ := ramseyGood_iter R hR χ A _ ∅ A _ hg0 hA
    rw [card_empty, zero_add] at hX
    obtain ⟨c, -, hc⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to (s := X) (t := univ)
      (f := f) (fun a _ => mem_univ (f a)) ⟨χ ∅, mem_univ _⟩ (by rw [card_univ, hX])
    obtain ⟨H, hHX, hH⟩ := exists_subset_card_eq hc
    refine ⟨H, hHX.trans ((filter_subset _ _).trans hXA), hH, c, fun T hTH hT => ?_⟩
    have hTne : T.Nonempty := card_pos.mp (by omega)
    have hmin := hHX (hTH (min'_mem T hTne))
    rw [mem_filter] at hmin
    rw [← hmin.2]
    exact hU _ hmin.1 T (fun t ht => mem_union_left _ (mem_filter.mp (hHX (hTH ht))).1) hT
      (min'_mem T hTne) (fun u hu => min'_le T u hu)

/-- The order embedding `Fin k ↪o Fin m` enumerating a `k`-subset `T` of `range m`. -/
def finEmbOfFinset {m k : ℕ} (T : Finset ℕ) (h1 : T ⊆ range m) (h2 : T.card = k) :
    Fin k ↪o Fin m :=
  OrderEmbedding.ofStrictMono
    (fun i => ⟨T.orderEmbOfFin h2 i, mem_range.mp (h1 (orderEmbOfFin_mem T h2 i))⟩)
    (fun _ _ hij => Fin.mk_lt_mk.mpr ((T.orderEmbOfFin h2).strictMono hij))

theorem val_finEmbOfFinset {m k : ℕ} (T : Finset ℕ) (h1 : T ⊆ range m) (h2 : T.card = k)
    (i : Fin k) : (finEmbOfFinset T h1 h2 i : ℕ) = T.orderEmbOfFin h2 i := rfl

/-- **Finite Ramsey theorem** for colourings of the `k`-subsets `Fin k ↪o Fin m` of `Fin m`. -/
theorem ramsey_fin (k : ℕ) (C : Type*) [Fintype C] (n : ℕ) :
    ∃ N, ∀ m, N ≤ m → ∀ χ : (Fin k ↪o Fin m) → C,
      ∃ e : Fin n ↪o Fin m, ∃ c : C, ∀ s : Fin k ↪o Fin n, χ (s.trans e) = c := by
  obtain ⟨N, hN⟩ := ramsey_finset k C n
  refine ⟨max N (max n k), fun m hm χ => ?_⟩
  have hNm : N ≤ m := le_of_max_le_left hm
  have hnm : n ≤ m := le_of_max_le_left (le_of_max_le_right hm)
  have hkm : k ≤ m := le_of_max_le_right (le_of_max_le_right hm)
  let c0 : C := χ (Fin.castLEOrderEmb hkm)
  classical
  let χ' : Finset ℕ → C := fun T =>
    if h : T ⊆ range m ∧ T.card = k then χ (finEmbOfFinset T h.1 h.2) else c0
  obtain ⟨H, hHA, hH, c, hc⟩ := hN (range m) (by rw [card_range]; exact hNm) χ'
  refine ⟨finEmbOfFinset H hHA hH, c, fun s => ?_⟩
  set g : Fin k → ℕ := fun i => H.orderEmbOfFin hH (s i) with hg
  have hgmono : StrictMono g := (H.orderEmbOfFin hH).strictMono.comp s.strictMono
  have hTH : univ.image g ⊆ H := fun t ht => by
    obtain ⟨i, -, rfl⟩ := mem_image.mp ht
    exact orderEmbOfFin_mem H hH (s i)
  have hTk : (univ.image g).card = k := by
    rw [card_image_of_injective _ hgmono.injective, card_univ, Fintype.card_fin]
  have hTA : univ.image g ⊆ range m := hTH.trans hHA
  have huniq := orderEmbOfFin_unique hTk (fun i => mem_image_of_mem g (mem_univ i)) hgmono
  have := hc _ hTH hTk
  simp only [χ', dite_eq_left (And.intro hTA hTk)] at this
  rw [← this]
  congr 1
  refine RelEmbedding.ext fun i => Fin.ext ?_
  rw [val_finEmbOfFinset, ← huniq]
  rfl

end AdmissiblePrescribable
