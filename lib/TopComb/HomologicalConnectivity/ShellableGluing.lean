module

public import TopComb.CellShelling.Basic
public import TopComb.HomologicalConnectivity.Basic

/-!
# Acyclic gluing over a shellable complex

Let `P` be the face poset of a polyhedral complex, with the empty face, graded by a function `ρ`
(the dimension plus one). Assign to every cell `E` a subcomplex `A_E` of a simplicial complex such
that `A_E ∩ A_{E'} = A_{E ∩ E'}` and such that the reduced homology of `A_E` vanishes in the degrees
`j ≤ dim E - 1`.

* `TopComb.CellShelling.IsShelling.isAcyclicBelow_of_append`: if a subcomplex of `P` with maximal
  cells of dimension `n` has a shelling, the reduced homology of the union of the `A_C` over the
  cells `C` in a nonempty initial part of the shelling vanishes in the degrees `j ≤ n - 1`;
* `TopComb.CellShelling.IsShellable.isAcyclicBelow_iSup`: **acyclic gluing over a shellable
  complex** (Lemma 7.1 of arXiv:2609.12483): the same for the union over all maximal cells.

The statement holds for all shellable complexes that are pure. It is not required that the
underlying space is a ball. The meet of two cells is their intersection.

## References

* S. Avvakumov, R. Karasev, *The affine Tverberg theorem revisited*, arXiv:2609.12483, Section 7.
* G. M. Ziegler, *Lectures on Polytopes*, Definition 8.1.
-/

@[expose] public section

open Set TauCeti

namespace TopComb.CellShelling

variable {P : Type*} [SemilatticeInf P] {κ : Type*} {R : Type*} [CommRing R]
  {A : P → PreAbstractSimplicialComplex κ} {ρ : P → ℕ}

/-- **Acyclic gluing along a shelling.** Let `l` be a shelling of the subcomplex `K`, let all
maximal cells of `K` have the rank `n`, and let `u` be a nonempty initial part of `l`. Then the
reduced homology of `⋃_{C ∈ u} A_C` vanishes in the degrees below `n - 1`. -/
theorem IsShelling.isAcyclicBelow_of_append (hA : ∀ a b, A a ⊓ A b = A (a ⊓ b))
    (hρ : ∀ a b, a ⋖ b → ρ b = ρ a + 1) {K : Set P} {l : List P} (h : IsShelling K l)
    (hac : ∀ a ∈ K, IsAcyclicBelow R (A a) (ρ a)) (hK : IsLowerSet K) {n : ℕ}
    (hn : ∀ a ∈ l, ρ a = n) {u v : List P} (hl : l = u ++ v) (hu : u ≠ []) :
    IsAcyclicBelow R (⨆ c, ⨆ (_ : c ∈ u), A c) n := by
  have hmono : ∀ {a b}, a ≤ b → A a ≤ A b := fun {a b} hab => by
    rw [← inf_eq_left, hA, inf_eq_left.2 hab]
  induction h generalizing n u v with
  | @intro K l next nodup mem_iff boundary initial ih =>
    induction u using List.reverseRecOn generalizing v with
    | nil => exact (hu rfl).elim
    | append_singleton u a ihu =>
      have hl' : l = u ++ a :: v := by rw [hl, List.append_assoc, List.singleton_append]
      have hal : a ∈ l := by rw [hl']; simp
      have ha := (mem_iff a).1 hal
      have hAa : IsAcyclicBelow R (A a) n := hn a hal ▸ hac a ha.1
      rcases eq_or_ne u [] with rfl | hu'
      · simpa using hAa
      have hsup : (⨆ c, ⨆ (_ : c ∈ u ++ [a]), A c) = (⨆ c, ⨆ (_ : c ∈ u), A c) ⊔ A a := by
        simp only [List.mem_append, List.mem_singleton, iSup_or, iSup_sup_eq, iSup_iSup_eq_left]
      rw [hsup]
      refine (ihu hl' hu').sup hAa ?_
      obtain ⟨m₁, m₂, he, hm⟩ := initial u a v hl'
      -- the meet of `a` with an earlier cell is a proper face of `a`
      have hlt : ∀ b ∈ u, b ⊓ a < a := fun b hb => by
        refine lt_of_le_of_ne inf_le_right fun h1 => ?_
        have h2 : a ≤ b := inf_eq_right.1 h1
        have h3 : b ∈ K := ((mem_iff b).1 (by rw [hl']; simp [hb])).1
        have h4 : a = b := le_antisymm h2 (ha.2 h3 h2)
        rw [hl'] at nodup
        exact (List.nodup_append.1 nodup).2.2 b hb a List.mem_cons_self h4.symm
      have hinf : (⨆ c, ⨆ (_ : c ∈ u), A c) ⊓ A a = ⨆ c, ⨆ (_ : c ∈ m₁), A c := by
        ext s
        change s ∈ (⨆ c, ⨆ (_ : c ∈ u), A c) ∧ s ∈ A a ↔ s ∈ ⨆ c, ⨆ (_ : c ∈ m₁), A c
        simp only [mem_iSup_complex, exists_prop]
        constructor
        · rintro ⟨⟨b, hb, hsb⟩, hsa⟩
          have h1 : b ⊓ a ∈ {c | ∃ z ∈ m₁, c ≤ z} := hm ▸ ⟨hlt b hb, b, hb, inf_le_left⟩
          obtain ⟨z, hz, hbz⟩ := h1
          exact ⟨z, hz, hmono hbz (hA b a ▸ ⟨hsb, hsa⟩)⟩
        · rintro ⟨z, hz, hsz⟩
          have h1 : z ∈ Iio a ∩ {c | ∃ b ∈ u, c ≤ b} := hm ▸ ⟨z, hz, le_rfl⟩
          obtain ⟨hza, b, hb, hzb⟩ := h1
          exact ⟨⟨b, hb, hmono hzb hsz⟩, hmono (le_of_lt hza) hsz⟩
      rw [hinf]
      have hm₁ : m₁ ≠ [] := by
        rintro rfl
        obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil u hu'
        have h1 : b ⊓ a ∈ {c | ∃ z ∈ ([] : List P), c ≤ z} :=
          hm ▸ ⟨hlt b hb, b, hb, inf_le_left⟩
        simp at h1
      refine ih a ha (fun b hb => hac b (hK (le_of_lt hb) ha.1)) (IsLowerSet.Iio a)
        (fun z hz => ?_) he hm₁
      have h1 := hρ z a (maximal_mem_Iio_iff.1 (((boundary a ha).mem_iff z).1 hz))
      rw [hn a hal] at h1
      omega

/-- **Acyclic gluing over a shellable complex** (Lemma 7.1 of arXiv:2609.12483). Let `P` be the face
poset of a complex, graded by `ρ E = dim E + 1`, and let `K` be a nonempty shellable subcomplex
whose maximal cells have the rank `n`. Let `A_E` be simplicial complexes with `A_E ∩ A_{E'} = A_{E ∩
E'}` such that the reduced homology of `A_E` vanishes in the degrees below `ρ E - 1`, that is, for
`j ≤ dim E - 1`. Then the reduced homology of the union of the `A_C` over the maximal cells `C`
vanishes in the degrees below `n - 1`. -/
theorem IsShellable.isAcyclicBelow_iSup (hA : ∀ a b, A a ⊓ A b = A (a ⊓ b))
    (hρ : ∀ a b, a ⋖ b → ρ b = ρ a + 1) {K : Set P} (h : IsShellable K) (hK : IsLowerSet K)
    (hac : ∀ a ∈ K, IsAcyclicBelow R (A a) (ρ a)) (hne : ∃ a, Maximal (· ∈ K) a) {n : ℕ}
    (hn : ∀ a, Maximal (· ∈ K) a → ρ a = n) :
    IsAcyclicBelow R (⨆ c, ⨆ (_ : Maximal (· ∈ K) c), A c) n := by
  obtain ⟨l, hl⟩ := h
  obtain ⟨a, ha⟩ := hne
  have h1 := hl.isAcyclicBelow_of_append hA hρ hac hK (fun a ha => hn a ((hl.mem_iff a).1 ha))
    (List.append_nil l).symm (List.ne_nil_of_mem ((hl.mem_iff a).2 ha))
  simpa only [hl.mem_iff] using h1

end TopComb.CellShelling
