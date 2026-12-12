module

public import ColorfulWords.Defs
public import Mathlib.Data.Finset.Powerset

@[expose] public section

/-!
# Example 5 (arXiv:2205.04776)

Example 5 of F. Frick, R. A. Jeffs, *Colorful Words and $d$-Tverberg Complexes*: the word
`W = 121412432432` `2`-colorfully represents the simplicial complex with facets `12`, `14` and
`234` on the vertex set `{1, 2, 3, 4}`.

* `hasColorful_iff_exists_sublistsLen`: `W` contains a `d`-colorful subword on `σ` if and only if
  some subword of the right length of the restriction of `W` to `σ` is `d`-colorful on `σ`; this
  makes `HasColorful` decidable for explicit words.
* `example_5`: the check of Example 5, by deciding the fifteen nonempty `σ ⊆ {1, 2, 3, 4}`; a
  set with a letter outside `{1, 2, 3, 4}` is neither a face nor carried by a subword of `W`.
-/

namespace ColorfulWords

variable {α : Type*} [DecidableEq α]

instance (d : ℕ) (σ : Finset α) (W : List α) : Decidable (IsColorfulWord d σ W) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- The letters of a colorful word on `σ` include every letter of `σ`. -/
theorem IsColorfulWord.subset_toFinset {d : ℕ} {σ : Finset α} {V : List α}
    (h : IsColorfulWord d σ V) : σ ⊆ V.toFinset := by
  have hb := h.2.2 0 (Nat.zero_le d)
  rw [← hb]
  intro a ha
  simp only [block, Nat.mul_zero, List.drop_zero, List.mem_toFinset] at ha ⊢
  exact List.mem_of_mem_take ha

theorem HasColorful.subset_toFinset {d : ℕ} {σ : Finset α} {W : List α}
    (h : HasColorful d σ W) : σ ⊆ W.toFinset := by
  obtain ⟨V, hV, hc⟩ := h
  exact hc.subset_toFinset.trans fun a ha =>
    List.mem_toFinset.2 (hV.subset (List.mem_toFinset.1 ha))

/-- `HasColorful` through the subwords of the right length of the restriction of `W` to `σ`. -/
theorem hasColorful_iff_exists_sublistsLen {d : ℕ} {σ : Finset α} {W : List α} :
    HasColorful d σ W ↔ ∃ V ∈ (W.filter (· ∈ σ)).sublistsLen ((σ.card - 1) * (d + 1) + 1),
      IsColorfulWord d σ V := by
  constructor
  · rintro ⟨V, hV, hc⟩
    refine ⟨V, List.mem_sublistsLen.2 ⟨?_, hc.2.1⟩, hc⟩
    have hVf : V.filter (· ∈ σ) = V := List.filter_eq_self.2 fun a ha => by
      simpa using hc.mem ha
    exact hVf ▸ hV.filter _
  · rintro ⟨V, hV, hc⟩
    exact ⟨V, (List.mem_sublistsLen.1 hV).1.trans List.filter_sublist, hc⟩

/-- The complex of Example 5 of arXiv:2205.04776: the sets contained in one of the facets `12`,
`14` and `234`. -/
def example5Complex : Set (Finset ℕ) := {σ | σ ⊆ {1, 2} ∨ σ ⊆ {1, 4} ∨ σ ⊆ {2, 3, 4}}

/-- The word `121412432432` of Example 5 of arXiv:2205.04776. -/
def example5Word : List ℕ := [1, 2, 1, 4, 1, 2, 4, 3, 2, 4, 3, 2]

/-- **Example 5 of arXiv:2205.04776**: the word `121412432432` `2`-colorfully represents the
simplicial complex with facets `12`, `14` and `234` on the vertex set `{1, 2, 3, 4}`. -/
theorem example_5 : Represents 2 example5Complex example5Word := by
  intro σ hσ
  have hfin : ∀ τ ∈ ({1, 2, 3, 4} : Finset ℕ).powerset, τ.Nonempty →
      ((τ ⊆ {1, 2} ∨ τ ⊆ {1, 4} ∨ τ ⊆ {2, 3, 4}) ↔
        ∃ V ∈ (example5Word.filter (· ∈ τ)).sublistsLen ((τ.card - 1) * (2 + 1) + 1),
          IsColorfulWord 2 τ V) := by
    decide +kernel
  by_cases hsub : σ ⊆ {1, 2, 3, 4}
  · rw [hasColorful_iff_exists_sublistsLen]
    exact hfin σ (Finset.mem_powerset.2 hsub) hσ
  · refine iff_of_false (fun h => hsub ?_) fun h => hsub ?_
    · rcases h with h | h | h <;> exact h.trans (by decide)
    · exact h.subset_toFinset.trans (by decide)

end ColorfulWords
