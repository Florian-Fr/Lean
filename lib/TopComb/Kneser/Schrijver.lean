module

public import TopComb.Kneser.Stable
public import PaperLib.Combinatorics.SimpleGraph.Schrijver.Chromatic

/-!
# Schrijver's theorem for family hypergraphs

Schrijver's theorem: the stable Kneser graph `KG(n, k)_{2-stab}` of the `k`-element subsets of
`[n]` without two cyclically consecutive elements has chromatic number `n - 2k + 2`. It is the
case `r = 2` of Theorem 3.6 of arXiv:1710.09434 and enters Lemma 3.4 of arXiv:1712.03456. The proof
is the one of google-deepmind/formal-papers (Gale's lemma and the octahedral Tucker lemma), vendored
unmodified in `Vendor/PaperLib`; this file translates it to the family hypergraphs of
`Kneser/Family.lean`.

* `not_familyColorable_two_cyclicallyStableSubsets`: for a finite subset `X` of a linear order, the
  `k`-subsets of `X` that are cyclically stable in the order of `X` have no proper coloring with
  `|X| - 2k + 1` colors.
* `not_familyColorable_two_stable`: the same for the `2`-stable `k`-subsets of `Fin n`
  (`IsStable 2`).
-/

@[expose] public section

noncomputable section

open Finset

namespace TopComb

/-- **Schrijver's theorem** for a finite subset `X` of a linear order: the `k`-subsets of `X` that
are cyclically stable in the order of `X` have no proper coloring with `|X| - 2k + 1` colors as
a family hypergraph with `r = 2` (google-deepmind/formal-papers,
`SimpleGraph.chromaticNumber_subsetSchrijverGraph`; used for Theorem 3.6 of arXiv:1710.09434 and
Lemma 3.4 of arXiv:1712.03456). -/
theorem not_familyColorable_two_cyclicallyStableSubsets {α : Type*} [LinearOrder α]
    (X : Finset α) {k : ℕ} (hk : 1 ≤ k) (hX : 2 * k ≤ X.card) :
    ¬ FamilyColorable 2 (X.card - 2 * k + 1) {A | A ∈ X.cyclicallyStableSubsets k} := by
  intro h
  have hne : ∅ ∉ {A | A ∈ X.cyclicallyStableSubsets k} := fun h0 => by
    have h0' : (∅ : Finset α) ∈ X.cyclicallyStableSubsets k := h0
    have := Finset.card_eq_of_mem_cyclicallyStableSubsets h0'
    simp at this
    omega
  rw [familyColorable_two_iff hne] at h
  let f : SimpleGraph.subsetSchrijverGraph X k →g
      kneserGraph {A | A ∈ X.cyclicallyStableSubsets k} :=
    { toFun := fun A => ⟨A.1, A.2⟩
      map_rel' := fun {A B} hAB => ⟨fun he => hAB.1 (Subtype.ext (congrArg Subtype.val he)),
        hAB.2⟩ }
  have hle := (h.of_hom f).chromaticNumber_le
  rw [SimpleGraph.chromaticNumber_subsetSchrijverGraph X hk hX, Nat.cast_le] at hle
  omega

/-- **Schrijver's theorem** (the case `r = 2` of Theorem 3.6 of arXiv:1710.09434): for `k ≥ 1`
and `n ≥ 2k`, the `2`-stable `k`-subsets of `[n]` have no proper coloring with `n - 2k + 1`
colors. -/
theorem not_familyColorable_two_stable {n k : ℕ} (hk : 1 ≤ k) (hn : 2 * k ≤ n) :
    ¬ FamilyColorable 2 (n - 2 * k + 1) {σ | σ ∈ kSets n k ∧ IsStable 2 σ} := by
  intro h
  apply not_familyColorable_two_cyclicallyStableSubsets (univ : Finset (Fin n)) hk
    (by simpa using hn)
  rw [card_univ, Fintype.card_fin]
  refine h.mono fun σ hσ => ?_
  have hσ' : σ ∈ (univ : Finset (Fin n)).cyclicallyStableSubsets k := hσ
  obtain ⟨-, hcard, hsep⟩ := Finset.mem_cyclicallyStableSubsets_iff.mp hσ'
  refine ⟨hcard, fun i hi j hj hij => ?_⟩
  have hn' : 0 < n := Fin.pos i
  have key : ∀ x ∈ σ, ∀ y ∈ σ, x < y → 2 ≤ (y.val + n - x.val) % n ∧
      2 ≤ (x.val + n - y.val) % n := by
    intro x hx y hy hxy
    obtain ⟨⟨z, -, hxz, hzy⟩, ⟨w, -, hw⟩⟩ := hsep x hx y hy hxy
    have hlt : x.val < y.val := hxy
    have hxz' : x.val < z.val := hxz
    have hzy' : z.val < y.val := hzy
    have hyn := y.isLt
    have e1 : (y.val + n - x.val) % n = y.val - x.val := by
      rw [show y.val + n - x.val = (y.val - x.val) + n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    have e2 : (x.val + n - y.val) % n = x.val + n - y.val :=
      Nat.mod_eq_of_lt (by omega)
    rw [e1, e2]
    rcases hw with hw | hw
    · have : w.val < x.val := hw
      omega
    · have : y.val < w.val := hw
      have := w.isLt
      omega
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · exact (key i hi j hj hlt).1
  · exact (key j hj i hi hlt).2

end TopComb
