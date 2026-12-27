module

public import TopComb.Leray.AlexanderDual
public import TopComb.Leray.MatroidHall

/-!
# Independent sets of a matroid that are not faces of a complex

Let `M` be a matroid on a finite set `E` and let `X` be a complex on `E` that does not contain `E`.
Suppose that for every face `σ` of `X` with a dependent complement `E ∖ σ` the reduced homology of
the link of `σ`, with coefficients in a field, vanishes in all degrees at least `r(E ∖ σ) - 1`. Then
some independent set of `M` is not a face of `X`
(`TopComb.Leray.exists_indep_notMem_of_acyc_link`). In other words, if all independent sets are
faces, then the link of some face `σ` with a dependent complement has nonzero reduced homology in
some degree at least `r(E ∖ σ) - 1` (`TopComb.Leray.exists_not_acyc_link_of_indep_mem`).

The condition concerns every face separately, with a bound that depends on the face. The theorems of
G. Kalai and R. Meshulam on Leray complexes and on relative Leray numbers follow by taking the same
bound for all faces.

The proof applies the matroid version of the topological Hall theorem
(`TopComb.Leray.exists_isBase_mem`) to the dual matroid and the Alexander dual of `X`. If a set `F`
does not span the dual matroid, then `E ∖ F` is dependent in `M`, so only the links of such faces
occur.

## References

* G. Kalai, R. Meshulam, *A topological colorful Helly theorem*, Adv. Math. 191 (2005), 305–311.
* G. Kalai, R. Meshulam, *Relative Leray numbers via spectral sequences*, arXiv:2002.06630.
-/

@[expose] public section

noncomputable section

open Finset Finsupp TopComb.SetChain

namespace TopComb.Leray

variable {α : Type*} [LinearOrder α] (K : Type*) [Field K]

/-- **Independent sets outside a complex** (the face-wise form of the theorem of G. Kalai and R.
Meshulam, *A topological colorful Helly theorem* (2005); compare the proof of Theorem 1.6 of
arXiv:2002.06630). Let `X` be a complex on the finite ground set of a matroid `M` that does not
contain the ground set. Suppose that for every face `σ` of `X` whose complement is dependent and
every `n` at least the rank of the complement, the cycles with `n` vertices bound in the link of
`σ`; that is, the reduced homology of the link over a field vanishes in all degrees at least
`r(E ∖ σ) - 1`, the degree `-1` included. Then some independent set of `M` is not a face of `X`. -/
theorem exists_indep_notMem_of_acyc_link [Finite α] {X : Set (Finset α)} (hX : IsLowerSet X)
    (M : Matroid α) (hXE : ∀ s ∈ X, (s : Set α) ⊆ M.E) (hE : ∀ s ∈ X, (s : Set α) ≠ M.E)
    (h : ∀ σ ∈ X, ¬ M.Indep (M.E \ σ) → ∀ n : ℕ, M.eRk (M.E \ σ) ≤ n → Acyc K (link X σ) n) :
    ∃ s : Finset α, M.Indep s ∧ s ∉ X := by
  classical
  have := Fintype.ofFinite α
  obtain ⟨U, hU⟩ : ∃ U : Finset α, (U : Set α) = M.E := ⟨M.E.toFinite.toFinset, by simp⟩
  have hXU : ∀ s ∈ X, s ⊆ U := fun s hs => by rw [← coe_subset, hU]; exact hXE s hs
  have hfin : ∀ (N : Matroid α) (Z : Set α), ((N.eRk Z).toNat : ℕ∞) = N.eRk Z := fun N Z =>
    ENat.natCast_toNat (N.eRk_ne_top_iff.2 (N.isRkFinite_set Z))
  -- a basis of the dual matroid in the Alexander dual
  obtain ⟨s, hs, hbase⟩ : ∃ s ∈ dualOn U X, M✶.IsBase (s : Set α) := by
    refine exists_isBase_mem K M✶ (isLowerSet_dualOn U hX) ⟨∅, empty_subset U, fun h => ?_⟩ ?_
    · rw [sdiff_empty] at h
      exact hE U h hU
    intro F hF n hn
    obtain ⟨f, rfl⟩ : ∃ f : Finset α, (f : Set α) = F := ⟨F.toFinite.toFinset, by simp⟩
    have hfU : f ⊆ U := by
      rw [← coe_subset, hU]
      exact hF.subset_ground
    have hset : {s : Finset α | s ∈ dualOn U X ∧ (s : Set α) ⊆ M✶.E \ f} =
        {s | s ∈ dualOn U X ∧ s ⊆ U \ f} := by
      ext s
      rw [Matroid.dual_ground, ← hU, ← coe_sdiff]
      simp only [Set.mem_ofPred_eq, coe_subset]
    rw [hset]
    -- the rank formula for the dual matroid
    have h1 := M.eRk_dual_add_eRank (f : Set α) (by rw [← hU]; exact coe_subset.2 hfU)
    have h2 := M.eRank_add_eRank_dual
    have h3 : n + (M.eRk (M.E \ f)).toNat < #(U \ f) := by
      have h4 := card_sdiff_add_card_eq_card hfU
      rw [← M✶.eRk_ground, ← hfin M✶ M✶.E, ← hfin] at hn
      rw [← hfin, ← M.eRk_ground, ← hfin M M.E, ← hfin M (M.E \ f),
        Set.encard_coe_eq_coe_finsetCard] at h1
      rw [← M✶.eRk_ground, ← hfin M✶ M✶.E, ← M.eRk_ground, ← hfin M M.E, ← hU,
        Set.encard_coe_eq_coe_finsetCard, hU] at h2
      norm_cast at hn h1 h2
      omega
    by_cases hfX : f ∈ X
    · obtain ⟨m, hm⟩ : ∃ m, n + m + 1 = #(U \ f) := ⟨#(U \ f) - n - 1, by omega⟩
      rw [← dualOn_link hfU]
      refine (acyc_dualOn_iff K (fun s hs => ?_) hm).2 (h f hfX (fun hind => ?_) m ?_)
      · exact subset_sdiff.2 ⟨subset_union_left.trans (hXU _ hs.2), hs.1⟩
      · have h4 := hind.eRk_eq_encard
        rw [← hfin, ← hU, ← coe_sdiff, Set.encard_coe_eq_coe_finsetCard, Nat.cast_inj, coe_sdiff,
          hU] at h4
        omega
      · rw [← hfin, Nat.cast_le]
        omega
    · have h4 : {s | s ∈ dualOn U X ∧ s ⊆ U \ f} = {s | s ⊆ U \ f} := by
        ext s
        refine ⟨fun h => h.2, fun h => ⟨⟨h.trans sdiff_subset, fun h' => hfX (hX ?_ h')⟩, h⟩⟩
        intro x hx
        exact mem_sdiff.2 ⟨hfU hx, fun hxs => (mem_sdiff.1 (h hxs)).2 hx⟩
      rw [h4]
      exact acyc_subsets K (card_pos.1 (by omega)) n
  -- the complement is a basis of `M` that is not a face
  refine ⟨U \ s, ?_, hs.2⟩
  rw [coe_sdiff, hU]
  have := hbase.compl_isBase_dual
  rw [Matroid.dual_ground, Matroid.dual_dual] at this
  exact this.indep

/-- **Homology of links and independent sets.** Let `X` be a complex on the finite ground set of a
matroid `M` that does not contain the ground set. If all independent sets of `M` are faces of `X`,
then there are a face `σ` of `X` with a dependent complement and a number `n` at least the rank of
this complement such that the link of `σ` has a cycle with `n` vertices that does not bound; that
is, the reduced homology of the link over a field is not zero in some degree at least
`r(E ∖ σ) - 1`. -/
theorem exists_not_acyc_link_of_indep_mem [Finite α] {X : Set (Finset α)} (hX : IsLowerSet X)
    (M : Matroid α) (hXE : ∀ s ∈ X, (s : Set α) ⊆ M.E) (hE : ∀ s ∈ X, (s : Set α) ≠ M.E)
    (hM : ∀ s : Finset α, M.Indep s → s ∈ X) :
    ∃ σ ∈ X, ¬ M.Indep (M.E \ σ) ∧ ∃ n : ℕ, M.eRk (M.E \ σ) ≤ n ∧ ¬ Acyc K (link X σ) n := by
  by_contra hcon
  push Not at hcon
  obtain ⟨s, hs, hsX⟩ := exists_indep_notMem_of_acyc_link K hX M hXE hE hcon
  exact hsX (hM s hs)

end TopComb.Leray
