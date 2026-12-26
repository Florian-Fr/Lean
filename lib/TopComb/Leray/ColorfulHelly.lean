module

public import TopComb.Leray.AlexanderDual
public import TopComb.Leray.MatroidHall

/-!
# The Kalai–Meshulam theorem on Leray complexes and matroids

Let `X` be a `d`-Leray complex on a finite set `V` and `M` a matroid on `V` whose independent sets
are faces of `X`. Then some face `τ` of `X` has a complement of rank at most `d`
(`TopComb.Leray.IsLeray.exists_eRk_compl_le`). For the matroid whose independent sets are the
partial transversals of a partition of `V` this gives the colorful Helly property of `d`-Leray
complexes: if `V` is divided into `d + 1` classes and all transversals are faces, then one of the
classes is a face (`TopComb.Leray.IsLeray.exists_colorClass_mem`).

The proof applies the matroid version of the topological Hall theorem
(`TopComb.Leray.exists_isBase_mem`) to the dual matroid and the Alexander dual of `X`: a basis of
the dual matroid in the Alexander dual is the complement of a basis of `M` that is not a face of
`X`.

## References

* G. Kalai, R. Meshulam, *A topological colorful Helly theorem*, Adv. Math. 191 (2005), 305–311.
-/

@[expose] public section

noncomputable section

open Finset Finsupp TopComb.SetChain

namespace TopComb.Leray

variable {α : Type*} [LinearOrder α] {K : Type*} [Field K]

/-- **The Kalai–Meshulam theorem** (G. Kalai, R. Meshulam, *A topological colorful Helly theorem*
(2005)). Let `X` be a complex on a finite set that is `d`-Leray over a field, and let `M` be a
matroid all of whose independent sets are faces of `X`. Then there is a face `τ` of `X` such that
the complement of `τ` in the ground set of `M` has rank at most `d`. -/
theorem IsLeray.exists_eRk_compl_le [Finite α] {d : ℕ} {X : Set (Finset α)} (hd : IsLeray K d X)
    (hX : IsLowerSet X) (M : Matroid α) (hM : ∀ s : Finset α, M.Indep s → s ∈ X) :
    ∃ τ ∈ X, M.eRk (M.E \ τ) ≤ d := by
  classical
  have := Fintype.ofFinite α
  by_contra hcon
  push Not at hcon
  obtain ⟨U, hU⟩ : ∃ U : Finset α, (U : Set α) = M.E := ⟨M.E.toFinite.toFinset, by simp⟩
  -- the faces of `X` in the ground set
  let Y := Leray.induced X U
  have hY : IsLowerSet Y := isLowerSet_induced hX _
  have hYU : ∀ s ∈ Y, s ⊆ U := fun s hs => hs.2
  have hYd : IsLeray K d Y := hd.induced _
  have hfin : ∀ (N : Matroid α) (Z : Set α), ((N.eRk Z).toNat : ℕ∞) = N.eRk Z := fun N Z =>
    ENat.natCast_toNat (N.eRk_ne_top_iff.2 (N.isRkFinite_set Z))
  -- a basis of the dual matroid in the Alexander dual
  obtain ⟨s, hs, hbase⟩ : ∃ s ∈ dualOn U Y, M✶.IsBase (s : Set α) := by
    refine exists_isBase_mem K M✶ (isLowerSet_dualOn U hY) ⟨∅, empty_subset U, fun h => ?_⟩ ?_
    · rw [sdiff_empty] at h
      have h1 := hcon U h.1
      rw [hU, Set.sdiff_self, Matroid.eRk_empty] at h1
      exact absurd h1 (by simp)
    intro F hF n hn
    obtain ⟨f, rfl⟩ : ∃ f : Finset α, (f : Set α) = F := ⟨F.toFinite.toFinset, by simp⟩
    have hfU : f ⊆ U := by
      rw [← coe_subset, hU]
      exact hF.subset_ground
    have hset : {s : Finset α | s ∈ dualOn U Y ∧ (s : Set α) ⊆ M✶.E \ f} =
        {s | s ∈ dualOn U Y ∧ s ⊆ U \ f} := by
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
    · have h4 := hcon f hfX
      rw [← hfin] at h4
      norm_cast at h4
      exact acyc_induced_dualOn K hY hYU hYd ⟨hfX, hfU⟩ (by omega)
    · have h4 : {s | s ∈ dualOn U Y ∧ s ⊆ U \ f} = {s | s ⊆ U \ f} := by
        ext s
        refine ⟨fun h => h.2, fun h => ⟨⟨h.trans sdiff_subset, fun h' => hfX (hX ?_ h'.1)⟩, h⟩⟩
        intro x hx
        exact mem_sdiff.2 ⟨hfU hx, fun hxs => (mem_sdiff.1 (h hxs)).2 hx⟩
      rw [h4]
      exact acyc_subsets K (card_pos.1 (by omega)) n
  -- the complement is a basis of `M` that is not a face
  have h1 : M.IsBase ((U \ s : Finset α) : Set α) := by
    rw [coe_sdiff, hU]
    have := hbase.compl_isBase_dual
    rwa [Matroid.dual_ground, Matroid.dual_dual] at this
  exact hs.2 ⟨hM _ h1.indep, sdiff_subset⟩

/-- **The colorful Helly property of `d`-Leray complexes** (after G. Kalai, R. Meshulam, *A
topological colorful Helly theorem* (2005)). Let `X` be a nonempty complex on a finite set of
vertices that is `d`-Leray over a field. Color the vertices with at least `d + 1` colors. If every
set with exactly one vertex of each color is a face of `X`, then all vertices of some color together
form a face of `X`. -/
theorem IsLeray.exists_colorClass_mem [Fintype α] {κ : Type*} [Fintype κ] [DecidableEq κ] {d : ℕ}
    {X : Set (Finset α)} (hd : IsLeray K d X) (hX : IsLowerSet X) (hne : X.Nonempty)
    (hκ : d < Fintype.card κ) (c : α → κ)
    (h : ∀ s : Finset α, Set.BijOn c s Set.univ → s ∈ X) :
    ∃ k, univ.filter (fun a => c a = k) ∈ X := by
  classical
  by_cases hsurj : Function.Surjective c
  · obtain ⟨g, hg⟩ := hsurj.hasRightInverse
    let M : Matroid α := (Matroid.freeOn Set.univ).comap c
    obtain ⟨τ, hτ, hr⟩ := hd.exists_eRk_compl_le hX M fun s hs => by
      -- a partial transversal is a subset of a transversal
      have hinj : Set.InjOn c s := (Matroid.comap_indep_iff.1 hs).2
      let f : κ → α := fun k => if hk : ∃ a ∈ s, c a = k then hk.choose else g k
      have hf : ∀ k, c (f k) = k := fun k => by
        by_cases hk : ∃ a ∈ s, c a = k
        · simp only [f, hk, dite_true]
          exact hk.choose_spec.2
        · simp only [f, hk, dite_false]
          exact hg k
      refine hX (fun a ha => mem_image.2 ⟨c a, mem_univ _, ?_⟩) (h (univ.image f)
        ⟨fun _ _ => Set.mem_univ _, fun a ha b hb hab => ?_, fun k _ => ⟨f k, by simp, hf k⟩⟩)
      swap
      · obtain ⟨k, -, rfl⟩ := mem_image.1 (mem_coe.1 ha)
        obtain ⟨l, -, rfl⟩ := mem_image.1 (mem_coe.1 hb)
        rw [hf, hf] at hab
        rw [hab]
      have hk : ∃ b ∈ s, c b = c a := ⟨a, ha, rfl⟩
      have h1 : f (c a) = hk.choose := by simp only [f, hk, dite_true]
      rw [h1]
      exact hinj hk.choose_spec.1 ha hk.choose_spec.2
    -- a color that does not occur outside `τ`
    rw [Matroid.eRk_comap, Matroid.eRk_freeOn (Set.subset_univ _)] at hr
    obtain ⟨k, hk⟩ : ∃ k, k ∉ c '' (M.E \ τ) := by
      by_contra hall
      push Not at hall
      rw [Set.eq_univ_of_forall hall, Set.encard_univ, ENat.card_eq_coe_fintype_card] at hr
      exact absurd (by exact_mod_cast hr) (not_le.2 hκ)
    refine ⟨k, hX (fun a ha => ?_) hτ⟩
    by_contra haτ
    exact hk ⟨a, ⟨by simp [M], haτ⟩, (mem_filter.1 ha).2⟩
  · obtain ⟨k, hk⟩ := not_forall.1 hsurj
    obtain ⟨s, hs⟩ := hne
    refine ⟨k, hX (fun a ha => absurd ⟨a, (mem_filter.1 ha).2⟩ hk) hs⟩

end TopComb.Leray
