module

public import TopComb.Simplicial.BierComplex
public import PaperLib.AlgebraicTopology.SimplicialComplex.CombinatorialSphere
public import TopComb.PLMfd.Sphere
public import TopComb.PLMfd.Realization
public import TopComb.Unknot.CubeBridge
public import TopComb.Kneser.SphereTransfer
public import TopComb.Basic.Defs
public import TopComb.BorsukUlam

/-!
# Bier spheres are spheres

For a simplicial complex `K ≠ 2^{[n]}` on the ground set `[n]` (a nonempty hereditary set system,
`n ≥ 2`), the Bier complex `Bier_n(K)` of `TopComb.Bier.bierComplex` is a combinatorial
`(n - 2)`-sphere, and its geometric realization is homeomorphic to `S^{n-2}` (T. Bier, 1992;
J. Matoušek, *Using the Borsuk–Ulam Theorem*, Theorem 5.6.2).

The proof is the book's. `Bier_n({∅})` is the boundary of the simplex on the second copy of
`[n]`. Adding a minimal nonface `F` to `K` replaces the ball `∂F * Fᶜ` of `Bier_n(K)` (the first
copy of `F`, the second copy of its complement) by the ball `F * ∂Fᶜ` with the same boundary: a
bistellar flip. Here the flip is realized combinatorially: starring `Bier_n(K)` at the face `Fᶜ`
and starring `Bier_n(K ∪ {F})` at the face `F` (at a new vertex) give the same complex
`v * ∂F * ∂Fᶜ ∪ (the rest)`, so the two complexes are stellar equivalent
(`TopComb.Bistellar.isCombinatorialSphere_of_flip`, through PaperLib's
`IsCombinatorialSphere.of_map_some_stellarSubdivision_eq`). Combinatorial spheres are PL spheres
(`TopComb.isPLSphere_realizedCoords_of_isCombinatorialSphere`), hence homeomorphic to the round
sphere.

* `TopComb.Bistellar.isCombinatorialSphere_of_flip`: a bistellar flip preserves combinatorial
  spheres;
* `TopComb.Bier.bierPre`: the Bier complex as a precomplex (its nonempty faces);
* `TopComb.Bier.isCombinatorialSphere_bierPre_insert`: adding a minimal nonface is a flip;
* `TopComb.Bier.isCombinatorialSphere_bierPre`: `Bier_n(K)` is a combinatorial `(n-2)`-sphere;
* `TopComb.Bier.nonempty_homeomorph_realization_bierComplex`: `‖Bier_n(K)‖ ≅ S^{n-2}`;
* `TopComb.Bier.realization_bierComplex_eq_empty`: for `n = 1` the realization is empty;
* `TopComb.Bier.ncard_vertices_bierComplex_le`: at most `2n` vertices.

PaperLib's `PreAbstractSimplicialComplex.ofFacetFinset_isCombinatorialSphere_iff_of_flip` is the
same flip criterion for complexes given by a list of facets; `isCombinatorialSphere_of_flip` is the
face-level form, for arbitrary precomplexes such as `bierPre`. `TopComb/Index/BierSphere.lean`
computes the `ℤ₂`-index of the deleted join of the self-dual skeleton `Δ_{2n+2}^{(n)}`, a Bier
sphere, in a coordinate model and without the homeomorphism with the sphere; the two are not yet
connected.
-/

@[expose] public section

open Finset PreAbstractSimplicialComplex

namespace TopComb.Bistellar

variable {X : Type*} [DecidableEq X]

/-- A face of `P.map some` omits `none`, and its preimage is a face of `P`. -/
theorem mem_map_some_iff {P : PreAbstractSimplicialComplex X} {T : Finset (Option X)} :
    T ∈ P.map Option.some ↔ none ∉ T ∧ eraseNone T ∈ P := by
  rw [mem_map_iff]
  constructor
  · rintro ⟨ρ, hρ, rfl⟩
    refine ⟨by simp, ?_⟩
    rwa [eraseNone_image_some]
  · rintro ⟨hT, hP⟩
    refine ⟨_, hP, ?_⟩
    rw [image_some_eraseNone, erase_eq_of_notMem hT]

/-- `σ.image some ⊆ T` says `σ ⊆ eraseNone T`. -/
theorem image_some_subset_iff {σ : Finset X} {T : Finset (Option X)} :
    σ.image Option.some ⊆ T ↔ σ ⊆ eraseNone T := by
  simp [subset_iff]

/-- `σ.image some ⊆ T.erase none` says `σ ⊆ eraseNone T`. -/
theorem image_some_subset_erase_none_iff {σ : Finset X} {T : Finset (Option X)} :
    σ.image Option.some ⊆ T.erase none ↔ σ ⊆ eraseNone T := by
  simp [subset_iff]

/-- `eraseNone` of `(T \ {none}) ∪ σ.image some` is `eraseNone T ∪ σ`. -/
theorem eraseNone_erase_none_union {σ : Finset X} {T : Finset (Option X)} :
    eraseNone (T.erase none ∪ σ.image Option.some) = eraseNone T ∪ σ := by
  ext x
  simp

/-- Membership in the stellar subdivision of `P.map some` at `σ` with the new vertex `none`. -/
theorem mem_stellarSubdivision_map_some_iff {P : PreAbstractSimplicialComplex X} {σ : Finset X}
    {T : Finset (Option X)} :
    T ∈ stellarSubdivision (P.map Option.some) (σ.image Option.some) none ↔
      (none ∉ T ∧ eraseNone T ∈ P ∧ ¬ σ ⊆ eraseNone T) ∨
        (none ∈ T ∧ ¬ σ ⊆ eraseNone T ∧ eraseNone T ∪ σ ∈ P) := by
  rw [mem_stellarSubdivision_iff, mem_map_some_iff, mem_map_some_iff, image_some_subset_iff,
    image_some_subset_erase_none_iff, eraseNone_erase_none_union]
  simp only [mem_union, mem_erase, ne_eq, not_true_eq_false, false_and, mem_image,
    reduceCtorEq, and_false, exists_false, or_self, not_false_eq_true, true_and]
  tauto

/-- **A bistellar flip preserves combinatorial spheres.** If the faces of `P` that do not contain
`σ` are the faces of `Q` that do not contain `τ`, and the joins with `σ` in `P` match the joins
with `τ` in `Q`, then the stellar subdivisions of `P` at `σ` and of `Q` at `τ` agree, and `Q` is a
combinatorial `n`-sphere when `P` is. PaperLib's `ofFacetFinset_isCombinatorialSphere_iff_of_flip`
is the same criterion for complexes given by a list of facets; this is the face-level form, for
arbitrary precomplexes. -/
theorem isCombinatorialSphere_of_flip {P Q : PreAbstractSimplicialComplex X} {σ τ : Finset X}
    {n : ℕ} (hP : P.IsCombinatorialSphere n) (hσ : σ ∈ P) (hτ : τ ∈ Q)
    (h₁ : ∀ s, s ∈ P ∧ ¬ σ ⊆ s ↔ s ∈ Q ∧ ¬ τ ⊆ s)
    (h₂ : ∀ s, ¬ σ ⊆ s ∧ s ∪ σ ∈ P ↔ ¬ τ ⊆ s ∧ s ∪ τ ∈ Q) : Q.IsCombinatorialSphere n := by
  refine hP.of_map_some_stellarSubdivision_eq hσ hτ ?_
  ext T
  change T ∈ stellarSubdivision _ _ _ ↔ T ∈ stellarSubdivision _ _ _
  rw [mem_stellarSubdivision_map_some_iff, mem_stellarSubdivision_map_some_iff]
  have h₁' := h₁ (eraseNone T)
  have h₂' := h₂ (eraseNone T)
  tauto

end TopComb.Bistellar

namespace TopComb.Bier

open TopComb.Bistellar

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The Bier complex of a simplicial complex `K` as a precomplex: its nonempty faces. -/
def bierPre (K : Set (Finset α)) (hK : IsLowerSet K) : PreAbstractSimplicialComplex (α ⊕ α) where
  faces := {s | s.Nonempty ∧ s ∈ bierComplex K}
  isRelLowerSet_faces := fun _ hs =>
    ⟨hs.1, fun _ hts ht => ⟨ht, isLowerSet_bierComplex hK hts hs.2⟩⟩

theorem mem_bierPre {K : Set (Finset α)} {hK : IsLowerSet K} {s : Finset (α ⊕ α)} :
    s ∈ bierPre K hK ↔
      s.Nonempty ∧ s.toLeft ∈ K ∧ s.toRightᶜ ∉ K ∧ Disjoint s.toLeft s.toRight :=
  Iff.rfl

omit [Fintype α] in
theorem eq_image_inr_of_toLeft_eq_empty {s : Finset (α ⊕ α)} (h : s.toLeft = ∅) :
    s = s.toRight.image Sum.inr := by
  ext x
  cases x with
  | inl a =>
    have : a ∉ s.toLeft := by simp [h]
    simpa using this
  | inr b => simp

/-- The Bier complex of the complex `{∅}` is the boundary of the simplex on the second copy of
`α`. -/
theorem bierPre_singleton_empty (hK : IsLowerSet ({∅} : Set (Finset α))) :
    bierPre {∅} hK = (simplexBoundary (univ : Finset α)).map Sum.inr := by
  refine SetLike.ext fun s => ?_
  rw [mem_bierPre, mem_map_iff]
  simp only [Set.mem_singleton_iff, mem_simplexBoundary, compl_eq_empty_iff, ssubset_univ_iff]
  constructor
  · rintro ⟨hne, hL, hR, -⟩
    have hs := eq_image_inr_of_toLeft_eq_empty hL
    refine ⟨s.toRight, ⟨?_, hR⟩, hs.symm⟩
    rw [hs] at hne
    exact image_nonempty.1 hne
  · rintro ⟨G, ⟨hG, hGu⟩, rfl⟩
    refine ⟨hG.image _, by ext; simp, ?_, ?_⟩
    · have : (G.image Sum.inr : Finset (α ⊕ α)).toRight = G := by ext; simp
      rwa [this]
    · have : (G.image Sum.inr : Finset (α ⊕ α)).toLeft = ∅ := by ext; simp
      rw [this]
      exact disjoint_empty_left _

/-- **Adding a minimal nonface is a bistellar flip of the Bier complex.** If `F` is a minimal
nonface of `K` (with `F ≠ ∅` and `F ≠ [n]`) and `K' = K ∪ {F}`, then `Bier(K')` arises from
`Bier(K)` by exchanging `∂F * Fᶜ` for `F * ∂Fᶜ` (the first copy of `F`, the second copy of its
complement), so `Bier(K')` is a combinatorial `m`-sphere when `Bier(K)` is. -/
theorem isCombinatorialSphere_bierPre_insert {K K' : Set (Finset α)} {F : Finset α} {m : ℕ}
    (hK : IsLowerSet K) (hK' : IsLowerSet K') (hKK' : K' = insert F K) (hF : F ∉ K)
    (hFmin : ∀ G, G ⊂ F → G ∈ K) (hFne : F.Nonempty) (hFu : F ≠ univ)
    (h : (bierPre K hK).IsCombinatorialSphere m) : (bierPre K' hK').IsCombinatorialSphere m := by
  subst hKK'
  have hemp : (∅ : Finset α) ∈ K := hFmin ∅ (empty_ssubset.2 hFne)
  have hcne : Fᶜ.Nonempty :=
    nonempty_iff_ne_empty.2 fun h => hFu ((compl_eq_empty_iff F).1 h)
  have hcomp : ∀ R : Finset α, Fᶜ ⊆ R ↔ Rᶜ ⊆ F := fun R => compl_le_iff_compl_le
  refine isCombinatorialSphere_of_flip h (σ := (∅ : Finset α).disjSum Fᶜ) (τ := F.disjSum ∅)
    ?_ ?_ ?_ ?_
  · rw [mem_bierPre, toLeft_disjSum, toRight_disjSum, compl_compl]
    exact ⟨by simpa using hcne, hemp, hF, disjoint_empty_left _⟩
  · rw [mem_bierPre, toLeft_disjSum, toRight_disjSum, compl_empty]
    refine ⟨by simpa using hFne, Set.mem_insert _ _, ?_, disjoint_empty_right _⟩
    rintro (hu | hu)
    · exact hFu hu.symm
    · exact hF (hK (subset_univ F) hu)
  · intro s
    rw [mem_bierPre, mem_bierPre, disjSum_subset, disjSum_subset]
    simp only [empty_subset, true_and, and_true, Set.mem_insert_iff, not_or]
    constructor
    · rintro ⟨⟨hne, hL, hR, hd⟩, hsub⟩
      exact ⟨⟨hne, Or.inr hL, ⟨fun h => hsub ((hcomp _).2 h.le), hR⟩, hd⟩,
        fun h => hF (hK h hL)⟩
    · rintro ⟨⟨hne, hL, ⟨hR1, hR2⟩, hd⟩, hsub⟩
      have hL' : s.toLeft ∈ K := hL.resolve_left fun h => hsub h.ge
      refine ⟨⟨hne, hL', hR2, hd⟩, fun h => ?_⟩
      rcases ((hcomp _).1 h).eq_or_ssubset with h' | h'
      · exact hR1 h'
      · exact hR2 (hFmin _ h')
  · intro s
    have hn1 : (s ∪ (∅ : Finset α).disjSum Fᶜ).Nonempty :=
      (by simpa using hcne : ((∅ : Finset α).disjSum Fᶜ).Nonempty).mono subset_union_right
    have hn2 : (s ∪ F.disjSum (∅ : Finset α)).Nonempty :=
      (by simpa using hFne : (F.disjSum (∅ : Finset α)).Nonempty).mono subset_union_right
    rw [mem_bierPre, mem_bierPre, disjSum_subset, disjSum_subset, toLeft_union, toRight_union,
      toLeft_union, toRight_union]
    simp only [hn1, hn2, toLeft_disjSum, toRight_disjSum, empty_subset, true_and, and_true,
      union_empty, Set.mem_insert_iff, not_or]
    -- both sides say `s.toLeft ⊂ F` and `s.toRight ⊂ Fᶜ`
    trans s.toLeft ⊂ F ∧ s.toRight ⊂ Fᶜ
    · constructor
      · rintro ⟨hsub, hL, hR, hd⟩
        obtain ⟨hdR, hdF⟩ := disjoint_union_right.1 hd
        have hLF : s.toLeft ⊆ F := disjoint_compl_right_iff.1 hdF
        have hAF : (s.toRight ∪ Fᶜ)ᶜ ⊆ F := by
          simp
        have hA : (s.toRight ∪ Fᶜ)ᶜ = F := by
          rcases hAF.eq_or_ssubset with h' | h'
          · exact h'
          · exact absurd (hFmin _ h') hR
        have hRF : s.toRight ⊆ Fᶜ := by
          rw [← hA, compl_compl]
          exact subset_union_left
        refine ⟨Finset.ssubset_iff_subset_ne.2 ⟨hLF, fun h => hF (h ▸ hL)⟩,
          Finset.ssubset_iff_subset_ne.2 ⟨hRF, fun h => hsub h.ge⟩⟩
      · rintro ⟨hL, hR⟩
        rw [union_eq_right.2 hR.subset, compl_compl]
        exact ⟨not_subset_of_ssubset hR, hFmin _ hL, hF,
          disjoint_compl_right_iff.2 hL.subset⟩
    · constructor
      · rintro ⟨hL, hR⟩
        refine ⟨not_subset_of_ssubset hL, Or.inl (union_eq_right.2 hL.subset), ⟨?_, ?_⟩, ?_⟩
        · rintro h
          apply hR.ne
          rw [← h, compl_compl]
        · intro hRK
          exact hF (hK (le_compl_comm.1 hR.subset) hRK)
        · rw [union_eq_right.2 hL.subset]
          exact (subset_compl_iff_disjoint_right.1 hR.subset).symm
      · rintro ⟨hsub, hLF, ⟨hR1, hR2⟩, hd⟩
        have hLF' : s.toLeft ⊆ F := by
          rcases hLF with h | h
          · exact union_eq_right.1 h
          · exact absurd (hK subset_union_right h) hF
        have hRF : s.toRight ⊆ Fᶜ :=
          subset_compl_iff_disjoint_right.2 (disjoint_union_left.1 hd).2.symm
        refine ⟨Finset.ssubset_iff_subset_ne.2 ⟨hLF', fun h => hsub h.ge⟩,
          Finset.ssubset_iff_subset_ne.2 ⟨hRF, fun h => hR1 (by rw [h, compl_compl])⟩⟩

/-- **Bier spheres are combinatorial spheres.** For a simplicial complex `K ≠ 2^α` on a ground set
`α` with at least two elements, the Bier complex is a combinatorial `(|α| - 2)`-sphere. By
induction on the number of faces of `K`: `Bier({∅})` is the boundary of a simplex, and removing a
maximal face `F` of `K` undoes a bistellar flip (`isCombinatorialSphere_bierPre_insert`). -/
theorem isCombinatorialSphere_bierPre (hα : 2 ≤ Fintype.card α) (K : Set (Finset α))
    (hK : IsLowerSet K) (hemp : ∅ ∈ K) (hKu : K ≠ Set.univ) :
    (bierPre K hK).IsCombinatorialSphere (Fintype.card α - 2) := by
  induction hc : K.ncard using Nat.strong_induction_on generalizing K with
  | _ c ih =>
  obtain ⟨F, hFmax⟩ := (Set.toFinite K).exists_maximal ⟨∅, hemp⟩
  by_cases hF : F = ∅
  · have hK1 : K = {∅} := by
      ext G
      refine ⟨fun hG => ?_, fun hG => (Set.mem_singleton_iff.1 hG) ▸ hemp⟩
      have := hFmax.2 hG (hF ▸ empty_subset G)
      rw [hF] at this
      exact Set.mem_singleton_iff.2 (subset_empty.1 this)
    subst hK1
    rw [bierPre_singleton_empty, isCombinatorialSphere_map_iff Sum.inr_injective]
    exact isCombinatorialSphere_simplexBoundary (by rw [card_univ]; omega)
  · have hK₀ : IsLowerSet (K \ {F}) := by
      intro a b hba ha
      refine ⟨hK hba ha.1, fun hbF => ha.2 ?_⟩
      rw [Set.mem_singleton_iff] at hbF ⊢
      subst hbF
      exact subset_antisymm (hFmax.2 ha.1 hba) hba
    have hFu : F ≠ univ := by
      rintro rfl
      exact hKu (Set.eq_univ_of_forall fun G => hK (subset_univ G) hFmax.1)
    refine isCombinatorialSphere_bierPre_insert hK₀ hK
      (Set.insert_sdiff_singleton.trans (Set.insert_eq_of_mem hFmax.1)).symm
      (fun h => h.2 rfl) (fun G hG => ⟨hK hG.subset hFmax.1, fun h => hG.ne h⟩)
      (nonempty_iff_ne_empty.2 hF) hFu ?_
    exact ih _ (hc ▸ Set.ncard_sdiff_singleton_lt_of_mem hFmax.1) _ hK₀
      ⟨hemp, fun h => hF (Set.mem_singleton_iff.1 h).symm⟩
      (fun h => (h.symm ▸ Set.mem_univ F : F ∈ K \ {F}).2 rfl) rfl

/-- The geometric realization of the Bier complex is the coordinate image of TauCeti's realization
of its precomplex. -/
theorem realization_bierComplex_eq (K : Set (Finset α)) (hK : IsLowerSet K) :
    Realization (bierComplex K) = realizedCoords (bierPre K hK) := by
  ext z
  rw [mem_realizedCoords_iff]
  refine ⟨fun ⟨h0, h1, h2⟩ => ⟨h0, h1, ?_, h2⟩, fun ⟨h0, h1, _, h2⟩ => ⟨h0, h1, h2⟩⟩
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h1.symm ▸ one_ne_zero)
  exact ⟨i, by simpa using hi⟩

/-- **Bier spheres are spheres** (T. Bier; J. Matoušek, *Using the Borsuk–Ulam Theorem*, Theorem
5.6.2). For a simplicial complex `K ≠ 2^α` (nonempty) on a ground set `α` with `|α| ≥ 2`, the
geometric realization of `Bier(K)` is homeomorphic to `S^{|α| - 2}`. -/
theorem nonempty_homeomorph_realization_bierComplex (hα : 2 ≤ Fintype.card α)
    {K : Set (Finset α)} (hK : IsLowerSet K) (hemp : ∅ ∈ K) (hKu : K ≠ Set.univ) :
    Nonempty (Realization (bierComplex K) ≃ₜ Examples.Sphere (Fintype.card α - 2)) := by
  obtain ⟨e⟩ := isPLSphere_realizedCoords_of_isCombinatorialSphere
    (isCombinatorialSphere_bierPre hα K hK hemp hKu)
  exact ⟨(Homeomorph.setCongr (realization_bierComplex_eq K hK)).trans
    (e.toHomeomorph.symm.trans ((plEquivCubeFrontierSphere _).toHomeomorph.trans
      (linearUnitSphereHomeomorph (EuclideanSpace.equiv (Fin _) ℝ).symm)))⟩

/-- On a ground set with one element the only face of `Bier(K)` is `∅`, so its realization is
empty: the sphere `S^{-1}`. -/
theorem realization_bierComplex_eq_empty (hα : Fintype.card α = 1) {K : Set (Finset α)}
    (hK : IsLowerSet K) (hemp : ∅ ∈ K) (hKu : K ≠ Set.univ) :
    Realization (bierComplex K) = ∅ := by
  have hsub : Subsingleton α := Fintype.card_le_one_iff_subsingleton.1 hα.le
  have huniv : (univ : Finset α) ∉ K := fun hu =>
    hKu (Set.eq_univ_of_forall fun G => hK (subset_univ G) hu)
  have hcases : ∀ G : Finset α, G = ∅ ∨ G = univ := fun G => by
    rcases G.eq_empty_or_nonempty with h | ⟨x, hx⟩
    · exact Or.inl h
    · exact Or.inr (eq_univ_of_forall fun y => Subsingleton.elim x y ▸ hx)
  refine Set.eq_empty_of_forall_notMem fun z ⟨_, h1, ⟨hL, hR, _⟩⟩ => ?_
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h1.symm ▸ one_ne_zero)
  have hL' : (supp z).toLeft = ∅ := (hcases _).resolve_right fun h => huniv (h ▸ hL)
  have hR' : (supp z).toRight = ∅ := by
    rcases hcases (supp z).toRightᶜ with h | h
    · exact absurd (h ▸ hemp) hR
    · simpa using h
  have : i ∈ supp z := by simp [supp, hi]
  rw [← toLeft_disjSum_toRight (u := supp z), hL', hR'] at this
  simp at this

/-- **`Bier(K)` has at most `2 |α|` vertices.** -/
theorem ncard_vertices_bierComplex_le (K : Set (Finset α)) :
    {v : α ⊕ α | {v} ∈ bierComplex K}.ncard ≤ 2 * Fintype.card α := by
  calc {v : α ⊕ α | {v} ∈ bierComplex K}.ncard ≤ (Set.univ : Set (α ⊕ α)).ncard :=
        Set.ncard_le_ncard (Set.subset_univ _)
    _ = 2 * Fintype.card α := by
        rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_sum]; ring

end TopComb.Bier
