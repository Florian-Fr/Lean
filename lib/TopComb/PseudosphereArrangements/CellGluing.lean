module

public import TopComb.PseudosphereArrangements.SignHomeomorphism
public import TopComb.PseudosphereArrangements.Covectors

/-!
# Gluing sign preserving homeomorphisms cell by cell

Let `(Z, σ)` and `(Z', σ')` be arrangements in spheres of the same dimension, with a finite index
set and with the same sign vectors. If the closed cells `{x ∈ Z | σ x ≤ₛ W}` and `{x ∈ Z' | σ' x ≤ₛ
W}` are balls with the expected boundary, for all sign vectors `W ≠ 0` in a set `L` that is closed
under passing to smaller sign vectors, then there is a sign preserving homeomorphism of the unions
of the cells in `L` (`exists_isSignHomeomorph_of_isBallPair`). For the proof the homeomorphism is
extended over one cell after the other.
-/

@[expose] public section

open Set Metric Filter Topology

namespace TopComb.PseudosphereArrangements

open SignVector

variable {X X' E : Type*} [TopologicalSpace X] [TopologicalSpace X'] {Z : Set X} {Z' : Set X'}
  {σ : X → E → SignType} {σ' : X' → E → SignType}

omit [TopologicalSpace X] in
/-- The closed cell of a sign vector. -/
theorem closedCell_support_eq [Fintype E] (W : E → SignType) :
    closedCell Z σ {e | W e = 0} (Finset.univ.filter fun e => W e ≠ 0) W =
      {x ∈ Z | σ x ≤ₛ W} := by
  ext x
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨h1, fun e he => ?_⟩
    by_cases h0 : W e = 0
    · exact absurd (h2 e h0) he
    · exact (h3 e (by simpa using h0)).resolve_left he
  · rintro ⟨h1, h2⟩
    refine ⟨⟨h1, fun e he => ?_⟩, fun e _ => or_iff_not_imp_left.2 (h2 e)⟩
    by_contra h0
    exact h0 ((h2 e h0).trans he)

omit [TopologicalSpace X] in
/-- The boundary of the closed cell of a sign vector. -/
theorem cellBoundary_support_eq [Fintype E] (W : E → SignType) :
    cellBoundary Z σ {e | W e = 0} (Finset.univ.filter fun e => W e ≠ 0) W =
      {x ∈ Z | σ x ≤ₛ W ∧ σ x ≠ W} := by
  rw [cellBoundary, closedCell_support_eq]
  ext x
  constructor
  · rintro ⟨⟨h1, h2⟩, e, he, h0⟩
    refine ⟨h1, h2, fun h => ?_⟩
    rw [h] at h0
    simp [h0] at he
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨h1, h2⟩, ?_⟩
    by_contra! hcon
    refine h3 (funext fun e => ?_)
    by_cases h0 : σ x e = 0
    · by_contra h4
      exact hcon e (by rw [h0] at h4; simpa using Ne.symm h4) h0
    · exact h2 e h0

/-- The points whose sign vectors belong to a set that is closed under passing to smaller sign
vectors form a closed set. -/
theorem IsArrangement.isClosed_lower [Finite E] [T2Space X] (h : IsArrangement Z σ)
    {L : Set (E → SignType)} (hL : ∀ V W, V ≤ₛ W → W ∈ L → V ∈ L) : IsClosed {x ∈ Z | σ x ∈ L} := by
  have := Fintype.ofFinite E
  have h1 : {x ∈ Z | σ x ∈ L} = ⋃ W ∈ L, {x ∈ Z | σ x ≤ₛ W} := by
    ext x
    simp only [mem_iUnion, exists_prop, mem_ofPred_eq]
    exact ⟨fun hx => ⟨σ x, hx.2, hx.1, Conforms.refl _⟩,
      fun ⟨W, hW, hx, hxW⟩ => ⟨hx, hL _ _ hxW hW⟩⟩
  rw [h1]
  refine (toFinite L).isClosed_biUnion fun W _ => ?_
  rw [← closedCell_support_eq]
  exact h.isClosed_closedCell _ _ _

omit [TopologicalSpace X] in
private theorem sep_union_sep_eq {L : Set (E → SignType)} {W : E → SignType}
    (hWL : ∀ V, V ≤ₛ W → V ≠ W → V ∈ L) :
    {x ∈ Z | σ x ∈ L} ∪ {x ∈ Z | σ x ≤ₛ W} = {x ∈ Z | σ x ∈ insert W L} := by
  ext x
  constructor
  · rintro (hx | hx)
    · exact ⟨hx.1, Or.inr hx.2⟩
    · exact ⟨hx.1, or_iff_not_imp_left.2 fun h => hWL _ hx.2 h⟩
  · rintro ⟨hx, h | h⟩
    · exact Or.inr ⟨hx, h ▸ Conforms.refl _⟩
    · exact Or.inl ⟨hx, h⟩

/-- **One step.** A sign preserving homeomorphism extends over a further cell. -/
private theorem exists_extension_cell [T2Space X] [T2Space X'] {L : Set (E → SignType)}
    {W : E → SignType} (hW : W ∉ L) (hWL : ∀ V, V ≤ₛ W → V ≠ W → V ∈ L)
    (hc : IsClosed {x ∈ Z | σ x ∈ L}) {f : X → X'}
    (hf : IsSignHomeomorph {x ∈ Z | σ x ∈ L} σ {x ∈ Z' | σ' x ∈ L} σ' f) {j : ℕ}
    (hb : IsBallPair j {x ∈ Z | σ x ≤ₛ W} {x ∈ Z | σ x ≤ₛ W ∧ σ x ≠ W})
    (hb' : IsBallPair j {x ∈ Z' | σ' x ≤ₛ W} {x ∈ Z' | σ' x ≤ₛ W ∧ σ' x ≠ W}) :
    ∃ g, IsSignHomeomorph {x ∈ Z | σ x ∈ insert W L} σ {x ∈ Z' | σ' x ∈ insert W L} σ' g := by
  have hB : {x ∈ Z | σ x ≤ₛ W ∧ σ x ≠ W} ⊆ {x ∈ Z | σ x ∈ L} := fun x hx =>
    ⟨hx.1, hWL _ hx.2.1 hx.2.2⟩
  have hfb : BijOn f {x ∈ Z | σ x ≤ₛ W ∧ σ x ≠ W} {x ∈ Z' | σ' x ≤ₛ W ∧ σ' x ≠ W} := by
    convert hf.bijOn_sep (fun V => V ≤ₛ W ∧ V ≠ W) using 1
    · ext x
      exact ⟨fun hx => ⟨hB hx, hx.2⟩, fun hx => ⟨hx.1.1, hx.2⟩⟩
    · ext x
      exact ⟨fun hx => ⟨⟨hx.1, hWL _ hx.2.1 hx.2.2⟩, hx.2⟩, fun hx => ⟨hx.1.1, hx.2⟩⟩
  obtain ⟨F, hF, hFb, hFe⟩ := hb.exists_extension hb' (hf.continuousOn.mono hB) hfb
  obtain ⟨g, hg, hgb, hg1, hg2⟩ := exists_union hc hb.isCompact.isClosed hf.continuousOn hF hf.bijOn
    hFb (fun x hx => (hFe ⟨hx.2.1, hx.2.2, fun h => hW (h ▸ hx.1.2)⟩).symm) (fun x hx hx' =>
      ⟨hx.1, by rw [← hf.sign_eq x hx]; exact hx'.2⟩)
  rw [sep_union_sep_eq hWL] at hg hgb
  rw [sep_union_sep_eq hWL] at hgb
  refine ⟨g, hg, hgb, fun x hx => ?_⟩
  rcases hx.2 with h1 | h1
  · -- a point of the open cell
    have hx1 : x ∈ {x ∈ Z | σ x ≤ₛ W} := ⟨hx.1, h1 ▸ Conforms.refl _⟩
    rw [hg2 hx1, h1]
    by_contra h2
    obtain ⟨y, hy, hyx⟩ := hfb.surjOn ⟨(hFb.mapsTo hx1).1, (hFb.mapsTo hx1).2, h2⟩
    rw [← hFe hy] at hyx
    exact hy.2.2 ((hFb.injOn ⟨hy.1, hy.2.1⟩ hx1 hyx) ▸ h1)
  · rw [hg1 ⟨hx.1, h1⟩]
    exact hf.sign_eq x ⟨hx.1, h1⟩

/-- **Gluing cell by cell.** -/
theorem exists_isSignHomeomorph_of_zeros [Finite E] [T2Space X] [T2Space X'] (h : IsArrangement Z σ)
    {f₀ : X → X'} (hf₀ : ContinuousOn f₀ {x ∈ Z | σ x = 0})
    (hb₀ : BijOn f₀ {x ∈ Z | σ x = 0} {x ∈ Z' | σ' x = 0})
    (hσ : ∀ W, (∃ x ∈ Z, σ x = W) ↔ ∃ x ∈ Z', σ' x = W) {L : Set (E → SignType)}
    (hL : ∀ V W, V ≤ₛ W → W ∈ L → V ∈ L)
    (hb : ∀ W ∈ L, W ≠ 0 → (∃ x ∈ Z, σ x = W) →
      ∃ j, IsBallPair j {x ∈ Z | σ x ≤ₛ W} {x ∈ Z | σ x ≤ₛ W ∧ σ x ≠ W} ∧
        IsBallPair j {x ∈ Z' | σ' x ≤ₛ W} {x ∈ Z' | σ' x ≤ₛ W ∧ σ' x ≠ W}) :
    ∃ f, IsSignHomeomorph {x ∈ Z | σ x ∈ L} σ {x ∈ Z' | σ' x ∈ L} σ' f := by
  have := Fintype.ofFinite E
  induction hn : L.ncard using Nat.strong_induction_on generalizing L with
  | _ n ih =>
    by_cases h0 : ∃ W ∈ L, W ≠ 0
    · -- a sign vector with the largest support
      obtain ⟨W, ⟨hWL, hW0⟩, hmax⟩ := (toFinite {W | W ∈ L ∧ W ≠ 0}).exists_maximalFor
        (fun W : E → SignType => {e | W e ≠ 0}.ncard) _ h0
      have hWmax : ∀ V ∈ L, W ≤ₛ V → V = W := by
        intro V hV hWV
        have h1 : {e | W e ≠ 0} ⊆ {e | V e ≠ 0} := fun e he => by
          rw [mem_ofPred_eq, ← hWV e he]; exact he
        have h2 : V ≠ 0 := by
          rintro rfl
          exact hW0 (funext fun e => by_contra fun he => he (hWV e he))
        have h3 := eq_of_subset_of_ncard_le h1 (hmax ⟨hV, h2⟩ (ncard_le_ncard h1))
        refine funext fun e => ?_
        by_cases he : W e = 0
        · rw [he]
          by_contra h4
          exact (h3.superset h4 : W e ≠ 0) he
        · exact (hWV e he).symm
      have hL' : ∀ V U, V ≤ₛ U → U ∈ L \ {W} → V ∈ L \ {W} := fun V U hVU hU =>
        ⟨hL V U hVU hU.1, fun hV => hU.2 (hWmax U hU.1 ((hV : V = W) ▸ hVU))⟩
      obtain ⟨f, hf⟩ := ih (L \ {W}).ncard (hn ▸ ncard_sdiff_singleton_lt_of_mem hWL) hL'
        (fun V hV => hb V hV.1) rfl
      by_cases hW : ∃ x ∈ Z, σ x = W
      · obtain ⟨j, h1, h2⟩ := hb W hWL hW0 hW
        have h3 := exists_extension_cell (L := L \ {W}) (fun h => h.2 rfl)
          (fun V hV hVW => ⟨hL V W hV hWL, hVW⟩) (h.isClosed_lower hL') hf h1 h2
        rwa [insert_sdiff_singleton, insert_eq_of_mem hWL] at h3
      · refine ⟨f, ?_⟩
        have h1 : {x ∈ Z | σ x ∈ L} = {x ∈ Z | σ x ∈ L \ {W}} := by
          ext x
          exact ⟨fun hx => ⟨hx.1, hx.2, fun h => hW ⟨x, hx.1, h⟩⟩, fun hx => ⟨hx.1, hx.2.1⟩⟩
        have h2 : {x ∈ Z' | σ' x ∈ L} = {x ∈ Z' | σ' x ∈ L \ {W}} := by
          ext x
          exact ⟨fun hx => ⟨hx.1, hx.2, fun h => hW ((hσ W).2 ⟨x, hx.1, h⟩)⟩,
            fun hx => ⟨hx.1, hx.2.1⟩⟩
        rwa [h1, h2]
    · push Not at h0
      refine ⟨f₀, hf₀.mono fun x hx => ⟨hx.1, h0 _ hx.2⟩, ?_, fun x hx => ?_⟩
      · rcases L.eq_empty_or_nonempty with rfl | ⟨W, hW⟩
        · simp
        · have h1 : ∀ V, V ∈ L ↔ V = 0 := fun V =>
            ⟨h0 V, fun hV => hV ▸ h0 W hW ▸ hW⟩
          simpa only [h1] using hb₀
      · have hx0 := h0 _ hx.2
        rw [hx0]
        exact (hb₀.mapsTo ⟨hx.1, hx0⟩).2

/-- Two arrangements in spheres of the same dimension with the same sign vectors have flats of the
same dimension. -/
theorem IsArrangement.isTopSphere_flat_of_eq [Finite E] {n j : ℕ} (h : IsArrangement Z σ)
    (h' : IsArrangement Z' σ') (hZ : IsTopSphere n Z) (hZ' : IsTopSphere n Z')
    (hσ : ∀ W, (∃ x ∈ Z, σ x = W) ↔ ∃ x ∈ Z', σ' x = W) {A : Set E}
    (hA : IsTopSphere j (flat Z σ A)) : IsTopSphere j (flat Z' σ' A) := by
  have h1 : h.toOrientedMatroid = h'.toOrientedMatroid := by
    ext W
    rw [h.mem_covectors_toOrientedMatroid, h'.mem_covectors_toOrientedMatroid, hσ]
  rcases h.flat_eq_empty_or hZ A with ⟨h2, -⟩ | ⟨i, h2, h3⟩
  · exact absurd h2 hA.nonempty.ne_empty
  · obtain rfl := h2.dim_eq hA
    rcases h'.flat_eq_empty_or hZ' A with ⟨-, h4⟩ | ⟨i', h4, h5⟩
    · rw [← h1] at h4
      omega
    · rw [← h1] at h5
      obtain rfl : i' = i := by omega
      exact h4

/-- **Gluing cell by cell, for arrangements.** Two arrangements in spheres of the same dimension
with the same sign vectors, whose closed cells `W ∈ L` are balls, are homeomorphic on the union of
these cells by a sign preserving homeomorphism. -/
theorem exists_isSignHomeomorph_of_isBallPair [Finite E] [T2Space X] [T2Space X'] {n : ℕ}
    (h : IsArrangement Z σ) (h' : IsArrangement Z' σ') (hZ : IsTopSphere n Z)
    (hZ' : IsTopSphere n Z') (hσ : ∀ W, (∃ x ∈ Z, σ x = W) ↔ ∃ x ∈ Z', σ' x = W)
    {L : Set (E → SignType)} (hL : ∀ V W, V ≤ₛ W → W ∈ L → V ∈ L)
    (hb : ∀ W ∈ L, ∀ j, W ≠ 0 → (∃ x ∈ Z, σ x = W) → IsTopSphere j (flat Z σ {e | W e = 0}) →
      IsBallPair j {x ∈ Z | σ x ≤ₛ W} {x ∈ Z | σ x ≤ₛ W ∧ σ x ≠ W})
    (hb' : ∀ W ∈ L, ∀ j, W ≠ 0 → (∃ x ∈ Z', σ' x = W) → IsTopSphere j (flat Z' σ' {e | W e = 0}) →
      IsBallPair j {x ∈ Z' | σ' x ≤ₛ W} {x ∈ Z' | σ' x ≤ₛ W ∧ σ' x ≠ W}) :
    ∃ f, IsSignHomeomorph {x ∈ Z | σ x ∈ L} σ {x ∈ Z' | σ' x ∈ L} σ' f := by
  have hflat : {x ∈ Z | σ x = 0} = flat Z σ univ := by
    ext x
    exact and_congr_right fun _ => ⟨fun h e _ => congrFun h e, fun h => funext fun e => h e trivial⟩
  have hflat' : {x ∈ Z' | σ' x = 0} = flat Z' σ' univ := by
    ext x
    exact and_congr_right fun _ => ⟨fun h e _ => congrFun h e, fun h => funext fun e => h e trivial⟩
  obtain ⟨f₀, hf₀, hb₀⟩ : ∃ f₀ : X → X', ContinuousOn f₀ {x ∈ Z | σ x = 0} ∧
      BijOn f₀ {x ∈ Z | σ x = 0} {x ∈ Z' | σ' x = 0} := by
    rcases {x ∈ Z | σ x = 0}.eq_empty_or_nonempty with h0 | h0
    · have h1 : {x ∈ Z' | σ' x = 0} = ∅ := by
        refine eq_empty_of_forall_notMem fun x hx => ?_
        obtain ⟨y, hy, hy0⟩ := (hσ 0).2 ⟨x, hx.1, hx.2⟩
        exact h0.subset ⟨hy, hy0⟩
      obtain ⟨y, -⟩ := hZ'.nonempty
      rw [h0, h1]
      exact ⟨fun _ => y, continuousOn_empty _, bijOn_empty _⟩
    · rw [hflat] at h0 ⊢
      rw [hflat']
      obtain ⟨j, hj⟩ := h.sphere univ h0
      have hj' := h.isTopSphere_flat_of_eq h' hZ hZ' hσ hj
      have h1 := hj'.nonempty
      obtain ⟨e⟩ := hj
      obtain ⟨e'⟩ := hj'
      obtain ⟨f₀, h2, h3, -⟩ := exists_bijOn_of_homeomorph (e.symm.trans e') h1
      exact ⟨f₀, h2, h3⟩
  refine exists_isSignHomeomorph_of_zeros h hf₀ hb₀ hσ hL fun W hW hW0 hx => ?_
  obtain ⟨x, hx, hxW⟩ := hx
  obtain ⟨j, hj⟩ := h.sphere {e | W e = 0} ⟨x, hx, fun e he => (congrFun hxW e).trans he⟩
  exact ⟨j, hb W hW j hW0 ⟨x, hx, hxW⟩ hj, hb' W hW j hW0 ((hσ W).1 ⟨x, hx, hxW⟩)
    (h.isTopSphere_flat_of_eq h' hZ hZ' hσ hj)⟩

end TopComb.PseudosphereArrangements
