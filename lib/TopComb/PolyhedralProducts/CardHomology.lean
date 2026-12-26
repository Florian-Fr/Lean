module

public import TopComb.FaceRing.KoszulHomology
public import TopComb.GraphComplexes.AlexanderDuality
public import TopComb.GraphComplexes.MatchingZModThree

/-!
# Alexander duality in all degrees

For a set `S` of finite sets that is closed under subsets, `FaceRing.homologyOfCard k S j` is the
reduced simplicial homology over the field `k` on the chains with `j` vertices, that is, in degree
`j - 1`. Let `S` be a set of subsets of a set with `n` elements, with `∅ ∈ S`, which does not
contain the whole set, and let `dualFaces S` be the set of the subsets whose complement is not in
`S`.

## Main statements

* `TopComb.PolyhedralProducts.finrank_homologyOfCard_dualFaces`: **Alexander duality.** The homology
  of `S` on chains with `a` vertices and the homology of `dualFaces S` on chains with `b` vertices
  have the same dimension if `a + b + 1 = n`. This includes the reduced homology in degree `-1`.
* `finrank_homologyOfCard_zero`, `finrank_homologyOfCard_pred`: the homology in the lowest and in
  the highest degree.
* `finrank_homologyOfCard_of_image`: the dimension does not change under injective relabelling.
-/

@[expose] public section

open Finset Module TopComb.SetChain TopComb.FaceRing

namespace TopComb.PolyhedralProducts

section Chains

variable {α : Type*} [LinearOrder α] {k : Type*} [Field k] {S : Set (Finset α)}

theorem boundariesOfCard_le (hS : ∀ s ∈ S, ∀ t ⊆ s, t ∈ S) (j : ℕ) :
    boundariesOfCard k S j ≤ cyclesOfCard k S j := by
  rintro _ ⟨c, hc, rfl⟩
  exact ⟨supp_bd k hS hc, bd_bd k c⟩

theorem finiteDimensional_cyclesOfCard {j : ℕ} (hfin : (faces S j).Finite) :
    Module.Finite k (cyclesOfCard k S j) := by
  have := hfin.to_subtype
  have : Module.Finite k (Finsupp.supported k k (faces S j)) :=
    Module.Finite.equiv (Finsupp.supportedEquivFinsupp _).symm
  exact Submodule.finiteDimensional_of_le inf_le_left

/-- The dimension of the homology is the dimension of the cycles minus that of the boundaries. -/
theorem finrank_homologyOfCard_add (hS : ∀ s ∈ S, ∀ t ⊆ s, t ∈ S) {j : ℕ}
    (hfin : (faces S j).Finite) :
    finrank k (homologyOfCard k S j) + finrank k (boundariesOfCard k S j) =
      finrank k (cyclesOfCard k S j) := by
  have := finiteDimensional_cyclesOfCard (k := k) hfin
  have h := finrank_map_add_finrank_inf_ker (cyclesOfCard k S j) (boundariesOfCard k S j).mkQ
  rwa [Submodule.ker_mkQ, inf_eq_right.mpr (boundariesOfCard_le hS j)] at h

/-- If every cycle is a boundary, then the homology vanishes. -/
theorem finrank_homologyOfCard_of_acyc {j : ℕ} (h : Acyc k S j) :
    finrank k (homologyOfCard k S j) = 0 := by
  have h₁ : (cyclesOfCard k S j).map (boundariesOfCard k S j).mkQ = ⊥ := by
    refine le_bot_iff.mp (Submodule.map_le_iff_le_comap.mpr ?_)
    rw [Submodule.comap_bot, Submodule.ker_mkQ]
    exact fun z hz => h z hz.1 hz.2
  change finrank k ((cyclesOfCard k S j).map (boundariesOfCard k S j).mkQ) = 0
  rw [h₁]
  exact finrank_bot _ _

/-- The homology vanishes on the chains with `j` vertices if there are no faces with `j` vertices.
-/
theorem finrank_homologyOfCard_of_faces_eq_empty {j : ℕ} (h : faces S j = ∅) :
    finrank k (homologyOfCard k S j) = 0 :=
  finrank_homologyOfCard_of_acyc fun z hz _ => ⟨0, Submodule.zero_mem _, by
    have hz' : z ∈ Finsupp.supported k k (faces S j) := hz
    rw [h, Finsupp.supported_empty, Submodule.mem_bot] at hz'
    rw [hz', map_zero]⟩

open Classical in
/-- **The lowest degree.** The homology in degree `-1` is `k` if there are no vertices, and it is
`0` otherwise. -/
theorem finrank_homologyOfCard_zero (hS : ∀ s ∈ S, ∀ t ⊆ s, t ∈ S) (h₀ : ∅ ∈ S) :
    finrank k (homologyOfCard k S 0) = if ∃ v, {v} ∈ S then 0 else 1 := by
  have hf : faces S 0 = {∅} := by
    ext s
    constructor
    · exact fun hs => card_eq_zero.mp hs.2
    · rintro rfl
      exact ⟨h₀, card_empty⟩
  split_ifs with h
  · obtain ⟨v, hv⟩ := h
    refine finrank_homologyOfCard_of_acyc fun z hz _ =>
      ⟨z ∅ • Finsupp.single {v} 1, Submodule.smul_mem _ _
        (Finsupp.single_mem_supported k 1 ⟨hv, card_singleton v⟩), ?_⟩
    have hz' : z = Finsupp.single ∅ (z ∅) := by
      ext t
      by_cases ht : t = ∅
      · rw [ht, Finsupp.single_eq_same]
      · rw [Finsupp.single_eq_of_ne ht]
        by_contra h'
        have := ((supp_iff k).1 hz t h').2
        exact ht (card_eq_zero.mp this)
    conv_rhs => rw [hz']
    rw [map_smul, bd_single_one, bdFace, sum_singleton, ← insert_empty_eq, erase_insert
      (notMem_empty v)]
    simp [sgn, pos, filter_singleton]
  · have h₁ : faces S 1 = ∅ := Set.eq_empty_of_forall_notMem fun s hs => by
      obtain ⟨v, rfl⟩ := card_eq_one.mp hs.2
      exact h ⟨v, hs.1⟩
    have hb : finrank k (boundariesOfCard k S 0) = 0 := by
      rw [boundariesOfCard, zero_add, h₁, Finsupp.supported_empty, Submodule.map_bot, finrank_bot]
    have hc : cyclesOfCard k S 0 = Finsupp.supported k k (faces S 0) := by
      refine inf_eq_left.mpr fun c hc => ?_
      rw [hf] at hc
      have hc' : c = Finsupp.single ∅ (c ∅) := by
        ext t
        by_cases ht : t = ∅
        · rw [ht, Finsupp.single_eq_same]
        · rw [Finsupp.single_eq_of_ne ht]
          by_contra h'
          exact ht (hc (Finsupp.mem_support_iff.mpr h'))
      rw [LinearMap.mem_ker, hc', bd_single]
      simp [bdFace]
    have := finrank_homologyOfCard_add (k := k) hS (j := 0)
      (by rw [hf]; exact Set.finite_singleton _)
    have hc' : finrank k (cyclesOfCard k S 0) = 1 := by
      rw [hc, finrank_supported, hf, Set.ncard_singleton]
    rwa [hb, hc'] at this

/-- The dimension of the homology does not change under injective relabelling of the vertices. -/
theorem finrank_homologyOfCard_of_image {β : Type*} [LinearOrder β] {f : α → β}
    (hf : Function.Injective f) {T : Set (Finset β)} (hS : ∀ s ∈ S, ∀ t ⊆ s, t ∈ S) (h₀ : ∅ ∈ S)
    (hT : ∀ t, t ∈ T ↔ ∃ s ∈ S, s.image f = t) (j : ℕ) :
    finrank k (homologyOfCard k T j) = finrank k (homologyOfCard k S j) := by
  classical
  cases j with
  | succ d =>
    obtain ⟨e⟩ := GraphComplexes.nonempty_redHom_equiv_of_image k hf hT d
    exact e.finrank_eq.symm
  | zero =>
    have hT' : ∀ t ∈ T, ∀ u ⊆ t, u ∈ T := by
      intro t ht u hu
      obtain ⟨s, hs, rfl⟩ := (hT t).mp ht
      obtain ⟨s', hs', rfl⟩ := subset_image_iff.mp hu
      exact (hT _).mpr ⟨s', hS s hs s' hs', rfl⟩
    rw [finrank_homologyOfCard_zero hS h₀, finrank_homologyOfCard_zero hT'
      ((hT ∅).mpr ⟨∅, h₀, image_empty f⟩)]
    refine if_congr ⟨?_, ?_⟩ rfl rfl
    · rintro ⟨w, hw⟩
      obtain ⟨s, hs, h⟩ := (hT _).mp hw
      have hs' : s.Nonempty := image_nonempty.mp (h ▸ singleton_nonempty w)
      obtain ⟨v, hv⟩ := hs'
      exact ⟨v, hS s hs _ (singleton_subset_iff.mpr hv)⟩
    · rintro ⟨v, hv⟩
      exact ⟨f v, (hT _).mpr ⟨{v}, hv, image_singleton f v⟩⟩

end Chains

section Duality

variable {α : Type*} [LinearOrder α] [Fintype α] {k : Type*} [Field k] {S : Set (Finset α)}

theorem mem_dualFaces {t : Finset α} : t ∈ dualFaces S ↔ tᶜ ∉ S := Iff.rfl

theorem dualFaces_down (hS : ∀ s ∈ S, ∀ t ⊆ s, t ∈ S) :
    ∀ s ∈ dualFaces S, ∀ t ⊆ s, t ∈ dualFaces S := fun _ hs _ ht h =>
  hs (hS _ h _ (compl_subset_compl.mpr ht))

open Classical in
/-- **The highest degree.** Let `S` be a set of proper subsets of a set with `n` elements. The
homology on the chains with `n - 1` vertices is `k` if `S` consists of all proper subsets, and it is
`0` otherwise. -/
theorem finrank_homologyOfCard_pred (hS : ∀ s ∈ S, ∀ t ⊆ s, t ∈ S) (h₁ : univ ∉ S) {j : ℕ}
    (hj : j + 1 = Fintype.card α) :
    finrank k (homologyOfCard k S j) = if ∀ v, ({v}ᶜ : Finset α) ∈ S then 1 else 0 := by
  have : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  -- a cycle is a multiple of the boundary of the simplex
  have hz : ∀ z ∈ cyclesOfCard k S j, ∃ r : k, z = r • bdFace k univ := by
    intro z hz
    obtain ⟨y, hy, hyz⟩ := exists_bd_eq_of_card (R := k) (z := z) (n := j)
      ((supp_iff k).mpr fun s hs => ⟨trivial, ((supp_iff k).mp hz.1 s hs).2⟩) hz.2
    refine ⟨y univ, ?_⟩
    have hy' : y = Finsupp.single univ (y univ) := by
      ext t
      by_cases ht : t = univ
      · rw [ht, Finsupp.single_eq_same]
      · rw [Finsupp.single_eq_of_ne ht]
        by_contra h'
        exact ht ((card_eq_iff_eq_univ t).mp (((supp_iff k).mp hy t h').2.trans hj))
    rw [← hyz, hy', bd_single, Finsupp.single_eq_same]
  have hcoeff : ∀ v : α, bdFace k univ ({v}ᶜ : Finset α) ≠ 0 := by
    intro v
    rw [bdFace_apply, sum_eq_single v]
    · rw [ite_eq_left (by rw [compl_singleton])]
      exact left_ne_zero_of_mul_eq_one (sgn_sq k univ v)
    · intro w _ hwv
      refine ite_eq_right fun h => hwv ?_
      rw [← compl_singleton, compl_inj_iff, singleton_inj] at h
      exact h
    · exact fun h => absurd (mem_univ v) h
  split_ifs with h
  · have hf : (faces S j).Finite := Set.toFinite _
    have hempty : faces S (j + 1) = ∅ := Set.eq_empty_of_forall_notMem fun s hs =>
      h₁ ((card_eq_iff_eq_univ s).mp (hs.2.trans hj) ▸ hs.1)
    have hb : finrank k (boundariesOfCard k S j) = 0 := by
      rw [boundariesOfCard, hempty, Finsupp.supported_empty, Submodule.map_bot, finrank_bot]
    have hc : cyclesOfCard k S j = k ∙ bdFace k univ := by
      refine le_antisymm (fun z hz' => ?_) ?_
      · obtain ⟨r, rfl⟩ := hz z hz'
        exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
      · rw [Submodule.span_singleton_le_iff_mem]
        refine ⟨?_, bd_bdFace k univ⟩
        rw [bdFace]
        refine Submodule.sum_mem _ fun v _ => Submodule.smul_mem _ _
          (Finsupp.single_mem_supported k 1 ⟨compl_singleton v ▸ h v, ?_⟩)
        rw [card_erase_of_mem (mem_univ v), card_univ]
        omega
    have := finrank_homologyOfCard_add (k := k) hS hf
    rw [hb, add_zero] at this
    rw [this, hc]
    refine finrank_span_singleton fun h0 => ?_
    obtain ⟨v⟩ := ‹Nonempty α›
    exact hcoeff v (by rw [h0]; rfl)
  · push Not at h
    obtain ⟨v, hv⟩ := h
    refine finrank_homologyOfCard_of_acyc fun z hz₁ hz₂ => ⟨0, Submodule.zero_mem _, ?_⟩
    obtain ⟨r, rfl⟩ := hz z ⟨hz₁, hz₂⟩
    have h0 : (r • bdFace k univ) ({v}ᶜ : Finset α) = 0 := by
      by_contra h'
      exact hv ((supp_iff k).mp hz₁ _ h').1
    rw [Finsupp.smul_apply, smul_eq_mul] at h0
    rw [(mul_eq_zero.mp h0).resolve_right (hcoeff v), zero_smul, map_zero]

/-- **Alexander duality over a field, in all degrees.** Let `S` be a set of proper subsets of a set
with `n` elements that is closed under subsets and contains `∅`. If `a + b + 1 = n`, then the
reduced homology of `S` in degree `a - 1` and the reduced homology of `dualFaces S` in degree
`b - 1` have the same dimension. -/
theorem finrank_homologyOfCard_dualFaces (hS : ∀ s ∈ S, ∀ t ⊆ s, t ∈ S) (h₀ : ∅ ∈ S)
    (h₁ : univ ∉ S) {a b : ℕ} (hab : a + b + 1 = Fintype.card α) :
    finrank k (homologyOfCard k (dualFaces S) b) = finrank k (homologyOfCard k S a) := by
  classical
  have hd₀ : ∅ ∈ dualFaces S := by rwa [mem_dualFaces, compl_empty]
  have hd₁ : univ ∉ dualFaces S := by rwa [mem_dualFaces, compl_univ, not_not]
  cases a with
  | zero =>
    rw [finrank_homologyOfCard_zero hS h₀, finrank_homologyOfCard_pred (dualFaces_down hS) hd₁
      (by omega)]
    simp only [mem_dualFaces, compl_compl]
    by_cases h : ∃ v, {v} ∈ S
    · rw [ite_eq_left h, ite_eq_right (by push Not; exact h)]
    · rw [ite_eq_right h, ite_eq_left (by push Not at h; exact h)]
  | succ i =>
    cases b with
    | zero =>
      rw [finrank_homologyOfCard_zero (dualFaces_down hS) hd₀,
        finrank_homologyOfCard_pred hS h₁ (by omega)]
      simp only [mem_dualFaces]
      by_cases h : ∃ v, ({v}ᶜ : Finset α) ∉ S
      · rw [ite_eq_left h, ite_eq_right (by push Not; exact h)]
      · rw [ite_eq_right h, ite_eq_left (by push Not at h; exact h)]
    | succ d =>
      rw [finrank_homologyOfCard_succ, finrank_homologyOfCard_succ,
        ← (alexanderDualityEquiv (R := k) hS (i := i) (d := d) (by omega)).finrank_eq,
        (redCohomDualEquiv (dualFaces_down hS) d).finrank_eq, Subspace.dual_finrank_eq]

end Duality

end TopComb.PolyhedralProducts
