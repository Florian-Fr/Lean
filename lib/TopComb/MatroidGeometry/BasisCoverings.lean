module

public import TopComb.MatroidGeometry.ModularCircuits
public import Mathlib.Combinatorics.Matroid.Rank.ENat

/-!
# Bases of a matroid that cover a finite set

Every element `u` of a matroid `M` has a set `N u ⊆ κ` of neighbors in a finite set `κ`. This module
gives conditions for a base `B` that covers `κ`: every `i ∈ κ` is in `N b` for some `b ∈ B`.

* `exists_isBase_mem_forall_exists_mem`, `exists_isBase_forall_exists_mem`: it suffices that
  every spanning set whose complement has rank less than `|κ|` covers `κ`. The base can be chosen
  such that it contains a given nonloop `e` with `N e ≠ ∅`.
* `exists_isBase_mem_of_union_isCocircuit`, `exists_isBase_of_union_isCocircuit`: if the rank is at
  least `|κ|`, it suffices that `B ∪ C` covers `κ` for every base `B` and every cocircuit `C`.
* `exists_isBase_of_isCocircuit_union_isCocircuit`: if the rank is at least `|κ|` and all sets `N u`
  are nonempty, it suffices that `C ∪ D` covers `κ` for all cocircuits `C ≠ D`.

The proofs exchange elements of a base that are not needed, as in the theorems of Section 2.2 of
G. Loho and R. Sanyal, *Tropical Carathéodory with Matroids*, arXiv:1912.11262.

The module also contains two lemmas on cocircuits: `indep_insert_iff_exists_isCocircuit` and
`exists_isBase_union_isCocircuit_subset`.
-/

@[expose] public section

open Set Matroid

namespace TopComb.MatroidGeometry

variable {α κ : Type*} {M : Matroid α} {A U : Set α} {e : α} {N : α → Set κ}

/-- An independent set `A` remains independent with an additional element `e` if and only if there
is a cocircuit that contains `e` and is disjoint from `A` (Lemma 2 of J. E. Dawson, *Optimal matroid
bases: an algorithm based on cocircuits* (1980); Lemma 2.2 of arXiv:1912.11262). -/
theorem indep_insert_iff_exists_isCocircuit (hA : M.Indep A) (he : e ∈ M.E \ A) :
    M.Indep (insert e A) ↔ ∃ C, M.IsCocircuit C ∧ e ∈ C ∧ C ∩ A = ∅ := by
  constructor
  · intro h
    obtain ⟨C, hC, heC, hd⟩ := exists_isCocircuit_of_notMem_closure hA.subset_ground he.1
      ((hA.notMem_closure_iff_of_notMem he.2 he.1).2 h)
    exact ⟨C, hC, heC, (disjoint_iff_inter_eq_empty.1 hd.symm)⟩
  · rintro ⟨C, hC, heC, hCA⟩
    by_contra h
    have hD : M.Dep (insert e A) := ⟨h, insert_subset he.1 hA.subset_ground⟩
    obtain ⟨K, hKA, hK⟩ := hD.exists_isCircuit_subset
    have heK : e ∈ K := by
      by_contra heK
      exact hK.dep.not_indep (hA.subset fun x hx => (hKA hx).resolve_left fun h => heK (h ▸ hx))
    refine hK.inter_isCocircuit_ne_singleton hC (e := e) (Subset.antisymm (fun x hx => ?_)
      (singleton_subset_iff.2 ⟨heK, heC⟩))
    refine (hKA hx.1).resolve_right fun hxA => ?_
    exact (hCA ▸ (⟨hx.2, hxA⟩ : x ∈ C ∩ A) : x ∈ (∅ : Set α))

/-- A spanning set whose complement is not spanning contains a base and a cocircuit. -/
theorem exists_isBase_union_isCocircuit_subset (hU : M.Spanning U)
    (hr : M.eRk (M.E \ U) < M.eRank) : ∃ B C, M.IsBase B ∧ M.IsCocircuit C ∧ B ∪ C ⊆ U := by
  obtain ⟨B, hB, hBU⟩ := hU.exists_isBase_subset
  have h1 : ¬M.E ⊆ M.closure (M.E \ U) := fun h => hr.ne
    (Spanning.eRk_eq ((spanning_iff_ground_subset_closure sdiff_subset).2 h))
  obtain ⟨f, hf, hfU⟩ := not_subset.1 h1
  obtain ⟨C, hC, -, hd⟩ := exists_isCocircuit_of_notMem_closure sdiff_subset hf hfU
  refine ⟨B, C, hB, hC, union_subset hBU fun x hx => ?_⟩
  by_contra hxU
  exact disjoint_left.1 hd ⟨hC.subset_ground hx, hxU⟩ hx

section Coverings

variable [Fintype κ]

/-- **A base that covers a finite set and contains a given element.** Let every element `u` of a
matroid have a set `N u ⊆ κ` of neighbors. If every spanning set whose complement has rank less than
`|κ|` covers `κ`, then for every nonloop `e` with `N e ≠ ∅` there is a base that contains `e` and
covers `κ`. -/
theorem exists_isBase_mem_forall_exists_mem (he : M.IsNonloop e) (hNe : (N e).Nonempty)
    (h : ∀ U, M.Spanning U → M.eRk (M.E \ U) < Fintype.card κ → ∀ i, ∃ u ∈ U, i ∈ N u) :
    ∃ B, M.IsBase B ∧ e ∈ B ∧ ∀ i, ∃ b ∈ B, i ∈ N b := by
  classical
  -- a base with a maximal set of neighbors
  obtain ⟨B₀, hB₀, heB₀⟩ := he.exists_mem_isBase
  obtain ⟨B, ⟨hB, heB⟩, hmax⟩ := exists_maximalFor_of_wellFoundedGT
    (fun B => M.IsBase B ∧ e ∈ B) (fun B => {i | ∃ b ∈ B, i ∈ N b}) ⟨B₀, hB₀, heB₀⟩
  refine ⟨B, hB, heB, ?_⟩
  by_contra! hcon
  obtain ⟨l, hl⟩ := hcon
  obtain ⟨i₀, hi₀⟩ := hNe
  -- fewer than `|κ|` elements of `B` that have the same neighbors
  let g : κ → α := fun i => if hi : i ≠ i₀ ∧ ∃ b ∈ B, i ∈ N b then hi.2.choose else e
  have hgB : ∀ i, g i ∈ B := fun i => by
    by_cases hi : i ≠ i₀ ∧ ∃ b ∈ B, i ∈ N b
    · simp only [g, dite_eq_left hi]
      exact hi.2.choose_spec.1
    · simpa only [g, dite_eq_right hi] using heB
  have hgN : ∀ i, (∃ b ∈ B, i ∈ N b) → i ∈ N (g i) := fun i hi' => by
    by_cases hi : i ≠ i₀ ∧ ∃ b ∈ B, i ∈ N b
    · simp only [g, dite_eq_left hi]
      exact hi.2.choose_spec.2
    · obtain rfl : i = i₀ := by
        by_contra h0
        exact hi ⟨h0, hi'⟩
      simpa only [g, dite_eq_right hi] using hi₀
  have hl₀ : i₀ ≠ l := fun h0 => hl e heB (h0 ▸ hi₀)
  have hg₀ : g i₀ = e := dite_eq_right fun h => h.1 rfl
  have hgl : g l = e := dite_eq_right fun h => by
    obtain ⟨b, hb, hlb⟩ := h.2
    exact hl b hb hlb
  have hcard : (range g).encard < Fintype.card κ := by
    have h1 : range g = g '' {l}ᶜ := by
      refine Subset.antisymm ?_ (image_subset_range _ _)
      rintro _ ⟨i, rfl⟩
      by_cases hi : i = l
      · exact ⟨i₀, hl₀, by rw [hi, hgl, hg₀]⟩
      · exact ⟨i, hi, rfl⟩
    rw [h1]
    refine (encard_image_le _ _).trans_lt ?_
    rw [← ENat.card_eq_coe_fintype_card, ← encard_univ]
    exact (toFinite _).encard_lt_encard (ssubset_univ_iff.2 fun h2 =>
      (h2 ▸ mem_univ l : l ∈ ({l}ᶜ : Set κ)) rfl)
  have hSB : range g ⊆ B := range_subset_iff.2 hgB
  -- the exchange
  obtain ⟨u, huU, hlu⟩ := h (B ∪ (M.E \ M.closure (range g)))
    (hB.spanning.superset subset_union_left (union_subset hB.subset_ground sdiff_subset))
    ((M.eRk_mono fun x hx => by
      by_contra hxS
      exact hx.2 (.inr ⟨hx.1, hxS⟩)).trans_lt
        (((M.eRk_closure_eq _).trans_le (M.eRk_le_encard _)).trans_lt hcard)) l
  have huB : u ∉ B := fun huB => hl u huB hlu
  obtain ⟨huE, huS⟩ := huU.resolve_left huB
  obtain ⟨B', hB', hsub⟩ := (((hB.indep.subset hSB).insert_indep_iff_of_notMem
    fun h => huB (hSB h)).2 ⟨huE, huS⟩).exists_isBase_superset
  have h1 := hmax (j := B') ⟨hB', hsub (.inr ⟨i₀, hg₀⟩)⟩ fun i hi =>
    ⟨g i, hsub (.inr (mem_range_self i)), hgN i hi⟩
  obtain ⟨b, hb, hlb⟩ := h1 ⟨u, hsub (mem_insert _ _), hlu⟩
  exact hl b hb hlb

/-- **A base that covers a finite set.** Let every element `u` of a matroid have a set `N u ⊆ κ` of
neighbors. If every spanning set whose complement has rank less than `|κ|` covers `κ`, then some
base covers `κ`. -/
theorem exists_isBase_forall_exists_mem
    (h : ∀ U, M.Spanning U → M.eRk (M.E \ U) < Fintype.card κ → ∀ i, ∃ u ∈ U, i ∈ N u) :
    ∃ B, M.IsBase B ∧ ∀ i, ∃ b ∈ B, i ∈ N b := by
  rcases isEmpty_or_nonempty κ with hκ | ⟨⟨i⟩⟩
  · obtain ⟨B, hB⟩ := M.exists_isBase
    exact ⟨B, hB, fun i => (hκ.false i).elim⟩
  obtain ⟨B, hB⟩ := M.exists_isBase
  have hBl : B ⊆ M.E \ M.loops := fun b hb =>
    ⟨hB.subset_ground hb, (hB.indep.isNonloop_of_mem hb).not_isLoop⟩
  obtain ⟨e, he, hie⟩ := h (M.E \ M.loops) (hB.spanning.superset hBl sdiff_subset) (by
    rw [sdiff_sdiff_cancel_left M.loops_subset_ground, M.eRk_loops]
    exact_mod_cast Fintype.card_pos_iff.2 ⟨i⟩) i
  obtain ⟨B', hB', -, h'⟩ := exists_isBase_mem_forall_exists_mem ⟨he.2, he.1⟩ ⟨i, hie⟩ h
  exact ⟨B', hB', h'⟩

/-- If the rank of a matroid is at least `|κ|` and `B ∪ C` covers `κ` for every base `B` and every
cocircuit `C`, then for every nonloop `e` with neighbors there is a base that contains `e` and
covers `κ`. -/
theorem exists_isBase_mem_of_union_isCocircuit (hr : Fintype.card κ ≤ M.eRank)
    (he : M.IsNonloop e) (hNe : (N e).Nonempty)
    (h : ∀ B C, M.IsBase B → M.IsCocircuit C → ∀ i, ∃ u ∈ B ∪ C, i ∈ N u) :
    ∃ B, M.IsBase B ∧ e ∈ B ∧ ∀ i, ∃ b ∈ B, i ∈ N b := by
  refine exists_isBase_mem_forall_exists_mem he hNe fun U hU hUr i => ?_
  obtain ⟨B, C, hB, hC, hsub⟩ := exists_isBase_union_isCocircuit_subset hU (hUr.trans_le hr)
  obtain ⟨u, hu, hi⟩ := h B C hB hC i
  exact ⟨u, hsub hu, hi⟩

/-- If the rank of a matroid is at least `|κ|` and `B ∪ C` covers `κ` for every base `B` and every
cocircuit `C`, then some base covers `κ`. -/
theorem exists_isBase_of_union_isCocircuit (hr : Fintype.card κ ≤ M.eRank)
    (h : ∀ B C, M.IsBase B → M.IsCocircuit C → ∀ i, ∃ u ∈ B ∪ C, i ∈ N u) :
    ∃ B, M.IsBase B ∧ ∀ i, ∃ b ∈ B, i ∈ N b := by
  refine exists_isBase_forall_exists_mem fun U hU hUr i => ?_
  obtain ⟨B, C, hB, hC, hsub⟩ := exists_isBase_union_isCocircuit_subset hU (hUr.trans_le hr)
  obtain ⟨u, hu, hi⟩ := h B C hB hC i
  exact ⟨u, hsub hu, hi⟩

/-- If a set with at least `|κ|` elements, all of which have neighbors, does not cover `κ`, then it
has two elements each of which can be omitted without changing the set of neighbors. -/
private theorem exists_pair_redundant {B : Set α} (hB : Fintype.card κ ≤ B.encard)
    (hN : ∀ b ∈ B, (N b).Nonempty) {l : κ} (hl : ∀ b ∈ B, l ∉ N b) :
    ∃ p ∈ B, ∃ q ∈ B, p ≠ q ∧ ∀ x, x = p ∨ x = q →
      ∀ i, (∃ b ∈ B, i ∈ N b) → ∃ b ∈ B \ {x}, i ∈ N b := by
  classical
  let T : Set κ := {i | ∃ b ∈ B, i ∈ N b}
  have hT : T.encard < B.encard := by
    refine lt_of_lt_of_le ?_ hB
    rw [← ENat.card_eq_coe_fintype_card, ← encard_univ]
    refine (toFinite _).encard_lt_encard (ssubset_univ_iff.2 fun h2 => ?_)
    obtain ⟨b, hb, hlb⟩ : l ∈ T := h2 ▸ mem_univ l
    exact hl b hb hlb
  have key : ∀ g : κ → α, ∃ p ∈ B, ∀ i ∈ T, g i ≠ p := fun g => by
    by_contra! hcon
    exact absurd ((encard_le_encard (s := B) (t := g '' T) fun p hp =>
      (hcon p hp).imp fun i hi => hi).trans (encard_image_le _ _)) (not_le.2 hT)
  have : Nonempty α := (encard_pos.1 (pos_of_gt hT)).to_type
  choose! g hgB hgN using fun (i : κ) (hi : i ∈ T) => hi
  obtain ⟨p, hp, hpg⟩ := key g
  obtain ⟨j, hj⟩ := hN p hp
  obtain ⟨q, hq, hqg⟩ := key (Function.update g j p)
  have hpq : p ≠ q := by simpa using hqg j ⟨p, hp, hj⟩
  refine ⟨p, hp, q, hq, hpq, ?_⟩
  rintro x (rfl | rfl) i hi
  · exact ⟨g i, ⟨hgB i hi, hpg i hi⟩, hgN i hi⟩
  · by_cases hij : i = j
    · exact ⟨p, ⟨hp, hpq⟩, hij ▸ hj⟩
    · refine ⟨g i, ⟨hgB i hi, ?_⟩, hgN i hi⟩
      simpa [hij] using hqg i hi

/-- **A base that covers a finite set, for unions of two cocircuits.** Let the rank of a matroid be
at least `|κ|`, and let every element `u` have a nonempty set `N u ⊆ κ` of neighbors. If `C ∪ D`
covers `κ` for any two distinct cocircuits `C` and `D`, then some base covers `κ`. -/
theorem exists_isBase_of_isCocircuit_union_isCocircuit (hr : Fintype.card κ ≤ M.eRank)
    (hN : ∀ u, (N u).Nonempty)
    (h : ∀ C D, M.IsCocircuit C → M.IsCocircuit D → C ≠ D → ∀ i, ∃ u ∈ C ∪ D, i ∈ N u) :
    ∃ B, M.IsBase B ∧ ∀ i, ∃ b ∈ B, i ∈ N b := by
  obtain ⟨B, hB, hmax⟩ := exists_maximalFor_of_wellFoundedGT
    M.IsBase (fun B => {i | ∃ b ∈ B, i ∈ N b}) M.exists_isBase
  refine ⟨B, hB, ?_⟩
  by_contra! hcon
  obtain ⟨l, hl⟩ := hcon
  obtain ⟨p, hp, q, hq, hpq, hred⟩ := exists_pair_redundant (hB.encard_eq_eRank ▸ hr)
    (fun b _ => hN b) hl
  -- an element of one of the two cocircuits has the neighbor `l`
  obtain ⟨u, hu, hlu⟩ := h _ _ (hB.compl_closure_sdiff_singleton_isCocircuit hp)
    (hB.compl_closure_sdiff_singleton_isCocircuit hq) (fun h0 => by
      have h1 : q ∈ M.E \ M.closure (B \ {q}) :=
        ⟨hB.subset_ground hq, hB.indep.notMem_closure_sdiff_of_mem hq⟩
      rw [← h0] at h1
      exact h1.2 (M.subset_closure _ (sdiff_subset.trans hB.subset_ground) ⟨hq, hpq.symm⟩)) l
  obtain ⟨x, hx, hxB, huE, hux⟩ : ∃ x, (x = p ∨ x = q) ∧ x ∈ B ∧ u ∈ M.E ∧
      u ∉ M.closure (B \ {x}) :=
    hu.elim (fun h => ⟨p, .inl rfl, hp, h⟩) fun h => ⟨q, .inr rfl, hq, h⟩
  have hB' := hB.exchange_base_of_notMem_closure hxB hux huE
  obtain ⟨b, hb, hlb⟩ := hmax hB' (fun i hi => by
    obtain ⟨b, hb, hib⟩ := hred x hx i hi
    exact ⟨b, .inr hb, hib⟩) ⟨u, mem_insert _ _, hlu⟩
  exact hl b hb hlb

end Coverings

end TopComb.MatroidGeometry
