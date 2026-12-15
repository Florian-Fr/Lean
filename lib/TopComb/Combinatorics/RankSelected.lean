module

public import TopComb.Combinatorics.Chessboard.OrderedFacets
public import TopComb.Index.GroupRelations
public import Mathlib.Combinatorics.Colex
public import Mathlib.Order.PiLex

/-!
# Rank-selected subset lattices are shellable

`TopComb.RankSelected.Layer n a b` is the poset of the subsets of `Fin n` with between `a` and
`b` elements, ordered by inclusion (a rank selection of the Boolean lattice).

* `TopComb.RankSelected.isShellable`: for `a + d ≤ n`, the order complex of `Layer n a (a + d)` is
  shellable of dimension `d`;
* `TopComb.RankSelected.connGE_layer`: for `a ≤ b ≤ n`, its realization is `(b - a - 1)`-connected.

The facets are the maximal chains `U 0 ⊂ ⋯ ⊂ U d` with `|U i| = a + i`, ordered lexicographically,
each `U i` compared in the colex order; the shelling follows Björner's lexicographic shellings
(A. Björner, *Shellable and Cohen–Macaulay partially ordered sets*, Trans. Amer. Math. Soc. 260
(1980), 159–183; its Theorem 4.1, pp. 170–171, shows that rank selection preserves pure
shellability). For an earlier chain `V` let
`i₀` be the first level where `V` and `U` differ, and `y ∈ V i₀ \ U i₀` smaller than an element of
`U i₀ \ U (i₀ - 1)`. At the largest level `r` with `y ∉ U r` that still has such an element `m`,
exchanging `m` for a smaller element (`y` itself if `r = d`, the element of `U (r + 1) \ U r`
otherwise) gives an earlier chain that differs from `U` only at `U r`, and `U r` is not a set of `V`
since `y ∈ V r`. Every chain extends to a maximal one: list `Fin n` by the size of the smallest set
of the chain containing each element, then by value, and take the initial segments.
-/

@[expose] public section

noncomputable section

open Finset Finset.Colex

namespace TopComb.RankSelected

/-- The subsets of `Fin n` with between `a` and `b` elements, ordered by inclusion. -/
abbrev Layer (n a b : ℕ) := {S : Finset (Fin n) // a ≤ S.card ∧ S.card ≤ b}

variable {n a d : ℕ}

/-- The maximal chains `U 0 ⊂ U 1 ⊂ ⋯ ⊂ U d` of subsets of `Fin n` with `|U i| = a + i`. -/
abbrev MaxChain (n a d : ℕ) :=
  {U : Fin (d + 1) → Finset (Fin n) // (∀ i, (U i).card = a + i) ∧ Monotone U}

/-- The level `i` of a maximal chain, as an element of `Layer n a (a + d)`. -/
def level (U : MaxChain n a d) (i : Fin (d + 1)) : Layer n a (a + d) :=
  ⟨U.1 i, by rw [U.2.1 i]; omega, by rw [U.2.1 i]; omega⟩

/-- The facet of the order complex given by a maximal chain. -/
def facet (U : MaxChain n a d) : Finset (Layer n a (a + d)) :=
  univ.image (level U)

/-- The sort key of a facet: its sets, read from the bottom, in the lexicographic order, each set
in the colex order. -/
def key (U : MaxChain n a d) : Lex (Fin (d + 1) → Colex (Finset (Fin n))) :=
  toLex fun i => toColex (U.1 i)

theorem key_injective : Function.Injective (key (n := n) (a := a) (d := d)) := by
  intro U V h
  refine Subtype.ext (funext fun i => ?_)
  have := congrFun (congrArg ofLex h) i
  simpa [key] using this

theorem eq_of_card_eq {U V : MaxChain n a d} {i j : Fin (d + 1)} (h : U.1 i = V.1 j) : i = j := by
  have := congrArg Finset.card h
  rw [U.2.1 i, V.2.1 j] at this
  exact Fin.ext (by omega)

theorem level_injective (U : MaxChain n a d) : Function.Injective (level U) := fun _ _ h =>
  eq_of_card_eq (U := U) (V := U) (congrArg Subtype.val h)

theorem mem_facet {U : MaxChain n a d} {S : Layer n a (a + d)} :
    S ∈ facet U ↔ ∃ i, U.1 i = S.1 := by
  simp only [facet, mem_image, mem_univ, true_and]
  exact ⟨fun ⟨i, hi⟩ => ⟨i, congrArg Subtype.val hi⟩, fun ⟨i, hi⟩ => ⟨i, Subtype.ext hi⟩⟩

theorem card_facet (U : MaxChain n a d) : (facet U).card = d + 1 := by
  rw [facet, card_image_of_injective _ (level_injective U), card_univ, Fintype.card_fin]

theorem isChain_facet (U : MaxChain n a d) :
    IsChain (· ≤ ·) ((facet U : Finset (Layer n a (a + d))) : Set (Layer n a (a + d))) := by
  intro S hS T hT _
  obtain ⟨i, hi⟩ := mem_facet.1 hS
  obtain ⟨j, hj⟩ := mem_facet.1 hT
  rcases le_total i j with h | h
  · exact Or.inl (show S.1 ⊆ T.1 from hi ▸ hj ▸ U.2.2 h)
  · exact Or.inr (show T.1 ⊆ S.1 from hi ▸ hj ▸ U.2.2 h)

/-! ### The exchange property -/

/-- Exchanging an element `m` of the level `r` that is not in the lower levels for a smaller
element `t` that is in the upper levels gives a maximal chain. -/
private def exchange (U : MaxChain n a d) (r : Fin (d + 1)) (m t : Fin n) (hm : m ∈ U.1 r)
    (hmlow : ∀ j < r, m ∉ U.1 j) (htr : t ∉ U.1 r) (htup : ∀ j, r < j → t ∈ U.1 j) :
    MaxChain n a d :=
  ⟨Function.update U.1 r (insert t ((U.1 r).erase m)), by
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · rcases eq_or_ne r i with rfl | hi
      · rw [Function.update_self, card_insert_of_notMem (fun h => htr (mem_of_mem_erase h)),
          card_erase_of_mem hm, U.2.1 r]
        have : 0 < a + (r : ℕ) := by
          have := U.2.1 r
          have : 0 < (U.1 r).card := card_pos.2 ⟨m, hm⟩
          omega
        omega
      · rw [Function.update_of_ne hi.symm, U.2.1 i]
    · by_cases hi : i = r <;> by_cases hj : j = r
      · subst hi hj
        exact le_rfl
      · subst hi
        rw [Function.update_self, Function.update_of_ne hj]
        have hlt : i < j := lt_of_le_of_ne hij (Ne.symm hj)
        intro x hx
        rcases mem_insert.1 hx with rfl | hx
        · exact htup j hlt
        · exact U.2.2 hij (mem_of_mem_erase hx)
      · subst hj
        rw [Function.update_self, Function.update_of_ne hi]
        have hlt : i < j := lt_of_le_of_ne hij hi
        intro x hx
        refine mem_insert_of_mem (mem_erase.2 ⟨?_, U.2.2 hij hx⟩)
        rintro rfl
        exact hmlow i hlt hx
      · rw [Function.update_of_ne hi, Function.update_of_ne hj]
        exact U.2.2 hij⟩

private theorem key_exchange_lt (U : MaxChain n a d) (r : Fin (d + 1)) (m t : Fin n)
    (hm : m ∈ U.1 r) (hmlow : ∀ j < r, m ∉ U.1 j) (htr : t ∉ U.1 r) (htup : ∀ j, r < j → t ∈ U.1 j)
    (htm : t < m) : key (exchange U r m t hm hmlow htr htup) < key U := by
  change toLex (toColex ∘ Function.update U.1 r _) < toLex (toColex ∘ U.1)
  rw [Function.comp_update, Pi.toLex_update_lt_self_iff]
  refine toColex_lt_toColex_iff_exists_forall_lt.2 ⟨m, hm, ?_, fun b hb hbU => ?_⟩
  · intro h
    rcases mem_insert.1 h with h | h
    · exact (lt_irrefl _ (h ▸ htm))
    · exact (notMem_erase m _) h
  · rcases mem_insert.1 hb with rfl | hb
    · exact htm
    · exact (hbU (mem_of_mem_erase hb)).elim

private theorem exchange_apply_of_ne (U : MaxChain n a d) (r : Fin (d + 1)) (m t : Fin n)
    (hm : m ∈ U.1 r) (hmlow : ∀ j < r, m ∉ U.1 j) (htr : t ∉ U.1 r)
    (htup : ∀ j, r < j → t ∈ U.1 j) {i : Fin (d + 1)} (hi : i ≠ r) :
    (exchange U r m t hm hmlow htr htup).1 i = U.1 i :=
  Function.update_of_ne hi _ _

private theorem exchange_apply_ne (U : MaxChain n a d) (r : Fin (d + 1)) (m t : Fin n)
    (hm : m ∈ U.1 r) (hmlow : ∀ j < r, m ∉ U.1 j) (htr : t ∉ U.1 r)
    (htup : ∀ j, r < j → t ∈ U.1 j) :
    (exchange U r m t hm hmlow htr htup).1 r ≠ U.1 r := by
  change Function.update U.1 r _ r ≠ _
  rw [Function.update_self]
  intro h
  have : m ∈ insert t ((U.1 r).erase m) := by rw [h]; exact hm
  rcases mem_insert.1 this with h' | h'
  · exact htr (h' ▸ hm)
  · exact notMem_erase m _ h'

/-- **The exchange property** of the lexicographic order of the maximal chains. -/
theorem exists_exchange {U V : MaxChain n a d} (hVU : key V < key U) :
    ∃ c, key c < key U ∧ ∃ x ∈ facet U \ facet V, facet c ∩ facet U = (facet U).erase x := by
  classical
  obtain ⟨i₀, hagree, hlt⟩ := hVU
  have hagree' : ∀ j < i₀, V.1 j = U.1 j := fun j hj => by
    have := hagree j hj
    simpa [key] using this
  have hlt' : toColex (V.1 i₀) < toColex (U.1 i₀) := by simpa [key] using hlt
  obtain ⟨k, hkU, hkV, hk⟩ := toColex_lt_toColex_iff_exists_forall_lt.1 hlt'
  -- an element `y ∈ V i₀ \ U i₀`, smaller than `k`
  obtain ⟨y, hyV, hyU⟩ : ∃ y ∈ V.1 i₀, y ∉ U.1 i₀ := by
    by_contra! h
    have hsub : V.1 i₀ ⊆ U.1 i₀ := h
    have := eq_of_subset_of_card_le hsub (by rw [U.2.1, V.2.1])
    exact hkV (this ▸ hkU)
  have hyk : y < k := hk y hyV hyU
  have hklow : ∀ j < i₀, k ∉ U.1 j := fun j hj hkj =>
    hkV (V.2.2 hj.le (hagree' j hj ▸ hkj))
  -- the largest level `r` with `y ∉ U r` that has an element above `y` outside the lower levels
  let Q : Fin (d + 1) → Prop := fun r => y ∉ U.1 r ∧ ∃ m ∈ U.1 r, (∀ j < r, m ∉ U.1 j) ∧ y < m
  have hQ : (univ.filter Q).Nonempty := ⟨i₀, mem_filter.2 ⟨mem_univ _, hyU, k, hkU, hklow, hyk⟩⟩
  set r := (univ.filter Q).max' hQ with hr
  have hQr : Q r := (mem_filter.1 ((univ.filter Q).max'_mem hQ)).2
  have hmax : ∀ j, Q j → j ≤ r := fun j hj =>
    (univ.filter Q).le_max' j (mem_filter.2 ⟨mem_univ _, hj⟩)
  have hi₀r : i₀ ≤ r := hmax i₀ ⟨hyU, k, hkU, hklow, hyk⟩
  obtain ⟨hyr, m, hm, hmlow, hym⟩ := hQr
  -- the element `t` to exchange for `m`
  obtain ⟨t, htr, htup, htm⟩ : ∃ t, t ∉ U.1 r ∧ (∀ j, r < j → t ∈ U.1 j) ∧ t < m := by
    by_cases hrd : (r : ℕ) = d
    · refine ⟨y, hyr, fun j hj => ?_, hym⟩
      have := j.is_lt
      exact absurd hj (not_lt.2 (Fin.le_iff_val_le_val.2 (by omega)))
    · let r' : Fin (d + 1) := ⟨r + 1, by have := r.is_lt; omega⟩
      have hrr' : r < r' := Fin.lt_def.2 (by simp [r'])
      obtain ⟨x, hxr, hxins⟩ := exists_eq_insert_iff.2
        ⟨U.2.2 hrr'.le, by rw [U.2.1, U.2.1]; simp [r']; omega⟩
      have hxup : ∀ j, r < j → x ∈ U.1 j := fun j hj =>
        U.2.2 (Fin.le_iff_val_le_val.2 (by simp [r']; exact hj)) (hxins ▸ mem_insert_self x _)
      refine ⟨x, hxr, hxup, ?_⟩
      by_cases hyr' : y ∈ U.1 r'
      · rw [← hxins] at hyr'
        rcases mem_insert.1 hyr' with rfl | h
        · exact hym
        · exact (hyr h).elim
      · have hnot : ¬ Q r' := fun h => absurd (hmax r' h) (not_le.2 hrr')
        have hxy : x ≤ y := by
          by_contra! hxy
          refine hnot ⟨hyr', x, hxins ▸ mem_insert_self x _, fun j hj hxj => ?_, hxy⟩
          have hj' : (j : ℕ) < r + 1 := hj
          exact hxr (U.2.2 (Fin.le_iff_val_le_val.2 (by omega)) hxj)
        have hxy' : x ≠ y := by
          rintro rfl
          exact hyr' (hxins ▸ mem_insert_self _ _)
        exact (lt_of_le_of_ne hxy hxy').trans hym
  refine ⟨exchange U r m t hm hmlow htr htup, key_exchange_lt U r m t hm hmlow htr htup htm,
    level U r, mem_sdiff.2 ⟨mem_image_of_mem _ (mem_univ _), fun h => ?_⟩, ?_⟩
  · obtain ⟨i, hi⟩ := mem_facet.1 h
    have hir : i = r := eq_of_card_eq (U := V) (V := U) hi
    subst hir
    have hi' : V.1 r = U.1 r := hi
    exact hyr (hi' ▸ V.2.2 hi₀r hyV)
  · ext S
    simp only [mem_inter, mem_erase, mem_facet]
    constructor
    · rintro ⟨⟨i, hi⟩, j, hj⟩
      refine ⟨fun hS => ?_, j, hj⟩
      subst hS
      have hir : i = r := eq_of_card_eq (U := exchange U r m t hm hmlow htr htup) (V := U) hi
      subst hir
      exact exchange_apply_ne U r m t hm hmlow htr htup hi
    · rintro ⟨hS, j, hj⟩
      have hjr : j ≠ r := by
        rintro rfl
        exact hS (Subtype.ext hj.symm)
      exact ⟨⟨j, (exchange_apply_of_ne U r m t hm hmlow htr htup hjr).trans hj⟩, j, hj⟩

/-! ### Every chain extends to a maximal chain -/

section Extend

variable (C : Finset (Layer n a (a + d)))

/-- The size of the smallest set of `C` that contains `x` (`n + 1` if there is none). -/
private def rk (x : Fin n) : ℕ :=
  (insert (n + 1) ((C.filter fun S => x ∈ S.1).image fun S => S.1.card)).min'
    (insert_nonempty _ _)

private theorem rk_le {x : Fin n} {S : Layer n a (a + d)} (hS : S ∈ C) (hx : x ∈ S.1) :
    rk C x ≤ S.1.card :=
  min'_le _ _ (mem_insert_of_mem (mem_image_of_mem _ (mem_filter.2 ⟨hS, hx⟩)))

private theorem exists_of_rk_le {x : Fin n} (hx : rk C x ≤ n) :
    ∃ S ∈ C, x ∈ S.1 ∧ S.1.card = rk C x := by
  have hmem := min'_mem (insert (n + 1) ((C.filter fun S => x ∈ S.1).image fun S => S.1.card))
    (insert_nonempty _ _)
  rcases mem_insert.1 hmem with h' | h'
  · exact absurd hx (by rw [rk, h']; omega)
  · obtain ⟨S, hS, hcard⟩ := mem_image.1 h'
    exact ⟨S, (mem_filter.1 hS).1, (mem_filter.1 hS).2, hcard⟩

/-- The order on `Fin n`: by `rk`, then by value. -/
private def ord (x : Fin n) : ℕ ×ₗ ℕ := toLex (rk C x, (x : ℕ))

private theorem ord_injective : Function.Injective (ord C) := fun x y h => by
  have := congrArg (fun p => (ofLex p).2) h
  exact Fin.ext this

/-- The position of `x` in the order `ord`. -/
private def pos (x : Fin n) : ℕ := (univ.filter fun y => ord C y < ord C x).card

private theorem pos_lt_pos {x y : Fin n} (h : ord C x < ord C y) : pos C x < pos C y := by
  refine card_lt_card ⟨fun z hz => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hz).2.trans h⟩,
    fun hsub => ?_⟩
  have := (mem_filter.1 (hsub (mem_filter.2 ⟨mem_univ x, h⟩))).2
  exact lt_irrefl _ this

private theorem pos_lt (x : Fin n) : pos C x < n := by
  have : (univ.filter fun y => ord C y < ord C x) ⊆ univ.erase x := fun y hy =>
    mem_erase.2 ⟨fun h => lt_irrefl _ (h ▸ (mem_filter.1 hy).2), mem_univ _⟩
  have h := card_le_card this
  rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at h
  have := x.is_lt
  exact lt_of_le_of_lt h (by omega)

/-- `pos` as a permutation of `Fin n`. -/
private def posEquiv : Fin n ≃ Fin n :=
  Equiv.ofBijective (fun x => ⟨pos C x, pos_lt C x⟩)
    (Finite.injective_iff_bijective.1 fun x y h => by
      have h' : pos C x = pos C y := congrArg Fin.val h
      rcases lt_trichotomy (ord C x) (ord C y) with hxy | hxy | hxy
      · exact absurd h' (pos_lt_pos C hxy).ne
      · exact ord_injective C hxy
      · exact absurd h' (pos_lt_pos C hxy).ne')

/-- The initial segments of the order `ord`. -/
private def seg (m : ℕ) : Finset (Fin n) := univ.filter fun x => pos C x < m

private theorem card_seg {m : ℕ} (hm : m ≤ n) : (seg C m).card = m := by
  have : seg C m =
      (univ.filter fun k : Fin n => (k : ℕ) < m).map (posEquiv C).symm.toEmbedding := by
    ext x
    simp only [seg, mem_filter, mem_univ, true_and, mem_map_equiv, Equiv.symm_symm]
    rfl
  rw [this, card_map, Fin.card_filter_val_lt]
  omega

private theorem eq_seg (h : a + d ≤ n) (hC : IsChain (· ≤ ·) (C : Set (Layer n a (a + d))))
    {S : Layer n a (a + d)} (hS : S ∈ C) : S.1 = seg C S.1.card := by
  refine eq_of_subset_of_card_le (fun x hx => ?_) (by rw [card_seg C (by omega)])
  refine mem_filter.2 ⟨mem_univ _, ?_⟩
  have hsub : (univ.filter fun y => ord C y < ord C x) ⊆ S.1.erase x := by
    intro y hy
    have hyx := (mem_filter.1 hy).2
    refine mem_erase.2 ⟨fun h => lt_irrefl _ (h ▸ hyx), ?_⟩
    have hrk : rk C y ≤ rk C x := by
      rcases Prod.Lex.lt_iff.1 hyx with h | h
      · exact h.le
      · exact h.1.le
    have hxS := rk_le C hS hx
    obtain ⟨T, hT, hyT, hTcard⟩ := exists_of_rk_le C (x := y) (by have := S.2.2; omega)
    rcases eq_or_ne S T with rfl | hST
    · exact hyT
    rcases hC hS hT hST with hle | hle
    · have := card_le_card (show S.1 ⊆ T.1 from hle)
      have hST' : S.1 = T.1 := eq_of_subset_of_card_le hle (by omega)
      exact hST' ▸ hyT
    · exact (show T.1 ⊆ S.1 from hle) hyT
  have hcard := card_le_card hsub
  rw [card_erase_of_mem hx] at hcard
  have hpos : 0 < S.1.card := card_pos.2 ⟨x, hx⟩
  exact lt_of_le_of_lt hcard (Nat.sub_lt hpos one_pos)

/-- The maximal chain of initial segments of `ord`. -/
private def extend (h : a + d ≤ n) : MaxChain n a d :=
  ⟨fun i => seg C (a + i), fun i => card_seg C (by have := i.is_lt; omega),
    fun i j hij x hx => mem_filter.2 ⟨mem_univ _, by
      have := (mem_filter.1 hx).2
      have : (i : ℕ) ≤ j := hij
      omega⟩⟩

private theorem subset_facet_extend (h : a + d ≤ n)
    (hC : IsChain (· ≤ ·) (C : Set (Layer n a (a + d)))) : C ⊆ facet (extend C h) := by
  intro S hS
  refine mem_facet.2 ⟨⟨S.1.card - a, by have := S.2.2; omega⟩, ?_⟩
  change seg C (a + (S.1.card - a)) = S.1
  rw [Nat.add_sub_cancel' S.2.1]
  exact (eq_seg C h hC hS).symm

end Extend

/-! ### Shellability and connectivity -/

open AbstractSimplicialComplex TauCeti.AbstractSimplicialComplex in
/-- **The rank-selected subset lattices are shellable**: for `a + d ≤ n`, the order complex of the
subsets of `Fin n` with `a` to `a + d` elements is shellable of dimension `d`. The shelling follows
Björner's lexicographic shellings (A. Björner, Trans. Amer. Math. Soc. 260 (1980)). -/
theorem isShellable (h : a + d ≤ n) : (orderComplex (Layer n a (a + d))).IsShellable d := by
  classical
  rw [AbstractSimplicialComplex.isShellable_def]
  refine isShellable_of_keyed_facets (facet (n := n) (a := a) (d := d)) key key_injective
    card_facet (fun σ => ?_) fun V U hVU => exists_exchange hVU
  rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex, mem_orderComplex_iff]
  refine ⟨fun ⟨hne, hch⟩ => ⟨hne, extend σ h, subset_facet_extend σ h hch⟩,
    fun ⟨hne, U, hU⟩ => ⟨hne, (isChain_facet U).mono (by exact_mod_cast hU)⟩⟩

theorem nonempty_layer {b : ℕ} (hab : a ≤ b) (hb : b ≤ n) : Nonempty (Layer n a b) :=
  ⟨⟨univ.filter fun x : Fin n => (x : ℕ) < a, by rw [Fin.card_filter_val_lt]; omega,
    by rw [Fin.card_filter_val_lt]; omega⟩⟩

open AbstractSimplicialComplex TauCeti.AbstractSimplicialComplex in
/-- **Connectivity of the rank-selected subset lattices**: for `a ≤ b ≤ n`, the realization of the
order complex of the subsets of `Fin n` with `a` to `b` elements is `(b - a - 1)`-connected. -/
theorem connGE_layer {b : ℕ} (hab : a ≤ b) (hb : b ≤ n) :
    ConnGE (orderComplex (Layer n a b)).Realization ((b : ℤ) - a - 1) := by
  have := nonempty_layer hab hb
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  rcases d with _ | k
  · have h1 : ConnGE (orderComplex (Layer n a (a + 0))).Realization (-1) :=
      connGE_neg_one_iff.2 ⟨AbstractSimplicialComplex.vertex _ (Classical.arbitrary _)⟩
    exact h1.mono (by push_cast; omega)
  · have := connGE_of_isShellable _ (isShellable (n := n) (a := a) (d := k + 1) hb)
    exact this.mono (by push_cast; omega)

end TopComb.RankSelected
