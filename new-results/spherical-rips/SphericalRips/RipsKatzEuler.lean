import SphericalRips.RipsKatzFace
import TopComb.Polytopes.Eulerian

/-!
# Euler's formula for polytopes of dimension three, in the form used by Katz's count

Katz, *Diameter-extremal subsets of spheres*, Discrete Comput. Geom. **4** (1989), proof of
Theorem 1, counts tight pairs with Euler's formula. This module derives the formula it needs from
the library's face lattices. It uses the diamond property (`TopComb.Polytopes.isThinPoset_faceLattice`)
and the Euler–Poincaré formula (`TopComb.Polytopes.sum_neg_one_pow_affineDim`).

* `sum_card_rank_one_eq`: in a finite graded thin poset of rank `4`, the numbers `v(F)` of atoms
  below the rank-`3` elements `F` sum to twice the number of rank-`2` elements. This is a flag
  count.
* `sum_facet_vertices_sub_two`: **for a polytope `P` of dimension three with vertex set `V`,
  `∑_F (|V ∩ F| - 2) = 2|V| - 4`**, summed over the facets `F`.
-/

noncomputable section

open Finset
open Convex TopComb.Polytopes

namespace SphericalRips

/-! ## A flag count in graded thin posets -/

theorem sum_ite_const {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] (c : ℕ) :
    ∑ x ∈ s, (if p x then c else 0) = c * (s.filter p).card := by
  rw [← sum_filter, sum_const, smul_eq_mul, mul_comm]

section Flag

variable {L : Type*} [PartialOrder L] [BoundedOrder L] [GradeOrder ℕ L] [Fintype L]
  [DecidableEq L] [DecidableLE L]

local notation "g" => grade ℕ

omit [BoundedOrder L] in
/-- In a thin poset, the open interval of a rank-two interval has exactly two elements, namely the
elements of the intermediate rank. -/
theorem card_mid (hthin : Order.IsThinPoset L) {x y : L} (hxy : x ≤ y) (h : g y = g x + 2) :
    (univ.filter fun z => x ≤ z ∧ z ≤ y ∧ g z = g x + 1).card = 2 := by
  obtain ⟨p, q, hpq, hIoo⟩ := (Order.isThinPoset_iff_exists_Ioo_eq_pair).1 hthin x y hxy h
  have e : (univ.filter fun z => x ≤ z ∧ z ≤ y ∧ g z = g x + 1) = {p, q} := by
    ext z
    have hz : z ∈ Set.Ioo x y ↔ z ∈ ({p, q} : Set L) := by rw [hIoo]
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    simp only [Set.mem_Ioo, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rw [← hz]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨lt_of_le_of_ne h1 fun e => ?_, lt_of_le_of_ne h2 fun e => ?_⟩
      · rw [e] at h3; omega
      · rw [e] at h3; omega
    · rintro ⟨h1, h2⟩
      have a1 := grade_strictMono (𝕆 := ℕ) h1
      have a2 := grade_strictMono (𝕆 := ℕ) h2
      exact ⟨h1.le, h2.le, by omega⟩
  rw [e, card_pair hpq]

/-- **The flag count**: in a finite graded thin poset with `grade ⊥ = 0` and `grade ⊤ = 4`, the
numbers of atoms below the rank-`3` elements sum to twice the number of rank-`2` elements. -/
theorem sum_card_rank_one_eq (hthin : Order.IsThinPoset L) (hbot : g (⊥ : L) = 0)
    (htop : g (⊤ : L) = 4) :
    ∑ F ∈ univ.filter (fun F : L => g F = 3), (univ.filter fun v => g v = 1 ∧ v ≤ F).card =
      2 * (univ.filter fun e : L => g e = 2).card := by
  -- the indicator of flags `v ≤ e ≤ F` of ranks `1, 2, 3`
  let f : L → L → L → ℕ := fun F v e =>
    if g F = 3 ∧ g v = 1 ∧ g e = 2 ∧ v ≤ e ∧ e ≤ F then 1 else 0
  -- count by `(F, v)`
  have hFv : ∀ F v, ∑ e, f F v e = if g F = 3 ∧ g v = 1 ∧ v ≤ F then 2 else 0 := by
    intro F v
    simp only [f]
    rw [sum_boole, Nat.cast_id]
    split_ifs with h
    · obtain ⟨hF, hv, hvF⟩ := h
      have e : (univ.filter fun e => g F = 3 ∧ g v = 1 ∧ g e = 2 ∧ v ≤ e ∧ e ≤ F) =
          univ.filter fun z => v ≤ z ∧ z ≤ F ∧ g z = g v + 1 := by
        ext e
        simp only [mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨-, -, he, h1, h2⟩; exact ⟨h1, h2, by omega⟩
        · rintro ⟨h1, h2, he⟩; exact ⟨hF, hv, by omega, h1, h2⟩
      rw [e, card_mid hthin hvF (by omega)]
    · rw [card_eq_zero, filter_eq_empty_iff]
      rintro e - ⟨hF, hv, -, h1, h2⟩
      exact h ⟨hF, hv, h1.trans h2⟩
  -- count by `(e, v)`
  have hev : ∀ e v, ∑ F, f F v e = if g e = 2 ∧ g v = 1 ∧ v ≤ e then 2 else 0 := by
    intro e v
    simp only [f]
    rw [sum_boole, Nat.cast_id]
    split_ifs with h
    · obtain ⟨he, hv, hve⟩ := h
      have e' : (univ.filter fun F => g F = 3 ∧ g v = 1 ∧ g e = 2 ∧ v ≤ e ∧ e ≤ F) =
          univ.filter fun z => e ≤ z ∧ z ≤ ⊤ ∧ g z = g e + 1 := by
        ext F
        simp only [mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨hF, -, -, -, h2⟩; exact ⟨h2, le_top, by omega⟩
        · rintro ⟨h1, -, hF⟩; exact ⟨by omega, hv, he, hve, h1⟩
      rw [e', card_mid hthin (le_top : e ≤ ⊤) (by omega)]
    · rw [card_eq_zero, filter_eq_empty_iff]
      rintro F - ⟨-, hv, he, h1, -⟩
      exact h ⟨he, hv, h1⟩
  have hatoms : ∀ e : L, g e = 2 → (univ.filter fun v => g v = 1 ∧ v ≤ e).card = 2 := by
    intro e he
    rw [← card_mid hthin (bot_le : ⊥ ≤ e) (by omega)]
    congr 1
    ext v
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨hv, h⟩; exact ⟨bot_le, h, by omega⟩
    · rintro ⟨-, h, hv⟩; exact ⟨by omega, h⟩
  have hsum1 : ∑ F, ∑ v, ∑ e, f F v e =
      2 * ∑ F ∈ univ.filter (fun F : L => g F = 3),
        (univ.filter fun v => g v = 1 ∧ v ≤ F).card := by
    simp only [hFv]
    rw [mul_sum, sum_filter]
    refine sum_congr rfl fun F _ => ?_
    rw [sum_ite_const]
    split_ifs with hF
    · rw [filter_congr (fun v _ => (show (g F = 3 ∧ g v = 1 ∧ v ≤ F) ↔ (g v = 1 ∧ v ≤ F) from
        ⟨fun h => h.2, fun h => ⟨hF, h⟩⟩))]
    · rw [filter_false_of_mem fun v _ h => hF h.1, card_empty, mul_zero]
  have hsum2 : ∑ F, ∑ v, ∑ e, f F v e = 4 * (univ.filter fun e : L => g e = 2).card := by
    have e1 : ∑ F, ∑ v, ∑ e, f F v e = ∑ e, ∑ v, ∑ F, f F v e := by
      rw [sum_comm, show (∑ v, ∑ F, ∑ e, f F v e) = ∑ v, ∑ e, ∑ F, f F v e from
        sum_congr rfl fun v _ => sum_comm]
      exact sum_comm
    rw [e1]
    simp only [hev]
    rw [← sum_ite_const]
    refine sum_congr rfl fun e _ => ?_
    rw [sum_ite_const]
    split_ifs with he
    · rw [filter_congr (fun v _ => (show (g e = 2 ∧ g v = 1 ∧ v ≤ e) ↔ (g v = 1 ∧ v ≤ e) from
        ⟨fun h => h.2, fun h => ⟨he, h⟩⟩)), hatoms e he]
    · rw [filter_false_of_mem fun v _ h => he h.1, card_empty, mul_zero]
  omega

end Flag

/-! ## Facets and vertices of a polytope of dimension three -/

section Polytope

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {P : Set E}

open Classical in
/-- **Euler's formula in the form `∑_F (|V ∩ F| - 2) = 2|V| - 4`** for a polytope `P` of dimension
three whose vertex set is the finite set `V`. The sum runs over the facets of `P`, given as the
rank-`3` elements of the face lattice. -/
theorem sum_facet_vertices_sub_two [hP : Fact (IsPolytope P)] [Fintype (FaceLattice P)]
    (hd : affineDim P = 3)
    (V : Finset E) (hV : P.extremePoints ℝ = V) :
    ∑ F ∈ univ.filter (fun F : FaceLattice P => grade ℕ F = 3),
        (((V.filter fun v => v ∈ F.1).card : ℤ) - 2) = 2 * V.card - 4 := by
  have hPne : P.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    rw [h, affineDim_empty] at hd
    exact absurd hd (by norm_num)
  have hbot : grade ℕ (⊥ : FaceLattice P) = 0 := by
    rw [grade_faceLattice, FaceLattice.coe_bot, faceRank_empty]
  have htop : grade ℕ (⊤ : FaceLattice P) = 4 := by
    rw [grade_faceLattice, FaceLattice.coe_top, faceRank_of_nonempty hPne, hd]
  have hle4 : ∀ F : FaceLattice P, grade ℕ F ≤ 4 := fun F =>
    htop ▸ grade_mono (𝕆 := ℕ) le_top
  have hge1 : ∀ F : FaceLattice P, F ≠ ⊥ → 1 ≤ grade ℕ F := fun F hF => by
    have := grade_strictMono (𝕆 := ℕ) (bot_lt_iff_ne_bot.2 hF)
    omega
  have htop_iff : ∀ F : FaceLattice P, grade ℕ F = 4 ↔ F = ⊤ := by
    intro F
    refine ⟨fun h => ?_, fun h => h ▸ htop⟩
    by_contra hne
    have := grade_strictMono (𝕆 := ℕ) (lt_top_iff_ne_top.2 hne)
    omega
  -- the flag count
  have hflag := sum_card_rank_one_eq (L := FaceLattice P) isThinPoset_faceLattice hbot htop
  -- the rank-one elements are the vertices
  have hatom : ∀ F : FaceLattice P, grade ℕ F = 1 ↔ ∃ v ∈ V, F.1 = {v} := by
    intro F
    constructor
    · intro h
      have hne : F.1.Nonempty := FaceLattice.ne_bot_iff.1 fun e => by rw [e, hbot] at h; omega
      rw [grade_faceLattice, faceRank_of_nonempty hne] at h
      have h0 : affineDim F.1 = 0 := by omega
      obtain ⟨v, hv⟩ := hne
      have hsub := (affineDim_eq_zero_iff_subsingleton.1 h0)
      have hF : F.1 = {v} := hsub.eq_singleton_of_mem hv
      have hvP : v ∈ P.extremePoints ℝ := (isFace_singleton_iff hP.out).1 (hF ▸ F.2)
      rw [hV] at hvP
      exact ⟨v, hvP, hF⟩
    · rintro ⟨v, -, hv⟩
      rw [grade_faceLattice, hv, faceRank_of_nonempty (Set.singleton_nonempty v),
        affineDim_singleton]
  have hcount : ∀ F : FaceLattice P,
      (univ.filter fun w : FaceLattice P => grade ℕ w = 1 ∧ w ≤ F).card =
        (V.filter fun v => v ∈ F.1).card := by
    intro F
    refine card_nbij' (fun w => if h : ∃ v ∈ V, w.1 = {v} then h.choose else 0)
      (fun v => if h : v ∈ V then ⟨{v}, (isFace_singleton_iff hP.out).2 (hV ▸ h)⟩ else ⊥)
      ?_ ?_ ?_ ?_
    · intro w hw
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hw
      obtain ⟨hw1, hwF⟩ := hw
      have hex := (hatom w).1 hw1
      simp only [dite_eq_left hex, coe_filter, Set.mem_ofPred_eq]
      obtain ⟨hv, he⟩ := hex.choose_spec
      refine ⟨hv, hwF ?_⟩
      show hex.choose ∈ w.1
      have hs : hex.choose ∈ ({hex.choose} : Set E) := Set.mem_singleton _
      rw [← he] at hs
      exact hs
    · intro v hv
      simp only [coe_filter, Set.mem_ofPred_eq] at hv
      obtain ⟨hvV, hvF⟩ := hv
      simp only [dite_eq_left hvV, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
      refine ⟨(hatom _).2 ⟨v, hvV, rfl⟩, ?_⟩
      show {v} ⊆ F.1
      exact Set.singleton_subset_iff.2 hvF
    · intro w hw
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hw
      have hex := (hatom w).1 hw.1
      simp only [dite_eq_left hex]
      obtain ⟨hv, he⟩ := hex.choose_spec
      rw [dite_eq_left hv]
      exact Subtype.ext he.symm
    · intro v hv
      simp only [coe_filter, Set.mem_ofPred_eq] at hv
      simp only [dite_eq_left hv.1]
      have hex : ∃ u ∈ V, ({v} : Set E) = {u} := ⟨v, hv.1, rfl⟩
      rw [dite_eq_left hex]
      obtain ⟨-, he⟩ := hex.choose_spec
      exact (Set.singleton_eq_singleton_iff.1 he).symm
  have hN1 : (univ.filter fun w : FaceLattice P => grade ℕ w = 1).card = V.card := by
    have := hcount ⊤
    simp only [le_top, and_true] at this
    rw [this]
    congr 1
    refine filter_true_of_mem fun v hv => ?_
    have h' : v ∈ P.extremePoints ℝ := by rw [hV]; exact_mod_cast hv
    exact h'.1
  -- Euler–Poincaré
  have heul := sum_neg_one_pow_affineDim hP.out hPne
  have himg : hP.out.nonemptyFacesFinset =
      (univ.filter fun F : FaceLattice P => F ≠ ⊥).image Subtype.val := by
    ext F
    rw [hP.out.mem_nonemptyFacesFinset_iff, mem_image]
    constructor
    · rintro ⟨hF, hne⟩
      exact ⟨⟨F, hF⟩, mem_filter.2 ⟨mem_univ _, FaceLattice.ne_bot_iff.2 hne⟩, rfl⟩
    · rintro ⟨G, hG, rfl⟩
      exact ⟨G.2, FaceLattice.ne_bot_iff.1 (mem_filter.1 hG).2⟩
  rw [himg, sum_image (fun F _ G _ h => Subtype.ext h)] at heul
  have hterm : ∀ F ∈ univ.filter (fun F : FaceLattice P => F ≠ ⊥),
      (-1 : ℤ) ^ affineDim F.1 =
        (if grade ℕ F = 1 then 1 else 0) - (if grade ℕ F = 2 then 1 else 0) +
          (if grade ℕ F = 3 then 1 else 0) - (if grade ℕ F = 4 then 1 else 0) := by
    intro F hF
    have hne := (mem_filter.1 hF).2
    have h1 := hge1 F hne
    have h4 := hle4 F
    have hg : grade ℕ F = affineDim F.1 + 1 := by
      rw [grade_faceLattice, faceRank_of_nonempty (FaceLattice.ne_bot_iff.1 hne)]
    have hk : affineDim F.1 = grade ℕ F - 1 := by omega
    rw [hk]
    interval_cases h : grade ℕ F <;> norm_num
  rw [sum_congr rfl hterm, sum_sub_distrib, sum_add_distrib, sum_sub_distrib] at heul
  simp only [sum_boole] at heul
  have hfilt : ∀ k, 1 ≤ k → ((univ.filter fun F : FaceLattice P => F ≠ ⊥).filter
      fun F => grade ℕ F = k) = univ.filter fun F : FaceLattice P => grade ℕ F = k := by
    intro k hk
    rw [filter_filter]
    congr 1
    ext F
    constructor
    · rintro ⟨-, h⟩; exact h
    · intro h; exact ⟨fun e => by rw [e, hbot] at h; omega, h⟩
  rw [hfilt 1 le_rfl, hfilt 2 (by norm_num), hfilt 3 (by norm_num), hfilt 4 (by norm_num)]
    at heul
  have hN4 : (univ.filter fun F : FaceLattice P => grade ℕ F = 4).card = 1 := by
    rw [card_eq_one]
    refine ⟨⊤, ?_⟩
    ext F
    rw [mem_filter, mem_singleton]
    exact ⟨fun h => (htop_iff F).1 h.2, fun h => ⟨mem_univ _, (htop_iff F).2 h⟩⟩
  rw [hN4, hN1] at heul
  -- assemble
  have e1 : ∑ F ∈ univ.filter (fun F : FaceLattice P => grade ℕ F = 3),
      (((V.filter fun v => v ∈ F.1).card : ℤ) - 2) =
      ((∑ F ∈ univ.filter (fun F : FaceLattice P => grade ℕ F = 3),
        (univ.filter fun w : FaceLattice P => grade ℕ w = 1 ∧ w ≤ F).card : ℕ) : ℤ) -
        2 * (univ.filter fun F : FaceLattice P => grade ℕ F = 3).card := by
    rw [sum_sub_distrib, Nat.cast_sum]
    simp only [hcount, sum_const, nsmul_eq_mul]
    ring
  rw [e1, hflag]
  push_cast at heul ⊢
  linarith

end Polytope

end SphericalRips
