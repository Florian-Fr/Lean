import SphericalRips.RipsGapBand

/-!
# Lemma `lem:simple`, Lemma `lem:cone` and Proposition `prop:nopentstat` (first part)

* `exists_adj_zero`: (Lemma `lem:simple`, in the form used by Proposition `prop:nopentstat`) if
  every `(m+3)`-set of labels contains at most four vertex supports of `P(S)` (all two-faces
  are triangles or quadrilaterals) and the coordinate `i` vanishes somewhere on `P(S)`, then
  every vertex `u` with `uᵢ > 0` is adjacent to a vertex `z` with `zᵢ = 0`. The manuscript
  follows increasing edges of a linear functional to the top face; we instead descend in the
  coordinate `pᵢ` (`exists_descent`) and propagate adjacency through the two-face spanned by
  two edges at a vertex, using only that edges are segments (`exists_exchange`,
  `not_three_verts`) and that two-faces have at most four vertices.
* `stressed_small_of_fewVerts`: Proposition `prop:nopentstat`, first part, and Corollary
  `cor:nopentstat`: a positively stressed set of distinct points in the no-small-circuit band
  whose two-faces have at most four vertices is a regular simplex, so `α = 1/d`, i.e. its
  diameter is `ζ_n`. The exchange step is Lemma `lem:cone` (`eq_of_positive_basis_exchange`).
-/

noncomputable section

open Finset Module
open scoped RealInnerProductSpace

namespace SphericalRips

section Simple

variable {m : ℕ} {ι : Type*} [DecidableEq ι] {x : ι → Eu m} {S : Finset ι}

open Classical in
/-- The vertex supports of `P(S)` contained in `T`: the vertices of the face `P(T)`. -/
def vertSupps (x : ι → Eu m) (S T : Finset ι) : Finset (Finset ι) :=
  T.powerset.filter (fun B => ∃ p, IsVert x S p ∧ spt S p = B)

/-- Every `(m+3)`-subset `T` (a potential two-face) carries at most four vertices: `P(S)` has no
pentagonal (or larger) two-face. -/
def FewVerts (x : ι → Eu m) (S : Finset ι) : Prop :=
  ∀ T ⊆ S, T.card = m + 3 → (vertSupps x S T).card ≤ 4

omit [DecidableEq ι] in
theorem mem_vertSupps {T B : Finset ι} :
    B ∈ vertSupps x S T ↔ B ⊆ T ∧ ∃ p, IsVert x S p ∧ spt S p = B := by
  classical
  simp [vertSupps]

variable (hN : NoSmall x S)
include hN

/-- The two-face argument of Lemma `lem:simple`: if `c` is adjacent to `u` and to `w`, with
`i ∈ spt c, spt u` and `i ∉ spt w`, then `u` is adjacent to a vertex `z` with `i ∉ spt z`. -/
theorem exists_adj_of_center (hF : FewVerts x S) {c u w : ι → ℝ} (hc : IsVert x S c)
    (hu : IsVert x S u) (hw : IsVert x S w) {i : ι} (hic : i ∈ spt S c) (hiu : i ∈ spt S u)
    (hiw : i ∉ spt S w) (huc : u ≠ c) {j k : ι} (hju : spt S u ⊆ insert j (spt S c))
    (hkw : spt S w ⊆ insert k (spt S c)) :
    ∃ z, IsVert x S z ∧ i ∉ spt S z ∧ ∃ l, spt S z ⊆ insert l (spt S u) := by
  set B := spt S c with hB
  have hwc : w ≠ c := by rintro rfl; exact hiw hic
  have huw : u ≠ w := by rintro rfl; exact hiw hiu
  have hjB : j ∉ B := by
    intro hj
    apply huc
    exact hc.eq_of_spt_subset hN hu.1 (by rwa [insert_eq_of_mem hj] at hju)
  have hkB : k ∉ B := by
    intro hk
    apply hwc
    exact hc.eq_of_spt_subset hN hw.1 (by rwa [insert_eq_of_mem hk] at hkw)
  have hBS : B ⊆ S := spt_subset c
  have hjS : j ∈ S := by
    by_contra h
    apply huc
    exact hc.eq_of_spt_subset hN hu.1 (fun l hl => by
      rcases mem_insert.mp (hju hl) with rfl | h'
      · exact absurd (spt_subset u hl) h
      · exact h')
  have hkS : k ∈ S := by
    by_contra h
    apply hwc
    exact hc.eq_of_spt_subset hN hw.1 (fun l hl => by
      rcases mem_insert.mp (hkw hl) with rfl | h'
      · exact absurd (spt_subset w hl) h
      · exact h')
  have hcardB : B.card = m + 1 := hc.2
  have hU1 : (insert j B).card = m + 2 := by rw [card_insert_of_notMem hjB, hcardB]
  have hjk : j ≠ k := by
    rintro rfl
    exact not_three_verts hN hU1 hc hu hw (subset_insert _ _) hju hkw huc.symm hwc.symm huw
  -- the label `a` removed from `insert j B` in `spt u`
  obtain ⟨a, haU1, hua⟩ := hu.exists_erase hU1 hju
  have haj : a ≠ j := by
    rintro rfl
    apply huc
    exact hc.eq_of_spt_eq hN hu (by rw [hua, erase_insert hjB])
  have haB : a ∈ B := by
    rcases mem_insert.mp haU1 with h | h
    · exact absurd h haj
    · exact h
  have hau : a ∉ spt S u := by rw [hua]; exact notMem_erase _ _
  have hai : a ≠ i := by rintro rfl; exact hau hiu
  -- `spt w = insert k B \ {i}`
  have hU2 : (insert k B).card = m + 2 := by rw [card_insert_of_notMem hkB, hcardB]
  obtain ⟨i', hi'U2, hwe⟩ := hw.exists_erase hU2 hkw
  have hii' : i = i' := by
    by_contra hne
    exact hiw (by rw [hwe]; exact mem_erase.mpr ⟨hne, mem_insert_of_mem (spt_subset c hic
      |> fun _ => hic)⟩)
  subst hii'
  have haw : a ∈ spt S w := by rw [hwe]; exact mem_erase.mpr ⟨hai, mem_insert_of_mem haB⟩
  -- the two-face `T`
  set T := insert k (insert j B) with hT
  have hkU1 : k ∉ insert j B := by
    rw [mem_insert, not_or]; exact ⟨Ne.symm hjk, hkB⟩
  have hTcard : T.card = m + 3 := by rw [hT, card_insert_of_notMem hkU1, hU1]
  have hTS : T ⊆ S := insert_subset hkS (insert_subset hjS hBS)
  have hBT : B ⊆ T := (subset_insert _ _).trans (subset_insert _ _)
  have huT : spt S u ⊆ T := hju.trans (subset_insert _ _)
  have hwT : spt S w ⊆ T := fun l hl => by
    rcases mem_insert.mp (hkw hl) with rfl | h
    · exact mem_insert_self _ _
    · exact hBT h
  have hiT : i ∈ T := hBT hic
  have haT : a ∈ T := hBT haB
  -- the second vertex on the edge `T \ {i}` through `w`
  have hTi : (T.erase i).card = m + 2 := by rw [card_erase_of_mem hiT, hTcard]; omega
  obtain ⟨z, hz, hzT, hzw⟩ := exists_exchange hN hw ((erase_subset _ _).trans hTS) hTi
    (fun l hl => mem_erase.mpr ⟨fun e => hiw (e ▸ hl), hwT hl⟩)
  have hiz : i ∉ spt S z := fun h => (notMem_erase i T) (hzT h)
  by_cases haz : a ∈ spt S z
  · exfalso
    have hTa : (T.erase a).card = m + 2 := by rw [card_erase_of_mem haT, hTcard]; omega
    obtain ⟨u', hu', hu'T, hu'u⟩ := exists_exchange hN hu ((erase_subset _ _).trans hTS) hTa
      (fun l hl => mem_erase.mpr ⟨fun e => hau (e ▸ hl), huT hl⟩)
    have hau' : a ∉ spt S u' := fun h => (notMem_erase a T) (hu'T h)
    have hzT' : spt S z ⊆ T := hzT.trans (erase_subset _ _)
    have hu'T' : spt S u' ⊆ T := hu'T.trans (erase_subset _ _)
    have ne_of : ∀ {p q : ι → ℝ}, IsVert x S p → IsVert x S q → p ≠ q → spt S p ≠ spt S q :=
      fun hp hq hpq e => hpq (hq.eq_of_spt_eq hN hp e)
    have hmem : ∀ {p : ι → ℝ}, IsVert x S p → spt S p ⊆ T → spt S p ∈ vertSupps x S T :=
      fun hp hpT => mem_vertSupps.mpr ⟨hpT, _, hp, rfl⟩
    have hsub : ({spt S c, spt S u, spt S w, spt S z, spt S u'} : Finset (Finset ι)) ⊆
        vertSupps x S T := by
      intro s hs
      simp only [mem_insert, mem_singleton] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl
      · exact hmem hc hBT
      · exact hmem hu huT
      · exact hmem hw hwT
      · exact hmem hz hzT'
      · exact hmem hu' hu'T'
    have n1 : spt S c ≠ spt S u := ne_of hc hu huc.symm
    have n2 : spt S c ≠ spt S w := fun e => hiw (e ▸ hic)
    have n3 : spt S c ≠ spt S z := fun e => hiz (e ▸ hic)
    have n4 : spt S c ≠ spt S u' := fun e => hau' (e ▸ haB)
    have n5 : spt S u ≠ spt S w := fun e => hiw (e ▸ hiu)
    have n6 : spt S u ≠ spt S z := fun e => hiz (e ▸ hiu)
    have n7 : spt S u ≠ spt S u' := ne_of hu hu' hu'u.symm
    have n8 : spt S w ≠ spt S z := ne_of hw hz hzw.symm
    have n9 : spt S w ≠ spt S u' := fun e => hau' (e ▸ haw)
    have n10 : spt S z ≠ spt S u' := fun e => hau' (e ▸ haz)
    have hcard5 : ({spt S c, spt S u, spt S w, spt S z, spt S u'} :
        Finset (Finset ι)).card = 5 := by
      rw [card_insert_of_notMem (by simp [n1, n2, n3, n4]),
        card_insert_of_notMem (by simp [n5, n6, n7]),
        card_insert_of_notMem (by simp [n8, n9]), card_pair n10]
    have := card_le_card hsub
    have := hF T hTS hTcard
    omega
  · refine ⟨z, hz, hiz, k, fun l hl => ?_⟩
    have hlT := (erase_subset _ _) (hzT hl)
    have hli : l ≠ i := fun e => hiz (e ▸ hl)
    have hla : l ≠ a := fun e => haz (e ▸ hl)
    rcases mem_insert.mp hlT with rfl | hl'
    · exact mem_insert_self _ _
    · apply mem_insert_of_mem
      rw [hua]; exact mem_erase.mpr ⟨hla, hl'⟩

/-- **Lemma `lem:simple`** (the form used in Proposition `prop:nopentstat`): if `P(S)` has no
two-face with five or more vertices and the coordinate `i` vanishes somewhere on `P(S)`, then
every vertex `u` with `uᵢ > 0` has a neighbour `z` (supports differing by one exchange) with
`zᵢ = 0`. -/
theorem exists_adj_zero (hF : FewVerts x S) {i : ι} (hq : ∃ q, IsBal x S q ∧ q i = 0) :
    ∀ u, IsVert x S u → 0 < u i →
      ∃ z, IsVert x S z ∧ z i = 0 ∧ ∃ l, spt S z ⊆ insert l (spt S u) := by
  classical
  obtain ⟨q, hqb, hqi⟩ := hq
  let μ : (ι → ℝ) → ℕ := fun u =>
    (S.powerset.filter (fun B => ∃ p, IsVert x S p ∧ spt S p = B ∧ p i < u i)).card
  intro u
  induction h : μ u using Nat.strong_induction_on generalizing u with
  | _ n ih =>
    intro hu hui
    obtain ⟨v, hv, hvu, ⟨j, hvj⟩, hvi⟩ := exists_descent hN hu hqb (by rw [hqi]; exact hui)
    by_cases hv0 : v i = 0
    · exact ⟨v, hv, hv0, j, hvj⟩
    have hvpos : 0 < v i := lt_of_le_of_ne (hv.1.1 i) (Ne.symm hv0)
    have hμ : μ v < n := by
      rw [← h]
      apply card_lt_card
      refine ⟨fun B hB => ?_, fun hsub => ?_⟩
      · obtain ⟨hBS, p, hp, hpB, hpi⟩ := mem_filter.mp hB
        exact mem_filter.mpr ⟨hBS, p, hp, hpB, hpi.trans hvi⟩
      · have : spt S v ∈ S.powerset.filter
            (fun B => ∃ p, IsVert x S p ∧ spt S p = B ∧ p i < u i) :=
          mem_filter.mpr ⟨mem_powerset.mpr (spt_subset v), v, hv, rfl, hvi⟩
        obtain ⟨-, p, hp, hpB, hpi⟩ := mem_filter.mp (hsub this)
        have := hv.eq_of_spt_eq hN hp hpB
        rw [this] at hpi; exact lt_irrefl _ hpi
    obtain ⟨w, hw, hwi, k, hwk⟩ := ih _ hμ v rfl hv hvpos
    obtain ⟨j', hj'⟩ := exists_insert_symm (by rw [hv.2, hu.2]) hvj
    have hiw : i ∉ spt S w := fun hh => by rw [mem_spt] at hh; exact hh.2 hwi
    obtain ⟨z, hz, hiz, l, hzl⟩ := exists_adj_of_center hN hF hv hu hw
      (hv.1.mem_spt_iff.mpr hvpos) (hu.1.mem_spt_iff.mpr hui) hiw hvu.symm hj' hwk
    exact ⟨z, hz, hz.1.eq_zero_of_not_mem hiz, l, hzl⟩

end Simple

/-! ## No small circuits from the pair bound (Lemma `lem:norm`) -/

section NoSmallPair

variable {m : ℕ} {ι : Type*} {x : ι → Eu m} {S : Finset ι}

/-- In the no-small-circuit band (`α (m - 1) < 1`) every balanced vector uses at least `m + 1`
labels. -/
theorem noSmall_of_pairBound (hx : ∀ i ∈ S, ‖x i‖ = 1) {α : ℝ} (hα : 0 ≤ α)
    (hk : α * ((m : ℝ) - 1) < 1)
    (hpair : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → -α ≤ ⟪x i, x j⟫) : NoSmall x S := by
  classical
  intro p hp
  by_contra hlt
  push Not at hlt
  set T := spt S p with hT
  have hTS : T ⊆ S := spt_subset p
  have hsum : ∑ i : T, p i = 1 := by
    rw [sum_coe_sort T p, hT, spt, sum_filter_ne_zero, hp.2.2.1]
  have hsmul : ∑ i : T, p i • x i = 0 := by
    rw [sum_coe_sort T (fun i => p i • x i), ← hp.2.2.2]
    refine sum_subset hTS fun i hiS hiT => ?_
    rw [hp.eq_zero_of_not_mem hiT, zero_smul]
  have hcard : (Fintype.card T : ℝ) ≤ m := by
    rw [Fintype.card_coe]; exact_mod_cast (by omega : T.card ≤ m)
  refine wsum_ne_zero (fun i : T => x i) (fun i => hx i (hTS i.2)) hα ?_
    (fun i j hij => hpair i (hTS i.2) j (hTS j.2) (fun e => hij (Subtype.ext e)))
    (fun i => p i) (fun i => hp.1 i) hsum hsmul
  nlinarith

end NoSmallPair

/-! ## Proposition `prop:nopentstat` (first part) -/

section NoPent

variable {m : ℕ} {ι : Type*} [DecidableEq ι] {x : ι → Eu m} {S : Finset ι}

/-- **Proposition `prop:nopentstat`, first part / Corollary `cor:nopentstat`.** Let `S` be a
set of labels of distinct unit vectors with pair bound `-α`, `0 < α`, `α (m - 1) < 1` (the
no-small-circuit band), carrying an equilibrium stress `w` supported on tight pairs
(`∑ⱼ wᵢⱼ xⱼ = -α hᵢ xᵢ`) with every stressed degree `hᵢ` positive. If `P(S)` has no two-face
with five or more vertices, then `S` is a regular simplex: it has `m + 1` points, all pairs are
tight, and `α m = 1` (the diameter is `ζ_n`). -/
theorem stressed_small_of_fewVerts (hinj : Set.InjOn x S) (hx : ∀ i ∈ S, ‖x i‖ = 1)
    {α : ℝ} (hα : 0 < α) (hk : α * ((m : ℝ) - 1) < 1)
    (hpair : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → -α ≤ ⟪x i, x j⟫) (w : ι → ι → ℝ)
    (hw0 : ∀ i j, 0 ≤ w i j) (hwt : ∀ i j, w i j ≠ 0 → j ∈ S ∧ i ≠ j ∧ ⟪x i, x j⟫ = -α)
    (heq : ∀ i ∈ S, ∑ j ∈ S, w i j • x j = (-α * ∑ j ∈ S, w i j) • x i)
    (hdeg : ∀ i ∈ S, 0 < ∑ j ∈ S, w i j) (hF : FewVerts x S) (hne : S.Nonempty) :
    α * m = 1 ∧ S.card = m + 1 ∧ ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ⟪x i, x j⟫ = -α := by
  have hN : NoSmall x S := noSmall_of_pairBound hx hα.le hk hpair
  -- the row vectors of the stress
  set q : ι → ι → ℝ := fun i j =>
    (w i j + if j = i then α * ∑ l ∈ S, w i l else 0) / ((1 + α) * ∑ l ∈ S, w i l) with hq
  have hwout : ∀ i j, j ∉ S → w i j = 0 := fun i j hj => by
    by_contra h; exact hj (hwt i j h).1
  have hwii : ∀ i, w i i = 0 := fun i => by
    by_contra h; exact (hwt i i h).2.1 rfl
  have hqbal : ∀ i ∈ S, IsBal x S (q i) := by
    intro i hi
    have hd := hdeg i hi
    have hD : 0 < (1 + α) * ∑ l ∈ S, w i l := by positivity
    refine ⟨fun j => div_nonneg (add_nonneg (hw0 i j) (by split_ifs <;> positivity)) hD.le,
      fun j hj => ?_, ?_, ?_⟩
    · have hji : j ≠ i := fun e => hj (e ▸ hi)
      simp [hq, hwout i j hj, hji]
    · simp only [hq, ← sum_div, sum_add_distrib, sum_ite_eq', hi, ↓reduceIte]
      rw [div_eq_one_iff_eq hD.ne']; ring
    · simp only [hq, div_eq_inv_mul, ← smul_smul, ← smul_sum, add_smul, sum_add_distrib,
        ite_smul, zero_smul, sum_ite_eq', hi, ↓reduceIte, heq i hi]
      rw [← add_smul]; simp
  have hqi : ∀ i ∈ S, 0 < q i i := by
    intro i hi
    have hd := hdeg i hi
    simp only [hq, ↓reduceIte, hwii, zero_add]
    positivity
  have hqspt : ∀ i ∈ S, ∀ j, j ∈ spt S (q i) → j ≠ i → w i j ≠ 0 := by
    intro i hi j hj hji h0
    obtain ⟨-, hne⟩ := mem_spt.mp hj
    apply hne; simp [hq, h0, hji]
  -- every coordinate is positive on `P(S)`
  have hall : ∀ i ∈ S, ∀ q', IsBal x S q' → q' i ≠ 0 := by
    intro i hi q' hq' hq'i
    obtain ⟨p, hp, hpq, hpi⟩ := exists_vert_pos hN (hqbal i hi) (hqi i hi)
    obtain ⟨z, hz, hzi, l, hzl⟩ := exists_adj_zero hN hF ⟨q', hq', hq'i⟩ p hp hpi
    have hzp : z ≠ p := fun e => by rw [e] at hzi; exact hpi.ne' hzi
    have hlp : l ∉ spt S p := by
      intro hl; apply hzp
      exact hp.eq_of_spt_subset hN hz.1 (by rwa [insert_eq_of_mem hl] at hzl)
    have hlz : l ∈ spt S z := by
      by_contra hl; apply hzp
      exact hp.eq_of_spt_subset hN hz.1 (fun y hy => by
        rcases mem_insert.mp (hzl hy) with rfl | h
        · exact absurd hy hl
        · exact h)
    have hlS : l ∈ S := spt_subset z hlz
    have hli : l ≠ i := by rintro rfl; exact (mem_spt.mp hlz).2 hzi
    set Y := (spt S p).erase i with hY
    have hlY : l ∉ Y := fun h => hlp (mem_of_mem_erase h)
    have hzsub : spt S z ⊆ insert l Y := by
      intro y hy
      rcases mem_insert.mp (hzl hy) with rfl | h
      · exact mem_insert_self _ _
      · refine mem_insert_of_mem (mem_erase.mpr ⟨?_, h⟩)
        rintro rfl; exact (mem_spt.mp hy).2 hzi
    have hYS : insert l Y ⊆ S := insert_subset hlS ((erase_subset _ _).trans (spt_subset p))
    have hdep : ∑ y ∈ Y, z y • x y + z l • x l = 0 := by
      rw [← hz.1.2.2.2, add_comm, ← sum_insert (f := fun y => z y • x y) hlY]
      exact sum_subset hYS fun y _ hy => by
        rw [hz.1.eq_zero_of_not_mem (fun h => hy (hzsub h)), zero_smul]
    have htight : ∀ y ∈ Y, ⟪x y, x i⟫ = -α := by
      intro y hy
      obtain ⟨hyi, hyp⟩ := mem_erase.mp hy
      have := (hwt i y (hqspt i hi y (hpq hyp) hyi)).2.2
      rwa [real_inner_comm]
    have hcompat : ∀ y ∈ Y, -α ≤ ⟪x y, x l⟫ := by
      intro y hy
      have hyS := spt_subset p (mem_of_mem_erase hy)
      exact hpair y hyS l hlS (fun e => hlY (e ▸ hy))
    have hzl0 : 0 < z l := hz.1.pos_of_mem hlz
    have := eq_of_positive_basis_exchange Y x (x i) (x l) (hx i hi) (hx l hlS) α htight
      hcompat z (fun y _ => hz.1.1 y) (z l) hzl0 hdep
    exact hli (hinj hlS hi this)
  -- hence a vertex uses every label: `S` has `m + 1` points
  obtain ⟨i₀, hi₀⟩ := hne
  obtain ⟨p, hp⟩ := exists_vert hN (hqbal i₀ hi₀)
  have hSp : spt S p = S := by
    refine Subset.antisymm (spt_subset p) fun i hi => mem_spt.mpr ⟨hi, hall i hi p hp.1⟩
  have hcard : S.card = m + 1 := by rw [← hSp, hp.2]
  -- every pair is tight
  have htight : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ⟪x i, x j⟫ = -α := by
    intro i hi j hj hij
    have hqj : q i j ≠ 0 := hall j hj (q i) (hqbal i hi)
    have hw : w i j ≠ 0 := hqspt i hi j (mem_spt.mpr ⟨hj, hqj⟩) (Ne.symm hij)
    exact (hwt i j hw).2.2
  refine ⟨?_, hcard, htight⟩
  -- `pᵢ (1 + α) = α` for every label
  have hrow : ∀ i ∈ S, p i * (1 + α) = α := by
    intro i hi
    have h0 : ⟪x i, ∑ j ∈ S, p j • x j⟫ = 0 := by rw [hp.1.2.2.2, inner_zero_right]
    rw [inner_sum, ← add_sum_erase S _ hi] at h0
    have e1 : ⟪x i, p i • x i⟫ = p i := by
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq, hx i hi]; ring
    have e2 : ∑ j ∈ S.erase i, ⟪x i, p j • x j⟫ = ∑ j ∈ S.erase i, p j * (-α) :=
      sum_congr rfl fun j hj => by
        rw [real_inner_smul_right, htight i hi j (mem_of_mem_erase hj)
          (Ne.symm (ne_of_mem_erase hj))]
    rw [e1, e2, ← sum_mul] at h0
    have e3 : ∑ j ∈ S.erase i, p j = 1 - p i := by
      rw [← hp.1.2.2.1, ← add_sum_erase S _ hi]; ring
    rw [e3] at h0; linarith
  have : ∑ i ∈ S, p i * (1 + α) = (m + 1) * α := by
    rw [sum_congr rfl hrow, sum_const, hcard, nsmul_eq_mul]; push_cast; ring
  rw [← sum_mul, hp.1.2.2.1] at this
  linarith

end NoPent

end SphericalRips
