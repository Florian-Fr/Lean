module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Set.Card.Arithmetic
public import Mathlib.Order.Interval.Finset.Fin
public import TopComb.Pseudolines.Faces

/-!
# The numbers of vertices, edges and cells of an arrangement of pseudolines

An arrangement of `n` pseudolines has at most `n (n - 1) / 2` vertices, `n ^ 2` edges and
`n (n - 1) / 2 + n + 1` cells, and these numbers are attained by all simple arrangements. They are
the numbers for lines in general position. A pseudoline that meets the others in `k` points is
divided into `k + 1` edges. When a pseudoline is added that meets the others in `k` points, the
number of cells increases by `k + 1`.

## Main results

* `Pseudolines.ncard_edges`: the number of edges is the sum of the numbers `k_i + 1`, where the
  pseudoline `i` contains `k_i` crossings.
* `Pseudolines.ncard_cells_succ`: the number of cells when a pseudoline is added.
* `Pseudolines.ncard_vertices_le`, `Pseudolines.ncard_edges_le`, `Pseudolines.ncard_cells_le`: **the
  bounds for arbitrary arrangements**.
* `Pseudolines.IsSimple.ncard_vertices`, `Pseudolines.IsSimple.ncard_edges`,
  `Pseudolines.IsSimple.ncard_cells`: **the numbers for simple arrangements**.
* `Pseudolines.exists_isSimple_line`: for every `n` there are lines that form a simple arrangement.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Section 6.2.
-/

@[expose] public section

noncomputable section

open Set Function

namespace TopComb.Pseudolines

variable {ι : Type*} {f : ι → ℝ → ℝ} {i j k : ι}

/-! ### The intervals between finitely many points -/

/-- A finite set `T` of real numbers divides its complement into `#T + 1` classes, given by the
elements of `T` on the left of a point. -/
theorem ncard_filter_lt (T : Finset ℝ) :
    ((fun x => T.filter (· < x)) '' {x | x ∉ T}).ncard = T.card + 1 := by
  induction T using Finset.induction_on_max with
  | empty => simp
  | insert a s ha ih =>
    have has : a ∉ s := fun h => lt_irrefl _ (ha a h)
    have h1 : (fun x => (insert a s).filter (· < x)) '' {x | x ∉ insert a s} =
        insert (insert a s) ((fun x => s.filter (· < x)) '' {x | x ∉ s}) := by
      ext t
      simp only [mem_image, mem_ofPred_eq, Finset.mem_insert, not_or, mem_insert_iff]
      constructor
      · rintro ⟨x, ⟨hxa, hxs⟩, rfl⟩
        rcases lt_or_gt_of_ne hxa with h | h
        · refine .inr ⟨x, hxs, ?_⟩
          rw [Finset.filter_insert, ite_eq_right h.not_gt]
        · refine .inl (Finset.filter_true_of_mem fun y hy => ?_)
          rcases Finset.mem_insert.1 hy with rfl | hy
          · exact h
          · exact (ha y hy).trans h
      · rintro (rfl | ⟨x, hxs, rfl⟩)
        · refine ⟨a + 1, ⟨by simp, fun h => ?_⟩, Finset.filter_true_of_mem fun y hy => ?_⟩
          · linarith [ha _ h]
          · rcases Finset.mem_insert.1 hy with rfl | hy
            · exact lt_add_one _
            · exact (ha y hy).trans (lt_add_one _)
        · rcases lt_or_ge x a with h | h
          · exact ⟨x, ⟨h.ne, hxs⟩, (Finset.filter_insert _ _ _).trans (ite_eq_right h.not_gt)⟩
          · -- a point between `s` and `a`
            obtain ⟨y, h2, h3⟩ := Order.exists_between_finsets s {a} (by simpa using ha)
            have h4 : y < a := h3 a (Finset.mem_singleton_self a)
            refine ⟨y, ⟨h4.ne, fun h5 => lt_irrefl _ (h2 y h5)⟩, ?_⟩
            rw [Finset.filter_insert, ite_eq_right h4.not_gt, Finset.filter_true_of_mem h2,
              Finset.filter_true_of_mem fun z hz => (ha z hz).trans_le h]
    have hfin : ((fun x => s.filter (· < x)) '' {x | x ∉ s}).Finite :=
      s.powerset.finite_toSet.subset (by
        rintro _ ⟨x, -, rfl⟩
        exact Finset.mem_coe.2 (Finset.mem_powerset.2 (Finset.filter_subset _ _)))
    rw [h1, ncard_insert_of_notMem _ hfin, ih, Finset.card_insert_of_notMem has]
    · rintro ⟨x, -, hx⟩
      have h2 : a ∈ s.filter (· < x) := by
        rw [show s.filter (· < x) = insert a s from hx]
        exact Finset.mem_insert_self a s
      exact has (Finset.mem_filter.1 h2).1

/-- Two maps with the same fibres have images of the same size. -/
theorem ncard_image_congr {A B C : Type*} {S : Set A} {F : A → B} {G : A → C}
    (h : ∀ a ∈ S, ∀ b ∈ S, F a = F b ↔ G a = G b) : (F '' S).ncard = (G '' S).ncard := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨a₀, -⟩
  · simp
  have : Nonempty A := ⟨a₀⟩
  have hF : ∀ b ∈ F '' S, ∃ a ∈ S, F a = b := fun b hb => hb
  choose! s hs hs' using hF
  have h1 : (fun b => G (s b)) '' (F '' S) = G '' S := by
    ext c
    constructor
    · rintro ⟨b, hb, rfl⟩
      exact mem_image_of_mem _ (hs b hb)
    · rintro ⟨a, ha, rfl⟩
      have hb := mem_image_of_mem F ha
      exact ⟨F a, hb, (h _ (hs _ hb) _ ha).1 (hs' _ hb)⟩
  rw [← h1]
  refine (InjOn.ncard_image fun b hb c hc hbc => ?_).symm
  rw [← hs' b hb, ← hs' c hc]
  exact (h _ (hs b hb) _ (hs c hc)).2 hbc

section LinearOrder

variable [LinearOrder ι]

open scoped Classical in
/-- **The pieces of a pseudoline.** On the pseudoline `i` the points outside the crossings with the
pseudolines `e k` have `m + 1` different sign vectors, where `m` is the number of these
crossings. -/
theorem ncard_signs_on_pseudoline {κ : Type*} [Fintype κ] (hf : IsPseudolineArrangement f)
    {e : κ → ι} (he : ∀ k, e k ≠ i) :
    ((fun x => fun k => signVector f (x, f i x) (e k)) ''
      {x | ∀ k, x ≠ crossing f i (e k)}).ncard =
        (Finset.univ.image fun k => crossing f i (e k)).card + 1 := by
  rw [← ncard_filter_lt]
  have h1 : {x | x ∉ Finset.univ.image fun k => crossing f i (e k)} =
      {x | ∀ k, x ≠ crossing f i (e k)} := by
    ext x
    simp [eq_comm]
  rw [h1]
  refine ncard_image_congr fun x hx y hy => ?_
  have h2 : ∀ k, signVector f (x, f i x) (e k) = signVector f (y, f i y) (e k) ↔
      (crossing f i (e k) < x ↔ crossing f i (e k) < y) := by
    intro k
    have key : ∀ z, z ≠ crossing f i (e k) → signVector f (z, f i z) (e k) =
        if i < e k then (if crossing f i (e k) < z then 1 else -1)
          else (if crossing f i (e k) < z then -1 else 1) := by
      intro z hz
      rcases (he k).lt_or_gt with h | h
      · rw [ite_eq_right h.not_gt]
        split_ifs with h3
        · rw [signVector_eq_neg_one_iff]
          exact (hf.gt_iff h).2 (crossing_comm f i (e k) ▸ h3)
        · rw [signVector_eq_one_iff]
          exact (hf.lt_iff h).2
            (crossing_comm f i (e k) ▸ lt_of_le_of_ne (not_lt.1 h3) hz)
      · rw [ite_eq_left h]
        split_ifs with h3
        · rw [signVector_eq_one_iff]
          exact (hf.gt_iff h).2 h3
        · rw [signVector_eq_neg_one_iff]
          exact (hf.lt_iff h).2 (lt_of_le_of_ne (not_lt.1 h3) hz)
    rw [key x (hx k), key y (hy k)]
    by_cases h4 : i < e k <;> by_cases h5 : crossing f i (e k) < x <;>
      by_cases h6 : crossing f i (e k) < y <;> simp [h4, h5, h6]
  rw [funext_iff, Finset.ext_iff]
  constructor
  · intro h t
    simp only [Finset.mem_filter]
    refine and_congr_right fun ht => ?_
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 ht
    exact (h2 k).1 (h k)
  · intro h k
    have h3 := h (crossing f i (e k))
    simp only [Finset.mem_filter, Finset.mem_image_of_mem _ (Finset.mem_univ _), true_and] at h3
    exact (h2 k).2 h3

/-! ### Edges -/

open scoped Classical in
/-- **The number of edges**: a pseudoline with `k` crossings contributes `k + 1` edges. -/
theorem ncard_edges [Fintype ι] (hf : IsPseudolineArrangement f) :
    (edges f).ncard =
      ∑ i, (((Finset.univ.erase i).image fun j => crossing f i j).card + 1) := by
  have h1 : {σ ∈ range (signVector f) | ∃ i, ∀ j, σ j = 0 ↔ j = i} =
      ⋃ i, {σ ∈ range (signVector f) | ∀ j, σ j = 0 ↔ j = i} := by
    ext σ
    simp
  rw [ncard_edges_eq hf, h1, ncard_iUnion_of_finite (fun i => toFinite _), finsum_eq_sum_of_fintype]
  · refine Finset.sum_congr rfl fun i _ => ?_
    have h2 : {σ ∈ range (signVector f) | ∀ j, σ j = 0 ↔ j = i} =
        (fun x => signVector f (x, f i x)) '' {x | ∀ k : {j // j ≠ i}, x ≠ crossing f i k} := by
      ext σ
      constructor
      · rintro ⟨⟨p, rfl⟩, hp⟩
        have h3 : p.2 = f i p.1 := signVector_eq_zero_iff.1 ((hp i).2 rfl)
        refine ⟨p.1, fun k hk => k.2 ((hp k).1 (signVector_eq_zero_iff.2 ?_)), ?_⟩
        · rw [h3]
          exact (hf.eq_iff k.2.symm).2 hk
        · exact congrArg _ (Prod.ext rfl h3.symm)
      · rintro ⟨x, hx, rfl⟩
        refine ⟨⟨_, rfl⟩, fun j => ⟨fun hj => by_contra fun hji => ?_, ?_⟩⟩
        · exact hx ⟨j, hji⟩ ((hf.eq_iff (Ne.symm hji)).1 (signVector_eq_zero_iff.1 hj))
        · rintro rfl
          exact signVector_eq_zero_iff.2 rfl
    have h3 := ncard_signs_on_pseudoline hf (e := fun k : {j // j ≠ i} => (k : ι)) fun k => k.2
    have h4 : (Finset.univ.image fun k : {j // j ≠ i} => crossing f i k) =
        (Finset.univ.erase i).image fun j => crossing f i j := by
      ext t
      simp
    rw [h2, ← h4, ← h3]
    refine ncard_image_congr fun x _ y _ => ⟨fun h => funext fun k => congrFun h k, fun h => ?_⟩
    funext j
    rcases eq_or_ne j i with rfl | hj
    · rw [signVector_eq_zero_iff.2 rfl, signVector_eq_zero_iff.2 rfl]
    · exact congrFun h ⟨j, hj⟩
  · intro i j hij
    refine disjoint_left.2 fun σ h2 h3 => hij ?_
    exact (h3.2 i).1 ((h2.2 i).2 rfl)

/-- In a simple arrangement the crossings on a pseudoline are different. -/
theorem IsSimple.card_image_crossing [DecidableEq ℝ] (hs : IsSimple f)
    (hf : IsPseudolineArrangement f) {s : Finset ι} (hi : i ∉ s) :
    (s.image fun j => crossing f i j).card = s.card := by
  refine Finset.card_image_of_injOn fun j hj k hk h => ?_
  by_contra hjk
  exact hs.crossing_ne hf (ne_of_mem_of_not_mem hj hi).symm (ne_of_mem_of_not_mem hk hi).symm hjk h

/-- **An arrangement of `n` pseudolines has at most `n ^ 2` edges.** -/
theorem ncard_edges_le [Fintype ι] (hf : IsPseudolineArrangement f) :
    (edges f).ncard ≤ Fintype.card ι ^ 2 := by
  classical
  rw [ncard_edges hf, sq, ← smul_eq_mul, ← Finset.card_univ]
  refine Finset.sum_le_card_nsmul _ _ _ fun i _ => ?_
  have h1 := Finset.card_erase_add_one (Finset.mem_univ i)
  have h2 := Finset.card_image_le (s := Finset.univ.erase i) (f := fun j => crossing f i j)
  omega

/-- **A simple arrangement of `n` pseudolines has `n ^ 2` edges.** -/
theorem IsSimple.ncard_edges [Fintype ι] (hs : IsSimple f) (hf : IsPseudolineArrangement f) :
    (edges f).ncard = Fintype.card ι ^ 2 := by
  classical
  rw [Pseudolines.ncard_edges hf, sq, ← smul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hs.card_image_crossing hf (Finset.notMem_erase i _),
    Finset.card_erase_add_one (Finset.mem_univ i)]

end LinearOrder

/-! ### Vertices -/

section Fin

variable {n : ℕ}

private theorem ncard_lt_pairs (n : ℕ) : {p : Fin n × Fin n | p.1 < p.2}.ncard = n.choose 2 := by
  have h1 : {p : Fin n × Fin n | p.1 < p.2} =
      ((Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.1 < p.2 : Finset _) := by
    ext p
    simp
  rw [h1, ncard_coe_finset, Finset.card_filter, Fintype.sum_prod_type_right]
  have h2 : ∀ j : Fin n, (∑ i : Fin n, if i < j then 1 else 0) = (j : ℕ) := fun j => by
    rw [← Finset.card_filter]
    exact (congrArg Finset.card (by ext i; simp)).trans (Fin.card_Iio j)
  rw [Finset.sum_congr rfl fun j _ => h2 j, Fin.sum_univ_eq_sum_range (fun i => i) n,
    Finset.sum_range_id, Nat.choose_two_right]

/-- **An arrangement of `n` pseudolines has at most `n (n - 1) / 2` vertices.** -/
theorem ncard_vertices_le {f : Fin n → ℝ → ℝ} (hf : IsPseudolineArrangement f) :
    (vertices f).ncard ≤ n.choose 2 := by
  rw [vertices_eq hf, ← ncard_lt_pairs]
  exact ncard_image_le (toFinite _)

/-- **A simple arrangement of `n` pseudolines has `n (n - 1) / 2` vertices.** -/
theorem IsSimple.ncard_vertices {f : Fin n → ℝ → ℝ} (hs : IsSimple f)
    (hf : IsPseudolineArrangement f) : (vertices f).ncard = n.choose 2 := by
  rw [vertices_eq hf, ← ncard_lt_pairs]
  refine InjOn.ncard_image ?_
  rintro ⟨i, j⟩ hij ⟨k, l⟩ hkl h
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  dsimp only at h1 h2 hij hkl
  have hij' : i < j := hij
  have hkl' : k < l := hkl
  -- all four pseudolines pass through the same point
  have h3 : f k (crossing f i j) = f i (crossing f i j) := by rw [h2, h1]
  have h4 : f l (crossing f i j) = f i (crossing f i j) := by
    rw [h2, h1]
    exact (hf.apply_crossing hkl').symm
  have key : ∀ m, m ≠ i → f m (crossing f i j) = f i (crossing f i j) → m = j := fun m hm h5 =>
    by_contra fun hmj => hs.crossing_ne hf hm.symm hij'.ne hmj ((hf.eq_iff hm.symm).1 h5.symm).symm
  rcases eq_or_ne k i with rfl | hk
  · rw [key l hkl'.ne' h4]
  · have h5 := key k hk h3
    rcases eq_or_ne l i with rfl | hl
    · exact absurd (h5 ▸ hkl') hij'.not_gt
    · exact absurd (h5.trans (key l hl h4).symm) hkl'.ne

/-! ### Cells -/

open scoped Classical in
/-- **The number of cells when a pseudoline is added**: if the last of `n + 1` pseudolines meets the
others in `k` points, it adds `k + 1` cells. -/
theorem ncard_cells_succ {f : Fin (n + 1) → ℝ → ℝ} (hf : IsPseudolineArrangement f) :
    (cells f).ncard = (cells fun i : Fin n => f i.castSucc).ncard +
      ((Finset.univ.image fun i : Fin n => crossing f (Fin.last n) i.castSucc).card + 1) := by
  have hf' : IsPseudolineArrangement fun i : Fin n => f i.castSucc :=
    hf.comp fun i j h => Fin.castSucc_lt_castSucc_iff.2 h
  set g : Fin n → ℝ → ℝ := fun i => f i.castSucc with hg
  set h : ℝ → ℝ := f (Fin.last n) with hh
  let P : SignType → Set (Fin n → SignType) := fun s =>
    {σ | (∀ i, σ i ≠ 0) ∧ ∃ p : ℝ × ℝ, signVector g p = σ ∧ SignType.sign (p.2 - h p.1) = s}
  have hsnoc : ∀ s ≠ 0, {σ ∈ range (signVector f) | (∀ i, σ i ≠ 0) ∧ σ (Fin.last n) = s} =
      (fun σ : Fin n → SignType => (Fin.snoc σ s : Fin (n + 1) → SignType)) '' P s := by
    intro s hs
    ext σ
    constructor
    · rintro ⟨⟨p, rfl⟩, h1, h2⟩
      refine ⟨fun i => signVector f p i.castSucc, ⟨fun i => h1 _, p, rfl, h2⟩, ?_⟩
      rw [← h2]
      exact Fin.snoc_init_self (signVector f p)
    · rintro ⟨σ, ⟨h1, p, rfl, h2⟩, rfl⟩
      have h3 : (Fin.snoc (signVector g p) s : Fin (n + 1) → SignType) = signVector f p := by
        rw [← h2]
        exact Fin.snoc_init_self (signVector f p)
      refine ⟨⟨p, h3.symm⟩, fun i => ?_, Fin.snoc_last _ _⟩
      induction i using Fin.lastCases with
      | last => simpa only [Fin.snoc_last] using hs
      | cast i => simpa only [Fin.snoc_castSucc] using h1 i
  have hinj : ∀ s : SignType,
      Injective fun σ : Fin n → SignType => (Fin.snoc σ s : Fin (n + 1) → SignType) :=
    fun s σ τ h => (Fin.snoc_inj.1 h).1
  have h1 : (cells f).ncard = (P 1).ncard + (P (-1)).ncard := by
    rw [ncard_cells_eq hf, ← ncard_image_of_injective (P 1) (hinj 1),
      ← ncard_image_of_injective (P (-1)) (hinj (-1)), ← hsnoc 1 (by decide),
      ← hsnoc (-1) (by decide), ← ncard_union_eq _ (toFinite _) (toFinite _)]
    · congr 1
      ext σ
      constructor
      · rintro ⟨h1, h2⟩
        rcases (σ (Fin.last n)).trichotomy with h3 | h3 | h3
        · exact .inr ⟨h1, h2, h3⟩
        · exact absurd h3 (h2 _)
        · exact .inl ⟨h1, h2, h3⟩
      · rintro (h1 | h1) <;> exact ⟨h1.1, h1.2.1⟩
    · refine disjoint_left.2 fun σ h1 h2 => ?_
      have h3 := h1.2.2.symm.trans h2.2.2
      exact absurd h3 (by decide)
  -- a small vertical shift does not change the other signs
  have hshift : ∀ σ : Fin n → SignType, (∀ i, σ i ≠ 0) → ∀ x, signVector g (x, h x) = σ →
      ∃ δ > 0, signVector g (x, h x + δ) = σ ∧ signVector g (x, h x - δ) = σ := by
    intro σ hσ x hx
    have h2 : (fun t : ℝ => (x, h x + t)) ⁻¹' signClass g σ ∈ nhds 0 := by
      refine ((isOpen_signClass hf'.continuous hσ).preimage (by fun_prop)).mem_nhds ?_
      change signVector g (x, h x + 0) = σ
      rwa [add_zero]
    obtain ⟨δ, hδ, h3⟩ := Metric.mem_nhds_iff.1 h2
    have h4 : ∀ t, |t| < δ → signVector g (x, h x + t) = σ := fun t ht =>
      h3 (by rwa [Metric.mem_ball, Real.dist_eq, sub_zero])
    refine ⟨δ / 2, half_pos hδ, h4 _ ?_, ?_⟩
    · rw [abs_of_pos (half_pos hδ)]
      exact half_lt_self hδ
    · rw [sub_eq_add_neg]
      refine h4 _ ?_
      rw [abs_neg, abs_of_pos (half_pos hδ)]
      exact half_lt_self hδ
  have h2 : P 1 ∪ P (-1) = {σ ∈ range (signVector g) | ∀ i, σ i ≠ 0} := by
    ext σ
    constructor
    · rintro (⟨h2, p, hp, -⟩ | ⟨h2, p, hp, -⟩) <;> exact ⟨⟨p, hp⟩, h2⟩
    · rintro ⟨⟨p, rfl⟩, h2⟩
      rcases (SignType.sign (p.2 - h p.1)).trichotomy with h3 | h3 | h3
      · exact .inr ⟨h2, p, rfl, h3⟩
      · have h4 : p = (p.1, h p.1) := Prod.ext rfl (sub_eq_zero.1 (sign_eq_zero_iff.1 h3))
        obtain ⟨δ, hδ, h5, -⟩ := hshift _ h2 p.1 (by rw [← h4])
        exact .inl ⟨h2, _, h5, by simp [hδ]⟩
      · exact .inl ⟨h2, p, rfl, h3⟩
  have h3 : P 1 ∩ P (-1) =
      (fun x => fun i : Fin n => signVector f (x, h x) i.castSucc) ''
        {x | ∀ i : Fin n, x ≠ crossing f (Fin.last n) i.castSucc} := by
    have h4 : ∀ x (i : Fin n), signVector f (x, h x) i.castSucc = 0 ↔
        x = crossing f (Fin.last n) i.castSucc := fun x i => by
      rw [signVector_eq_zero_iff]
      exact hf.eq_iff (Fin.castSucc_lt_last i).ne'
    ext σ
    constructor
    · rintro ⟨⟨h2, p, hp, hp'⟩, -, q, hq, hq'⟩
      obtain ⟨r, hr, hr'⟩ := (isPreconnected_signClass hf' σ).intermediate_value
        (f := fun p : ℝ × ℝ => p.2 - h p.1) hq hp
        (continuous_snd.sub ((hf.continuous _).comp continuous_fst)).continuousOn
        ⟨(sign_eq_neg_one_iff.1 hq').le, (sign_eq_one_iff.1 hp').le⟩
      have h5 : r = (r.1, h r.1) := Prod.ext rfl (sub_eq_zero.1 hr')
      have h6 : signVector g (r.1, h r.1) = σ := by rw [← h5]; exact hr
      exact ⟨r.1, fun i h7 => h2 i (h6 ▸ (h4 _ i).2 h7), h6⟩
    · rintro ⟨x, hx, rfl⟩
      have h2 : ∀ i, signVector g (x, h x) i ≠ 0 := fun i h7 => hx i ((h4 x i).1 h7)
      obtain ⟨δ, hδ, h5, h6⟩ := hshift _ h2 x rfl
      exact ⟨⟨h2, _, h5, by simp [hδ]⟩, h2, _, h6, by simp [hδ]⟩
  rw [h1, ← ncard_union_add_ncard_inter _ _ (toFinite _) (toFinite _), h2, ← ncard_cells_eq hf', h3,
    ncard_signs_on_pseudoline hf fun i => (Fin.castSucc_lt_last i).ne]

private theorem ncard_cells_zero {f : Fin 0 → ℝ → ℝ} (hf : IsPseudolineArrangement f) :
    (cells f).ncard = 1 := by
  rw [ncard_cells_eq hf, ncard_eq_one]
  refine ⟨finZeroElim, eq_singleton_iff_unique_mem.2
    ⟨⟨⟨0, ?_⟩, fun i => i.elim0⟩, fun σ _ => ?_⟩⟩ <;>
    exact funext fun i => i.elim0

/-- **An arrangement of `n` pseudolines has at most `n (n - 1) / 2 + n + 1` cells.** -/
theorem ncard_cells_le : ∀ {n : ℕ} {f : Fin n → ℝ → ℝ}, IsPseudolineArrangement f →
    (cells f).ncard ≤ n.choose 2 + n + 1
  | 0, _, hf => (ncard_cells_zero hf).le
  | n + 1, f, hf => by
    classical
    have h1 := ncard_cells_le (hf.comp fun i j h => Fin.castSucc_lt_castSucc_iff.2 h)
    have h2 := Finset.card_image_le (s := (Finset.univ : Finset (Fin n)))
      (f := fun i => crossing f (Fin.last n) i.castSucc)
    rw [Finset.card_univ, Fintype.card_fin] at h2
    rw [ncard_cells_succ hf, Nat.choose_succ_succ' n 1, Nat.choose_one_right, one_add_one_eq_two]
    omega

/-- **A simple arrangement of `n` pseudolines has `n (n - 1) / 2 + n + 1` cells.** -/
theorem IsSimple.ncard_cells : ∀ {n : ℕ} {f : Fin n → ℝ → ℝ}, IsSimple f →
    IsPseudolineArrangement f → (cells f).ncard = n.choose 2 + n + 1
  | 0, _, _, hf => ncard_cells_zero hf
  | n + 1, f, hs, hf => by
    classical
    have hcast : ∀ i j : Fin n, i < j → i.castSucc < j.castSucc := fun i j h =>
      Fin.castSucc_lt_castSucc_iff.2 h
    have h1 := IsSimple.ncard_cells (f := fun i : Fin n => f i.castSucc)
      (fun i j k hij hjk => hs _ _ _ (hcast i j hij) (hcast j k hjk)) (hf.comp hcast)
    have h2 := hs.card_image_crossing hf (i := Fin.last n)
      (s := Finset.univ.map Fin.castSuccEmb) (by simp [ne_of_lt])
    rw [Finset.card_map, Finset.card_univ, Fintype.card_fin, Finset.map_eq_image,
      Finset.image_image] at h2
    have h3 : (Finset.univ.image fun i : Fin n => crossing f (Fin.last n) i.castSucc).card = n := h2
    rw [ncard_cells_succ hf, h1, h3, Nat.choose_succ_succ' n 1, Nat.choose_one_right,
      one_add_one_eq_two]
    omega

/-- **Lines in general position**: for every `n` the lines `y = - i x - i ^ 2`, `i < n`, form a
simple arrangement. -/
theorem exists_isSimple_line (n : ℕ) : ∃ a b : Fin n → ℝ,
    IsPseudolineArrangement (line a b) ∧ IsSimple (line a b) := by
  refine ⟨fun i => -(i : ℝ), fun i => -(i : ℝ) ^ 2,
    isPseudolineArrangement_line_iff.2 fun i j h => neg_lt_neg (by exact_mod_cast h), ?_⟩
  intro i j k hij hjk x ⟨h1, h2⟩
  have hij' : (i : ℝ) < j := by exact_mod_cast hij
  have hjk' : (j : ℝ) < k := by exact_mod_cast hjk
  simp only [line] at h1 h2
  have h3 : x = -((i : ℝ) + j) := by
    refine mul_left_cancel₀ (sub_ne_zero.2 hij'.ne') ?_
    linarith
  have h4 : x = -((j : ℝ) + k) := by
    refine mul_left_cancel₀ (sub_ne_zero.2 hjk'.ne') ?_
    linarith
  linarith

end Fin

end TopComb.Pseudolines
