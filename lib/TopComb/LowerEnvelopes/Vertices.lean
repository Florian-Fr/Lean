module

public import Mathlib.Topology.Order.Lattice
public import Mathlib.Topology.Instances.Real.Lemmas
public import TopComb.DavenportSchinzel.LogarithmicBounds
public import TopComb.LowerEnvelopes.Basic

/-!
# Vertices of the lower envelope of curves in the plane

The lower envelope of finitely many graphs of continuous functions `f i : ℝ → ℝ` has a vertex above
`x` if at least two of the functions have the least value at `x`. If any two of the functions have
at most `s` common points, then the number of vertices is at most `λ_{2 s}(n)`. If moreover any two
of the graphs cross at each common point, then the number of vertices is one less than the number of
pieces of the lower envelope, and so it is at most `λ_s(n) - 1`.

## Main definitions

* `TopComb.LowerEnvelopes.envelopeVertices f`: the set of the first coordinates of the vertices.

## Main results

* `TopComb.LowerEnvelopes.ncard_envelopeVertices_le_maxLength`: the bound `λ_{2 s}(n)`.
* `TopComb.LowerEnvelopes.IsEnvelopeWord.length_le_ncard_envelopeVertices`: the number of pieces is
  at most the number of vertices plus one.
* `TopComb.LowerEnvelopes.exists_isEnvelopeWord_length_eq`: equality if the graphs cross at every
  common point.
* `TopComb.LowerEnvelopes.exists_ncard_envelopeVertices_le_rpow`: at most `C n^(1+ε)` vertices.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Sections 7.1 and 7.6, Proposition 7.6.1.
-/

@[expose] public section

open List Filter Topology TopComb.DavenportSchinzel

namespace TopComb.LowerEnvelopes

variable {ι : Type*} {f : ι → ℝ → ℝ} {s : ℕ}

/-- The first coordinates of the vertices of the lower envelope: the points at which at least two of
the functions have the least value. -/
def envelopeVertices (f : ι → ℝ → ℝ) : Set ℝ :=
  {x | ∃ i j, i ≠ j ∧ f i x = f j x ∧ ∀ k, f i x ≤ f k x}

theorem finite_envelopeVertices [Finite ι] (h : ∀ a b, a ≠ b → {x | f a x = f b x}.Finite) :
    (envelopeVertices f).Finite := by
  refine (Set.finite_iUnion fun p : {p : ι × ι // p.1 ≠ p.2} => h p.1.1 p.1.2 p.2).subset ?_
  rintro x ⟨i, j, hij, hx, -⟩
  exact Set.mem_iUnion.2 ⟨⟨(i, j), hij⟩, hx⟩

/-! ### The number of vertices without general position -/

private theorem exists_word {l : List ℝ} (hl : ∀ x ∈ l, x ∈ envelopeVertices f) :
    ∃ w : List ι, w.IsChain (· ≠ ·) ∧ Forall₂ (fun i x => ∀ k, f i x ≤ f k x) w l := by
  induction l with
  | nil => exact ⟨[], isChain_nil, Forall₂.nil⟩
  | cons x l ih =>
    obtain ⟨w, h1, h2⟩ := ih fun y hy => hl y (mem_cons_of_mem _ hy)
    obtain ⟨i, j, hij, hx, hmin⟩ := hl x mem_cons_self
    by_cases hi : i ∈ w.head?
    · refine ⟨j :: w, isChain_cons.2 ⟨fun y hy => ?_, h1⟩, Forall₂.cons (hx ▸ hmin) h2⟩
      rw [Option.mem_unique hy hi]
      exact hij.symm
    · refine ⟨i :: w, isChain_cons.2 ⟨fun y hy => ?_, h1⟩, Forall₂.cons hmin h2⟩
      rintro rfl
      exact hi hy

/-- **The number of vertices of the lower envelope** of `n` graphs of continuous functions any two
of which have at most `s` common points is at most `λ_{2 s}(n)`. General position is not
assumed. -/
theorem ncard_envelopeVertices_le_maxLength [Fintype ι] (hf : ∀ i, Continuous (f i))
    (h : ∀ a b, a ≠ b → {x | f a x = f b x}.encard ≤ s) :
    (envelopeVertices f).ncard ≤ maxLength (2 * s) (Fintype.card ι) := by
  have hfin : (envelopeVertices f).Finite := finite_envelopeVertices fun a b hab =>
    Set.finite_of_encard_le_coe (h a b hab)
  obtain ⟨w, h1, h2⟩ := exists_word (l := hfin.toFinset.sort (· ≤ ·))
    fun x hx => by simpa using hx
  have h3 : (envelopeVertices f).ncard = w.length := by
    rw [h2.length_eq, Finset.length_sort, Set.ncard_eq_toFinset_card _ hfin]
  rw [h3]
  have hw : HasWitnesses (fun i x => ∀ k, f i x ≤ f k x) w :=
    hasWitnesses_iff_exists_forall₂.2 ⟨_, Finset.sortedLT_sort _ |>.pairwise, h2⟩
  refine IsDavenportSchinzel.length_le_maxLength_card ⟨h1, fun a b hab hs => ?_⟩
  obtain ⟨y, hy, hy'⟩ := (hw.sublist hs).exists_of_alternating
  -- a common point between the `2 i`-th and the `(2 i + 1)`-st witness point
  have key : ∀ i : Fin (s + 1), ∃ z ∈ Set.Icc (y ⟨2 * i, by omega⟩) (y ⟨2 * i + 1, by omega⟩),
      f a z = f b z := by
    intro i
    have h4 := hy' ⟨2 * i, by omega⟩ b
    have h5 := hy' ⟨2 * i + 1, by omega⟩ a
    simp only [even_two_mul, ite_true, Nat.even_add_one, not_true_eq_false, ite_false] at h4 h5
    have h6 : y ⟨2 * i, by omega⟩ ≤ y ⟨2 * i + 1, by omega⟩ := hy.monotone (by simp [Fin.le_def])
    exact isPreconnected_Icc.intermediate_value₂ (Set.left_mem_Icc.2 h6) (Set.right_mem_Icc.2 h6)
      (hf a).continuousOn (hf b).continuousOn h4 h5
  choose z hz hz' using key
  have hmono : StrictMono z := by
    intro i j hij
    refine (hz i).2.trans_lt ((hy ?_).trans_le (hz j).1)
    rw [Fin.lt_def] at hij ⊢
    simp only
    omega
  have h4 : ((s + 1 : ℕ) : ℕ∞) ≤ {x | f a x = f b x}.encard :=
    calc ((s + 1 : ℕ) : ℕ∞) = (Set.range z).encard := by
          rw [← Set.image_univ, hmono.injective.encard_image, Set.encard_univ]
          simp
      _ ≤ _ := Set.encard_le_encard (by
          rintro _ ⟨i, rfl⟩
          exact hz' i)
  exact absurd (h4.trans (h a b hab)) (by exact_mod_cast Nat.not_succ_le_self s)

/-- **At most `C n^(1+ε)` vertices**: for every `s` and every `ε > 0` there is a constant `C` such
that the lower envelope of `n` graphs of continuous functions any two of which have at most `s`
common points has at most `C n^(1+ε)` vertices. -/
theorem exists_ncard_envelopeVertices_le_rpow (s : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (f : Fin n → ℝ → ℝ), (∀ i, Continuous (f i)) →
      (∀ a b, a ≠ b → {x | f a x = f b x}.encard ≤ s) →
        ((envelopeVertices f).ncard : ℝ) ≤ C * (n : ℝ) ^ (1 + ε) := by
  obtain ⟨C, hC0, hC⟩ := exists_maxLength_le_rpow (2 * s) hε
  refine ⟨C, hC0, fun n f hf h => le_trans (Nat.cast_le.2 ?_) (hC n)⟩
  simpa using ncard_envelopeVertices_le_maxLength hf h

/-! ### Vertices and pieces -/

/-- If `f a` is the lowest function at `p` but not at `q`, then the lower envelope has a vertex
between `p` and `q` that differs from `p`. -/
theorem exists_mem_envelopeVertices [Finite ι] (hf : ∀ i, Continuous (f i)) {a : ι} {p q : ℝ}
    (hp : ∀ j, j ≠ a → f a p < f j p) (hq : ¬ ∀ j, j ≠ a → f a q < f j q) :
    ∃ z ∈ Set.uIcc p q, z ≠ p ∧ z ∈ envelopeVertices f := by
  classical
  have := Fintype.ofFinite ι
  push Not at hq
  obtain ⟨b, hb, hq⟩ := hq
  have hne : (Finset.univ.erase a).Nonempty := ⟨b, by simpa using hb⟩
  set g : ℝ → ℝ := fun x => (Finset.univ.erase a).inf' hne fun i => f i x with hg
  have hgc : Continuous g := Continuous.finset_inf'_apply hne fun i _ => hf i
  have h1 : f a p < g p := (Finset.lt_inf'_iff hne).2 fun j hj => hp j (Finset.ne_of_mem_erase hj)
  have h2 : g q ≤ f a q := (Finset.inf'_le _ (by simpa using hb)).trans hq
  obtain ⟨z, hz, h3⟩ := isPreconnected_uIcc.intermediate_value₂ Set.left_mem_uIcc
    Set.right_mem_uIcc (hf a).continuousOn hgc.continuousOn h1.le h2
  refine ⟨z, hz, ?_, ?_⟩
  · rintro rfl
    exact h1.ne h3
  · obtain ⟨c, hc, h4⟩ := Finset.exists_mem_eq_inf' hne fun i => f i z
    refine ⟨a, c, (Finset.ne_of_mem_erase hc).symm, h3.trans h4, fun k => ?_⟩
    by_cases hk : k = a
    · rw [hk]
    · rw [h3]
      exact Finset.inf'_le _ (by simpa using hk)

/-- The number of pieces of the lower envelope is at most the number of vertices plus one. -/
theorem IsEnvelopeWord.length_le_ncard_envelopeVertices [Finite ι] {w : List ι}
    (hw : IsEnvelopeWord (fun _ => Set.univ) f w) (hf : ∀ i, Continuous (f i))
    (hfin : (envelopeVertices f).Finite) : w.length ≤ (envelopeVertices f).ncard + 1 := by
  obtain ⟨hc, x, hx, h⟩ := hw
  rcases Nat.eq_zero_or_pos w.length with h0 | h0
  · omega
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' h0
  have key : ∀ i : Fin m, ∃ z ∈ Set.Ioc (x ⟨i, by omega⟩) (x ⟨i + 1, by omega⟩),
      z ∈ envelopeVertices f := by
    intro i
    have h1 := h ⟨i, by omega⟩
    have h2 := h ⟨i + 1, by omega⟩
    have h3 : w.get ⟨i, by omega⟩ ≠ w.get ⟨i + 1, by omega⟩ := by
      simpa using isChain_iff_getElem.1 hc i (by omega)
    have h4 : x ⟨i, by omega⟩ ≤ x ⟨i + 1, by omega⟩ := hx.monotone (by simp [Fin.le_def])
    obtain ⟨z, hz, hz1, hz2⟩ := exists_mem_envelopeVertices hf (p := x ⟨i, by omega⟩)
      (q := x ⟨i + 1, by omega⟩) (fun j hj => h1.2 j hj (Set.mem_univ _)) fun h5 =>
        lt_asymm (h5 _ h3.symm) (h2.2 _ h3 (Set.mem_univ _))
    rw [Set.uIcc_of_le h4] at hz
    exact ⟨z, ⟨hz.1.lt_of_ne hz1.symm, hz.2⟩, hz2⟩
  choose z hz hz' using key
  have hmono : StrictMono z := by
    intro i j hij
    refine (hz i).2.trans_lt (lt_of_le_of_lt (hx.monotone ?_) (hz j).1)
    rw [Fin.le_def]
    exact hij
  have h1 : (Set.range z).ncard = m := by
    rw [← Set.image_univ, Set.ncard_image_of_injective _ hmono.injective, Set.ncard_univ]
    simp
  have h2 : (Set.range z).ncard ≤ (envelopeVertices f).ncard :=
    Set.ncard_le_ncard (by
      rintro _ ⟨i, rfl⟩
      exact hz' i) hfin
  omega

private theorem exists_lowest [Finite ι] [Nonempty ι] {x : ℝ} (hx : x ∉ envelopeVertices f) :
    ∃ a, ∀ j, j ≠ a → f a x < f j x := by
  obtain ⟨a, ha⟩ := Finite.exists_min fun i => f i x
  exact ⟨a, fun j hj => (ha j).lt_of_ne fun h => hx ⟨a, j, hj.symm, h, ha⟩⟩

/-- If the graphs cross at a vertex, then different functions are lowest before and after it. -/
private theorem lowest_ne [Finite ι] (hf : ∀ i, Continuous (f i))
    (hcross : ∀ i j x, i ≠ j → f i x = f j x → ∃ᶠ y in 𝓝 x, f i y < f j y) {p v q : ℝ} {a b : ι}
    (hpv : p < v) (hvq : v < q) (hv : v ∈ envelopeVertices f)
    (hv' : ∀ u ∈ envelopeVertices f, p < u → u < q → u = v) (ha : ∀ j, j ≠ a → f a p < f j p)
    (hb : ∀ j, j ≠ b → f b q < f j q) : a ≠ b := by
  rintro rfl
  have h1 : ∀ y ∈ Set.Ioo p q, y ≠ v → ∀ j, j ≠ a → f a y < f j y := by
    intro y hy hyv
    by_contra hlt
    rcases lt_or_gt_of_ne hyv with h | h
    · obtain ⟨z, hz, hz1, hz2⟩ := exists_mem_envelopeVertices hf ha hlt
      rw [Set.uIcc_of_le hy.1.le] at hz
      have := hv' z hz2 (hz.1.lt_of_ne hz1.symm) (hz.2.trans_lt hy.2)
      exact absurd (this ▸ hz.2) (not_le.2 h)
    · obtain ⟨z, hz, hz1, hz2⟩ := exists_mem_envelopeVertices hf hb hlt
      rw [Set.uIcc_of_ge hy.2.le] at hz
      have := hv' z hz2 (hy.1.trans_le hz.1) (hz.2.lt_of_ne hz1)
      exact absurd (this ▸ hz.1) (not_le.2 h)
  have hnhds : Set.Ioo p q ∈ 𝓝 v := Ioo_mem_nhds hpv hvq
  -- some other function has the same value at the vertex
  obtain ⟨c, hca, hc⟩ : ∃ c, c ≠ a ∧ f c v ≤ f a v := by
    obtain ⟨i, j, hij, h2, h3⟩ := hv
    by_cases hi : i = a
    · exact ⟨j, fun h => hij (hi.trans h.symm), h2 ▸ h3 a⟩
    · exact ⟨i, hi, h3 a⟩
  have h2 : f a v ≤ f c v := by
    by_contra hlt
    have h3 : ∀ᶠ y in 𝓝 v, f c y < f a y :=
      (hf c).continuousAt.eventually_lt (hf a).continuousAt (not_le.1 hlt)
    obtain ⟨y, hy, hy'⟩ := ((h3.and hnhds).filter_mono nhdsWithin_le_nhds |>.and
      (self_mem_nhdsWithin (s := {v}ᶜ))).exists
    exact lt_asymm hy.1 (h1 y hy.2 hy' c hca)
  obtain ⟨y, hy, hy'⟩ := ((hcross c a v hca (hc.antisymm h2)).and_eventually hnhds).exists
  by_cases hyv : y = v
  · rw [hyv] at hy
    exact hy.not_ge h2
  · exact lt_asymm hy (h1 y hy' hyv c hca)

private theorem exists_word_of_crossing [Finite ι] (hf : ∀ i, Continuous (f i))
    (hcross : ∀ i j x, i ≠ j → f i x = f j x → ∃ᶠ y in 𝓝 x, f i y < f j y) :
    ∀ (l : List ℝ) (p : ℝ) (a : ι), l.Pairwise (· < ·) → (∀ j, j ≠ a → f a p < f j p) →
      (∀ u, u ∈ l ↔ u ∈ envelopeVertices f ∧ p < u) →
      ∃ (w : List ι) (t : List ℝ), w.length = l.length ∧ (a :: w).IsChain (· ≠ ·) ∧
        (p :: t).Pairwise (· < ·) ∧
          Forall₂ (IsLowestAt (fun _ => Set.univ) f) (a :: w) (p :: t) := by
  intro l
  have : ∀ {i : ι} {x : ℝ}, (∀ j, j ≠ i → f i x < f j x) → IsLowestAt (fun _ => Set.univ) f i x :=
    fun h => ⟨Set.mem_univ _, fun j hj _ => h j hj⟩
  induction l with
  | nil => exact fun p a _ ha _ => ⟨[], [], rfl, isChain_singleton a, pairwise_singleton _ p,
      Forall₂.cons (this ha) Forall₂.nil⟩
  | cons v l ih =>
    intro p a hl ha hmem
    obtain ⟨hv, hpv⟩ := (hmem v).1 mem_cons_self
    obtain ⟨hvl, hl'⟩ := pairwise_cons.1 hl
    obtain ⟨q, hvq, hq⟩ : ∃ q, v < q ∧ ∀ u ∈ l, q < u := by
      cases l with
      | nil => exact ⟨v + 1, lt_add_one v, by simp⟩
      | cons u l =>
        obtain ⟨q, h1, h2⟩ := exists_between (hvl u mem_cons_self)
        refine ⟨q, h1, fun u' hu' => ?_⟩
        rcases mem_cons.1 hu' with rfl | hu'
        exacts [h2, h2.trans ((pairwise_cons.1 hl').1 u' hu')]
    have hq' : q ∉ envelopeVertices f := fun h => by
      rcases mem_cons.1 ((hmem q).2 ⟨h, hpv.trans hvq⟩) with h | h
      exacts [hvq.ne' h, lt_irrefl _ (hq q h)]
    have : Nonempty ι := ⟨a⟩
    obtain ⟨b, hb⟩ := exists_lowest hq'
    have hab : a ≠ b := lowest_ne hf hcross hpv hvq hv (fun u hu h1 h2 => by
      rcases mem_cons.1 ((hmem u).2 ⟨hu, h1⟩) with h | h
      exacts [h, absurd (hq u h) (lt_asymm h2)]) ha hb
    obtain ⟨w, t, h1, h2, h3, h4⟩ := ih q b hl' hb fun u => by
      constructor
      · exact fun hu => ⟨((hmem u).1 (mem_cons_of_mem _ hu)).1, hq u hu⟩
      · rintro ⟨hu, hqu⟩
        refine (mem_cons.1 ((hmem u).2 ⟨hu, hpv.trans (hvq.trans hqu)⟩)).resolve_left ?_
        rintro rfl
        exact lt_asymm hvq hqu
    refine ⟨b :: w, q :: t, by simp [h1], isChain_cons_cons.2 ⟨hab, h2⟩,
      pairwise_cons.2 ⟨fun x hx => ?_, h3⟩, Forall₂.cons
        ⟨Set.mem_univ _, fun j hj _ => ha j hj⟩ h4⟩
    rcases mem_cons.1 hx with rfl | hx
    exacts [hpv.trans hvq, (hpv.trans hvq).trans ((pairwise_cons.1 h3).1 x hx)]

/-- **Pieces and vertices.** Let finitely many graphs of continuous functions be given such that the
lower envelope has finitely many vertices and any two of the graphs cross at every common point.
Then there is a word along the lower envelope whose length is the number of vertices plus one. -/
theorem exists_isEnvelopeWord_length_eq [Finite ι] [Nonempty ι] (hf : ∀ i, Continuous (f i))
    (hfin : (envelopeVertices f).Finite)
    (hcross : ∀ i j x, i ≠ j → f i x = f j x → ∃ᶠ y in 𝓝 x, f i y < f j y) :
    ∃ w, IsEnvelopeWord (fun _ => Set.univ) f w ∧ w.length = (envelopeVertices f).ncard + 1 := by
  obtain ⟨p, hp⟩ : ∃ p, ∀ u ∈ envelopeVertices f, p < u := by
    obtain ⟨c, hc⟩ := hfin.bddBelow
    exact ⟨c - 1, fun u hu => (sub_one_lt c).trans_le (hc hu)⟩
  obtain ⟨a, ha⟩ := exists_lowest fun h => lt_irrefl p (hp p h)
  obtain ⟨w, t, h1, h2, h3, h4⟩ := exists_word_of_crossing hf hcross
    (hfin.toFinset.sort (· ≤ ·)) p a (Finset.sortedLT_sort _).pairwise ha fun u => by
      simpa using hp u
  refine ⟨a :: w, ⟨h2, hasWitnesses_iff_exists_forall₂.2 ⟨_, h3, h4⟩⟩, ?_⟩
  rw [length_cons, h1, Finset.length_sort, Set.ncard_eq_toFinset_card _ hfin]

/-- **The bound `λ_s(n)` for curves that cross at their common points**: the number of vertices of
the lower envelope of `n ≥ 1` graphs of continuous functions is at most `λ_s(n) - 1` if any two of
the graphs have at most `s` common points and cross at each of them. -/
theorem ncard_envelopeVertices_add_one_le [Fintype ι] [Nonempty ι] (hf : ∀ i, Continuous (f i))
    (h : ∀ a b, a ≠ b → {x | f a x = f b x}.encard ≤ s)
    (hcross : ∀ i j x, i ≠ j → f i x = f j x → ∃ᶠ y in 𝓝 x, f i y < f j y) :
    (envelopeVertices f).ncard + 1 ≤ maxLength s (Fintype.card ι) := by
  obtain ⟨w, h1, h2⟩ := exists_isEnvelopeWord_length_eq hf
    (finite_envelopeVertices fun a b hab => Set.finite_of_encard_le_coe (h a b hab)) hcross
  rw [← h2]
  exact (h1.isDavenportSchinzel hf h).length_le_maxLength_card

end TopComb.LowerEnvelopes
