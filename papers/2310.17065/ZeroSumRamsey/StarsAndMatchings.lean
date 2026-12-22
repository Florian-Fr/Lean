module

public import ZeroSumRamsey.EGZ
import Mathlib.Algebra.BigOperators.Ring.Nat
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Zero-sum stars and matchings

Zero-sum stars and matchings in the setting of A. Bialostocki and P. Dierker, *On the
Erdős–Ginzburg–Ziv theorem and the Ramsey numbers for stars and matchings* (1992). The
statements are given in the form proved here, without theorem numbers from that article.
For the star, the handshaking lemma supplies a vertex where one can pair all incident edges by
parity. The sums of the colors within these pairs, divided by two, form a sequence for
Erdős–Ginzburg–Ziv.
-/

@[expose] public section

open Finset

namespace ZeroSumRamsey

/-- Zero-sum matchings for every uniformity `r`: the matching statement after Theorem 1.3 of
arXiv:2310.17065, together with the case `m = 1`. For its history see Bialostocki and Dierker
(1992) and Caro, as cited there. On `(r+1)m − 1` vertices, any coloring of the `r`-subsets
modulo `m` has a zero-sum matching of size `m`. -/
theorem disjoint_matching_zero {m r : ℕ} (hm : 0 < m) (hr : 0 < r)
    (c : {e : Finset (Fin ((r + 1) * m - 1)) // e.card = r} → ZMod m) :
    ∃ A : Fin m → {e : Finset (Fin ((r + 1) * m - 1)) // e.card = r},
      Function.Injective A ∧ (∀ i j, i ≠ j → Disjoint (A i).val (A j).val) ∧
        ∑ i, c (A i) = 0 := by
  by_cases h : m = 1
  · subst m
    refine ⟨fun _ => ⟨univ, by simp⟩, fun _ _ _ => Subsingleton.elim _ _, ?_, ?_⟩
    · exact fun i j hij => (hij (Subsingleton.elim i j)).elim
    · exact Subsingleton.elim _ _
  exact theorem_1_3_matching (by omega) hr (by rw [Nat.mul_comm]) c

private theorem exists_even_pair {V : Type*} [DecidableEq V] {s : Finset V}
    (f : V → ℕ) (hs : 2 ≤ s.card) (he : Even (∑ x ∈ s, f x)) :
    ∃ t ⊆ s, t.card = 2 ∧ Even (∑ x ∈ t, f x) := by
  rcases hs.eq_or_lt with h | h
  · exact ⟨s, Subset.rfl, h.symm, he⟩
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := two_lt_card_iff.mp h
  have pair (x y : V) (hx : x ∈ s) (hy : y ∈ s) (hxy : x ≠ y)
      (hp : Even (f x) ↔ Even (f y)) :
      ∃ t ⊆ s, t.card = 2 ∧ Even (∑ z ∈ t, f z) := by
    refine ⟨{x, y}, by simp [insert_subset_iff, hx, hy], card_pair hxy, ?_⟩
    rwa [sum_pair hxy, Nat.even_add]
  by_cases p : Even (f a) ↔ Even (f b)
  · exact pair a b ha hb hab p
  by_cases q : Even (f a) ↔ Even (f c)
  · exact pair a c ha hc hac q
  exact pair b c hb hc hbc (by tauto)

/-- An even number of entries of even total weight can be paired into even sums. -/
private theorem even_pairs {V : Type*} [DecidableEq V] (f : V → ℕ) {s : Finset V} {n : ℕ}
    (hs : s.card = 2 * n) (he : Even (∑ x ∈ s, f x)) :
    ∃ A : Fin n → Finset V, (∀ i, A i ⊆ s ∧ (A i).card = 2 ∧ Even (∑ x ∈ A i, f x)) ∧
      ∀ i j, i ≠ j → Disjoint (A i) (A j) := by
  induction n generalizing s with
  | zero => exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨t, ht, hcard, hte⟩ := exists_even_pair f (show 2 ≤ s.card by omega) he
    rw [← sum_sdiff ht, Nat.even_add] at he
    obtain ⟨B, hB, hdisj⟩ := ih (s := s \ t)
      (by rw [card_sdiff_of_subset ht]; omega) (he.mpr hte)
    have hd (j : Fin n) : Disjoint t (B j) :=
      disjoint_right.mpr fun _ hx => (mem_sdiff.mp ((hB j).1 hx)).2
    refine ⟨Fin.cons t B, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => simpa using And.intro ht (And.intro hcard hte)
      | succ i =>
        rw [Fin.cons_succ]
        exact ⟨(hB i).1.trans sdiff_subset, (hB i).2⟩
    · intro i j h
      cases i using Fin.cases <;> cases j using Fin.cases
      · exact (h rfl).elim
      · simpa using hd _
      · simpa using (hd _).symm
      · rw [Fin.cons_succ, Fin.cons_succ]
        exact hdisj _ _ fun e => h (congrArg Fin.succ e)

/-- Apply the integer theorem at modulus `q` to the half-sums of paired entries. -/
private theorem select_even_sum {V : Type*} [DecidableEq V] (f : V → ℕ) {s : Finset V}
    {q : ℕ} (hq : 0 < q) (hs : s.card = 2 * (2 * q - 1)) (he : Even (∑ x ∈ s, f x)) :
    ∃ t ⊆ s, t.card = 2 * q ∧ ((2 * q : ℕ) : ℤ) ∣ ∑ x ∈ t, (f x : ℤ) := by
  obtain ⟨A, hA, hd⟩ := even_pairs f hs he
  have halve (i : Fin (2 * q - 1)) : ∃ b : ℤ, ∑ x ∈ A i, (f x : ℤ) = 2 * b := by
    obtain ⟨b, hb⟩ := (hA i).2.2
    refine ⟨b, ?_⟩
    rw [← Nat.cast_sum, hb, Nat.cast_add, two_mul]
  choose b hb using halve
  obtain ⟨I, hI, hz⟩ := egz_integer hq b
  have hpair : (I : Set _).PairwiseDisjoint A := fun i _ j _ h => hd i j h
  refine ⟨I.biUnion A, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp hx
    exact (hA i).1 hi
  · rw [card_biUnion hpair, sum_congr rfl (fun i _ => (hA i).2.1), sum_const, hI]
    simp [Nat.mul_comm]
  · rw [sum_biUnion hpair, sum_congr rfl (fun i _ => hb i), ← mul_sum, Nat.cast_mul,
      Nat.cast_ofNat]
    exact mul_dvd_mul_left _ hz

/-- On an odd vertex set, some vertex has even total incident weight. -/
private theorem even_center {V : Type*} [Fintype V] [DecidableEq V]
    (f : V → V → ℕ) (hsymm : ∀ x y, f x y = f y x) (hodd : Odd (Fintype.card V)) :
    ∃ v, Even (∑ w ∈ univ.erase v, f v w) := by
  classical
  let G := SimpleGraph.fromRel (fun x y => Odd (f x y))
  have hc : ∃ v, Even (G.degree v) := by
    by_contra! h
    have hall : (univ.filter fun v => Odd (G.degree v)) = univ :=
      filter_true_of_mem (fun v _ => h v)
    have hH := G.even_card_odd_degree_vertices
    rw [hall, card_univ] at hH
    exact (Nat.not_even_iff_odd.mpr hodd) hH
  obtain ⟨v, hv⟩ := hc
  refine ⟨v, ?_⟩
  rw [even_sum_iff_even_card_odd]
  have hset : ((univ.erase v).filter fun w => Odd (f v w)) = G.neighborFinset v := by
    ext w
    rw [mem_filter, mem_erase, G.mem_neighborFinset]
    simp [G, SimpleGraph.fromRel_adj, hsymm w v, ne_comm]
  rwa [hset, G.card_neighborFinset_eq_degree]

/-- Zero-sum stars for even `m`, in the setting of Bialostocki and Dierker (1992). For every
positive even `m`, every coloring of the edges of the complete graph on `2m − 1` vertices modulo
`m` has a zero-sum star with `m` leaves. -/
theorem even_star_zero {m : ℕ} (hm : 0 < m) (he : Even m)
    (c : {e : Finset (Fin (2 * m - 1)) // e.card = 2} → ZMod m) :
    ∃ (v : Fin (2 * m - 1)) (A : Fin m ↪ Fin (2 * m - 1)) (hv : ∀ i, v ≠ A i),
      ∑ i, c ⟨{v, A i}, card_pair (hv i)⟩ = 0 := by
  classical
  let _ : NeZero m := ⟨hm.ne'⟩
  let f (v w : Fin (2 * m - 1)) : ℕ :=
    if h : v ≠ w then (c ⟨{v, w}, card_pair h⟩).val else 0
  have hsymm : ∀ x y, f x y = f y x := by
    intro x y
    by_cases h : x = y
    · subst y
      rfl
    simp only [f, dite_eq_left h, dite_eq_left (Ne.symm h)]
    congr 2
    exact Subtype.ext (pair_comm _ _)
  obtain ⟨v, hv⟩ := even_center f hsymm (by rw [Fintype.card_fin, Nat.odd_iff]; omega)
  obtain ⟨q, hq⟩ := he
  rw [← two_mul] at hq
  have hcard : (univ.erase v).card = 2 * (2 * q - 1) := by
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
    omega
  obtain ⟨t, ht, htcard, hsum⟩ := select_even_sum (f v) (by omega : 0 < q) hcard hv
  rw [← hq] at htcard hsum
  let e := (equivFinOfCardEq htcard).symm
  let A : Fin m ↪ Fin (2 * m - 1) := e.toEmbedding.trans (Function.Embedding.subtype _)
  have hne : ∀ i, v ≠ A i := fun i => (mem_erase.mp (ht (e i).property)).1.symm
  refine ⟨v, A, hne, ?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sum, ← sum_attach] at hsum
  change ∑ w : t, ((f v w : ℤ) : ZMod m) = 0 at hsum
  rw [← e.sum_comp (fun w : t => ((f v w : ℤ) : ZMod m))] at hsum
  change ∑ i, ((f v (A i) : ℤ) : ZMod m) = 0 at hsum
  simpa only [f, dite_eq_left (hne _), Int.cast_natCast, ZMod.natCast_zmod_val] using hsum

end ZeroSumRamsey
