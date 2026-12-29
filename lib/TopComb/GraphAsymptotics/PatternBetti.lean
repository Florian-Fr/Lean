module

public import TopComb.GraphAsymptotics.ExpansionCount
public import TopComb.GraphAsymptotics.Growth
public import TopComb.GraphBraid.EdgeWords

/-!
# Betti numbers of the posets of patterns with labels

Let `Γ` be a finite graph with `m` edges and `A` a set of ends of edges. The poset
`TopComb.Multigraph.labelPart Γ A k` consists of the patterns of `k` points with different labels
in which only the ends in `A` are used. Its Betti numbers over a field `F` are denoted by
`TopComb.Multigraph.patternBetti F Γ A i k`. If all ends at a vertex are added to `A`, then the
exact sequence of a vertex expansion gives the change of the Betti numbers. For two ends of
different edges at one vertex the Betti numbers are computed. If further vertices are added, then
the Betti numbers stay in `O(k ^ d * k!)`.

## Main results

* `TopComb.Multigraph.exists_corank`: the Betti numbers after all ends of `H` at a vertex are added,
  in terms of a corank `c` that is bounded by the Betti numbers for every nonempty subset of `H`.
* `TopComb.Multigraph.patternBetti_empty`: without ends the Betti number in degree `0` is the number
  of tuples of words, and the other Betti numbers are zero.
* `TopComb.Multigraph.patternBetti_pair`: **for two ends of different edges at one vertex the Betti
  number in degree `0` is `k! * binom(k + m - 2, m - 2)`, and the other Betti numbers are zero.**
* `TopComb.Multigraph.isBigO_patternBetti_pair_union`: with the ends at further vertices all Betti
  numbers lie in `O(k ^ (m - 2) * k!)`.

## References

* L. Hainaut, B. Knudsen, N. Wawrykow, *Representation asymptotics in the homology of pure graph
  braid groups*, arXiv:2510.00201, Sections 3 and 6.
-/

@[expose] public section

noncomputable section

open Set Module Filter Asymptotics TopComb.GraphAsymptotics

universe u

namespace TopComb.Multigraph

variable {V E : Type u} [Fintype V] [Fintype E] (F : Type u) [Field F] (Γ : Multigraph V E)

/-- The `i`-th Betti number over `F` of the poset of the patterns of `k` points with different
labels in which only the ends in `A` are used. -/
def patternBetti (A : Set (E × Bool)) (i k : ℕ) : ℕ :=
  finrank F (orderHomology F i (Γ.labelPart A k))

/-- The ends of edges at the vertices of a set `R`. -/
def endsAt (R : Set V) : Set (E × Bool) := {h | Γ.ends h.1 h.2 ∈ R}

variable {Γ} {A H : Set (E × Bool)} {v w : V}

omit [Fintype V] [Fintype E] in
theorem endsAt_empty : Γ.endsAt ∅ = ∅ := rfl

omit [Fintype V] [Fintype E] in
theorem endsAt_insert (v : V) (R : Set V) :
    Γ.endsAt (insert v R) = Γ.endsAt R ∪ Γ.endsAt {v} := by
  ext h
  simp [endsAt, or_comm]

omit [Fintype V] [Fintype E] in
theorem isFreeAt_endsAt {R : Set V} (hv : v ∉ R) : Γ.IsFreeAt (Γ.endsAt R) v :=
  fun _ hh h => hv (h ▸ hh)

omit [Fintype V] [Fintype E] in
theorem IsFreeAt.union (h : Γ.IsFreeAt A v) (h' : Γ.IsFreeAt H v) : Γ.IsFreeAt (A ∪ H) v :=
  fun x hx => hx.elim (h x) (h' x)

omit [Fintype V] [Fintype E] in
theorem card_endsAt_singleton (v : V) : Nat.card (Γ.endsAt {v}) = Γ.degree v := rfl

omit [Fintype V] [Fintype E] in
/-- At a vertex of degree at least three there are ends of two different edges. -/
theorem exists_ends_ne (hv : 3 ≤ Γ.degree v) :
    ∃ a b : E × Bool, a.1 ≠ b.1 ∧ Γ.ends a.1 a.2 = v ∧ Γ.ends b.1 b.2 = v := by
  by_contra! h
  have h1 : Function.Injective fun x : {x : E × Bool // Γ.ends x.1 x.2 = v} => x.1.2 :=
    fun x y hxy => Subtype.ext (Prod.ext (by_contra fun h2 => h x.1 y.1 h2 x.2 y.2) hxy)
  have h2 := Nat.card_le_card_of_injective _ h1
  rw [Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool] at h2
  exact absurd (hv.trans h2) (by decide)

/-! ### The ends at one more vertex -/

variable {F}

open scoped Classical in
/-- **The Betti numbers after the ends of a set `H` at a vertex are added.** The numbers `c i k` are
the dimensions of the cokernels in the exact sequence of the vertex expansion. They are bounded by
the Betti numbers for every nonempty subset of `H`. -/
theorem exists_corank (hv : Γ.IsFreeAt A v) (hH : ∀ h ∈ H, Γ.ends h.1 h.2 = v) (hne : H.Nonempty) :
    ∃ c : ℕ → ℕ → ℕ, (∀ k, patternBetti F Γ (A ∪ H) 0 k = c 0 k) ∧
      (∀ i k, patternBetti F Γ (A ∪ H) (i + 1) k + patternBetti F Γ A i k =
        c (i + 1) k + c i k + (Nat.card H - 1) * (k * patternBetti F Γ A i (k - 1))) ∧
      (∀ i k, c i k ≤ patternBetti F Γ A i k + k * patternBetti F Γ A i (k - 1)) ∧
      ∀ H' ⊆ H, H'.Nonempty → ∀ i k, c i k ≤ patternBetti F Γ (A ∪ H') i k := by
  have h0 : Nonempty H := hne.to_subtype
  refine ⟨fun i k => expansionCorank F i fun h : H => letterMap (Γ := Γ) (h := h.1)
    (hH h.1 h.2 ▸ hv) (Finset.univ : Finset (Fin k)).val, fun k => ?_, fun i k => ?_, fun i k => ?_,
    fun H' h' hne' i k => ?_⟩
  · exact (isVertexExpansion_contentPart hv hH hne _).finrank_orderHomology_zero
  · have h := (isVertexExpansion_contentPart hv hH hne
      (Finset.univ : Finset (Fin k)).val).finrank_orderHomology_succ (F := F) i
    rwa [finrank_orderHomology_pointedPart_univ, ← Nat.card_eq_fintype_card] at h
  · have h := expansionCorank_le_add (F := F) (i := i) fun h : H => letterMap (Γ := Γ) (h := h.1)
      (hH h.1 h.2 ▸ hv) (Finset.univ : Finset (Fin k)).val
    rwa [finrank_orderHomology_pointedPart_univ] at h
  · exact (expansionCorank_le_comp _ (inclusion h')).trans
      ((isVertexExpansion_contentPart hv (fun h hh => hH h (h' hh)) hne' _).expansionCorank_le i)

/-- A bound for the Betti numbers after the ends of a set `H` at a vertex are added. -/
theorem patternBetti_union_le (hv : Γ.IsFreeAt A v) (hH : ∀ h ∈ H, Γ.ends h.1 h.2 = v)
    (hne : H.Nonempty) (i k : ℕ) : patternBetti F Γ (A ∪ H) (i + 1) k ≤
      patternBetti F Γ A (i + 1) k + k * patternBetti F Γ A (i + 1) (k - 1) +
        Nat.card H * (k * patternBetti F Γ A i (k - 1)) := by
  have : Nonempty H := hne.to_subtype
  obtain ⟨c, -, h1, h2, -⟩ := exists_corank (F := F) hv hH hne
  obtain ⟨n, hn⟩ : ∃ n, Nat.card H = n + 1 := ⟨_, (Nat.succ_pred Nat.card_pos.ne').symm⟩
  have h3 := h1 i k
  have h4 := h2 i k
  have h5 := h2 (i + 1) k
  rw [hn, Nat.add_sub_cancel] at h3
  rw [hn, add_mul, one_mul]
  omega

/-- If the Betti numbers for a set of ends lie in `O(k ^ d * k!)`, then this holds after the ends of
a set `H` at a vertex are added. -/
theorem isBigO_patternBetti_union {d : ℕ} (hv : Γ.IsFreeAt A v)
    (hH : ∀ h ∈ H, Γ.ends h.1 h.2 = v)
    (hA : ∀ i, (fun k => (patternBetti F Γ A i k : ℝ)) =O[atTop] growthScale d) (i : ℕ) :
    (fun k => (patternBetti F Γ (A ∪ H) i k : ℝ)) =O[atTop] growthScale d := by
  rcases H.eq_empty_or_nonempty with rfl | hne
  · rw [union_empty]
    exact hA i
  have hA' : ∀ i, (fun k => ((k * patternBetti F Γ A i (k - 1) : ℕ) : ℝ)) =O[atTop]
      growthScale d := fun i => by
    rw [← pointShift_natCast]
    exact isBigO_pointShift (hA i)
  cases i with
  | zero =>
    obtain ⟨c, h1, -, h2, -⟩ := exists_corank (F := F) hv hH hne
    refine isBigO_natCast_of_le (fun k => (h1 k).trans_le (h2 0 k)) ?_
    simp only [Nat.cast_add]
    exact (hA 0).add (hA' 0)
  | succ i =>
    refine isBigO_natCast_of_le (patternBetti_union_le hv hH hne i) ?_
    simp only [Nat.cast_add, Nat.cast_mul (Nat.card H)]
    exact ((hA (i + 1)).add (hA' (i + 1))).add ((hA' i).const_mul_left _)

/-! ### Two ends at one vertex -/

/-- Without ends the Betti number in degree `0` is the number of tuples of words. -/
theorem patternBetti_empty [Nonempty E] (i k : ℕ) : patternBetti F Γ ∅ i k =
    if i = 0 then wordTupleCount (Fintype.card E) k else 0 := by
  rw [patternBetti, finrank_orderHomology_labelPart_empty,
    wordTupleCount_eq Fintype.card_pos]

/-- **Two ends of different edges at one vertex.** The Betti number in degree `0` is the number of
tuples of `m - 1` words, where `m` is the number of edges, and the other Betti numbers are zero. -/
theorem patternBetti_pair_eq {a b : E × Bool} (hab : a.1 ≠ b.1)
    (h : Γ.ends a.1 a.2 = Γ.ends b.1 b.2) (i k : ℕ) : patternBetti F Γ {a, b} i k =
      if i = 0 then wordTupleCount (Fintype.card E - 1) k else 0 := by
  classical
  have : Nonempty E := ⟨a.1⟩
  let H : Set (E × Bool) := {a, b}
  have hH : ∀ h ∈ H, Γ.ends h.1 h.2 = Γ.ends a.1 a.2 := by
    rintro _ (rfl | rfl)
    exacts [rfl, h.symm]
  have hne : H.Nonempty := ⟨a, Or.inl rfl⟩
  have hne' : Nonempty H := hne.to_subtype
  have h1 : a ≠ b := fun h => hab (congrArg Prod.fst h)
  have hc : Fintype.card H = 2 := by
    rw [← Nat.card_eq_fintype_card]
    exact ncard_pair h1
  have hP := isVertexExpansion_contentPart (isFreeAt_empty (Γ := Γ) (Γ.ends a.1 a.2)) hH hne
    (Finset.univ : Finset (Fin k)).val
  have hk := ker_expansionMap_eq_bot (F := F) (i := 0) (fun h : H => letterMap (Γ := Γ) (h := h.1)
    (isFreeAt_empty _) (Finset.univ : Finset (Fin k)).val)
    (a := ⟨a, Or.inl rfl⟩) (b := ⟨b, Or.inr rfl⟩) (fun h => h1 (congrArg Subtype.val h))
    (fun h => h.2.imp Subtype.ext Subtype.ext) (injective_letterMap_sub F hab _)
  have h2 := finrank_ker_expansionMap (F := F) (i := 0) fun h : H => letterMap (Γ := Γ) (h := h.1)
    (isFreeAt_empty _) (Finset.univ : Finset (Fin k)).val
  have h3 : ∀ i, expansionCorank F (i + 1) (fun h : H => letterMap (Γ := Γ) (h := h.1)
      (isFreeAt_empty _) (Finset.univ : Finset (Fin k)).val) = 0 := fun i => by
    refine Nat.le_zero.1 ((expansionCorank_le_add _).trans_eq ?_)
    rw [finrank_orderHomology_pointedPart_univ]
    change patternBetti F Γ ∅ (i + 1) k + k * patternBetti F Γ ∅ (i + 1) (k - 1) = 0
    simp [patternBetti_empty]
  have hu : patternBetti F Γ {a, b} i k = patternBetti F Γ (∅ ∪ H) i k := by rw [empty_union]
  rw [hu]
  rcases i with _ | _ | i
  · rw [ite_eq_left rfl]
    refine (hP.finrank_orderHomology_zero (F := F)).trans ?_
    rw [hk, finrank_bot, zero_add, hc, finrank_orderHomology_pointedPart_univ] at h2
    change patternBetti F Γ ∅ 0 k = _ + _ * (k * patternBetti F Γ ∅ 0 (k - 1)) at h2
    obtain ⟨n, hn⟩ : ∃ n, Fintype.card E = n + 1 := ⟨_, (Nat.succ_pred Fintype.card_ne_zero).symm⟩
    rw [patternBetti_empty, patternBetti_empty, ite_eq_left rfl, ite_eq_left rfl, hn,
      wordTupleCount_succ_eq_add] at h2
    rw [hn, Nat.add_sub_cancel]
    omega
  · rw [ite_eq_right (by simp)]
    refine (hP.finrank_orderHomology_succ_eq (F := F) 0).trans ?_
    rw [hk, finrank_bot, h3]
  · rw [ite_eq_right (by simp)]
    have h4 := hP.finrank_orderHomology_succ (F := F) (i + 1)
    rw [h3, h3, finrank_orderHomology_pointedPart_univ] at h4
    change patternBetti F Γ (∅ ∪ H) (i + 1 + 1) k + patternBetti F Γ ∅ (i + 1) k =
      _ + _ * (k * patternBetti F Γ ∅ (i + 1) (k - 1)) at h4
    simpa [patternBetti_empty] using h4

/-- **Two ends of different edges at one vertex, with a binomial coefficient.** The Betti number in
degree `0` is `k! * binom(k + m - 2, m - 2)`, where `m` is the number of edges, and the other Betti
numbers are zero. -/
theorem patternBetti_pair {a b : E × Bool} (hab : a.1 ≠ b.1)
    (h : Γ.ends a.1 a.2 = Γ.ends b.1 b.2) (i k : ℕ) : patternBetti F Γ {a, b} i k =
      if i = 0 then k.factorial * (k + Fintype.card E - 2).choose (Fintype.card E - 2) else 0 := by
  have h1 : 2 ≤ Fintype.card E := Fintype.one_lt_card_iff.2 ⟨_, _, hab⟩
  rw [patternBetti_pair_eq hab h, wordTupleCount_eq (by omega)]
  congr 3
  omega

/-- **The ends at further vertices.** For two ends of different edges at a vertex `w` together with
all ends at the vertices of a finite set `R` that does not contain `w`, all Betti numbers lie in
`O(k ^ (m - 2) * k!)`, where `m` is the number of edges. -/
theorem isBigO_patternBetti_pair_union {a b : E × Bool} (hab : a.1 ≠ b.1)
    (ha : Γ.ends a.1 a.2 = w) (hb : Γ.ends b.1 b.2 = w) (R : Finset V) (hw : w ∉ R) (i : ℕ) :
    (fun k => (patternBetti F Γ (Γ.endsAt R ∪ {a, b}) i k : ℝ)) =O[atTop]
      growthScale (Fintype.card E - 2) := by
  classical
  induction R using Finset.induction_on generalizing i with
  | empty =>
    rw [Finset.coe_empty, endsAt_empty, empty_union]
    simp only [patternBetti_pair_eq hab (ha.trans hb.symm)]
    split_ifs
    · exact isBigO_wordTupleCount (by omega)
    · simpa using isBigO_zero _ _
  | insert v R hv ih =>
    rw [Finset.mem_insert, not_or] at hw
    rw [Finset.coe_insert, endsAt_insert, union_right_comm]
    refine isBigO_patternBetti_union (v := v) ((isFreeAt_endsAt hv).union ?_) (fun _ h => h)
      (ih hw.2) i
    rintro _ (rfl | rfl)
    exacts [ha ▸ hw.1, hb ▸ hw.1]

end TopComb.Multigraph
