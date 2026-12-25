module

public import TopComb.Kneser.AFL
public import TopComb.Kneser.AlternationNumber
public import TopComb.Kneser.Greedy

@[expose] public section

/-!
# Multiple Kneser hypergraphs

Let a finite set with `n` elements be divided into classes `Pᵢ` (the fibers of a map `col`) and let
`sᵢ` be natural numbers. The multiple Kneser hypergraph has as vertices the `k`-sets with at most
`sᵢ` elements in the class `Pᵢ` for every `i` (`TopComb.multipleKSets`), and as edges the `r`-tuples
of pairwise disjoint vertices. M. Alishahi and H. Hajiabolhassan determined its chromatic number for
`r = 2`, and for every `r` if `|Pᵢ| ≤ 2sᵢ`.

* `TopComb.familyChromatic_two_multipleKSets`: for `r = 2` it is `n - M + 1` (and `1` if this is
  less than `1`), where `M` is the number `TopComb.multipleKneserBound`: the maximum of
  `2k - 1 + ∑_{i ∈ J} (|Pᵢ| - fᵢ)` over the sets `J` of classes with `∑_{i ∈ J} fᵢ ≤ 2k - 1`, and
  `fᵢ = min(2sᵢ, |Pᵢ|)`.
* `TopComb.familyChromatic_multipleKSets_of_card_le`: for `|Pᵢ| ≤ 2sᵢ` it is
  `⌈(n - r(k - 1)) / (r - 1)⌉`, as for all `k`-sets.
* `TopComb.chromaticNumber_multipleKSets_prod`: the graph of the independent sets with `k` vertices
  in `m` disjoint copies of the complete graph `K_t`, adjacent if they are disjoint, has chromatic
  number `t(m - k + 1)`. C. Tardif introduced this graph as a fractional multiple of `K_t`, and
  R. Naserasr and C. Tardif asked for its chromatic number for odd `t`.

The upper bounds hold for every `r` (`TopComb.familyColorable_multipleKSets`). The lower bounds
follow from the bound by the alternation number for an order in which the classes are intervals: in
an alternating tuple the numbers of elements in an interval of one part and of all other parts
differ by at most one in one direction (`TopComb.IsAlternatingTuple.card_filter_le`).

## References

* M. Alishahi, H. Hajiabolhassan, *On the chromatic number of general Kneser hypergraphs*,
  J. Combin. Theory Ser. B 115 (2015), 186–209, arXiv:1302.5394, Section 4.
-/

noncomputable section

open Finset

namespace TopComb

variable {α ι : Type*}

/-- In an alternating tuple the part `Aᵢ` has at most one more element in an interval than all other
parts together. -/
theorem IsAlternatingTuple.card_filter_le [LinearOrder α] {r : ℕ} {A : Fin r → Finset α}
    (hA : IsAlternatingTuple A) {p : α → Prop} [DecidablePred p]
    (hp : ∀ a b x, a < x → x < b → p a → p b → p x) (i : Fin r) :
    ((A i).filter p).card ≤ ∑ j ∈ univ.erase i, ((A j).filter p).card + 1 := by
  refine (card_le_of_interleaved (t := (univ.erase i).biUnion fun j => (A j).filter p)
    fun a ha b hb hab _ => ?_).trans (Nat.add_le_add_right card_biUnion_le 1)
  obtain ⟨ha, hpa⟩ := mem_filter.1 ha
  obtain ⟨hb, hpb⟩ := mem_filter.1 hb
  obtain ⟨j, hj, x, hx, h1, h2⟩ := hA.2 i a ha b hb hab
  exact ⟨x, mem_biUnion.2 ⟨j, mem_erase.2 ⟨hj, mem_univ _⟩,
    mem_filter.2 ⟨hx, hp a b x h1 h2 hpa hpb⟩⟩, h1, h2⟩

/-- Every finite set divided into classes has a linear order in which the classes are intervals. -/
theorem exists_linearOrder_forall_fiber [Finite α] [Finite ι] (col : α → ι) :
    ∃ _ : LinearOrder α, ∀ a b x : α, a < x → x < b → col a = col b → col x = col a := by
  have := Fintype.ofFinite α
  have := Fintype.ofFinite ι
  let e := Fintype.equivFin ι
  let g : α → Lex (Fin (Fintype.card ι) × Fin (Fintype.card α)) := fun a =>
    toLex (e (col a), Fintype.equivFin α a)
  have hg : Function.Injective g := fun a b h =>
    (Fintype.equivFin α).injective (congrArg Prod.snd (toLex.injective h))
  refine ⟨LinearOrder.lift' g hg, fun a b x h1 h2 hab => e.injective ?_⟩
  have h1' : e (col a) ≤ e (col x) := Prod.Lex.monotone_fst _ _ (le_of_lt (show g a < g x from h1))
  have h2' : e (col x) ≤ e (col b) := Prod.Lex.monotone_fst _ _ (le_of_lt (show g x < g b from h2))
  rw [← hab] at h2'
  exact le_antisymm h2' h1'

section Multiple

variable [DecidableEq ι] {col : α → ι} {s : ι → ℕ} {r k : ℕ}

/-- The sets with `k` elements that have at most `s i` elements in every class `col⁻¹(i)`: the
vertices of the multiple Kneser hypergraph. -/
def multipleKSets (col : α → ι) (s : ι → ℕ) (k : ℕ) : Set (Finset α) :=
  {σ | σ.card = k ∧ ∀ i, (σ.filter fun a => col a = i).card ≤ s i}

theorem empty_notMem_multipleKSets (hk : 1 ≤ k) : ∅ ∉ multipleKSets col s k := fun h => by
  have := h.1
  simp at this
  omega

/-- A set `A` contains a vertex of the multiple Kneser hypergraph if the sum of the numbers
`min(sᵢ, |A ∩ Pᵢ|)` is at least `k`. -/
theorem exists_subset_mem_multipleKSets [Fintype ι] {A : Finset α}
    (h : k ≤ ∑ i, min (s i) (A.filter fun a => col a = i).card) :
    ∃ σ ⊆ A, σ ∈ multipleKSets col s k := by
  classical
  choose C hC hcard using fun i => exists_subset_card_eq
    (min_le_right (s i) (A.filter fun a => col a = i).card)
  have hd : (univ.biUnion C).card = ∑ i, min (s i) (A.filter fun a => col a = i).card := by
    rw [card_biUnion fun i _ j _ hij => disjoint_left.2 fun a ha hb => hij ?_]
    · exact sum_congr rfl fun i _ => hcard i
    · exact (mem_filter.1 (hC i ha)).2.symm.trans (mem_filter.1 (hC j hb)).2
  obtain ⟨σ, hσ, hσk⟩ := exists_subset_card_eq (h.trans_eq hd.symm)
  refine ⟨σ, fun a ha => ?_, hσk, fun i => (card_le_card fun a ha => ?_).trans
    ((hcard i).trans_le (min_le_left _ _))⟩
  · obtain ⟨i, -, hi⟩ := mem_biUnion.1 (hσ ha)
    exact (mem_filter.1 (hC i hi)).1
  · obtain ⟨ha, hai⟩ := mem_filter.1 ha
    obtain ⟨j, -, hj⟩ := mem_biUnion.1 (hσ ha)
    rwa [show i = j from hai.symm.trans (mem_filter.1 (hC j hj)).2]

variable [Fintype α]

/-- The number `fᵢ = min(r sᵢ, |Pᵢ|)`: `r` disjoint vertices have at most `fᵢ` elements in `Pᵢ`. -/
def classCapacity (r : ℕ) (col : α → ι) (s : ι → ℕ) (i : ι) : ℕ :=
  min (r * s i) (univ.filter fun a => col a = i).card

/-- The number `M_{r,π}` of arXiv:1302.5394: the maximum of `rk - 1 + ∑_{i ∈ J} (|Pᵢ| - fᵢ)` over
the sets `J` of classes with `∑_{i ∈ J} fᵢ ≤ rk - 1`. -/
def multipleKneserBound [Fintype ι] (r : ℕ) (col : α → ι) (s : ι → ℕ) (k : ℕ) : ℕ :=
  (univ.filter fun J : Finset ι => ∑ i ∈ J, classCapacity r col s i ≤ r * k - 1).sup fun J =>
    r * k - 1 + ∑ i ∈ J, ((univ.filter fun a => col a = i).card - classCapacity r col s i)

theorem le_multipleKneserBound [Fintype ι] {J : Finset ι}
    (hJ : ∑ i ∈ J, classCapacity r col s i ≤ r * k - 1) :
    r * k - 1 + ∑ i ∈ J, ((univ.filter fun a => col a = i).card - classCapacity r col s i) ≤
      multipleKneserBound r col s k :=
  le_sup (f := fun J : Finset ι => r * k - 1 +
    ∑ i ∈ J, ((univ.filter fun a => col a = i).card - classCapacity r col s i))
    (mem_filter.2 ⟨mem_univ _, hJ⟩)

theorem exists_eq_multipleKneserBound [Fintype ι] (r : ℕ) (col : α → ι) (s : ι → ℕ) (k : ℕ) :
    ∃ J : Finset ι, ∑ i ∈ J, classCapacity r col s i ≤ r * k - 1 ∧
      multipleKneserBound r col s k = r * k - 1 +
        ∑ i ∈ J, ((univ.filter fun a => col a = i).card - classCapacity r col s i) := by
  obtain ⟨J, hJ, h⟩ := exists_mem_eq_sup
    (univ.filter fun J : Finset ι => ∑ i ∈ J, classCapacity r col s i ≤ r * k - 1)
    ⟨∅, by simp⟩ fun J => r * k - 1 +
      ∑ i ∈ J, ((univ.filter fun a => col a = i).card - classCapacity r col s i)
  exact ⟨J, (mem_filter.1 hJ).2, h⟩

/-- **The upper bound for multiple Kneser hypergraphs**: `1 + b` colors suffice if
`n ≤ (r - 1) b + (rk - 1) + ∑_{i ∈ J} (|Pᵢ| - fᵢ)` for a set `J` of classes with
`∑_{i ∈ J} fᵢ ≤ rk - 1`. The classes in `J` and `rk - 1 - ∑_{i ∈ J} fᵢ` further points contain no
`r` disjoint vertices. -/
theorem familyColorable_multipleKSets (hr : 2 ≤ r) (hk : 1 ≤ k) {J : Finset ι} {b : ℕ}
    (hJ : ∑ i ∈ J, classCapacity r col s i ≤ r * k - 1)
    (hb : Fintype.card α ≤ (r - 1) * b + (r * k - 1 +
      ∑ i ∈ J, ((univ.filter fun a => col a = i).card - classCapacity r col s i))) :
    FamilyColorable r (1 + b) (multipleKSets col s k) := by
  classical
  have hrk : 1 ≤ r * k := Nat.mul_pos (by omega) hk
  set U : Finset α := univ.filter fun a => col a ∈ J with hU
  have hUcard : U.card = ∑ i ∈ J, (univ.filter fun a => col a = i).card := by
    rw [card_eq_sum_card_fiberwise (s := U) (f := col) (t := J)
      fun a ha => (mem_filter.1 (mem_coe.1 ha)).2]
    refine sum_congr rfl fun i hi => congrArg card (ext fun a => ?_)
    simp only [hU, mem_filter, mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨h ▸ hi, h⟩⟩
  have hsum : ∑ i ∈ J, (univ.filter fun a => col a = i).card =
      ∑ i ∈ J, ((univ.filter fun a => col a = i).card - classCapacity r col s i) +
        ∑ i ∈ J, classCapacity r col s i := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => (Nat.sub_add_cancel (min_le_right _ _)).symm
  obtain ⟨L, hLU, hL⟩ := exists_subset_card_eq
    (min_le_right (r * k - 1 - ∑ i ∈ J, classCapacity r col s i) Uᶜ.card)
  have hdisj : Disjoint U L := disjoint_compl_right.mono_right hLU
  -- the vertices inside `U ∪ L` get one color
  have h1 : FamilyColorable r 1 {σ ∈ multipleKSets col s k | σ ⊆ U ∪ L} := by
    refine familyColorable_one_iff.2 fun σ hσ hd => ?_
    have h2 (i) : (σ i).card ≤
        ∑ j ∈ J, ((σ i).filter fun a => col a = j).card + (σ i ∩ L).card := by
      have h3 : σ i ⊆ (J.biUnion fun j => (σ i).filter fun a => col a = j) ∪ (σ i ∩ L) := by
        intro a ha
        rcases mem_union.1 ((hσ i).2 ha) with h | h
        · exact mem_union_left _ (mem_biUnion.2
            ⟨col a, (mem_filter.1 h).2, mem_filter.2 ⟨ha, rfl⟩⟩)
        · exact mem_union_right _ (mem_inter.2 ⟨ha, h⟩)
      exact (card_le_card h3).trans ((card_union_le _ _).trans
        (Nat.add_le_add_right card_biUnion_le _))
    have h4 (j) : ∑ i, ((σ i).filter fun a => col a = j).card ≤ classCapacity r col s j := by
      refine le_min ?_ ?_
      · exact (sum_le_sum fun i _ => (hσ i).1.2 j).trans_eq (by simp)
      · rw [← card_biUnion fun i _ i' _ hi => disjoint_filter_filter (hd i i' hi)]
        exact card_le_card (biUnion_subset.2 fun i _ => filter_subset_filter _ (subset_univ _))
    have h5 : ∑ i, (σ i ∩ L).card ≤ L.card := by
      rw [← card_biUnion fun i _ i' _ hi => (hd i i' hi).mono inter_subset_left inter_subset_left]
      exact card_le_card (biUnion_subset.2 fun i _ => inter_subset_right)
    have h6 : r * k ≤ ∑ j ∈ J, classCapacity r col s j + L.card := by
      calc r * k = ∑ i, (σ i).card := by simp [fun i => (hσ i).1.1]
        _ ≤ ∑ i, (∑ j ∈ J, ((σ i).filter fun a => col a = j).card + (σ i ∩ L).card) :=
          sum_le_sum fun i _ => h2 i
        _ = ∑ j ∈ J, ∑ i, ((σ i).filter fun a => col a = j).card + ∑ i, (σ i ∩ L).card := by
          rw [sum_add_distrib, sum_comm]
        _ ≤ _ := Nat.add_le_add (sum_le_sum fun j _ => h4 j) h5
    have := min_le_left (r * k - 1 - ∑ i ∈ J, classCapacity r col s i) Uᶜ.card
    omega
  -- every other vertex meets the complement
  have h2 : FamilyColorable r b {σ ∈ multipleKSets col s k | ¬ σ ⊆ U ∪ L} := by
    refine familyColorable_of_meets_finset hr (U ∪ L)ᶜ ?_ fun σ hσ => ?_
    · have h3 := card_add_card_compl (U ∪ L)
      have h4 := card_add_card_compl U
      rw [card_union_of_disjoint hdisj] at h3
      rcases min_choice (r * k - 1 - ∑ i ∈ J, classCapacity r col s i) Uᶜ.card with h | h <;>
        rw [h] at hL <;> omega
    · obtain ⟨a, ha, haU⟩ := not_subset.1 hσ.2
      exact ⟨a, ha, mem_compl.2 haU⟩
  exact (h1.union h2).mono fun σ hσ => (em (σ ⊆ U ∪ L)).imp (⟨hσ, ·⟩) (⟨hσ, ·⟩)

variable [Fintype ι]

/-- For `r = 2` and an order in which the classes are intervals, the alternation number is less than
`M`. -/
theorem orderAlternation_two_multipleKSets_lt [LinearOrder α] (hk : 1 ≤ k)
    (hcol : ∀ a b x : α, a < x → x < b → col a = col b → col x = col a) :
    orderAlternation 2 0 (multipleKSets col s k) < multipleKneserBound 2 col s k := by
  have hpos : 1 ≤ multipleKneserBound 2 col s k :=
    le_trans (by simp; omega) (le_multipleKneserBound (J := ∅) (by simp))
  suffices h : orderAlternation 2 0 (multipleKSets col s k) ≤ multipleKneserBound 2 col s k - 1 by
    omega
  refine orderAlternation_le fun A hA h => ?_
  rw [familyColorable_zero_iff_avoids two_pos] at h
  let a (j : Fin 2) (i : ι) : ℕ := ((A j).filter fun x => col x = i).card
  let p (i : ι) : ℕ := (univ.filter fun x => col x = i).card
  have hA' (j) : ∑ i, min (s i) (a j i) ≤ k - 1 := by
    by_contra! hlt
    obtain ⟨σ, hσ, hmem⟩ := exists_subset_mem_multipleKSets (col := col) (s := s) (A := A j)
      (k := k) (by change _ < ∑ i, min (s i) (a j i) at hlt; simp only [a] at hlt; omega)
    exact h j σ hmem hσ
  have hint (i : ι) : ∀ a b x : α, a < x → x < b → col a = i → col b = i → col x = i :=
    fun a b x h1 h2 ha hb => (hcol a b x h1 h2 (ha.trans hb.symm)).trans ha
  have h0 (i) : a 0 i ≤ a 1 i + 1 := by
    simpa [a, show univ.erase (0 : Fin 2) = {1} from rfl] using hA.card_filter_le (hint i) 0
  have h1 (i) : a 1 i ≤ a 0 i + 1 := by
    simpa [a, show univ.erase (1 : Fin 2) = {0} from rfl] using hA.card_filter_le (hint i) 1
  have hap (i) : a 0 i + a 1 i ≤ p i := by
    rw [← card_union_of_disjoint (disjoint_filter_filter (hA.1 0 1 (by decide)))]
    exact card_le_card (union_subset (filter_subset_filter _ (subset_univ _))
      (filter_subset_filter _ (subset_univ _)))
  have hcard (j) : (A j).card = ∑ i, a j i :=
    card_eq_sum_card_fiberwise fun _ _ => mem_univ _
  -- the classes in which the capacity is reached
  let J := univ.filter fun i => classCapacity 2 col s i ≤ a 0 i + a 1 i
  have hcap (i) : classCapacity 2 col s i = min (2 * s i) (p i) := rfl
  have hsplit : ∑ i ∈ J, (p i - classCapacity 2 col s i) =
      ∑ i, if classCapacity 2 col s i ≤ a 0 i + a 1 i then p i - classCapacity 2 col s i else 0 :=
    sum_filter _ _
  have hJ : ∑ i ∈ J, classCapacity 2 col s i ≤ ∑ i, (min (s i) (a 0 i) + min (s i) (a 1 i)) := by
    rw [sum_filter]
    refine sum_le_sum fun i _ => ?_
    have := h0 i
    have := h1 i
    have := hap i
    rw [hcap]
    split_ifs <;> omega
  have htotal : ∑ i, (a 0 i + a 1 i) ≤ ∑ i, (min (s i) (a 0 i) + min (s i) (a 1 i)) +
      ∑ i ∈ J, (p i - classCapacity 2 col s i) := by
    rw [hsplit, ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    have := h0 i
    have := h1 i
    have := hap i
    rw [hcap]
    split_ifs <;> omega
  have h2 := hA' 0
  have h3 := hA' 1
  rw [sum_add_distrib] at hJ htotal
  rw [sum_add_distrib] at htotal
  have h4 := le_multipleKneserBound (r := 2) (col := col) (s := s) (k := k) (J := J) (by omega)
  change 2 * k - 1 + ∑ i ∈ J, (p i - classCapacity 2 col s i) ≤ _ at h4
  rw [Fin.sum_univ_two, hcard, hcard]
  omega

/-- **The chromatic number of multiple Kneser graphs** (Alishahi and Hajiabolhassan). For `k ≥ 1`
and `k ≤ ∑ᵢ min(sᵢ, |Pᵢ|)` it is `n - M + 1` with subtraction in `ℕ`, which is
`max(1, n - M + 1)`. -/
theorem familyChromatic_two_multipleKSets (hk : 1 ≤ k)
    (hs : k ≤ ∑ i, min (s i) (univ.filter fun a => col a = i).card) :
    familyChromatic 2 (multipleKSets col s k) =
      Fintype.card α - multipleKneserBound 2 col s k + 1 := by
  have hF : ∅ ∉ multipleKSets col s k := empty_notMem_multipleKSets hk
  apply le_antisymm
  · obtain ⟨J, hJ, hM⟩ := exists_eq_multipleKneserBound 2 col s k
    rw [Nat.add_comm]
    refine familyChromatic_le (familyColorable_multipleKSets le_rfl hk hJ ?_)
    rw [← hM]
    omega
  · by_contra! hlt
    have hcol := familyColorable_familyChromatic le_rfl hF
    rcases Nat.eq_zero_or_pos (familyChromatic 2 (multipleKSets col s k)) with h0 | h0
    · rw [h0, familyColorable_zero_iff two_pos] at hcol
      obtain ⟨σ, -, hσ⟩ := exists_subset_mem_multipleKSets hs
      exact (Set.eq_empty_iff_forall_notMem.1 hcol) σ hσ
    · obtain ⟨_, hord⟩ := exists_linearOrder_forall_fiber col
      have := orderAlternation_two_multipleKSets_lt (s := s) hk hord
      exact not_familyColorable_of_orderAlternation (m := 0) le_rfl (by omega) hcol

/-- **Chromatic numbers of multiple Kneser hypergraphs** (Alishahi and Hajiabolhassan): if
`|Pᵢ| ≤ 2sᵢ` for every class, the chromatic number is `⌈(n - r(k - 1)) / (r - 1)⌉` for `r ≥ 2`,
`k ≥ 1` and `n ≥ rk`. For classes with one element this is the theorem of Alon, Frankl and
Lovász. -/
theorem familyChromatic_multipleKSets_of_card_le (hr : 2 ≤ r) (hk : 1 ≤ k)
    (hs : ∀ i, (univ.filter fun a => col a = i).card ≤ 2 * s i) (hn : r * k ≤ Fintype.card α) :
    familyChromatic r (multipleKSets col s k) =
      (Fintype.card α - r * (k - 1) + r - 2) / (r - 1) := by
  classical
  have hrk : r * k = r * (k - 1) + r := by
    rw [← Nat.mul_succ]
    congr 1
    omega
  refine familyChromatic_eq_of_bounds hr ?_ fun c hc => ?_
  · have h1 := le_mul_ceil_div (a := Fintype.card α - r * (k - 1)) (p := r - 1) (by omega)
    rw [show Fintype.card α - r * (k - 1) + (r - 1) - 1 =
      Fintype.card α - r * (k - 1) + r - 2 by omega] at h1
    set q := (Fintype.card α - r * (k - 1) + r - 2) / (r - 1) with hq
    obtain ⟨b, hb⟩ : ∃ b, q = 1 + b := by
      refine Nat.exists_eq_add_of_le (Nat.pos_of_ne_zero fun h0 => ?_)
      rw [h0] at h1
      omega
    rw [hb] at h1 ⊢
    rw [Nat.mul_add, Nat.mul_one] at h1
    refine familyColorable_multipleKSets hr hk (J := ∅) (by simp) ?_
    rw [sum_empty]
    omega
  · obtain ⟨_, hord⟩ := exists_linearOrder_forall_fiber col
    refine not_familyColorable_of_orderAlternation (m := 0) hr (hc.trans_le ?_)
    refine Nat.sub_le_sub_left (orderAlternation_le fun A hA h => ?_) _
    rw [familyColorable_zero_iff_avoids (by omega)] at h
    have h1 (j) : (A j).card ≤ k - 1 := by
      by_contra! hlt
      have h2 (i) : ((A j).filter fun a => col a = i).card ≤ s i := by
        have h3 := hA.card_filter_le (p := fun a => col a = i)
          (fun a b x h1 h2 ha hb => (hord a b x h1 h2 (ha.trans hb.symm)).trans ha) j
        have h4 : ((A j).filter fun a => col a = i).card +
            ∑ l ∈ univ.erase j, ((A l).filter fun a => col a = i).card ≤
              (univ.filter fun a => col a = i).card := by
          rw [add_sum_erase _ (fun l => ((A l).filter fun a => col a = i).card) (mem_univ j),
            ← card_biUnion fun l _ l' _ hl => disjoint_filter_filter (hA.1 l l' hl)]
          exact card_le_card (biUnion_subset.2 fun l _ => filter_subset_filter _ (subset_univ _))
        have := hs i
        omega
      obtain ⟨σ, hσ, hmem⟩ := exists_subset_mem_multipleKSets (col := col) (s := s) (A := A j)
        (k := k) (by
          rw [sum_congr rfl fun i _ => min_eq_right (h2 i),
            ← card_eq_sum_card_fiberwise fun _ _ => mem_univ _]
          omega)
      exact h j σ hmem hσ
    exact (sum_le_sum fun j _ => h1 j).trans_eq (by simp)

end Multiple

/-- The graph version of `TopComb.familyChromatic` for `r = 2`. -/
theorem chromaticNumber_kneserGraph_eq_familyChromatic [Fintype α] {F : Set (Finset α)}
    (hF : ∅ ∉ F) : (kneserGraph F).chromaticNumber = familyChromatic 2 F := by
  refine le_antisymm (((familyColorable_two_iff hF).1
    (familyColorable_familyChromatic le_rfl hF)).chromaticNumber_le) ?_
  refine le_iInf₂ fun c hc => Nat.cast_le.2 (familyChromatic_le ((familyColorable_two_iff hF).2 hc))

/-- **Fractional multiples of complete graphs** (conjectured by R. Naserasr and C. Tardif, proved by
Alishahi and Hajiabolhassan): the graph whose vertices are the independent sets with `k` elements in
`m` disjoint copies of `K_t`, adjacent if they are disjoint, has chromatic number `t(m - k + 1)` for
`1 ≤ k ≤ m` and `t ≥ 2`. -/
theorem chromaticNumber_multipleKSets_prod {k m t : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) (ht : 2 ≤ t) :
    (kneserGraph (multipleKSets (Prod.fst : Fin m × Fin t → Fin m)
      (fun _ => 1) k)).chromaticNumber = (t * (m - k + 1) : ℕ) := by
  have hp (i : Fin m) : (univ.filter fun a : Fin m × Fin t => a.1 = i).card = t := by
    rw [show (univ.filter fun a : Fin m × Fin t => a.1 = i) = {i} ×ˢ univ by
      ext ⟨x, y⟩; simp [eq_comm]]
    simp
  have hcap (i : Fin m) :
      classCapacity 2 (Prod.fst : Fin m × Fin t → Fin m) (fun _ => 1) i = 2 := by
    simp only [classCapacity, hp]
    omega
  have hM : multipleKneserBound 2 (Prod.fst : Fin m × Fin t → Fin m) (fun _ => 1) k =
      2 * k - 1 + (k - 1) * (t - 2) := by
    apply le_antisymm
    · obtain ⟨J, hJ, h⟩ := exists_eq_multipleKneserBound 2
        (Prod.fst : Fin m × Fin t → Fin m) (fun _ => 1) k
      rw [h]
      simp only [hcap, hp, sum_const, smul_eq_mul] at hJ ⊢
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
    · obtain ⟨J, -, hJ⟩ := exists_subset_card_eq (show k - 1 ≤ (univ : Finset (Fin m)).card by
        rw [card_univ, Fintype.card_fin]; omega)
      have h := le_multipleKneserBound (r := 2) (col := (Prod.fst : Fin m × Fin t → Fin m))
        (s := fun _ => 1) (k := k) (J := J) (by
          simp only [hcap, sum_const, smul_eq_mul, hJ]; omega)
      simpa only [hcap, hp, sum_const, smul_eq_mul, hJ] using h
  rw [chromaticNumber_kneserGraph_eq_familyChromatic (empty_notMem_multipleKSets hk),
    familyChromatic_two_multipleKSets hk (by
      simpa [hp, min_eq_left (show 1 ≤ t by omega)] using hkm), hM]
  congr 1
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' ht
  have h1 : (k + 1 + d) * (t + 2) = 2 * (k + 1) - 1 + (k + 1 - 1) * (t + 2 - 2) +
      ((t + 2) * (d + 1) - 1) := by
    have : 1 ≤ (t + 2) * (d + 1) := Nat.mul_pos (by omega) (by omega)
    zify [this, show 1 ≤ 2 * (k + 1) by omega]
    push_cast [Nat.add_sub_cancel]
    ring
  rw [h1, Nat.add_sub_cancel_left, show k + 1 + d - (k + 1) + 1 = d + 1 by omega]
  have : 1 ≤ (t + 2) * (d + 1) := Nat.mul_pos (by omega) (by omega)
  omega

end TopComb
