module

public import TopComb.TolerantTverberg.Sharp.Clean
public import TopComb.VCDimension.CleanTracesDefs
public import TopComb.VCDimension.ComplementClosed

/-!
# Repeated sites: traces of clean words on packets and on sites

A packet consists of `J = Jq d (2 ^ s)` sites, `2 ^ s ≥ r`. For `d + 2` disjoint packets there is
a pattern `A` such that no color fiber of a word that is clean on the packets contains the packets
in `A` and misses the other packets, or conversely (`exists_packet_pattern_not_isClean`). Hence the
color fibers of clean words that contain or miss each of `l` packets have at most
`2 (C(l, 0) + ⋯ + C(l, d))` traces on the packets:

* `card_packet_traces_le`: for the family of all clean words;
* `card_cleanTraces_packets_le`, `partialVC_packets`: for rows with marks, in the terms of
  `TopComb.VCDimension.cleanTraces`; the tests may be repeated.

For individual sites this gives a weaker bound with a larger exponent:

* `card_site_traces_le`: the color fibers of clean words have at most `∑_{i < (d + 2) J} C(l, i)`
  traces on `l` sites;
* `card_restrictions_le`: at most the `r`-th power of this number of restrictions to `l` sites;
* `partialVC_sites`: with tests `(v, a)`, which ask whether `g v = a`, clean words shatter no
  `r ((d + 2) J - 1) + 1` tests.

Source: M. Kim, A. Lopez, J. Seo, P. Soberón, *Topological Tverberg theorems with tolerance*,
arXiv:2612.30206, Section 5.1.
-/

@[expose] public section

open Finset TopComb.VCDimension

namespace TopComb.TolerantTverberg

variable {V : Type} [Fintype V] [DecidableEq V] {r d s : ℕ} {f : (V → ℝ) → Fin d → ℝ}

/-! ### Packets -/

/-- **Repeated sites** (Section 5.1 of arXiv:2612.30206). For `d + 2` disjoint packets of
`Jq d (2 ^ s)` sites there is a set `A` of packets such that no color fiber of a clean word
contains the packets in `A` and misses the others, or misses the packets in `A` and contains the
others. -/
theorem exists_packet_pattern_not_isClean (hs : r ≤ 2 ^ s) (hf : ContinuousOn f (simplex V))
    (e : Fin (d + 2) × Fin (Jq d (2 ^ s)) ↪ V) :
    ∃ A : Finset (Fin (d + 2)), ∀ (g : V → Fin r) (a : Fin r) (W : Finset V), (∀ u, e u ∈ W) →
      ((∀ i j, g (e (i, j)) = a ↔ i ∈ A) ∨ ∀ i j, g (e (i, j)) = a ↔ i ∉ A) →
      ¬ IsClean f (Kq d (2 ^ s)) g W := by
  obtain ⟨p, -, hpd, H⟩ := exists_coincidence_not_isClean hs hf e (fun p => p) continuousOn_id
    (fun _ hp => hp) (K := Kq d (2 ^ s)) (by
      rw [Fintype.card_fin]
      exact (le_max_left _ _).trans (le_max_left _ _))
  have hinj : ∀ b : Bool, ∀ c c' k k', p b c ≠ 0 → p b c' ≠ 0 → e (c, k) = e (c', k') → k = k' :=
    fun _ _ _ _ _ _ _ h => congrArg Prod.snd (e.injective h)
  have hd : ∀ c, p false c ≠ 0 → c ∉ supp (p true) := fun c hc h =>
    disjoint_left.1 hpd h (mem_supp.2 hc)
  refine ⟨supp (p true), fun g a W hW h => ?_⟩
  rcases h with h | h
  · exact H true g a W hW (fun c hc k => (h c k).2 (mem_supp.2 hc))
      (fun c hc k hk => hd c hc ((h c k).1 hk)) (hinj _)
  · exact H false g a W hW (fun c hc k => (h c k).2 (hd c hc))
      (fun c hc k hk => (h c k).1 hk (mem_supp.2 hc)) (hinj _)

/-- The restriction of a family of packets to `n` of them. -/
private def subPackets {ι : Type*} {n m : ℕ} (e : ι × Fin m ↪ V) (t : Fin n ↪ ι) :
    Fin n × Fin m ↪ V := (t.prodMap (Function.Embedding.refl _)).trans e

/-- A family of sets of packets that are traces of color fibers of clean words has at most
`2 ∑_{i ≤ d} C(l, i)` members, where `l` is the number of packets. -/
private theorem card_le_of_traces (hs : r ≤ 2 ^ s) (hf : ContinuousOn f (simplex V))
    {ι : Type*} [Fintype ι] [DecidableEq ι] (e : ι × Fin (Jq d (2 ^ s)) ↪ V)
    (𝒜 : Finset (Finset ι)) (h𝒜 : ∀ B ∈ 𝒜, ∃ (g : V → Fin r) (a : Fin r),
      IsClean f (Kq d (2 ^ s)) g (univ.map e) ∧ ∀ i j, g (e (i, j)) = a ↔ i ∈ B) :
    #𝒜 ≤ 2 * ∑ i ∈ range (d + 1), (Fintype.card ι).choose i := by
  refine card_le_two_mul_sum_choose_of_vcDim_union_compls
    (vcDim_lt_of_forall_exists_pattern (Nat.succ_pos _) fun t => ?_)
  obtain ⟨A, hA⟩ := exists_packet_pattern_not_isClean hs hf (subPackets e t)
  refine ⟨A, fun B hB hBA => ?_⟩
  rcases mem_union.1 hB with hB | hB
  · obtain ⟨g, a, hg, hga⟩ := h𝒜 B hB
    exact hA g a _ (fun u => mem_map_of_mem e (mem_univ _))
      (Or.inl fun i j => (hga (t i) j).trans (hBA i)) hg
  · obtain ⟨g, a, hg, hga⟩ := h𝒜 Bᶜ (mem_compls.1 hB)
    exact hA g a _ (fun u => mem_map_of_mem e (mem_univ _))
      (Or.inr fun i j => (hga (t i) j).trans (mem_compl.trans (not_congr (hBA i)))) hg

open Classical in
/-- **Traces on packets** (Section 5.1 of arXiv:2612.30206). On `l` disjoint packets of
`Jq d (2 ^ s)` sites, `2 ^ s ≥ r`, the color fibers of clean words that contain or miss each packet
have at most `2 (C(l, 0) + ⋯ + C(l, d))` traces. -/
theorem card_packet_traces_le (hs : r ≤ 2 ^ s) (hf : ContinuousOn f (simplex V)) {l : ℕ}
    (e : Fin l × Fin (Jq d (2 ^ s)) ↪ V) :
    #{B : Finset (Fin l) | ∃ (g : V → Fin r) (a : Fin r),
        IsClean f (Kq d (2 ^ s)) g (univ.map e) ∧
        ∀ i j, (g (e (i, j)) = a ↔ i ∈ B)} ≤ 2 * ∑ i ∈ range (d + 1), l.choose i := by
  refine (card_le_of_traces hs hf e _ fun B hB => (mem_filter.1 hB).2).trans ?_
  rw [Fintype.card_fin]

section Marks

variable {ι R : Type} [Fintype R] {x : R → ι → Bool} {M : R → ι → Prop} {g : R → V → Fin r}
  {a : R → Fin r} {T : R → Finset V}

/-- **Traces on packets, for rows with marks.** The row `ρ` belongs to the fiber `g ρ = a ρ` of a
word that is clean off `T ρ`. If the packet `i` is not marked, then it is disjoint from `T ρ`, and
the fiber contains it for `x ρ i = true` and misses it for `x ρ i = false`. Then the rows have at
most `2 (C(l, 0) + ⋯ + C(l, d))` traces without marks on `l` packets, which may be repeated. -/
theorem card_cleanTraces_packets_le (hs : r ≤ 2 ^ s) (hf : ContinuousOn f (simplex V))
    (e : ι × Fin (Jq d (2 ^ s)) ↪ V)
    (hT : ∀ ρ, ∀ W, Disjoint W (T ρ) → IsClean f (Kq d (2 ^ s)) (g ρ) W)
    (hx : ∀ ρ i, ¬ M ρ i → ∀ j, e (i, j) ∉ T ρ ∧ (g ρ (e (i, j)) = a ρ ↔ x ρ i = true))
    {l : ℕ} (ω : Fin l → ι) :
    #(cleanTraces x M ω) ≤ 2 * ∑ i ∈ range (d + 1), l.choose i := by
  classical
  -- the packets that occur
  let I : Finset ι := univ.image ω
  let ω' : Fin l → I := fun j => ⟨ω j, mem_image_of_mem ω (mem_univ j)⟩
  let e' : I × Fin (Jq d (2 ^ s)) ↪ V :=
    ((Function.Embedding.subtype (· ∈ I)).prodMap (Function.Embedding.refl _)).trans e
  let 𝒜 : Finset (Finset I) :=
    {B | ∃ (g : V → Fin r) (a : Fin r), IsClean f (Kq d (2 ^ s)) g (univ.map e') ∧
      ∀ i j, g (e' (i, j)) = a ↔ i ∈ B}
  have h1 : cleanTraces x M ω ⊆ 𝒜.image fun B j => decide (ω' j ∈ B) := by
    intro t ht
    obtain ⟨ρ, hρ, rfl⟩ := mem_image.1 ht
    have hρ := (mem_filter.1 hρ).2
    have hM : ∀ i : I, ¬ M ρ i := fun i => by
      obtain ⟨j, -, hj⟩ := mem_image.1 i.2
      exact hj ▸ hρ j
    refine mem_image.2 ⟨({i | x ρ i = true} : Finset I), mem_filter.2 ⟨mem_univ _, g ρ, a ρ,
      hT ρ _ (disjoint_left.2 fun v hv => ?_), fun i j => ?_⟩, funext fun j => ?_⟩
    · obtain ⟨u, -, rfl⟩ := mem_map.1 hv
      exact (hx ρ u.1 (hM _) u.2).1
    · rw [mem_filter]
      exact (hx ρ i (hM _) j).2.trans (by simp)
    · simp [ω']
  refine (card_le_card h1).trans (card_image_le.trans ((card_le_of_traces hs hf e' 𝒜
    fun B hB => (mem_filter.1 hB).2).trans (Nat.mul_le_mul_left 2 (sum_le_sum fun i _ =>
      Nat.choose_le_choose i ?_))))
  rw [Fintype.card_coe]
  exact card_image_le.trans (by simp)

/-- If the traces on `ω` are all possible ones, then the tests are different. -/
private theorem injective_of_cleanTraces_eq_univ {Ω : Type} {x : R → Ω → Bool} {M : R → Ω → Prop}
    {l : ℕ} {ω : Fin l → Ω} (h : cleanTraces x M ω = univ) : Function.Injective ω := by
  classical
  intro j j' hjj
  by_contra hne
  have h1 : (fun k => decide (k = j)) ∈ cleanTraces x M ω := h ▸ mem_univ _
  obtain ⟨ρ, -, hρ⟩ := mem_image.1 h1
  have h2 := congrFun hρ j
  have h3 := congrFun hρ j'
  simp only [decide_true, hjj] at h2
  simp only [Ne.symm hne, decide_false, h2] at h3
  exact Bool.false_ne_true h3.symm

/-- Every trace on `ω` that occurs is the trace of a row without marks. -/
private theorem exists_row_of_cleanTraces_eq_univ {Ω : Type} {x : R → Ω → Bool} {M : R → Ω → Prop}
    {l : ℕ} {ω : Fin l → Ω} (h : cleanTraces x M ω = univ) (t : Fin l → Bool) :
    ∃ ρ, (∀ j, ¬ M ρ (ω j)) ∧ ∀ j, x ρ (ω j) = t j := by
  classical
  have h1 : t ∈ cleanTraces x M ω := h ▸ mem_univ _
  obtain ⟨ρ, hρ, ht⟩ := mem_image.1 h1
  exact ⟨ρ, (mem_filter.1 hρ).2, congrFun ht⟩

/-- In the situation of `card_cleanTraces_packets_le` the rows shatter no `d + 2` packets. -/
theorem partialVC_packets (hs : r ≤ 2 ^ s) (hf : ContinuousOn f (simplex V))
    (e : ι × Fin (Jq d (2 ^ s)) ↪ V)
    (hT : ∀ ρ, ∀ W, Disjoint W (T ρ) → IsClean f (Kq d (2 ^ s)) (g ρ) W)
    (hx : ∀ ρ i, ¬ M ρ i → ∀ j, e (i, j) ∉ T ρ ∧ (g ρ (e (i, j)) = a ρ ↔ x ρ i = true)) :
    PartialVC x M (d + 1) := by
  intro ω h
  obtain ⟨A, hA⟩ := exists_packet_pattern_not_isClean hs hf
    (subPackets e ⟨ω, injective_of_cleanTraces_eq_univ h⟩)
  obtain ⟨ρ, hM, hρ⟩ := exists_row_of_cleanTraces_eq_univ h fun i => decide (i ∈ A)
  refine hA (g ρ) (a ρ) (univ.map (subPackets e ⟨ω, injective_of_cleanTraces_eq_univ h⟩))
    (fun u => mem_map_of_mem _ (mem_univ _)) (Or.inl fun i j => ?_)
    (hT ρ _ (disjoint_left.2 fun v hv => ?_))
  · refine (hx ρ (ω i) (hM i) j).2.trans ?_
    rw [hρ i, decide_eq_true_iff]
  · obtain ⟨u, -, rfl⟩ := mem_map.1 hv
    exact (hx ρ (ω u.1) (hM u.1) u.2).1

end Marks

/-! ### Individual sites -/

/-- For `(d + 2) J` sites there is a pattern that is not the trace of a color fiber of a clean
word. -/
theorem exists_site_pattern_not_isClean (hs : r ≤ 2 ^ s) (hf : ContinuousOn f (simplex V))
    (e : Fin ((d + 2) * Jq d (2 ^ s)) ↪ V) :
    ∃ A : Finset (Fin ((d + 2) * Jq d (2 ^ s))), ∀ (g : V → Fin r) (a : Fin r) (W : Finset V),
      (∀ u, e u ∈ W) → (∀ i, g (e i) = a ↔ i ∈ A) → ¬ IsClean f (Kq d (2 ^ s)) g W := by
  obtain ⟨A, hA⟩ := exists_packet_pattern_not_isClean hs hf (finProdFinEquiv.toEmbedding.trans e)
  refine ⟨(A ×ˢ univ).map finProdFinEquiv.toEmbedding, fun g a W hW h =>
    hA g a W (fun u => hW _) (Or.inl fun i j => (h _).trans ?_)⟩
  rw [mem_map', mem_product]
  exact and_iff_left (mem_univ _)

open Classical in
/-- **Weak bound for sites** (Section 5.1 of arXiv:2612.30206). On `l` sites the color fibers of
clean words have at most `∑_{i < (d + 2) J} C(l, i)` traces, `J = Jq d (2 ^ s)`. -/
theorem card_site_traces_le (hs : r ≤ 2 ^ s) (hf : ContinuousOn f (simplex V)) {l : ℕ}
    (e : Fin l ↪ V) :
    #{B : Finset (Fin l) | ∃ (g : V → Fin r) (a : Fin r),
        IsClean f (Kq d (2 ^ s)) g (univ.map e) ∧ ∀ i, (g (e i) = a ↔ i ∈ B)} ≤
      ∑ i ∈ range ((d + 2) * Jq d (2 ^ s)), l.choose i := by
  have hJ : 0 < (d + 2) * Jq d (2 ^ s) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  refine (card_le_sum_choose_of_vcDim_lt (vcDim_lt_of_forall_exists_pattern hJ fun t => ?_)).trans
    (by rw [Fintype.card_fin])
  obtain ⟨A, hA⟩ := exists_site_pattern_not_isClean hs hf (t.trans e)
  refine ⟨A, fun B hB hBA => ?_⟩
  obtain ⟨g, a, hg, hga⟩ := (mem_filter.1 hB).2
  exact hA g a _ (fun u => mem_map_of_mem e (mem_univ _))
    (fun i => (hga (t i)).trans (hBA i)) hg

open Classical in
/-- **Weak bound for words** (Section 5.1 of arXiv:2612.30206). The clean words have at most
`(∑_{i < (d + 2) J} C(l, i)) ^ r` restrictions to `l` sites. -/
theorem card_restrictions_le (hs : r ≤ 2 ^ s) (hf : ContinuousOn f (simplex V)) {l : ℕ}
    (e : Fin l ↪ V) :
    #{h : Fin l → Fin r | ∃ g : V → Fin r,
        IsClean f (Kq d (2 ^ s)) g (univ.map e) ∧ ∀ i, g (e i) = h i} ≤
      (∑ i ∈ range ((d + 2) * Jq d (2 ^ s)), l.choose i) ^ r := by
  let 𝒜 : Finset (Finset (Fin l)) := {B | ∃ (g : V → Fin r) (a : Fin r),
    IsClean f (Kq d (2 ^ s)) g (univ.map e) ∧ ∀ i, (g (e i) = a ↔ i ∈ B)}
  calc _ ≤ #(Fintype.piFinset fun _ : Fin r => 𝒜) := by
        refine card_le_card_of_injOn (fun h a => ({i | h i = a} : Finset (Fin l)))
          (fun h hh => mem_coe.2 (Fintype.mem_piFinset.2 fun a => ?_)) fun h _ h' _ hhh => ?_
        · obtain ⟨g, hg, hgh⟩ := (mem_filter.1 (mem_coe.1 hh)).2
          exact mem_filter.2 ⟨mem_univ _, g, a, hg, fun i => by simp [hgh]⟩
        · refine funext fun i => ?_
          have h1 : ({j | h j = h i} : Finset (Fin l)) = ({j | h' j = h i} : Finset (Fin l)) :=
            congrFun hhh (h i)
          have h2 : i ∈ ({j | h j = h i} : Finset (Fin l)) := by simp
          exact (mem_filter.1 (h1 ▸ h2)).2.symm
    _ = #𝒜 ^ r := by simp [Fintype.card_piFinset]
    _ ≤ _ := Nat.pow_le_pow_left (card_site_traces_le hs hf e) r

/-- **Weak bound for words, for rows with marks.** The words `g ρ` are clean off `T ρ`, the tests
are the pairs `(v, a)`, with the value of `g ρ v = a`, and the tests with `v ∈ T ρ` are marked. Then
no `r ((d + 2) J - 1) + 1` tests are shattered, `J = Jq d (2 ^ s)`. -/
theorem partialVC_sites (hs : r ≤ 2 ^ s) (hf : ContinuousOn f (simplex V)) {R : Type} [Fintype R]
    {g : R → V → Fin r} {T : R → Finset V}
    (hT : ∀ ρ, ∀ W, Disjoint W (T ρ) → IsClean f (Kq d (2 ^ s)) (g ρ) W) :
    PartialVC (fun ρ (u : V × Fin r) => decide (g ρ u.1 = u.2)) (fun ρ u => u.1 ∈ T ρ)
      (r * ((d + 2) * Jq d (2 ^ s) - 1)) := by
  intro ω h
  have hinj := injective_of_cleanTraces_eq_univ h
  have hJ : 0 < (d + 2) * Jq d (2 ^ s) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  -- many tests with the same label
  obtain ⟨a, -, ha⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s := (univ : Finset (Fin (r * ((d + 2) * Jq d (2 ^ s) - 1) + 1))))
    (t := (univ : Finset (Fin r))) (f := fun j => (ω j).2) (n := (d + 2) * Jq d (2 ^ s) - 1)
    (fun _ _ => mem_univ _) (by simp only [card_univ, Fintype.card_fin]; exact Nat.lt_succ_self _)
  have ha' := Nat.succ_le_of_lt ha
  rw [Nat.succ_eq_add_one, Nat.sub_add_cancel hJ] at ha'
  obtain ⟨S, hS, hSc⟩ := exists_subset_card_eq ha'
  let t : Fin ((d + 2) * Jq d (2 ^ s)) ↪ Fin (r * ((d + 2) * Jq d (2 ^ s) - 1) + 1) :=
    (S.equivFinOfCardEq hSc).symm.toEmbedding.trans (Function.Embedding.subtype _)
  have ht : ∀ i, (ω (t i)).2 = a := fun i =>
    (mem_filter.1 (hS (coe_mem ((S.equivFinOfCardEq hSc).symm i)))).2
  let e : Fin ((d + 2) * Jq d (2 ^ s)) ↪ V :=
    ⟨fun i => (ω (t i)).1, fun i i' h =>
      t.injective (hinj (Prod.ext h ((ht i).trans (ht i').symm)))⟩
  obtain ⟨A, hA⟩ := exists_site_pattern_not_isClean hs hf e
  classical
  obtain ⟨ρ, hM, hρ⟩ := exists_row_of_cleanTraces_eq_univ h fun j => decide (j ∈ A.map t)
  refine hA (g ρ) a (univ.map e) (fun u => mem_map_of_mem _ (mem_univ _)) (fun i => ?_)
    (hT ρ _ (disjoint_left.2 fun v hv => ?_))
  · have h1 := hρ (t i)
    rw [ht i, decide_eq_decide, mem_map'] at h1
    exact h1
  · obtain ⟨i, -, rfl⟩ := mem_map.1 hv
    exact hM (t i)

end TopComb.TolerantTverberg
