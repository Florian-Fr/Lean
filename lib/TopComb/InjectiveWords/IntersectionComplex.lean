module

public import TopComb.Nerve.FacetWedgeOperations
public import TopComb.PosetProducts.ProductHomology

/-!
# Increasing subsets of a linearly ordered set

Let `R` be a linearly ordered set, `s` a finite subset and `φ` an injective function from `s` to a
linearly ordered set. The increasing subsets of `s`, i.e. the nonempty finite subsets on which `φ`
is strictly increasing, are the faces of a simplicial complex `Y(s, φ)`
(`TopComb.InjectiveWords.increasingComplex`). This is the order complex of the partial order in
which `r` precedes `r'` if `r < r'` and `φ r < φ r'`, see
`TopComb.InjectiveWords.orderComplex_commonOrder_eq_increasingComplex`. For two permutations the
intersection `X(σ₁) ∩ X(σ₂)` is isomorphic to the barycentric subdivision of such a complex.

* `TopComb.InjectiveWords.exists_isFacetWedge_suspension_increasingComplex`: the suspension of
  `Y(s, φ)` is homotopy equivalent to a wedge of spheres, which have dimension at least `1` if `s`
  is not empty, and at most the length `α(s, φ)` of the longest alternating sequence.
* `TopComb.InjectiveWords.HasAlternatingSequence φ s k`: there is a `k`-alternating sequence in `s`,
  that is `r₁ < r₂ < ⋯ < r_{2k}` with `φ (r_{2i}) < φ (r_{2i-1})` and
  `φ (r_{2i-1}) < φ (r_{2i+2})`.
* `TopComb.InjectiveWords.alternationNumber φ s`: the largest such `k`, written `α(s, φ)`.
* `TopComb.InjectiveWords.succ_le_alternationNumber`: if `H̃_k(Y(s, φ)) ≠ 0`, then
  `k + 1 ≤ α(s, φ)`.

The first statement is part (a) of Theorem 3.4 of the reference after one suspension, which is the
form that is used for the complexes of two permutations. Without the suspension `Y(s, φ)` can have
several connected components: for `s = {1, …, 8}` and the values
`6, 5, 8, 7, 2, 1, 4, 3` of `φ` the complex `Y(s, φ)` is the disjoint union of two circles, which is
neither contractible nor homotopy equivalent to a wedge of spheres.

## References

* W. Chachólski, R. Levi, R. Meshulam, *On the topology of complexes of injective words*,
  arXiv:1908.03394, Section 3.
-/

@[expose] public section

noncomputable section

open AbstractSimplicialComplex PreAbstractSimplicialComplex TauCeti.AbstractSimplicialComplex
open TopComb.Nerve
open scoped ContinuousMap

universe u v

namespace TopComb.InjectiveWords

variable {R : Type u} {S : Type v} [LinearOrder R] [LinearOrder S]

/-- The complex `Y(s, φ)` of the increasing subsets of `s`: the nonempty finite subsets on which `φ`
is strictly increasing. Definition 3.1 of arXiv:1908.03394. -/
def increasingComplex (φ : R → S) (s : Set R) : PreAbstractSimplicialComplex R where
  faces := {t | t.Nonempty ∧ (t : Set R) ⊆ s ∧ StrictMonoOn φ t}
  isRelLowerSet_faces _ ht := ⟨ht.1, fun _ h hne =>
    ⟨hne, (Finset.coe_subset.2 h).trans ht.2.1, ht.2.2.mono (Finset.coe_subset.2 h)⟩⟩

variable {φ : R → S} {s : Set R}

theorem mem_increasingComplex {t : Finset R} :
    t ∈ increasingComplex φ s ↔ t.Nonempty ∧ (t : Set R) ⊆ s ∧ StrictMonoOn φ t := Iff.rfl

theorem singleton_mem_increasingComplex {r : R} : {r} ∈ increasingComplex φ s ↔ r ∈ s := by
  rw [mem_increasingComplex, Finset.coe_singleton, Set.singleton_subset_iff]
  exact ⟨fun h => h.2.1, fun h => ⟨Finset.singleton_nonempty r, h,
    Set.subsingleton_singleton.strictMonoOn φ⟩⟩

theorem increasingComplex_empty : increasingComplex φ ∅ = ⊥ :=
  SetLike.ext fun _ => iff_of_false (fun h => (mem_increasingComplex.1 h).1.ne_empty
    (Finset.coe_eq_empty.1 (Set.subset_empty_iff.1 (mem_increasingComplex.1 h).2.1))) id

theorem increasingComplex_inf (a b : Set R) :
    increasingComplex φ a ⊓ increasingComplex φ b = increasingComplex φ (a ∩ b) := by
  refine SetLike.ext fun t => ?_
  rw [mem_inf, mem_increasingComplex, mem_increasingComplex, mem_increasingComplex,
    Set.subset_inter_iff]
  tauto

theorem increasingComplex_sup {a b : Set R} (ha : a ⊆ s) (hb : b ⊆ s)
    (h : ∀ t ⊆ s, StrictMonoOn φ t → t ⊆ a ∨ t ⊆ b) :
    increasingComplex φ a ⊔ increasingComplex φ b = increasingComplex φ s := by
  refine SetLike.ext fun t => ?_
  rw [mem_sup_iff]
  constructor
  · rintro (⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩)
    exacts [⟨h₁, h₂.trans ha, h₃⟩, ⟨h₁, h₂.trans hb, h₃⟩]
  · rintro ⟨h₁, h₂, h₃⟩
    exact (h _ h₂ h₃).imp (fun h => ⟨h₁, h, h₃⟩) fun h => ⟨h₁, h, h₃⟩

/-- If `r` is comparable to all other elements, then `Y(s, φ)` is a cone. -/
theorem contractibleSpace_increasingComplex {r : R} (hr : r ∈ s)
    (h : ∀ t ∈ s, t = r ∨ t < r ∧ φ t < φ r ∨ r < t ∧ φ r < φ t) :
    ContractibleSpace (Poly (increasingComplex φ s)) := by
  refine contractibleSpace_poly_top_of_isCone (v := r)
    ⟨singleton_mem_increasingComplex.2 hr, fun t ht => ⟨Finset.insert_nonempty _ _, ?_, ?_⟩⟩
  · rw [Finset.coe_insert]
    exact Set.insert_subset hr ht.2.1
  · rw [Finset.coe_insert]
    rintro x (rfl | hx) y (rfl | hy) hxy
    · exact (lt_irrefl _ hxy).elim
    · rcases h y (ht.2.1 hy) with rfl | h | h
      exacts [(lt_irrefl _ hxy).elim, (lt_asymm hxy h.1).elim, h.2]
    · rcases h x (ht.2.1 hx) with rfl | h | h
      exacts [(lt_irrefl _ hxy).elim, h.2, (lt_asymm hxy h.1).elim]
    · exact ht.2.2 hx hy hxy

/-! ### Alternating sequences -/

/-- There is a `k`-alternating sequence in `s`: elements `r 0 < r 1 < ⋯ < r (2 k - 1)` of `s` with
`φ (r (2 i + 1)) < φ (r (2 i))` for `i < k` and `φ (r (2 i)) < φ (r (2 i + 3))` for `i + 1 < k`. The
values `r i` for `i ≥ 2 k` play no role. Definition 3.3 of arXiv:1908.03394, where the indices start
with `1`. -/
def HasAlternatingSequence (φ : R → S) (s : Set R) (k : ℕ) : Prop :=
  ∃ r : ℕ → R, StrictMonoOn r (Set.Iio (2 * k)) ∧ (∀ i < 2 * k, r i ∈ s) ∧
    (∀ i < k, φ (r (2 * i + 1)) < φ (r (2 * i))) ∧
      ∀ i, i + 1 < k → φ (r (2 * i)) < φ (r (2 * i + 3))

/-- The number `α(s, φ)`: the largest `k` such that `s` contains a `k`-alternating sequence. -/
def alternationNumber (φ : R → S) (s : Set R) : ℕ := sSup {k | HasAlternatingSequence φ s k}

theorem HasAlternatingSequence.mono {s' : Set R} {k : ℕ} (h : HasAlternatingSequence φ s k)
    (hs : s ⊆ s') : HasAlternatingSequence φ s' k := by
  obtain ⟨r, h₁, h₂, h₃⟩ := h
  exact ⟨r, h₁, fun i hi => hs (h₂ i hi), h₃⟩

theorem HasAlternatingSequence.two_mul_le {s : Finset R} {k : ℕ}
    (h : HasAlternatingSequence φ s k) : 2 * k ≤ s.card := by
  obtain ⟨r, h₁, h₂, -⟩ := h
  rw [← Finset.card_range (2 * k)]
  refine Finset.card_le_card_of_injOn r (fun i hi => h₂ i (Finset.mem_range.1 hi)) ?_
  rw [Finset.coe_range]
  exact h₁.injOn

theorem HasAlternatingSequence.le_alternationNumber {s : Finset R} {k : ℕ}
    (h : HasAlternatingSequence φ s k) : k ≤ alternationNumber φ s :=
  le_csSup ⟨s.card, fun k h => by have := HasAlternatingSequence.two_mul_le h; omega⟩ h

theorem hasAlternatingSequence_one {a b : R} (ha : a ∈ s) (hb : b ∈ s) (hab : a < b)
    (hφ : φ b < φ a) : HasAlternatingSequence φ s 1 := by
  refine ⟨fun i => if i = 0 then a else b, fun i hi j hj hij => ?_, fun i _ => ?_, fun i hi => ?_,
    fun i hi => by omega⟩
  · rw [Set.mem_Iio] at hi hj
    obtain rfl : i = 0 := by omega
    obtain rfl : j = 1 := by omega
    exact hab
  · change (if i = 0 then a else b) ∈ s
    split_ifs
    exacts [ha, hb]
  · obtain rfl : i = 0 := by omega
    exact hφ

/-- Two elements before an alternating sequence. -/
theorem HasAlternatingSequence.cons {s' : Set R} {k : ℕ} (h : HasAlternatingSequence φ s' k)
    {a b : R} (ha : a ∈ s) (hb : b ∈ s) (hs : s' ⊆ s) (hab : a < b) (hφ : φ b < φ a)
    (hs' : ∀ t ∈ s', b < t ∧ φ a < φ t) : HasAlternatingSequence φ s (k + 1) := by
  obtain ⟨r, h₁, h₂, h₃, h₄⟩ := h
  let q : ℕ → R
    | 0 => a
    | 1 => b
    | i + 2 => r i
  refine ⟨q, ?_, ?_, ?_, ?_⟩
  · rintro (_ | _ | i) hi (_ | _ | j) hj hij <;> rw [Set.mem_Iio] at hi hj
    · omega
    · exact hab
    · exact hab.trans (hs' _ (h₂ j (by omega))).1
    · omega
    · omega
    · exact (hs' _ (h₂ j (by omega))).1
    · omega
    · omega
    · exact h₁ (Set.mem_Iio.2 (by omega)) (Set.mem_Iio.2 (by omega)) (by omega)
  · rintro (_ | _ | i) hi
    exacts [ha, hb, hs (h₂ i (by omega))]
  · rintro (_ | i) hi
    exacts [hφ, h₃ i (by omega)]
  · rintro (_ | i) hi
    exacts [(hs' _ (h₂ 1 (by omega))).2, h₄ i (by omega)]

/-! ### The homotopy type of the suspension -/

/-- The suspension of the void complex consists of two points. -/
theorem isFacetWedge_suspension_bot {α : Type*} : IsFacetWedge
    (suspension (⊥ : PreAbstractSimplicialComplex α)) fun _ : Unit => 0 := by
  classical
  refine ⟨point (Sum.inr false), fun _ => {Sum.inr true}, contractibleSpace_point _,
    fun _ _ _ => rfl, fun _ h => ?_, fun s => ?_, fun _ => Finset.card_singleton _⟩
  · simpa using mem_point.1 h
  · have hright (b : Bool) : s = {Sum.inr b} ↔ s.toLeft = ∅ ∧ s.toRight = {b} := by
      constructor
      · rintro rfl
        constructor <;> ext <;> simp
      · rintro ⟨h₁, h₂⟩
        rw [← Finset.toLeft_disjSum_toRight (u := s), h₁, h₂]
        ext (x | x) <;> simp
    rw [mem_point, exists_const, hright, hright, suspension,
      PreAbstractSimplicialComplex.mem_join_iff, mem_sphereZero]
    constructor
    · rintro ⟨hne, h₁, h₂⟩
      have h₁ : s.toLeft = ∅ := h₁.resolve_right id
      have h₂ := h₂.resolve_left fun h₂ => hne.ne_empty (by
        rw [← Finset.toLeft_disjSum_toRight (u := s), h₁, h₂]
        rfl)
      exact h₂.imp (fun h => ⟨h₁, h⟩) fun h => ⟨h₁, h⟩
    · intro h
      have h' : s.toLeft = ∅ ∧ (s.toRight = {false} ∨ s.toRight = {true}) := by tauto
      refine ⟨Finset.nonempty_iff_ne_empty.2 ?_, Or.inl h'.1, Or.inr h'.2⟩
      rintro rfl
      rcases h'.2 with h | h <;> exact Finset.singleton_ne_empty _ h.symm

/-- **The suspension of `Y(s, φ)` is a wedge of spheres.** Let `φ` be injective on the finite set
`s`. The suspension of `Y(s, φ)` is homotopy equivalent to a complex that is contractible after the
removal of facets of the dimensions `d j`. If `s` is not empty, then all `d j` are at least `1`, and
`s` contains a `d j`-alternating sequence for every `j` with `d j ≠ 0`. Theorem 3.4 (a) and (c) of
arXiv:1908.03394 after one suspension.

The proof is by induction on the number of elements of `s`. Let `r₁` and `r₂` be the elements with
the smallest values of `φ`. If `r₁ < r₂`, then `r₂` can be removed. If `r₂ < r₁`, then `Y(s, φ)` is
the union of `Y(s ∖ {r₁}, φ)` and the suspension of `Y(s'', φ)` with the two vertices `r₁` and `r₂`,
where `s''` consists of the elements larger than `r₁`, and the intersection is a cone. -/
theorem exists_isFacetWedge_suspension_increasingComplex (φ : R → S) (s : Finset R)
    (hφ : Set.InjOn φ s) :
    ∃ (J : Type) (_ : Finite J) (d : J → ℕ) (β : Type u) (K : PreAbstractSimplicialComplex β),
      IsFacetWedge K d ∧ Nonempty (Poly (suspension (increasingComplex φ s)) ≃ₕ Poly K) ∧
        (s.Nonempty → ∀ j, 1 ≤ d j) ∧ ∀ j, d j = 0 ∨ HasAlternatingSequence φ s (d j) := by
  classical
  induction hn : s.card using Nat.strong_induction_on generalizing s with
  | _ n ih =>
  rcases s.eq_empty_or_nonempty with rfl | hs
  · refine ⟨Unit, inferInstance, fun _ => 0, _, _, isFacetWedge_suspension_bot (α := R), ?_,
      fun h => (Finset.not_nonempty_empty h).elim, fun _ => Or.inl rfl⟩
    rw [Finset.coe_empty, increasingComplex_empty]
    exact ⟨.refl _⟩
  obtain ⟨r₁, hr₁, hmin₁⟩ := s.exists_min_image φ hs
  rcases (s.erase r₁).eq_empty_or_nonempty with h₀ | hs'
  · have : ContractibleSpace (Poly (increasingComplex φ s)) :=
      contractibleSpace_increasingComplex (Finset.mem_coe.2 hr₁) fun t ht => Or.inl (by
        by_contra h
        exact Finset.notMem_empty t (h₀ ▸ Finset.mem_erase.2 ⟨h, ht⟩))
    have := contractibleSpace_suspension (increasingComplex φ (s : Set R))
    exact ⟨Empty, inferInstance, isEmptyElim, _, _, isFacetWedge_of_contractibleSpace _,
      ⟨.refl _⟩, fun _ => isEmptyElim, isEmptyElim⟩
  obtain ⟨r₂, hr₂, hmin₂⟩ := (s.erase r₁).exists_min_image φ hs'
  obtain ⟨hne, hr₂s⟩ := Finset.mem_erase.1 hr₂
  have hlt₁ {t : R} (ht : t ∈ s) (h : t ≠ r₁) : φ r₁ < φ t :=
    (hmin₁ t ht).lt_of_ne fun h' => h (hφ hr₁ ht h').symm
  have hlt₂ {t : R} (ht : t ∈ s) (h₁ : t ≠ r₁) (h₂ : t ≠ r₂) : φ r₂ < φ t :=
    (hmin₂ t (Finset.mem_erase.2 ⟨h₁, ht⟩)).lt_of_ne fun h' => h₂ (hφ hr₂s ht h').symm
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · -- the second case: `r₂ < r₁`
    let T : Set R := {t | t ∈ s ∧ r₁ < t}
    let s'' : Finset R := s.filter fun t => r₁ < t
    have hs'' : (s'' : Set R) = T := by
      ext t
      exact Finset.mem_filter
    have hTs : T ⊆ s := fun t ht => ht.1
    have hr₁T : r₁ ∉ T := fun h => lt_irrefl _ h.2
    have hr₂T : r₂ ∉ T := fun h => lt_asymm hlt h.2
    have hφT {t : R} (ht : t ∈ T) : φ r₁ < φ t ∧ φ r₂ < φ t :=
      ⟨hlt₁ ht.1 ht.2.ne', hlt₂ ht.1 ht.2.ne' (hlt.trans ht.2).ne'⟩
    have hφ₁₂ : φ r₁ < φ r₂ := hlt₁ hr₂s hne
    let A := increasingComplex φ (s.erase r₁ : Finset R)
    let B := increasingComplex φ (insert r₁ (insert r₂ T))
    have hAB : A ⊔ B = increasingComplex φ s := by
      refine increasingComplex_sup (Finset.coe_subset.2 (Finset.erase_subset _ _)) ?_
        fun t ht hmon => ?_
      · exact Set.insert_subset hr₁ (Set.insert_subset hr₂s hTs)
      · by_cases h : r₁ ∈ t
        · refine Or.inr fun x hx => ?_
          rcases lt_trichotomy x r₁ with h' | rfl | h'
          · exact (lt_asymm (hmon hx h h') (hlt₁ (ht hx) h'.ne)).elim
          · exact Or.inl rfl
          · exact Or.inr (Or.inr ⟨ht hx, h'⟩)
        · exact Or.inl fun x hx => Finset.mem_coe.2 (Finset.mem_erase.2
            ⟨fun h' => h (h' ▸ hx), ht hx⟩)
    have : ContractibleSpace (Poly (A ⊓ B)) := by
      rw [increasingComplex_inf]
      refine contractibleSpace_increasingComplex (r := r₂) ⟨hr₂, Or.inr (Or.inl rfl)⟩ ?_
      rintro t ⟨ht, rfl | rfl | h⟩
      · exact ((Finset.mem_erase.1 ht).1 rfl).elim
      · exact Or.inl rfl
      · exact Or.inr (Or.inr ⟨hlt.trans h.2, (hφT h).2⟩)
    -- the complex `B` is the suspension of `Y(s'', φ)`
    have : ContractibleSpace (Poly (increasingComplex φ (insert r₁ T))) := by
      refine contractibleSpace_increasingComplex (Set.mem_insert _ _) ?_
      rintro t (rfl | h)
      exacts [Or.inl rfl, Or.inr (Or.inr ⟨h.2, (hφT h).1⟩)]
    have : ContractibleSpace (Poly (increasingComplex φ (insert r₂ T))) := by
      refine contractibleSpace_increasingComplex (Set.mem_insert _ _) ?_
      rintro t (rfl | h)
      exacts [Or.inl rfl, Or.inr (Or.inr ⟨hlt.trans h.2, (hφT h).2⟩)]
    have hB : increasingComplex φ (insert r₁ T) ⊔ increasingComplex φ (insert r₂ T) = B := by
      refine increasingComplex_sup (Set.insert_subset_insert (Set.subset_insert _ _))
        (Set.subset_insert _ _) fun t ht hmon => ?_
      by_cases h : r₁ ∈ t
      · refine Or.inl fun x hx => ?_
        rcases ht hx with rfl | rfl | h'
        exacts [Or.inl rfl, (lt_asymm (hmon hx h hlt) hφ₁₂).elim, Or.inr h']
      · exact Or.inr fun x hx => (ht hx).resolve_left fun h' => h (h' ▸ hx)
    have hB' : increasingComplex φ (insert r₁ T) ⊓ increasingComplex φ (insert r₂ T) =
        increasingComplex φ (s'' : Set R) := by
      rw [increasingComplex_inf, hs'']
      congr 1
      refine Set.Subset.antisymm ?_ (Set.subset_inter (Set.subset_insert _ _)
        (Set.subset_insert _ _))
      rintro t ⟨rfl | h, h' | h'⟩
      exacts [(hne h'.symm).elim, h', h, h]
    obtain ⟨eB⟩ := nonempty_homotopyEquiv_suspension_inf hB
    rw [hB'] at eB
    -- the induction hypothesis
    have hcard : (s.erase r₁).card < n := hn ▸ Finset.card_erase_lt_of_mem hr₁
    have hcard' : s''.card < n := hn ▸ Finset.card_lt_card
      ⟨Finset.filter_subset _ _, fun h => hr₁T (hs'' ▸ Finset.mem_coe.2 (h hr₁))⟩
    obtain ⟨J, _, d, β, K, hK, ⟨e⟩, hd, hd'⟩ := ih _ hcard (s.erase r₁)
      (hφ.mono (Finset.coe_subset.2 (Finset.erase_subset _ _))) rfl
    obtain ⟨J', _, d₂, β', K₂, hK₂, ⟨e₂⟩, -, hd₂⟩ := ih _ hcard' s''
      (hφ.mono (hs''.trans_subset hTs)) rfl
    obtain ⟨eB'⟩ := nonempty_homotopyEquiv_suspension_of_homotopyEquiv (eB.trans e₂)
    have : PathConnectedSpace (Poly (suspension A)) :=
      pathConnectedSpace_suspension (singleton_mem_increasingComplex.2 (Finset.mem_coe.2 hr₂))
    have : PathConnectedSpace (Poly (suspension B)) :=
      pathConnectedSpace_suspension (singleton_mem_increasingComplex.2 (Set.mem_insert _ _))
    have : ContractibleSpace (Poly (suspension A ⊓ suspension B)) := by
      rw [suspension, suspension, ← Nerve.join_inf]
      exact contractibleSpace_suspension (A ⊓ B)
    obtain ⟨γ, N, hN, ⟨E⟩⟩ := exists_isFacetWedge_sup hK hK₂.suspension e eB'
    refine ⟨J ⊕ J', inferInstance, _, γ, N, hN, ⟨?_⟩, ?_, ?_⟩
    · rw [← hAB, suspension, Nerve.join_sup]
      exact E
    · rintro - (j | j)
      exacts [hd ⟨r₂, hr₂⟩ j, Nat.le_add_left 1 _]
    · rintro (j | j)
      · exact (hd' j).imp_right fun h => h.mono (Finset.coe_subset.2 (Finset.erase_subset _ _))
      · refine Or.inr ?_
        change HasAlternatingSequence φ s (d₂ j + 1)
        rcases hd₂ j with h | h
        · rw [h]
          exact hasAlternatingSequence_one hr₂s hr₁ hlt hφ₁₂
        · exact h.cons hr₂s hr₁ (hs''.trans_subset hTs) hlt hφ₁₂ fun t ht =>
            ⟨(hs''.subset ht).2, (hφT (hs''.subset ht)).2⟩
  · -- the first case: `r₁ < r₂`
    let T : Set R := {t | t ∈ s ∧ (t = r₂ ∨ t < r₂ ∧ φ t < φ r₂ ∨ r₂ < t ∧ φ r₂ < φ t)}
    let A := increasingComplex φ (s.erase r₂ : Finset R)
    have hAB : A ⊔ increasingComplex φ T = increasingComplex φ s := by
      refine increasingComplex_sup (Finset.coe_subset.2 (Finset.erase_subset _ _))
        (fun t ht => ht.1) fun t ht hmon => ?_
      by_cases h : r₂ ∈ t
      · refine Or.inr fun x hx => ⟨ht hx, ?_⟩
        rcases lt_trichotomy x r₂ with h' | h' | h'
        exacts [Or.inr (Or.inl ⟨h', hmon hx h h'⟩), Or.inl h', Or.inr (Or.inr ⟨h', hmon h hx h'⟩)]
      · exact Or.inl fun x hx => Finset.mem_coe.2 (Finset.mem_erase.2
          ⟨fun h' => h (h' ▸ hx), ht hx⟩)
    have : ContractibleSpace (Poly (increasingComplex φ T)) :=
      contractibleSpace_increasingComplex ⟨hr₂s, Or.inl rfl⟩ fun t ht => ht.2
    have hr₁' : r₁ ∈ s.erase r₂ := Finset.mem_erase.2 ⟨hlt.ne, hr₁⟩
    have : ContractibleSpace (Poly (A ⊓ increasingComplex φ T)) := by
      rw [increasingComplex_inf]
      refine contractibleSpace_increasingComplex (r := r₁)
        ⟨hr₁', hr₁, Or.inr (Or.inl ⟨hlt, hlt₁ hr₂s hne⟩)⟩ ?_
      rintro t ⟨ht, hts, h⟩
      by_cases ht₁ : t = r₁
      · exact Or.inl ht₁
      · have ht₂ : t ≠ r₂ := (Finset.mem_erase.1 ht).1
        rcases h with h | h | h
        · exact (ht₂ h).elim
        · exact (lt_asymm h.2 (hlt₂ hts ht₁ ht₂)).elim
        · exact Or.inr (Or.inr ⟨hlt.trans h.1, hlt₁ hts ht₁⟩)
    obtain ⟨e, -⟩ := exists_homotopyEquiv_inclusion_sup A (increasingComplex φ T)
    rw [hAB] at e
    obtain ⟨e'⟩ := nonempty_homotopyEquiv_suspension_of_homotopyEquiv e
    obtain ⟨J, _, d, β, K, hK, ⟨f⟩, hd, hd'⟩ := ih _
      (hn ▸ Finset.card_erase_lt_of_mem hr₂s) (s.erase r₂)
      (hφ.mono (Finset.coe_subset.2 (Finset.erase_subset _ _))) rfl
    exact ⟨J, inferInstance, d, β, K, hK, ⟨e'.symm.trans f⟩, fun _ => hd ⟨r₁, hr₁'⟩,
      fun j => (hd' j).imp_right fun h =>
        h.mono (Finset.coe_subset.2 (Finset.erase_subset _ _))⟩

/-! ### Homology -/

/-- **Alternating sequences and homology.** Let `φ` be injective on the finite set `s`, and suppose
that the reduced homology `H̃_k(Y(s, φ); A)` is not zero for some commutative ring `A`. Then
`k + 1 ≤ α(s, φ)`. For `A = ℤ` this is the inequality `α(s, φ) ≥ hd(Y(s, φ)) + 1` for the
homological dimension. Theorem 3.4 (c) of arXiv:1908.03394. -/
theorem succ_le_alternationNumber {R A : Type} {S : Type v} [LinearOrder R] [LinearOrder S]
    [CommRing A] {φ : R → S} {s : Finset R} (hφ : Set.InjOn φ s) {k : ℕ}
    (hk : Nontrivial (simplicialRedHom A (increasingComplex φ s) k)) :
    k + 1 ≤ alternationNumber φ s := by
  obtain ⟨J, _, d, β, K, hK, ⟨e⟩, -, hd⟩ :=
    exists_isFacetWedge_suspension_increasingComplex φ s hφ
  rcases s.eq_empty_or_nonempty with rfl | ⟨r, hr⟩
  · -- the void complex has no homology in degrees `≥ 0`
    obtain ⟨f⟩ := nonempty_simplicialRedHom_equiv (R := A)
      (increasingComplex φ ((∅ : Finset R) : Set R)) k
    have hsub : Subsingleton (SetChain.RedHom A
        (augFaces (increasingComplex φ ((∅ : Finset R) : Set R))) k) := by
      refine subsingleton_of_forall_eq 0 fun x => ?_
      obtain ⟨z, rfl⟩ := SetChain.homClass_surjective k x
      have hz : z = 0 := Subtype.ext (Finsupp.ext fun t => by
        by_contra ht
        obtain ⟨h₁, h₂⟩ := z.2.1 (Finsupp.mem_support_iff.2 ht)
        rcases h₁ with rfl | h₁
        · exact absurd h₂ (by simp)
        · rw [Finset.coe_empty, increasingComplex_empty] at h₁
          exact h₁)
      rw [hz, map_zero]
    exact (not_subsingleton_iff_nontrivial.2 hk f.injective.subsingleton).elim
  have hne : increasingComplex φ (s : Set R) ≠ ⊥ := fun h => by
    have h' := singleton_mem_increasingComplex (φ := φ).2 (Finset.mem_coe.2 hr)
    rw [h] at h'
    exact h'
  obtain ⟨j, hj⟩ : ∃ j, d j = k + 1 := by
    by_contra h
    push Not at h
    obtain ⟨e₁⟩ := PosetProducts.nonempty_simplicialRedHom_suspension_equiv (R := A) hne k
    obtain ⟨e₂⟩ := hK.nonempty_homotopyEquiv
    let o := Classical.choice (exists_linearOrder (R ⊕ Bool))
    obtain ⟨e₃⟩ := GraphComplexes.nonempty_redHom_equiv_singularHomology A
      (suspension (increasingComplex φ (s : Set R))) k
    let i := (e.trans e₂).reducedSingularHomologyIso (ModuleCat.of A A) (k + 1)
    have hz := (TopCat.isZero_reducedSingularHomology_sphereWedge_of_forall_ne (K := A) h).of_iso i
    rw [TauCeti.reducedSingularHomologyFunctor_succ] at hz
    have hs := ModuleCat.isZero_iff_subsingleton.1 hz
    have := (e₁.symm.trans e₃).injective.subsingleton
    exact not_subsingleton _ this
  exact hj ▸ ((hd j).resolve_left (by omega)).le_alternationNumber

end TopComb.InjectiveWords
