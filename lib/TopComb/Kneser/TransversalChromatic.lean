module

public import TopComb.Kneser.AFL
public import TopComb.Kneser.HypergraphChromatic
public import TopComb.Kneser.TransversalPrime
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.Data.Nat.Factorization.Induction
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Chromatic numbers of Kneser hypergraphs with classes and with multiplicities

* `transversalKneserHypergraph r k col`: the hypergraph `KG^r(n, k, P)`. Its vertices are the
  `k`-subsets of `[n]` with at most one element in each class of the partition `P`, which is given
  by a map `col`. Its hyperedges are the sets of `r` pairwise disjoint vertices.
* `multiplicityKneserHypergraph r k s`: the hypergraph `KG^r_S(n, k)`. Its vertices are the
  `k`-subsets of `[n]`, and its hyperedges are given by the `r`-tuples of vertices, with repetitions
  allowed, in which every element `i` lies in at most `s i` sets. If at least `k` of the numbers
  `s i` are equal to `r`, then a hyperedge consists of only one vertex and the chromatic number is
  `⊤` (`hypergraphChromaticNumber_multiplicityKneserHypergraph_eq_top`).

The main results are those of S. Azarpendar and A. Jafari:

* `hypergraphChromaticNumber_transversalKneserHypergraph`: for classes of at most `r` elements,
  `n ≥ rk` and `r ≥ 2`, the chromatic number of `KG^r(n, k, P)` is `⌈(n - r(k - 1)) / (r - 1)⌉`;
* `le_hypergraphChromaticNumber_multiplicityKneserHypergraph`: for `s i ≤ r` and `∑ s i ≥ rk`, the
  chromatic number of `KG^r_S(n, k)` is at least `⌈(∑ s i - r(k - 1)) / (r - 1)⌉`;
* `hypergraphChromaticNumber_multiplicityKneserHypergraph_const`: equality holds if all `s i` are
  equal to a divisor `s` of `r - 1`;
* `hypergraphChromaticNumber_multiplicityKneserHypergraph_le`: the upper bound by the coloring of
  Erdős;
* `hypergraphChromaticNumber_multiplicityKneserHypergraph_one_or_pred`: an example in which the
  numbers `s i` have two values.

The lower bound for a prime number `r` is `TransversalKneser.le_of_familyColorable_prime`. The bound
for `r₁` and `r₂` gives the bound for `r₁ r₂`: divide each class into at most `r₂` pieces of at most
`r₁` elements. Every sufficiently large set that is transversal to the pieces contains `r₂` pairwise
disjoint transversal `k`-sets of the same color, by the bound for `r₂`, and takes this color. Then
apply the bound for `r₁` to the large sets.

## References

* S. Azarpendar, A. Jafari, *On some topological and combinatorial lower bounds on chromatic number
  of Kneser type hypergraphs*, arXiv:2002.01748.
* J. Aslam, S. Chen, E. Coldren, F. Frick, L. Setiabrata, *On the generalized Erdős–Kneser
  conjecture: proofs and reductions*, arXiv:1712.03456.
-/

@[expose] public section

noncomputable section

open Finset

namespace TopComb

namespace TransversalKneser

/-! ### The product step -/

/-- The lower bound for `r` sets: a proper coloring of the transversal `k`-sets with `t` colors, for
classes of at most `r` elements, exists only if the ground set has at most
`r (k - 1) + t (r - 1)` elements. -/
def HasBound (r : ℕ) : Prop :=
  ∀ (n k t : ℕ) (col : Fin n → ℕ), 1 ≤ k → 1 ≤ t →
    (∀ a, (univ.filter fun v => col v = a).card ≤ r) →
    FamilyColorable r t {σ | σ ∈ kSets n k ∧ IsTransversal col σ} →
    n ≤ r * (k - 1) + t * (r - 1)

/-- A set of at most `m` elements of `[n]` has an injective numbering by numbers below `m`. -/
theorem exists_injOn_lt {n m : ℕ} (s : Finset (Fin n)) (hs : s.card ≤ m) :
    ∃ g : Fin n → ℕ, Set.InjOn g (s : Set (Fin n)) ∧ ∀ v ∈ s, g v < m := by
  have hlt : ∀ u ∈ s, ∀ v, u < v →
      (s.filter (· < u)).card < (s.filter (· < v)).card := fun u hu v huv =>
    card_lt_card ⟨fun w hw => mem_filter.mpr ⟨(mem_filter.mp hw).1, (mem_filter.mp hw).2.trans huv⟩,
      fun h => lt_irrefl u (mem_filter.mp (h (mem_filter.mpr ⟨hu, huv⟩))).2⟩
  refine ⟨fun v => (s.filter (· < v)).card, fun u hu v hv huv => ?_, fun v hv => ?_⟩
  · rcases lt_trichotomy u v with h | h | h
    · exact absurd huv (hlt u hu v h).ne
    · exact h
    · exact absurd huv (hlt v hv u h).ne'
  · exact (card_lt_card ⟨filter_subset (· < v) s, fun h =>
      lt_irrefl v (mem_filter.mp (h hv)).2⟩).trans_le hs

/-- A partition into classes of at most `r₁ r₂` elements has a refinement into pieces of at most
`r₁` elements such that a set transversal to the pieces has at most `r₂` elements in each class. -/
theorem exists_refinement {n r₁ r₂ : ℕ} (h₂ : 0 < r₂) (col : Fin n → ℕ)
    (hcol : ∀ a, (univ.filter fun v => col v = a).card ≤ r₁ * r₂) :
    ∃ col' : Fin n → ℕ, (∀ a, (univ.filter fun v => col' v = a).card ≤ r₁) ∧
      ∀ A : Finset (Fin n), IsTransversal col' A →
        ∀ a, (A.filter fun v => col v = a).card ≤ r₂ := by
  choose g hg hgm using fun a => exists_injOn_lt _ (hcol a)
  have hinj : ∀ u v, col u = col v → g (col u) u = g (col v) v → u = v := fun u v h h' =>
    hg (col u) (by simp) (by simp [h]) (h' ▸ by rw [h])
  have hlt : ∀ v, g (col v) v < r₁ * r₂ := fun v => hgm _ v (by simp)
  refine ⟨fun v => Nat.pair (col v) (g (col v) v % r₂), fun a => ?_, fun A hA a => ?_⟩
  · calc _ ≤ (range r₁).card := card_le_card_of_injOn (fun v => g (col v) v / r₂) (fun v _ => ?_) ?_
      _ = r₁ := card_range _
    · exact mem_coe.mpr (mem_range.mpr ((Nat.div_lt_iff_lt_mul h₂).mpr (hlt v)))
    · intro u hu v hv huv
      have h := Nat.pair_eq_pair.mp
        ((mem_filter.mp (mem_coe.mp hu)).2.trans (mem_filter.mp (mem_coe.mp hv)).2.symm)
      refine hinj u v h.1 ?_
      rw [← Nat.div_add_mod (g (col u) u) r₂, ← Nat.div_add_mod (g (col v) v) r₂, h.2]
      exact congrArg (fun x => r₂ * x + _) huv
  · calc _ ≤ (range r₂).card := card_le_card_of_injOn (fun v => g (col v) v % r₂) (fun v _ => ?_) ?_
      _ = r₂ := card_range _
    · exact mem_coe.mpr (mem_range.mpr (Nat.mod_lt _ h₂))
    · intro u hu v hv huv
      obtain ⟨huA, hu⟩ := mem_filter.mp (mem_coe.mp hu)
      obtain ⟨hvA, hv⟩ := mem_filter.mp (mem_coe.mp hv)
      exact hA huA hvA (Nat.pair_eq_pair.mpr ⟨hu.trans hv.symm, huv⟩)

/-- The bound for `r₂` sets inside a set `A` with at most `r₂` elements in each class: if `A` has
more than `r₂ (k - 1) + t (r₂ - 1)` elements, it contains `r₂` pairwise disjoint transversal
`k`-sets of the same color. -/
theorem HasBound.exists_monochromatic {r₂ : ℕ} (h₂ : HasBound r₂) {n k t : ℕ} (hk : 1 ≤ k)
    (ht : 1 ≤ t) (col : Fin n → ℕ) (c : Finset (Fin n) → ℕ)
    (hc : ∀ σ ∈ {σ | σ ∈ kSets n k ∧ IsTransversal col σ}, c σ < t) {A : Finset (Fin n)}
    (hA : ∀ a, (A.filter fun v => col v = a).card ≤ r₂)
    (hcard : r₂ * (k - 1) + t * (r₂ - 1) < A.card) :
    ∃ τ : Fin r₂ → Finset (Fin n), (∀ j, τ j ∈ {σ | σ ∈ kSets n k ∧ IsTransversal col σ}) ∧
      (∀ j, τ j ⊆ A) ∧ (∀ i j, i ≠ j → Disjoint (τ i) (τ j)) ∧ ∀ i j, c (τ i) = c (τ j) := by
  let e := A.orderEmbOfFin rfl
  have hmem : ∀ σ' ∈ {σ' | σ' ∈ kSets A.card k ∧ IsTransversal (fun v => col (e v)) σ'},
      σ'.map e.toEmbedding ∈ {σ | σ ∈ kSets n k ∧ IsTransversal col σ} := by
    refine fun σ' hσ' => ⟨(card_map _).trans hσ'.1, fun x hx y hy hxy => ?_⟩
    obtain ⟨a, ha, rfl⟩ := mem_map.mp (mem_coe.mp hx)
    obtain ⟨b, hb, rfl⟩ := mem_map.mp (mem_coe.mp hy)
    exact congrArg e (hσ'.2 ha hb hxy)
  by_contra! hcon
  refine absurd (h₂ A.card k t (fun v => col (e v)) hk ht (fun a => ?_)
    ⟨fun σ' => c (σ'.map e.toEmbedding), fun σ' hσ' => hc _ (hmem σ' hσ'), fun σ hσ hd => ?_⟩)
    (by omega)
  · refine (card_le_card_of_injOn e (fun v hv => ?_) e.injective.injOn).trans (hA a)
    exact mem_coe.mpr (mem_filter.mpr ⟨A.orderEmbOfFin_mem rfl v, by simpa using hv⟩)
  · refine hcon (fun j => (σ j).map e.toEmbedding) (fun j => hmem _ (hσ j)) (fun j x hx => ?_)
      (fun i j hij => (disjoint_map _).mpr (hd i j hij))
    obtain ⟨a, -, rfl⟩ := mem_map.mp hx
    exact A.orderEmbOfFin_mem rfl a

/-- **The product step.** The bounds for `r₁` and `r₂` give the bound for `r₁ r₂`. This is
Lemma 3.2 of arXiv:1712.03456 for classes of at most `r` elements. -/
theorem HasBound.mul {r₁ r₂ : ℕ} (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂) (h₁ : HasBound r₁)
    (h₂ : HasBound r₂) : HasBound (r₁ * r₂) := by
  intro n k t col hk ht hcol ⟨c, hc, hp⟩
  obtain ⟨col', hcol', hA⟩ := exists_refinement hr₂ col hcol
  set K := r₂ * (k - 1) + t * (r₂ - 1) + 1 with hK
  have key : ∀ A ∈ {A | A ∈ kSets n K ∧ IsTransversal col' A},
      ∃ τ : Fin r₂ → Finset (Fin n), (∀ j, τ j ∈ {σ | σ ∈ kSets n k ∧ IsTransversal col σ}) ∧
        (∀ j, τ j ⊆ A) ∧ (∀ i j, i ≠ j → Disjoint (τ i) (τ j)) ∧ ∀ i j, c (τ i) = c (τ j) :=
    fun A hAK => h₂.exists_monochromatic hk ht col c hc (hA A hAK.2) (by
      have : A.card = K := hAK.1
      omega)
  choose! τ hτF hτA hτd hτc using key
  let j₀ : Fin r₂ := ⟨0, hr₂⟩
  have hn : n ≤ r₁ * (K - 1) + t * (r₁ - 1) := by
    refine h₁ n K t col' (by omega) ht hcol' ⟨fun A => c (τ A j₀),
      fun A hA => hc _ (hτF A hA j₀), fun A hA hd => ?_⟩
    by_contra! hcon
    let σ : Fin (r₁ * r₂) → Finset (Fin n) := fun x =>
      τ (A (finProdFinEquiv.symm x).1) (finProdFinEquiv.symm x).2
    obtain ⟨x, y, hxy⟩ := hp σ (fun x => hτF _ (hA _) _) (by
      intro x y hne
      by_cases hi : (finProdFinEquiv.symm x).1 = (finProdFinEquiv.symm y).1
      · have hj : (finProdFinEquiv.symm x).2 ≠ (finProdFinEquiv.symm y).2 := fun hj =>
          hne (finProdFinEquiv.symm.injective (Prod.ext hi hj))
        have := hτd _ (hA (finProdFinEquiv.symm x).1) _ _ hj
        simp only [σ]
        rwa [← hi]
      · exact (hd _ _ hi).mono (hτA _ (hA _) _) (hτA _ (hA _) _))
    exact hxy (((hτc _ (hA _) _ j₀).trans (hcon _ _)).trans (hτc _ (hA _) j₀ _))
  refine hn.trans (le_of_eq ?_)
  obtain ⟨a, rfl⟩ : ∃ a, r₁ = a + 1 := ⟨r₁ - 1, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, r₂ = b + 1 := ⟨r₂ - 1, by omega⟩
  have e1 : (a + 1) * (b + 1) - 1 = a * b + a + b := by ring_nf; omega
  rw [hK, e1]
  simp only [Nat.add_sub_cancel]
  ring

/-- The bound holds for every `r ≥ 1`. -/
theorem hasBound {r : ℕ} (hr : 1 ≤ r) : HasBound r := by
  induction r using induction_on_primes with
  | zero => omega
  | one =>
    intro n k t col hk ht hcol ⟨c, _, hp⟩
    by_contra! hlt
    obtain ⟨σ, -, hσ⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n))) (n := k)
      (by simp only [card_univ, Fintype.card_fin]; omega)
    obtain ⟨i, j, hij⟩ := hp (fun _ => σ) (fun _ => ⟨hσ, fun u _ v _ huv =>
      card_le_one.mp (hcol (col u)) u (by simp) v (by simp [huv])⟩)
      (fun i j hij => absurd (Subsingleton.elim i j) hij)
    exact hij rfl
  | prime_mul p a hp ih =>
    have ha : 1 ≤ a := Nat.one_le_iff_ne_zero.mpr (by rintro rfl; simp at hr)
    refine HasBound.mul hp.one_le ha ?_ (ih ha)
    intro n k t col hk ht hcol hc
    have : Fact p.Prime := ⟨hp⟩
    rcases n with _ | N
    · exact Nat.zero_le _
    · exact le_of_familyColorable_prime hk ht hcol hc

/-- **The lower bound for transversal Kneser hypergraphs**, for every `r ≥ 1` and classes of at most
`r` elements. This is the lower bound in Theorem 1.1 of arXiv:2002.01748. -/
theorem le_of_familyColorable {r n k t : ℕ} (hr : 1 ≤ r) (hk : 1 ≤ k) (ht : 1 ≤ t) {ι : Type*}
    [DecidableEq ι] {col : Fin n → ι} (hcol : ∀ i, (univ.filter fun v => col v = i).card ≤ r)
    (hc : FamilyColorable r t {σ | σ ∈ kSets n k ∧ IsTransversal col σ}) :
    n ≤ r * (k - 1) + t * (r - 1) := by
  obtain ⟨g, hg⟩ := Set.countable_iff_exists_injOn.mp (Set.finite_range col).countable
  have hiff : ∀ u v, g (col u) = g (col v) ↔ col u = col v := fun u v =>
    ⟨fun h => hg ⟨u, rfl⟩ ⟨v, rfl⟩ h, fun h => congrArg g h⟩
  refine hasBound hr n k t (g ∘ col) hk ht (fun a => ?_) ?_
  · by_cases h : ∃ v, g (col v) = a
    · obtain ⟨v, rfl⟩ := h
      simpa only [Function.comp_apply, hiff] using hcol (col v)
    · push Not at h
      simp [Function.comp_apply, h]
  · refine hc.mono fun σ hσ => ⟨hσ.1, fun u hu v hv huv => hσ.2 hu hv ?_⟩
    exact congrArg g huv

end TransversalKneser

open scoped Hypergraph

/-! ### The Kneser hypergraph of a partition -/

/-- The hypergraph `KG^r(n, k, P)` for the partition `P` of `[n]` into the classes of `col`: the
vertices are the `k`-subsets of `[n]` with at most one element in each class, and the hyperedges are
the sets of `r` pairwise disjoint vertices. -/
def transversalKneserHypergraph {n : ℕ} {ι : Type*} (r k : ℕ) (col : Fin n → ι) :
    Hypergraph (Finset (Fin n)) where
  vertexSet := {σ | σ ∈ kSets n k ∧ IsTransversal col σ}
  edgeSet := {e | e ⊆ {σ | σ ∈ kSets n k ∧ IsTransversal col σ} ∧ e.ncard = r ∧
    e.PairwiseDisjoint id}
  subset_vertexSet_of_mem_edgeSet' _ he := he.1

/-- The proper colorings of `KG^r(n, k, P)` are those of `FamilyColorable`. -/
theorem hypergraphVertexColorable_transversalKneserHypergraph_iff {n r k m : ℕ} {ι : Type*}
    {col : Fin n → ι} (hr : 1 ≤ r) (hk : 1 ≤ k) :
    HypergraphVertexColorable (transversalKneserHypergraph r k col) m ↔
      FamilyColorable r m {σ | σ ∈ kSets n k ∧ IsTransversal col σ} := by
  classical
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨fun σ => if h : σ ∈ V(transversalKneserHypergraph r k col) then c ⟨σ, h⟩ else 0,
      fun σ hσ => ?_, fun σ hσ hd => ?_⟩
    · have hσ' : σ ∈ V(transversalKneserHypergraph r k col) := hσ
      simpa only [hσ', dite_true] using (c ⟨σ, hσ'⟩).2
    · have hinj : Function.Injective σ := fun i j hij => by
        by_contra hne
        have h := hd i j hne
        rw [hij, disjoint_self_iff_empty] at h
        have h2 : (σ j).card = k := (hσ j).1
        rw [h, card_empty] at h2
        omega
      obtain ⟨⟨_, hx⟩, ⟨_, hy⟩, ⟨i, rfl⟩, ⟨j, rfl⟩, hij⟩ := hc (Set.range σ)
        ⟨Set.range_subset_iff.2 hσ, by
          rw [← Set.image_univ, Set.ncard_image_of_injective _ hinj, Set.ncard_univ, Nat.card_fin],
          by
            rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
            exact hd i j fun h => hij (h ▸ rfl)⟩
      refine ⟨i, j, ?_⟩
      simp only [hx, hy, dite_true]
      exact fun h => hij (Fin.ext h)
  · rintro ⟨c, hc, hp⟩
    refine ⟨fun σ => ⟨c σ.1, hc _ σ.2⟩, fun e ⟨heF, her, hed⟩ => ?_⟩
    have hfin : e.Finite := Set.finite_of_ncard_pos (by omega)
    have := hfin.to_subtype
    let φ : Fin r ≃ e := (Finite.equivFinOfCardEq (by rw [Nat.card_coe_set_eq, her])).symm
    obtain ⟨i, j, hij⟩ := hp (fun i => (φ i).1) (fun i => heF (φ i).2) fun i j hne =>
      hed (φ i).2 (φ j).2 fun h => hne (φ.injective (Subtype.ext h))
    exact ⟨⟨_, heF (φ i).2⟩, ⟨_, heF (φ j).2⟩, (φ i).2, (φ j).2, fun h => hij (congrArg Fin.val h)⟩

/-- The number `⌈(n - r (k - 1)) / (r - 1)⌉` is at most `m` if and only if
`n ≤ r (k - 1) + m (r - 1)`. -/
theorem ceil_kneser_le_iff {n r k m : ℕ} (hr : 2 ≤ r) (hk : 1 ≤ k) :
    ⌈((n : ℚ) - r * ((k : ℚ) - 1)) / ((r : ℚ) - 1)⌉₊ ≤ m ↔ n ≤ r * (k - 1) + m * (r - 1) := by
  obtain ⟨a, rfl⟩ : ∃ a, r = a + 2 := ⟨r - 2, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hpos : (0 : ℚ) < ((a + 2 : ℕ) : ℚ) - 1 := by
    push_cast
    linarith [(a.cast_nonneg : (0:ℚ) ≤ a)]
  rw [Nat.ceil_le, div_le_iff₀ hpos, Nat.add_sub_cancel, show a + 2 - 1 = a + 1 by omega,
    ← Nat.cast_le (α := ℚ)]
  push_cast
  constructor <;> intro h <;> linarith

/-- **Theorem 1.1 of arXiv:2002.01748** (S. Azarpendar, A. Jafari). For `r ≥ 2`, `k ≥ 1`, `n ≥ rk`
and a partition `P` of `[n]` into classes of at most `r` elements, the chromatic number of
`KG^r(n, k, P)` is `⌈(n - r(k - 1)) / (r - 1)⌉`. -/
theorem hypergraphChromaticNumber_transversalKneserHypergraph {n r k : ℕ} (hr : 2 ≤ r)
    (hk : 1 ≤ k) (hn : r * k ≤ n) {ι : Type*} [DecidableEq ι] (col : Fin n → ι)
    (hcol : ∀ i, (univ.filter fun v => col v = i).card ≤ r) :
    hypergraphChromaticNumber (transversalKneserHypergraph r k col) =
      (⌈((n : ℚ) - r * ((k : ℚ) - 1)) / ((r : ℚ) - 1)⌉₊ : ℕ) := by
  set m := ⌈((n : ℚ) - r * ((k : ℚ) - 1)) / ((r : ℚ) - 1)⌉₊ with hm
  have hle := (ceil_kneser_le_iff (n := n) (m := m) hr hk).mp le_rfl
  refine le_antisymm (iInf₂_le m ?_) (le_iInf₂ fun t ht => ?_)
  · refine (hypergraphVertexColorable_transversalKneserHypergraph_iff (by omega) hk).2
      (((familyColorable_kSets hr hk hn).mono_colors ?_).mono fun σ hσ => hσ.1)
    rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul (by omega), Nat.succ_mul]
    omega
  · have hc := (hypergraphVertexColorable_transversalKneserHypergraph_iff (by omega) hk).1 ht
    have hrk : r * k = r * (k - 1) + r := by
      rw [← Nat.mul_succ]; congr 1; omega
    rcases Nat.eq_zero_or_pos t with rfl | h0
    · have := TransversalKneser.le_of_familyColorable (by omega) hk le_rfl hcol
        (hc.mono_colors zero_le_one)
      omega
    · exact Nat.cast_le.mpr <| (ceil_kneser_le_iff hr hk).mpr
        (TransversalKneser.le_of_familyColorable (by omega) hk h0 hcol hc)

/-! ### Kneser hypergraphs with multiplicities -/

/-- The hypergraph `KG^r_S(n, k)` for a sequence `S = (s_1, …, s_n)`: the vertices are the
`k`-subsets of `[n]`, and the hyperedges are the sets `{A_1, …, A_r}` for the `r`-tuples of
vertices, with repetitions allowed, in which every `i` lies in at most `s i` of the sets. -/
def multiplicityKneserHypergraph {n : ℕ} (r k : ℕ) (s : Fin n → ℕ) :
    Hypergraph (Finset (Fin n)) where
  vertexSet := kSets n k
  edgeSet := {e | ∃ A : Fin r → Finset (Fin n), (∀ j, A j ∈ kSets n k) ∧
    (∀ i, (univ.filter fun j => i ∈ A j).card ≤ s i) ∧ e = Set.range A}
  subset_vertexSet_of_mem_edgeSet' := by
    rintro _ ⟨A, hA, -, rfl⟩
    exact Set.range_subset_iff.2 hA

namespace TransversalKneser

/-- The partition of `[s_1 + ⋯ + s_n]` into blocks of sizes `s_1, …, s_n`. -/
def blockOf {n : ℕ} (s : Fin n → ℕ) (x : Fin (∑ i, s i)) : Fin n := (finSigmaFinEquiv.symm x).1

theorem card_blockOf {n : ℕ} (s : Fin n → ℕ) (i : Fin n) :
    (univ.filter fun x => blockOf s x = i).card = s i := by
  rw [← Fintype.card_subtype, ← Fintype.card_fin (s i)]
  exact Fintype.card_congr ((finSigmaFinEquiv.symm.subtypeEquiv fun x => Iff.rfl).trans
    (Equiv.sigmaSubtype i))

/-- A proper coloring of `KG^r_S(n, k)` gives a proper coloring of the hypergraph of the partition
into blocks of sizes `s_1, …, s_n`. -/
theorem familyColorable_of_multiplicity {n r k t : ℕ} {s : Fin n → ℕ}
    (h : HypergraphVertexColorable (multiplicityKneserHypergraph r k s) t) :
    FamilyColorable r t {σ | σ ∈ kSets (∑ i, s i) k ∧ IsTransversal (blockOf s) σ} := by
  classical
  obtain ⟨c, hc⟩ := h
  have hmem : ∀ σ ∈ {σ | σ ∈ kSets (∑ i, s i) k ∧ IsTransversal (blockOf s) σ},
      σ.image (blockOf s) ∈ V(multiplicityKneserHypergraph r k s) := fun σ hσ =>
    (card_image_of_injOn hσ.2).trans hσ.1
  refine ⟨fun σ => if h : σ.image (blockOf s) ∈ V(multiplicityKneserHypergraph r k s) then
    c ⟨_, h⟩ else 0, fun σ hσ => ?_, fun σ hσ hd => ?_⟩
  · simpa only [hmem σ hσ, dite_true] using (c ⟨_, hmem σ hσ⟩).2
  have hmult : ∀ i, (univ.filter fun j => i ∈ (σ j).image (blockOf s)).card ≤ s i := by
    intro i
    have hex : ∀ j : univ.filter (fun j => i ∈ (σ j).image (blockOf s)),
        ∃ x ∈ σ j, blockOf s x = i := fun j => by simpa using (mem_filter.mp j.2).2
    choose x hx hxi using hex
    rw [← card_blockOf s i, ← Fintype.card_coe]
    refine card_le_card_of_injOn (s := univ) x (fun j _ => by simp [hxi j]) fun j _ j' _ h => ?_
    by_contra hne
    exact disjoint_left.mp (hd j j' fun h' => hne (Subtype.ext h')) (hx j) (h ▸ hx j')
  obtain ⟨⟨_, hx⟩, ⟨_, hy⟩, ⟨i, rfl⟩, ⟨j, rfl⟩, hij⟩ :=
    hc _ ⟨fun j => (σ j).image (blockOf s), fun j => hmem _ (hσ j), hmult, rfl⟩
  refine ⟨i, j, ?_⟩
  simp only [hx, hy, dite_true]
  exact fun h => hij (Fin.ext h)

/-- The sets of an `r`-tuple with multiplicities at most `s i` have in total at most `∑ s i`
elements in a set `B`. -/
theorem sum_card_filter_le {n r : ℕ} {s : Fin n → ℕ} {A : Fin r → Finset (Fin n)}
    (hA : ∀ i, (univ.filter fun j => i ∈ A j).card ≤ s i) (B : Finset (Fin n)) :
    ∑ j, (B.filter (· ∈ A j)).card ≤ ∑ i ∈ B, s i := by
  calc ∑ j, (B.filter (· ∈ A j)).card = ∑ i ∈ B, (univ.filter fun j => i ∈ A j).card := by
        simp only [card_filter]
        exact sum_comm
    _ ≤ _ := sum_le_sum fun i _ => hA i

end TransversalKneser

open TransversalKneser

/-- **Corollary 1.1 of arXiv:2002.01748** (S. Azarpendar, A. Jafari). For `r ≥ 2`, `k ≥ 1`, numbers
`0 ≤ s_i ≤ r` and `s_1 + ⋯ + s_n ≥ rk`, the chromatic number of `KG^r_S(n, k)` is at least
`⌈(s_1 + ⋯ + s_n - r(k - 1)) / (r - 1)⌉`. -/
theorem le_hypergraphChromaticNumber_multiplicityKneserHypergraph {n r k : ℕ} (hr : 2 ≤ r)
    (hk : 1 ≤ k) (s : Fin n → ℕ) (hs : ∀ i, s i ≤ r) (hn : r * k ≤ ∑ i, s i) :
    ((⌈(((∑ i, s i : ℕ) : ℚ) - r * ((k : ℚ) - 1)) / ((r : ℚ) - 1)⌉₊ : ℕ) : ℕ∞) ≤
      hypergraphChromaticNumber (multiplicityKneserHypergraph r k s) := by
  refine le_iInf₂ fun t ht => ?_
  have hc := familyColorable_of_multiplicity ht
  have hcol : ∀ i, (univ.filter fun x => blockOf s x = i).card ≤ r := fun i =>
    (card_blockOf s i).trans_le (hs i)
  have hrk : r * k = r * (k - 1) + r := by
    rw [← Nat.mul_succ]; congr 1; omega
  rcases Nat.eq_zero_or_pos t with rfl | h0
  · have := le_of_familyColorable (by omega) hk le_rfl hcol (hc.mono_colors zero_le_one)
    omega
  · exact Nat.cast_le.mpr <| (ceil_kneser_le_iff hr hk).mpr
      (le_of_familyColorable (by omega) hk h0 hcol hc)

/-- If at least `k` of the numbers `s_i` are at least `r`, then some hyperedge of `KG^r_S(n, k)`
consists of one vertex only, and the chromatic number is `⊤`. -/
theorem hypergraphChromaticNumber_multiplicityKneserHypergraph_eq_top {n r k : ℕ}
    (s : Fin n → ℕ) (hs : k ≤ (univ.filter fun i => r ≤ s i).card) :
    hypergraphChromaticNumber (multiplicityKneserHypergraph r k s) = ⊤ := by
  obtain ⟨A, hA, hcard⟩ := exists_subset_card_eq hs
  refine eq_top_iff.mpr (le_iInf₂ fun t ⟨c, hc⟩ => ?_)
  have hmult : ∀ i, (univ.filter fun _ : Fin r => i ∈ A).card ≤ s i := fun i => by
    by_cases h : i ∈ A
    · simpa [h] using (mem_filter.mp (hA h)).2
    · simp [h]
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩, ⟨i, hi⟩, ⟨j, hj⟩, hij⟩ := hc _ ⟨fun _ : Fin r => A, fun _ => hcard,
    hmult, rfl⟩
  exact absurd (congrArg c (Subtype.ext (hi.symm.trans hj))) hij

/-- **The coloring of Erdős** (Section 1 of arXiv:2002.01748). Let `[n]` be divided into `m + 1`
parts, let the sum of the `s_i` over the part `0` be less than `rk`, and let the sum over each other
part be less than `r`. Then the chromatic number of `KG^r_S(n, k)` is at most `m + 1`. A `k`-set in
the part `0` has the color `0`, and every other `k`-set has the color of a part `j ≠ 0` which it
meets. -/
theorem hypergraphChromaticNumber_multiplicityKneserHypergraph_le {n r k m : ℕ} (s : Fin n → ℕ)
    (β : Fin n → Fin (m + 1)) (h₀ : ∑ i with β i = 0, s i < r * k)
    (hβ : ∀ j, j ≠ 0 → ∑ i with β i = j, s i < r) :
    hypergraphChromaticNumber (multiplicityKneserHypergraph r k s) ≤ (m + 1 : ℕ) := by
  classical
  let c : Finset (Fin n) → Fin (m + 1) := fun σ =>
    if h : ∃ v ∈ σ, β v ≠ 0 then β h.choose else 0
  have hc : ∀ σ, (c σ ≠ 0 → ∃ v ∈ σ, β v = c σ) ∧ (c σ = 0 → ∀ v ∈ σ, β v = 0) := fun σ => by
    by_cases h : ∃ v ∈ σ, β v ≠ 0
    · have hcσ : c σ = β h.choose := dite_eq_left h
      exact ⟨fun _ => ⟨_, h.choose_spec.1, hcσ.symm⟩,
        fun h' => absurd (hcσ.symm.trans h') h.choose_spec.2⟩
    · have hcσ : c σ = 0 := dite_eq_right h
      push Not at h
      exact ⟨fun h' => absurd hcσ h', fun _ => h⟩
  refine iInf₂_le (m + 1) ⟨fun σ => c σ.1, ?_⟩
  rintro _ ⟨A, hA, hmult, rfl⟩
  by_contra! hcon
  have hr : 0 < r := by
    by_contra! h
    obtain rfl : r = 0 := by omega
    omega
  have hall : ∀ j, c (A j) = c (A ⟨0, hr⟩) := fun j =>
    hcon ⟨_, hA j⟩ ⟨_, hA _⟩ ⟨j, rfl⟩ ⟨_, rfl⟩
  have hsum := sum_card_filter_le hmult (univ.filter fun i => β i = c (A ⟨0, hr⟩))
  by_cases h : c (A ⟨0, hr⟩) = 0
  · rw [h] at hsum
    have : ∀ j, ((univ.filter fun i => β i = 0).filter (· ∈ A j)).card = k := fun j => by
      rw [show (univ.filter fun i => β i = 0).filter (· ∈ A j) = A j by
        ext v
        simpa using (hc (A j)).2 ((hall j).trans h) v]
      exact hA j
    simp only [this, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hsum
    omega
  · have h1 : ∀ j, 1 ≤ ((univ.filter fun i => β i = c (A ⟨0, hr⟩)).filter (· ∈ A j)).card :=
      fun j => by
        obtain ⟨v, hv, hvc⟩ := (hc (A j)).1 (by rwa [hall j])
        exact card_pos.mpr ⟨v, by simp [hv, hvc, hall j]⟩
    have h2 := sum_le_sum fun j (_ : j ∈ univ) => h1 j
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h2
    have := hβ _ h
    omega

/-- **Corollary 1.2 of arXiv:2002.01748** (S. Azarpendar, A. Jafari; also stated by K. S. Sarkaria
and G. M. Ziegler). For `r ≥ 2`, `k ≥ 1`, a divisor `s` of `r - 1` and `ns ≥ rk`, the chromatic
number of `KG^r_S(n, k)` for `s_1 = ⋯ = s_n = s` is `⌈(ns - r(k - 1)) / (r - 1)⌉`. -/
theorem hypergraphChromaticNumber_multiplicityKneserHypergraph_const {n r k s : ℕ} (hr : 2 ≤ r)
    (hk : 1 ≤ k) (hs : s ∣ r - 1) (hn : r * k ≤ n * s) :
    hypergraphChromaticNumber (multiplicityKneserHypergraph r k fun _ : Fin n => s) =
      (⌈((n : ℚ) * s - r * ((k : ℚ) - 1)) / ((r : ℚ) - 1)⌉₊ : ℕ) := by
  have hsum : ∑ _i : Fin n, s = n * s := by simp
  have hsr : s ≤ r := (Nat.le_of_dvd (by omega) hs).trans (Nat.sub_le _ _)
  have hlow := le_hypergraphChromaticNumber_multiplicityKneserHypergraph hr hk
    (fun _ : Fin n => s) (fun _ => hsr) (by rwa [hsum])
  rw [hsum, Nat.cast_mul] at hlow
  refine le_antisymm ?_ hlow
  have hrk : r * k = r * (k - 1) + r := by
    rw [← Nat.mul_succ]; congr 1; omega
  have hle := (ceil_kneser_le_iff (n := n * s) hr hk).mp le_rfl
  rw [Nat.cast_mul] at hle
  generalize ⌈((n : ℚ) * s - r * ((k : ℚ) - 1)) / ((r : ℚ) - 1)⌉₊ = m at hle
  obtain ⟨l, rfl⟩ : ∃ l, m = l + 1 := ⟨m - 1, by
    rcases m with _ | m
    · omega
    · rfl⟩
  obtain ⟨P, hP⟩ := hs
  have hP0 : 0 < P := Nat.pos_of_ne_zero (by rintro rfl; omega)
  have hlt : ∀ v : Fin n, v.val < l * P → v.val / P + 1 < l + 1 := fun v hv =>
    Nat.succ_lt_succ ((Nat.div_lt_iff_lt_mul hP0).mpr hv)
  refine hypergraphChromaticNumber_multiplicityKneserHypergraph_le _
    (fun v => if h : v.val < l * P then ⟨v.val / P + 1, hlt v h⟩ else 0) ?_ fun j hj => ?_
  · have hcard : (univ.filter fun v : Fin n => (if h : v.val < l * P then
        (⟨v.val / P + 1, hlt v h⟩ : Fin (l + 1)) else 0) = 0).card ≤ n - l * P := by
      refine (card_le_card_of_injOn (t := Ico (l * P) n) (fun v => v.val) (fun v hv => ?_)
        Fin.val_injective.injOn).trans_eq (Nat.card_Ico _ _)
      have h := (mem_filter.mp (mem_coe.mp hv)).2
      by_cases h' : v.val < l * P
      · simp [h', Fin.ext_iff] at h
      · have := v.isLt
        simp only [coe_Ico, Set.mem_Ico]
        omega
    rw [sum_const, smul_eq_mul]
    refine (Nat.mul_le_mul_right s hcard).trans_lt ?_
    rw [Nat.sub_mul]
    have e1 : (l + 1) * (r - 1) = l * P * s + (r - 1) := by rw [hP]; ring
    omega
  · have hcard : (univ.filter fun v : Fin n => (if h : v.val < l * P then
        (⟨v.val / P + 1, hlt v h⟩ : Fin (l + 1)) else 0) = j).card ≤ P := by
      refine (card_le_card_of_injOn (t := Ico ((j.val - 1) * P) ((j.val - 1) * P + P))
        (fun v => v.val) (fun v hv => ?_) Fin.val_injective.injOn).trans_eq (by simp)
      have h := (mem_filter.mp (mem_coe.mp hv)).2
      by_cases h' : v.val < l * P
      · rw [dite_eq_left h'] at h
        have hj₁ : v.val / P + 1 = j.val := congrArg Fin.val h
        have hj' : v.val / P = j.val - 1 := Nat.eq_sub_of_add_eq hj₁
        simp only [coe_Ico, Set.mem_Ico, ← hj']
        exact ⟨Nat.div_mul_le_self _ _, Nat.lt_div_mul_add hP0⟩
      · simp only [h', dite_false] at h
        exact absurd h.symm hj
    rw [sum_const, smul_eq_mul]
    have := Nat.mul_le_mul_right s hcard
    rw [Nat.mul_comm P s, ← hP] at this
    omega

/-- **Remark 1.1 of arXiv:2002.01748** (S. Azarpendar, A. Jafari). For `r ≥ 2`, `k ≥ 1`, `n ≥ rk`
and `s_1 = ⋯ = s_{kr-1} = 1`, `s_{kr} = ⋯ = s_n = r - 1`, the chromatic number of `KG^r_S(n, k)` is
`n - rk + 2`. The elements of `[n]` are numbered from `0`. -/
theorem hypergraphChromaticNumber_multiplicityKneserHypergraph_one_or_pred {n r k : ℕ}
    (hr : 2 ≤ r) (hk : 1 ≤ k) (hn : r * k ≤ n) :
    hypergraphChromaticNumber (multiplicityKneserHypergraph r k
      fun i : Fin n => if i.val < r * k - 1 then 1 else r - 1) = (n - r * k + 2 : ℕ) := by
  have hrk : r * k = r * (k - 1) + r := by
    rw [← Nat.mul_succ]; congr 1; omega
  obtain ⟨d, rfl⟩ : ∃ d, n = (r * k - 1) + (d + 1) := ⟨n - r * k, by omega⟩
  have hsum : ∑ i : Fin (r * k - 1 + (d + 1)), (if i.val < r * k - 1 then 1 else r - 1) =
      (r * k - 1) + (d + 1) * (r - 1) := by
    rw [Fin.sum_univ_add]
    simp
  have hd : r * k - 1 + (d + 1) - r * k + 2 = d + 1 + 1 := by omega
  refine le_antisymm ?_ ?_
  · rw [hd]
    refine hypergraphChromaticNumber_multiplicityKneserHypergraph_le _
      (fun v => if h : v.val < r * k - 1 then 0 else ⟨v.val - (r * k - 1) + 1, by omega⟩) ?_
      fun j hj => ?_
    · have h1 : ∀ v ∈ univ.filter fun v : Fin (r * k - 1 + (d + 1)) => (if h : v.val < r * k - 1
          then (0 : Fin (d + 1 + 1)) else ⟨v.val - (r * k - 1) + 1, by omega⟩) = 0,
          v.val < r * k - 1 := fun v hv => by
        by_contra h'
        have h := (mem_filter.mp hv).2
        simp only [h', dite_false, Fin.ext_iff] at h
        exact absurd h (Nat.succ_ne_zero _)
      rw [sum_congr rfl fun v hv => ite_eq_left (h1 v hv), sum_const, smul_eq_mul, mul_one]
      refine (card_le_card_of_injOn (t := range (r * k - 1)) (fun v => v.val)
        (fun v hv => by simpa using h1 v hv) Fin.val_injective.injOn).trans_lt ?_
      rw [card_range]
      omega
    · have h1 : (univ.filter fun v : Fin (r * k - 1 + (d + 1)) => (if h : v.val < r * k - 1 then
          (0 : Fin (d + 1 + 1)) else ⟨v.val - (r * k - 1) + 1, by omega⟩) = j) ⊆
          {⟨r * k - 1 + (j.val - 1), by omega⟩} := fun v hv => by
        have h := (mem_filter.mp hv).2
        by_cases h' : v.val < r * k - 1
        · simp only [h', dite_true] at h
          exact absurd h.symm hj
        · simp only [h', dite_false, Fin.ext_iff] at h
          rw [mem_singleton, Fin.ext_iff]
          change v.val = r * k - 1 + (j.val - 1)
          omega
      refine (sum_le_sum_of_subset h1).trans_lt ?_
      rw [sum_singleton]
      split_ifs <;> omega
  · refine le_trans ?_ (le_hypergraphChromaticNumber_multiplicityKneserHypergraph hr hk _
      (fun i => by split_ifs <;> omega) ?_)
    · rw [hsum]
      refine Nat.cast_le.mpr ?_
      by_contra! hlt
      have := (ceil_kneser_le_iff hr hk).mp (Nat.le_of_lt_succ (hlt.trans_eq hd))
      have e : (d + 1) * (r - 1) + (r - 1) = (d + 1 + 1) * (r - 1) := by ring
      omega
    · rw [hsum]
      have : 1 ≤ (d + 1) * (r - 1) := Nat.mul_pos d.succ_pos (by omega)
      omega

end TopComb
