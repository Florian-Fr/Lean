module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Order.Interval.Set.Disjoint
public import Mathlib.MeasureTheory.Measure.Real

@[expose] public section

/-!
# The staircase triangulation of a product of order complexes

A point of the order complex of a finite poset `P` is a weight function `x : P → ℝ`, nonnegative
with sum `1`, whose support is a chain. The cumulative sums `cum x p = ∑_{p' ≤ p} x p'` cut
`(0, 1]` into the intervals `I_x(p) = (cum x p − x p, cum x p]`, one for each point of the support,
in the order of the chain. For two such weight functions `x` on `P` and `y` on `Q`, the lengths
`stair x y (p, q) = |I_x(p) ∩ I_y(q)|` form a weight function on `P × Q` whose support is a chain
in the product order (`stair_isChainWeight`): the point `(x, y)` of the product of the order
complexes goes to a point of the order complex of `P × Q`. The map is continuous
(`continuous_stair`) and equivariant under order automorphisms of both factors (`stair_map`), and
the support of `stair x y` lies in the product of the supports (`ne_zero_of_stair_ne_zero`).

`Spaces/Staircase.lean` has the staircase coordinates `Theta` of the `r`-fold product of one
simplex, whose vertices are linearly ordered; here the two factors are order complexes of
different posets.
-/

noncomputable section

open Finset MeasureTheory

namespace TopComb.Staircase

attribute [local instance] Classical.propDecidable

variable {P Q : Type*} [Fintype P] [PartialOrder P] [Fintype Q] [PartialOrder Q]

/-- A point of the order complex of `P`: nonnegative weights with sum `1` whose support is a
chain. -/
structure IsChainWeight (x : P → ℝ) : Prop where
  nonneg : ∀ p, 0 ≤ x p
  sum_eq_one : ∑ p, x p = 1
  chain : ∀ p p', x p ≠ 0 → x p' ≠ 0 → p ≤ p' ∨ p' ≤ p

/-- The cumulative sum `∑_{p' ≤ p} x p'`. -/
def cum (x : P → ℝ) (p : P) : ℝ := ∑ p', if p' ≤ p then x p' else 0

/-- The weight of `(p, q)`: the length of `(cum x p − x p, cum x p] ∩ (cum y q − y q, cum y q]`. -/
def stair (x : P → ℝ) (y : Q → ℝ) (pq : P × Q) : ℝ :=
  max (min (cum x pq.1) (cum y pq.2) - max (cum x pq.1 - x pq.1) (cum y pq.2 - y pq.2)) 0

theorem stair_nonneg (x : P → ℝ) (y : Q → ℝ) (pq : P × Q) : 0 ≤ stair x y pq := le_max_right _ _

theorem continuous_cum (p : P) : Continuous fun x : P → ℝ => cum x p :=
  continuous_finsetSum _ fun p' _ => by
    by_cases h : p' ≤ p
    · simp only [h, ↓reduceIte]; exact continuous_apply p'
    · simp only [h, ↓reduceIte]; exact continuous_const

theorem continuous_stair (pq : P × Q) :
    Continuous fun xy : (P → ℝ) × (Q → ℝ) => stair xy.1 xy.2 pq := by
  have h1 : Continuous fun xy : (P → ℝ) × (Q → ℝ) => cum xy.1 pq.1 :=
    (continuous_cum pq.1).comp continuous_fst
  have h2 : Continuous fun xy : (P → ℝ) × (Q → ℝ) => cum xy.2 pq.2 :=
    (continuous_cum pq.2).comp continuous_snd
  have h3 : Continuous fun xy : (P → ℝ) × (Q → ℝ) => xy.1 pq.1 :=
    (continuous_apply pq.1).comp continuous_fst
  have h4 : Continuous fun xy : (P → ℝ) × (Q → ℝ) => xy.2 pq.2 :=
    (continuous_apply pq.2).comp continuous_snd
  exact ((h1.min h2).sub ((h1.sub h3).max (h2.sub h4))).max continuous_const

/-- The interval `I_x(p) = (cum x p − x p, cum x p]`. -/
def piece (x : P → ℝ) (p : P) : Set ℝ := Set.Ioc (cum x p - x p) (cum x p)

theorem stair_eq_volume (x : P → ℝ) (y : Q → ℝ) (pq : P × Q) :
    stair x y pq = volume.real (piece x pq.1 ∩ piece y pq.2) := by
  rw [piece, piece, Set.Ioc_inter_Ioc, Real.volume_real_Ioc]
  rfl

variable {x : P → ℝ}

theorem cum_sub_eq (x : P → ℝ) (p : P) : cum x p - x p = ∑ p', if p' < p then x p' else 0 := by
  have h : cum x p = (∑ p', if p' < p then x p' else 0) + ∑ p', if p' = p then x p' else 0 := by
    rw [cum, ← sum_add_distrib]
    refine sum_congr rfl fun p' _ => ?_
    by_cases he : p' = p
    · subst he; simp
    · have hlt : p' ≤ p ↔ p' < p := ⟨fun h => lt_of_le_of_ne h he, le_of_lt⟩
      simp only [hlt, he, ↓reduceIte, add_zero]
  rw [h, sum_ite_eq' univ p x]
  simp

theorem cum_sub_nonneg (hx : IsChainWeight x) (p : P) : 0 ≤ cum x p - x p := by
  rw [cum_sub_eq]
  exact sum_nonneg fun p' _ => by split_ifs; exacts [hx.nonneg p', le_rfl]

theorem cum_le_one (hx : IsChainWeight x) (p : P) : cum x p ≤ 1 := by
  rw [← hx.sum_eq_one, cum]
  exact sum_le_sum fun p' _ => by split_ifs; exacts [le_rfl, hx.nonneg p']

/-- Below `p < p'` in the support, the interval of `p` ends where that of `p'` starts or before. -/
theorem cum_le_cum_sub (hx : IsChainWeight x) {p p' : P} (h : p < p') :
    cum x p ≤ cum x p' - x p' := by
  rw [cum_sub_eq, cum]
  exact sum_le_sum fun p'' _ => by
    by_cases h1 : p'' ≤ p
    · simp only [h1, lt_of_le_of_lt h1 h, ↓reduceIte, le_refl]
    · simp only [h1, ↓reduceIte]; split_ifs; exacts [hx.nonneg _, le_rfl]

theorem piece_disjoint (hx : IsChainWeight x) {p p' : P} (h : p ≠ p') :
    Disjoint (piece x p) (piece x p') := by
  by_cases h0 : x p = 0
  · simp only [piece, h0, sub_zero, Set.Ioc_self, Set.empty_disjoint]
  by_cases h0' : x p' = 0
  · simp only [piece, h0', sub_zero, Set.Ioc_self, Set.disjoint_empty]
  rcases hx.chain p p' h0 h0' with hle | hle
  · exact Set.Ioc_disjoint_Ioc_of_le (cum_le_cum_sub hx (lt_of_le_of_ne hle h))
  · exact (Set.Ioc_disjoint_Ioc_of_le (cum_le_cum_sub hx (lt_of_le_of_ne hle h.symm))).symm

theorem volume_piece (hx : IsChainWeight x) (p : P) : volume.real (piece x p) = x p := by
  rw [piece, Real.volume_real_Ioc, sub_sub_cancel, max_eq_left (hx.nonneg p)]

/-- The intervals of `x` fill `(0, 1]` up to a null set. -/
theorem volume_iUnion_piece (hx : IsChainWeight x) :
    volume.real (⋃ p, piece x p) = 1 := by
  have h := measureReal_biUnion_finset (μ := volume) (s := univ) (f := piece x)
    (fun p _ p' _ h => piece_disjoint hx h) (fun p _ => measurableSet_Ioc)
    (fun p _ => measure_Ioc_lt_top.ne)
  simp only [mem_univ, Set.iUnion_true] at h
  rw [h]
  simp_rw [volume_piece hx]
  exact hx.sum_eq_one

theorem iUnion_piece_subset (hx : IsChainWeight x) : (⋃ p, piece x p) ⊆ Set.Ioc 0 1 :=
  Set.iUnion_subset fun p => Set.Ioc_subset_Ioc (cum_sub_nonneg hx p) (cum_le_one hx p)

variable {y : Q → ℝ}

theorem sum_stair (hx : IsChainWeight x) (hy : IsChainWeight y) :
    ∑ pq, stair x y pq = 1 := by
  simp_rw [stair_eq_volume]
  have hd : Set.PairwiseDisjoint ((↑(univ : Finset (P × Q))) : Set (P × Q))
      fun pq => piece x pq.1 ∩ piece y pq.2 := fun a _ b _ hab => by
    rcases a with ⟨p, q⟩
    rcases b with ⟨p', q'⟩
    by_cases hp : p = p'
    · have hq : q ≠ q' := fun hq => hab (by rw [hp, hq])
      exact ((piece_disjoint hy hq).mono_left Set.inter_subset_right).mono_right
        Set.inter_subset_right
    · exact ((piece_disjoint hx hp).mono_left Set.inter_subset_left).mono_right
        Set.inter_subset_left
  have h := measureReal_biUnion_finset (μ := volume) hd
    (fun _ _ => measurableSet_Ioc.inter measurableSet_Ioc)
    (fun _ _ => ((measure_mono Set.inter_subset_left).trans_lt measure_Ioc_lt_top).ne)
  simp only [mem_univ, Set.iUnion_true] at h
  rw [← h]
  have heq : (⋃ pq : P × Q, piece x pq.1 ∩ piece y pq.2) =
      (⋃ p, piece x p) ∩ ⋃ q, piece y q := by
    ext t
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Prod.exists]
    constructor
    · rintro ⟨p, q, h1, h2⟩; exact ⟨⟨p, h1⟩, ⟨q, h2⟩⟩
    · rintro ⟨⟨p, h1⟩, ⟨q, h2⟩⟩; exact ⟨p, q, h1, h2⟩
  rw [heq]
  have hU := volume_iUnion_piece hx
  have hV := volume_iUnion_piece hy
  have hfin : ∀ s ⊆ Set.Ioc (0 : ℝ) 1, volume s ≠ ⊤ := fun s hs =>
    (measure_mono hs).trans_lt measure_Ioc_lt_top |>.ne
  have hmeas : MeasurableSet (⋃ q, piece y q) := MeasurableSet.iUnion fun _ => measurableSet_Ioc
  have hadd := measureReal_union_add_inter (μ := volume) (s := ⋃ p, piece x p) hmeas
    (hfin _ (iUnion_piece_subset hx)) (hfin _ (iUnion_piece_subset hy))
  have hle : volume.real ((⋃ p, piece x p) ∪ ⋃ q, piece y q) ≤ 1 := by
    have := measureReal_mono (μ := volume) (Set.union_subset (iUnion_piece_subset hx)
      (iUnion_piece_subset hy)) measure_Ioc_lt_top.ne
    rwa [Real.volume_real_Ioc_of_le zero_le_one, sub_zero] at this
  have hle' : volume.real ((⋃ p, piece x p) ∩ ⋃ q, piece y q) ≤ 1 := by
    have := measureReal_mono (μ := volume)
      ((Set.inter_subset_left (t := ⋃ q, piece y q)).trans (iUnion_piece_subset hx))
      measure_Ioc_lt_top.ne
    rwa [Real.volume_real_Ioc_of_le zero_le_one, sub_zero] at this
  linarith

theorem stair_pos {pq : P × Q} (h : stair x y pq ≠ 0) :
    0 < min (cum x pq.1) (cum y pq.2) - max (cum x pq.1 - x pq.1) (cum y pq.2 - y pq.2) := by
  by_contra hle
  exact h (max_eq_right (not_lt.1 hle))

theorem ne_zero_of_stair_ne_zero {pq : P × Q} (h : stair x y pq ≠ 0) :
    x pq.1 ≠ 0 ∧ y pq.2 ≠ 0 := by
  have hpos := stair_pos h
  have := min_le_left (cum x pq.1) (cum y pq.2)
  have := min_le_right (cum x pq.1) (cum y pq.2)
  have := le_max_left (cum x pq.1 - x pq.1) (cum y pq.2 - y pq.2)
  have := le_max_right (cum x pq.1 - x pq.1) (cum y pq.2 - y pq.2)
  constructor
  · have : 0 < x pq.1 := by linarith
    exact this.ne'
  · have : 0 < y pq.2 := by linarith
    exact this.ne'

/-- The support of `stair x y` is a chain in the product order. -/
theorem stair_chain (hx : IsChainWeight x) (hy : IsChainWeight y) {a b : P × Q}
    (ha : stair x y a ≠ 0) (hb : stair x y b ≠ 0) : a ≤ b ∨ b ≤ a := by
  obtain ⟨hxa, hya⟩ := ne_zero_of_stair_ne_zero ha
  obtain ⟨hxb, hyb⟩ := ne_zero_of_stair_ne_zero hb
  have pos : ∀ {c : P × Q}, stair x y c ≠ 0 → cum y c.2 - y c.2 < cum x c.1 ∧
      cum x c.1 - x c.1 < cum y c.2 := fun {c} hc => by
    have hpos := stair_pos hc
    have := min_le_left (cum x c.1) (cum y c.2)
    have := min_le_right (cum x c.1) (cum y c.2)
    have := le_max_left (cum x c.1 - x c.1) (cum y c.2 - y c.2)
    have := le_max_right (cum x c.1 - x c.1) (cum y c.2 - y c.2)
    constructor <;> linarith
  have hpa := pos ha
  have hpb := pos hb
  rcases hx.chain a.1 b.1 hxa hxb with h1 | h1 <;> rcases hy.chain a.2 b.2 hya hyb with h2 | h2
  · exact Or.inl ⟨h1, h2⟩
  · rcases eq_or_lt_of_le h1 with e1 | l1
    · exact Or.inr ⟨e1 ▸ le_rfl, h2⟩
    rcases eq_or_lt_of_le h2 with e2 | l2
    · exact Or.inl ⟨h1, e2 ▸ le_rfl⟩
    have c1 := cum_le_cum_sub hx l1
    have c2 := cum_le_cum_sub hy l2
    linarith [hpa.1, hpb.2]
  · rcases eq_or_lt_of_le h1 with e1 | l1
    · exact Or.inl ⟨e1 ▸ le_rfl, h2⟩
    rcases eq_or_lt_of_le h2 with e2 | l2
    · exact Or.inr ⟨h1, e2 ▸ le_rfl⟩
    have c1 := cum_le_cum_sub hx l1
    have c2 := cum_le_cum_sub hy l2
    linarith [hpa.2, hpb.1]
  · exact Or.inr ⟨h1, h2⟩

theorem stair_isChainWeight (hx : IsChainWeight x) (hy : IsChainWeight y) :
    IsChainWeight (stair x y) :=
  ⟨stair_nonneg x y, sum_stair hx hy, fun _ _ ha hb => stair_chain hx hy ha hb⟩

theorem cum_map (e : P ≃o P) (x x' : P → ℝ) (hx' : ∀ p, x' (e p) = x p) (p : P) :
    cum x' (e p) = cum x p := by
  rw [cum, cum, ← Equiv.sum_comp e.toEquiv]
  refine sum_congr rfl fun p' _ => ?_
  simp only [OrderIso.coe_toEquiv, e.le_iff_le, hx']

/-- Order automorphisms of both factors act compatibly. -/
theorem stair_map (e : P ≃o P) (f : Q ≃o Q) (x' : P → ℝ) (y' : Q → ℝ)
    (hx' : ∀ p, x' (e p) = x p) (hy' : ∀ q, y' (f q) = y q) (pq : P × Q) :
    stair x' y' (e pq.1, f pq.2) = stair x y pq := by
  rw [stair, stair]
  dsimp only
  rw [cum_map e x x' hx', cum_map f y y' hy', hx', hy']

end TopComb.Staircase
