module

public import Mathlib.Analysis.Convex.Quasiconvex
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Data.Finsupp.Order
public import Mathlib.Topology.Sion

@[expose] public section

/-!
# Fractional transversals and fractional matchings

Let `U i`, `i ∈ ι`, be a finite family of sets in an arbitrary set `X`. A *fractional transversal*
gives nonnegative weights to finitely many points of `X` so that every `U i` contains points of
total weight at least `1`. A *fractional matching* gives nonnegative weights to the sets `U i` so
that the sets that contain a given point have total weight at most `1`.

* `TopComb.Piercing.exists_mem_probVectors_vecMul_le_le_mulVec`: **the minimax theorem of
  J. von Neumann** for finite matrix games, from the theorem of M. Sion in Mathlib.
* `TopComb.Piercing.exists_value`: the game in which one player chooses a set `U i`, the other a
  point `x`, and the second player wins if `x ∈ U i`.
* `TopComb.Piercing.exists_isFractionalTransversal_isFractionalMatching`: **duality**: if all `U i`
  are nonempty, there are a fractional transversal and a fractional matching of the same total
  weight. Hence both are optimal (`TopComb.Piercing.IsFractionalMatching.sum_le`) and
  `TopComb.Piercing.fractionalTransversalNumber_eq`: the fractional transversal number and the
  fractional matching number agree.

The set `X` may be infinite and the sets `U i` may coincide; for hypergraphs on a finite set of
vertices, given by their set of edges, see `PaperLib.Combinatorics.Hypergraph.FractionalMatching`.

## References

* J. von Neumann, *Zur Theorie der Gesellschaftsspiele*, Math. Ann. 100 (1928), 295–320.
* M. Sion, *On general minimax theorems*, Pacific J. Math. 8 (1958), 171–176.
-/

noncomputable section

open Finset Matrix

namespace TopComb.Piercing

/-! ### Matrix games -/

/-- The probability vectors on a finite set. -/
def probVectors (ι : Type*) [Fintype ι] : Set (ι → ℝ) :=
  {a | (∀ i, 0 ≤ a i) ∧ ∑ i, a i = 1}

section

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem single_mem_probVectors [DecidableEq ι] (i : ι) : Pi.single i 1 ∈ probVectors ι :=
  ⟨fun j => by
    rw [Pi.single_apply]
    split_ifs <;> simp, by simp⟩

theorem convex_probVectors : Convex ℝ (probVectors ι) := fun x hx y hy s t hs ht hst =>
  ⟨fun i => add_nonneg (mul_nonneg hs (hx.1 i)) (mul_nonneg ht (hy.1 i)), by
    simp [sum_add_distrib, ← mul_sum, hx.2, hy.2, hst]⟩

theorem isCompact_probVectors : IsCompact (probVectors ι) := by
  refine (isCompact_Icc (a := (0 : ι → ℝ)) (b := 1)).of_isClosed_subset ?_ fun a ha =>
    ⟨ha.1, fun i =>
      (single_le_sum (fun j _ => ha.1 j) (mem_univ i)).trans_eq ha.2⟩
  have : probVectors ι = (⋂ i, {a | 0 ≤ a i}) ∩ {a | ∑ i, a i = 1} := by
    ext a
    simp [probVectors]
  rw [this]
  exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
    (isClosed_eq (by fun_prop) continuous_const)

/-- **The minimax theorem for finite matrix games** (J. von Neumann, 1928): for a real matrix `A`
there are a number `v` and probability vectors `a`, `b` such that all entries of `a A` are at most
`v` and all entries of `A b` are at least `v`. -/
theorem exists_mem_probVectors_vecMul_le_le_mulVec [Nonempty ι] [Nonempty κ] (A : Matrix ι κ ℝ) :
    ∃ v : ℝ, ∃ a ∈ probVectors ι, ∃ b ∈ probVectors κ,
      (∀ k, (a ᵥ* A) k ≤ v) ∧ ∀ i, v ≤ (A *ᵥ b) i := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  obtain ⟨k₀⟩ := ‹Nonempty κ›
  obtain ⟨a, ha, b, hb, hab⟩ := Sion.exists_isSaddlePointOn (X := probVectors ι)
    (Y := probVectors κ) (f := fun x y => x ⬝ᵥ A *ᵥ y) ⟨_, single_mem_probVectors i₀⟩
    convex_probVectors isCompact_probVectors
    (fun y _ => ContinuousOn.lowerSemicontinuousOn (Continuous.continuousOn (by fun_prop)))
    (fun y _ => ConvexOn.quasiconvexOn ⟨convex_probVectors, fun x _ x' _ s t _ _ _ => by
      simp [add_dotProduct]⟩)
    convex_probVectors ⟨_, single_mem_probVectors k₀⟩ isCompact_probVectors
    (fun x _ => ContinuousOn.upperSemicontinuousOn (Continuous.continuousOn (by fun_prop)))
    (fun x _ => ConcaveOn.quasiconcaveOn ⟨convex_probVectors, fun y _ y' _ s t _ _ _ => by
      simp [mulVec_add, mulVec_smul, dotProduct_add]⟩)
  refine ⟨a ⬝ᵥ A *ᵥ b, a, ha, b, hb, fun k => ?_, fun i => ?_⟩
  · have h := hab a ha _ (single_mem_probVectors k)
    simp only [mulVec_single_one] at h
    exact h
  · simpa using hab _ (single_mem_probVectors i) b hb

end

/-- **Weights as multiplicities.** Nonnegative weights `y` on a finite set, multiplied by `N`, agree
with natural numbers up to an error of at most `1` for each element. -/
theorem exists_multiplicities {κ : Type*} [Fintype κ] {y : κ → ℝ} (hy : ∀ k, 0 ≤ y k) (N : ℕ) :
    ∃ m : κ → ℕ, ∀ s : Finset κ, N * ∑ k ∈ s, y k ≤ (∑ k ∈ s, m k : ℕ) ∧
      ((∑ k ∈ s, m k : ℕ) : ℝ) ≤ N * ∑ k ∈ s, y k + Fintype.card κ := by
  refine ⟨fun k => ⌈N * y k⌉₊, fun s => ⟨?_, ?_⟩⟩
  · rw [mul_sum, Nat.cast_sum]
    exact sum_le_sum fun k _ => Nat.le_ceil _
  · rw [mul_sum, Nat.cast_sum]
    calc ∑ k ∈ s, (⌈N * y k⌉₊ : ℝ) ≤ ∑ k ∈ s, (N * y k + 1) := sum_le_sum fun k _ =>
          (Nat.ceil_lt_add_one (mul_nonneg (Nat.cast_nonneg _) (hy k))).le
      _ ≤ _ := by
        rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one]
        exact add_le_add le_rfl (by exact_mod_cast card_le_univ s)

/-- The number of elements of a set with multiplicities. -/
theorem card_filter_sigma {κ : Type*} [Fintype κ] (m : κ → ℕ) (p : κ → Prop) [DecidablePred p] :
    #{e : Σ k, Fin (m k) | p e.1} = ∑ k with p k, m k := by
  have : ({e : Σ k, Fin (m k) | p e.1} : Finset _) =
      ({k | p k} : Finset κ).sigma fun k => univ := by
    ext
    simp
  rw [this, card_sigma]
  simp

/-! ### Points and sets -/

variable {ι X : Type*} (U : ι → Set X)

open scoped Classical in
/-- The total weight of the points of a set `S`, for weights on finitely many points. -/
def mass (w : X →₀ ℝ) (S : Set X) : ℝ :=
  ∑ x ∈ w.support with x ∈ S, w x

/-- A *fractional transversal* of a family of sets `U i`: nonnegative weights on finitely many
points such that every `U i` contains points of total weight at least `1`. -/
def IsFractionalTransversal (w : X →₀ ℝ) : Prop :=
  0 ≤ w ∧ ∀ i, 1 ≤ mass w (U i)

open scoped Classical in
/-- The *load* of a point `x` for weights `y` on the sets `U i`: the total weight of the sets that
contain `x`. -/
def load [Fintype ι] (y : ι → ℝ) (x : X) : ℝ :=
  ∑ i with x ∈ U i, y i

/-- A *fractional matching* of a finite family of sets `U i`: nonnegative weights on the sets such
that the sets that contain a given point have total weight at most `1`. -/
def IsFractionalMatching [Fintype ι] (y : ι → ℝ) : Prop :=
  0 ≤ y ∧ ∀ x, load U y x ≤ 1

/-- The *fractional transversal number* `τ*`, the infimum of the total weights of the fractional
transversals. -/
def fractionalTransversalNumber : ℝ :=
  sInf {t | ∃ w : X →₀ ℝ, IsFractionalTransversal U w ∧ mass w Set.univ = t}

/-- The *fractional matching number* `ν*`, the supremum of the total weights of the fractional
matchings. -/
def fractionalMatchingNumber [Fintype ι] : ℝ :=
  sSup {t | ∃ y : ι → ℝ, IsFractionalMatching U y ∧ ∑ i, y i = t}

variable {U}

theorem mass_eq_sum {w : X →₀ ℝ} {s : Finset X} (h : w.support ⊆ s) (S : Set X)
    [DecidablePred (· ∈ S)] : mass w S = ∑ x ∈ s, if x ∈ S then w x else 0 := by
  classical
  rw [mass, sum_filter]
  refine (sum_congr rfl fun x _ => by congr).trans (sum_subset h fun x _ hx => ?_)
  rw [Finsupp.notMem_support_iff.1 hx, ite_self]

theorem mass_univ (w : X →₀ ℝ) : mass w Set.univ = ∑ x ∈ w.support, w x := by
  classical
  simp [mass]

theorem mass_nonneg {w : X →₀ ℝ} (hw : 0 ≤ w) (S : Set X) : 0 ≤ mass w S :=
  sum_nonneg fun x _ => hw x

/-- The weight of the image of a finite family of weighted points. -/
theorem mass_sum_single {κ : Type*} [Fintype κ] (f : κ → X) (b : κ → ℝ) (S : Set X)
    [DecidablePred fun k => f k ∈ S] :
    mass (∑ k, Finsupp.single (f k) (b k)) S = ∑ k with f k ∈ S, b k := by
  classical
  rw [mass_eq_sum (s := univ.image f) ((Finsupp.support_finsetSum).trans fun x hx => by
    obtain ⟨k, -, hk⟩ := mem_biUnion.1 hx
    rw [mem_singleton.1 (Finsupp.support_single_subset hk)]
    exact mem_image_of_mem f (mem_univ k))]
  simp only [Finsupp.finsetSum_apply]
  rw [← sum_filter, sum_comm, sum_filter]
  refine sum_congr rfl fun k _ => ?_
  split_ifs with hk
  · rw [sum_eq_single (f k)]
    · simp
    · exact fun x _ hx => Finsupp.single_eq_of_ne hx
    · exact fun h => (h (mem_filter.2 ⟨mem_image_of_mem f (mem_univ k), hk⟩)).elim
  · refine sum_eq_zero fun x hx => Finsupp.single_eq_of_ne ?_
    rintro rfl
    exact hk (mem_filter.1 hx).2

/-- **The value of the game of points and sets.** Let `U i` be a finite nonempty family of subsets
of a nonempty set `X`. There are a number `v`, a probability vector `a` on the sets and a finitely
supported probability vector `w` on the points such that every point has load at most `v` and every
set contains points of total weight at least `v`. -/
theorem exists_value [Fintype ι] [Nonempty ι] [Nonempty X] (U : ι → Set X) :
    ∃ v : ℝ, ∃ a ∈ probVectors ι, ∃ w : X →₀ ℝ, 0 ≤ w ∧ mass w Set.univ = 1 ∧
      (∀ x, load U a x ≤ v) ∧ ∀ i, v ≤ mass w (U i) := by
  classical
  -- one point for every subfamily that occurs as the family of sets that contain a point
  let t : X → Finset ι := fun x => {i | x ∈ U i}
  let κ := Set.range t
  have : Fintype κ := Fintype.ofFinite κ
  have : Nonempty κ := (Set.range_nonempty t).to_subtype
  let r : κ → X := fun k => k.2.choose
  have hr (k : κ) : t (r k) = k.1 := k.2.choose_spec
  obtain ⟨v, a, ha, b, hb, h1, h2⟩ := exists_mem_probVectors_vecMul_le_le_mulVec
    (Matrix.of fun (i : ι) (k : κ) => if r k ∈ U i then (1 : ℝ) else 0)
  refine ⟨v, a, ha, ∑ k, Finsupp.single (r k) (b k), ?_, ?_, fun x => ?_, fun i => ?_⟩
  · exact sum_nonneg fun k _ => Finsupp.single_nonneg.2 (hb.1 k)
  · rw [mass_sum_single, filter_true_of_mem fun _ _ => Set.mem_univ _]
    exact hb.2
  · have h3 := h1 ⟨t x, x, rfl⟩
    have h4 : t (r ⟨t x, x, rfl⟩) = t x := hr _
    have h5 (i : ι) : r ⟨t x, x, rfl⟩ ∈ U i ↔ x ∈ U i := by
      simpa [t] using Finset.ext_iff.1 h4 i
    refine le_trans (le_of_eq ?_) h3
    simp [vecMul, dotProduct, load, sum_filter, h5]
  · refine (h2 i).trans (le_of_eq ?_)
    rw [mass_sum_single]
    simp [mulVec, dotProduct, sum_filter]

/-- **From weights on the sets to weights on the points.** If for all probability vectors on the
finite family `U i` some point has load at least `β`, then there are finitely supported probability
weights on the points for which every `U i` has weight at least `β`. -/
theorem exists_forall_le_mass [Fintype ι] [Nonempty X] {β : ℝ}
    (h : ∀ y ∈ probVectors ι, ∃ x, β ≤ load U y x) :
    ∃ w : X →₀ ℝ, 0 ≤ w ∧ mass w Set.univ = 1 ∧ ∀ i, β ≤ mass w (U i) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · obtain ⟨x⟩ := ‹Nonempty X›
    refine ⟨Finsupp.single x 1, Finsupp.single_nonneg.2 zero_le_one, ?_, fun i => hι.elim i⟩
    classical
    simp [mass_univ]
  · obtain ⟨v, a, ha, w, hw, hw1, h1, h2⟩ := exists_value U
    obtain ⟨x, hx⟩ := h a ha
    exact ⟨w, hw, hw1, fun i => hx.trans ((h1 x).trans (h2 i))⟩

/-! ### Duality -/

/-- **Weak duality**: the total weight of a fractional matching is at most the total weight of a
fractional transversal. -/
theorem IsFractionalMatching.sum_le [Fintype ι] {y : ι → ℝ} {w : X →₀ ℝ}
    (hy : IsFractionalMatching U y) (hw : IsFractionalTransversal U w) :
    ∑ i, y i ≤ mass w Set.univ := by
  classical
  calc ∑ i, y i ≤ ∑ i, y i * mass w (U i) :=
        sum_le_sum fun i _ => le_mul_of_one_le_right (hy.1 i) (hw.2 i)
    _ = ∑ x ∈ w.support, load U y x * w x := by
        simp only [mass, load, sum_filter, mul_sum, sum_mul]
        rw [sum_comm]
        refine sum_congr rfl fun x _ => sum_congr rfl fun i _ => ?_
        split_ifs <;> simp
    _ ≤ ∑ x ∈ w.support, w x :=
        sum_le_sum fun x _ => mul_le_of_le_one_left (hw.1 x) (hy.2 x)
    _ = _ := (mass_univ w).symm

theorem mass_smul {c : ℝ} (hc : c ≠ 0) (w : X →₀ ℝ) (S : Set X) :
    mass (c • w) S = c * mass w S := by
  classical
  rw [mass, mass, Finsupp.support_smul_eq hc, mul_sum]
  rfl

/-- **Duality of fractional transversals and fractional matchings.** For a finite family of nonempty
sets there are a fractional transversal and a fractional matching of the same total weight. -/
theorem exists_isFractionalTransversal_isFractionalMatching [Fintype ι] (hU : ∀ i, (U i).Nonempty) :
    ∃ (w : X →₀ ℝ) (y : ι → ℝ), IsFractionalTransversal U w ∧ IsFractionalMatching U y ∧
      mass w Set.univ = ∑ i, y i := by
  classical
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · exact ⟨0, 0, ⟨le_rfl, fun i => hι.elim i⟩, ⟨le_rfl, fun x => by simp [load]⟩, by simp [mass]⟩
  have : Nonempty X := ⟨(hU i₀).some⟩
  have : Nonempty ι := ⟨i₀⟩
  obtain ⟨v, a, ha, w, hw, hw1, h1, h2⟩ := exists_value U
  have hv : 0 < v := by
    obtain ⟨i, -, hi⟩ : ∃ i ∈ univ, 0 < a i := by
      by_contra! h
      have := sum_nonpos h
      rw [ha.2] at this
      linarith
    obtain ⟨x, hx⟩ := hU i
    exact hi.trans_le ((single_le_sum (f := a) (fun i _ => ha.1 i)
      (mem_filter.2 ⟨mem_univ i, hx⟩)).trans (h1 x))
  refine ⟨v⁻¹ • w, v⁻¹ • a, ⟨smul_nonneg (inv_nonneg.2 hv.le) hw, fun i => ?_⟩,
    ⟨smul_nonneg (inv_nonneg.2 hv.le) ha.1, fun x => ?_⟩, ?_⟩
  · rw [mass_smul (inv_ne_zero hv.ne'), inv_mul_eq_div, one_le_div hv]
    exact h2 i
  · have : load U (v⁻¹ • a) x = v⁻¹ * load U a x := by simp [load, mul_sum]
    rw [this, inv_mul_eq_div, div_le_one hv]
    exact h1 x
  · rw [mass_smul (inv_ne_zero hv.ne'), hw1]
    simp [← mul_sum, ha.2]

/-- **The fractional transversal number is the fractional matching number**, for a finite family of
nonempty sets. -/
theorem fractionalTransversalNumber_eq [Fintype ι] (hU : ∀ i, (U i).Nonempty) :
    fractionalTransversalNumber U = fractionalMatchingNumber U := by
  obtain ⟨w, y, hw, hy, hwy⟩ := exists_isFractionalTransversal_isFractionalMatching hU
  have h1 : IsLeast {t | ∃ w : X →₀ ℝ, IsFractionalTransversal U w ∧ mass w Set.univ = t}
      (mass w Set.univ) := ⟨⟨w, hw, rfl⟩, by
    rintro _ ⟨w', hw', rfl⟩
    exact hwy.trans_le (hy.sum_le hw')⟩
  have h2 : IsGreatest {t | ∃ y : ι → ℝ, IsFractionalMatching U y ∧ ∑ i, y i = t}
      (∑ i, y i) := ⟨⟨y, hy, rfl⟩, by
    rintro _ ⟨y', hy', rfl⟩
    exact (hy'.sum_le hw).trans_eq hwy⟩
  exact h1.csInf_eq.trans (hwy.trans h2.csSup_eq.symm)

end TopComb.Piercing
