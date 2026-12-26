module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import TopComb.Arrangement.Zaslavsky.Regions
public import Mathlib.Data.Nat.Choose.Sum

/-!
# Graphic arrangements and the braid arrangement

For a finite family `e` of pairs of elements of a finite set `W`, the hyperplanes `x a = x b`, for
the pairs `(a, b)` of the family, form a central arrangement in `K ^ W`. For the edges of a graph
this is the graphic arrangement, and for all pairs it is the braid arrangement.

## Main results

* `AffineArrangement.eval_charPoly_pairForm`: the value of the characteristic polynomial at a
  natural number `q` is the number of maps `c : W → Fin q` with `c a ≠ c b` for all pairs `(a, b)`.
* `AffineArrangement.eval_charPoly_graphForm`: **the characteristic polynomial of a graphic
  arrangement is the chromatic polynomial**: its value at `q` is the number of proper colorings of
  the graph with `q` colors.
* `AffineArrangement.charPoly_braidForm`: **the characteristic polynomial of the braid arrangement
  is `t (t - 1) ⋯ (t - n + 1)`**.
* `AffineArrangement.ncard_regions_braidForm`: **the braid arrangement has `n!` regions**.

## References

* T. Zaslavsky, *Facing up to arrangements: face-count formulas for partitions of space by
  hyperplanes*, Mem. Amer. Math. Soc. 1 (1975), no. 154.
* R. P. Stanley, *An introduction to hyperplane arrangements*, in: Geometric combinatorics, IAS/Park
  City Math. Ser. 13 (2007), 389–496.
-/

@[expose] public section

open Module Polynomial

namespace TopComb.AffineArrangement

variable {ι W : Type*} (K : Type*) [Field K]

/-- The affine form `x ↦ x a - x b` on `K ^ W` for a pair `(a, b)`. -/
def pairForm (e : ι → W × W) (i : ι) : (W → K) →ᵃ[K] K :=
  (LinearMap.proj (R := K) (φ := fun _ : W => K) (e i).1 - LinearMap.proj (e i).2).toAffineMap

variable {K} {e : ι → W × W}

@[simp] theorem pairForm_apply {i : ι} {x : W → K} :
    pairForm K e i x = x (e i).1 - x (e i).2 := rfl

@[simp] theorem linear_pairForm_apply {i : ι} {x : W → K} :
    (pairForm K e i).linear x = x (e i).1 - x (e i).2 := rfl

/-- The relation on `W` that is given by a set of pairs. -/
def pairRel (e : ι → W × W) (t : Finset ι) (a b : W) : Prop := ∃ i ∈ t, e i = (a, b)

/-- The functions that are constant on the pairs in `t` are the functions on the quotient. -/
def quotPairRelEquiv (e : ι → W × W) (t : Finset ι) (α : Type*) :
    (Quot (pairRel e t) → α) ≃ {c : W → α // ∀ i ∈ t, c (e i).1 = c (e i).2} where
  toFun g := ⟨fun a => g (Quot.mk _ a), fun i hi => congrArg g (Quot.sound ⟨i, hi, rfl⟩)⟩
  invFun c := Quot.lift c.1 fun a b ⟨i, hi, h⟩ => by
    have := c.2 i hi
    rwa [h] at this
  left_inv g := funext fun q => Quot.inductionOn q fun _ => rfl
  right_inv _ := rfl

variable [Fintype W]

theorem finrank_flat_pairForm (t : Finset ι) :
    finrank K (flat (pairForm K e) ⊤ t).direction = Nat.card (Quot (pairRel e t)) := by
  classical
  have h0 : (0 : W → K) ∈ flat (pairForm K e) ⊤ t := by simp
  have : Fintype (Quot (pairRel e t)) := Fintype.ofFinite _
  let g : (Quot (pairRel e t) → K) →ₗ[K] W → K := LinearMap.funLeft K K (Quot.mk _)
  have hg : Function.Injective g :=
    LinearMap.funLeft_injective_of_surjective K K _ Quot.mk_surjective
  have h : (flat (pairForm K e) ⊤ t).direction = LinearMap.range g := by
    ext v
    rw [mem_direction_flat h0, LinearMap.mem_range]
    simp only [AffineSubspace.direction_top, Submodule.mem_top, true_and, linear_pairForm_apply,
      sub_eq_zero]
    constructor
    · intro hv
      exact ⟨(quotPairRelEquiv e t K).symm ⟨v, hv⟩, rfl⟩
    · rintro ⟨w, rfl⟩
      exact (quotPairRelEquiv e t K w).2
  rw [h, LinearMap.finrank_range_of_inj hg, finrank_fintype_fun_eq_card, Nat.card_eq_fintype_card]

variable [Fintype ι]

/-- **The values of the characteristic polynomial** of the arrangement of the hyperplanes
`x a = x b`, for a family of pairs `(a, b)`: for a natural number `q` the value is the number of
maps to a set with `q` elements that have different values at the two elements of each pair. -/
theorem eval_charPoly_pairForm (q : ℕ) : (charPoly (pairForm K e)).eval (q : ℤ) =
    Nat.card {c : W → Fin q // ∀ i, c (e i).1 ≠ c (e i).2} := by
  classical
  have h : ∀ t : Finset ι, (if (flat (pairForm K e) ⊤ t : Set (W → K)).Nonempty then
      (-1) ^ t.card * X ^ finrank K (flat (pairForm K e) ⊤ t).direction
      else 0 : ℤ[X]).eval (q : ℤ) =
        ∑ c : W → Fin q, if ∀ i ∈ t, c (e i).1 = c (e i).2 then (-1) ^ t.card else 0 := by
    intro t
    have h0 : (flat (pairForm K e) ⊤ t : Set (W → K)).Nonempty := ⟨0, by simp⟩
    have h1 : Nat.card {c : W → Fin q // ∀ i ∈ t, c (e i).1 = c (e i).2} =
        q ^ Nat.card (Quot (pairRel e t)) := by
      rw [← Nat.card_congr (quotPairRelEquiv e t (Fin q)), Nat.card_fun, Nat.card_fin]
    rw [ite_eq_left h0, finrank_flat_pairForm, ← Finset.sum_filter, Finset.sum_const,
      ← Fintype.card_subtype, ← Nat.card_eq_fintype_card, h1]
    simp [mul_comm]
  rw [charPoly, charPolyOn, eval_finsetSum, Finset.sum_congr rfl fun t _ => h t, Finset.sum_comm]
  have h2 : ∀ c : W → Fin q, (∑ t ∈ (Finset.univ : Finset ι).powerset,
      if ∀ i ∈ t, c (e i).1 = c (e i).2 then (-1 : ℤ) ^ t.card else 0) =
        if ∀ i, c (e i).1 ≠ c (e i).2 then 1 else 0 := by
    intro c
    rw [← Finset.sum_filter]
    have h3 : (Finset.univ : Finset ι).powerset.filter (fun t => ∀ i ∈ t, c (e i).1 = c (e i).2) =
        (Finset.univ.filter fun i => c (e i).1 = c (e i).2).powerset := by
      ext t
      simp [Finset.subset_iff]
    rw [h3, Finset.sum_powerset_neg_one_pow_card]
    simp [Finset.filter_eq_empty_iff]
  rw [Finset.sum_congr rfl fun c _ => h2 c, Finset.sum_boole, Nat.card_eq_fintype_card,
    Fintype.card_subtype]

/-! ### Graphs -/

/-- The family of the edges of a graph on a linearly ordered set, as pairs `(a, b)` with `a < b`. -/
def edgePairs [LinearOrder W] (G : SimpleGraph W) :
    {p : W × W // p.1 < p.2 ∧ G.Adj p.1 p.2} → W × W := Subtype.val

/-- **The characteristic polynomial of a graphic arrangement is the chromatic polynomial** (compare
R. P. Stanley, *An introduction to hyperplane arrangements*, 2007): the value at `q` is the number
of proper colorings of the graph with `q` colors. -/
theorem eval_charPoly_graphForm [LinearOrder W] (G : SimpleGraph W)
    [Fintype {p : W × W // p.1 < p.2 ∧ G.Adj p.1 p.2}] (q : ℕ) :
    (charPoly (pairForm K (edgePairs G))).eval (q : ℤ) = Nat.card (G.Coloring (Fin q)) := by
  rw [eval_charPoly_pairForm]
  congr 1
  refine Nat.card_congr ⟨fun c => SimpleGraph.Coloring.mk c.1 fun {a b} h => ?_,
    fun c => ⟨c, fun p => c.valid p.2.2⟩, fun _ => rfl, fun _ => rfl⟩
  rcases lt_trichotomy a b with h1 | h1 | h1
  · exact c.2 ⟨(a, b), h1, h⟩
  · exact absurd h1 h.ne
  · exact (c.2 ⟨(b, a), h1, h.symm⟩).symm

/-! ### The braid arrangement -/

section Braid

variable [LinearOrder W]

/-- The forms of **the braid arrangement**: the hyperplanes `x a = x b` for `a < b`. -/
def braidPairs (W : Type*) [LinearOrder W] : {p : W × W // p.1 < p.2} → W × W := Subtype.val

/-- **The characteristic polynomial of the braid arrangement** in `K ^ n` is
`t (t - 1) ⋯ (t - n + 1)`. -/
theorem charPoly_braidForm : charPoly (pairForm K (braidPairs W)) =
    descPochhammer ℤ (Fintype.card W) := by
  refine eq_of_infinite_eval_eq _ _ ((Set.infinite_range_of_injective
    (Nat.cast_injective (R := ℤ))).mono ?_)
  rintro _ ⟨q, rfl⟩
  change eval _ _ = eval _ _
  rw [eval_charPoly_pairForm, descPochhammer_eval_eq_descFactorial]
  have h : Nat.card {c : W → Fin q // ∀ p : {p : W × W // p.1 < p.2},
      c (braidPairs W p).1 ≠ c (braidPairs W p).2} = Nat.card (W ↪ Fin q) := by
    refine Nat.card_congr ⟨fun c => ⟨c.1, fun a b h => ?_⟩,
      fun c => ⟨c, fun p h => p.2.ne (c.injective h)⟩, fun _ => rfl, fun _ => rfl⟩
    rcases lt_trichotomy a b with h1 | h1 | h1
    · exact absurd h (c.2 ⟨(a, b), h1⟩)
    · exact h1
    · exact absurd h.symm (c.2 ⟨(b, a), h1⟩)
  rw [h, Nat.card_eq_fintype_card, Fintype.card_embedding_eq, Fintype.card_fin]

variable [LinearOrder K] [IsStrictOrderedRing K]

/-- **The braid arrangement in dimension `n` has `n!` regions.** -/
theorem ncard_regions_braidForm :
    (regions (pairForm K (braidPairs W))).ncard = (Fintype.card W).factorial := by
  rw [ncard_regions_eq_natAbs, charPoly_braidForm]
  generalize Fintype.card W = n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [descPochhammer_succ_eval, Int.natAbs_mul, ih, Nat.factorial_succ, mul_comm]
    congr 1
    omega

end Braid

end TopComb.AffineArrangement
