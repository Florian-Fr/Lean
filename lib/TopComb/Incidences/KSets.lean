module

public import TopComb.Incidences.ErdosSzekeres
public import TopComb.Incidences.KEdgeChains
public import TopComb.Incidences.StraightLine
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-!
# The bound of Dey for k-sets

Let `X` be a set of `n` points in the plane, no three of them on a line. A *`k`-set* of `X` is a
subset with `k` elements that is cut off by a line. A *directed `k`-edge* is an ordered pair of
different points of `X` such that exactly `k` points of `X` lie to the left of the directed line
through them.

* `TopComb.Incidences.card_kEdge_pow_three_le`: there are at most `4 (k + 1)^(1/3) n` pairs of
  points with exactly `k` points below the line through them, for points with different first
  coordinates.
* `TopComb.Incidences.card_directedKEdges_le`: there are at most `8 (k + 1)^(1/3) n` directed
  `k`-edges. For `n = 2 k + 2` this is a bound for twice the number of *halving lines*.
* `TopComb.Incidences.card_kSets_le`: **the theorem of T. K. Dey**: there are at most `8 k^(1/3) n`
  different `k`-sets, `1 ≤ k < n`.

## The proof

The `k`-edges are the edges of a graph that is drawn with straight edges. By
`TopComb.Incidences.card_crossing_kEdges_le` at most `(k + 1) (n - k - 1)` pairs of its edges cross,
and the crossing lemma gives the bound for the number of edges. A `k`-set `A` determines a directed
`(k - 1)`-edge from a point `a` of `A` to a point `b` outside: the line through `a` and `b` has the
points of `A \ {a}` on the left, and the other points of `X` on the right.

## References

* T. K. Dey, *Improved bounds for planar k-sets and related problems*, Discrete Comput. Geom. 19
  (1998), 373–382.
-/

noncomputable section

open Finset

namespace TopComb.Incidences

/-- The plane. -/
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-! ### The graph of the `k`-edges -/

section Graph

variable {V : Type*} [Fintype V] {x y : V → ℝ} {k : ℕ}

/-- The graph of the `k`-edges. -/
def kEdgeGraph (x y : V → ℝ) (k : ℕ) : SimpleGraph V where
  Adj p q := IsKEdge x y k (p, q) ∨ IsKEdge x y k (q, p)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => (h.elim (fun h => h.1) fun h => h.1).false⟩

/-- A `k`-edge as an edge of the graph. -/
def KEdge.toEdge (e : KEdge x y k) : (kEdgeGraph x y k).edgeSet :=
  ⟨s(e.1.1, e.1.2), Or.inl e.2⟩

theorem KEdge.toEdge_bijective :
    Function.Bijective (KEdge.toEdge : KEdge x y k → (kEdgeGraph x y k).edgeSet) := by
  constructor
  · intro e f hef
    rcases Sym2.eq_iff.1 (congrArg Subtype.val hef) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Subtype.ext (Prod.ext h1 h2)
    · have h3 := e.lt
      rw [h1, h2] at h3
      exact (lt_asymm h3 f.lt).elim
  · rintro ⟨z, hz⟩
    induction z using Sym2.ind with | _ p q => ?_
    rcases hz with hz | hz
    · exact ⟨⟨(p, q), hz⟩, rfl⟩
    · exact ⟨⟨(q, p), hz⟩, Subtype.ext Sym2.eq_swap⟩

/-- The points on the open segment of a `k`-edge. -/
theorem KEdge.mem_openSegment (e : KEdge x y k) {w : ℝ²}
    (hw : w ∈ openSegment ℝ (!₂[x e.1.1, y e.1.1] : ℝ²) !₂[x e.1.2, y e.1.2]) :
    w 0 ∈ Set.Ioo (x e.1.1) (x e.1.2) ∧ e.line (w 0) = w 1 := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hw
  have h0 : (a • (!₂[x e.1.1, y e.1.1] : ℝ²) + b • !₂[x e.1.2, y e.1.2]) 0 =
      a * x e.1.1 + b * x e.1.2 := by simp
  have h1 : (a • (!₂[x e.1.1, y e.1.1] : ℝ²) + b • !₂[x e.1.2, y e.1.2]) 1 =
      a * y e.1.1 + b * y e.1.2 := by simp
  obtain rfl : a = 1 - b := by linarith
  have h2 := e.lt
  have h3 : e.slope * (x e.1.2 - x e.1.1) = y e.1.2 - y e.1.1 := edgeSlope_mul e.lt.ne
  rw [h0, h1]
  refine ⟨⟨by nlinarith, by nlinarith⟩, ?_⟩
  rw [e.line_eq_left]
  linear_combination b * h3

variable (h : InGeneralPosition x y)
include h

omit [Fintype V] in
theorem InGeneralPosition.point_injective :
    Function.Injective fun v => (!₂[x v, y v] : ℝ²) := fun _ _ hab =>
  h.injective (congrArg (fun w : ℝ² => w 0) hab)

theorem InGeneralPosition.avoidsVertices :
    AvoidsVertices (kEdgeGraph x y k) fun v => (!₂[x v, y v] : ℝ²) := by
  have key (e : KEdge x y k) (c : V) (hc : (!₂[x c, y c] : ℝ²) ∈
      openSegment ℝ (!₂[x e.1.1, y e.1.1] : ℝ²) !₂[x e.1.2, y e.1.2]) : False := by
    obtain ⟨h1, h2⟩ := e.mem_openSegment hc
    have h1 : x c ∈ Set.Ioo (x e.1.1) (x e.1.2) := h1
    rcases h.eq_or_eq (fun h' => e.lt.ne (by rw [h'])) h2 with h3 | h3
    · exact h1.1.ne (by rw [h3])
    · exact h1.2.ne (by rw [h3])
  rintro _ _ c (hab | hab) hc
  · exact key ⟨_, hab⟩ c hc
  · rw [openSegment_symm] at hc
    exact key ⟨_, hab⟩ c hc

/-- **Crossing pairs of `k`-edges** in the drawing with straight edges. -/
theorem ncard_crossingPairs_kEdgeGraph_le :
    (segmentDrawing (kEdgeGraph x y k) _ h.point_injective h.avoidsVertices).crossingPairs.ncard ≤
      (k + 1) * (Fintype.card V - 1 - k) := by
  classical
  have := Fintype.ofFinite (KEdge x y k)
  set Z : Finset (KEdge x y k × KEdge x y k) := {p | p.1.Cross p.2} with hZ
  let φ : KEdge x y k × KEdge x y k → Sym2 (kEdgeGraph x y k).edgeSet := fun p =>
    s(p.1.toEdge, p.2.toEdge)
  have hswap {p : KEdge x y k × KEdge x y k} (hp : p ∈ Z) : p.swap ∈ Z := by
    obtain ⟨hne, t, h1, h2, h3⟩ := (mem_filter.1 hp).2
    exact mem_filter.2 ⟨mem_univ _, hne.symm, t, h2, h1, h3.symm⟩
  have h1 : 2 * #(Z.image φ) ≤ #Z := by
    refine mul_card_image_le_card Z 2 fun z hz => ?_
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hz
    have hne : p ≠ p.swap := fun h' => (mem_filter.1 hp).2.1 (congrArg Prod.fst h')
    rw [← card_pair hne]
    refine card_le_card (insert_subset (mem_filter.2 ⟨hp, rfl⟩) (singleton_subset_iff.2 ?_))
    exact mem_filter.2 ⟨hswap hp, Sym2.eq_swap⟩
  have h2 : (segmentDrawing (kEdgeGraph x y k) _ h.point_injective
      h.avoidsVertices).crossingPairs ⊆ Z.image φ := by
    intro z hz
    induction z using Sym2.ind with | _ e f => ?_
    obtain ⟨e, rfl⟩ := KEdge.toEdge_bijective.2 e
    obtain ⟨f, rfl⟩ := KEdge.toEdge_bijective.2 f
    obtain ⟨hne, w, hw, hw'⟩ := hz
    rw [interior_segmentDrawing (a := e.1.1) (b := e.1.2) rfl] at hw
    rw [interior_segmentDrawing (a := f.1.1) (b := f.1.2) rfl] at hw'
    obtain ⟨h3, h4⟩ := e.mem_openSegment hw
    obtain ⟨h5, h6⟩ := f.mem_openSegment hw'
    exact mem_coe.2 (mem_image.2 ⟨(e, f), mem_filter.2 ⟨mem_univ _,
      fun h' => hne (congrArg KEdge.toEdge h'), w 0, h3, h5, h4.trans h6.symm⟩, rfl⟩)
  have h3 := Set.ncard_le_ncard h2 (finite_toSet _)
  rw [Set.ncard_coe_finset] at h3
  have h4 := card_crossing_kEdges_le h (k := k)
  rw [← hZ] at h4
  omega

/-- **The number of `k`-edges** (T. K. Dey, *Improved bounds for planar k-sets and related
problems*, 1998): at most `4 (k + 1)^(1/3) n` pairs among `n` points in general position with
different first coordinates have exactly `k` points below the line through them. -/
theorem card_kEdge_pow_three_le :
    Nat.card (KEdge x y k) ^ 3 ≤ 64 * (k + 1) * Fintype.card V ^ 3 := by
  have hc : Nat.card (KEdge x y k) = (kEdgeGraph x y k).edgeSet.ncard := by
    rw [← Nat.card_coe_set_eq]
    exact Nat.card_congr (Equiv.ofBijective _ KEdge.toEdge_bijective)
  rw [hc]
  rcases le_or_gt (4 * Nat.card V) (kEdgeGraph x y k).edgeSet.ncard with h1 | h1
  · refine (card_edgeSet_pow_three_le_segmentDrawing (hp := h.point_injective)
      (hv := h.avoidsVertices) h1).trans ?_
    rw [Nat.card_eq_fintype_card]
    calc _ ≤ 64 * Fintype.card V ^ 2 * ((k + 1) * Fintype.card V) :=
          Nat.mul_le_mul_left _ ((ncard_crossingPairs_kEdgeGraph_le h).trans
            (Nat.mul_le_mul_left _ (by omega)))
      _ = _ := by ring
  · rw [Nat.card_eq_fintype_card] at h1
    calc _ ≤ (4 * Fintype.card V) ^ 3 := Nat.pow_le_pow_left h1.le 3
      _ = 64 * 1 * Fintype.card V ^ 3 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))

end Graph

/-! ### Directed `k`-edges of a set of points -/

/-- Twice the signed area of the triangle `p q r`. It is positive if and only if `r` lies to the
left of the directed line from `p` to `q`. -/
def signedArea (p q r : ℝ²) : ℝ :=
  (q 0 - p 0) * (r 1 - p 1) - (q 1 - p 1) * (r 0 - p 0)

/-- **The directed `k`-edges** of a finite set `X`: the pairs of different points `p`, `q` such that
exactly `k` points of `X` lie to the left of the directed line from `p` to `q`. -/
def directedKEdges (X : Finset ℝ²) (k : ℕ) : Finset (ℝ² × ℝ²) :=
  open scoped Classical in {e ∈ X ×ˢ X | e.1 ≠ e.2 ∧ #{r ∈ X | 0 < signedArea e.1 e.2 r} = k}

/-- **The `k`-sets** of a finite set `X`: the subsets with `k` elements that are cut off by a line.
-/
def kSets (X : Finset ℝ²) (k : ℕ) : Finset (Finset ℝ²) :=
  open scoped Classical in
  {A ∈ X.powersetCard k | ∃ (f : ℝ² →ₗ[ℝ] ℝ) (c : ℝ), A = {x ∈ X | f x < c}}

theorem collinear_of_signedArea_eq_zero {p q r : ℝ²} (hpq : p ≠ q) (h : signedArea p q r = 0) :
    Collinear ℝ {p, q, r} := by
  have key (t : ℝ) (ht : ∀ i, r i - p i = t * (q i - p i)) : Collinear ℝ {p, q, r} := by
    rw [collinear_iff_of_mem (p₀ := p) (by simp)]
    refine ⟨q - p, ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq, vadd_eq_add]
    refine ⟨⟨0, by simp⟩, ⟨1, by simp⟩, t, ?_⟩
    ext i
    have := ht i
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    linarith
  unfold signedArea at h
  by_cases h0 : q 0 - p 0 = 0
  · have h1 : q 1 - p 1 ≠ 0 := by
      intro h1
      refine hpq ?_
      ext i
      fin_cases i
      · exact (sub_eq_zero.1 h0).symm
      · exact (sub_eq_zero.1 h1).symm
    refine key ((r 1 - p 1) / (q 1 - p 1)) fun i => ?_
    fin_cases i
    · change r 0 - p 0 = _ * (q 0 - p 0)
      rw [h0, mul_zero]
      rw [h0, zero_mul, zero_sub, neg_eq_zero] at h
      exact (mul_eq_zero.1 h).resolve_left h1
    · exact (div_mul_cancel₀ _ h1).symm
  · refine key ((r 0 - p 0) / (q 0 - p 0)) fun i => ?_
    fin_cases i
    · exact (div_mul_cancel₀ _ h0).symm
    · change r 1 - p 1 = _ * (q 1 - p 1)
      field_simp
      linarith

variable {X : Finset ℝ²}

/-- **The number of directed `k`-edges** (T. K. Dey, *Improved bounds for planar k-sets and related
problems*, 1998), without roots. -/
theorem card_directedKEdges_pow_three_le
    (hX : ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, x ≠ y → x ≠ z → y ≠ z → ¬ Collinear ℝ {x, y, z}) (k : ℕ) :
    #(directedKEdges X k) ^ 3 ≤ 512 * (k + 1) * #X ^ 3 := by
  classical
  obtain ⟨c, hc⟩ := exists_injOn_add_mul X
  -- coordinates with different first coordinates
  let x : X → ℝ := fun v => v.1 0 + c * v.1 1
  let y : X → ℝ := fun v => v.1 1
  have hx : Function.Injective x := fun v w hvw => Subtype.ext (hc v.2 w.2 hvw)
  have harea (p q r : X) : (x q - x p) * (y r - y p) - (y q - y p) * (x r - x p) =
      signedArea p.1 q.1 r.1 := by
    simp only [x, y, signedArea]
    ring
  have hgen : InGeneralPosition x y := by
    refine ⟨hx, fun p q r hpq hrq hpr hs => ?_⟩
    refine hX q q.2 p p.2 r r.2 (fun h => hpq (Subtype.ext h.symm))
      (fun h => hrq (Subtype.ext h.symm)) (fun h => hpr (Subtype.ext h))
      (collinear_of_signedArea_eq_zero (fun h => hpq (Subtype.ext h.symm)) ?_)
    rw [← harea, ← edgeSlope_mul (y := y) (hx.ne hpq.symm),
      ← edgeSlope_mul (y := y) (hx.ne hrq.symm), hs]
    ring
  -- the points to the left of a line are the points above or below it
  have hcard {A : Finset X} {p q : X} (hA : ∀ r, r ∈ A ↔ 0 < signedArea p.1 q.1 r.1) :
      #A = #{r ∈ X | 0 < signedArea p.1 q.1 r} := by
    rw [← card_map (Function.Embedding.subtype _)]
    congr 1
    ext r
    simp only [mem_map, mem_filter, Function.Embedding.coe_subtype]
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact ⟨s.2, (hA s).1 hs⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨r, h1⟩, (hA _).2 h2, rfl⟩
  have hbelow {p q : X} (hpq : x p < x q) (r : X) :
      r ∈ pointsBelow x y p (edgeSlope x y p q) ↔ 0 < signedArea q.1 p.1 r.1 := by
    have h1 := edgeSlope_mul (y := y) hpq.ne
    have h2 : signedArea q.1 p.1 r.1 =
        (x q - x p) * (edgeSlope x y p q * (x r - x p) - (y r - y p)) := by
      rw [← harea]
      linear_combination (-(x r - x p)) * h1
    rw [mem_pointsBelow, h2, mul_pos_iff_of_pos_left (sub_pos.2 hpq), sub_pos]
  have habove {p q : X} (hpq : x p < x q) (r : X) :
      r ∈ pointsBelow x (fun v => -y v) p (edgeSlope x (fun v => -y v) p q) ↔
        0 < signedArea p.1 q.1 r.1 := by
    have h1 := edgeSlope_mul (y := y) hpq.ne
    have h2 : signedArea p.1 q.1 r.1 =
        (x q - x p) * ((y r - y p) - edgeSlope x y p q * (x r - x p)) := by
      rw [← harea]
      linear_combination (x r - x p) * h1
    rw [mem_pointsBelow, h2, mul_pos_iff_of_pos_left (sub_pos.2 hpq), sub_pos, edgeSlope_neg]
    constructor <;> intro h' <;> linarith
  have := Fintype.ofFinite (KEdge x y k)
  have := Fintype.ofFinite (KEdge x (fun v => -y v) k)
  have hsub : directedKEdges X k ⊆
      ((univ : Finset (KEdge x y k)).image fun e => ((e.1.2 : ℝ²), (e.1.1 : ℝ²))) ∪
      (univ : Finset (KEdge x (fun v => -y v) k)).image fun e => ((e.1.1 : ℝ²), (e.1.2 : ℝ²)) := by
    rintro ⟨p, q⟩ hpq
    obtain ⟨hpq, hne, hk⟩ := mem_filter.1 hpq
    obtain ⟨hp, hq⟩ := mem_product.1 hpq
    have hne' : (⟨p, hp⟩ : X) ≠ ⟨q, hq⟩ := fun h => hne (congrArg Subtype.val h)
    rcases (hx.ne hne').lt_or_gt with h1 | h1
    · exact mem_union_right _ (mem_image.2 ⟨⟨(⟨p, hp⟩, ⟨q, hq⟩), h1,
        (hcard (habove h1)).trans hk⟩, mem_univ _, rfl⟩)
    · exact mem_union_left _ (mem_image.2 ⟨⟨(⟨q, hq⟩, ⟨p, hp⟩), h1,
        (hcard (hbelow h1)).trans hk⟩, mem_univ _, rfl⟩)
  have h1 := card_kEdge_pow_three_le hgen (k := k)
  have h2 := card_kEdge_pow_three_le hgen.neg (k := k)
  have h3 := (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add card_image_le card_image_le))
  rw [card_univ, card_univ] at h3
  rw [Nat.card_eq_fintype_card, Fintype.card_coe] at h1 h2
  calc _ ≤ _ := Nat.pow_le_pow_left h3 3
    _ ≤ 2 ^ (3 - 1) * (_ ^ 3 + _ ^ 3) := add_pow_le (Nat.zero_le _) (Nat.zero_le _) 3
    _ ≤ 2 ^ (3 - 1) * (64 * (k + 1) * #X ^ 3 + 64 * (k + 1) * #X ^ 3) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add h1 h2)
    _ = _ := by ring

/-- Cube roots of a bound. -/
private theorem le_rpow_of_pow_three_le {a k n : ℕ} (h : a ^ 3 ≤ 512 * k * n ^ 3) :
    (a : ℝ) ≤ 8 * (k : ℝ) ^ (1 / 3 : ℝ) * n := by
  refine le_of_pow_le_pow_left₀ three_ne_zero (by positivity) ?_
  have h1 : ((k : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = k := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg k)]
    norm_num
  rw [mul_pow, mul_pow, h1]
  have : ((a ^ 3 : ℕ) : ℝ) ≤ ((512 * k * n ^ 3 : ℕ) : ℝ) := by exact_mod_cast h
  push_cast at this
  linarith

/-- **The number of directed `k`-edges** (T. K. Dey, *Improved bounds for planar k-sets and related
problems*, 1998). Let `X` be a set of `n` points in the plane, no three of them on a line. For at
most `8 (k + 1)^(1/3) n` ordered pairs of points of `X` exactly `k` points of `X` lie to the left of
the directed line through them. -/
theorem card_directedKEdges_le
    (hX : ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, x ≠ y → x ≠ z → y ≠ z → ¬ Collinear ℝ {x, y, z}) (k : ℕ) :
    (#(directedKEdges X k) : ℝ) ≤ 8 * ((k : ℝ) + 1) ^ (1 / 3 : ℝ) * #X := by
  have := le_rpow_of_pow_three_le (card_directedKEdges_pow_three_le hX k)
  push_cast at this
  exact this

/-- **A `k`-set determines a directed `(k - 1)`-edge**: a line that separates `A` from the other
points is turned until it contains a point `a` of `A` and a point `b` outside `A`, such that the
other points of `A` lie to the left and the other points of `X` to the right. -/
theorem card_kSets_le_card_directedKEdges
    (hX : ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, x ≠ y → x ≠ z → y ≠ z → ¬ Collinear ℝ {x, y, z}) {k : ℕ}
    (hk : 1 ≤ k) (hkX : k < #X) : #(kSets X k) ≤ #(directedKEdges X (k - 1)) := by
  classical
  refine (card_le_card (t := (directedKEdges X (k - 1)).image fun e =>
    insert e.1 {r ∈ X | 0 < signedArea e.1 e.2 r}) fun A hA => ?_).trans card_image_le
  obtain ⟨hA, f, c, hfc⟩ := mem_filter.1 hA
  obtain ⟨hAX, hAk⟩ := mem_powersetCard.1 hA
  have hsep {a b : ℝ²} (ha : a ∈ A) (hb : b ∈ X \ A) : f a < f b := by
    obtain ⟨hb, hb'⟩ := mem_sdiff.1 hb
    rw [hfc] at ha hb'
    exact (mem_filter.1 ha).2.trans_le (not_lt.1 fun h => hb' (mem_filter.2 ⟨hb, h⟩))
  have hne : (A ×ˢ (X \ A)).Nonempty := by
    refine Nonempty.product (card_pos.1 (by omega)) (card_pos.1 ?_)
    rw [card_sdiff_of_subset hAX]
    omega
  -- a coordinate system with first coordinate `f`
  let e : Fin 2 → ℝ² := fun i => EuclideanSpace.single i 1
  have hf (z : ℝ²) : f z = f (e 0) * z 0 + f (e 1) * z 1 := by
    have h1 : z = z 0 • e 0 + z 1 • e 1 := by
      ext i
      fin_cases i <;> simp [e]
    conv_lhs => rw [h1]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    ring
  let g : ℝ² → ℝ := fun z => -f (e 1) * z 0 + f (e 0) * z 1
  have harea (a b r : ℝ²) : (f b - f a) * (g r - g a) - (g b - g a) * (f r - f a) =
      (f (e 0) ^ 2 + f (e 1) ^ 2) * signedArea a b r := by
    rw [hf a, hf b, hf r]
    simp only [g, signedArea]
    ring
  -- the pair with the largest slope
  obtain ⟨⟨a, b⟩, hab, hmax⟩ := exists_max_image (A ×ˢ (X \ A))
    (fun q => (g q.2 - g q.1) / (f q.2 - f q.1)) hne
  obtain ⟨ha, hb⟩ := mem_product.1 hab
  obtain ⟨hbX, hbA⟩ := mem_sdiff.1 hb
  have hfab := hsep ha hb
  have hne : a ≠ b := fun h => hbA (h ▸ ha)
  have hpos : 0 < f (e 0) ^ 2 + f (e 1) ^ 2 := by
    by_contra! h
    have h0 : f (e 0) = 0 := by nlinarith [sq_nonneg (f (e 0)), sq_nonneg (f (e 1))]
    have h1 : f (e 1) = 0 := by nlinarith [sq_nonneg (f (e 0)), sq_nonneg (f (e 1))]
    rw [hf a, hf b, h0, h1] at hfab
    simp at hfab
  have hA' : insert a ({r ∈ X | 0 < signedArea a b r} : Finset ℝ²) = A := by
    ext r
    rw [mem_insert, mem_filter]
    constructor
    · rintro (rfl | ⟨hrX, hr⟩)
      · exact ha
      by_contra hrA
      have h1 := hmax (a, r) (mem_product.2 ⟨ha, mem_sdiff.2 ⟨hrX, hrA⟩⟩)
      have h2 := hsep ha (mem_sdiff.2 ⟨hrX, hrA⟩)
      dsimp only at h1
      rw [div_le_div_iff₀ (sub_pos.2 h2) (sub_pos.2 hfab)] at h1
      have h3 := harea a b r
      have h4 := mul_pos hpos hr
      linarith
    · intro hrA
      by_cases hra : r = a
      · exact Or.inl hra
      refine Or.inr ⟨hAX hrA, ?_⟩
      have h1 := hmax (r, b) (mem_product.2 ⟨hrA, hb⟩)
      have h2 := hsep hrA hb
      dsimp only at h1
      rw [div_le_div_iff₀ (sub_pos.2 h2) (sub_pos.2 hfab)] at h1
      have h3 := harea a b r
      have h4 : 0 ≤ signedArea a b r := by
        refine nonneg_of_mul_nonneg_right ?_ hpos
        rw [← h3]
        linarith
      refine lt_of_le_of_ne h4 fun h5 => ?_
      exact hX a (hAX ha) b hbX r (hAX hrA) hne (Ne.symm hra) (fun h => hbA (h ▸ hrA))
        (collinear_of_signedArea_eq_zero hne h5.symm)
  refine mem_image.2 ⟨(a, b), mem_filter.2 ⟨mem_product.2 ⟨hAX ha, hbX⟩, hne, ?_⟩, hA'⟩
  rw [← hA', card_insert_of_notMem (fun h => by
    have := (mem_filter.1 h).2
    simp [signedArea] at this)] at hAk
  dsimp only
  omega

/-- **The theorem of Dey** (*Improved bounds for planar k-sets and related problems*, 1998). Let `X`
be a set of `n` points in the plane, no three of them on a line, and let `1 ≤ k < n`. At most
`8 k^(1/3) n` subsets of `X` with `k` elements are cut off by a line. -/
theorem card_kSets_le
    (hX : ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, x ≠ y → x ≠ z → y ≠ z → ¬ Collinear ℝ {x, y, z}) {k : ℕ}
    (hk : 1 ≤ k) (hkX : k < #X) : (#(kSets X k) : ℝ) ≤ 8 * (k : ℝ) ^ (1 / 3 : ℝ) * #X := by
  have h1 := card_directedKEdges_pow_three_le hX (k - 1)
  rw [Nat.sub_add_cancel hk] at h1
  exact le_rpow_of_pow_three_le
    ((Nat.pow_le_pow_left (card_kSets_le_card_directedKEdges hX hk hkX) 3).trans h1)

end TopComb.Incidences
