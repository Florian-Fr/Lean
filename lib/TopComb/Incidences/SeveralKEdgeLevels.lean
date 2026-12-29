module

public import TopComb.Incidences.KSets

/-!
# The k-edges for several values of k

Let `n` points in the plane be given, no three of them on a line. For a finite set `K` of numbers
the `k`-edges with `k ∈ K` are counted together.

* `TopComb.Incidences.card_crossing_kEdges_kEdges_le`: at most `2 (k + 1) (n - l - 1)` pairs of a
  `k`-edge and an `l`-edge cross.
* `TopComb.Incidences.sum_card_kEdge_pow_three_le`: at most `4 (#K ∑ (k + 1))^(1/3) n` pairs of
  points have exactly `k` points below the line through them for some `k ∈ K`.
* `TopComb.Incidences.sum_card_directedKEdges_le`: **the number of directed `k`-edges with
  `k ∈ K`** is at most `8 (#K ∑ (k + 1))^(1/3) n`.

A convex chain of `k`-edges and a concave chain of `l`-edges have at most two crossings, and there
are at most `k + 1` chains of the first kind and `n - l - 1` chains of the second kind. The sum over
all `k` and `l` in `K` is a bound for the crossings of the graph of all these edges, and the
crossing lemma gives the bound for the number of edges. For larger sets `K` the result is better
than the sum of the bounds for the single values of `k`.

## References

* E. Welzl, *More on k-sets of finite sets in the plane*, Discrete Comput. Geom. 1 (1986), 95–100.
* T. K. Dey, *Improved bounds for planar k-sets and related problems*, Discrete Comput. Geom. 19
  (1998), 373–382.
* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Section 11.1, p. 270.
-/

@[expose] public section

noncomputable section

open Finset

namespace TopComb.Incidences

/-- The plane. -/
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {V : Type*} [Fintype V] {x y : V → ℝ} {k l : ℕ} {K : Finset ℕ}

/-! ### Crossings of k-edges and l-edges -/

/-- A `k`-edge and an `l`-edge *cross* if they have different ends and a common point over an
interior point of both. -/
def KEdge.Meets (e : KEdge x y k) (f : KEdge x y l) : Prop :=
  e.1 ≠ f.1 ∧ ∃ t, t ∈ Set.Ioo (x e.1.1) (x e.1.2) ∧ t ∈ Set.Ioo (x f.1.1) (x f.1.2) ∧
    e.line t = f.line t

omit [Fintype V] in
/-- An edge on the line of two points consists of these points. -/
private theorem pair_eq_of_line_eq (h : InGeneralPosition x y) {a b : V × V} (ha : x a.1 < x a.2)
    (hb : x b.1 < x b.2) (hab : ∀ t, edgeLine x y a.1 a.2 t = edgeLine x y b.1 b.2 t) : a = b := by
  have hne : a.1 ≠ a.2 := fun h' => ha.ne (congrArg x h')
  have h1 := h.eq_or_eq hne ((hab _).trans (edgeLine_left _ _))
  have h2 := h.eq_or_eq hne ((hab _).trans (edgeLine_right hb.ne))
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1, h2] at hb
  · exact absurd hb (lt_irrefl _)
  · exact Prod.ext h1.symm h2.symm
  · exact absurd hb ha.asymm
  · exact absurd hb (lt_irrefl _)

/-- Two functions of the form `t ↦ a t + b` with `u t₁ ≤ v t₁`, `u t₂ = v t₂` and `u t₃ ≤ v t₃` for
`t₁ < t₂ < t₃` are equal. -/
private theorem affine_eq {a b a' b' t₁ t₂ t₃ : ℝ} (h12 : t₁ < t₂) (h23 : t₂ < t₃)
    (h1 : a * t₁ + b ≤ a' * t₁ + b') (h2 : a * t₂ + b = a' * t₂ + b')
    (h3 : a * t₃ + b ≤ a' * t₃ + b') (t : ℝ) : a * t + b = a' * t + b' := by
  have h4 : a = a' := by
    refine le_antisymm (le_of_mul_le_mul_right ?_ (sub_pos.2 h23))
      (le_of_mul_le_mul_right ?_ (sub_pos.2 h12)) <;> linarith
  subst h4
  linarith

open scoped Classical in
/-- **Crossings of `k`-edges and `l`-edges**: for `n` points in general position at most
`2 (k + 1) (n - l - 1)` pairs of a `k`-edge and an `l`-edge cross. -/
theorem card_crossing_kEdges_kEdges_le (h : InGeneralPosition x y) (k l : ℕ)
    [Fintype (KEdge x y k)] [Fintype (KEdge x y l)] :
    #({p | p.1.Meets p.2} : Finset (KEdge x y k × KEdge x y l)) ≤
      2 * ((k + 1) * (Fintype.card V - 1 - l)) := by
  obtain ⟨c, A, hA, hc, hcc⟩ := exists_convex_chains h k
  obtain ⟨d, B, hB, hd, hdd⟩ := exists_concave_chains h l
  set Z : Finset (KEdge x y k × KEdge x y l) := {p | p.1.Meets p.2}
  have hτ (p : KEdge x y k × KEdge x y l) : ∃ t, p ∈ Z → t ∈ Set.Ioo (x p.1.1.1) (x p.1.1.2) ∧
      t ∈ Set.Ioo (x p.2.1.1) (x p.2.1.2) ∧ p.1.line t = p.2.line t := by
    by_cases hp : p ∈ Z
    · obtain ⟨-, t, ht⟩ := (mem_filter.1 hp).2
      exact ⟨t, fun _ => ht⟩
    · exact ⟨0, fun h' => absurd h' hp⟩
  choose τ hτ using hτ
  have hle : #(Z.image fun p => (c p.1, d p.2)) ≤ (k + 1) * (Fintype.card V - 1 - l) := by
    refine (card_le_card (t := A ×ˢ B) (image_subset_iff.2 fun p _ =>
      mem_product.2 ⟨hc _, hd _⟩)).trans ?_
    rw [card_product]
    exact Nat.mul_le_mul hA hB
  refine (card_le_mul_card_image Z 2 fun a _ => ?_).trans (Nat.mul_le_mul_left 2 hle)
  set W : Finset (KEdge x y k × KEdge x y l) := {p ∈ Z | (c p.1, d p.2) = a}
  -- the edges of the chains of `q` at the abscissa of the crossing `p`
  have hW {p q : KEdge x y k × KEdge x y l} (hp : p ∈ W) (hq : q ∈ W) :
      q.1.line (τ p) ≤ q.2.line (τ p) ∧ (τ p = τ q → p = q) := by
    obtain ⟨hp, hp'⟩ := mem_filter.1 hp
    obtain ⟨hq, hq'⟩ := mem_filter.1 hq
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hq'.trans hp'.symm)
    obtain ⟨h3, h4, h5⟩ := hτ p hp
    obtain ⟨h6, h7, -⟩ := hτ q hq
    refine ⟨((hcc _ _ h1 _ h3).1.trans_eq h5).trans (hdd _ _ h2 _ h4).1, fun h8 => ?_⟩
    rw [← h8] at h6 h7
    exact Prod.ext ((hcc _ _ h1 _ h3).2 h6).symm ((hdd _ _ h2 _ h4).2 h7).symm
  rcases W.eq_empty_or_nonempty with h0 | h0
  · simp [h0]
  obtain ⟨p₁, h1, hmin⟩ := exists_min_image W τ h0
  obtain ⟨p₂, h2, hmax⟩ := exists_max_image W τ h0
  refine (card_le_card (t := {p₁, p₂}) fun q hq => ?_).trans card_le_two
  by_contra hne
  simp only [mem_insert, mem_singleton, not_or] at hne
  have h3 : τ p₁ < τ q := (hmin q hq).lt_of_ne fun h' => hne.1 ((hW h1 hq).2 h').symm
  have h4 : τ q < τ p₂ := (hmax q hq).lt_of_ne fun h' => hne.2 ((hW hq h2).2 h')
  obtain ⟨hz, -⟩ := mem_filter.1 hq
  have hform {m : ℕ} (e : KEdge x y m) (t : ℝ) :
      e.line t = e.slope * t + (y e.1.1 - e.slope * x e.1.1) := by
    rw [e.line_eq_left]
    ring
  refine (mem_filter.1 hz).2.1 (pair_eq_of_line_eq h q.1.lt q.2.lt fun t => ?_)
  have h5 := affine_eq h3 h4 (by simpa only [hform] using (hW h1 hq).1)
    (by simpa only [hform] using (hτ q hz).2.2) (by simpa only [hform] using (hW h2 hq).1) t
  rw [← hform, ← hform] at h5
  exact h5

/-! ### The graph of the k-edges for all k in a set -/

/-- The graph of the `k`-edges for all `k ∈ K`. -/
def kEdgesGraph (x y : V → ℝ) (K : Finset ℕ) : SimpleGraph V where
  Adj p q := ∃ k ∈ K, IsKEdge x y k (p, q) ∨ IsKEdge x y k (q, p)
  symm := ⟨fun _ _ ⟨k, hk, h⟩ => ⟨k, hk, h.symm⟩⟩
  loopless := ⟨fun _ ⟨_, _, h⟩ => (h.elim (fun h => h.1) fun h => h.1).false⟩

/-- A `k`-edge as an edge of the graph. -/
private def toEdge (e : Σ k : K, KEdge x y k) : (kEdgesGraph x y K).edgeSet :=
  ⟨s(e.2.1.1, e.2.1.2), e.1, e.1.2, Or.inl e.2.2⟩

private theorem toEdge_bijective :
    Function.Bijective (toEdge : (Σ k : K, KEdge x y k) → (kEdgesGraph x y K).edgeSet) := by
  constructor
  · rintro ⟨⟨k, hk⟩, e⟩ ⟨⟨l, hl⟩, f⟩ hef
    have h1 : e.1 = f.1 := by
      rcases Sym2.eq_iff.1 (congrArg Subtype.val hef) with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Prod.ext h1 h2
      · have h3 := e.lt
        dsimp only at h1 h2
        rw [h1, h2] at h3
        exact absurd h3 f.lt.asymm
    obtain rfl : k = l := (e.2.2.symm.trans (by rw [h1])).trans f.2.2
    obtain rfl : e = f := Subtype.ext h1
    rfl
  · rintro ⟨z, hz⟩
    induction z using Sym2.ind with | _ p q => ?_
    obtain ⟨k, hk, hz | hz⟩ := hz
    · exact ⟨⟨⟨k, hk⟩, ⟨(p, q), hz⟩⟩, rfl⟩
    · exact ⟨⟨⟨k, hk⟩, ⟨(q, p), hz⟩⟩, Subtype.ext Sym2.eq_swap⟩

omit [Fintype V] in
private theorem notMem_openSegment [Fintype V] (h : InGeneralPosition x y) (e : KEdge x y k)
    (c : V) : (!₂[x c, y c] : ℝ²) ∉
      openSegment ℝ (!₂[x e.1.1, y e.1.1] : ℝ²) !₂[x e.1.2, y e.1.2] := by
  intro hc
  obtain ⟨h1, h2⟩ := e.mem_openSegment hc
  have h1 : x c ∈ Set.Ioo (x e.1.1) (x e.1.2) := h1
  rcases h.eq_or_eq (fun h' => e.lt.ne (by rw [h'])) h2 with h3 | h3
  · exact h1.1.ne (by rw [h3])
  · exact h1.2.ne (by rw [h3])

private theorem avoidsVertices (h : InGeneralPosition x y) :
    AvoidsVertices (kEdgesGraph x y K) fun v => (!₂[x v, y v] : ℝ²) := by
  rintro p q c ⟨k, -, hab | hab⟩ hc
  · exact notMem_openSegment h ⟨_, hab⟩ c hc
  · rw [openSegment_symm] at hc
    exact notMem_openSegment h ⟨_, hab⟩ c hc

/-- The crossings in the drawing of the graph with straight edges. -/
private theorem ncard_crossingPairs_le (h : InGeneralPosition x y) :
    (segmentDrawing (kEdgesGraph x y K) _ h.point_injective (avoidsVertices h)).crossingPairs.ncard
      ≤ #K * (∑ k ∈ K, (k + 1)) * Fintype.card V := by
  classical
  have := fun k => Fintype.ofFinite (KEdge x y k)
  let S := Σ k : K, KEdge x y k
  let Z : Finset (S × S) := {p | p.1.2.Meets p.2.2}
  let φ : S × S → Sym2 (kEdgesGraph x y K).edgeSet := fun p => s(toEdge p.1, toEdge p.2)
  have h1 : 2 * #(Z.image φ) ≤ #Z := by
    refine mul_card_image_le_card Z 2 fun z hz => ?_
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hz
    obtain ⟨hne, t, h1, h2, h3⟩ := (mem_filter.1 hp).2
    have hne' : p ≠ p.swap := fun h' => hne (by
      have h4 : p.1 = p.2 := congrArg Prod.fst h'
      rw [h4])
    rw [← card_pair hne']
    refine card_le_card (insert_subset (mem_filter.2 ⟨hp, rfl⟩) (singleton_subset_iff.2 ?_))
    exact mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, hne.symm, t, h2, h1, h3.symm⟩, Sym2.eq_swap⟩
  have h2 : (segmentDrawing (kEdgesGraph x y K) _ h.point_injective
      (avoidsVertices h)).crossingPairs ⊆ Z.image φ := by
    intro z hz
    induction z using Sym2.ind with | _ e f => ?_
    obtain ⟨e, rfl⟩ := toEdge_bijective.2 e
    obtain ⟨f, rfl⟩ := toEdge_bijective.2 f
    obtain ⟨hne, w, hw, hw'⟩ := hz
    rw [interior_segmentDrawing (a := e.2.1.1) (b := e.2.1.2) rfl] at hw
    rw [interior_segmentDrawing (a := f.2.1.1) (b := f.2.1.2) rfl] at hw'
    obtain ⟨h3, h4⟩ := e.2.mem_openSegment hw
    obtain ⟨h5, h6⟩ := f.2.mem_openSegment hw'
    refine mem_coe.2 (mem_image.2 ⟨(e, f), mem_filter.2 ⟨mem_univ _,
      fun h' => hne (Subtype.ext ?_), w 0, h3, h5, h4.trans h6.symm⟩, rfl⟩)
    change s(e.2.1.1, e.2.1.2) = s(f.2.1.1, f.2.1.2)
    rw [h']
  have h3 := Set.ncard_le_ncard h2 (finite_toSet _)
  rw [Set.ncard_coe_finset] at h3
  -- the pairs with given `k` and `l`
  have h4 : #Z ≤ ∑ q : K × K, 2 * (((q.1 : ℕ) + 1) * Fintype.card V) := by
    rw [card_eq_sum_card_fiberwise (f := fun p : S × S => (p.1.1, p.2.1)) (t := univ)
      fun _ _ => mem_coe.2 (mem_univ _)]
    refine sum_le_sum fun ⟨k, l⟩ _ => ?_
    refine le_trans ?_ ((card_crossing_kEdges_kEdges_le h k l).trans
      (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ (by omega))))
    refine card_le_card_of_surjOn (fun p => (⟨k, p.1⟩, ⟨l, p.2⟩)) ?_
    rintro ⟨⟨k', e⟩, ⟨l', f⟩⟩ hef
    obtain ⟨h5, h6⟩ := mem_filter.1 (mem_coe.1 hef)
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h6
    exact ⟨(e, f), mem_coe.2 (mem_filter.2 ⟨mem_univ _, (mem_filter.1 h5).2⟩), rfl⟩
  have h5 : ∑ q : K × K, 2 * (((q.1 : ℕ) + 1) * Fintype.card V) =
      2 * (#K * (∑ k ∈ K, (k + 1)) * Fintype.card V) := by
    rw [Fintype.sum_prod_type]
    simp only [sum_const, card_univ, Fintype.card_coe, smul_eq_mul]
    rw [sum_coe_sort K fun k => #K * (2 * ((k + 1) * Fintype.card V)), ← mul_sum, ← mul_sum,
      ← sum_mul]
    ring
  omega

/-- **The number of `k`-edges for all `k ∈ K`**: at most `4 (#K ∑ (k + 1))^(1/3) n` pairs among `n`
points in general position with different first coordinates have exactly `k` points below the line
through them for some `k ∈ K`. -/
theorem sum_card_kEdge_pow_three_le (h : InGeneralPosition x y) (K : Finset ℕ) :
    (∑ k ∈ K, Nat.card (KEdge x y k)) ^ 3 ≤
      64 * (#K * ∑ k ∈ K, (k + 1)) * Fintype.card V ^ 3 := by
  have hc : ∑ k ∈ K, Nat.card (KEdge x y k) = (kEdgesGraph x y K).edgeSet.ncard := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_congr (Equiv.ofBijective _ toEdge_bijective),
      Nat.card_sigma, sum_coe_sort K fun k => Nat.card (KEdge x y k)]
  rcases K.eq_empty_or_nonempty with rfl | hK
  · simp
  have h2 : 1 ≤ #K * ∑ k ∈ K, (k + 1) :=
    Nat.mul_pos hK.card_pos (sum_pos (fun k _ => k.succ_pos) hK)
  rw [hc]
  rcases le_or_gt (4 * Nat.card V) (kEdgesGraph x y K).edgeSet.ncard with h1 | h1
  · refine (card_edgeSet_pow_three_le_segmentDrawing (hp := h.point_injective)
      (hv := avoidsVertices h) h1).trans ?_
    rw [Nat.card_eq_fintype_card]
    calc _ ≤ 64 * Fintype.card V ^ 2 * (#K * (∑ k ∈ K, (k + 1)) * Fintype.card V) :=
          Nat.mul_le_mul_left _ (ncard_crossingPairs_le h)
      _ = _ := by ring
  · rw [Nat.card_eq_fintype_card] at h1
    calc _ ≤ (4 * Fintype.card V) ^ 3 := Nat.pow_le_pow_left h1.le 3
      _ = 64 * 1 * Fintype.card V ^ 3 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h2)

/-! ### Directed k-edges -/

open scoped Classical in
/-- The points to the left of a directed line, for points `(x v, y v)` that are related to the
points `v` by a map that preserves areas. -/
private theorem card_pointsBelow_eq {X : Finset ℝ²} {x y : X → ℝ} {a b p q : X} {k : ℕ}
    (hab : x a < x b) (hk : #{r ∈ X | 0 < signedArea p.1 q.1 r} = k)
    (h : ∀ r : X, signedArea p.1 q.1 r.1 =
      (y b - y a) * (x r - x a) - (x b - x a) * (y r - y a)) : IsKEdge x y k (a, b) := by
  refine ⟨hab, Eq.trans ?_ hk⟩
  refine card_bij (fun r _ => r.1) (fun r hr => mem_filter.2 ⟨r.2, ?_⟩)
    (fun r _ s _ => Subtype.ext) fun r hr => ?_
  all_goals
    have h1 := edgeSlope_mul (y := y) hab.ne
    have h2 := sub_pos.2 hab
  · have h3 := mul_pos h2 (sub_pos.2 (mem_pointsBelow.1 hr))
    rw [h, ← h1]
    dsimp only at h3
    linarith
  · obtain ⟨hr, h3⟩ := mem_filter.1 hr
    refine ⟨⟨r, hr⟩, mem_pointsBelow.2 (sub_pos.1 (pos_of_mul_pos_right ?_ h2.le)), rfl⟩
    rw [h ⟨r, hr⟩, ← h1] at h3
    dsimp only
    linarith

/-- Coordinates for the points of `X` such that the directed `k`-edges are the pairs with `k` points
below and the pairs with `k` points above the line. -/
private theorem exists_coordinates {X : Finset ℝ²}
    (hX : ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, x ≠ y → x ≠ z → y ≠ z → ¬ Collinear ℝ {x, y, z}) :
    ∃ x y : X → ℝ, InGeneralPosition x y ∧ ∀ k, #(directedKEdges X k) ≤
      Nat.card (KEdge x y k) + Nat.card (KEdge x (fun v => -y v) k) := by
  classical
  obtain ⟨c, hc⟩ := exists_injOn_add_mul X
  let x : X → ℝ := fun v => v.1 0 + c * v.1 1
  let y : X → ℝ := fun v => v.1 1
  have hx : Function.Injective x := fun v w hvw => Subtype.ext (hc v.2 w.2 hvw)
  have harea (p q r : X) : signedArea p.1 q.1 r.1 =
      (x q - x p) * (y r - y p) - (y q - y p) * (x r - x p) := by
    simp only [x, y, signedArea]
    ring
  refine ⟨x, y, ⟨hx, fun p q r hpq hrq hpr hs => ?_⟩, fun k => ?_⟩
  · refine hX p p.2 q q.2 r r.2 (Subtype.coe_ne_coe.2 hpq) (Subtype.coe_ne_coe.2 hpr)
      (Subtype.coe_ne_coe.2 hrq.symm)
      (collinear_of_signedArea_eq_zero (Subtype.coe_ne_coe.2 hpq) ?_)
    have h1 := edgeSlope_mul (y := y) (hx.ne hpq.symm)
    have h2 := edgeSlope_mul (y := y) (hx.ne hrq.symm)
    rw [hs] at h1
    rw [harea]
    linear_combination (x p - x q) * h2 - (x r - x q) * h1
  · have := Fintype.ofFinite (KEdge x y k)
    have := Fintype.ofFinite (KEdge x (fun v => -y v) k)
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← Fintype.card_sum]
    refine card_le_card_of_surjOn (s := univ) (Sum.elim (fun e => (e.1.2.1, e.1.1.1))
      fun e => (e.1.1.1, e.1.2.1)) ?_
    rintro ⟨p, q⟩ hpq
    obtain ⟨hpq, hne, hk⟩ := mem_filter.1 (mem_coe.1 hpq)
    obtain ⟨hp, hq⟩ := mem_product.1 hpq
    rcases (hx.ne (a₁ := ⟨p, hp⟩) (a₂ := ⟨q, hq⟩)
      fun h => hne (congrArg Subtype.val h)).lt_or_gt with h1 | h1
    · exact ⟨.inr ⟨(⟨p, hp⟩, ⟨q, hq⟩), card_pointsBelow_eq (p := ⟨p, hp⟩) (q := ⟨q, hq⟩) h1 hk
        fun r => by rw [harea]; ring⟩, mem_coe.2 (mem_univ _), rfl⟩
    · exact ⟨.inl ⟨(⟨q, hq⟩, ⟨p, hp⟩), card_pointsBelow_eq (p := ⟨p, hp⟩) (q := ⟨q, hq⟩) h1 hk
        fun r => by rw [harea]; ring⟩, mem_coe.2 (mem_univ _), rfl⟩

/-- **The number of directed `k`-edges for all `k ∈ K`**, without roots. -/
theorem sum_card_directedKEdges_pow_three_le {X : Finset ℝ²}
    (hX : ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, x ≠ y → x ≠ z → y ≠ z → ¬ Collinear ℝ {x, y, z})
    (K : Finset ℕ) :
    (∑ k ∈ K, #(directedKEdges X k)) ^ 3 ≤ 512 * (#K * ∑ k ∈ K, (k + 1)) * #X ^ 3 := by
  obtain ⟨x, y, h, hle⟩ := exists_coordinates hX
  have h1 := sum_card_kEdge_pow_three_le h K
  have h2 := sum_card_kEdge_pow_three_le h.neg K
  rw [Fintype.card_coe] at h1 h2
  have h3 := (sum_le_sum fun k (_ : k ∈ K) => hle k).trans_eq sum_add_distrib
  have h4 := (Nat.pow_le_pow_left h3 3).trans (add_pow_le (Nat.zero_le _) (Nat.zero_le _) 3)
  rw [show 512 * (#K * ∑ k ∈ K, (k + 1)) * #X ^ 3 =
    8 * (64 * (#K * ∑ k ∈ K, (k + 1)) * #X ^ 3) by ring]
  omega

/-- **The number of directed `k`-edges for all `k ∈ K`.** Let `X` be a set of `n` points in the
plane, no three of them on a line, and let `K` be a finite set of numbers. For at most
`8 (#K ∑ (k + 1))^(1/3) n` ordered pairs of points of `X` the number of the points of `X` to the
left of the directed line through them belongs to `K`. J. Matoušek, *Lectures on Discrete Geometry*,
Section 11.1, p. 270. -/
theorem sum_card_directedKEdges_le {X : Finset ℝ²}
    (hX : ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, x ≠ y → x ≠ z → y ≠ z → ¬ Collinear ℝ {x, y, z})
    (K : Finset ℕ) : (∑ k ∈ K, (#(directedKEdges X k) : ℝ)) ≤
      8 * ((#K : ℝ) * ∑ k ∈ K, ((k : ℝ) + 1)) ^ (1 / 3 : ℝ) * #X := by
  have h0 : 0 ≤ (#K : ℝ) * ∑ k ∈ K, ((k : ℝ) + 1) := by positivity
  refine le_of_pow_le_pow_left₀ three_ne_zero (by positivity) ?_
  rw [mul_pow, mul_pow, ← Real.rpow_natCast (_ ^ (1 / 3 : ℝ)), ← Real.rpow_mul h0]
  have h1 : (((∑ k ∈ K, #(directedKEdges X k)) ^ 3 : ℕ) : ℝ) ≤
      ((512 * (#K * ∑ k ∈ K, (k + 1)) * #X ^ 3 : ℕ) : ℝ) :=
    Nat.cast_le.2 (sum_card_directedKEdges_pow_three_le hX K)
  push_cast at h1
  norm_num
  exact h1

end TopComb.Incidences
