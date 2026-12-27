module

public import TopComb.Incidences.KSets
public import TopComb.Incidences.StraightLine
public import TopComb.KSets.OrientationForms
public import TopComb.OrderTypes.Orientation
import TopComb.KSets.Interleaving
import TopComb.KSets.Planar
import TopComb.OrderTypes.DeterminantForms

/-!
# The graph of halving edges and order types

The order type of a family of points of `ℝ^d` in general position determines its halving facets and
the numbers of its `k`-facets, since the sides of a hyperplane through `d` of the points are given
by orientations.

In the plane the halving facets are the halving edges, and they are the edges of a graph on the set
of indices. For an even number of points in general position every vertex of this graph has an odd
degree. If the edges are drawn as segments, then the order type determines which edges cross: two
segments cross if and only if each of the two lines separates the ends of the other segment.

## Main definitions

* `TopComb.KSets.halvingGraph p`: **the graph of halving edges**.

## Main results

* `TopComb.KSets.halvingFacets_eq_of_orderType_eq`: **the order type determines the halving
  facets**. `TopComb.KSets.ncard_kFacets_eq_of_orderType_eq`: the numbers of `k`-facets.
* `TopComb.KSets.halvingGraph_adj_iff_signedArea`: halving edges by signs of areas.
* `TopComb.KSets.odd_ncard_neighborSet_halvingGraph`: **all degrees are odd**.
* `TopComb.KSets.openSegment_inter_nonempty_iff`: **crossings by four orientations**.
* `TopComb.KSets.openSegment_inter_nonempty_iff_of_orderType_eq`: the order type determines the
  crossings of edges.
* `TopComb.KSets.avoidsVertices_of_inGeneralPosition`: no edge of a graph on points in general
  position contains a further vertex.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Section 11.4.
-/

public section

noncomputable section

open Module Finset EuclideanSpace TopComb.Incidences TopComb.OrderTypes

namespace TopComb.KSets

variable {ι : Type*} {d k : ℕ}

/-! ### Order types and k-facets -/

section OrderType

variable {p q : ι → EuclideanSpace ℝ (Fin d)}

/-- For families with the same order type the hyperplanes through `d` points have equations with the
same signs at all points of the families. -/
private theorem exists_forms_of_orderType_eq (hd : 0 < d) (hp : InGeneralPosition p)
    (hq : InGeneralPosition q) (h : orderType p = orderType q) {T : Finset ι} (hT : #T = d) :
    ∃ f g : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ,
      (f.linear ≠ 0 ∧ ∀ i ∈ T, f (p i) = 0) ∧ (g.linear ≠ 0 ∧ ∀ i ∈ T, g (q i) = 0) ∧
        ∀ i, (0 < f (p i) ↔ 0 < g (q i)) ∧ (f (p i) < 0 ↔ g (q i) < 0) := by
  let e := (T.equivFinOfCardEq hT).symm
  let t : Fin d → ι := fun j => e j
  have ht : Function.Injective t := Subtype.val_injective.comp e.injective
  have key : ∀ {r : ι → EuclideanSpace ℝ (Fin d)}, InGeneralPosition r →
      (orientationForm (r ∘ t)).linear ≠ 0 ∧ ∀ i ∈ T, orientationForm (r ∘ t) (r i) = 0 := by
    intro r hr
    refine ⟨(linear_orientationForm_ne_zero_iff hd).2
      ((hr.comp_injective ht).affineIndependent_of_card_le (by simp)), fun i hi => ?_⟩
    obtain ⟨j, hj⟩ := e.surjective ⟨i, hi⟩
    have h1 : t j = i := congrArg Subtype.val hj
    rw [← h1]
    exact orientationForm_apply_self (r ∘ t) j
  refine ⟨_, _, key hp, key hq, fun i => ?_⟩
  have h1 := sign_orientationForm_eq_of_orderType_eq h t i
  constructor
  · rw [← sign_eq_one_iff, h1, sign_eq_one_iff]
  · rw [← sign_eq_neg_one_iff, h1, sign_eq_neg_one_iff]

/-- **The order type determines the halving facets** of points in general position. -/
theorem halvingFacets_eq_of_orderType_eq (hp : InGeneralPosition p) (hq : InGeneralPosition q)
    (h : orderType p = orderType q) : halvingFacets p = halvingFacets q := by
  ext T
  by_cases hT : #T = d
  swap
  · exact iff_of_false (fun h1 => hT (h1.1.trans finrank_euclideanSpace_fin))
      fun h1 => hT (h1.1.trans finrank_euclideanSpace_fin)
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine iff_of_false ?_ ?_ <;>
      exact fun ⟨_, f, hf, _⟩ =>
        hf (LinearMap.ext fun v => by rw [Subsingleton.elim v 0, map_zero, map_zero])
  · obtain ⟨f, g, ⟨hf, hf0⟩, ⟨hg, hg0⟩, h1⟩ := exists_forms_of_orderType_eq hd hp hq h hT
    rw [mem_halvingFacets_iff_of_form hp hT hf hf0, mem_halvingFacets_iff_of_form hq hT hg hg0]
    simp only [fun i => (h1 i).1, fun i => (h1 i).2]

variable [Finite ι]

private theorem ncard_kFacets_le_of_orderType_eq (hp : InGeneralPosition p)
    (hq : InGeneralPosition q) (h : orderType p = orderType q) (k : ℕ) :
    (kFacets p k).ncard ≤ (kFacets q k).ncard := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [Set.eq_empty_iff_forall_notMem.2 fun F hF => (pos_of_mem_kFacets hF).ne' rfl]
    simp
  choose! f g hf hg h1 using fun (T : Finset ι) (hT : #T = d) =>
    exists_forms_of_orderType_eq hd hp hq h hT
  classical
  let H : Finset ι × Set (EuclideanSpace ℝ (Fin d)) → Set (EuclideanSpace ℝ (Fin d)) := fun F =>
    if F.2 = {x | 0 < f F.1 x} then {x | 0 < g F.1 x} else {x | g F.1 x < 0}
  refine Set.ncard_le_ncard_of_injOn (fun F => (F.1, H F)) ?_ ?_ (finite_kFacets hq k)
  · rintro ⟨T, G⟩ hF
    have hT := card_of_mem_kFacets hF
    refine (mem_kFacets_iff hq hT (hg T hT).1 (hg T hT).2).2 ?_
    rcases (mem_kFacets_iff hp hT (hf T hT).1 (hf T hT).2).1 hF with ⟨rfl, h2⟩ | ⟨rfl, h2⟩
    · refine .inl ⟨by simp [H], ?_⟩
      simpa only [fun i => (h1 T hT i).1] using h2
    · refine .inr ⟨by simp [H, (setOf_pos_ne_setOf_neg (hf T hT).1).symm], ?_⟩
      simpa only [fun i => (h1 T hT i).2] using h2
  · rintro ⟨T, G⟩ hF ⟨S, G'⟩ hF' h2
    obtain ⟨h3, h4⟩ := Prod.ext_iff.1 h2
    obtain rfl : T = S := h3
    have hT : #T = d := card_of_mem_kFacets hF
    have h5 := setOf_pos_ne_setOf_neg (hf T hT).1
    have h6 := setOf_pos_ne_setOf_neg (hg T hT).1
    refine Prod.ext rfl ?_
    rcases (mem_kFacets_iff hp hT (hf T hT).1 (hf T hT).2).1 hF with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
      rcases (mem_kFacets_iff hp hT (hf T hT).1 (hf T hT).2).1 hF' with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · rfl
    · exact absurd (by simpa [H, h5.symm] using h4) h6
    · exact absurd (by simpa [H, h5.symm] using h4.symm) h6
    · rfl

/-- **The order type determines the numbers of `k`-facets** of points in general position. -/
theorem ncard_kFacets_eq_of_orderType_eq (hp : InGeneralPosition p) (hq : InGeneralPosition q)
    (h : orderType p = orderType q) (k : ℕ) : (kFacets p k).ncard = (kFacets q k).ncard :=
  (ncard_kFacets_le_of_orderType_eq hp hq h k).antisymm
    (ncard_kFacets_le_of_orderType_eq hq hp h.symm k)

end OrderType

/-! ### The graph of halving edges -/

/-- The plane. -/
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- **The graph of halving edges** of a family of points `p i` in the plane: the indices `i` and `j`
are adjacent if the line through `p i` and `p j` has the same number of points on both sides. -/
@[expose] def halvingGraph [DecidableEq ι] (p : ι → ℝ²) : SimpleGraph ι where
  Adj i j := i ≠ j ∧ {i, j} ∈ halvingFacets p
  symm := ⟨fun i j h => ⟨h.1.symm, by rw [pair_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

section Plane

variable [DecidableEq ι] {p q : ι → ℝ²} {i j l m : ι}

theorem halvingGraph_adj : (halvingGraph p).Adj i j ↔ i ≠ j ∧ {i, j} ∈ halvingFacets p := Iff.rfl

theorem halvingGraph_adj_iff (h : i ≠ j) :
    (halvingGraph p).Adj i j ↔ {i, j} ∈ halvingFacets p := and_iff_right h

/-- The edges of the graph are the halving facets. -/
theorem image_edgeSet_halvingGraph (p : ι → ℝ²) :
    Sym2.toFinset '' (halvingGraph p).edgeSet = halvingFacets p := by
  ext T
  constructor
  · rintro ⟨e, he, rfl⟩
    induction e using Sym2.ind with | _ i j => ?_
    have h1 : (s(i, j) : Sym2 ι).toFinset = {i, j} := by ext; simp
    rw [h1]
    exact he.2
  · intro hT
    obtain ⟨i, j, hij, rfl⟩ := card_eq_two.1 (hT.1.trans finrank_euclideanSpace_fin)
    exact ⟨s(i, j), ⟨hij, hT⟩, by ext; simp⟩

/-- **The number of halving edges** is the number of edges of the graph. -/
theorem ncard_edgeSet_halvingGraph (p : ι → ℝ²) :
    (halvingGraph p).edgeSet.ncard = (halvingFacets p).ncard := by
  rw [← image_edgeSet_halvingGraph, Set.ncard_image_of_injective]
  intro e e' h
  refine Sym2.ext fun x => ?_
  rw [← Sym2.mem_toFinset, ← Sym2.mem_toFinset, h]

omit [DecidableEq ι] in
/-- The signed area of three different points in general position is not zero. -/
theorem signedArea_ne_zero (hp : InGeneralPosition p) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    signedArea (p i) (p j) (p l) ≠ 0 := by
  rw [← orientationDet_plane, orientationDet_ne_zero_iff]
  have h2 : Function.Injective ![i, j, l] := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all
  have h3 := (hp.comp_injective h2).affineIndependent_of_card_le (by simp)
  convert h3 using 1
  funext a
  fin_cases a <;> rfl

private theorem forms_plane (hp : InGeneralPosition p) (hij : i ≠ j) :
    (orientationForm ![p i, p j]).linear ≠ 0 ∧
      ∀ l ∈ ({i, j} : Finset ι), orientationForm ![p i, p j] (p l) = 0 := by
  constructor
  · exact (linear_orientationForm_ne_zero_iff two_pos).2
      (affineIndependent_of_ne ℝ ((hp.injective two_pos).ne hij))
  · intro l hl
    rw [orientationForm_plane, signedArea]
    rcases mem_insert.1 hl with rfl | hl
    · ring
    · rw [mem_singleton.1 hl]
      ring

/-- **Halving edges by signed areas.** -/
theorem halvingGraph_adj_iff_signedArea (hp : InGeneralPosition p) : (halvingGraph p).Adj i j ↔
    i ≠ j ∧ {l | 0 < signedArea (p i) (p j) (p l)}.ncard =
      {l | signedArea (p i) (p j) (p l) < 0}.ncard := by
  refine and_congr_right fun hij => ?_
  obtain ⟨h1, h2⟩ := forms_plane hp hij
  rw [mem_halvingFacets_iff_of_form hp (card_pair hij) h1 h2]
  simp only [orientationForm_plane]

theorem neighborSet_halvingGraph (p : ι → ℝ²) (i : ι) :
    (halvingGraph p).neighborSet i = {j | insert j {i} ∈ halvingFacets p} := by
  ext j
  change i ≠ j ∧ {i, j} ∈ halvingFacets p ↔ ({j, i} : Finset ι) ∈ halvingFacets p
  rw [pair_comm]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  rintro rfl
  have h1 := h.1
  simp at h1

/-- **The degrees of the graph of halving edges are odd**, for an even number of points in general
position in the plane. -/
theorem odd_ncard_neighborSet_halvingGraph [Finite ι] (hp : InGeneralPosition p)
    (hn : Even (Nat.card ι)) (i : ι) : Odd ((halvingGraph p).neighborSet i).ncard := by
  rw [neighborSet_halvingGraph]
  exact odd_ncard_insert_mem_halvingFacets hp (by simp) (hn.add even_two)

/-- **The interleaving lemma in the plane.** Let an even number of points in general position in the
plane be given, and let the line `h = 0` contain the point `p i` and no other point. Let the side
`h > 0` contain more points. If `r` halving edges at `p i` lead to the smaller side, then `r + 1`
lead to the larger side. -/
theorem ncard_adj_pos_eq_add_one [Finite ι] (hp : InGeneralPosition p) (hn : Even (Nat.card ι))
    {h : ℝ² →ᵃ[ℝ] ℝ} (h0 : h (p i) = 0) (h1 : ∀ j ≠ i, h (p j) ≠ 0)
    (hlt : {j | h (p j) < 0}.ncard < {j | 0 < h (p j)}.ncard) :
    {j | (halvingGraph p).Adj i j ∧ 0 < h (p j)}.ncard =
      {j | (halvingGraph p).Adj i j ∧ h (p j) < 0}.ncard + 1 := by
  have h2 : ∀ j, (halvingGraph p).Adj i j ↔ insert j {i} ∈ halvingFacets p := fun j => by
    rw [← SimpleGraph.mem_neighborSet, neighborSet_halvingGraph]
    rfl
  simp only [h2]
  exact ncard_halvingFacets_pos_eq_add_one hp (by simp) (hn.add even_two) (by simpa using h0)
    (by simpa using h1) hlt

/-- **The order type determines the graph of halving edges.** -/
theorem halvingGraph_eq_of_orderType_eq (hp : InGeneralPosition p) (hq : InGeneralPosition q)
    (h : orderType p = orderType q) : halvingGraph p = halvingGraph q := by
  ext i j
  rw [halvingGraph_adj, halvingGraph_adj, halvingFacets_eq_of_orderType_eq hp hq h]

end Plane

/-! ### Crossings of segments -/

section Crossings

variable {a b c e : ℝ²}

private theorem signedArea_combo (s t : ℝ) (h : s + t = 1) :
    signedArea a b (s • c + t • e) = s * signedArea a b c + t * signedArea a b e := by
  simp only [signedArea, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  linear_combination ((b 0 - a 0) * a 1 - (b 1 - a 1) * a 0) * h

private theorem signedArea_combo_self (s t : ℝ) (h : s + t = 1) :
    signedArea a b (s • a + t • b) = 0 := by
  rw [signedArea_combo s t h]
  simp only [signedArea]
  ring

/-- **Crossings of segments by orientations.** Let the line through `a` and `b` not contain both
points `c` and `e`, and conversely. The open segments with the ends `a`, `b` and `c`, `e` have a
common point if and only if each of the two lines separates the ends of the other segment. -/
theorem openSegment_inter_nonempty_iff (h : signedArea a b c ≠ 0 ∨ signedArea a b e ≠ 0)
    (h' : signedArea c e a ≠ 0 ∨ signedArea c e b ≠ 0) :
    (openSegment ℝ a b ∩ openSegment ℝ c e).Nonempty ↔
      signedArea a b c * signedArea a b e < 0 ∧ signedArea c e a * signedArea c e b < 0 := by
  have key : ∀ {s t x y : ℝ}, 0 < s → 0 < t → x ≠ 0 ∨ y ≠ 0 → s * x + t * y = 0 → x * y < 0 := by
    intro s t x y hs ht h h1
    have h2 : t * (x * y) = -(s * (x * x)) := by linear_combination x * h1
    have h3 : x ≠ 0 := fun h0 => by
      rcases h with h | h
      · exact h h0
      · rw [h0, mul_zero, zero_add] at h1
        exact h ((mul_eq_zero.1 h1).resolve_left ht.ne')
    have h4 : 0 < s * (x * x) := mul_pos hs (mul_self_pos.2 h3)
    by_contra! h5
    nlinarith [mul_nonneg ht.le h5]
  constructor
  · rintro ⟨z, ⟨s, t, hs, ht, hst, hz⟩, ⟨s', t', hs', ht', hst', hz'⟩⟩
    constructor
    · refine key hs' ht' h ?_
      rw [← signedArea_combo s' t' hst', hz', ← hz, signedArea_combo_self s t hst]
    · refine key hs ht h' ?_
      rw [← signedArea_combo s t hst, hz, ← hz', signedArea_combo_self s' t' hst']
  · rintro ⟨h1, h2⟩
    -- the coefficients are ratios of areas
    have ratio : ∀ {x y : ℝ}, x * y < 0 → 0 < y / (y - x) ∧ 0 < -x / (y - x) := by
      intro x y hxy
      rcases mul_neg_iff.1 hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · exact ⟨div_pos_of_neg_of_neg hy (by linarith),
          div_pos_of_neg_of_neg (by linarith) (by linarith)⟩
      · exact ⟨div_pos hy (by linarith), div_pos (by linarith) (by linarith)⟩
    have hne : ∀ {x y : ℝ}, x * y < 0 → y - x ≠ 0 := fun {x y} hxy h0 => by
      rw [sub_eq_zero.1 h0] at hxy
      exact absurd hxy (mul_self_nonneg x).not_gt
    have hc := hne h1
    have ha := hne h2
    have hsum : signedArea c e b - signedArea c e a = signedArea a b c - signedArea a b e := by
      simp only [signedArea]
      ring
    refine ⟨(signedArea a b e / (signedArea a b e - signedArea a b c)) • c +
        (-signedArea a b c / (signedArea a b e - signedArea a b c)) • e,
      ⟨signedArea c e b / (signedArea c e b - signedArea c e a),
        -signedArea c e a / (signedArea c e b - signedArea c e a), (ratio h2).1, (ratio h2).2,
        by field_simp; ring, ?_⟩,
      ⟨_, _, (ratio h1).1, (ratio h1).2, by field_simp; ring, rfl⟩⟩
    ext i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [hsum, div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div,
      ← add_div, ← add_div, div_eq_div_iff (hsum ▸ ha) hc]
    fin_cases i <;> simp only [signedArea, Fin.zero_eta, Fin.mk_one, Fin.isValue] <;> ring

variable {p q : ι → ℝ²} {i j l m : ι}

/-- **The order type determines the crossings.** Let the families `p` and `q` have the same order
type, and let `p` be in general position. Two different segments between points of `p` have a common
interior point if and only if the segments between the points of `q` with the same indices have. -/
theorem openSegment_inter_nonempty_iff_of_orderType_eq (hp : InGeneralPosition p)
    (h : orderType p = orderType q) (hij : i ≠ j) (hlm : l ≠ m) (hne : s(i, j) ≠ s(l, m)) :
    (openSegment ℝ (p i) (p j) ∩ openSegment ℝ (p l) (p m)).Nonempty ↔
      (openSegment ℝ (q i) (q j) ∩ openSegment ℝ (q l) (q m)).Nonempty := by
  have h1 : ∀ x y z, SignType.sign (signedArea (p x) (p y) (p z)) =
      SignType.sign (signedArea (q x) (q y) (q z)) := fun x y z => by
    have h2 := congrFun h ![x, y, z]
    rw [orderType_apply, orderType_apply, orientation, orientation] at h2
    rw [← orientationDet_plane, ← orientationDet_plane]
    convert h2 using 3 <;> funext a <;> fin_cases a <;> rfl
  have h0 : ∀ {x y z}, signedArea (p x) (p y) (p z) ≠ 0 → signedArea (q x) (q y) (q z) ≠ 0 :=
    fun h2 h3 => h2 (sign_eq_zero_iff.1 (by rw [h1, h3, sign_zero]))
  have h2 : ∀ {x y z w}, x ≠ y → z ≠ w → s(x, y) ≠ s(z, w) →
      signedArea (p x) (p y) (p z) ≠ 0 ∨ signedArea (p x) (p y) (p w) ≠ 0 := by
    intro x y z w hxy hzw h3
    by_cases hx : x = z
    · subst hx
      exact .inr (signedArea_ne_zero hp hxy hzw fun h4 => h3 (by rw [h4]))
    by_cases hy : y = z
    · subst hy
      exact .inr (signedArea_ne_zero hp hxy (fun h4 => h3 (by rw [h4]; exact Sym2.eq_swap)) hzw)
    · exact .inl (signedArea_ne_zero hp hxy hx hy)
  have h3 : ∀ x y z w, signedArea (p x) (p y) (p z) * signedArea (p x) (p y) (p w) < 0 ↔
      signedArea (q x) (q y) (q z) * signedArea (q x) (q y) (q w) < 0 := fun x y z w => by
    rw [← sign_eq_neg_one_iff, ← sign_eq_neg_one_iff, sign_mul, sign_mul, h1, h1]
  rw [openSegment_inter_nonempty_iff (h2 hij hlm hne) (h2 hlm hij hne.symm),
    openSegment_inter_nonempty_iff ((h2 hij hlm hne).imp h0 h0)
      ((h2 hlm hij hne.symm).imp h0 h0), h3, h3]

/-- For points in general position in the plane no edge of a graph contains a further vertex, so the
edges can be drawn as segments. -/
theorem avoidsVertices_of_inGeneralPosition (hp : InGeneralPosition p) (G : SimpleGraph ι) :
    AvoidsVertices G p := by
  classical
  rintro i j l hij ⟨s, t, hs, ht, hst, h⟩
  have h1 : signedArea (p i) (p j) (p l) = 0 := by rw [← h, signedArea_combo_self s t hst]
  have hij' : p i ≠ p j := (hp.injective two_pos).ne hij.ne
  by_cases hil : i = l
  · subst hil
    refine hij' (sub_eq_zero.1 ((smul_eq_zero.1 (?_ : t • (p i - p j) = 0)).resolve_left ht.ne'))
    have h2 : t • (p i - p j) = (s + t) • p i - (s • p i + t • p j) := by module
    rw [h2, h, hst, one_smul, sub_self]
  by_cases hjl : j = l
  · subst hjl
    refine hij' (sub_eq_zero.1 ((smul_eq_zero.1 (?_ : s • (p i - p j) = 0)).resolve_left hs.ne'))
    have h2 : s • (p i - p j) = (s • p i + t • p j) - (s + t) • p j := by module
    rw [h2, h, hst, one_smul, sub_self]
  exact signedArea_ne_zero hp hij.ne hil hjl h1

end Crossings

end TopComb.KSets
