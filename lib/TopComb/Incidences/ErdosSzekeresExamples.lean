module

public import Mathlib.Analysis.Convex.Independent
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.Order.Filter.AtTopBot.Field
public import Mathlib.Data.Nat.Choose.Sum

@[expose] public section

/-!
# Many points without large subsets in convex position

* `TopComb.Incidences.exists_no_cup_no_cap`: there are `C(k + l, k)` points in the plane, no three
  on a line, such that every cup among them has at most `k + 1` and every cap at most `l + 1`
  points. Hence the bound for cups and caps in `TopComb.Incidences.exists_cup_or_cap` is best
  possible.
* `TopComb.Incidences.exists_card_eq_two_pow_forall_card_lt`: **the example of P. Erdős and
  G. Szekeres** of `2^(n - 2)` points in the plane, no three on a line, without `n` points in convex
  position.

## The construction

Sets are put together by `TopComb.Incidences.FarBelow P Q`: the set `Q` lies to the right of `P` and
so far below that every line through two points of `P` passes above `Q` and every line through two
points of `Q` passes below `P`. A cup that meets both sets contains only one point of `P`, and a cap
only one point of `Q`. For the example, sets without large cups or caps with `C(n - 2, i)` points,
`i = 0, …, n - 2`, are put together in this way. If a set in convex position meets both `P` and `Q`,
then its part in `P` is a cap and its part in `Q` is a cup.

## References

* P. Erdős, G. Szekeres, *A combinatorial problem in geometry*, Compositio Math. 2 (1935), 463–470.
* P. Erdős, G. Szekeres, *On some extremum problems in elementary geometry*, Ann. Univ. Sci.
  Budapest. Eötvös Sect. Math. 3–4 (1960/61), 53–62.
-/

noncomputable section

open Finset

namespace TopComb.Incidences

/-- The plane. -/
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- For `p 0 < q 0 < r 0`: the point `q` lies below the segment from `p` to `r`. -/
def LiesBelow (p q r : ℝ²) : Prop :=
  (q 1 - p 1) * (r 0 - q 0) < (r 1 - q 1) * (q 0 - p 0)

/-- For `p 0 < q 0 < r 0`: the point `q` lies above the segment from `p` to `r`. -/
def LiesAbove (p q r : ℝ²) : Prop :=
  (r 1 - q 1) * (q 0 - p 0) < (q 1 - p 1) * (r 0 - q 0)

/-- A *cup*: every point lies below the segments between points to the left and to the right. -/
def IsCup (S : Finset ℝ²) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, p 0 < q 0 → q 0 < r 0 → LiesBelow p q r

/-- A *cap*: every point lies above the segments between points to the left and to the right. -/
def IsCap (S : Finset ℝ²) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, p 0 < q 0 → q 0 < r 0 → LiesAbove p q r

/-- No two points on a vertical line, no three points on a line. -/
structure IsGeneric (P : Finset ℝ²) : Prop where
  injOn : Set.InjOn (fun p : ℝ² => p 0) P
  below_or_above : ∀ p ∈ P, ∀ q ∈ P, ∀ r ∈ P, p 0 < q 0 → q 0 < r 0 →
    LiesBelow p q r ∨ LiesAbove p q r

theorem IsCup.mono {S T : Finset ℝ²} (h : IsCup T) (hST : S ⊆ T) : IsCup S :=
  fun p hp q hq r hr => h p (hST hp) q (hST hq) r (hST hr)

theorem IsCap.mono {S T : Finset ℝ²} (h : IsCap T) (hST : S ⊆ T) : IsCap S :=
  fun p hp q hq r hr => h p (hST hp) q (hST hq) r (hST hr)

/-- Three points of a generic set are not collinear. -/
theorem IsGeneric.not_collinear {P : Finset ℝ²} (h : IsGeneric P) {x y z : ℝ²} (hx : x ∈ P)
    (hy : y ∈ P) (hz : z ∈ P) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ¬ Collinear ℝ {x, y, z} := by
  have key {p q r : ℝ²} (hp : p ∈ P) (hq : q ∈ P) (hr : r ∈ P) (hpq : p 0 < q 0) (hqr : q 0 < r 0)
      (hc : Collinear ℝ {p, q, r}) : False := by
    obtain ⟨v, hv⟩ := (collinear_iff_of_mem (p₀ := p) (by simp)).1 hc
    obtain ⟨a, ha⟩ := hv q (by simp)
    obtain ⟨b, hb⟩ := hv r (by simp)
    have e (i : Fin 2) : q i = a * v i + p i ∧ r i = b * v i + p i := by
      constructor
      · rw [ha]; simp
      · rw [hb]; simp
    rcases h.below_or_above p hp q hq r hr hpq hqr with h1 | h1
    · unfold LiesBelow at h1
      rw [(e 0).1, (e 0).2, (e 1).1, (e 1).2] at h1
      linarith
    · unfold LiesAbove at h1
      rw [(e 0).1, (e 0).2, (e 1).1, (e 1).2] at h1
      linarith
  have s1 : ({x, z, y} : Set ℝ²) = {x, y, z} := by grind
  have s2 : ({y, x, z} : Set ℝ²) = {x, y, z} := by grind
  have s3 : ({y, z, x} : Set ℝ²) = {x, y, z} := by grind
  have s4 : ({z, x, y} : Set ℝ²) = {x, y, z} := by grind
  have s5 : ({z, y, x} : Set ℝ²) = {x, y, z} := by grind
  intro hc
  have n1 : x 0 ≠ y 0 := fun h0 => hxy (h.injOn hx hy h0)
  have n2 : x 0 ≠ z 0 := fun h0 => hxz (h.injOn hx hz h0)
  have n3 : y 0 ≠ z 0 := fun h0 => hyz (h.injOn hy hz h0)
  rcases n1.lt_or_gt with h1 | h1 <;> rcases n2.lt_or_gt with h2 | h2 <;>
    rcases n3.lt_or_gt with h3 | h3
  · exact key hx hy hz h1 h3 hc
  · exact key hx hz hy h2 h3 (s1 ▸ hc)
  · linarith
  · exact key hz hx hy h2 h1 (s4 ▸ hc)
  · exact key hy hx hz h1 h2 (s2 ▸ hc)
  · linarith
  · exact key hy hz hx h3 h2 (s3 ▸ hc)
  · exact key hz hy hx h3 h1 (s5 ▸ hc)

/-- A point above a segment and below a segment lies in the convex hull of the four end points. -/
theorem mem_of_liesAbove_of_liesBelow {C : Set ℝ²} (hC : Convex ℝ C) {a b c d q : ℝ²} (ha : a ∈ C)
    (hb : b ∈ C) (hc : c ∈ C) (hd : d ∈ C) (haq : a 0 < q 0) (hqb : q 0 < b 0) (hcq : c 0 < q 0)
    (hqd : q 0 < d 0) (h1 : LiesAbove a q b) (h2 : LiesBelow c q d) : q ∈ C := by
  have hab : 0 < b 0 - a 0 := by linarith
  have hcd : 0 < d 0 - c 0 := by linarith
  set s := (q 0 - a 0) / (b 0 - a 0) with hs
  set t := (q 0 - c 0) / (d 0 - c 0) with ht
  have hs' : s * (b 0 - a 0) = q 0 - a 0 := div_mul_cancel₀ _ hab.ne'
  have ht' : t * (d 0 - c 0) = q 0 - c 0 := div_mul_cancel₀ _ hcd.ne'
  have hs0 : 0 ≤ s := div_nonneg (by linarith) hab.le
  have hs1 : s ≤ 1 := (div_le_one hab).2 (by linarith)
  have ht0 : 0 ≤ t := div_nonneg (by linarith) hcd.le
  have ht1 : t ≤ 1 := (div_le_one hcd).2 (by linarith)
  -- the points of the two segments on the vertical line through `q`
  set u : ℝ² := (1 - s) • a + s • b with hu
  set w : ℝ² := (1 - t) • c + t • d with hw
  have huC : u ∈ C := hC ha hb (by linarith) hs0 (by ring)
  have hwC : w ∈ C := hC hc hd (by linarith) ht0 (by ring)
  have eu (i : Fin 2) : u i = (1 - s) * a i + s * b i := by simp [hu]
  have ew (i : Fin 2) : w i = (1 - t) * c i + t * d i := by simp [hw]
  have hu0 : u 0 = q 0 := by rw [eu]; linarith
  have hw0 : w 0 = q 0 := by rw [ew]; linarith
  have hu1 : u 1 < q 1 := by
    rw [eu]
    refine lt_of_mul_lt_mul_right ?_ hab.le
    unfold LiesAbove at h1
    have : ((1 - s) * a 1 + s * b 1) * (b 0 - a 0) =
        a 1 * (b 0 - a 0) + (s * (b 0 - a 0)) * (b 1 - a 1) := by ring
    rw [this, hs']
    linarith
  have hw1 : q 1 < w 1 := by
    rw [ew]
    refine lt_of_mul_lt_mul_right ?_ hcd.le
    unfold LiesBelow at h2
    have : ((1 - t) * c 1 + t * d 1) * (d 0 - c 0) =
        c 1 * (d 0 - c 0) + (t * (d 0 - c 0)) * (d 1 - c 1) := by ring
    rw [this, ht']
    linarith
  have huw : 0 < w 1 - u 1 := by linarith
  set m := (q 1 - u 1) / (w 1 - u 1) with hm
  have hm' : m * (w 1 - u 1) = q 1 - u 1 := div_mul_cancel₀ _ huw.ne'
  have hq : q = (1 - m) • u + m • w := by
    ext i
    fin_cases i
    · change q 0 = ((1 - m) • u + m • w : ℝ²) 0
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hu0, hw0]
      ring
    · change q 1 = ((1 - m) • u + m • w : ℝ²) 1
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      linarith
  rw [hq]
  exact hC huC hwC (by linarith [(div_le_one huw).2 (by linarith : q 1 - u 1 ≤ w 1 - u 1)])
    (div_nonneg (by linarith) huw.le) (by ring)

/-- In a set in convex position no point lies above a segment and below a segment. -/
theorem not_liesAbove_and_liesBelow {Y : Finset ℝ²} (hY : ConvexIndependent ℝ ((↑) : Y → ℝ²))
    {a b c d q : ℝ²} (ha : a ∈ Y) (hb : b ∈ Y) (hc : c ∈ Y) (hd : d ∈ Y) (hq : q ∈ Y)
    (haq : a 0 < q 0) (hqb : q 0 < b 0) (hcq : c 0 < q 0) (hqd : q 0 < d 0) :
    ¬ (LiesAbove a q b ∧ LiesBelow c q d) := fun ⟨h1, h2⟩ => by
  have hY' : ConvexIndependent ℝ ((↑) : ↥(Y : Set ℝ²) → ℝ²) := hY
  refine convexIndependent_set_iff_notMem_convexHull_sdiff.1 hY' q hq ?_
  have hsub {x : ℝ²} (hx : x ∈ Y) (hne : x 0 ≠ q 0) :
      x ∈ convexHull ℝ ((Y : Set ℝ²) \ {q}) :=
    subset_convexHull ℝ _ ⟨hx, fun h => hne (by rw [Set.mem_singleton_iff.1 h])⟩
  exact mem_of_liesAbove_of_liesBelow (convex_convexHull ℝ _) (hsub ha haq.ne) (hsub hb hqb.ne')
    (hsub hc hcq.ne) (hsub hd hqd.ne') haq hqb hcq hqd h1 h2

/-- **Convex position in a set without large cups and caps**: a set in convex position consists of a
cup and a cap with common end points. -/
theorem card_le_add_of_convexIndependent {P Y : Finset ℝ²} (hP : IsGeneric P) (hYP : Y ⊆ P)
    (hY : ConvexIndependent ℝ ((↑) : Y → ℝ²)) {k l : ℕ} (hk : ∀ S ⊆ P, IsCup S → #S ≤ k + 1)
    (hl : ∀ S ⊆ P, IsCap S → #S ≤ l + 1) : #Y ≤ k + l + 1 := by
  classical
  rcases Y.eq_empty_or_nonempty with rfl | hne
  · simp
  obtain ⟨p, hp, hpm⟩ := Y.exists_min_image (fun y => y 0) hne
  obtain ⟨r, hr, hrm⟩ := Y.exists_max_image (fun y => y 0) hne
  have hends {y : ℝ²} (hy : y ∈ Y) : y = p ∨ y = r ∨ (p 0 < y 0 ∧ y 0 < r 0) := by
    rcases (hpm y hy).eq_or_lt with h | h
    · exact Or.inl (hP.injOn (hYP hy) (hYP hp) h.symm)
    rcases (hrm y hy).eq_or_lt with h' | h'
    · exact Or.inr (Or.inl (hP.injOn (hYP hy) (hYP hr) h'))
    · exact Or.inr (Or.inr ⟨h, h'⟩)
  set U : Finset ℝ² := {y ∈ Y | y = p ∨ y = r ∨ LiesAbove p y r} with hU
  set L : Finset ℝ² := {y ∈ Y | y = p ∨ y = r ∨ LiesBelow p y r} with hL
  have hmid {x y z : ℝ²} (hx : x ∈ Y) (hz : z ∈ Y) (hxy : x 0 < y 0) (hyz : y 0 < z 0)
      {A : Prop} (h : y = p ∨ y = r ∨ A) : A := by
    rcases h with rfl | rfl | h
    · exact absurd (hpm x hx) (not_le.2 hxy)
    · exact absurd (hrm z hz) (not_le.2 hyz)
    · exact h
  have hUcap : IsCap U := by
    intro x hx y hy z hz hxy hyz
    obtain ⟨hx, -⟩ := mem_filter.1 hx
    obtain ⟨hy, hy'⟩ := mem_filter.1 hy
    obtain ⟨hz, -⟩ := mem_filter.1 hz
    refine (hP.below_or_above x (hYP hx) y (hYP hy) z (hYP hz) hxy hyz).resolve_left fun h => ?_
    exact not_liesAbove_and_liesBelow hY hp hr hx hz hy ((hpm x hx).trans_lt hxy)
      (hyz.trans_le (hrm z hz)) hxy hyz ⟨hmid hx hz hxy hyz hy', h⟩
  have hLcup : IsCup L := by
    intro x hx y hy z hz hxy hyz
    obtain ⟨hx, -⟩ := mem_filter.1 hx
    obtain ⟨hy, hy'⟩ := mem_filter.1 hy
    obtain ⟨hz, -⟩ := mem_filter.1 hz
    refine (hP.below_or_above x (hYP hx) y (hYP hy) z (hYP hz) hxy hyz).resolve_right fun h => ?_
    exact not_liesAbove_and_liesBelow hY hx hz hp hr hy hxy hyz ((hpm x hx).trans_lt hxy)
      (hyz.trans_le (hrm z hz)) ⟨h, hmid hx hz hxy hyz hy'⟩
  have hun : Y ⊆ U ∪ L := by
    intro y hy
    rcases hends hy with h | h | ⟨h1, h2⟩
    · exact mem_union_left _ (mem_filter.2 ⟨hy, Or.inl h⟩)
    · exact mem_union_left _ (mem_filter.2 ⟨hy, Or.inr (Or.inl h)⟩)
    · rcases hP.below_or_above p (hYP hp) y (hYP hy) r (hYP hr) h1 h2 with h | h
      · exact mem_union_right _ (mem_filter.2 ⟨hy, Or.inr (Or.inr h)⟩)
      · exact mem_union_left _ (mem_filter.2 ⟨hy, Or.inr (Or.inr h)⟩)
  have hin : 0 < #(U ∩ L) := card_pos.2 ⟨p, mem_inter.2
    ⟨mem_filter.2 ⟨hp, Or.inl rfl⟩, mem_filter.2 ⟨hp, Or.inl rfl⟩⟩⟩
  have h1 := card_union_add_card_inter U L
  have h2 := card_le_card hun
  have h3 := hl U ((filter_subset _ _).trans hYP) hUcap
  have h4 := hk L ((filter_subset _ _).trans hYP) hLcup
  omega

/-! ### Putting sets together -/

/-- The set `Q` lies to the right of `P` and far below `P`. -/
structure FarBelow (P Q : Finset ℝ²) : Prop where
  lt : ∀ p ∈ P, ∀ q ∈ Q, p 0 < q 0
  above : ∀ p ∈ P, ∀ p' ∈ P, ∀ q ∈ Q, p 0 < p' 0 → LiesAbove p p' q
  below : ∀ p ∈ P, ∀ q ∈ Q, ∀ q' ∈ Q, q 0 < q' 0 → LiesBelow p q q'

/-- A translate of `Q` lies far below `P`. -/
theorem exists_farBelow (P Q : Finset ℝ²) :
    ∃ v : ℝ², FarBelow P (Q.map (addRightEmbedding v)) := by
  -- the translation to the right
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ p ∈ P, ∀ q ∈ Q, p 0 < q 0 + M := by
    have h : ∀ᶠ M : ℝ in Filter.atTop, ∀ p ∈ P, ∀ q ∈ Q, p 0 < q 0 + M := by
      rw [Filter.eventually_all_finset]
      intro p _
      rw [Filter.eventually_all_finset]
      intro q _
      filter_upwards [Filter.eventually_gt_atTop (p 0 - q 0)] with M hM
      linarith
    exact h.exists
  have hlin {a b : ℝ} (ha : 0 < a) : ∀ᶠ T : ℝ in Filter.atTop, b < T * a := by
    filter_upwards [Filter.eventually_gt_atTop (b / a)] with T hT
    exact (div_lt_iff₀ ha).1 hT
  -- the translation downwards
  obtain ⟨T, hT1, hT2⟩ : ∃ T : ℝ,
      (∀ p ∈ P, ∀ p' ∈ P, ∀ q ∈ Q, p 0 < p' 0 →
        (q 1 - p' 1) * (p' 0 - p 0) - (p' 1 - p 1) * (q 0 + M - p' 0) < T * (p' 0 - p 0)) ∧
      ∀ p ∈ P, ∀ q ∈ Q, ∀ q' ∈ Q, q 0 < q' 0 →
        (q 1 - p 1) * (q' 0 - q 0) - (q' 1 - q 1) * (q 0 + M - p 0) < T * (q' 0 - q 0) := by
    refine Filter.Eventually.exists (f := Filter.atTop) (Filter.Eventually.and ?_ ?_)
    · simp only [Filter.eventually_all_finset, Filter.eventually_imp_distrib_left]
      exact fun p _ p' _ q _ h => hlin (sub_pos.2 h)
    · simp only [Filter.eventually_all_finset, Filter.eventually_imp_distrib_left]
      exact fun p _ q _ q' _ h => hlin (sub_pos.2 h)
  let v : ℝ² := !₂[M, -T]
  have hv0 (q : ℝ²) : (q + v) 0 = q 0 + M := rfl
  have hv1 (q : ℝ²) : (q + v) 1 = q 1 + -T := rfl
  refine ⟨v, ⟨fun p hp q hq₀ => ?_, fun p hp p' hp' q hq₀ h => ?_,
    fun p hp q hq₀ q' hq₀' h => ?_⟩⟩
  · obtain ⟨q, hq, rfl⟩ := mem_map.1 hq₀
    exact hM p hp q hq
  · obtain ⟨q, hq, rfl⟩ := mem_map.1 hq₀
    have h1 := hT1 p hp p' hp' q hq h
    unfold LiesAbove
    rw [addRightEmbedding_apply, hv0, hv1]
    linarith
  · obtain ⟨q, hq, rfl⟩ := mem_map.1 hq₀
    obtain ⟨q', hq', rfl⟩ := mem_map.1 hq₀'
    rw [addRightEmbedding_apply, addRightEmbedding_apply, hv0, hv0, add_lt_add_iff_right] at h
    have h1 := hT2 p hp q hq q' hq' h
    unfold LiesBelow
    rw [addRightEmbedding_apply, addRightEmbedding_apply, hv0, hv1, hv0, hv1]
    linarith

section Translation

variable (v : ℝ²) (p q r : ℝ²)

theorem liesBelow_add_right : LiesBelow (p + v) (q + v) (r + v) ↔ LiesBelow p q r := by
  simp [LiesBelow]

theorem liesAbove_add_right : LiesAbove (p + v) (q + v) (r + v) ↔ LiesAbove p q r := by
  simp [LiesAbove]

theorem isCup_map_add_right {S : Finset ℝ²} : IsCup (S.map (addRightEmbedding v)) ↔ IsCup S := by
  simp only [IsCup, forall_mem_map, addRightEmbedding_apply, liesBelow_add_right, PiLp.add_apply,
    add_lt_add_iff_right]

theorem isCap_map_add_right {S : Finset ℝ²} : IsCap (S.map (addRightEmbedding v)) ↔ IsCap S := by
  simp only [IsCap, forall_mem_map, addRightEmbedding_apply, liesAbove_add_right, PiLp.add_apply,
    add_lt_add_iff_right]

theorem IsGeneric.map_add_right {P : Finset ℝ²} (h : IsGeneric P) :
    IsGeneric (P.map (addRightEmbedding v)) where
  injOn := by
    intro x hx₀ y hy₀ hxy
    obtain ⟨x, hx, rfl⟩ := mem_map.1 hx₀
    obtain ⟨y, hy, rfl⟩ := mem_map.1 hy₀
    simp only [addRightEmbedding_apply, PiLp.add_apply, add_left_inj] at hxy
    rw [h.injOn hx hy hxy]
  below_or_above := by
    simp only [forall_mem_map, addRightEmbedding_apply, liesBelow_add_right, liesAbove_add_right,
      PiLp.add_apply, add_lt_add_iff_right]
    exact h.below_or_above

/-- A bound for the cups or caps in a set holds for its translates. -/
theorem forall_card_le_map_add_right {P : Finset ℝ²} {A : Finset ℝ² → Prop}
    (hA : ∀ S, A (S.map (addRightEmbedding v)) ↔ A S) {k : ℕ} (h : ∀ S ⊆ P, A S → #S ≤ k) :
    ∀ S ⊆ P.map (addRightEmbedding v), A S → #S ≤ k := by
  intro S hS hAS
  obtain ⟨T, hT, rfl⟩ := subset_map_iff.1 hS
  rw [card_map]
  exact h T hT ((hA T).1 hAS)

end Translation

namespace FarBelow

variable {P Q : Finset ℝ²}

theorem disjoint (h : FarBelow P Q) : Disjoint P Q :=
  disjoint_left.2 fun x hx hx' => lt_irrefl _ (h.lt x hx x hx')

variable [DecidableEq ℝ²]

theorem isGeneric (h : FarBelow P Q) (hP : IsGeneric P) (hQ : IsGeneric Q) :
    IsGeneric (P ∪ Q) where
  injOn := by
    intro x hx y hy hxy
    dsimp only at hxy
    rcases mem_union.1 (mem_coe.1 hx) with hx | hx <;>
      rcases mem_union.1 (mem_coe.1 hy) with hy | hy
    · exact hP.injOn hx hy hxy
    · exact absurd hxy (h.lt x hx y hy).ne
    · exact absurd hxy (h.lt y hy x hx).ne'
    · exact hQ.injOn hx hy hxy
  below_or_above := by
    intro x hx y hy z hz hxy hyz
    rcases mem_union.1 hx with hx | hx <;> rcases mem_union.1 hy with hy | hy <;>
      rcases mem_union.1 hz with hz | hz
    · exact hP.below_or_above x hx y hy z hz hxy hyz
    · exact Or.inr (h.above x hx y hy z hz hxy)
    · exact absurd (h.lt z hz y hy) hyz.not_gt
    · exact Or.inl (h.below x hx y hy z hz hyz)
    · exact absurd (h.lt y hy x hx) hxy.not_gt
    · exact absurd (h.lt y hy x hx) hxy.not_gt
    · exact absurd (h.lt z hz y hy) hyz.not_gt
    · exact hQ.below_or_above x hx y hy z hz hxy hyz

omit [DecidableEq ℝ²] in
theorem not_below_and_above {x y z : ℝ²} : ¬ (LiesBelow x y z ∧ LiesAbove x y z) :=
  fun h => lt_asymm h.1 h.2

/-- A cup that meets both sets has only one point in the first set. -/
theorem card_inter_le_one_of_isCup (h : FarBelow P Q) (hP : IsGeneric P) {S : Finset ℝ²}
    (hS : IsCup S) (hSQ : (S ∩ Q).Nonempty) : #(S ∩ P) ≤ 1 := by
  obtain ⟨q, hq⟩ := hSQ
  obtain ⟨hqS, hqQ⟩ := mem_inter.1 hq
  have key {x y : ℝ²} (hx : x ∈ S ∩ P) (hy : y ∈ S ∩ P) : ¬ x 0 < y 0 := fun hxy => by
    obtain ⟨hxS, hxP⟩ := mem_inter.1 hx
    obtain ⟨hyS, hyP⟩ := mem_inter.1 hy
    exact not_below_and_above ⟨hS x hxS y hyS q hqS hxy (h.lt y hyP q hqQ),
      h.above x hxP y hyP q hqQ hxy⟩
  exact card_le_one.2 fun x hx y hy => hP.injOn (mem_inter.1 hx).2 (mem_inter.1 hy).2
    (le_antisymm (not_lt.1 (key hy hx)) (not_lt.1 (key hx hy)))

/-- A cap that meets both sets has only one point in the second set. -/
theorem card_inter_le_one_of_isCap (h : FarBelow P Q) (hQ : IsGeneric Q) {S : Finset ℝ²}
    (hS : IsCap S) (hSP : (S ∩ P).Nonempty) : #(S ∩ Q) ≤ 1 := by
  obtain ⟨p, hp⟩ := hSP
  obtain ⟨hpS, hpP⟩ := mem_inter.1 hp
  have key {x y : ℝ²} (hx : x ∈ S ∩ Q) (hy : y ∈ S ∩ Q) : ¬ x 0 < y 0 := fun hxy => by
    obtain ⟨hxS, hxQ⟩ := mem_inter.1 hx
    obtain ⟨hyS, hyQ⟩ := mem_inter.1 hy
    exact not_below_and_above ⟨h.below p hpP x hxQ y hyQ hxy,
      hS p hpS x hxS y hyS (h.lt p hpP x hxQ) hxy⟩
  exact card_le_one.2 fun x hx y hy => hQ.injOn (mem_inter.1 hx).2 (mem_inter.1 hy).2
    (le_antisymm (not_lt.1 (key hy hx)) (not_lt.1 (key hx hy)))

theorem card_eq (h : FarBelow P Q) {S : Finset ℝ²} (hS : S ⊆ P ∪ Q) :
    #S = #(S ∩ P) + #(S ∩ Q) := by
  rw [← card_union_of_disjoint (h.disjoint.mono inter_subset_right inter_subset_right),
    ← inter_union_distrib_left, inter_eq_left.2 hS]

/-- Cups in the union of the two sets. -/
theorem card_le_of_isCup (h : FarBelow P Q) (hP : IsGeneric P) {k : ℕ}
    (hPk : ∀ S ⊆ P, IsCup S → #S ≤ k + 1) (hQk : ∀ S ⊆ Q, IsCup S → #S ≤ k) :
    ∀ S ⊆ P ∪ Q, IsCup S → #S ≤ k + 1 := by
  intro S hS hc
  rw [h.card_eq hS]
  rcases (S ∩ Q).eq_empty_or_nonempty with h0 | h0
  · rw [h0, card_empty]
    exact hPk _ inter_subset_right (hc.mono inter_subset_left)
  · have h1 := h.card_inter_le_one_of_isCup hP hc h0
    have h2 := hQk _ inter_subset_right (hc.mono inter_subset_left)
    omega

/-- Caps in the union of the two sets. -/
theorem card_le_of_isCap (h : FarBelow P Q) (hQ : IsGeneric Q) {l : ℕ}
    (hPl : ∀ S ⊆ P, IsCap S → #S ≤ l) (hQl : ∀ S ⊆ Q, IsCap S → #S ≤ l + 1) :
    ∀ S ⊆ P ∪ Q, IsCap S → #S ≤ l + 1 := by
  intro S hS hc
  rw [h.card_eq hS]
  rcases (S ∩ P).eq_empty_or_nonempty with h0 | h0
  · rw [h0, card_empty, zero_add]
    exact hQl _ inter_subset_right (hc.mono inter_subset_left)
  · have h1 := h.card_inter_le_one_of_isCap hQ hc h0
    have h2 := hPl _ inter_subset_right (hc.mono inter_subset_left)
    omega

/-- The part in the first set of a set in convex position that meets both sets is a cap. -/
theorem isCap_inter (h : FarBelow P Q) (hP : IsGeneric P) {Y : Finset ℝ²}
    (hY : ConvexIndependent ℝ ((↑) : Y → ℝ²)) (hYQ : (Y ∩ Q).Nonempty) : IsCap (Y ∩ P) := by
  obtain ⟨q, hq⟩ := hYQ
  obtain ⟨hqY, hqQ⟩ := mem_inter.1 hq
  intro x hx y hy z hz hxy hyz
  obtain ⟨hxY, hxP⟩ := mem_inter.1 hx
  obtain ⟨hyY, hyP⟩ := mem_inter.1 hy
  obtain ⟨hzY, hzP⟩ := mem_inter.1 hz
  refine (hP.below_or_above x hxP y hyP z hzP hxy hyz).resolve_left fun hb => ?_
  exact not_liesAbove_and_liesBelow hY hxY hqY hxY hzY hyY hxy (h.lt y hyP q hqQ) hxy hyz
    ⟨h.above x hxP y hyP q hqQ hxy, hb⟩

/-- The part in the second set of a set in convex position that meets both sets is a cup. -/
theorem isCup_inter (h : FarBelow P Q) (hQ : IsGeneric Q) {Y : Finset ℝ²}
    (hY : ConvexIndependent ℝ ((↑) : Y → ℝ²)) (hYP : (Y ∩ P).Nonempty) : IsCup (Y ∩ Q) := by
  obtain ⟨p, hp⟩ := hYP
  obtain ⟨hpY, hpP⟩ := mem_inter.1 hp
  intro x hx y hy z hz hxy hyz
  obtain ⟨hxY, hxQ⟩ := mem_inter.1 hx
  obtain ⟨hyY, hyQ⟩ := mem_inter.1 hy
  obtain ⟨hzY, hzQ⟩ := mem_inter.1 hz
  refine (hQ.below_or_above x hxQ y hyQ z hzQ hxy hyz).resolve_right fun ha => ?_
  exact not_liesAbove_and_liesBelow hY hxY hzY hpY hzY hyY hxy hyz (h.lt p hpP y hyQ) hyz
    ⟨ha, h.below p hpP y hyQ z hzQ hyz⟩

end FarBelow

theorem isGeneric_singleton (p : ℝ²) : IsGeneric {p} where
  injOn := by simp
  below_or_above := by
    simp only [mem_singleton]
    rintro x rfl y rfl z rfl h
    exact (lt_irrefl _ h).elim

/-- **Sets without large cups and caps** (P. Erdős, G. Szekeres, *A combinatorial problem in
geometry*, 1935). There are `C(k + l, k)` points in the plane, no three on a line, such that every
cup among them has at most `k + 1` points and every cap at most `l + 1` points. -/
theorem exists_no_cup_no_cap (k l : ℕ) :
    ∃ P : Finset ℝ², IsGeneric P ∧ #P = (k + l).choose k ∧ (∀ S ⊆ P, IsCup S → #S ≤ k + 1) ∧
      ∀ S ⊆ P, IsCap S → #S ≤ l + 1 := by
  classical
  have hone (k l : ℕ) (h : (k + l).choose k = 1) : ∃ P : Finset ℝ², IsGeneric P ∧
      #P = (k + l).choose k ∧ (∀ S ⊆ P, IsCup S → #S ≤ k + 1) ∧
        ∀ S ⊆ P, IsCap S → #S ≤ l + 1 := by
    have h1 (S : Finset ℝ²) (hS : S ⊆ {0}) : #S ≤ 1 := card_le_card hS
    exact ⟨{0}, isGeneric_singleton 0, by rw [h, card_singleton],
      fun S hS _ => (h1 S hS).trans (by omega), fun S hS _ => (h1 S hS).trans (by omega)⟩
  induction k generalizing l with
  | zero => exact hone 0 l (by simp)
  | succ k ihk =>
    induction l with
    | zero => exact hone (k + 1) 0 (by simp)
    | succ l ihl =>
      obtain ⟨P, hP, hPc, hP1, hP2⟩ := ihl
      obtain ⟨Q, hQ, hQc, hQ1, hQ2⟩ := ihk (l + 1)
      obtain ⟨v, hv⟩ := exists_farBelow P Q
      have hQ' := hQ.map_add_right v
      refine ⟨P ∪ Q.map (addRightEmbedding v), hv.isGeneric hP hQ', ?_,
        hv.card_le_of_isCup hP hP1
          (forall_card_le_map_add_right v (fun S => isCup_map_add_right v) hQ1),
        hv.card_le_of_isCap hQ' hP2
          (forall_card_le_map_add_right v (fun S => isCap_map_add_right v) hQ2)⟩
      rw [card_union_of_disjoint hv.disjoint, card_map, hPc, hQc,
        show k + 1 + (l + 1) = (k + (l + 1)) + 1 by ring, Nat.choose_succ_succ,
        show k + 1 + l = k + (l + 1) by ring, add_comm]

/-- **The example of Erdős and Szekeres** (*On some extremum problems in elementary geometry*,
1960/61). For `n ≥ 2` there are `2^(n - 2)` points in the plane, no three on a line, such that no
`n` of them are in convex position. -/
theorem exists_card_eq_two_pow_forall_card_lt {n : ℕ} (hn : 2 ≤ n) :
    ∃ P : Finset ℝ², #P = 2 ^ (n - 2) ∧
      (∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, x ≠ y → x ≠ z → y ≠ z → ¬ Collinear ℝ {x, y, z}) ∧
      ∀ Y ⊆ P, ConvexIndependent ℝ ((↑) : Y → ℝ²) → #Y < n := by
  classical
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_sub_cancel_left]
  -- the sets with at most `j + 1` parts
  have key (j : ℕ) (hj : j ≤ m) : ∃ P : Finset ℝ², IsGeneric P ∧
      #P = ∑ i ∈ range (j + 1), m.choose i ∧ (∀ S ⊆ P, IsCap S → #S ≤ j + 1) ∧
      ∀ Y ⊆ P, ConvexIndependent ℝ ((↑) : Y → ℝ²) → #Y ≤ m + 1 := by
    induction j with
    | zero =>
      obtain ⟨P, hP, hPc, hP1, hP2⟩ := exists_no_cup_no_cap m 0
      exact ⟨P, hP, by rw [hPc]; simp, hP2,
        fun Y hY hc => card_le_add_of_convexIndependent hP hY hc hP1 hP2⟩
    | succ j ih =>
      obtain ⟨P, hP, hPc, hP1, hP2⟩ := ih (by omega)
      obtain ⟨Q, hQ, hQc, hQ1, hQ2⟩ := exists_no_cup_no_cap (m - (j + 1)) (j + 1)
      obtain ⟨v, hv⟩ := exists_farBelow P Q
      have hQ' := hQ.map_add_right v
      have hQ1' := forall_card_le_map_add_right v (fun S => isCup_map_add_right v) hQ1
      have hQ2' := forall_card_le_map_add_right v (fun S => isCap_map_add_right v) hQ2
      refine ⟨P ∪ Q.map (addRightEmbedding v), hv.isGeneric hP hQ', ?_,
        hv.card_le_of_isCap hQ' hP1 hQ2', fun Y hY hc => ?_⟩
      · rw [card_union_of_disjoint hv.disjoint, card_map, hPc, hQc, sum_range_succ _ (j + 1),
          Nat.sub_add_cancel hj, Nat.choose_symm hj]
      · have hsub {S : Finset ℝ²} : ConvexIndependent ℝ ((↑) : (Y ∩ S : Finset ℝ²) → ℝ²) :=
          ConvexIndependent.mono (s := ((Y ∩ S : Finset ℝ²) : Set ℝ²)) (t := (Y : Set ℝ²)) hc
            (coe_subset.2 inter_subset_left)
        rw [hv.card_eq hY]
        rcases (Y ∩ P).eq_empty_or_nonempty with h0 | h0
        · rw [h0, card_empty, zero_add]
          have := card_le_add_of_convexIndependent hQ' inter_subset_right hsub hQ1' hQ2'
          omega
        rcases (Y ∩ Q.map (addRightEmbedding v)).eq_empty_or_nonempty with h1 | h1
        · rw [h1, card_empty, add_zero]
          exact hP2 _ inter_subset_right hsub
        · have h2 := hP1 _ inter_subset_right (hv.isCap_inter hP hc h1)
          have h3 := hQ1' _ inter_subset_right (hv.isCup_inter hQ' hc h0)
          omega
  obtain ⟨P, hP, hPc, -, hP2⟩ := key m le_rfl
  refine ⟨P, by rw [hPc, Nat.sum_range_choose], fun x hx y hy z hz => hP.not_collinear hx hy hz,
    fun Y hY hc => ?_⟩
  have := hP2 Y hY hc
  omega

end TopComb.Incidences
