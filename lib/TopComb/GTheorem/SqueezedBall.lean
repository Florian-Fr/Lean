module

public import TopComb.GTheorem.Compression
public import TopComb.SubwordComplexes.ShellableBalls

/-!
# Squeezed balls

Let `M` be a finite strongly stable order ideal of monomials of degree at most `k` in `r` variables.
G. Kalai, *Many triangulated spheres*, Discrete Comput. Geom. 3 (1988), 1–14, attaches to `M` a
shellable ball whose facets are unions of `k` pairs of adjacent vertices; the balls in L. J.
Billera, C. W. Lee, *A proof of the sufficiency of McMullen's conditions for f-vectors of simplicial
convex polytopes*, J. Combin. Theory Ser. A 31 (1981), 237–255, have facets of the same form. Here
the vertices are `0, …, 2 k + r + e - 1`, and a facet is given by the vertices that are not in it:
for a monomial `m` these are the numbers

`gap k m v = v + 2 (k - (m_v + m_{v+1} + … + m_{r-1}))` for `0 ≤ v < r`.

The rest of `0, …, 2 k + r - 1` consists of `k` pairs of adjacent numbers, and the last `e` vertices
are in all facets.

* `TopComb.GTheorem.ballFacet k e m`: the facet of the monomial `m`.
* `TopComb.GTheorem.squeezedBall k e M`: the complex with the facets `ballFacet k e m` for `m ∈ M`.
* `TopComb.GTheorem.exists_isShellingOrder_squeezedBall`: a shelling in which the restriction set of
  the facet of `m` has `deg m` elements.
* `TopComb.GTheorem.hNumber_squeezedBall`: `h_i` is the number of monomials of degree `i` in `M`.
* `TopComb.GTheorem.isCombinatorialBall_squeezedBall`: for `e ≥ 1` the complex is a combinatorial
  ball.
-/

@[expose] public section

open Finset PreAbstractSimplicialComplex

namespace TopComb.GTheorem

variable {r : ℕ}

/-! ### Tails and gaps -/

/-- The degree of a monomial in the variables with index at least `v`. -/
def tail (m : Fin r →₀ ℕ) (v : ℕ) : ℕ := ∑ u : Fin r, if v ≤ u then m u else 0

theorem tail_zero (m : Fin r →₀ ℕ) : tail m 0 = m.degree := by
  rw [Finsupp.degree_eq_sum, tail]
  exact sum_congr rfl fun u _ => ite_eq_left (Nat.zero_le _)

theorem tail_of_le (m : Fin r →₀ ℕ) {v : ℕ} (hv : r ≤ v) : tail m v = 0 :=
  sum_eq_zero fun u _ => ite_eq_right (by omega)

theorem tail_eq_add (m : Fin r →₀ ℕ) (v : Fin r) : tail m v = m v + tail m (v + 1) := by
  rw [tail, tail, ← add_sum_erase _ _ (mem_univ v), ← add_sum_erase _ (fun u : Fin r =>
    if (v : ℕ) + 1 ≤ u then m u else 0) (mem_univ v), ite_eq_left le_rfl, ite_eq_right (by omega),
    zero_add]
  refine congrArg _ (sum_congr rfl fun u hu => if_congr ?_ rfl rfl)
  have : (u : ℕ) ≠ v := fun h => (mem_erase.mp hu).1 (Fin.ext h)
  omega

theorem tail_add_single (m : Fin r →₀ ℕ) (u : Fin r) (n v : ℕ) :
    tail (m + Finsupp.single u n) v = tail m v + if v ≤ u then n else 0 := by
  have h : ∀ w : Fin r, (if v ≤ (w : ℕ) then (m + Finsupp.single u n) w else 0) =
      (if v ≤ (w : ℕ) then m w else 0) + if w = u then (if v ≤ (u : ℕ) then n else 0) else 0 := by
    intro w
    rw [Finsupp.add_apply, Finsupp.single_apply]
    by_cases h1 : w = u
    · subst h1
      rw [ite_eq_left rfl, ite_eq_left rfl]
      split_ifs <;> rfl
    · rw [ite_eq_right (Ne.symm h1), ite_eq_right h1]
      split_ifs <;> rfl
  rw [tail, sum_congr rfl fun w _ => h w, sum_add_distrib, sum_ite_eq' univ u,
    ite_eq_left (mem_univ u), tail]

theorem tail_le (m : Fin r →₀ ℕ) (v : ℕ) : tail m v ≤ m.degree := by
  rw [← tail_zero, tail, tail]
  exact sum_le_sum fun u _ => by split_ifs <;> omega

theorem eq_of_tail_eq {a b : Fin r →₀ ℕ} (h : ∀ v < r, tail a v = tail b v) : a = b := by
  ext v
  have h1 := tail_eq_add a v
  have h2 := tail_eq_add b v
  rw [h v v.2] at h1
  have h3 : tail a (v + 1) = tail b (v + 1) := by
    by_cases hv : (v : ℕ) + 1 < r
    · exact h _ hv
    · rw [tail_of_le a (by omega), tail_of_le b (by omega)]
  omega

/-- The sum of the numbers `tail m v`. The facets of the ball are ordered by this number. -/
def potential (m : Fin r →₀ ℕ) : ℕ := ∑ v ∈ range r, tail m v

/-- The vertex with index `v` that is not in the facet of `m`. -/
def gap (k : ℕ) (m : Fin r →₀ ℕ) (v : ℕ) : ℕ := v + 2 * (k - tail m v)

/-- The set of the vertices that are not in the facet of `m`. -/
def gapSet (k : ℕ) (m : Fin r →₀ ℕ) : Finset ℕ := (range r).image (gap k m)

/-- The facet of the squeezed ball that belongs to the monomial `m`. -/
def ballFacet (k e : ℕ) (m : Fin r →₀ ℕ) : Finset ℕ := range (2 * k + r + e) \ gapSet k m

variable {k e : ℕ} {a b m : Fin r →₀ ℕ}

theorem mem_gapSet {x : ℕ} : x ∈ gapSet k m ↔ ∃ v < r, gap k m v = x := by
  rw [gapSet, mem_image]
  exact ⟨fun ⟨v, hv, h⟩ => ⟨v, mem_range.mp hv, h⟩, fun ⟨v, hv, h⟩ => ⟨v, mem_range.mpr hv, h⟩⟩

theorem gap_succ (hm : m.degree ≤ k) (v : Fin r) :
    gap k m (v + 1) = gap k m v + 1 + 2 * m v := by
  have h1 := tail_eq_add m v
  have h2 := tail_le m v
  rw [gap, gap]
  omega

theorem gap_lt_gap (hm : m.degree ≤ k) {v w : ℕ} (hvw : v < w) (hw : w ≤ r) :
    gap k m v < gap k m w := by
  induction w, hvw using Nat.le_induction with
  | base =>
    have := gap_succ hm ⟨v, by omega⟩
    change gap k m v < gap k m (v + 1)
    dsimp only at this
    omega
  | succ w hvw ih =>
    have h1 := gap_succ hm ⟨w, by omega⟩
    have h2 := ih (by omega)
    dsimp only at h1
    omega

theorem gap_injOn (hm : m.degree ≤ k) {v w : ℕ} (hv : v ≤ r) (hw : w ≤ r)
    (h : gap k m v = gap k m w) : v = w := by
  rcases lt_trichotomy v w with h1 | h1 | h1
  · exact absurd h (gap_lt_gap hm h1 hw).ne
  · exact h1
  · exact absurd h (gap_lt_gap hm h1 hv).ne'

theorem gap_lt (hm : m.degree ≤ k) {v : ℕ} (hv : v < r) : gap k m v < 2 * k + r := by
  have := gap_lt_gap hm hv le_rfl
  rw [gap, gap, tail_of_le m le_rfl] at this
  rw [gap]
  omega

theorem gapSet_subset (hm : m.degree ≤ k) : gapSet k m ⊆ range (2 * k + r) := fun x hx => by
  obtain ⟨v, hv, rfl⟩ := mem_gapSet.mp hx
  exact mem_range.mpr (gap_lt hm hv)

theorem card_gapSet (hm : m.degree ≤ k) : (gapSet k m).card = r := by
  rw [gapSet, card_image_of_injOn, card_range]
  exact fun v hv w hw h => gap_injOn hm (mem_range.mp hv).le (mem_range.mp hw).le h

theorem card_ballFacet (hm : m.degree ≤ k) : (ballFacet k e m).card = 2 * k + e := by
  rw [ballFacet, card_sdiff_of_subset ((gapSet_subset hm).trans (range_mono (by omega))),
    card_range, card_gapSet hm]
  omega

/-- The parity of a missing vertex is the parity of the number of smaller missing vertices. -/
theorem parity_gapSet (hm : m.degree ≤ k) {x : ℕ} (hx : x ∈ gapSet k m) :
    x % 2 = ((gapSet k m).filter (· < x)).card % 2 := by
  obtain ⟨v, hv, rfl⟩ := mem_gapSet.mp hx
  have h : (gapSet k m).filter (· < gap k m v) = (range v).image (gap k m) := by
    ext y
    rw [mem_filter, mem_gapSet, mem_image]
    constructor
    · rintro ⟨⟨w, hw, rfl⟩, h⟩
      refine ⟨w, mem_range.mpr ?_, rfl⟩
      by_contra h1
      rcases Nat.lt_or_ge v w with h2 | h2
      · exact absurd h (gap_lt_gap hm h2 hw.le).le.not_gt
      · rw [show w = v by omega] at h
        exact lt_irrefl _ h
    · rintro ⟨w, hw, rfl⟩
      have := mem_range.mp hw
      exact ⟨⟨w, by omega, rfl⟩, gap_lt_gap hm this hv.le⟩
  rw [h, card_image_of_injOn, card_range, gap]
  · omega
  · exact fun x hx y hy h => gap_injOn hm (by have := mem_range.mp hx; omega)
      (by have := mem_range.mp hy; omega) h

/-! ### The restriction sets -/

/-- The set of the vertices `x` such that the facet of `m` without `x` is in an earlier facet. -/
def upperSet (k : ℕ) (m : Fin r →₀ ℕ) : Finset ℕ :=
  (univ : Finset (Fin r)).biUnion fun v => (Icc 1 (m v)).image fun t => gap k m v + 2 * t

theorem mem_upperSet {x : ℕ} :
    x ∈ upperSet k m ↔ ∃ v : Fin r, ∃ t, 1 ≤ t ∧ t ≤ m v ∧ gap k m v + 2 * t = x := by
  simp only [upperSet, mem_biUnion, mem_univ, true_and, mem_image, mem_Icc, and_assoc]

theorem card_upperSet (hm : m.degree ≤ k) : (upperSet k m).card = m.degree := by
  rw [upperSet, card_biUnion, Finsupp.degree_eq_sum]
  · refine sum_congr rfl fun v _ => ?_
    rw [card_image_of_injective _ fun x y h => by omega, Nat.card_Icc,
      Nat.add_sub_cancel]
  · have key : ∀ v w : Fin r, v < w → Disjoint ((Icc 1 (m v)).image fun t => gap k m v + 2 * t)
        ((Icc 1 (m w)).image fun t => gap k m w + 2 * t) := by
      intro v w hvw
      refine disjoint_left.mpr fun x hx hy => ?_
      obtain ⟨s, hs, rfl⟩ := mem_image.mp hx
      obtain ⟨t, ht, h⟩ := mem_image.mp hy
      rw [mem_Icc] at hs ht
      have h1 := gap_succ hm v
      have h2 : gap k m (v + 1) ≤ gap k m w := by
        rcases Nat.lt_or_ge ((v : ℕ) + 1) w with h3 | h3
        · exact (gap_lt_gap hm h3 w.2.le).le
        · rw [show (w : ℕ) = v + 1 by have := Fin.lt_def.mp hvw; omega]
      omega
    intro v _ w _ hvw
    rcases lt_or_gt_of_ne hvw with h | h
    · exact key v w h
    · exact (key w v h).symm

theorem gap_add_lt (hm : m.degree ≤ k) (v : Fin r) {t : ℕ} (ht : t ≤ m v) :
    gap k m v + 2 * t < gap k m (v + 1) := by
  have := gap_succ hm v
  omega

theorem upperSet_subset (hm : m.degree ≤ k) : upperSet k m ⊆ ballFacet k e m := by
  intro x hx
  obtain ⟨v, t, h1, h2, rfl⟩ := mem_upperSet.mp hx
  have h3 := gap_add_lt hm v h2
  refine mem_sdiff.mpr ⟨mem_range.mpr ?_, fun h => ?_⟩
  · have h4 : gap k m (v + 1) ≤ 2 * k + r := by
      rcases Nat.lt_or_ge ((v : ℕ) + 1) r with h | h
      · exact (gap_lt hm h).le
      · rw [gap]
        omega
    omega
  · obtain ⟨w, hw, h⟩ := mem_gapSet.mp h
    rcases Nat.lt_or_ge v w with h4 | h4
    · have : gap k m (v + 1) ≤ gap k m w := by
        rcases Nat.lt_or_ge ((v : ℕ) + 1) w with h5 | h5
        · exact (gap_lt_gap hm h5 hw.le).le
        · rw [show w = (v : ℕ) + 1 by omega]
      omega
    · have : gap k m w ≤ gap k m v := by
        rcases Nat.lt_or_ge w v with h5 | h5
        · exact (gap_lt_gap hm h5 v.2.le).le
        · rw [show w = (v : ℕ) by omega]
      omega

/-- If the facet of `b` does not come after the facet of `a` in the partial order of the tails, then
an element of the restriction set of `a` is not in the facet of `b`. -/
theorem exists_mem_upperSet (ha : a.degree ≤ k) {v : ℕ}
    (hv : tail b v < tail a v) : ∃ x ∈ upperSet k a, x ∉ ballFacet k e b := by
  classical
  let S := (range r).filter fun v => tail b v < tail a v
  have hvr : v < r := by
    by_contra h
    rw [tail_of_le a (by omega)] at hv
    omega
  have hS : S.Nonempty := ⟨v, mem_filter.mpr ⟨mem_range.mpr hvr, hv⟩⟩
  obtain ⟨h1, h2⟩ := mem_filter.mp (S.max'_mem hS)
  set w := S.max' hS with hw
  have hwr := mem_range.mp h1
  have h3 : tail a (w + 1) ≤ tail b (w + 1) := by
    by_contra h
    have hr : w + 1 < r := by
      by_contra h4
      rw [tail_of_le a (by omega)] at h
      omega
    have := S.le_max' _ (mem_filter.mpr ⟨mem_range.mpr hr, not_le.mp h⟩)
    omega
  have h4 := tail_eq_add a ⟨w, hwr⟩
  have h5 := tail_eq_add b ⟨w, hwr⟩
  have h6 := tail_le a w
  dsimp only at h4 h5
  refine ⟨gap k b w, mem_upperSet.mpr ⟨⟨w, hwr⟩, tail a w - tail b w, by omega, by omega, ?_⟩,
    fun h => (mem_sdiff.mp h).2 (mem_gapSet.mpr ⟨w, hwr, rfl⟩)⟩
  dsimp only
  rw [gap, gap]
  omega

theorem exists_mem_upperSet_of_ne (ha : a.degree ≤ k) (hne : b ≠ a)
    (h : potential b ≤ potential a) : ∃ x ∈ upperSet k a, x ∉ ballFacet k e b := by
  by_cases h1 : ∃ v, tail b v < tail a v
  · obtain ⟨v, hv⟩ := h1
    exact exists_mem_upperSet ha hv
  · push Not at h1
    refine absurd (eq_of_tail_eq fun v hv => ?_) hne
    have h2 : ∑ v ∈ range r, tail a v = ∑ v ∈ range r, tail b v :=
      le_antisymm (sum_le_sum fun v _ => h1 v) h
    exact ((sum_eq_sum_iff_of_le fun v _ => h1 v).mp h2 v (mem_range.mpr hv)).symm

theorem ballFacet_injOn (ha : a.degree ≤ k) (hb : b.degree ≤ k)
    (h : ballFacet k e a = ballFacet k e b) : a = b := by
  by_contra hne
  rcases le_total (potential b) (potential a) with h1 | h1
  · obtain ⟨x, hx, hx'⟩ := exists_mem_upperSet_of_ne (e := e) ha (Ne.symm hne) h1
    exact hx' (h ▸ upperSet_subset ha hx)
  · obtain ⟨x, hx, hx'⟩ := exists_mem_upperSet_of_ne (e := e) hb hne h1
    exact hx' (h ▸ upperSet_subset hb hx)

/-! ### The moves -/

section Moves

variable {M : Set (Fin r →₀ ℕ)}

/-- In a strongly stable order ideal `M` one can lower one of the tails of a monomial. -/
theorem exists_tail_sub (hM : IsLowerSet M) (hs : IsStronglyStable M) (ha : a ∈ M) (v : Fin r)
    {t : ℕ} (ht : t ≤ a v) :
    ∃ c ∈ M, tail c v + t = tail a v ∧ ∀ w, w ≠ (v : ℕ) → tail c w = tail a w := by
  induction t with
  | zero => exact ⟨a, ha, rfl, fun _ _ => rfl⟩
  | succ t ih =>
    obtain ⟨c, hc, h1, h2⟩ := ih (Nat.le_of_succ_le ht)
    have h3 := tail_eq_add c v
    have h4 := tail_eq_add a v
    rw [h2 (v + 1) (Nat.succ_ne_self _)] at h3
    have h5 : c v ≠ 0 := by omega
    set c' := c - Finsupp.single v 1 with hc'
    have h6 : c' + Finsupp.single v 1 = c :=
      tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (by omega))
    have h7 : ∀ w, tail c w = tail c' w + if w ≤ (v : ℕ) then 1 else 0 := fun w => by
      rw [← tail_add_single, h6]
    by_cases hv : (v : ℕ) = 0
    · refine ⟨c', hM tsub_le_self hc, ?_, fun w hw => ?_⟩
      · have := h7 v
        rw [ite_eq_left le_rfl] at this
        omega
      · have := h7 w
        rw [ite_eq_right (by omega), add_zero] at this
        rw [← this, h2 w hw]
    · let u : Fin r := ⟨v - 1, by omega⟩
      have hu : (u : ℕ) = v - 1 := rfl
      refine ⟨c' + Finsupp.single u 1, hs c hc u v (Fin.lt_def.mpr (by omega)) h5, ?_,
        fun w hw => ?_⟩
      · have := h7 v
        rw [ite_eq_left le_rfl] at this
        rw [tail_add_single, ite_eq_right (by omega)]
        omega
      · rw [tail_add_single, ← h2 w hw, h7 w]
        exact congrArg _ (if_congr (by omega) rfl rfl)

/-- The facet of `a` without an element `x` of the restriction set is in the facet of a monomial
with smaller potential. -/
theorem exists_erase_subset (hM : IsLowerSet M) (hs : IsStronglyStable M)
    (hk : ∀ m ∈ M, m.degree ≤ k) (ha : a ∈ M) {x : ℕ} (hx : x ∈ upperSet k a) :
    ∃ c ∈ M, potential c < potential a ∧ x ∉ ballFacet k e c ∧
      (ballFacet k e a).erase x ⊆ ballFacet k e c := by
  obtain ⟨v, t, h1, h2, rfl⟩ := mem_upperSet.mp hx
  obtain ⟨c, hc, h3, h4⟩ := exists_tail_sub hM hs ha v h2
  have hle := (tail_le a v).trans (hk a ha)
  have h5 : gap k c v = gap k a v + 2 * t := by
    rw [gap, gap]
    omega
  refine ⟨c, hc, ?_, fun h => (mem_sdiff.mp h).2 (mem_gapSet.mpr ⟨v, v.2, h5⟩), fun y hy => ?_⟩
  · refine sum_lt_sum (fun w _ => ?_) ⟨v, mem_range.mpr v.2, by omega⟩
    by_cases hw : w = (v : ℕ)
    · subst hw
      omega
    · exact (h4 w hw).le
  · obtain ⟨h6, h7⟩ := mem_erase.mp hy
    obtain ⟨h8, h9⟩ := mem_sdiff.mp h7
    refine mem_sdiff.mpr ⟨h8, fun h => ?_⟩
    obtain ⟨w, hw, rfl⟩ := mem_gapSet.mp h
    by_cases hwv : w = (v : ℕ)
    · subst hwv
      exact h6 h5
    · refine h9 (mem_gapSet.mpr ⟨w, hw, ?_⟩)
      rw [gap, gap, h4 w hwv]

end Moves

/-! ### The ball -/

/-- The **squeezed ball** of a set `M` of monomials: the complex with the facets `ballFacet k e m`
for `m ∈ M`. -/
def squeezedBall (k e : ℕ) (M : Finset (Fin r →₀ ℕ)) : PreAbstractSimplicialComplex ℕ where
  faces := {σ | σ.Nonempty ∧ ∃ m ∈ M, σ ⊆ ballFacet k e m}
  isRelLowerSet_faces := fun {_} ⟨h, m, hm, hs⟩ =>
    ⟨h, fun _ hle hne => ⟨hne, m, hm, hle.trans hs⟩⟩

variable {M : Finset (Fin r →₀ ℕ)}

theorem mem_squeezedBall {σ : Finset ℕ} :
    σ ∈ squeezedBall k e M ↔ σ.Nonempty ∧ ∃ m ∈ M, σ ⊆ ballFacet k e m := Iff.rfl

/-- The elements of a finite set in an order in which a given function does not decrease. -/
theorem exists_monotone_enumeration {α : Type*} (S : Finset α) (f : α → ℕ) :
    ∃ F : Fin S.card → α, Function.Injective F ∧ (∀ x, x ∈ S ↔ ∃ i, F i = x) ∧
      ∀ i j, i ≤ j → f (F i) ≤ f (F j) := by
  let g : Fin S.card → α := fun i => (S.equivFin.symm i).1
  let σ := Tuple.sort (f ∘ g)
  refine ⟨g ∘ σ, (Subtype.val_injective.comp S.equivFin.symm.injective).comp σ.injective,
    fun x => ⟨fun hx => ⟨σ.symm (S.equivFin ⟨x, hx⟩), ?_⟩, ?_⟩, fun i j hij =>
      Tuple.monotone_sort (f ∘ g) hij⟩
  · change (S.equivFin.symm (σ (σ.symm _))).1 = x
    rw [Equiv.apply_symm_apply, Equiv.symm_apply_apply]
  · rintro ⟨i, rfl⟩
    exact (S.equivFin.symm (σ i)).2

section Shelling

variable (hM : IsLowerSet (M : Set (Fin r →₀ ℕ))) (hs : IsStronglyStable (M : Set (Fin r →₀ ℕ)))
  (hk : ∀ m ∈ M, m.degree ≤ k)
include hM hs hk

/-- **The shelling of a squeezed ball.** The restriction sets have `deg m` elements. -/
theorem exists_isShellingOrder_squeezedBall {D : ℕ} (hD : 2 * k + e = D + 1) :
    ∃ F : Fin M.card → (Fin r →₀ ℕ), Function.Injective F ∧ (∀ m, m ∈ M ↔ ∃ i, F i = m) ∧
      IsShellingOrder D (fun i => ballFacet k e (F i)) ∧
      squeezedBall k e M = ofFacets (fun i => ballFacet k e (F i)) ∧
      ∀ i, (restrictionSet (fun i => ballFacet k e (F i)) i).card = (F i).degree := by
  obtain ⟨F, hF, hFM, hmono⟩ := exists_monotone_enumeration M potential
  have hmem : ∀ i, F i ∈ M := fun i => (hFM _).mpr ⟨i, rfl⟩
  have hdeg : ∀ i, (F i).degree ≤ k := fun i => hk _ (hmem i)
  have hback : ∀ j, ∀ x ∈ upperSet k (F j), ∃ l < j, x ∉ ballFacet k e (F l) ∧
      (ballFacet k e (F j)).erase x ⊆ ballFacet k e (F l) := fun j x hx => by
    obtain ⟨c, hc, h1, h2, h3⟩ := exists_erase_subset (e := e) hM hs hk (hmem j) hx
    obtain ⟨l, rfl⟩ := (hFM c).mp hc
    exact ⟨l, not_le.mp fun h => h1.not_ge (hmono _ _ h), h2, h3⟩
  refine ⟨F, hF, hFM, isShellingOrder_iff_finset.mpr
    ⟨fun j => (card_ballFacet (hdeg j)).trans hD, fun i j hij => ?_⟩, ?_, fun j => ?_⟩
  · obtain ⟨x, hx, hx'⟩ := exists_mem_upperSet_of_ne (e := e) (hdeg j)
      (fun h => hij.ne (hF h)) (hmono i j hij.le)
    obtain ⟨l, hl, h1, h2⟩ := hback j x hx
    have h3 : ballFacet k e (F l) ∩ ballFacet k e (F j) = (ballFacet k e (F j)).erase x := by
      ext y
      rw [mem_inter, mem_erase]
      constructor
      · rintro ⟨h4, h5⟩
        exact ⟨fun h => h1 (h ▸ h4), h5⟩
      · exact fun h => ⟨h2 (mem_erase.mpr h), h.2⟩
    refine ⟨l, x, hl, upperSet_subset (hdeg j) hx, ?_, h3⟩
    rw [h3]
    intro y hy
    rw [mem_inter] at hy
    exact mem_erase.mpr ⟨fun h => hx' (h ▸ hy.1), hy.2⟩
  · ext σ
    refine (mem_squeezedBall.trans (and_congr_right fun _ => ?_)).trans mem_ofFacets_iff.symm
    constructor
    · rintro ⟨m, hm, h⟩
      obtain ⟨i, rfl⟩ := (hFM m).mp hm
      exact ⟨i, h⟩
    · rintro ⟨i, h⟩
      exact ⟨_, hmem i, h⟩
  · rw [← card_upperSet (hdeg j)]
    congr 1
    ext x
    rw [mem_restrictionSet_iff_erase_subset]
    constructor
    · rintro ⟨-, i, hi, h⟩
      obtain ⟨y, hy, hy'⟩ := exists_mem_upperSet_of_ne (e := e) (hdeg j)
        (fun h => hi.ne (hF h)) (hmono i j hi.le)
      have : y = x := by
        by_contra hne
        exact hy' (h (mem_erase.mpr ⟨hne, upperSet_subset (hdeg j) hy⟩))
      exact this ▸ hy
    · intro hx
      obtain ⟨l, hl, -, h2⟩ := hback j x hx
      exact ⟨upperSet_subset (hdeg j) hx, l, hl, h2⟩

/-- **The h-numbers of a squeezed ball** count the monomials of each degree. -/
theorem hNumber_squeezedBall (hne : M.Nonempty) (hke : 1 ≤ 2 * k + e) (i : ℕ) :
    (squeezedBall k e M).hNumber (2 * k + e) i = ((M.filter fun m => m.degree = i).card : ℤ) := by
  obtain ⟨D, hD⟩ : ∃ D, 2 * k + e = D + 1 := ⟨2 * k + e - 1, by omega⟩
  obtain ⟨F, hF, hFM, h1, h2, h3⟩ := exists_isShellingOrder_squeezedBall hM hs hk hD
  rw [h2, hD, h1.hNumber_ofFacets (card_pos.mpr hne), Nat.cast_inj, ← card_map ⟨F, hF⟩]
  congr 1
  ext m
  rw [mem_map, mem_filter, hFM]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨⟨j, rfl⟩, (h3 j).symm.trans (mem_filter.mp hj).2⟩
  · rintro ⟨⟨j, rfl⟩, hj⟩
    exact ⟨j, mem_filter.mpr ⟨mem_univ _, (h3 j).trans hj⟩, rfl⟩

theorem isShellable_squeezedBall {D : ℕ} (hD : 2 * k + e = D + 1) :
    (squeezedBall k e M).IsShellable D := by
  obtain ⟨F, -, -, h1, h2, -⟩ := exists_isShellingOrder_squeezedBall hM hs hk hD
  exact isShellable_iff.mpr ⟨_, _, h1, h2⟩

end Shelling

section Pseudomanifold

variable (hk : ∀ m ∈ M, m.degree ≤ k) {D : ℕ} (hD : 2 * k + e = D + 1)
include hk hD

theorem exists_eq_ballFacet {σ : Finset ℕ} (hσ : σ ∈ squeezedBall k e M) (hc : σ.card = D + 1) :
    ∃ m ∈ M, σ = ballFacet k e m := by
  obtain ⟨-, m, hm, h⟩ := mem_squeezedBall.mp hσ
  exact ⟨m, hm, eq_of_subset_of_card_le h (by rw [card_ballFacet (hk m hm), hc, hD])⟩

/-- The missing vertices of a facet that contains a face `ρ` of codimension one. -/
theorem gapSet_eq_erase {ρ : Finset ℕ} (hρ : ρ.card = D) (hm : m ∈ M) (h : ρ ⊆ ballFacet k e m) :
    ∃ x ∈ range (2 * k + r + e) \ ρ, gapSet k m = (range (2 * k + r + e) \ ρ).erase x ∧
      ballFacet k e m = insert x ρ := by
  have h1 := card_ballFacet (e := e) (hk m hm)
  have h2 : (ballFacet k e m \ ρ).card = 1 := by
    rw [card_sdiff_of_subset h, h1, hD, hρ]
    omega
  obtain ⟨x, hx⟩ := card_eq_one.mp h2
  have h3 : x ∈ ballFacet k e m \ ρ := hx ▸ mem_singleton_self x
  have h4 : ballFacet k e m = insert x ρ := by
    rw [← sdiff_union_of_subset h, hx]
    rfl
  obtain ⟨h5, h6⟩ := mem_sdiff.mp h3
  refine ⟨x, mem_sdiff.mpr ⟨(mem_sdiff.mp h5).1, h6⟩, ?_, h4⟩
  have h7 : gapSet k m = range (2 * k + r + e) \ ballFacet k e m := by
    rw [ballFacet, Finset.sdiff_sdiff_eq_self
      ((gapSet_subset (hk m hm)).trans (range_mono (by omega)))]
  rw [h7, h4]
  ext y
  simp only [mem_sdiff, mem_insert, mem_erase]
  tauto

omit hD in
/-- A face of codimension one is not contained in three facets. -/
theorem not_lt_lt {ρ : Finset ℕ} {m₁ m₃ : Fin r →₀ ℕ} (h₁ : m₁ ∈ M) (h₃ : m₃ ∈ M)
    {x₁ x₂ x₃ : ℕ} (hx₁ : x₁ ∈ range (2 * k + r + e) \ ρ) (hx₂ : x₂ ∈ range (2 * k + r + e) \ ρ)
    (hg₁ : gapSet k m₁ = (range (2 * k + r + e) \ ρ).erase x₁)
    (hg₃ : gapSet k m₃ = (range (2 * k + r + e) \ ρ).erase x₃) (h12 : x₁ < x₂) (h23 : x₂ < x₃) :
    False := by
  set H := range (2 * k + r + e) \ ρ
  have e₁ := parity_gapSet (hk m₁ h₁) (x := x₂) (hg₁ ▸ mem_erase.mpr ⟨h12.ne', hx₂⟩)
  have e₃ := parity_gapSet (hk m₃ h₃) (x := x₂) (hg₃ ▸ mem_erase.mpr ⟨h23.ne, hx₂⟩)
  rw [hg₁, filter_erase, card_erase_of_mem (mem_filter.mpr ⟨hx₁, h12⟩)] at e₁
  rw [hg₃, filter_erase, erase_eq_of_notMem fun h => (mem_filter.mp h).2.not_gt h23] at e₃
  have : 0 < (H.filter (· < x₂)).card := card_pos.mpr ⟨x₁, mem_filter.mpr ⟨hx₁, h12⟩⟩
  omega

theorem isWeakPseudomanifold_squeezedBall (hpure : (squeezedBall k e M).IsPure D) :
    (squeezedBall k e M).IsWeakPseudomanifold D := by
  refine isWeakPseudomanifold_iff.mpr ⟨hpure, fun ρ hρ => ?_⟩
  obtain ⟨-, hc⟩ := isRidge_iff.mp hρ
  by_contra h
  rw [not_le] at h
  have hfin : ((squeezedBall k e M).incidentFacets D ρ).Finite := by
    refine (M.image (ballFacet k e)).finite_toSet.subset fun σ hσ => ?_
    rw [incidentFacets_def] at hσ
    obtain ⟨m, hm, rfl⟩ := exists_eq_ballFacet hk hD hσ.1 hσ.2.2
    exact mem_coe.mpr (mem_image_of_mem _ hm)
  rw [← hfin.cast_ncard_eq] at h
  obtain ⟨σ₁, h1, σ₂, h2, σ₃, h3, h12, h13, h23⟩ :=
    (Set.two_lt_ncard hfin).mp (by exact_mod_cast h)
  have key : ∀ σ ∈ (squeezedBall k e M).incidentFacets D ρ, ∃ m ∈ M,
      ∃ x ∈ range (2 * k + r + e) \ ρ, gapSet k m = (range (2 * k + r + e) \ ρ).erase x ∧
        σ = insert x ρ := by
    intro σ hσ
    rw [incidentFacets_def] at hσ
    obtain ⟨m, hm, rfl⟩ := exists_eq_ballFacet hk hD hσ.1 hσ.2.2
    exact ⟨m, hm, gapSet_eq_erase hk hD hc hm hσ.2.1⟩
  obtain ⟨m₁, a₁, x₁, b₁, c₁, rfl⟩ := key _ h1
  obtain ⟨m₂, a₂, x₂, b₂, c₂, rfl⟩ := key _ h2
  obtain ⟨m₃, a₃, x₃, b₃, c₃, rfl⟩ := key _ h3
  have d12 : x₁ ≠ x₂ := fun h => h12 (h ▸ rfl)
  have d13 : x₁ ≠ x₃ := fun h => h13 (h ▸ rfl)
  have d23 : x₂ ≠ x₃ := fun h => h23 (h ▸ rfl)
  rcases lt_or_gt_of_ne d12 with l12 | l12 <;> rcases lt_or_gt_of_ne d13 with l13 | l13 <;>
    rcases lt_or_gt_of_ne d23 with l23 | l23
  · exact not_lt_lt hk a₁ a₃ b₁ b₂ c₁ c₃ l12 l23
  · exact not_lt_lt hk a₁ a₂ b₁ b₃ c₁ c₂ l13 l23
  · omega
  · exact not_lt_lt hk a₃ a₂ b₃ b₁ c₃ c₂ l13 l12
  · exact not_lt_lt hk a₂ a₃ b₂ b₁ c₂ c₃ l12 l13
  · omega
  · exact not_lt_lt hk a₂ a₁ b₂ b₃ c₂ c₁ l23 l13
  · exact not_lt_lt hk a₃ a₁ b₃ b₂ c₃ c₁ l23 l12

/-- The facet of `m` without the last vertex is in only one facet. -/
theorem isBoundaryRidge_squeezedBall (he : 1 ≤ e) (hD1 : 1 ≤ D) (hm : m ∈ M) :
    (squeezedBall k e M).IsBoundaryRidge D ((ballFacet k e m).erase (2 * k + r + e - 1)) := by
  set z := 2 * k + r + e - 1 with hz
  have hzg : ∀ m ∈ M, z ∉ gapSet k m := fun m hm h => by
    have := mem_range.mp (gapSet_subset (hk m hm) h)
    omega
  have hzm : ∀ m ∈ M, z ∈ ballFacet k e m := fun m hm =>
    mem_sdiff.mpr ⟨mem_range.mpr (by omega), hzg m hm⟩
  have hc : ((ballFacet k e m).erase z).card = D := by
    rw [card_erase_of_mem (hzm m hm), card_ballFacet (hk m hm), hD, Nat.add_sub_cancel]
  refine isBoundaryRidge_iff.mpr ⟨isRidge_iff.mpr ⟨mem_squeezedBall.mpr
    ⟨card_pos.mp (by omega), m, hm, erase_subset _ _⟩, hc⟩, ?_⟩
  refine Set.encard_eq_one.mpr ⟨ballFacet k e m, Set.ext fun σ => ?_⟩
  rw [incidentFacets_def, Set.mem_singleton_iff]
  constructor
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨m', hm', rfl⟩ := exists_eq_ballFacet hk hD h1 h3
    refine (eq_of_subset_of_card_le (fun y hy => ?_) ?_).symm
    · by_cases h : y = z
      · exact h ▸ hzm m' hm'
      · exact h2 (mem_erase.mpr ⟨h, hy⟩)
    · rw [card_ballFacet (hk m hm), card_ballFacet (hk m' hm')]
  · rintro rfl
    exact ⟨mem_squeezedBall.mpr ⟨⟨z, hzm m hm⟩, m, hm, Subset.rfl⟩, erase_subset _ _,
      (card_ballFacet (hk m hm)).trans hD⟩

end Pseudomanifold

/-- **Squeezed balls are balls** (G. Kalai, *Many triangulated spheres*, 1988). -/
theorem isCombinatorialBall_squeezedBall (hM : IsLowerSet (M : Set (Fin r →₀ ℕ)))
    (hs : IsStronglyStable (M : Set (Fin r →₀ ℕ))) (hk : ∀ m ∈ M, m.degree ≤ k) (hne : M.Nonempty)
    (he : 1 ≤ e) {D : ℕ} (hD1 : 1 ≤ D) (hD : 2 * k + e = D + 1) :
    IsCombinatorialBall (squeezedBall k e M) D := by
  have h := isShellable_squeezedBall hM hs hk hD
  obtain ⟨m, hm⟩ := hne
  exact isCombinatorialBall_of_isShellable hD1 h
    (isWeakPseudomanifold_squeezedBall hk hD h.isPure)
    (isBoundaryRidge_squeezedBall hk hD he hD1 hm)

end TopComb.GTheorem
