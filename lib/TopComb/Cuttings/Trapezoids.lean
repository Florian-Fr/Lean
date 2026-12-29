module

public import TopComb.Cuttings.HyperplaneCuttings
public import TopComb.KSets.PlanarLines

@[expose] public section

/-!
# Trapezoids

A **generalized trapezoid** in the plane is a set that is bounded by at most two vertical lines, on
the left and on the right, and by at most two lines `y = a x + b`, below and above. Each of the four
sides may be missing. If the two lines meet on one of the vertical lines, then the trapezoid is a
triangle.

## Main definitions

* `trapezoid L R g h`: the points `(x, y)` with `L ≤ x ≤ R` and `g x ≤ y ≤ h x`. The abscissas `L`,
  `R` and the lines `g`, `h` are elements of `Option`, and there is no condition for `none`.
* `openTrapezoid L R g h`: the same with strict inequalities.

## Main results

* `interior_trapezoid`, `closure_openTrapezoid`: if the open trapezoid is not empty, it is the
  interior of the trapezoid, and the trapezoid is its closure.
* `exists_triangles_trapezoid`: **a trapezoid is a union of at most two generalized triangles** with
  disjoint interiors.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Sections 4.7 and 6.5.
-/

noncomputable section

open Module Set Filter Topology TopComb.KSets

namespace TopComb.Cuttings

variable {L R : Option ℝ} {g h : Option (ℝ × ℝ)} {p q : ℝ × ℝ}

/-- **A generalized trapezoid**: the points `(x, y)` with `L ≤ x ≤ R` that lie above the line `g`
and below the line `h` or on these lines. The sides with the value `none` are missing. -/
def trapezoid (L R : Option ℝ) (g h : Option (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  {p | (∀ c ∈ L, c ≤ p.1) ∧ (∀ c ∈ R, p.1 ≤ c) ∧ (∀ ℓ ∈ g, lineHeight ℓ p.1 ≤ p.2) ∧
    ∀ ℓ ∈ h, p.2 ≤ lineHeight ℓ p.1}

/-- **An open trapezoid**: the points `(x, y)` with `L < x < R` strictly between the lines `g` and
`h`. The sides with the value `none` are missing. -/
def openTrapezoid (L R : Option ℝ) (g h : Option (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  {p | (∀ c ∈ L, c < p.1) ∧ (∀ c ∈ R, p.1 < c) ∧ (∀ ℓ ∈ g, lineHeight ℓ p.1 < p.2) ∧
    ∀ ℓ ∈ h, p.2 < lineHeight ℓ p.1}

theorem mem_trapezoid : p ∈ trapezoid L R g h ↔ (∀ c ∈ L, c ≤ p.1) ∧ (∀ c ∈ R, p.1 ≤ c) ∧
    (∀ ℓ ∈ g, lineHeight ℓ p.1 ≤ p.2) ∧ ∀ ℓ ∈ h, p.2 ≤ lineHeight ℓ p.1 := Iff.rfl

theorem mem_openTrapezoid : p ∈ openTrapezoid L R g h ↔ (∀ c ∈ L, c < p.1) ∧ (∀ c ∈ R, p.1 < c) ∧
    (∀ ℓ ∈ g, lineHeight ℓ p.1 < p.2) ∧ ∀ ℓ ∈ h, p.2 < lineHeight ℓ p.1 := Iff.rfl

theorem openTrapezoid_subset : openTrapezoid L R g h ⊆ trapezoid L R g h := fun _ hp =>
  ⟨fun c hc => (hp.1 c hc).le, fun c hc => (hp.2.1 c hc).le, fun c hc => (hp.2.2.1 c hc).le,
    fun c hc => (hp.2.2.2 c hc).le⟩

theorem continuous_lineHeight (ℓ : ℝ × ℝ) : Continuous (lineHeight ℓ) := by
  unfold lineHeight
  fun_prop

theorem lineHeight_combo (ℓ : ℝ × ℝ) {s t : ℝ} (hst : s + t = 1) (x y : ℝ) :
    lineHeight ℓ (s * x + t * y) = s * lineHeight ℓ x + t * lineHeight ℓ y := by
  unfold lineHeight
  linear_combination (-ℓ.2) * hst

private theorem isOpen_option {α : Type*} (o : Option α) {P : α → ℝ × ℝ → Prop}
    (hP : ∀ a, IsOpen {p | P a p}) : IsOpen {p | ∀ a ∈ o, P a p} := by
  cases o with
  | none => simp
  | some a => simpa using hP a

private theorem isClosed_option {α : Type*} (o : Option α) {P : α → ℝ × ℝ → Prop}
    (hP : ∀ a, IsClosed {p | P a p}) : IsClosed {p | ∀ a ∈ o, P a p} := by
  cases o with
  | none => simp
  | some a => simpa using hP a

theorem isOpen_openTrapezoid : IsOpen (openTrapezoid L R g h) := by
  have h1 := fun ℓ => (continuous_lineHeight ℓ).comp continuous_fst (Y := ℝ) (X := ℝ × ℝ)
  exact (isOpen_option L fun c => isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_option R fun c => isOpen_lt continuous_fst continuous_const).inter
      ((isOpen_option g fun ℓ => isOpen_lt (h1 ℓ) continuous_snd).inter
        (isOpen_option h fun ℓ => isOpen_lt continuous_snd (h1 ℓ))))

theorem isClosed_trapezoid : IsClosed (trapezoid L R g h) := by
  have h1 := fun ℓ => (continuous_lineHeight ℓ).comp continuous_fst (Y := ℝ) (X := ℝ × ℝ)
  exact (isClosed_option L fun c => isClosed_le continuous_const continuous_fst).inter
    ((isClosed_option R fun c => isClosed_le continuous_fst continuous_const).inter
      ((isClosed_option g fun ℓ => isClosed_le (h1 ℓ) continuous_snd).inter
        (isClosed_option h fun ℓ => isClosed_le continuous_snd (h1 ℓ))))

/-- A point of a trapezoid and a point of the open trapezoid span a segment whose points, apart from
the first one, belong to the open trapezoid. -/
theorem combo_mem_openTrapezoid (hp : p ∈ trapezoid L R g h) (hq : q ∈ openTrapezoid L R g h)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 < t) (hst : s + t = 1) : s • p + t • q ∈
      openTrapezoid L R g h := by
  refine ⟨fun c hc => ?_, fun c hc => ?_, fun c hc => ?_, fun c hc => ?_⟩
  · have h1 := mul_le_mul_of_nonneg_left (hp.1 c hc) hs
    have h2 := mul_lt_mul_of_pos_left (hq.1 c hc) ht
    have h3 : s * c + t * c = c := by rw [← add_mul, hst, one_mul]
    simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    linarith
  · have h1 := mul_le_mul_of_nonneg_left (hp.2.1 c hc) hs
    have h2 := mul_lt_mul_of_pos_left (hq.2.1 c hc) ht
    have h3 : s * c + t * c = c := by rw [← add_mul, hst, one_mul]
    simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    linarith
  · have h1 := mul_le_mul_of_nonneg_left (hp.2.2.1 c hc) hs
    have h2 := mul_lt_mul_of_pos_left (hq.2.2.1 c hc) ht
    simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, Prod.snd_add, Prod.smul_snd]
    rw [lineHeight_combo c hst]
    linarith
  · have h1 := mul_le_mul_of_nonneg_left (hp.2.2.2 c hc) hs
    have h2 := mul_lt_mul_of_pos_left (hq.2.2.2 c hc) ht
    simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, Prod.snd_add, Prod.smul_snd]
    rw [lineHeight_combo c hst]
    linarith

theorem convex_openTrapezoid : Convex ℝ (openTrapezoid L R g h) := by
  rw [convex_iff_forall_pos]
  exact fun p hp q hq s t hs ht hst =>
    combo_mem_openTrapezoid (openTrapezoid_subset hp) hq hs.le ht hst

/-- **The closure of an open trapezoid** that is not empty. -/
theorem closure_openTrapezoid (hne : (openTrapezoid L R g h).Nonempty) :
    closure (openTrapezoid L R g h) = trapezoid L R g h := by
  refine Subset.antisymm (closure_minimal openTrapezoid_subset isClosed_trapezoid) fun p hp => ?_
  obtain ⟨q, hq⟩ := hne
  have hc : Continuous fun t : ℝ => (1 - t) • p + t • q := by fun_prop
  have h1 : Tendsto (fun t : ℝ => (1 - t) • p + t • q) (𝓝[>] 0) (𝓝 p) := by
    have h2 := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa using h2
  refine mem_closure_of_tendsto h1 ?_
  filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
  exact combo_mem_openTrapezoid hp hq (by linarith [ht.2]) ht.1 (by ring)

/-- **The interior of a trapezoid**, if the open trapezoid is not empty. -/
theorem interior_trapezoid (hne : (openTrapezoid L R g h).Nonempty) :
    interior (trapezoid L R g h) = openTrapezoid L R g h := by
  have h1 : (interior (openTrapezoid L R g h)).Nonempty := by
    rwa [isOpen_openTrapezoid.interior_eq]
  rw [← closure_openTrapezoid hne,
    convex_openTrapezoid.interior_closure_eq_interior_of_nonempty_interior h1,
    isOpen_openTrapezoid.interior_eq]

/-! ### Triangles -/

/-- The affine form `(x, y) ↦ a x + b y + c`. -/
def planeForm (a b c : ℝ) : ℝ × ℝ →ᵃ[ℝ] ℝ :=
  (a • LinearMap.fst ℝ ℝ ℝ + b • LinearMap.snd ℝ ℝ ℝ).toAffineMap + AffineMap.const ℝ (ℝ × ℝ) c

@[simp] theorem planeForm_apply (a b c : ℝ) (p : ℝ × ℝ) :
    planeForm a b c p = a * p.1 + b * p.2 + c := rfl

/-- An intersection of three closed half-planes is a generalized triangle. -/
theorem isGeneralizedSimplex_of_three (g₁ g₂ g₃ : ℝ × ℝ →ᵃ[ℝ] ℝ) :
    IsGeneralizedSimplex {p | 0 ≤ g₁ p ∧ 0 ≤ g₂ p ∧ 0 ≤ g₃ p} := by
  have hd : finrank ℝ (ℝ × ℝ) + 1 = 3 := by simp
  unfold IsGeneralizedSimplex
  rw [hd]
  refine ⟨![g₁, g₂, g₃], ?_⟩
  ext x
  simp [Fin.forall_fin_succ]

private theorem exists_form_left (L : Option ℝ) :
    ∃ g : ℝ × ℝ →ᵃ[ℝ] ℝ, ∀ p : ℝ × ℝ, 0 ≤ g p ↔ ∀ c ∈ L, c ≤ p.1 := by
  cases L with
  | none => exact ⟨planeForm 0 0 0, by simp⟩
  | some c => exact ⟨planeForm 1 0 (-c), by simp⟩

private theorem exists_form_right (R : Option ℝ) :
    ∃ g : ℝ × ℝ →ᵃ[ℝ] ℝ, ∀ p : ℝ × ℝ, 0 ≤ g p ↔ ∀ c ∈ R, p.1 ≤ c := by
  cases R with
  | none => exact ⟨planeForm 0 0 0, by simp⟩
  | some c => exact ⟨planeForm (-1) 0 c, by simp⟩

private theorem exists_form_below (g : Option (ℝ × ℝ)) :
    ∃ f : ℝ × ℝ →ᵃ[ℝ] ℝ, ∀ p : ℝ × ℝ, 0 ≤ f p ↔ ∀ ℓ ∈ g, lineHeight ℓ p.1 ≤ p.2 := by
  cases g with
  | none => exact ⟨planeForm 0 0 0, by simp⟩
  | some ℓ =>
    refine ⟨planeForm (-ℓ.1) 1 (-ℓ.2), fun p => ?_⟩
    simp only [planeForm_apply, Option.mem_def, Option.some.injEq, forall_eq', lineHeight]
    constructor <;> intro h <;> linarith

private theorem exists_form_above (g : Option (ℝ × ℝ)) :
    ∃ f : ℝ × ℝ →ᵃ[ℝ] ℝ, ∀ p : ℝ × ℝ, 0 ≤ f p ↔ ∀ ℓ ∈ g, p.2 ≤ lineHeight ℓ p.1 := by
  cases g with
  | none => exact ⟨planeForm 0 0 0, by simp⟩
  | some ℓ =>
    refine ⟨planeForm ℓ.1 (-1) ℓ.2, fun p => ?_⟩
    simp only [planeForm_apply, Option.mem_def, Option.some.injEq, forall_eq', lineHeight]
    constructor <;> intro h <;> linarith

/-- A trapezoid with a missing side is a generalized triangle. -/
theorem isGeneralizedSimplex_trapezoid (hn : L = none ∨ R = none ∨ g = none ∨ h = none) :
    IsGeneralizedSimplex (trapezoid L R g h) := by
  obtain ⟨fL, hL⟩ := exists_form_left L
  obtain ⟨fR, hR⟩ := exists_form_right R
  obtain ⟨fg, hg⟩ := exists_form_below g
  obtain ⟨fh, hh⟩ := exists_form_above h
  rcases hn with rfl | rfl | rfl | rfl
  · convert isGeneralizedSimplex_of_three fR fg fh using 1
    ext p
    simp [mem_trapezoid, hR, hg, hh]
  · convert isGeneralizedSimplex_of_three fL fg fh using 1
    ext p
    simp [mem_trapezoid, hL, hg, hh]
  · convert isGeneralizedSimplex_of_three fL fR fh using 1
    ext p
    simp [mem_trapezoid, hL, hR, hh]
  · convert isGeneralizedSimplex_of_three fL fR fg using 1
    ext p
    simp [mem_trapezoid, hL, hR, hg]

/-- The line through two points with different abscissas. -/
theorem exists_lineHeight_eq {a b : ℝ} (hab : a ≠ b) (y z : ℝ) :
    ∃ ℓ, lineHeight ℓ a = y ∧ lineHeight ℓ b = z := by
  have h1 : b - a ≠ 0 := sub_ne_zero.2 hab.symm
  refine ⟨((z - y) / (b - a), y - (z - y) / (b - a) * a), ?_, ?_⟩ <;>
    simp only [lineHeight] <;> field_simp <;> ring

/-- Two lines and three abscissas `a ≤ x ≤ b`: the difference at `x` is a convex combination. -/
theorem lineHeight_le_of_mem_Icc {ℓ ℓ' : ℝ × ℝ} {a b x : ℝ} (hx : x ∈ Icc a b)
    (ha : lineHeight ℓ a ≤ lineHeight ℓ' a) (hb : lineHeight ℓ b ≤ lineHeight ℓ' b) :
    lineHeight ℓ x ≤ lineHeight ℓ' x := by
  rcases hx.1.eq_or_lt with rfl | h1
  · exact ha
  have h2 : a < b := h1.trans_le hx.2
  simp only [lineHeight] at *
  have h3 := mul_le_mul_of_nonneg_left ha (sub_nonneg.2 hx.2)
  have h4 := mul_le_mul_of_nonneg_left hb (sub_nonneg.2 hx.1)
  have h5 : 0 < b - a := sub_pos.2 h2
  nlinarith

/-- If `ℓ' ≤ ℓ` at `c` and `ℓ < ℓ'` at a point `x > c`, then `ℓ ≤ ℓ'` holds only at points
`z ≥ c`. -/
private theorem le_of_lineHeight {ℓ ℓ' : ℝ × ℝ} {c x z : ℝ} (hc : lineHeight ℓ' c ≤ lineHeight ℓ c)
    (hx : lineHeight ℓ x < lineHeight ℓ' x) (hz : lineHeight ℓ z ≤ lineHeight ℓ' z)
    (hcx : c < x) : c ≤ z := by
  by_contra! h1
  simp only [lineHeight] at *
  nlinarith [mul_nonneg (sub_nonneg.2 hc) (sub_pos.2 hcx).le, mul_pos (sub_pos.2 hx) (sub_pos.2 h1),
    mul_nonneg (sub_nonneg.2 hz) (sub_pos.2 hcx).le, mul_pos (sub_pos.2 h1) (sub_pos.2 hcx)]

private theorem le_of_lineHeight' {ℓ ℓ' : ℝ × ℝ} {c x z : ℝ} (hc : lineHeight ℓ' c ≤ lineHeight ℓ c)
    (hx : lineHeight ℓ x < lineHeight ℓ' x) (hz : lineHeight ℓ z ≤ lineHeight ℓ' z)
    (hcx : x < c) : z ≤ c := by
  by_contra! h1
  simp only [lineHeight] at *
  nlinarith [mul_nonneg (sub_nonneg.2 hc) (sub_pos.2 hcx).le, mul_pos (sub_pos.2 hx) (sub_pos.2 h1),
    mul_nonneg (sub_nonneg.2 hz) (sub_pos.2 hcx).le, mul_pos (sub_pos.2 h1) (sub_pos.2 hcx)]

/-- **A trapezoid is a union of at most two generalized triangles** with interior points and
disjoint interiors. If all four sides are present, then it is divided by a diagonal. -/
theorem exists_triangles_trapezoid (hne : (openTrapezoid L R g h).Nonempty) :
    ∃ 𝒟 : Finset (Set (ℝ × ℝ)), 𝒟.card ≤ 2 ∧
      (∀ Δ ∈ 𝒟, IsGeneralizedSimplex Δ ∧ (interior Δ).Nonempty ∧ Δ ⊆ trapezoid L R g h) ∧
      trapezoid L R g h ⊆ ⋃ Δ ∈ 𝒟, Δ ∧ (𝒟 : Set (Set (ℝ × ℝ))).PairwiseDisjoint interior := by
  classical
  -- a single triangle
  have h1 : IsGeneralizedSimplex (trapezoid L R g h) → ∃ 𝒟 : Finset (Set (ℝ × ℝ)), 𝒟.card ≤ 2 ∧
      (∀ Δ ∈ 𝒟, IsGeneralizedSimplex Δ ∧ (interior Δ).Nonempty ∧ Δ ⊆ trapezoid L R g h) ∧
      trapezoid L R g h ⊆ ⋃ Δ ∈ 𝒟, Δ ∧ (𝒟 : Set (Set (ℝ × ℝ))).PairwiseDisjoint interior :=
    fun h1 => ⟨{trapezoid L R g h}, by simp, by simpa [interior_trapezoid hne] using ⟨h1, hne⟩,
      by simp, by simp⟩
  by_cases hn : L = none ∨ R = none ∨ g = none ∨ h = none
  · exact h1 (isGeneralizedSimplex_trapezoid hn)
  push Not at hn
  obtain ⟨hL, hR, hg, hh⟩ := hn
  obtain ⟨a, rfl⟩ := Option.ne_none_iff_exists'.1 hL
  obtain ⟨b, rfl⟩ := Option.ne_none_iff_exists'.1 hR
  obtain ⟨g, rfl⟩ := Option.ne_none_iff_exists'.1 hg
  obtain ⟨h, rfl⟩ := Option.ne_none_iff_exists'.1 hh
  obtain ⟨⟨x, y⟩, hxy⟩ := hne
  have hne : (openTrapezoid (some a) (some b) (some g) (some h)).Nonempty := ⟨_, hxy⟩
  simp only [mem_openTrapezoid, Option.mem_def, Option.some.injEq, forall_eq'] at hxy
  obtain ⟨hax, hxb, hy, hy'⟩ := hxy
  have hgh := hy.trans hy'
  -- the lines meet on or to the right of the left side
  by_cases ha : lineHeight h a ≤ lineHeight g a
  · refine h1 ?_
    convert isGeneralizedSimplex_trapezoid (L := none) (R := some b) (g := some g) (h := some h)
      (.inl rfl) using 1
    ext p
    simp only [mem_trapezoid, Option.mem_def, Option.some.injEq, forall_eq', reduceCtorEq,
      false_implies, implies_true, true_and, and_iff_right_iff_imp]
    exact fun hp => le_of_lineHeight ha hgh (hp.2.1.trans hp.2.2) hax
  by_cases hb : lineHeight h b ≤ lineHeight g b
  · refine h1 ?_
    convert isGeneralizedSimplex_trapezoid (L := some a) (R := none) (g := some g) (h := some h)
      (.inr (.inl rfl)) using 1
    ext p
    simp only [mem_trapezoid, Option.mem_def, Option.some.injEq, forall_eq', reduceCtorEq,
      false_implies, implies_true, true_and]
    exact and_congr_right fun _ => and_iff_right_of_imp fun hp =>
      le_of_lineHeight' hb hgh (hp.1.trans hp.2) hxb
  push Not at ha hb
  -- the diagonal
  obtain ⟨d, hda, hdb⟩ := exists_lineHeight_eq (hax.trans hxb).ne (lineHeight g a) (lineHeight h b)
  have hab := hax.trans hxb
  have hm : (a + b) / 2 ∈ Icc a b := ⟨by linarith, by linarith⟩
  have hmid : ∀ ℓ, lineHeight ℓ ((a + b) / 2) = (lineHeight ℓ a + lineHeight ℓ b) / 2 := fun ℓ => by
    simp only [lineHeight]
    ring
  have hlow : (openTrapezoid none (some b) (some g) (some d)).Nonempty := by
    refine ⟨((a + b) / 2, (lineHeight g ((a + b) / 2) + lineHeight d ((a + b) / 2)) / 2), ?_⟩
    simp only [mem_openTrapezoid, Option.mem_def, Option.some.injEq, forall_eq', reduceCtorEq,
      false_implies, implies_true, true_and, hmid, hda, hdb]
    exact ⟨by linarith, by linarith, by linarith⟩
  have hup : (openTrapezoid (some a) none (some d) (some h)).Nonempty := by
    refine ⟨((a + b) / 2, (lineHeight h ((a + b) / 2) + lineHeight d ((a + b) / 2)) / 2), ?_⟩
    simp only [mem_openTrapezoid, Option.mem_def, Option.some.injEq, forall_eq', reduceCtorEq,
      false_implies, implies_true, true_and, hmid, hda, hdb]
    exact ⟨by linarith, by linarith, by linarith⟩
  refine ⟨{trapezoid none (some b) (some g) (some d), trapezoid (some a) none (some d) (some h)},
    Finset.card_le_two, ?_, ?_, ?_⟩
  · intro Δ hΔ
    rw [Finset.mem_insert, Finset.mem_singleton] at hΔ
    rcases hΔ with rfl | rfl
    · refine ⟨isGeneralizedSimplex_trapezoid (.inl rfl), by rwa [interior_trapezoid hlow],
        fun p hp => ?_⟩
      simp only [mem_trapezoid, Option.mem_def, Option.some.injEq, forall_eq', reduceCtorEq,
        false_implies, implies_true, true_and] at hp ⊢
      have h2 : a ≤ p.1 := le_of_lineHeight (ℓ := g) (ℓ' := d) hda.le (hdb ▸ hb)
        (hp.2.1.trans hp.2.2) hab
      exact ⟨h2, hp.1, hp.2.1, hp.2.2.trans
        (lineHeight_le_of_mem_Icc ⟨h2, hp.1⟩ (hda ▸ ha.le) hdb.le)⟩
    · refine ⟨isGeneralizedSimplex_trapezoid (.inr (.inl rfl)), by rwa [interior_trapezoid hup],
        fun p hp => ?_⟩
      simp only [mem_trapezoid, Option.mem_def, Option.some.injEq, forall_eq', reduceCtorEq,
        false_implies, implies_true, true_and] at hp ⊢
      have h2 : p.1 ≤ b := le_of_lineHeight' (ℓ := d) (ℓ' := h) hdb.ge (hda ▸ ha)
        (hp.2.1.trans hp.2.2) hab
      exact ⟨hp.1, h2, (lineHeight_le_of_mem_Icc ⟨hp.1, h2⟩ hda.ge (hdb ▸ hb.le)).trans hp.2.1,
        hp.2.2⟩
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton, iUnion_iUnion_eq_or_left,
      iUnion_iUnion_eq_left, mem_union]
    simp only [mem_trapezoid, Option.mem_def, Option.some.injEq, forall_eq', reduceCtorEq,
      false_implies, implies_true, true_and] at hp ⊢
    rcases le_total p.2 (lineHeight d p.1) with h2 | h2
    · exact Or.inl ⟨hp.2.1, hp.2.2.1, h2⟩
    · exact Or.inr ⟨hp.1, h2, hp.2.2.2⟩
  · intro Δ hΔ Δ' hΔ' hne'
    have key : Disjoint (interior (trapezoid none (some b) (some g) (some d)))
        (interior (trapezoid (some a) none (some d) (some h))) := by
      rw [interior_trapezoid hlow, interior_trapezoid hup, disjoint_left]
      exact fun p hp hp' => lt_asymm (hp.2.2.2 d rfl) (hp'.2.2.1 d rfl)
    simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
      mem_singleton_iff] at hΔ hΔ'
    rcases hΔ with rfl | rfl <;> rcases hΔ' with rfl | rfl
    exacts [absurd rfl hne', key, key.symm, absurd rfl hne']

end TopComb.Cuttings
