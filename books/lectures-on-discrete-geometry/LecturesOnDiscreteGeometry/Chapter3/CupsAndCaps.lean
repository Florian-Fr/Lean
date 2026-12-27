module

public import Mathlib.Analysis.Convex.Function
public import TopComb.Incidences.ErdosSzekeres
public import TopComb.Incidences.ErdosSzekeresExamples

/-!
# Chapter 3: Cups and caps

J. Matoušek, *Lectures on Discrete Geometry*, Section 3.1, pp. 30–31.

Here a finite set of points in the plane is in general position if no two of the points have the
same first coordinate and no three of them lie on a line. Cups and caps are the notions `IsCup` and
`IsCap` of the library: for any three points `p`, `q`, `r` of a cup, from left to right, `q` lies
below the segment `pr`, and for a cap it lies above this segment.
-/

public section

open Finset TopComb.Incidences

namespace LecturesOnDiscreteGeometry

variable {X : Finset (EuclideanSpace ℝ (Fin 2))}

private theorem isGeneric (h0 : Set.InjOn (fun p : EuclideanSpace ℝ (Fin 2) => p 0) X)
    (hX : ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, x ≠ y → x ≠ z → y ≠ z → ¬ Collinear ℝ {x, y, z}) :
    IsGeneric X := by
  refine ⟨h0, fun p hp q hq r hr hpq hqr => ?_⟩
  by_contra! h
  unfold LiesBelow LiesAbove at h
  have he : (q 1 - p 1) * (r 0 - q 0) = (r 1 - q 1) * (q 0 - p 0) :=
    le_antisymm (not_lt.1 h.2) (not_lt.1 h.1)
  refine hX p hp q hq r hr (fun h => hpq.ne (by rw [h])) (fun h => (hpq.trans hqr).ne (by rw [h]))
    (fun h => hqr.ne (by rw [h])) ?_
  rw [collinear_iff_of_mem (p₀ := p) (by simp)]
  have h1 : q 0 - p 0 ≠ 0 := (sub_pos.2 hpq).ne'
  refine ⟨(q 0 - p 0)⁻¹ • (q - p), ?_⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq]
  refine ⟨⟨0, by simp⟩, ⟨q 0 - p 0, by simp [smul_smul, h1]⟩, ⟨r 0 - p 0, ?_⟩⟩
  ext i
  fin_cases i
  · simp [h1]
  · simp only [Fin.mk_one, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
      smul_eq_mul]
    field_simp
    linarith

/-- The function whose graph contains the points of `X`. -/
private theorem exists_graph (h0 : Set.InjOn (fun p : EuclideanSpace ℝ (Fin 2) => p 0) X) :
    ∃ h : ℝ → ℝ, ∀ p ∈ X, h (p 0) = p 1 := by
  classical
  refine ⟨fun t => (Function.invFunOn (fun p : EuclideanSpace ℝ (Fin 2) => p 0) X t) 1,
    fun p hp => ?_⟩
  exact congrArg (fun q : EuclideanSpace ℝ (Fin 2) => q 1) (h0.leftInvOn_invFunOn hp)

/-- Values with increasing slopes are the values of a convex function. -/
private theorem exists_convexOn {g : ℝ → ℝ} {T : Finset ℝ} (hT : TripleMono (IsLeftTurn g) T) :
    ∃ h : ℝ → ℝ, ConvexOn ℝ Set.univ h ∧ ∀ t ∈ T, h t = g t := by
  obtain rfl | hne := T.eq_empty_or_nonempty
  · exact ⟨0, convexOn_const 0 convex_univ, by simp⟩
  choose! m hm using fun t (ht : t ∈ T) => hT.exists_slope ht
  let l : ℝ → ℝ → ℝ := fun s t => g s + m s * (t - s)
  refine ⟨fun t => T.sup' hne fun s => l s t, ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩,
    fun t ht => le_antisymm (sup'_le _ _ fun s hs => ?_) ?_⟩
  · refine sup'_le _ _ fun s hs => ?_
    have h1 := le_sup' (fun s => l s x) hs
    have h2 := le_sup' (fun s => l s y) hs
    have h3 : l s (a • x + b • y) = a • l s x + b • l s y := by
      simp only [l, smul_eq_mul]
      linear_combination (m s * s - g s) * hab
    rw [h3]
    exact add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
  · obtain rfl | h := eq_or_ne t s
    · simp [l]
    · have h1 := hm s hs t ht h
      simp only [l]
      linarith
  · refine (le_of_eq ?_).trans (le_sup' (fun s => l s t) ht)
    simp [l]

/-- **Cups** (p. 30). A finite set of points in general position in the plane is a cup if and only
if its points lie on the graph of a convex function. -/
theorem page_30_cup (h0 : Set.InjOn (fun p : EuclideanSpace ℝ (Fin 2) => p 0) X)
    (hX : ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, x ≠ y → x ≠ z → y ≠ z → ¬ Collinear ℝ {x, y, z}) :
    IsCup X ↔ ∃ h : ℝ → ℝ, ConvexOn ℝ Set.univ h ∧ ∀ p ∈ X, h (p 0) = p 1 := by
  classical
  constructor
  · intro hc
    obtain ⟨g, hg⟩ := exists_graph h0
    obtain ⟨h, hh, h1⟩ := exists_convexOn (g := g) (T := X.image fun p => p 0) (by
      simp only [TripleMono, mem_image, forall_exists_index, and_imp]
      rintro _ p hp rfl _ q hq rfl _ r hr rfl hpq hqr
      simp only [IsLeftTurn, hg _ hp, hg _ hq, hg _ hr]
      exact hc p hp q hq r hr hpq hqr)
    exact ⟨h, hh, fun p hp => (h1 _ (mem_image_of_mem _ hp)).trans (hg p hp)⟩
  · rintro ⟨h, hh, hg⟩ p hp q hq r hr hpq hqr
    refine ((isGeneric h0 hX).below_or_above p hp q hq r hr hpq hqr).resolve_right fun h1 => ?_
    have h2 := hh.slope_mono_adjacent (Set.mem_univ (p 0)) (Set.mem_univ (r 0)) hpq hqr
    rw [div_le_div_iff₀ (sub_pos.2 hpq) (sub_pos.2 hqr), hg p hp, hg q hq, hg r hr] at h2
    exact h1.not_ge h2

/-- **Caps** (p. 31). A finite set of points in general position in the plane is a cap if and only
if its points lie on the graph of a concave function. -/
theorem page_31_cap (h0 : Set.InjOn (fun p : EuclideanSpace ℝ (Fin 2) => p 0) X)
    (hX : ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, x ≠ y → x ≠ z → y ≠ z → ¬ Collinear ℝ {x, y, z}) :
    IsCap X ↔ ∃ h : ℝ → ℝ, ConcaveOn ℝ Set.univ h ∧ ∀ p ∈ X, h (p 0) = p 1 := by
  classical
  constructor
  · intro hc
    obtain ⟨g, hg⟩ := exists_graph h0
    obtain ⟨h, hh, h1⟩ := exists_convexOn (g := fun t => -g t) (T := X.image fun p => p 0) (by
      simp only [TripleMono, mem_image, forall_exists_index, and_imp]
      rintro _ p hp rfl _ q hq rfl _ r hr rfl hpq hqr
      simp only [IsLeftTurn, hg _ hp, hg _ hq, hg _ hr]
      have h2 := hc p hp q hq r hr hpq hqr
      unfold LiesAbove at h2
      linarith)
    exact ⟨-h, hh.neg, fun p hp => by
      rw [Pi.neg_apply, h1 _ (mem_image_of_mem _ hp), hg p hp, neg_neg]⟩
  · rintro ⟨h, hh, hg⟩ p hp q hq r hr hpq hqr
    refine ((isGeneric h0 hX).below_or_above p hp q hq r hr hpq hqr).resolve_left fun h1 => ?_
    have h2 := hh.slope_anti_adjacent (Set.mem_univ (p 0)) (Set.mem_univ (r 0)) hpq hqr
    rw [div_le_div_iff₀ (sub_pos.2 hqr) (sub_pos.2 hpq), hg p hp, hg q hq, hg r hr] at h2
    exact h1.not_ge h2

/-- **The bound (3.1)** (p. 31). Let `k, l ≥ 2`. Every set of at least `C(k + l - 4, k - 2) + 1`
points in general position in the plane contains a cup of `k` points or a cap of `l` points. -/
theorem formula_3_1 {k l : ℕ} (hk : 2 ≤ k) (hl : 2 ≤ l)
    (h0 : Set.InjOn (fun p : EuclideanSpace ℝ (Fin 2) => p 0) X)
    (hX : ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, x ≠ y → x ≠ z → y ≠ z → ¬ Collinear ℝ {x, y, z})
    (h : (k + l - 4).choose (k - 2) + 1 ≤ #X) :
    (∃ Y ⊆ X, #Y = k ∧ IsCup Y) ∨ ∃ Y ⊆ X, #Y = l ∧ IsCap Y := by
  classical
  obtain ⟨g, hg⟩ := exists_graph h0
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' hk
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' hl
  rw [show a + 2 + (b + 2) - 4 = a + b by omega, Nat.add_sub_cancel] at h
  have hY : ∀ S ⊆ X.image (fun p => p 0), #(X.filter fun p => p 0 ∈ S) = #S := fun S hS => by
    rw [← card_image_of_injOn (h0.mono fun p hp => (mem_filter.1 hp).1)]
    congr 1
    ext t
    simp only [mem_image, mem_filter]
    refine ⟨?_, fun ht => ?_⟩
    · rintro ⟨p, hp, rfl⟩
      exact hp.2
    · obtain ⟨p, hp, rfl⟩ := mem_image.1 (hS ht)
      exact ⟨p, ⟨hp, ht⟩, rfl⟩
  obtain ⟨S, hS, hSk, h1⟩ | ⟨S, hS, hSl, h1⟩ := exists_cup_or_cap g a b (X.image fun p => p 0)
    (by
      simp only [mem_image, forall_exists_index, and_imp]
      rintro _ p hp rfl _ q hq rfl _ r hr rfl hpq hqr
      rw [hg _ hp, hg _ hq, hg _ hr]
      exact ((isGeneric h0 hX).below_or_above p hp q hq r hr hpq hqr).elim ne_of_lt ne_of_gt)
    (by rwa [card_image_of_injOn h0])
  · refine .inl ⟨_, filter_subset _ _, (hY S hS).trans hSk, fun p hp q hq r hr hpq hqr => ?_⟩
    rw [mem_filter] at hp hq hr
    have h2 := h1 _ hp.2 _ hq.2 _ hr.2 hpq hqr
    simp only [IsLeftTurn, hg _ hp.1, hg _ hq.1, hg _ hr.1] at h2
    exact h2
  · refine .inr ⟨_, filter_subset _ _, (hY S hS).trans hSl, fun p hp q hq r hr hpq hqr => ?_⟩
    rw [mem_filter] at hp hq hr
    have h2 := h1 _ hp.2 _ hq.2 _ hr.2 hpq hqr
    simp only [IsLeftTurn, hg _ hp.1, hg _ hq.1, hg _ hr.1] at h2
    unfold LiesAbove
    linarith

end LecturesOnDiscreteGeometry
