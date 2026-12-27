module

public import TopComb.Polytopes.InteriorPoints

/-!
# Points beyond a face

Let `F` be a proper face of a polytope `P`. A point `y` of the affine hull of `P` lies *beyond* `F`
if it strictly violates the inequalities of the facets that contain `F` and strictly satisfies the
inequalities of all other facets. The facets that are visible from `y` are then exactly the facets
that contain `F`.

* `TopComb.Polytopes.IsBeyond P F y`: `y` is beyond the face `F` of `P`. The definition uses all
  valid inequalities that define a facet, since the inequality of a facet is unique up to a positive
  factor on the affine hull of `P`.
* `TopComb.Polytopes.isBeyond_iff_of_facets`: it is enough to check one inequality for each facet.
* `TopComb.Polytopes.isBeyond_of_lt`, `TopComb.Polytopes.eventually_isBeyond`,
  `TopComb.Polytopes.exists_isBeyond`: **every nonempty proper face has points beyond it**. They lie
  on every ray from a relative interior point `x₀` of `P` through a relative interior point `x` of
  the face, behind `x` and near `x`.
* `TopComb.Polytopes.IsBeyond.notMem`, `TopComb.Polytopes.IsBeyond.eq`: a point beyond a face is not
  in `P`, and it determines the face.
* `TopComb.Polytopes.IsBeyond.add_smul_sub`: the points between `y` and a point of the face are
  beyond the face, except for the point of the face itself.
* `TopComb.Polytopes.convex_setOf_isBeyond`, `TopComb.Polytopes.isOpen_setOf_isBeyond`.

There is no point beyond the empty face if the dimension is positive: a point of the affine hull
cannot violate all facet inequalities of a polytope.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Springer, 1995, Section 3.1.
-/

@[expose] public section

open Set Convex Filter Topology

namespace TopComb.Polytopes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P F G H : Set E} {x x₀ y : E}

/-- The point `y` is **beyond the face** `F` of `P`: it lies in the affine hull of `P`, it strictly
violates the inequality `l x ≤ c` of every facet that contains `F`, and it strictly satisfies the
inequality of every other facet. -/
def IsBeyond (P F : Set E) (y : E) : Prop :=
  y ∈ affineSpan ℝ P ∧ ∀ (l : StrongDual ℝ E) (c : ℝ), (∀ x ∈ P, l x ≤ c) →
    IsFacet P {x ∈ P | l x = c} →
      ((∀ x ∈ F, l x = c) → c < l y) ∧ (¬(∀ x ∈ F, l x = c) → l y < c)

theorem IsBeyond.mem_affineSpan (h : IsBeyond P F y) : y ∈ affineSpan ℝ P := h.1

theorem IsBeyond.lt_apply (h : IsBeyond P F y) {l : StrongDual ℝ E} {c : ℝ}
    (hl : ∀ x ∈ P, l x ≤ c) (hH : IsFacet P {x ∈ P | l x = c}) (hF : ∀ x ∈ F, l x = c) :
    c < l y := (h.2 l c hl hH).1 hF

theorem IsBeyond.apply_lt (h : IsBeyond P F y) {l : StrongDual ℝ E} {c : ℝ}
    (hl : ∀ x ∈ P, l x ≤ c) (hH : IsFacet P {x ∈ P | l x = c}) (hF : ¬∀ x ∈ F, l x = c) :
    l y < c := (h.2 l c hl hH).2 hF

/-- Every facet is given by a valid inequality. -/
theorem exists_functional_of_isFacet (hH : IsFacet P H) :
    ∃ (l : StrongDual ℝ E) (c : ℝ), (∀ x ∈ P, l x ≤ c) ∧ H = {x ∈ P | l x = c} :=
  exists_functional_of_isFace hH.1 hH.2.1

/-- **One inequality for each facet is enough**: if the valid inequalities `l i x ≤ c i` define
facets of `P`, and every facet is defined by one of them, then `y` is beyond `F` if and only if it
violates the inequalities that are tight on `F` and strictly satisfies the other ones. -/
theorem isBeyond_iff_of_facets [FiniteDimensional ℝ E] {ι : Type*} {l : ι → StrongDual ℝ E}
    {c : ι → ℝ} (hl : ∀ i, ∀ x ∈ P, l i x ≤ c i) (hi : ∀ i, IsFacet P {x ∈ P | l i x = c i})
    (hall : ∀ H, IsFacet P H → ∃ i, H = {x ∈ P | l i x = c i}) (hF : F ⊆ P) :
    IsBeyond P F y ↔ y ∈ affineSpan ℝ P ∧ ∀ i,
      ((∀ x ∈ F, l i x = c i) → c i < l i y) ∧ (¬(∀ x ∈ F, l i x = c i) → l i y < c i) := by
  refine and_congr_right fun hy => ⟨fun h i => h (l i) (c i) (hl i) (hi i), fun h m b hm hH => ?_⟩
  obtain ⟨i, hHi⟩ := hall _ hH
  obtain ⟨t, ht, hmul⟩ := eq_smul_of_isFacet (hi i) (h := functionalSub (l i) (c i))
    (h' := functionalSub m b) (fun x hx => by simpa using hl i x hx)
    (fun x hx => by simpa using hm x hx) (by simp [sub_eq_zero]) (by simp [sub_eq_zero, hHi])
  have hmy : m y - b = t * (l i y - c i) := by simpa using hmul y hy
  have hF' : (∀ x ∈ F, m x = b) ↔ ∀ x ∈ F, l i x = c i := by
    have h1 : ∀ x ∈ P, m x = b ↔ l i x = c i := fun x hx => by
      have h2 := Set.ext_iff.1 hHi x
      simpa [hx] using h2
    exact forall₂_congr fun x hx => h1 x (hF hx)
  constructor
  · intro hFm
    have := mul_pos ht (sub_pos.2 ((h i).1 (hF'.1 hFm)))
    linarith
  · intro hFm
    have := mul_neg_of_pos_of_neg ht (sub_neg.2 ((h i).2 fun h => hFm (hF'.2 h)))
    linarith

/-- The points beyond a face form a convex set. -/
theorem convex_setOf_isBeyond (P F : Set E) : Convex ℝ {y | IsBeyond P F y} := by
  intro y hy z hz s t hs ht hst
  refine ⟨(affineSpan ℝ P).convex hy.1 hz.1 hs ht hst, fun l c hl hH => ?_⟩
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hc : c = s * c + t * c := by rw [← add_mul, hst, one_mul]
  constructor <;> intro hF
  · have h1 := hy.lt_apply hl hH hF
    have h2 := hz.lt_apply hl hH hF
    rcases hs.eq_or_lt with rfl | hs
    · rw [zero_add] at hst; subst hst; linarith
    · nlinarith [mul_lt_mul_of_pos_left h1 hs, mul_le_mul_of_nonneg_left h2.le ht]
  · have h1 := hy.apply_lt hl hH hF
    have h2 := hz.apply_lt hl hH hF
    rcases hs.eq_or_lt with rfl | hs
    · rw [zero_add] at hst; subst hst; linarith
    · nlinarith [mul_lt_mul_of_pos_left h1 hs, mul_le_mul_of_nonneg_left h2.le ht]

/-- **Points near the face**: if `y` is beyond `F`, then so are the points of the segment from a
point `x` of `F` to `y`, except for `x`. -/
theorem IsBeyond.add_smul_sub (h : IsBeyond P F y) (hFP : F ⊆ P) (hx : x ∈ F) {t : ℝ} (ht : 0 < t)
    (ht1 : t ≤ 1) : IsBeyond P F (x + t • (y - x)) := by
  refine ⟨add_smul_sub_mem (subset_affineSpan ℝ P (hFP hx)) h.1 t, fun l c hl hH => ?_⟩
  rw [map_add, map_smul, map_sub, smul_eq_mul]
  constructor <;> intro hF
  · have h1 := h.lt_apply hl hH hF
    have h2 := hF x hx
    nlinarith
  · have h1 := h.apply_lt hl hH hF
    have h2 := hl x (hFP hx)
    nlinarith

variable [FiniteDimensional ℝ E]

/-- The points beyond a face form an open set if `P` has full dimension. -/
theorem isOpen_setOf_isBeyond (hP : IsPolytope P) (hspan : affineSpan ℝ P = ⊤) (hF : F ⊆ P) :
    IsOpen {y | IsBeyond P F y} := by
  have hfin : Finite {H // IsFacet P H} := (finite_facets hP).to_subtype
  choose l c hl hc using fun H : {H // IsFacet P H} => exists_functional_of_isFacet H.2
  have h : {y | IsBeyond P F y} = ⋂ H, {y | ((∀ x ∈ F, l H x = c H) → c H < l H y) ∧
      (¬(∀ x ∈ F, l H x = c H) → l H y < c H)} := by
    ext y
    rw [mem_ofPred_eq, isBeyond_iff_of_facets hl (fun H => hc H ▸ H.2)
      (fun H hH => ⟨⟨H, hH⟩, hc ⟨H, hH⟩⟩) hF, hspan]
    simp
  rw [h]
  refine isOpen_iInter_of_finite fun H => ?_
  by_cases hH : ∀ x ∈ F, l H x = c H
  · convert isOpen_lt continuous_const (l H).continuous using 1
    exact Set.ext fun y => ⟨fun h => h.1 hH, fun h => ⟨fun _ => h, fun h' => absurd hH h'⟩⟩
  · convert isOpen_lt (l H).continuous continuous_const using 1
    exact Set.ext fun y => ⟨fun h => h.2 hH, fun h => ⟨fun h' => absurd h' hH, fun _ => h⟩⟩

/-- A point beyond a nonempty proper face is not in the polytope. -/
theorem IsBeyond.notMem (h : IsBeyond P F y) (hP : IsPolytope P) (hF : IsFace P F)
    (hne : F.Nonempty) (hFP : F ≠ P) : y ∉ P := by
  obtain ⟨H, hH, hFH⟩ := exists_isFacet_superset hP hF hne hFP
  obtain ⟨l, c, hl, rfl⟩ := exists_functional_of_isFacet hH
  exact fun hy => (h.lt_apply hl hH fun x hx => (hFH hx).2).not_ge (hl y hy)

/-- **The face is determined by a point beyond it.** -/
theorem IsBeyond.eq (h : IsBeyond P F y) (h' : IsBeyond P G y) (hP : IsPolytope P)
    (hF : IsFace P F) (hG : IsFace P G) (hFne : F.Nonempty) (hGne : G.Nonempty) : F = G := by
  refine eq_of_facets_iff hP hF hG hFne hGne fun H hH => ?_
  obtain ⟨l, c, hl, rfl⟩ := exists_functional_of_isFacet hH
  have key : ∀ {K : Set E}, IsFace P K → (K ⊆ {x ∈ P | l x = c} ↔ ∀ x ∈ K, l x = c) := fun hK =>
    ⟨fun h x hx => (h hx).2, fun h x hx => ⟨hK.subset hx, h x hx⟩⟩
  rw [key hF, key hG]
  constructor <;> intro h1 <;> by_contra h2
  · exact lt_asymm (h.lt_apply hl hH h1) (h'.apply_lt hl hH h2)
  · exact lt_asymm (h'.lt_apply hl hH h1) (h.apply_lt hl hH h2)

/-- At a relative interior point of a face, a valid inequality is tight only if it is tight on the
whole face. -/
theorem forall_eq_of_mem_intrinsicInterior (hP : IsPolytope P) (hF : IsFace P F)
    (hx : x ∈ intrinsicInterior ℝ F) {l : StrongDual ℝ E} {c : ℝ} (hl : ∀ x ∈ P, l x ≤ c)
    (h : l x = c) : ∀ z ∈ F, l z = c := by
  have key := (tfae_mem_intrinsicInterior (hP.of_isFace hF) (intrinsicInterior_subset hx) rfl).out
    1 3
  exact key.1 hx l c (fun z hz => hl z (hF.subset hz)) h

/-- The inequality of a facet is strict at the relative interior points of the polytope. -/
theorem apply_lt_of_mem_intrinsicInterior (hP : IsPolytope P) (hx : x ∈ intrinsicInterior ℝ P)
    {l : StrongDual ℝ E} {c : ℝ} (hl : ∀ x ∈ P, l x ≤ c) (hH : IsFacet P {x ∈ P | l x = c}) :
    l x < c :=
  (hl x (intrinsicInterior_subset hx)).lt_of_ne fun h => hH.2.2.1 <|
    Subset.antisymm (fun _ hz => hz.1) fun z hz =>
      ⟨hz, forall_eq_of_mem_intrinsicInterior hP (isFace_self P) hx hl h z hz⟩

/-- **Points beyond a face on a ray**: let `x₀` be a relative interior point of `P` and `x` one of a
face `F`. The point `x₀ + t (x - x₀)` with `t > 1` is beyond `F` if it strictly satisfies the
inequalities of the facets that do not contain `F`. -/
theorem isBeyond_of_lt (hP : IsPolytope P) (hF : IsFace P F) (hx₀ : x₀ ∈ intrinsicInterior ℝ P)
    (hx : x ∈ intrinsicInterior ℝ F) {t : ℝ} (ht : 1 < t)
    (h : ∀ (l : StrongDual ℝ E) (c : ℝ), (∀ x ∈ P, l x ≤ c) → IsFacet P {x ∈ P | l x = c} →
      l x < c → l (x₀ + t • (x - x₀)) < c) : IsBeyond P F (x₀ + t • (x - x₀)) := by
  have hxP : x ∈ P := hF.subset (intrinsicInterior_subset hx)
  refine ⟨add_smul_sub_mem (subset_affineSpan ℝ P (intrinsicInterior_subset hx₀))
    (subset_affineSpan ℝ P hxP) t, fun l c hl hH => ⟨fun hFl => ?_, fun hFl => ?_⟩⟩
  · have h1 := apply_lt_of_mem_intrinsicInterior hP hx₀ hl hH
    have h2 := hFl x (intrinsicInterior_subset hx)
    rw [map_add, map_smul, map_sub, smul_eq_mul]
    nlinarith
  · exact h l c hl hH ((hl x hxP).lt_of_ne fun h1 =>
      hFl (forall_eq_of_mem_intrinsicInterior hP hF hx hl h1))

/-- **Existence of points beyond a face**: on the ray from a relative interior point `x₀` of `P`
through a relative interior point `x` of a face `F`, all points behind `x` and close to `x` are
beyond `F`. -/
theorem eventually_isBeyond (hP : IsPolytope P) (hF : IsFace P F)
    (hx₀ : x₀ ∈ intrinsicInterior ℝ P) (hx : x ∈ intrinsicInterior ℝ F) :
    ∀ᶠ t : ℝ in 𝓝[>] 1, IsBeyond P F (x₀ + t • (x - x₀)) := by
  have hfin : Finite {H // IsFacet P H} := (finite_facets hP).to_subtype
  choose l c hl hc using fun H : {H // IsFacet P H} => exists_functional_of_isFacet H.2
  have hxP : x ∈ P := hF.subset (intrinsicInterior_subset hx)
  have h1 : ∀ᶠ t : ℝ in 𝓝 1, ∀ H, l H x < c H → l H (x₀ + t • (x - x₀)) < c H := by
    refine eventually_all.2 fun H => ?_
    by_cases h : l H x < c H
    · have hcont : Continuous fun t : ℝ => l H (x₀ + t • (x - x₀)) := by fun_prop
      refine (hcont.tendsto' 1 (l H x) (by simp)).eventually (gt_mem_nhds h) |>.mono
        fun t ht _ => ht
    · exact Eventually.of_forall fun t h' => absurd h' h
  filter_upwards [h1.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht ht1
  have key := (isBeyond_iff_of_facets (F := F) (y := x₀ + t • (x - x₀)) hl (fun H => hc H ▸ H.2)
    (fun H hH => ⟨⟨H, hH⟩, hc ⟨H, hH⟩⟩) hF.subset).2
  refine key ⟨add_smul_sub_mem (subset_affineSpan ℝ P (intrinsicInterior_subset hx₀))
    (subset_affineSpan ℝ P hxP) t, fun H => ⟨fun hFl => ?_, fun hFl => ?_⟩⟩
  · have h1 := apply_lt_of_mem_intrinsicInterior hP hx₀ (hl H) (hc H ▸ H.2)
    have h2 := hFl x (intrinsicInterior_subset hx)
    rw [map_add, map_smul, map_sub, smul_eq_mul]
    nlinarith [mem_Ioi.1 ht1]
  · exact ht H ((hl H x hxP).lt_of_ne fun h1 =>
      hFl (forall_eq_of_mem_intrinsicInterior hP hF hx (hl H) h1))

/-- **Every nonempty proper face has a point beyond it**, arbitrarily close to any relative interior
point `x` of the face. -/
theorem exists_isBeyond (hP : IsPolytope P) (hF : IsFace P F) (hx : x ∈ intrinsicInterior ℝ F)
    {U : Set E} (hU : U ∈ 𝓝 x) : ∃ y ∈ U, IsBeyond P F y := by
  obtain ⟨x₀, hx₀⟩ := Set.Nonempty.intrinsicInterior hP.convex
    ((nonempty_of_mem (intrinsicInterior_subset hx)).mono hF.subset)
  have hcont : Continuous fun t : ℝ => x₀ + t • (x - x₀) := by fun_prop
  have h1 : ∀ᶠ t : ℝ in 𝓝 1, x₀ + t • (x - x₀) ∈ U :=
    (hcont.tendsto' 1 x (by simp)).eventually hU
  obtain ⟨t, ht, htU⟩ :=
    ((eventually_isBeyond hP hF hx₀ hx).and (h1.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨_, htU, ht⟩

end TopComb.Polytopes
