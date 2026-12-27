module

public import Mathlib.Analysis.LocallyConvex.Separation
public import TopComb.Planar.StraightLineDrawings

/-!
# Gluing of drawings with straight edges

* `TopComb.IsStraightDrawing.of_induce`: a drawing of a graph is straight if this holds for two
  parts that cover the edges, and one part lies in a convex set that avoids the rest of the other
  part.
* `TopComb.thinTriangle δ`: the triangle with the base from `(0, 0)` to `(1, 0)` and the slopes `δ`
  and `-δ`. If the base is an edge of a straight drawing of a finite graph, then a thin triangle
  avoids the other vertices and edges (`TopComb.IsStraightDrawing.exists_thinTriangle`).
* `TopComb.IsBasedDrawing G a b p`: a straight drawing with `a` and `b` in `(0, 0)` and `(1, 0)`
  and all other vertices above the segment between them.
* `TopComb.IsStraightDrawing.exists_isBasedDrawing`: if the other vertices lie in the open upper
  half-plane, a projective transformation gives a drawing of this kind.
* `TopComb.exists_isBasedDrawing_of_induce`: **a graph with a separating edge** has a based drawing
  if the two parts, each with the separating edge, have based drawings.
-/

@[expose] public section

open Set Filter Topology

namespace TopComb

variable {V X Y : Type*} {G : SimpleGraph V}

namespace IsStraightDrawing

section Module

variable [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y] {p : V → X}

/-- **The image of a straight drawing** under a map `f` that is injective on a convex set that
contains the drawing, such that the segment between two points of the image lies in the image of the
segment. For example, `f` can be a projective transformation. -/
theorem map_of_openSegment_subset (h : IsStraightDrawing G p) {f : X → Y} {S : Set X}
    (hS : Convex ℝ S) (hpS : ∀ v, p v ∈ S) (hf : InjOn f S)
    (hseg : ∀ x ∈ S, ∀ y ∈ S, openSegment ℝ (f x) (f y) ⊆ f '' openSegment ℝ x y) :
    IsStraightDrawing G (f ∘ p) := by
  have hsub (a b : V) : openSegment ℝ (p a) (p b) ⊆ S := hS.openSegment_subset (hpS a) (hpS b)
  refine of_openSegment (fun u v huv => h.injective (hf (hpS u) (hpS v) huv))
    (fun a b v hab hv => ?_) fun a b c d hab hcd hne => ?_
  · obtain ⟨x, hx, hxv⟩ := hseg _ (hpS a) _ (hpS b) hv
    rw [hf (hsub a b hx) (hpS v) hxv] at hx
    exact h.notMem_openSegment a b v hab hx
  · exact ((h.disjoint_openSegment a b c d hab hcd hne).image hf (hsub a b) (hsub c d)).mono
      (hseg _ (hpS a) _ (hpS b)) (hseg _ (hpS c) _ (hpS d))

/-- **Gluing of straight drawings.** Let `A` and `B` be two sets of vertices such that every edge
lies in one of them. If the drawings of the two parts are straight, the vertices of `B` lie in a
convex set `T`, and the other vertices and the edges that are not contained in `B` avoid `T`, then
the drawing is straight. -/
theorem of_induce {A B : Set V} (hAB : ∀ v, v ∈ A ∨ v ∈ B)
    (hadj : ∀ a b, G.Adj a b → (a ∈ A ∧ b ∈ A) ∨ (a ∈ B ∧ b ∈ B))
    (hA : IsStraightDrawing (G.induce A) (p ∘ Subtype.val))
    (hB : IsStraightDrawing (G.induce B) (p ∘ Subtype.val)) {T : Set X} (hT : Convex ℝ T)
    (hBT : ∀ v ∈ B, p v ∈ T) (hAT : ∀ v ∉ B, p v ∉ T)
    (hE : ∀ a ∈ A, ∀ b ∈ A, G.Adj a b → ¬ (a ∈ B ∧ b ∈ B) →
      Disjoint (openSegment ℝ (p a) (p b)) T) : IsStraightDrawing G p := by
  have hsub {a b : V} (ha : a ∈ B) (hb : b ∈ B) : openSegment ℝ (p a) (p b) ⊆ T :=
    hT.openSegment_subset (hBT a ha) (hBT b hb)
  have hmem {v : V} (hv : p v ∈ T) : v ∈ B := by_contra fun h => hAT v h hv
  refine of_openSegment (fun u v huv => ?_) (fun a b v hab hv => ?_) fun a b c d hab hcd hne => ?_
  · by_cases hu : u ∈ B
    · have hv : v ∈ B := hmem (huv ▸ hBT u hu)
      exact congrArg Subtype.val (hB.injective (a₁ := ⟨u, hu⟩) (a₂ := ⟨v, hv⟩) huv)
    · have hv : v ∉ B := fun hv => hu (hmem (huv ▸ hBT v hv))
      exact congrArg Subtype.val (hA.injective (a₁ := ⟨u, (hAB u).resolve_right hu⟩)
        (a₂ := ⟨v, (hAB v).resolve_right hv⟩) huv)
  · by_cases h : a ∈ B ∧ b ∈ B
    · exact hB.notMem_openSegment ⟨a, h.1⟩ ⟨b, h.2⟩ ⟨v, hmem (hsub h.1 h.2 hv)⟩ hab hv
    · obtain ⟨ha, hb⟩ := (hadj a b hab).resolve_right h
      have hv' : v ∉ B := fun hv' => disjoint_left.1 (hE a ha b hb hab h) hv (hBT v hv')
      exact hA.notMem_openSegment ⟨a, ha⟩ ⟨b, hb⟩ ⟨v, (hAB v).resolve_right hv'⟩ hab hv
  · by_cases h : a ∈ B ∧ b ∈ B <;> by_cases h' : c ∈ B ∧ d ∈ B
    · exact hB.disjoint_openSegment ⟨a, h.1⟩ ⟨b, h.2⟩ ⟨c, h'.1⟩ ⟨d, h'.2⟩ hab hcd
        fun h1 => hne (congrArg (Sym2.map Subtype.val) h1)
    · obtain ⟨hc, hd⟩ := (hadj c d hcd).resolve_right h'
      exact ((hE c hc d hd hcd h').mono_right (hsub h.1 h.2)).symm
    · obtain ⟨ha, hb⟩ := (hadj a b hab).resolve_right h
      exact (hE a ha b hb hab h).mono_right (hsub h'.1 h'.2)
    · obtain ⟨ha, hb⟩ := (hadj a b hab).resolve_right h
      obtain ⟨hc, hd⟩ := (hadj c d hcd).resolve_right h'
      exact hA.disjoint_openSegment ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ ⟨d, hd⟩ hab hcd
        fun h1 => hne (congrArg (Sym2.map Subtype.val) h1)

end Module

end IsStraightDrawing

/-! ### Thin triangles -/

/-- The triangle with the base from `(0, 0)` to `(1, 0)` and with the slopes `δ` and `-δ` of the
other two sides. -/
def thinTriangle (δ : ℝ) : Set (ℝ × ℝ) :=
  {z | 0 ≤ z.2 ∧ z.2 ≤ δ * z.1 ∧ z.2 ≤ δ * (1 - z.1)}

theorem convex_thinTriangle (δ : ℝ) : Convex ℝ (thinTriangle δ) := by
  rintro ⟨x₁, y₁⟩ ⟨h1, h2, h3⟩ ⟨x₂, y₂⟩ ⟨h4, h5, h6⟩ s t hs ht hst
  simp only [thinTriangle, mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at *
  obtain rfl : s = 1 - t := by linarith
  refine ⟨by positivity, ?_, ?_⟩ <;> nlinarith

theorem thinTriangle_mono {δ ε : ℝ} (hδ : 0 < δ) (h : δ ≤ ε) :
    thinTriangle δ ⊆ thinTriangle ε := by
  rintro ⟨x, y⟩ ⟨h1, h2, h3⟩
  simp only [thinTriangle, mem_ofPred_eq] at *
  have hx : 0 ≤ x := nonneg_of_mul_nonneg_right (h1.trans h2) hδ
  have hx' : 0 ≤ 1 - x := nonneg_of_mul_nonneg_right (h1.trans h3) hδ
  exact ⟨h1, h2.trans (by gcongr), h3.trans (by gcongr)⟩

private theorem isCompact_segment_prod (u v : ℝ × ℝ) : IsCompact (segment ℝ u v) := by
  rw [segment_eq_image]
  exact isCompact_Icc.image (by fun_prop)

/-- A segment that is disjoint from the base avoids a thin triangle. -/
theorem exists_disjoint_thinTriangle {u v : ℝ × ℝ}
    (h : Disjoint (segment ℝ u v) (segment ℝ (0, 0) (1, 0))) :
    ∃ δ > 0, Disjoint (segment ℝ u v) (thinTriangle δ) := by
  obtain ⟨f, s, t, hs, hst, ht⟩ := geometric_hahn_banach_compact_closed (convex_segment u v)
    (isCompact_segment_prod u v) (convex_segment (0, 0) (1, 0))
    (isCompact_segment_prod (0, 0) (1, 0)).isClosed h
  have h0 : t < 0 := by
    have := ht _ (left_mem_segment ℝ _ _)
    rwa [show ((0, 0) : ℝ × ℝ) = 0 from rfl, map_zero] at this
  have h1 := ht _ (right_mem_segment ℝ _ _)
  have hf (x y : ℝ) : f (x, y) = x * f (1, 0) + y * f (0, 1) := by
    rw [← smul_eq_mul, ← smul_eq_mul, ← map_smul, ← map_smul, ← map_add]
    simp
  have hδ : 0 < (t - s) / (|f (0, 1)| + 1) := div_pos (by linarith) (by positivity)
  refine ⟨_, hδ, disjoint_left.2 ?_⟩
  rintro ⟨x, y⟩ hx ⟨h2, h3, h4⟩
  simp only at h2 h3 h4
  have h5 := hs _ hx
  rw [hf] at h5
  have hx0 : 0 ≤ x := nonneg_of_mul_nonneg_right (h2.trans h3) hδ
  have hx1 : 0 ≤ 1 - x := nonneg_of_mul_nonneg_right (h2.trans h4) hδ
  have h6 : y ≤ (t - s) / (|f (0, 1)| + 1) := h3.trans (mul_le_of_le_one_right hδ.le (by linarith))
  have h7 : y * (|f (0, 1)| + 1) ≤ t - s := (le_div_iff₀ (by positivity)).1 h6
  have h8 := neg_abs_le (f (0, 1))
  nlinarith [mul_nonneg hx0 (sub_nonneg.2 h1.le), mul_nonneg hx1 (neg_nonneg.2 h0.le),
    mul_nonneg h2 (by linarith : 0 ≤ f (0, 1) + |f (0, 1)|)]

/-- A segment that meets the base in the left end avoids a thin triangle outside of this end. -/
theorem exists_disjoint_thinTriangle_left {v : ℝ × ℝ} (hv : v ∉ segment ℝ (0, 0) (1, 0))
    (hv' : ((1, 0) : ℝ × ℝ) ∉ segment ℝ (0, 0) v) :
    ∃ δ > 0, Disjoint (openSegment ℝ (0, 0) v) (thinTriangle δ) := by
  obtain ⟨x, y⟩ := v
  have key {δ : ℝ} (h : 0 ≤ y → ¬ y ≤ δ * x) :
      Disjoint (openSegment ℝ (0, 0) (x, y)) (thinTriangle δ) := by
    refine disjoint_left.2 ?_
    rintro _ ⟨s, t, hs, ht, hst, rfl⟩ ⟨h2, h3, -⟩
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_zero, zero_add] at h2 h3
    refine h (nonneg_of_mul_nonneg_right h2 ht) (le_of_mul_le_mul_left ?_ ht)
    linarith
  rcases lt_trichotomy y 0 with hy | rfl | hy
  · exact ⟨1, one_pos, key fun h => absurd h (not_le.2 hy)⟩
  · refine ⟨1, one_pos, key fun _ h => ?_⟩
    rw [one_mul] at h
    rcases le_total x 1 with h1 | h1
    · exact hv ⟨1 - x, x, by linarith, h, by ring, by simp⟩
    · refine hv' ⟨1 - x⁻¹, x⁻¹, ?_, by positivity, by ring, ?_⟩
      · exact sub_nonneg.2 (inv_le_one_of_one_le₀ h1)
      · have : x⁻¹ * x = 1 := inv_mul_cancel₀ (by linarith)
        simp [this]
  · refine ⟨y / (|x| + 1), by positivity, key fun _ h => ?_⟩
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at h
    nlinarith [le_abs_self x]

/-- A segment that meets the base in the right end avoids a thin triangle outside of this end. -/
theorem exists_disjoint_thinTriangle_right {v : ℝ × ℝ} (hv : v ∉ segment ℝ (0, 0) (1, 0))
    (hv' : ((0, 0) : ℝ × ℝ) ∉ segment ℝ (1, 0) v) :
    ∃ δ > 0, Disjoint (openSegment ℝ (1, 0) v) (thinTriangle δ) := by
  -- the reflection in the line through the middle of the base
  let ρ : ℝ × ℝ →ᵃ[ℝ] ℝ × ℝ :=
    ((-LinearMap.fst ℝ ℝ ℝ).prod (LinearMap.snd ℝ ℝ ℝ)).toAffineMap + AffineMap.const ℝ _ (1, 0)
  have hρ (z : ℝ × ℝ) : ρ z = (1 - z.1, z.2) := by
    simp [ρ, sub_eq_neg_add]
  have hρρ (z : ℝ × ℝ) : ρ (ρ z) = z := by simp [hρ]
  have h0 : ρ (0, 0) = (1, 0) := by simp [hρ]
  have h1 : ρ (1, 0) = (0, 0) := by simp [hρ]
  have h2 : ρ v ∉ segment ℝ (0, 0) (1, 0) := fun h => hv (by
    have := mem_image_of_mem ρ h
    rwa [image_segment, hρρ, h0, h1, segment_symm] at this)
  have h3 : ((1, 0) : ℝ × ℝ) ∉ segment ℝ (0, 0) (ρ v) := fun h => hv' (by
    have := mem_image_of_mem ρ h
    rwa [image_segment, hρρ, h0, h1] at this)
  obtain ⟨δ, hδ, h⟩ := exists_disjoint_thinTriangle_left h2 h3
  refine ⟨δ, hδ, disjoint_left.2 fun z hz hzT => disjoint_left.1 h (?_ : ρ z ∈ _) ?_⟩
  · rw [← h1, ← image_openSegment]
    exact mem_image_of_mem _ hz
  · rw [hρ]
    exact ⟨hzT.1, hzT.2.2, by simpa using hzT.2.1⟩

/-- **Thin triangles over an edge.** If the segment from `(0, 0)` to `(1, 0)` is an edge of a
straight drawing of a finite graph, then a thin triangle over this edge contains no other vertices
and no points of the open segments of the other edges. -/
theorem IsStraightDrawing.exists_thinTriangle [Finite V] {p : V → ℝ × ℝ}
    (h : IsStraightDrawing G p) {c d : V} (hcd : G.Adj c d) (hc : p c = (0, 0))
    (hd : p d = (1, 0)) : ∃ δ > 0, (∀ v, v ≠ c → v ≠ d → p v ∉ thinTriangle δ) ∧
      ∀ u v, G.Adj u v → s(u, v) ≠ s(c, d) →
        Disjoint (openSegment ℝ (p u) (p v)) (thinTriangle δ) := by
  have hev {S : Set (ℝ × ℝ)} (hS : ∃ δ > 0, Disjoint S (thinTriangle δ)) :
      ∀ᶠ δ in 𝓝[>] (0 : ℝ), Disjoint S (thinTriangle δ) := by
    obtain ⟨δ, hδ, h1⟩ := hS
    filter_upwards [Ioc_mem_nhdsGT hδ] with ε hε
    exact h1.mono_right (thinTriangle_mono hε.1 hε.2)
  have h1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ v, v ≠ c → v ≠ d → p v ∉ thinTriangle δ := by
    refine eventually_all.2 fun v => eventually_imp_distrib_left.2 fun hvc =>
      eventually_imp_distrib_left.2 fun hvd => ?_
    have h2 : Disjoint (segment ℝ (p v) (p v)) (segment ℝ (0, 0) (1, 0)) := by
      rw [segment_same, disjoint_singleton_left, ← hc, ← hd]
      exact fun h' => (h.eq_or_eq c d v hcd h').elim hvc hvd
    filter_upwards [hev (exists_disjoint_thinTriangle h2)] with δ hδ
    rwa [segment_same, disjoint_singleton_left] at hδ
  have hleft (v : V) (hcv : G.Adj c v) (hvd : v ≠ d) :
      ∀ᶠ δ in 𝓝[>] (0 : ℝ), Disjoint (openSegment ℝ (p c) (p v)) (thinTriangle δ) := by
    rw [hc]
    refine hev (exists_disjoint_thinTriangle_left (fun h' => ?_) fun h' => ?_)
    · rw [← hc, ← hd] at h'
      exact (h.eq_or_eq c d v hcd h').elim hcv.ne' hvd
    · rw [← hc, ← hd] at h'
      exact (h.eq_or_eq c v d hcv h').elim hcd.ne' hvd.symm
  have hright (v : V) (hdv : G.Adj d v) (hvc : v ≠ c) :
      ∀ᶠ δ in 𝓝[>] (0 : ℝ), Disjoint (openSegment ℝ (p d) (p v)) (thinTriangle δ) := by
    rw [hd]
    refine hev (exists_disjoint_thinTriangle_right (fun h' => ?_) fun h' => ?_)
    · rw [← hc, ← hd] at h'
      exact (h.eq_or_eq c d v hcd h').elim hvc hdv.ne'
    · rw [← hc, ← hd] at h'
      exact (h.eq_or_eq d v c hdv h').elim hcd.ne hvc.symm
  have h2 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ u v, G.Adj u v → s(u, v) ≠ s(c, d) →
      Disjoint (openSegment ℝ (p u) (p v)) (thinTriangle δ) := by
    refine eventually_all.2 fun u => eventually_all.2 fun v =>
      eventually_imp_distrib_left.2 fun huv => eventually_imp_distrib_left.2 fun hne => ?_
    by_cases huc : u = c
    · subst huc
      exact hleft v huv fun h' => hne (h' ▸ rfl)
    by_cases hud : u = d
    · subst hud
      exact hright v huv fun h' => hne (h' ▸ Sym2.eq_swap)
    by_cases hvc : v = c
    · subst hvc
      simp only [openSegment_symm ℝ (p u)]
      exact hleft u huv.symm hud
    by_cases hvd : v = d
    · subst hvd
      simp only [openSegment_symm ℝ (p u)]
      exact hright u huv.symm huc
    have h3 : Disjoint (segment ℝ (p u) (p v)) (segment ℝ (0, 0) (1, 0)) := by
      rw [← hc, ← hd]
      refine disjoint_left.2 fun x hx hx' => ?_
      obtain ⟨w, h4, h5, -⟩ := h.exists_common u v c d huv hcd hne x hx hx'
      rcases h4 with rfl | rfl <;> rcases h5 with h5 | h5 <;> contradiction
    filter_upwards [hev (exists_disjoint_thinTriangle h3)] with δ hδ
    exact hδ.mono_left (openSegment_subset_segment ℝ _ _)
  obtain ⟨δ, ⟨h3, h4⟩, hδ⟩ := ((h1.and h2).and self_mem_nhdsWithin).exists
  exact ⟨δ, hδ, h3, h4⟩

/-! ### Based drawings -/

/-- **Based drawings**: a straight drawing in `ℝ × ℝ` with the vertices `a` and `b` in `(0, 0)` and
`(1, 0)`, and all other vertices above the segment between them. -/
structure IsBasedDrawing (G : SimpleGraph V) (a b : V) (p : V → ℝ × ℝ) : Prop where
  isStraightDrawing : IsStraightDrawing G p
  left : p a = (0, 0)
  right : p b = (1, 0)
  pos : ∀ v, v ≠ a → v ≠ b → 0 < (p v).1 ∧ (p v).1 < 1 ∧ 0 < (p v).2

/-- **Normalization**: if all vertices except `a` and `b` lie in the open upper half-plane, a
projective transformation that fixes the points `(0, 0)` and `(1, 0)` gives a based drawing. -/
theorem IsStraightDrawing.exists_isBasedDrawing [Finite V] {p : V → ℝ × ℝ}
    (h : IsStraightDrawing G p) {a b : V} (ha : p a = (0, 0)) (hb : p b = (1, 0))
    (hpos : ∀ v, v ≠ a → v ≠ b → 0 < (p v).2) : ∃ q, IsBasedDrawing G a b q := by
  have hnonneg (v : V) : 0 ≤ (p v).2 := by
    by_cases hva : v = a
    · rw [hva, ha]
    by_cases hvb : v = b
    · rw [hvb, hb]
    exact (hpos v hva hvb).le
  obtain ⟨s, hs0, hs⟩ : ∃ s : ℝ, 0 ≤ s ∧ ∀ v, v ≠ a → v ≠ b → 0 < (p v).1 + s * (p v).2 := by
    obtain ⟨s, hs⟩ := (finite_range fun v => (1 - (p v).1) / (p v).2).bddAbove
    refine ⟨max s 0, le_max_right _ _, fun v hva hvb => ?_⟩
    have h1 := (div_le_iff₀ (hpos v hva hvb)).1 (hs ⟨v, rfl⟩)
    nlinarith [le_max_left s 0, hpos v hva hvb]
  obtain ⟨t, ht0, ht⟩ : ∃ t : ℝ, 0 ≤ t ∧ ∀ v, v ≠ a → v ≠ b →
      (p v).1 + s * (p v).2 < 1 + t * (p v).2 := by
    obtain ⟨t, ht⟩ := (finite_range fun v => ((p v).1 + s * (p v).2) / (p v).2).bddAbove
    refine ⟨max t 0, le_max_right _ _, fun v hva hvb => ?_⟩
    have h1 := (div_le_iff₀ (hpos v hva hvb)).1 (ht ⟨v, rfl⟩)
    nlinarith [le_max_left t 0, hpos v hva hvb]
  let f : ℝ × ℝ → ℝ × ℝ := fun z => ((z.1 + s * z.2) / (1 + t * z.2), z.2 / (1 + t * z.2))
  have hden {z : ℝ × ℝ} (hz : z ∈ {z : ℝ × ℝ | 0 ≤ z.2}) : 0 < 1 + t * z.2 := by
    have := mul_nonneg ht0 hz
    linarith
  have hconv : Convex ℝ {z : ℝ × ℝ | 0 ≤ z.2} :=
    convex_halfSpace_ge (LinearMap.snd ℝ ℝ ℝ).isLinear 0
  refine ⟨f ∘ p, h.map_of_openSegment_subset hconv hnonneg ?_ ?_, by simp [f, ha],
    by simp [f, hb], fun v hva hvb => ?_⟩
  · rintro ⟨x, y⟩ hz ⟨x', y'⟩ hz' hzz
    have h1 := hden hz
    have h2 := hden hz'
    simp only [f, Prod.mk.injEq] at hzz h1 h2
    obtain ⟨h3, h4⟩ := hzz
    rw [div_eq_div_iff h1.ne' h2.ne'] at h3 h4
    have h5 : y = y' := by linarith
    subst h5
    have h6 := mul_right_cancel₀ h1.ne' h3
    rw [Prod.mk.injEq]
    exact ⟨by linarith, rfl⟩
  · rintro ⟨x, y⟩ hz ⟨x', y'⟩ hz' _ ⟨α, β, hα, hβ, hαβ, rfl⟩
    have h1 := hden hz
    have h2 := hden hz'
    simp only at h1 h2
    set D := 1 + t * y with hD
    set D' := 1 + t * y' with hD'
    have hN : 0 < α / D + β / D' := by positivity
    have h3 : 1 + t * (α / D / (α / D + β / D') * y + β / D' / (α / D + β / D') * y') =
        1 / (α / D + β / D') := by
      have h4 : α / D * D + β / D' * D' = 1 := by
        rw [div_mul_cancel₀ _ h1.ne', div_mul_cancel₀ _ h2.ne', hαβ]
      rw [eq_div_iff hN.ne']
      calc _ = (α / D + β / D') + t * (α / D * y + β / D' * y') := by
            field_simp
        _ = α / D * D + β / D' * D' := by rw [hD, hD']; ring
        _ = 1 := h4
    refine ⟨_, ⟨α / D / (α / D + β / D'), β / D' / (α / D + β / D'), by positivity, by positivity,
      by rw [← add_div, div_self hN.ne'], rfl⟩, ?_⟩
    simp only [f, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, h3, ← hD, ← hD', Prod.mk.injEq]
    constructor <;> field_simp
    ring
  · have h1 := hden (hnonneg v)
    refine ⟨div_pos (hs v hva hvb) h1, (div_lt_one h1).2 (ht v hva hvb),
      div_pos (hpos v hva hvb) h1⟩

/-- The open set in which the vertices of a based drawing lie, with the exception of the two
vertices of the base. -/
private theorem mem_of_mem_openSegment {u v z : ℝ × ℝ} (hz : z ∈ openSegment ℝ u v)
    (hu : 0 ≤ u.1 ∧ u.1 ≤ 1 ∧ 0 ≤ u.2) (hv : 0 < v.1 ∧ v.1 < 1 ∧ 0 < v.2) :
    0 < z.1 ∧ z.1 < 1 ∧ 0 < z.2 := by
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := hz
  obtain ⟨u₁, u₂⟩ := u
  obtain ⟨v₁, v₂⟩ := v
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at *
  obtain rfl : s = 1 - t := by linarith
  refine ⟨?_, ?_, ?_⟩ <;>
    nlinarith [mul_nonneg hs.le hu.1, mul_nonneg hs.le (sub_nonneg.2 hu.2.1),
      mul_nonneg hs.le hu.2.2, mul_pos ht hv.1, mul_pos ht (sub_pos.2 hv.2.1), mul_pos ht hv.2.2]

theorem IsBasedDrawing.mem_closed {a b : V} {p : V → ℝ × ℝ} (h : IsBasedDrawing G a b p) (v : V) :
    0 ≤ (p v).1 ∧ (p v).1 ≤ 1 ∧ 0 ≤ (p v).2 := by
  by_cases hva : v = a
  · simp [hva, h.left]
  by_cases hvb : v = b
  · simp [hvb, h.right]
  obtain ⟨h1, h2, h3⟩ := h.pos v hva hvb
  exact ⟨h1.le, h2.le, h3.le⟩

/-- **Gluing along an edge.** Let `A` and `B` be two sets of vertices of a finite graph with
`A ∩ B = {c, d}`, where `c` and `d` are adjacent, such that every edge lies in one of the two sets.
Let `a` and `b` be adjacent vertices in `A`. If the subgraph induced by `A` has a based drawing for
the edge from `a` to `b`, and the subgraph induced by `B` has a based drawing for the edge from `c`
to `d`, then the graph has a based drawing for the edge from `a` to `b`. The drawing of the second
part is placed into a thin triangle over the segment from `c` to `d`. -/
theorem exists_isBasedDrawing_of_induce [Finite V] {A B : Set V} (hAB : ∀ v, v ∈ A ∨ v ∈ B)
    (hadj : ∀ u v, G.Adj u v → (u ∈ A ∧ v ∈ A) ∨ (u ∈ B ∧ v ∈ B)) {a b c d : V}
    (hinter : ∀ v ∈ A, v ∈ B → v = c ∨ v = d) (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hd : d ∈ A)
    (hc' : c ∈ B) (hd' : d ∈ B) (hcd : G.Adj c d) (hne : s(a, b) = s(c, d) → a = c ∧ b = d)
    {p₁ : A → ℝ × ℝ} (h₁ : IsBasedDrawing (G.induce A) ⟨a, ha⟩ ⟨b, hb⟩ p₁)
    {p₂ : B → ℝ × ℝ} (h₂ : IsBasedDrawing (G.induce B) ⟨c, hc'⟩ ⟨d, hd'⟩ p₂) :
    ∃ p, IsBasedDrawing G a b p := by
  classical
  obtain ⟨c₁, c₂, hpc⟩ : ∃ c₁ c₂, p₁ ⟨c, hc⟩ = (c₁, c₂) := ⟨_, _, rfl⟩
  obtain ⟨d₁, d₂, hpd⟩ : ∃ d₁ d₂, p₁ ⟨d, hd⟩ = (d₁, d₂) := ⟨_, _, rfl⟩
  have hN : 0 < (d₁ - c₁) ^ 2 + (d₂ - c₂) ^ 2 := by
    by_contra! h
    have h1 : d₁ - c₁ = 0 := by nlinarith [sq_nonneg (d₁ - c₁), sq_nonneg (d₂ - c₂)]
    have h2 : d₂ - c₂ = 0 := by nlinarith [sq_nonneg (d₁ - c₁), sq_nonneg (d₂ - c₂)]
    refine hcd.ne (congrArg Subtype.val (h₁.isStraightDrawing.injective
      (a₁ := ⟨c, hc⟩) (a₂ := ⟨d, hd⟩) ?_))
    rw [hpc, hpd, Prod.mk.injEq]
    constructor <;> linarith
  set N := (d₁ - c₁) ^ 2 + (d₂ - c₂) ^ 2 with hNdef
  -- the similarity that maps the base to the segment from `c` to `d`, and its inverse
  let φ : ℝ × ℝ →ᵃ[ℝ] ℝ × ℝ :=
    (((d₁ - c₁) • LinearMap.fst ℝ ℝ ℝ - (d₂ - c₂) • LinearMap.snd ℝ ℝ ℝ).prod
      ((d₂ - c₂) • LinearMap.fst ℝ ℝ ℝ + (d₁ - c₁) • LinearMap.snd ℝ ℝ ℝ)).toAffineMap +
      AffineMap.const ℝ _ (c₁, c₂)
  let ψ : ℝ × ℝ →ᵃ[ℝ] ℝ × ℝ :=
    ((((d₁ - c₁) / N) • LinearMap.fst ℝ ℝ ℝ + ((d₂ - c₂) / N) • LinearMap.snd ℝ ℝ ℝ).prod
      (((d₁ - c₁) / N) • LinearMap.snd ℝ ℝ ℝ - ((d₂ - c₂) / N) • LinearMap.fst ℝ ℝ ℝ)).toAffineMap +
      AffineMap.const ℝ _ (-(((d₁ - c₁) / N) * c₁ + ((d₂ - c₂) / N) * c₂),
        ((d₂ - c₂) / N) * c₁ - ((d₁ - c₁) / N) * c₂)
  have hφ (x y : ℝ) : φ (x, y) = ((d₁ - c₁) * x - (d₂ - c₂) * y + c₁,
      (d₂ - c₂) * x + (d₁ - c₁) * y + c₂) := by simp [φ]
  have hψ (x y : ℝ) : ψ (x, y) = (((d₁ - c₁) * (x - c₁) + (d₂ - c₂) * (y - c₂)) / N,
      ((d₁ - c₁) * (y - c₂) - (d₂ - c₂) * (x - c₁)) / N) := by
    have h1 : ψ (x, y) = ((d₁ - c₁) / N * x + (d₂ - c₂) / N * y +
        -((d₁ - c₁) / N * c₁ + (d₂ - c₂) / N * c₂), (d₁ - c₁) / N * y - (d₂ - c₂) / N * x +
          ((d₂ - c₂) / N * c₁ - (d₁ - c₁) / N * c₂)) := by simp [ψ]
    rw [h1, Prod.mk.injEq]
    constructor <;> ring
  have hψφ (z : ℝ × ℝ) : ψ (φ z) = z := by
    obtain ⟨x, y⟩ := z
    rw [hφ, hψ, Prod.mk.injEq, div_eq_iff hN.ne', div_eq_iff hN.ne', hNdef]
    constructor <;> ring
  have hφψ (z : ℝ × ℝ) : φ (ψ z) = z := by
    obtain ⟨x, y⟩ := z
    rw [hψ, hφ, Prod.mk.injEq]
    constructor <;> field_simp <;> rw [hNdef] <;> ring
  -- a thin triangle that avoids the first drawing
  have hq := h₁.isStraightDrawing.map ψ convex_univ (fun _ => mem_univ _)
    (Function.LeftInverse.injective hφψ).injOn
  obtain ⟨δ, hδ, hδ₁, hδ₂⟩ := hq.exists_thinTriangle (c := ⟨c, hc⟩) (d := ⟨d, hd⟩) hcd
    (by rw [Function.comp_apply, hpc, hψ]; simp)
    (by
      rw [Function.comp_apply, hpd, hψ, Prod.mk.injEq, div_eq_iff hN.ne', div_eq_iff hN.ne', hNdef]
      constructor <;> ring)
  -- the second drawing is made thin
  have hthin : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ v : B, v ≠ ⟨c, hc'⟩ → v ≠ ⟨d, hd'⟩ →
      ((p₂ v).1, ε * (p₂ v).2) ∈ thinTriangle δ ∧ (0 < (φ ((p₂ v).1, ε * (p₂ v).2)).1 ∧
        (φ ((p₂ v).1, ε * (p₂ v).2)).1 < 1 ∧ 0 < (φ ((p₂ v).1, ε * (p₂ v).2)).2) := by
    refine eventually_all.2 fun v => eventually_imp_distrib_left.2 fun hvc =>
      eventually_imp_distrib_left.2 fun hvd => ?_
    obtain ⟨hx, hx', hy⟩ := h₂.pos v hvc hvd
    have hlim {f : ℝ → ℝ} (hf : Continuous f) {r : ℝ} (hr : f 0 < r) :
        ∀ᶠ ε in 𝓝[>] (0 : ℝ), f ε < r :=
      (hf.continuousAt.eventually_lt_const hr).filter_mono nhdsWithin_le_nhds
    have hlim' {f : ℝ → ℝ} (hf : Continuous f) {r : ℝ} (hr : r < f 0) :
        ∀ᶠ ε in 𝓝[>] (0 : ℝ), r < f ε :=
      (hf.continuousAt.eventually_const_lt hr).filter_mono nhdsWithin_le_nhds
    have h3 := hlim (f := fun ε => ε * (p₂ v).2) (by fun_prop) (r := δ * (p₂ v).1)
      (by rw [zero_mul]; positivity)
    have h4 := hlim (f := fun ε => ε * (p₂ v).2) (by fun_prop) (r := δ * (1 - (p₂ v).1))
      (by rw [zero_mul]; exact mul_pos hδ (sub_pos.2 hx'))
    refine Eventually.and ?_ ?_
    · filter_upwards [h3, h4, self_mem_nhdsWithin] with ε h3 h4 hε
      exact ⟨mul_nonneg (le_of_lt hε) hy.le, h3.le, h4.le⟩
    by_cases hab : s(a, b) = s(c, d)
    · obtain ⟨rfl, rfl⟩ := hne hab
      have h5 := hpc.symm.trans h₁.left
      have h6 := hpd.symm.trans h₁.right
      rw [Prod.mk.injEq] at h5 h6
      filter_upwards [self_mem_nhdsWithin] with ε hε
      rw [hφ, h5.1, h5.2, h6.1, h6.2]
      simpa using ⟨hx, hx', mul_pos hε hy⟩
    · -- the limit lies on the open segment from `c` to `d`
      have h0 : φ ((p₂ v).1, 0) ∈ openSegment ℝ (p₁ ⟨c, hc⟩) (p₁ ⟨d, hd⟩) := by
        refine ⟨1 - (p₂ v).1, (p₂ v).1, sub_pos.2 hx', hx, by ring, ?_⟩
        rw [hpc, hpd, hφ]
        simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Prod.mk.injEq]
        constructor <;> ring
      have h5 : 0 < (φ ((p₂ v).1, 0)).1 ∧ (φ ((p₂ v).1, 0)).1 < 1 ∧
          0 < (φ ((p₂ v).1, 0)).2 := by
        by_cases h6 : d = a ∨ d = b
        · have h7 : c ≠ a ∧ c ≠ b := by
            constructor <;> rintro rfl <;> rcases h6 with rfl | rfl
            exacts [hcd.ne rfl, hab rfl, hab Sym2.eq_swap, hcd.ne rfl]
          rw [openSegment_symm] at h0
          exact mem_of_mem_openSegment h0 (h₁.mem_closed _) (h₁.pos _
            (fun h => h7.1 (congrArg Subtype.val h)) fun h => h7.2 (congrArg Subtype.val h))
        · push Not at h6
          exact mem_of_mem_openSegment h0 (h₁.mem_closed _) (h₁.pos _
            (fun h => h6.1 (congrArg Subtype.val h)) fun h => h6.2 (congrArg Subtype.val h))
      simp only [hφ] at h5 ⊢
      exact (hlim' (by fun_prop) (by simpa using h5.1)).and
        ((hlim (by fun_prop) (by simpa using h5.2.1)).and
          (hlim' (by fun_prop) (by simpa using h5.2.2)))
  obtain ⟨ε, hε, hεpos⟩ := (hthin.and self_mem_nhdsWithin).exists
  let σ : ℝ × ℝ →ᵃ[ℝ] ℝ × ℝ :=
    ((LinearMap.fst ℝ ℝ ℝ).prod (ε • LinearMap.snd ℝ ℝ ℝ)).toAffineMap
  have hσ (z : ℝ × ℝ) : σ z = (z.1, ε * z.2) := by simp [σ]
  have hσinj : Function.Injective σ := fun z w hzw => by
    rw [hσ, hσ, Prod.mk.injEq] at hzw
    exact Prod.ext hzw.1 (mul_left_cancel₀ (ne_of_gt hεpos) hzw.2)
  let p : V → ℝ × ℝ := fun v => if h : v ∈ A then p₁ ⟨v, h⟩ else
    φ (σ (p₂ ⟨v, (hAB v).resolve_left h⟩))
  have hpA (v : A) : p v = p₁ v := dite_eq_left v.2
  have hpB (v : B) : p v = φ (σ (p₂ v)) := by
    by_cases h : (v : V) ∈ A
    · rcases hinter v h v.2 with h' | h'
      · obtain rfl : v = ⟨c, hc'⟩ := Subtype.ext h'
        rw [hpA ⟨c, hc⟩, hpc, h₂.left, hσ, hφ]
        simp
      · obtain rfl : v = ⟨d, hd'⟩ := Subtype.ext h'
        rw [hpA ⟨d, hd⟩, hpd, h₂.right, hσ, hφ]
        simp
    · exact dite_eq_right h
  have hσT (v : B) : σ (p₂ v) ∈ thinTriangle δ := by
    by_cases hvc : v = ⟨c, hc'⟩
    · rw [hvc, h₂.left, hσ]
      simp [thinTriangle, hδ.le]
    by_cases hvd : v = ⟨d, hd'⟩
    · rw [hvd, h₂.right, hσ]
      simp [thinTriangle, hδ.le]
    rw [hσ]
    exact (hε v hvc hvd).1
  refine ⟨p, ?_, (hpA ⟨a, ha⟩).trans h₁.left, (hpA ⟨b, hb⟩).trans h₁.right, fun v hva hvb => ?_⟩
  · refine IsStraightDrawing.of_induce (T := φ '' thinTriangle δ) hAB hadj ?_ ?_
      ((convex_thinTriangle δ).affine_image φ) ?_ ?_ ?_
    · rw [show p ∘ Subtype.val = p₁ from funext hpA]
      exact h₁.isStraightDrawing
    · rw [show p ∘ Subtype.val = φ.comp σ ∘ p₂ from funext hpB]
      exact h₂.isStraightDrawing.map _ convex_univ (fun _ => mem_univ _)
        ((Function.LeftInverse.injective hψφ).comp hσinj).injOn
    · exact fun v hv => ⟨_, hσT ⟨v, hv⟩, (hpB ⟨v, hv⟩).symm⟩
    · rintro v hv ⟨z, hz, hzv⟩
      have hvA := (hAB v).resolve_right hv
      refine hδ₁ ⟨v, hvA⟩ (fun h => hv ?_) (fun h => hv ?_) ?_
      · rwa [show v = c from congrArg Subtype.val h]
      · rwa [show v = d from congrArg Subtype.val h]
      · rwa [Function.comp_apply, ← hpA, ← hzv, hψφ]
    · intro u hu v hv huv hn
      refine disjoint_left.2 ?_
      rintro _ hz ⟨z, hzT, rfl⟩
      refine disjoint_left.1 (hδ₂ ⟨u, hu⟩ ⟨v, hv⟩ huv fun h => hn ?_) ?_ hzT
      · have h1 : s(u, v) = s(c, d) := congrArg (Sym2.map Subtype.val) h
        rcases Sym2.eq_iff.1 h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [⟨hc', hd'⟩, ⟨hd', hc'⟩]
      · have h1 := mem_image_of_mem ψ hz
        rwa [image_openSegment, hψφ, hpA ⟨u, hu⟩, hpA ⟨v, hv⟩] at h1
  · by_cases hv : v ∈ A
    · rw [hpA ⟨v, hv⟩]
      exact h₁.pos _ (fun h => hva (congrArg Subtype.val h)) fun h => hvb (congrArg Subtype.val h)
    · have hvB := (hAB v).resolve_left hv
      rw [hpB ⟨v, hvB⟩, hσ]
      refine (hε ⟨v, hvB⟩ (fun h => hv ?_) fun h => hv ?_).2
      · rwa [show v = c from congrArg Subtype.val h]
      · rwa [show v = d from congrArg Subtype.val h]

/-- A finite graph with only one edge has a based drawing. -/
theorem exists_isBasedDrawing_of_forall_eq [Finite V] {a b : V} (hab : a ≠ b)
    (h : ∀ u v, G.Adj u v → s(u, v) = s(a, b)) : ∃ p, IsBasedDrawing G a b p := by
  classical
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin V
  let p : V → ℝ × ℝ := fun v => if v = a then (0, 0) else if v = b then (1, 0) else
    (1 / 2, 1 + ((e v : ℕ) : ℝ))
  have hpa : p a = (0, 0) := ite_eq_left rfl
  have hpb : p b = (1, 0) := (ite_eq_right hab.symm).trans (ite_eq_left rfl)
  have hp {v : V} (hva : v ≠ a) (hvb : v ≠ b) : p v = (1 / 2, 1 + ((e v : ℕ) : ℝ)) := by
    simp only [p, ite_eq_right hva, ite_eq_right hvb]
  have hpos {v : V} (hva : v ≠ a) (hvb : v ≠ b) : 0 < (p v).2 := by
    rw [hp hva hvb]
    positivity
  have hinj : Function.Injective p := by
    intro u v huv
    by_cases hua : u = a <;> by_cases hub : u = b <;> by_cases hva : v = a <;>
      by_cases hvb : v = b
    all_goals try first
      | exact hua.trans hva.symm
      | exact hub.trans hvb.symm
      | (have h1 := hpos hua hub; rw [huv] at h1; simp [hva, hvb, hpa, hpb] at h1)
      | (have h1 := hpos hva hvb; rw [← huv] at h1; simp [hua, hub, hpa, hpb] at h1)
      | (rw [hua, hvb, hpa, hpb] at huv; simp at huv)
      | (rw [hub, hva, hpa, hpb] at huv; simp at huv)
    rw [hp hua hub, hp hva hvb, Prod.mk.injEq, add_right_inj, Nat.cast_inj] at huv
    exact e.injective (Fin.ext huv.2)
  refine ⟨p, ⟨hinj, fun u v w huv hw => ?_, fun u v u' v' huv huv' hne => ?_⟩, hpa, hpb,
    fun v hva hvb => ?_⟩
  · have h1 : w = a ∨ w = b := by
      by_contra! hcon
      have h2 : p w ∈ segment ℝ ((0, 0) : ℝ × ℝ) (1, 0) := by
        rcases Sym2.eq_iff.1 (h u v huv) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rwa [hpa, hpb] at hw
        · rwa [hpa, hpb, segment_symm] at hw
      obtain ⟨s, t, -, -, -, hst⟩ := h2
      have h3 := hpos hcon.1 hcon.2
      rw [← hst] at h3
      simp at h3
    have h2 : w ∈ s(u, v) := h u v huv ▸ Sym2.mem_iff.2 h1
    exact Sym2.mem_iff.1 h2
  · exact (hne ((h u v huv).trans (h u' v' huv').symm)).elim
  · refine ⟨?_, ?_, hpos hva hvb⟩ <;> rw [hp hva hvb] <;> norm_num

end TopComb
