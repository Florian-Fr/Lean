module

public import TopComb.RayCaratheodory.Faces

@[expose] public section

/-!
# Unused colours at a supporting hyperplane

If there were two unused colours beyond the supporting hyperplane,
choose the two whose minimum heights are greatest. In the witness
colour there is a point of positive height no larger than either
minimum. Its ray toward zero cannot meet their convex hull.
-/

noncomputable section

namespace TopComb.RayCaratheodory

open Module Finset
open scoped Classical RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ι κ : Type} {A : ι → Finset E}

variable [Fintype ι]

/-- The ray hypothesis leaves at most one unused colour. -/
lemma one_missing (ne : ∀ i, (A i).Nonempty) (ray : Rays A)
    (φ : E →ₗ[ℝ] ℝ) {r : ℝ} (pr : 0 < r) (c : κ → ι)
    (used : ∀ k, ∃ x ∈ A (c k), φ x = r)
    (far : ∀ i, (∀ k, c k ≠ i) → ∀ x ∈ A i, r ≤ φ x)
    {a : ι} (miss : ∀ k, c k ≠ a) {b : ι} (other : ∀ k, c k ≠ b) : b = a := by
  by_contra ba
  let U := univ.filter fun i => ∀ k, c k ≠ i
  have u : a ∈ U := mem_filter.mpr ⟨mem_univ _, miss⟩
  have v : b ∈ U := mem_filter.mpr ⟨mem_univ _, other⟩
  choose x mx least using fun i => exists_min_image (A i) φ (ne i)
  obtain ⟨i, mi, top⟩ := exists_max_image U (fun k => φ (x k)) ⟨a, u⟩
  have more : (U.erase i).Nonempty := by
    by_cases e : a = i
    · exact ⟨b, mem_erase.mpr ⟨e ▸ ba, v⟩⟩
    exact ⟨a, mem_erase.mpr ⟨e, u⟩⟩
  obtain ⟨j, mj, second⟩ := exists_max_image (U.erase i) (fun k => φ (x k)) more
  obtain ⟨ji, jU⟩ := mem_erase.mp mj
  obtain ⟨k, _, ki, h⟩ := ray j i ji
  have hit : ∃ y ∈ A k, 0 < φ y ∧ φ y ≤ φ (x j) := by
    by_cases ku : ∀ l, c l ≠ k
    · exact ⟨x k, mx k, pr.trans_le (far k ku _ (mx k)),
        second k (mem_erase.mpr ⟨ki, mem_filter.mpr ⟨mem_univ _, ku⟩⟩)⟩
    push Not at ku
    obtain ⟨l, rfl⟩ := ku
    obtain ⟨y, my, ey⟩ := used l
    exact ⟨y, my, ey.symm ▸ pr, ey.trans_le (far j (mem_filter.mp jU).2 _ (mx j))⟩
  obtain ⟨y, my, py, low⟩ := hit
  obtain ⟨t, pt, _, z⟩ := h y my
  have lt : φ ((1 - t) • y) < φ (x j) := by
    rw [map_smul, smul_eq_mul]
    exact (mul_lt_of_lt_one_left py (sub_lt_self _ pt)).trans_le low
  obtain ⟨w, m | m, e⟩ := generator z lt
  · exact e.not_ge (least j _ m)
  · exact e.not_ge ((top j jU).trans (least i _ m))


/-- Choose a shortest vector among all colourful hulls. -/
lemma closest [Nonempty ι] (ne : ∀ i, (A i).Nonempty) :
    ∃ (z : E) (f : ι → E), (∀ i, f i ∈ A i) ∧ z ∈ convexHull ℝ (Set.range f) ∧
      ∀ g : ι → E, (∀ i, g i ∈ A i) → ∀ x ∈ convexHull ℝ (Set.range g), ‖z‖ ≤ ‖x‖ := by
  have picked : (Fintype.piFinset A).Nonempty := by
    choose a m using ne
    exact ⟨a, Fintype.mem_piFinset.mpr m⟩
  have compact : ∀ f : ι → E, ∃ z ∈ convexHull ℝ (Set.range f),
      ∀ x ∈ convexHull ℝ (Set.range f), ‖z‖ ≤ ‖x‖ := fun f =>
    ((Set.finite_range f).isCompact_convexHull (𝕜 := ℝ)).exists_isMinOn
      (convexHull_nonempty_iff.mpr (Set.range_nonempty f)) continuous_norm.continuousOn
  choose y m le using compact
  obtain ⟨f, mf, h⟩ := exists_min_image (Fintype.piFinset A) (fun g => ‖y g‖) picked
  exact ⟨y f, f, Fintype.mem_piFinset.mp mf, m _, fun g mg x mx =>
    (h g (Fintype.mem_piFinset.mpr mg)).trans (le g x mx)⟩

end TopComb.RayCaratheodory
