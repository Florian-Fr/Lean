module

public import AdmissiblePrescribable.PLGen.FixedBlockGen
public import AdmissiblePrescribable.PLGen.Chart

@[expose] public section

/-!
# Auxiliary lemmas for C4′

* `eqOn_convexHull_of_eqOn`: affine maps equal on a set are equal on its convex hull.
* `sum_mem_interior_of_pos`: a convex combination of points of a convex set, one of them interior
  with positive weight, is interior.
* `exists_indep_subset`: a finite family has an independent subfamily spanning the same space.
* Tagged heads: `openCone`, spans and independence of `s.map (tag j)`, `tag j v = (j, v)`.
-/

noncomputable section

open Set Finset Module Geometry

namespace AdmissiblePrescribable.PLGen

open PLApprox (liftw)

/-- Affine maps equal on a set are equal on its convex hull. -/
theorem eqOn_convexHull_of_eqOn {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F]
    [Module ℝ F] {f g : E →ᵃ[ℝ] F} {s : Set E} (h : EqOn f g s) :
    EqOn f g (convexHull ℝ s) :=
  (AffineMap.eqOn_affineSpan h).mono (convexHull_subset_affineSpan s)

/-- A convex combination with an interior point of positive weight is interior. -/
theorem sum_mem_interior_of_pos {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} (hs : Convex ℝ s) {t : Finset ι} {w : ι → ℝ} {z : ι → E}
    (hw0 : ∀ i ∈ t, 0 ≤ w i) (hw1 : ∑ i ∈ t, w i = 1) (hz : ∀ i ∈ t, z i ∈ s) {u : ι}
    (hu : u ∈ t) (hwu : 0 < w u) (hzu : z u ∈ interior s) :
    ∑ i ∈ t, w i • z i ∈ interior s := by
  classical
  rw [← Finset.add_sum_erase t _ hu]
  have hr : ∑ i ∈ t.erase u, w i = 1 - w u := by
    rw [← Finset.add_sum_erase t _ hu] at hw1; linarith
  have hr0 : ∀ i ∈ t.erase u, 0 ≤ w i := fun i hi => hw0 i (Finset.mem_of_mem_erase hi)
  rcases (show 0 ≤ 1 - w u by linarith [Finset.sum_nonneg hr0, hr]).eq_or_lt with h0 | hpos
  · have hz0 : ∀ i ∈ t.erase u, w i = 0 := by
      have := (Finset.sum_eq_zero_iff_of_nonneg hr0).1 (hr.trans h0.symm)
      exact this
    rw [Finset.sum_eq_zero fun i hi => by rw [hz0 i hi, zero_smul], add_zero]
    have hw : w u = 1 := by linarith
    rw [hw, one_smul]; exact hzu
  · set r := 1 - w u
    have hy : r⁻¹ • ∑ i ∈ t.erase u, w i • z i ∈ s := by
      rw [Finset.smul_sum]
      simp_rw [smul_smul]
      refine hs.sum_mem (fun i hi => mul_nonneg (inv_nonneg.2 hpos.le) (hr0 i hi)) ?_
        fun i hi => hz i (Finset.mem_of_mem_erase hi)
      rw [← Finset.mul_sum, hr, inv_mul_cancel₀ hpos.ne']
    have := hs.combo_interior_self_mem_interior hzu hy hwu hpos.le (by ring)
    rwa [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul] at this

/-- An independent subfamily spanning the same space. -/
theorem exists_indep_subset {α V : Type*} [DecidableEq α] [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (s : Finset α) (f : α → V) :
    ∃ c ⊆ s, LinearIndependent ℝ (fun v : ↥c => f v) ∧
      #c = finrank ℝ ↥(Submodule.span ℝ (f '' (s : Set α))) := by
  classical
  obtain ⟨c, hc, hmax⟩ := (s.powerset.filter fun c : Finset α =>
    LinearIndependent ℝ (fun v : ↥c => f v)).exists_max_image card
    ⟨∅, mem_filter.2 ⟨empty_mem_powerset s, linearIndependent_empty_type⟩⟩
  obtain ⟨hcs, hind⟩ := mem_filter.1 hc
  rw [Finset.mem_powerset] at hcs
  have hspan : Submodule.span ℝ (f '' (s : Set α)) = Submodule.span ℝ (f '' (c : Set α)) := by
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_mono (Set.image_mono
      (coe_subset.2 hcs)))
    rintro _ ⟨v, hv, rfl⟩
    by_contra hnot
    have hvc : v ∉ (c : Set α) := fun h => hnot (Submodule.subset_span ⟨v, h, rfl⟩)
    have hins : LinearIndepOn ℝ f (insert v (c : Set α)) :=
      (linearIndepOn_insert hvc).2 ⟨hind, hnot⟩
    rw [← Finset.coe_insert] at hins
    have := hmax (insert v c) (mem_filter.2 ⟨Finset.mem_powerset.2 (insert_subset hv hcs), hins⟩)
    rw [card_insert_of_notMem (fun h => hvc h)] at this
    omega
  refine ⟨c, hcs, hind, ?_⟩
  rw [hspan]
  have := finrank_span_eq_card hind
  rw [Fintype.card_coe] at this
  rw [← this, show Set.range (fun v : ↥c => f v) = f '' (c : Set α) by ext x; simp]

/-! ### Tagged heads -/

section Tag

variable {m : ℕ} {β : Type*} {D : ℕ}

/-- The tag `v ↦ (j, v)`. -/
def tag (j : Fin m) : β ↪ Fin m × β := ⟨fun v => (j, v), fun _ _ h => (Prod.mk.inj h).2⟩

theorem span_image_map_tag (y : Fin m × β → Fin (D + 1) → ℝ) (j : Fin m) (s : Finset β) :
    Submodule.span ℝ (y '' ((s.map (tag j) : Finset (Fin m × β)) : Set (Fin m × β))) =
      Submodule.span ℝ ((fun v => y (j, v)) '' (s : Set β)) := by
  rw [coe_map, Set.image_image]; rfl

theorem openCone_map_tag (y : Fin m × β → Fin (D + 1) → ℝ) (j : Fin m) (s : Finset β) :
    RelCore.openCone y (s.map (tag j)) = RelCore.openCone (fun v => y (j, v)) s := by
  ext w
  simp only [RelCore.openCone, Set.mem_ofPred_eq, sum_map]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨fun v => a (j, v), fun v hv => ha _ (mem_map_of_mem _ hv), rfl⟩
  · rintro ⟨a, ha, rfl⟩
    refine ⟨fun i => a i.2, fun i hi => ?_, rfl⟩
    obtain ⟨v, hv, rfl⟩ := mem_map.1 hi
    exact ha v hv

theorem openCone_congr {α : Type*} {y y' : α → Fin (D + 1) → ℝ} {s : Finset α}
    (h : ∀ v ∈ s, y v = y' v) : RelCore.openCone y s = RelCore.openCone y' s := by
  ext w
  simp only [RelCore.openCone, Set.mem_ofPred_eq]
  constructor <;> rintro ⟨a, ha, rfl⟩ <;> refine ⟨a, ha, Finset.sum_congr rfl fun v hv => ?_⟩
  · rw [h v hv]
  · rw [h v hv]

theorem linearIndependent_map_tag (y : Fin m × β → Fin (D + 1) → ℝ) (j : Fin m) (s : Finset β)
    (h : LinearIndependent ℝ fun v : ↥s => y (j, v)) :
    LinearIndependent ℝ fun i : ↥(s.map (tag j)) => y i := by
  let e : ↥s ≃ ↥(s.map (tag j)) :=
    { toFun := fun v => ⟨(j, v), mem_map_of_mem _ v.2⟩
      invFun := fun i => ⟨i.1.2, by
        obtain ⟨v, hv, hvi⟩ := mem_map.1 i.2
        rw [← hvi]; exact hv⟩
      left_inv := fun v => rfl
      right_inv := fun i => by
        obtain ⟨⟨j', v⟩, hi⟩ := i
        obtain ⟨v', hv', hvi⟩ := mem_map.1 hi
        simp only [tag] at hvi
        obtain ⟨rfl, rfl⟩ := hvi
        rfl }
  rw [← linearIndependent_equiv e]
  exact h

theorem card_map_tag (j : Fin m) (s : Finset β) : #(s.map (tag j)) = #s := card_map _

theorem fst_of_mem_map_tag {j : Fin m} {s : Finset β} {i : Fin m × β} (hi : i ∈ s.map (tag j)) :
    i.1 = j := by
  obtain ⟨v, -, rfl⟩ := mem_map.1 hi
  rfl

end Tag

end AdmissiblePrescribable.PLGen
