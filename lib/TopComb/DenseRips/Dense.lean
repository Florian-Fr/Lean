module

public import TopComb.DenseRips.Certificate
public import TopComb.DenseRips.Jung
public import TopComb.MetricThickening.Complex
import Mathlib.Tactic.Linarith

/-!
# Dense sets and finite Jung estimates

The open and closed contractibility criteria in arXiv:2406.08664 by
Wang and Zhou. Strict inequalities allow an arbitrarily small loss in
density when passing to a finite net on a compact ball. Local finiteness
avoids this loss at the closed endpoint.
-/

@[expose] public section

open Metric Set TopComb.Nerve

namespace TopComb.DenseRips

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Y : Set E} {δ r a : ℝ}

/-- Every point of the ambient space is within distance δ of a site. -/
def Covers (Y : Set E) (δ : ℝ) : Prop := ∀ x : E, ∃ y ∈ Y, dist x y ≤ δ

/-- Local finiteness of a set in the sense of Theorem 5 of arXiv:2406.08664. -/
def LocallyFiniteSites (Y : Set E) : Prop := ∀ C : Set E, IsCompact C → (C ∩ Y).Finite

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem Covers.nonneg (h : Covers Y δ) : 0 ≤ δ := by
  obtain ⟨y, _, hy⟩ := h 0
  exact dist_nonneg.trans hy

theorem Covers.nets_lt (h : Covers Y δ) {d : ℝ} (hd : δ < d) :
    BallNets (Subtype.val : Y → E) d := by
  have := FiniteDimensional.proper ℝ E
  intro R _
  obtain ⟨I, hI⟩ := (isCompact_closedBall (0 : E) R).elim_finite_subcover
    (fun y : Y => ball y.val d) (fun _ => isOpen_ball) fun x _ => by
      obtain ⟨y, hy, hy'⟩ := h x
      exact mem_iUnion.mpr ⟨⟨y, hy⟩, mem_ball.mpr (hy'.trans_lt hd)⟩
  refine ⟨I, fun x hx => ?_⟩
  obtain ⟨i, hi, he⟩ := mem_iUnion₂.mp (hI hx)
  exact ⟨i, hi, (mem_ball.mp he).le⟩

theorem Covers.nets (h : Covers Y δ) (hl : LocallyFiniteSites Y) :
    BallNets (Subtype.val : Y → E) δ := by
  have := FiniteDimensional.proper ℝ E
  intro R _
  have hf := (hl _ (isCompact_closedBall (0 : E) (δ + R))).preimage
    (f := (Subtype.val : Y → E)) Subtype.val_injective.injOn
  refine ⟨hf.toFinset, fun x hx => ?_⟩
  obtain ⟨y, hy, hyd⟩ := h x
  refine ⟨⟨y, hy⟩, hf.mem_toFinset.mpr ⟨mem_closedBall.mpr ?_, hy⟩, hyd⟩
  exact (dist_triangle_left y 0 x).trans (add_le_add hyd (mem_closedBall.mp hx))

/-- The center of a finite Rips face in the ambient normed space. -/
theorem center {s : Finset Y} (hne : s.Nonempty)
    (hs : ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ a) {R : ℝ} (hR : jung E * a ≤ R) :
    ∃ c : E, ∀ y ∈ s, dist c y.val ≤ R := by
  have := FiniteDimensional.proper ℝ E
  let A := (Subtype.val : Y → E) '' (s : Set Y)
  have hf : A.Finite := s.finite_toSet.image _
  have hn : A.Nonempty := (Finset.coe_nonempty.mpr hne).image _
  have ha : diam A ≤ a := by
    apply diam_le_of_forall_dist_le_of_nonempty hn
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact hs x hx y hy
  obtain ⟨c, hc⟩ := exists_isCircumcenter_of_proper hf.isBounded hn
  refine ⟨c, fun y hy => ?_⟩
  rw [dist_comm]
  exact (dist_le_radiusAt hf.isBounded (mem_image_of_mem _ hy) c).trans
    (hc.trans_le ((radius_le_jung hf hn).trans
      ((mul_le_mul_of_nonneg_left ha (jung_nonneg E)).trans hR)))

/-- Open Rips contractibility with a separate upper bound `a` on the
diameters of faces. This also applies to a distance gap below `r`. -/
theorem open_bound (h : Covers Y δ) (h₂ : 2 * δ < r) (hJ : jung E * a + δ < r)
    (hd : ∀ x y : Y, dist x y < r → dist x y ≤ a) :
    ContractibleSpace (Poly (vietorisRipsLt Y r)) := by
  have hd' : δ < min (r / 2) (r - jung E * a) := lt_min (by linarith) (by linarith)
  obtain ⟨d, hδ, hdR⟩ := exists_between hd'
  obtain ⟨hd₁, hd₂⟩ := lt_min_iff.mp hdR
  obtain ⟨y, hy, -⟩ := h 0
  have hr : 0 < r := by linarith [h.nonneg]
  let R := max d (jung E * a)
  have hR : R + d < r := by
    rw [← lt_sub_iff_add_lt]
    exact max_lt (by linarith) (by linarith)
  refine contractible_of_centers (fun i j : Y => dist i j < r)
    (fun _ => mem_vietorisRipsLt) ⟨_, singleton_mem_vietorisRipsLt hr ⟨y, hy⟩⟩
    (h.nets_lt hδ) (le_max_left _ _) (fun _ _ hnot => hR.trans_le (not_lt.mp hnot)) ?_
  intro s hs
  exact center hs.1 (fun i hi j hj => hd i j (hs.2 i hi j hj)) (le_max_right _ _)

/-- Closed Rips contractibility at the density endpoint. -/
theorem closed_bound (h : Covers Y δ) (hl : LocallyFiniteSites Y)
    (h₂ : 2 * δ ≤ r) (hJ : jung E * r + δ ≤ r) :
    ContractibleSpace (Poly (vietorisRipsLe Y r)) := by
  obtain ⟨y, hy, -⟩ := h 0
  have hr : 0 ≤ r := by linarith [h.nonneg]
  refine contractible_of_centers (fun i j : Y => dist i j ≤ r)
    (fun _ => mem_vietorisRipsLe) ⟨_, singleton_mem_vietorisRipsLe hr ⟨y, hy⟩⟩
    (h.nets hl) (show δ ≤ r - δ by linarith) ?_ ?_
  · intro i j hnot
    rw [sub_add_cancel]
    exact lt_of_not_ge hnot
  · intro s hs
    exact center hs.1 hs.2 (le_sub_iff_add_le.mpr hJ)

/-- **Theorem 1 of arXiv:2406.08664.** The open complex of a δ-dense set
is contractible above the normalized finite Jung threshold. -/
theorem open_contractible (h : Covers Y δ) (hr : δ / (1 - jung E) < r) :
    ContractibleSpace (Poly (vietorisRipsLt Y r)) := by
  have hp := sub_pos.mpr (jung_lt_one E)
  have hr' := (div_nonneg h.nonneg hp.le).trans_lt hr
  have hJ := (div_lt_iff₀ hp).mp hr
  rcases subsingleton_or_nontrivial E with he | he
  · have h₀ : Covers Y 0 := by
      obtain ⟨y, hy, -⟩ := h 0
      exact fun x => ⟨y, hy, (Subsingleton.elim x y) ▸ (dist_self _).le⟩
    exact open_bound (a := r) h₀ (by linarith) (by linarith [h.nonneg]) fun _ _ h' => h'.le
  · exact open_bound (a := r) h (by nlinarith [half_le_jung E]) (by linarith)
      fun _ _ h' => h'.le

/-- **Theorem 5 of arXiv:2406.08664.** The closed complex of locally finite
δ-dense sites is contractible at and above the normalized finite Jung threshold. -/
theorem closed_contractible (h : Covers Y δ) (hl : LocallyFiniteSites Y)
    (hr : δ / (1 - jung E) ≤ r) : ContractibleSpace (Poly (vietorisRipsLe Y r)) := by
  have hp := sub_pos.mpr (jung_lt_one E)
  have hr' := (div_nonneg h.nonneg hp.le).trans hr
  have hJ := (div_le_iff₀ hp).mp hr
  rcases subsingleton_or_nontrivial E with he | he
  · have h₀ : Covers Y 0 := by
      obtain ⟨y, hy, -⟩ := h 0
      exact fun x => ⟨y, hy, (Subsingleton.elim x y) ▸ (dist_self _).le⟩
    exact closed_bound h₀ hl (by linarith) (by linarith [h.nonneg])
  · exact closed_bound h hl (by nlinarith [half_le_jung E]) (by linarith)

end TopComb.DenseRips
