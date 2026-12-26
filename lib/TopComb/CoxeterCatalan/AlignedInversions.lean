module

public import TopComb.ArtinGroups.PositiveLift
public import TopComb.CoxeterCatalan.Compatibility

/-!
# Aligned inversions

Let `cs` be a finite Coxeter system with an orthogonal representation `ρ` and simple roots `e i`. An
element `w` is *aligned* for a list `κ` of simple reflections if `E γ δ ≤ 0 ≤ E δ γ` for all
inversions `γ` of `w` and all other positive roots `δ` in the span of the simple roots of `κ`, where
`E` is the bilinear form of the Coxeter element of `κ`. The prefixes of the sorting word of the
longest element have this property.

* `TopComb.CoxeterCatalan.IsOrthogonalRep.length_eq_of_inversionSet_subset`: the weak order in
  terms of inversions.
* `TopComb.CoxeterCatalan.IsOrthogonalRep.posLift_conj_eq`: let `u ≤ w` in the weak order and let
  `ρ u` and `ρ w` map the simple roots `e i` and `e j` to the same vector. Then the conjugates
  of the generators `σ i` and `σ j` of the Artin group by the positive lifts of `u` and `w` are
  equal.
* `TopComb.CoxeterCatalan.IsOrthogonalRep.IsAligned`: aligned elements, and
  `TopComb.CoxeterCatalan.IsOrthogonalRep.IsAligned.rotate_of_isLeftDescent`,
  `TopComb.CoxeterCatalan.IsOrthogonalRep.IsAligned.rotate_of_not_isLeftDescent`: the behavior
  under the rotation of the list.

## References

* N. Reading, *Clusters, Coxeter-sortable elements and noncrossing partitions*, Trans. Amer. Math.
  Soc. 359 (2007), 5931–5958.
-/

@[expose] public section

open Module Submodule Set CoxeterSystem TauCeti
open scoped RealInnerProductSpace NNReal

namespace TopComb.CoxeterCatalan

open AffineArrangement ArtinGroups

variable {B G : Type*} [Group G] {M : CoxeterMatrix B} {cs : CoxeterSystem M G}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {ρ : G →* (V ≃ₗᵢ[ℝ] V)} {e : B → V}

theorem posCone_map_le (κ : List B) : posCone (κ.map e) ≤ span ℝ≥0 (range e) := by
  refine span_mono fun v hv => ?_
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hv
  exact mem_range_self i

theorem rootSeq_append {cs : CoxeterSystem M G} (h : ∀ i, ρ (cs.simple i) = vrefl (e i))
    (σ₁ σ₂ : List B) :
    rootSeq e (σ₁ ++ σ₂) = rootSeq e σ₁ ++ (rootSeq e σ₂).map (ρ (cs.wordProd σ₁)) := by
  induction σ₁ with
  | nil => simp [rootSeq]
  | cons i σ₁ ih =>
    rw [List.cons_append, rootSeq, ih, rootSeq, List.map_append, List.map_map, List.cons_append,
      cs.wordProd_cons, map_mul, h]
    rfl

namespace IsOrthogonalRep

variable (h : IsOrthogonalRep cs ρ e)
include h

/-! ### Inversions -/

section Inversions

variable [Finite G] [FiniteDimensional ℝ V] {u w : G} {i j : B} {β γ : V}

omit [Finite G] in
theorem mem_inversionSet_simple_iff : e i ∈ inversionSet ρ e w ↔ cs.IsLeftDescent w i :=
  ⟨fun h₁ => by_contra fun h₂ => h.notMem_inversionSet_of_not_isLeftDescent h₂ h₁,
    h.mem_inversionSet_of_isLeftDescent⟩

omit [Finite G] in
theorem apply_mem_iff : ρ w (e i) ∈ span ℝ≥0 (range e) ↔ ¬cs.IsRightDescent w i :=
  ⟨fun h₁ h₂ => ne_zero_of_mem_roots (h.mem_roots w i)
    (h.eq_zero_of_neg_mem h₁ (h.neg_mem_of_isRightDescent h₂)), h.mem_of_not_isRightDescent w i⟩

omit [FiniteDimensional ℝ V] in
/-- Every root is positive or negative. -/
theorem mem_or_neg_mem_of_mem_roots (hβ : β ∈ roots ρ.range) :
    β ∈ span ℝ≥0 (range e) ∨ -β ∈ span ℝ≥0 (range e) := by
  rw [h.roots_range] at hβ
  obtain ⟨w, i, rfl⟩ := hβ
  exact h.mem_or_neg_mem w i

omit h [Finite G] [FiniteDimensional ℝ V] in
theorem apply_mem_roots' (w : G) (hβ : β ∈ roots ρ.range) : ρ w β ∈ roots ρ.range :=
  apply_mem_roots ⟨w, rfl⟩ hβ

/-- The inversions of `s i * w` if this element is longer than `w`. -/
theorem mem_inversionSet_simple_mul_iff (hi : ¬cs.IsLeftDescent w i) (hβ : β ∈ roots ρ.range)
    (hβP : β ∈ span ℝ≥0 (range e)) :
    β ∈ inversionSet ρ e (cs.simple i * w) ↔ β = e i ∨ vrefl (e i) β ∈ inversionSet ρ e w := by
  by_cases hne : β = e i
  · refine iff_of_true ?_ (Or.inl hne)
    rw [hne, h.mem_inversionSet_simple_iff]
    exact cs.isLeftDescent_iff_not_isLeftDescent_mul.2 (by rwa [cs.simple_mul_simple_cancel_left])
  · rw [or_iff_right hne]
    constructor
    · intro h₁
      exact ⟨apply_mem_roots (h.mem_roots_basis i).2 hβ, h.vrefl_mem_of_ne hβ hβP hne,
        h.map_inv_simple_mul_apply w i β ▸ h₁.2.2⟩
    · intro h₁
      exact ⟨hβ, hβP, (h.map_inv_simple_mul_apply w i β).symm ▸ h₁.2.2⟩

/-- The inversions of `w * s j` if this element is longer than `w`. -/
theorem mem_inversionSet_mul_simple_iff (hj : ρ w (e j) ∈ span ℝ≥0 (range e))
    (hβ : β ∈ roots ρ.range) (hβP : β ∈ span ℝ≥0 (range e)) :
    β ∈ inversionSet ρ e (w * cs.simple j) ↔ β = ρ w (e j) ∨ β ∈ inversionSet ρ e w := by
  have h₀ : ρ (w * cs.simple j)⁻¹ β = vrefl (e j) (ρ w⁻¹ β) := by
    rw [mul_inv_rev, cs.inv_simple, map_mul, h.map_simple, mul_apply]
  have h₁ : ∀ γ, ρ w⁻¹ (ρ w γ) = γ := fun γ => by
    rw [← mul_apply, ← map_mul, inv_mul_cancel, map_one, one_apply]
  have h₁' : ∀ γ, ρ w (ρ w⁻¹ γ) = γ := fun γ => by
    rw [← mul_apply, ← map_mul, mul_inv_cancel, map_one, one_apply]
  have hr := apply_mem_roots' w⁻¹ hβ
  by_cases hne : β = ρ w (e j)
  · refine iff_of_true ⟨hβ, hβP, ?_⟩ (Or.inl hne)
    rw [h₀, hne, h₁, vrefl_self (h.linearIndependent.ne_zero j), neg_neg]
    exact subset_span (mem_range_self j)
  · rw [or_iff_right hne]
    have h₂ : -ρ w⁻¹ β ≠ e j := fun h₃ => by
      have h₄ : -β = ρ w (e j) := by rw [← h₃, map_neg, h₁']
      exact ne_zero_of_mem_roots hβ (h.eq_zero_of_neg_mem hβP (h₄ ▸ hj))
    have h₃ : ρ w⁻¹ β ≠ e j := fun h₃ => hne (by rw [← h₃, h₁'])
    constructor
    · intro h₄
      refine ⟨hβ, hβP, (h.mem_or_neg_mem_of_mem_roots hr).resolve_left fun h₅ => ?_⟩
      have h₆ := h.vrefl_mem_of_ne hr h₅ h₃
      rw [← h₀] at h₆
      have h₇ := h.eq_zero_of_neg_mem h₆ h₄.2.2
      exact ne_zero_of_mem_roots (apply_mem_roots' _ hβ) h₇
    · intro h₄
      refine ⟨hβ, hβP, ?_⟩
      rw [h₀, ← map_neg]
      exact h.vrefl_mem_of_ne (neg_mem_roots hr) h₄.2.2 h₂

/-- The root sequence of a reduced word consists of the inversions. -/
theorem mem_inversionSet_of_mem_rootSeq {σ : List B} (hσ : cs.IsReduced σ)
    (hβ : β ∈ rootSeq e σ) : β ∈ inversionSet ρ e (cs.wordProd σ) := by
  induction σ generalizing β with
  | nil => simp [rootSeq] at hβ
  | cons i σ ih =>
    have hi := hσ.isLeftDescent_wordProd_cons
    rw [cs.wordProd_cons] at hi ⊢
    have hi' : ¬cs.IsLeftDescent (cs.wordProd σ) i := fun h₁ =>
      cs.isLeftDescent_iff_not_isLeftDescent_mul.1 h₁ hi
    rcases List.mem_cons.1 hβ with rfl | hβ
    · exact h.mem_inversionSet_simple_iff.2 hi
    · obtain ⟨γ, hγ, rfl⟩ := List.mem_map.1 hβ
      have hσ' : cs.IsReduced σ := by
        have := hσ.drop 1
        simpa using this
      have h₁ := ih hσ' hγ
      have hne : γ ≠ e i := fun h₂ => hi' (h.mem_inversionSet_simple_iff.1 (h₂ ▸ h₁))
      rw [h.mem_inversionSet_simple_mul_iff hi' (apply_mem_roots (h.mem_roots_basis i).2 h₁.1)
        (h.vrefl_mem_of_ne h₁.1 h₁.2.1 hne), vrefl_vrefl]
      exact Or.inr h₁

/-- **The weak order.** If the inversions of `u` are inversions of `w`, then `w = u (u⁻¹ w)` with
lengths that add up. -/
theorem length_eq_of_inversionSet_subset (hu : inversionSet ρ e u ⊆ inversionSet ρ e w) :
    cs.length w = cs.length u + cs.length (u⁻¹ * w) := by
  induction hn : cs.length u generalizing u w with
  | zero =>
    rw [cs.length_eq_zero_iff.1 hn, inv_one, one_mul, zero_add]
  | succ n ih =>
    have h₁ : u ≠ 1 := fun h₁ => by simp [h₁] at hn
    obtain ⟨i, hi⟩ := cs.exists_leftDescent_of_ne_one h₁
    have hi' := h.mem_inversionSet_simple_iff.1 (hu (h.mem_inversionSet_simple_iff.2 hi))
    have hu' := cs.isLeftDescent_iff_not_isLeftDescent_mul.1 hi
    have hw' := cs.isLeftDescent_iff_not_isLeftDescent_mul.1 hi'
    have h₂ := cs.isLeftDescent_iff.1 hi
    have h₃ := cs.isLeftDescent_iff.1 hi'
    have h₄ := ih (u := cs.simple i * u) (w := cs.simple i * w) (fun γ hγ => ?_) (by omega)
    · rw [mul_inv_rev, cs.inv_simple, mul_assoc, cs.simple_mul_simple_cancel_left] at h₄
      omega
    · have hne : γ ≠ e i := fun h₂ => hu' (h.mem_inversionSet_simple_iff.1 (h₂ ▸ hγ))
      have hr := apply_mem_roots (h.mem_roots_basis i).2 hγ.1
      have hP := h.vrefl_mem_of_ne hγ.1 hγ.2.1 hne
      have hne' : vrefl (e i) γ ≠ e i := fun h₂ => by
        have h₄ := congrArg (vrefl (e i)) h₂
        rw [vrefl_vrefl, vrefl_self (h.linearIndependent.ne_zero i)] at h₄
        exact ne_zero_of_mem_roots hγ.1 (h.eq_zero_of_neg_mem hγ.2.1
          (by rw [h₄, neg_neg]; exact subset_span (mem_range_self i)))
      have h₅ := (h.mem_inversionSet_simple_mul_iff hu' hr hP).2
        (Or.inr (by rwa [vrefl_vrefl]))
      rw [cs.simple_mul_simple_cancel_left] at h₅
      have h₆ := hu h₅
      rw [← cs.simple_mul_simple_cancel_left (w := w) i,
        h.mem_inversionSet_simple_mul_iff hw' hr hP, vrefl_vrefl] at h₆
      exact h₆.resolve_left hne'

omit [Finite G] in
/-- **The conjugates of the generators** depend only on the root, along the weak order: if
`w = u (u⁻¹ w)` with lengths that add up and if `ρ u` and `ρ w` map the simple roots `e i` and `e j`
to the same vector, then the conjugates of `σ i` and `σ j` are equal. -/
theorem posLift_conj_eq (hl : cs.length w = cs.length u + cs.length (u⁻¹ * w))
    (huw : ρ u (e i) = ρ w (e j)) :
    posLift cs u * ArtinGroup.gen M i * (posLift cs u)⁻¹ =
      posLift cs w * ArtinGroup.gen M j * (posLift cs w)⁻¹ := by
  set v := u⁻¹ * w with hv
  have hw : w = u * v := by rw [hv, mul_inv_cancel_left]
  have hv' : ρ v (e j) = e i := by
    rw [hv, map_mul, mul_apply, ← huw, ← mul_apply, ← map_mul, inv_mul_cancel, map_one, one_apply]
  have h₁ : v * cs.simple j = cs.simple i * v := by
    refine h.injective ?_
    rw [map_mul ρ v (cs.simple j), map_mul ρ (cs.simple i) v, h.map_simple, h.map_simple, ← hv',
      vrefl_map]
    group
  have h₂ : ¬cs.IsRightDescent v j := h.apply_mem_iff.1 (hv' ▸ subset_span (mem_range_self i))
  have h₃ := cs.not_isRightDescent_iff.1 h₂
  have h₄ := posLift_mul cs (u := v) (v := cs.simple j) (by rw [h₃, cs.length_simple])
  have h₅ := posLift_mul cs (u := cs.simple i) (v := v)
    (by rw [← h₁, h₃, cs.length_simple, add_comm])
  rw [← h₁, h₄, posLift_simple, posLift_simple] at h₅
  have h₆ := posLift_mul cs (u := u) (v := v) (by rw [← hw, hl])
  rw [hw, h₆]
  calc _ = posLift cs u * (ArtinGroup.gen M i * posLift cs v) * (posLift cs v)⁻¹ *
        (posLift cs u)⁻¹ := by group
    _ = _ := by rw [← h₅]; group

end Inversions

/-! ### Simple lists of generators -/

section Aligned

variable [Finite G] [FiniteDimensional ℝ V] {u w t : G} {i j : B} {β γ : V} {κ : List B}

/-- A list of simple roots without repetition is a simple list. -/
theorem isSimpleList_of_nodup {x : V} (hx : ∀ i, ⟪e i, x⟫ = 1) (hκ : κ.Nodup) :
    (∀ v ∈ roots ρ.range, ⟪v, x⟫ ≠ 0) ∧ IsSimpleList ρ.range x (κ.map e) := by
  classical
  have : Finite B := h.linearIndependent.finite
  let _ : Fintype B := Fintype.ofFinite B
  obtain ⟨h₁, h₂⟩ := h.isSimpleList (ω := Finset.univ.toList) hx (Finset.nodup_toList _) (by simp)
  obtain ⟨κ', hκ', hs⟩ := hκ.subperm (l₂ := Finset.univ.toList) (fun i _ => by simp)
  exact ⟨h₁, (h₂.of_sublist (hs.map e)).perm (hκ'.map e)⟩

/-- A root in the span of a list of simple roots is in its positive cone if it is positive. -/
theorem mem_posCone_of_mem_span (hκ : κ.Nodup) (hβ : β ∈ roots ρ.range)
    (hβP : β ∈ span ℝ≥0 (range e)) (h₁ : β ∈ span ℝ {v | v ∈ κ.map e}) :
    β ∈ posCone (κ.map e) := by
  obtain ⟨x, hx⟩ := h.exists_inner_eq_one
  refine (h.isSimpleList_of_nodup hx hκ).2.mem_posCone _ hβ ?_ h₁
  have : ∀ v ∈ range e, 0 < ⟪v, x⟫ := by
    rintro _ ⟨i, rfl⟩
    exact (hx i).symm ▸ one_pos
  have h₂ : 0 ≤ ⟪β, x⟫ := by
    clear h₁ hβ
    induction hβP using span_induction with
    | mem v hv => exact (this v hv).le
    | zero => rw [inner_zero_left]
    | add u v _ _ hu hv => rw [inner_add_left]; exact add_nonneg hu hv
    | smul a v _ hv =>
      change 0 ≤ ⟪(a : ℝ) • v, x⟫
      rw [real_inner_smul_left]
      exact mul_nonneg a.2 hv
  exact lt_of_le_of_ne h₂ ((h.isSimpleList_of_nodup hx hκ).1 β hβ).symm

omit [Finite G] [FiniteDimensional ℝ V] in
/-- An element of a parabolic subgroup preserves the span of the simple roots. -/
theorem apply_mem_span (hw : w ∈ cs.parabolic {i | i ∈ κ}) {v : V}
    (hv : v ∈ span ℝ {v | v ∈ κ.map e}) : ρ w v ∈ span ℝ {v | v ∈ κ.map e} := by
  obtain ⟨σ, hσ, rfl⟩ := cs.exists_wordProd_eq_of_mem_parabolic hw
  clear hw
  induction σ with
  | nil => rwa [cs.wordProd_nil, map_one, one_apply]
  | cons i σ ih =>
    rw [cs.wordProd_cons, map_mul, mul_apply, h.map_simple, vrefl_apply]
    refine sub_mem (ih fun j hj => hσ j (List.mem_cons_of_mem _ hj)) (smul_mem _ _ (subset_span ?_))
    exact List.mem_map.2 ⟨i, hσ i List.mem_cons_self, rfl⟩

/-- The inversions of an element of a parabolic subgroup are roots of this subgroup. -/
theorem mem_posCone_of_mem_inversionSet (hκ : κ.Nodup) (hw : w ∈ cs.parabolic {i | i ∈ κ})
    (hγ : γ ∈ inversionSet ρ e w) : γ ∈ posCone (κ.map e) := by
  classical
  have : Finite B := h.linearIndependent.finite
  let _ : Fintype B := Fintype.ofFinite B
  refine h.mem_posCone_of_mem_span hκ hγ.1 hγ.2.1 ?_
  obtain ⟨σ, hσ, rfl⟩ := cs.exists_wordProd_eq_of_mem_parabolic hw
  have h₁ := h.mem_rootSeq_of_mem_inversionSet (Finset.nodup_toList Finset.univ) (by simp) hγ
  clear hw hγ
  induction σ generalizing γ with
  | nil => simp [rootSeq] at h₁
  | cons i σ ih =>
    have hi : e i ∈ span ℝ {v | v ∈ κ.map e} :=
      subset_span (List.mem_map.2 ⟨i, hσ i List.mem_cons_self, rfl⟩)
    rcases List.mem_cons.1 h₁ with rfl | h₁
    · exact hi
    · obtain ⟨γ, hγ, rfl⟩ := List.mem_map.1 h₁
      rw [vrefl_apply]
      exact sub_mem (ih (fun j hj => hσ j (List.mem_cons_of_mem _ hj)) hγ) (smul_mem _ _ hi)

omit h [Finite G] [FiniteDimensional ℝ V] in
variable (ρ e) in
/-- The inversions of `w` are *aligned* for the Coxeter element of `κ`: if `γ` is an inversion and
`δ` is another positive root in the span of the simple roots of `κ`, then `E γ δ ≤ 0 ≤ E δ γ`. -/
def IsAligned (κ : List B) (w : G) : Prop :=
  ∀ γ ∈ inversionSet ρ e w, γ ∈ posCone (κ.map e) → ∀ δ ∈ roots ρ.range, δ ∈ posCone (κ.map e) →
    δ ∉ inversionSet ρ e w → coxForm (coxElt (κ.map e)) γ δ ≤ 0 ∧
      0 ≤ coxForm (coxElt (κ.map e)) δ γ

/-- The signs of the form for the first simple root, and the form after the rotation. -/
theorem coxForm_cons (hκ : (i :: κ).Nodup) :
    (∀ γ ∈ roots ρ.range, γ ∈ posCone ((i :: κ).map e) → γ ≠ e i →
      coxForm (coxElt ((i :: κ).map e)) (e i) γ ≤ 0 ∧
        vrefl (e i) γ ∈ posCone ((i :: κ).map e)) ∧
    (∀ γ ∈ posCone ((i :: κ).map e), 0 ≤ coxForm (coxElt ((i :: κ).map e)) γ (e i)) ∧
    (∀ β ∈ posCone ((i :: κ).map e), ∀ γ ∈ posCone ((i :: κ).map e),
      coxForm (coxElt ((κ ++ [i]).map e)) (vrefl (e i) β) (vrefl (e i) γ) =
        coxForm (coxElt ((i :: κ).map e)) β γ) ∧
    (∀ β ∈ posCone ((i :: κ).map e),
      coxForm (coxElt ((κ ++ [i]).map e)) (e i) (vrefl (e i) β) =
          -coxForm (coxElt ((i :: κ).map e)) (e i) β ∧
        coxForm (coxElt ((κ ++ [i]).map e)) (vrefl (e i) β) (e i) =
          -coxForm (coxElt ((i :: κ).map e)) β (e i)) ∧
    (∀ γ ∈ posCone ((i :: κ).map e), coxForm (coxElt ((i :: κ).map e)) (e i) γ = 0 →
      coxForm (coxElt ((i :: κ).map e)) γ (e i) = 0 → vrefl (e i) γ = γ) := by
  obtain ⟨x, hx⟩ := h.exists_inner_eq_one
  obtain ⟨hxr, hs⟩ := h.isSimpleList_of_nodup hx hκ
  have hα0 := h.linearIndependent.ne_zero i
  have hrot : ∀ β ∈ span ℝ {v | v ∈ (i :: κ).map e}, ∀ γ ∈ span ℝ {v | v ∈ (i :: κ).map e},
      coxForm (coxElt ((κ ++ [i]).map e)) (vrefl (e i) β) (vrefl (e i) γ) =
        coxForm (coxElt ((i :: κ).map e)) β γ := fun β hβ γ hγ => by
    rw [List.map_append, List.map_cons, List.map_nil]
    exact hs.coxForm_rotate hβ hγ
  have hαP : e i ∈ posCone ((i :: κ).map e) := mem_posCone_of_mem List.mem_cons_self
  have hM : ∀ β ∈ posCone ((i :: κ).map e), β ∈ movedSpace (coxElt ((i :: κ).map e)) :=
    fun β hβ => hs.mem_movedSpace_of_mem_posCone hβ
  refine ⟨fun γ hγ hγP hne => ⟨hs.coxForm_head_nonpos hxr hγ hγP hne,
    hs.vrefl_mem_posCone hxr hγ hγP hne⟩, fun γ hγ => hs.coxForm_head_nonneg hγ,
    fun β hβ γ hγ => hrot _ (posCone_le_span hβ) _ (posCone_le_span hγ), fun β hβ => ?_,
    fun γ hγ h₁ h₂ => ?_⟩
  · have h₃ := hrot _ (neg_mem (posCone_le_span hαP)) _ (posCone_le_span hβ)
    have h₄ := hrot _ (posCone_le_span hβ) _ (neg_mem (posCone_le_span hαP))
    rw [map_neg, vrefl_self hα0, neg_neg] at h₃ h₄
    rw [h₃, h₄, coxForm_neg_left, coxForm_neg_right (hM _ hβ) (hM _ hαP)]
    exact ⟨rfl, rfl⟩
  · refine (vrefl_eq_self_iff hα0).2 ?_
    rw [← coxForm_add_swap (hM _ hαP) (hM _ hγ), h₁, h₂, add_zero]

omit h [Finite G] [FiniteDimensional ℝ V] in
theorem posCone_map_rotate (i : B) (κ : List B) :
    posCone ((κ ++ [i]).map e) = posCone ((i :: κ).map e) := by
  rw [List.map_append, List.map_cons, List.map_nil, posCone_rotate, List.map_cons]

/-- Rotation of the alignment if the first letter is a left descent. -/
theorem IsAligned.rotate_of_isLeftDescent (hκ : (i :: κ).Nodup)
    (hw : IsAligned ρ e (i :: κ) w) (hi : cs.IsLeftDescent w i) :
    IsAligned ρ e (κ ++ [i]) (cs.simple i * w) := by
  obtain ⟨h₁, h₂, h₃, h₄, -⟩ := h.coxForm_cons hκ
  intro γ hγ hγP δ hδ hδP hδγ
  rw [posCone_map_rotate] at hγP hδP
  have hi' := cs.isLeftDescent_iff_not_isLeftDescent_mul.1 hi
  have hinv : ∀ β ∈ roots ρ.range, β ∈ span ℝ≥0 (range e) → (β ∈ inversionSet ρ e w ↔
      β = e i ∨ vrefl (e i) β ∈ inversionSet ρ e (cs.simple i * w)) := fun β hβ hβP => by
    rw [← h.mem_inversionSet_simple_mul_iff hi' hβ hβP, cs.simple_mul_simple_cancel_left]
  have hγi : γ ≠ e i := fun h₅ => hi' (h.mem_inversionSet_simple_iff.1 (h₅ ▸ hγ))
  have hγ₁ := (h₁ γ hγ.1 hγP hγi).2
  have hαr := (h.mem_roots_basis i).2
  have hγ₂ : vrefl (e i) γ ∈ inversionSet ρ e w :=
    (hinv _ (apply_mem_roots hαr hγ.1) (posCone_map_le _ hγ₁)).2
      (Or.inr (by rwa [vrefl_vrefl]))
  have hγ₃ : vrefl (e i) γ ≠ e i := fun h₅ => by
    have h₆ := congrArg (vrefl (e i)) h₅
    rw [vrefl_vrefl, vrefl_self (h.linearIndependent.ne_zero i)] at h₆
    exact ne_zero_of_mem_roots hγ.1 (h.eq_zero_of_neg_mem hγ.2.1
      (by rw [h₆, neg_neg]; exact subset_span (mem_range_self i)))
  by_cases hδi : δ = e i
  · rw [hδi, ← vrefl_vrefl (e i) γ, (h₄ _ hγ₁).1, (h₄ _ hγ₁).2]
    exact ⟨neg_nonpos.2 (h₂ _ hγ₁), neg_nonneg.2 (h₁ _ hγ₂.1 hγ₁ hγ₃).1⟩
  · have hδ₁ := (h₁ δ hδ hδP hδi).2
    rw [← vrefl_vrefl (e i) γ, ← vrefl_vrefl (e i) δ, h₃ _ hγ₁ _ hδ₁, h₃ _ hδ₁ _ hγ₁]
    refine hw _ hγ₂ hγ₁ _ (apply_mem_roots hαr hδ) hδ₁ fun h₅ => hδγ ?_
    rcases (hinv _ (apply_mem_roots hαr hδ) (posCone_map_le _ hδ₁)).1 h₅ with h₆ | h₆
    · have h₇ := congrArg (vrefl (e i)) h₆
      rw [vrefl_vrefl, vrefl_self (h.linearIndependent.ne_zero i)] at h₇
      exact (ne_zero_of_mem_roots hδ (h.eq_zero_of_neg_mem (posCone_map_le _ hδP)
        (by rw [h₇, neg_neg]; exact subset_span (mem_range_self i)))).elim
    · rwa [vrefl_vrefl] at h₆

/-- If the first letter is not a left descent, then it is orthogonal to all aligned inversions. -/
theorem IsAligned.vrefl_eq (hκ : (i :: κ).Nodup) (hw : IsAligned ρ e (i :: κ) w)
    (hi : ¬cs.IsLeftDescent w i) (hγ : γ ∈ inversionSet ρ e w)
    (hγP : γ ∈ posCone ((i :: κ).map e)) : vrefl (e i) γ = γ := by
  obtain ⟨h₁, h₂, -, -, h₅⟩ := h.coxForm_cons hκ
  have hαw := mt h.mem_inversionSet_simple_iff.1 hi
  obtain ⟨h₆, h₇⟩ := hw γ hγ hγP _ (h.mem_roots_basis i)
    (mem_posCone_of_mem List.mem_cons_self) hαw
  exact h₅ γ hγP (le_antisymm (h₁ γ hγ.1 hγP fun h₈ => hαw (h₈ ▸ hγ)).1 h₇)
    (le_antisymm h₆ (h₂ γ hγP))

/-- Rotation of the alignment if the first letter is not a left descent. -/
theorem IsAligned.rotate_of_not_isLeftDescent (hκ : (i :: κ).Nodup)
    (hw : IsAligned ρ e (i :: κ) w) (hi : ¬cs.IsLeftDescent w i) :
    IsAligned ρ e (κ ++ [i]) w := by
  obtain ⟨h₁, h₂, h₃, h₄, -⟩ := h.coxForm_cons hκ
  intro γ hγ hγP δ hδ hδP hδγ
  rw [posCone_map_rotate] at hγP hδP
  have hαr := (h.mem_roots_basis i).2
  have hαw := mt h.mem_inversionSet_simple_iff.1 hi
  have hγ₁ := hw.vrefl_eq h hκ hi hγ hγP
  have hγi : γ ≠ e i := fun h₅ => hαw (h₅ ▸ hγ)
  rw [← hγ₁]
  by_cases hδi : δ = e i
  · rw [hδi, (h₄ _ hγP).1, (h₄ _ hγP).2]
    exact ⟨neg_nonpos.2 (h₂ _ hγP), neg_nonneg.2 (h₁ _ hγ.1 hγP hγi).1⟩
  · have hδ₁ := (h₁ δ hδ hδP hδi).2
    rw [← vrefl_vrefl (e i) δ, h₃ _ hγP _ hδ₁, h₃ _ hδ₁ _ hγP]
    refine hw _ hγ hγP _ (apply_mem_roots hαr hδ) hδ₁ fun h₅ => hδγ ?_
    have h₆ := hw.vrefl_eq h hκ hi h₅ hδ₁
    rw [vrefl_vrefl] at h₆
    exact h₆ ▸ h₅

end Aligned

end IsOrthogonalRep

end TopComb.CoxeterCatalan
