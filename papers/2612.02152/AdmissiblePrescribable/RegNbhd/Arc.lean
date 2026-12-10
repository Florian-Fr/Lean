module

public import AdmissiblePrescribable.RegNbhd.Straighten

@[expose] public section

/-!
# Straightening polygonal arcs (C3(b))

A polygonal arc is a list of points `[c, z, v, …]`, its free end first (`arcSet`); it is simple
(`SimpleArc`) when consecutive points differ and each segment meets the rest of the arc only in
their common point. In an open set `U ⊆ ℝ^(n+2)`, a supported PL move carries a simple polygonal
arc onto a straight segment (`exists_straighten`): pull the free end back close to the last vertex
and pivot the short last segment into the continuation of the previous one; the arc loses a
vertex.
-/

noncomputable section

open Set Filter Topology Metric

namespace AdmissiblePrescribable.RegNbhd

variable {n : ℕ}

local notation "E" => Fin (n + 2) → ℝ

/-- The polygonal arc through a list of points. -/
def arcSet : List E → Set E
  | [] => ∅
  | [p] => {p}
  | c :: z :: rest => segment ℝ c z ∪ arcSet (z :: rest)

/-- A simple polygonal arc. -/
def SimpleArc : List E → Prop
  | [] => False
  | [_] => True
  | c :: z :: rest => c ≠ z ∧ SimpleArc (z :: rest) ∧
      ∀ x ∈ segment ℝ c z, x ∈ arcSet (z :: rest) → x = z

theorem arcSet_cons_cons (c z : E) (rest : List E) :
    arcSet (c :: z :: rest) = segment ℝ c z ∪ arcSet (z :: rest) := rfl

theorem mem_arcSet_head (z : E) (rest : List E) : z ∈ arcSet (z :: rest) := by
  cases rest with
  | nil => exact mem_singleton z
  | cons v rest => exact Or.inl (left_mem_segment ℝ z v)

theorem isCompact_arcSet : ∀ l : List E, IsCompact (arcSet l)
  | [] => isCompact_empty
  | [_] => isCompact_singleton
  | c :: z :: rest => (isCompact_segment' c z).union (isCompact_arcSet (z :: rest))

/-- **Straightening a simple polygonal arc** by a supported PL move. -/
theorem exists_straighten {U : Set E} (hU : IsOpen U) :
    ∀ (k : ℕ) (l : List E), l.length = k + 2 → SimpleArc l → arcSet l ⊆ U →
      ∃ Θ Θ', IsSuppMove U Θ Θ' ∧ ∃ p q : E, p ≠ q ∧ Θ '' arcSet l = segment ℝ p q := by
  intro k
  induction k with
  | zero =>
    intro l hl hs _
    match l, hl, hs with
    | [c, z], _, hs =>
      refine ⟨id, id, isSuppMove_id U, c, z, hs.1, ?_⟩
      rw [image_id, arcSet_cons_cons]
      exact union_eq_left.2 (singleton_subset_iff.2 (right_mem_segment ℝ c z))
  | succ k ih =>
    intro l hl hs hU'
    match l, hl, hs, hU' with
    | c :: z :: v :: rest, hl, hs, hU' =>
      obtain ⟨hcz, ⟨hzv, hsv, hdv⟩, hdc⟩ := hs
      set A' := arcSet (v :: rest)
      set A'' := arcSet (z :: v :: rest)
      have hA'' : A'' = segment ℝ z v ∪ A' := rfl
      have hzA : z ∉ A' := fun h => hzv (hdv z (left_mem_segment ℝ z v) h)
      have hsubU : segment ℝ z c ⊆ U := fun x hx =>
        hU' (Or.inl (segment_symm ℝ z c ▸ hx))
      have hzU : z ∈ U := hU' (Or.inl (right_mem_segment ℝ c z))
      obtain ⟨δ₀, hδ₀, hpiv⟩ := pivot hU (isCompact_arcSet (v :: rest)) hzA hzU hzv.symm
      -- pull the free end back to a point `c'` close to `z`
      set s := min (1 / 2) (δ₀ / (2 * (‖c - z‖ + 1)))
      have hs0 : 0 < s := lt_min (by norm_num) (by positivity)
      have hs1 : s < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
      set c' := AffineMap.lineMap z c s
      have hc' : c' ∈ openSegment ℝ z c := by
        rw [openSegment_eq_image_lineMap]
        exact ⟨s, ⟨hs0, hs1⟩, rfl⟩
      have hc'z : ‖c' - z‖ < δ₀ := by
        have : c' - z = s • (c - z) := by
          simp only [c', AffineMap.lineMap_apply_module']
          abel
        rw [this, norm_smul, Real.norm_eq_abs, abs_of_pos hs0]
        calc s * ‖c - z‖ ≤ δ₀ / (2 * (‖c - z‖ + 1)) * ‖c - z‖ :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)
          _ < δ₀ := by
            rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
            nlinarith [norm_nonneg (c - z)]
      have hdisj : ∀ x ∈ A'', x ∈ segment ℝ z c → x = z := fun x hx hxs =>
        hdc x (segment_symm ℝ z c ▸ hxs) hx
      obtain ⟨Θ₁, Θ₁', hΘ₁, himg₁⟩ := pullBack hU (isCompact_arcSet (z :: v :: rest))
        hcz.symm hc' hdisj hsubU
      have hc'seg : segment ℝ z c' ⊆ segment ℝ z c :=
        (convex_segment z c).segment_subset (left_mem_segment ℝ z c)
          (openSegment_subset_segment ℝ z c hc')
      have hc'z0 : c' ≠ z := by
        intro h
        rw [openSegment_eq_image_lineMap] at hc'
        have : s • (c - z) = 0 := by
          have h' : c' - z = 0 := sub_eq_zero.2 h
          rw [← h']
          simp only [c', AffineMap.lineMap_apply_module']
          abel
        rcases smul_eq_zero.1 this with h1 | h1
        · exact hs0.ne' h1
        · exact hcz (sub_eq_zero.1 h1)
      have himgl : arcSet (c :: z :: v :: rest) = A'' ∪ segment ℝ z c := by
        rw [arcSet_cons_cons, union_comm, segment_symm]
      have hA''eq : A'' ∪ segment ℝ z c' = A' ∪ segment ℝ v z ∪ segment ℝ z c' := by
        rw [hA'', segment_symm ℝ z v, union_comm (segment ℝ v z) A']
      by_cases hind : LinearIndependent ℝ ![c' - z, z - v]
      · -- pivot at `z`
        obtain ⟨r, hr, Θ₂, Θ₂', hΘ₂, htail, himg₂⟩ := hpiv c' hc'z hind
        set z' := z + r • (z - v)
        set l' := z' :: v :: rest
        have hz'v : z' ≠ v := by
          intro h
          have : (1 + r) • (z - v) = 0 := by
            have h' : z' - v = 0 := sub_eq_zero.2 h
            rw [← h']
            simp only [z']
            module
          rcases smul_eq_zero.1 this with h1 | h1
          · linarith
          · exact hzv (sub_eq_zero.1 h1)
        have hzseg : z ∈ segment ℝ v z' := by
          rw [segment_eq_image_lineMap]
          refine ⟨1 / (1 + r), ⟨by positivity, (div_le_one (by positivity)).2 (by linarith)⟩, ?_⟩
          have h1r : (1 + r) ≠ 0 := by positivity
          have : z' - v = (1 + r) • (z - v) := by
            simp only [z']
            module
          rw [AffineMap.lineMap_apply_module', this, smul_smul, one_div, inv_mul_cancel₀ h1r,
            one_smul]
          abel
        have hsl' : SimpleArc l' := by
          refine ⟨hz'v, hsv, fun x hx hxA => ?_⟩
          rw [segment_symm, ← segment_union_of_mem hzseg] at hx
          rcases hx with hx | hx
          · exact hdv x (segment_symm ℝ v z ▸ hx) hxA
          · exact absurd hxA (htail x hx)
        have harc : arcSet l' = Θ₂ '' (Θ₁ '' arcSet (c :: z :: v :: rest)) := by
          rw [himgl, himg₁, hA''eq, himg₂]
          show segment ℝ z' v ∪ A' = A' ∪ segment ℝ v z'
          rw [union_comm, segment_symm]
        have hl'U : arcSet l' ⊆ U := by
          rw [harc]
          rintro _ ⟨y, ⟨x, hx, rfl⟩, rfl⟩
          exact hΘ₂.mapsTo (hΘ₁.mapsTo (hU' hx))
        obtain ⟨Θ₃, Θ₃', hΘ₃, p, q, hpq, himg₃⟩ := ih l' (by simp [l'] at hl ⊢; omega) hsl' hl'U
        refine ⟨Θ₃ ∘ Θ₂ ∘ Θ₁, Θ₁' ∘ Θ₂' ∘ Θ₃', (hΘ₁.comp hΘ₂).comp hΘ₃, p, q,
          hpq, ?_⟩
        rw [image_comp, image_comp, ← harc, himg₃]
      · -- the short last segment already continues `[v, z]`
        obtain ⟨μ, hμ⟩ : ∃ μ : ℝ, c' - z = μ • (z - v) := by
          rw [LinearIndependent.pair_iff] at hind
          push Not at hind
          obtain ⟨a, b, hab, hne⟩ := hind
          by_cases ha : a = 0
          · subst ha
            have hb : b ≠ 0 := hne rfl
            simp only [zero_smul, zero_add] at hab
            rcases smul_eq_zero.1 hab with h | h
            · exact absurd h hb
            · exact absurd (sub_eq_zero.1 h) hzv
          · refine ⟨-b / a, ?_⟩
            have : a • (c' - z) = -b • (z - v) := by
              rw [neg_smul, ← sub_eq_zero, sub_neg_eq_add]
              exact hab
            rw [div_eq_inv_mul, mul_smul, ← this, smul_smul, inv_mul_cancel₀ ha, one_smul]
        have hμpos : 0 < μ := by
          by_contra hle
          rw [not_lt] at hle
          rcases hle.lt_or_eq with hlt | heq
          · -- `c'` or `v` would lie on both segments at `z`
            rcases le_or_gt (-μ) 1 with h1 | h1
            · apply hc'z0
              refine hdc c' (segment_symm ℝ z c ▸ hc'seg (left_mem_segment ℝ c' z |> fun _ =>
                right_mem_segment ℝ z c')) (Or.inl ?_)
              rw [segment_eq_image_lineMap]
              refine ⟨-μ, ⟨by linarith, h1⟩, ?_⟩
              rw [AffineMap.lineMap_apply_module',
                show c' = z + μ • (z - v) by rw [← hμ]; abel]
              module
            · apply hzv.symm
              refine hdc v (segment_symm ℝ z c ▸ hc'seg ?_) ?_
              · rw [segment_eq_image_lineMap]
                refine ⟨1 / (-μ), ⟨by positivity, (div_le_one (by linarith)).2 h1.le⟩, ?_⟩
                rw [AffineMap.lineMap_apply_module', hμ, smul_smul]
                have : 1 / -μ * μ = -1 := by
                  rw [div_mul_eq_mul_div, one_mul, div_neg, div_self hlt.ne]
                rw [this]
                module
              · exact Or.inl (right_mem_segment ℝ z v)
          · rw [heq, zero_smul, sub_eq_zero] at hμ
            exact hc'z0 hμ
        set l' := c' :: v :: rest
        have hzseg : z ∈ segment ℝ v c' := by
          rw [segment_eq_image_lineMap]
          refine ⟨1 / (1 + μ), ⟨by positivity, (div_le_one (by positivity)).2 (by linarith)⟩, ?_⟩
          have h1μ : (1 + μ) ≠ 0 := by positivity
          have : c' - v = (1 + μ) • (z - v) := by
            rw [show c' - v = (c' - z) + (z - v) by abel, hμ]
            module
          rw [AffineMap.lineMap_apply_module', this, smul_smul, one_div, inv_mul_cancel₀ h1μ,
            one_smul]
          abel
        have hc'v : c' ≠ v := by
          intro h
          rw [h] at hzseg
          rw [segment_same] at hzseg
          exact hzv hzseg
        have hsl' : SimpleArc l' := by
          refine ⟨hc'v, hsv, fun x hx hxA => ?_⟩
          rw [segment_symm, ← segment_union_of_mem hzseg] at hx
          rcases hx with hx | hx
          · exact hdv x (segment_symm ℝ v z ▸ hx) hxA
          · have := hdc x (segment_symm ℝ z c ▸ hc'seg hx) (Or.inr hxA)
            exact absurd (this ▸ hxA) hzA
        have harc : arcSet l' = Θ₁ '' arcSet (c :: z :: v :: rest) := by
          rw [himgl, himg₁]
          show segment ℝ c' v ∪ A' = A'' ∪ segment ℝ z c'
          rw [hA'']
          rw [segment_symm ℝ c' v, ← segment_union_of_mem hzseg, segment_symm ℝ v z,
            segment_symm ℝ z c']
          ext x
          simp only [mem_union]
          tauto
        have hl'U : arcSet l' ⊆ U := by
          rw [harc]
          rintro _ ⟨x, hx, rfl⟩
          exact hΘ₁.mapsTo (hU' hx)
        obtain ⟨Θ₃, Θ₃', hΘ₃, p, q, hpq, himg₃⟩ := ih l' (by simp [l'] at hl ⊢; omega) hsl' hl'U
        refine ⟨Θ₃ ∘ Θ₁, Θ₁' ∘ Θ₃', hΘ₁.comp hΘ₃, p, q, hpq, ?_⟩
        rw [image_comp, ← harc, himg₃]

end AdmissiblePrescribable.RegNbhd
