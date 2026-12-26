module

public import TopComb.Polytopes.CellularStrings

/-!
# Monotone paths on a polytope

Let `P` be a polytope and `f` a linear functional that is not constant on any edge of `P`. The minimal
elements of the poset of the cellular strings are the **monotone paths** from the minimal to the
maximal vertex, that is, the strings of edges: `TopComb.Polytopes.isMin_cellularString_iff`. Every
string has a monotone path below it: `TopComb.Polytopes.exists_monotonePath_le`.
-/

@[expose] public section

open Set Convex

namespace TopComb.Polytopes

namespace StringSystem

variable {𝓕 V : Type*} [PartialOrder 𝓕] [PartialOrder V] {S : StringSystem 𝓕 V} {w m : V}
  {l l' : List 𝓕}

/-- A refinement of a string of minimal cells is the string itself. -/
theorem IsString.eq_of_refines_of_isMin (h : S.IsString w m l) (h' : S.IsString w m l')
    (hr : Refines l' l) (hmin : ∀ F ∈ l, IsMin F) : l' = l := by
  induction l generalizing l' w with
  | nil =>
    obtain rfl : w = m := h
    exact h'.eq_nil
  | cons F l ih =>
    cases l' with
    | nil =>
      obtain rfl : w = m := h'
      exact absurd h.eq_nil (List.cons_ne_nil F l)
    | cons G l' =>
      obtain rfl : G = F := (hmin F List.mem_cons_self).eq_of_le (hr.head_le h' h)
      rw [ih h.2 h'.2 (hr.tail h'.2) fun K hK => hmin K (List.mem_cons_of_mem _ hK)]

/-- If every cell `F` has a string from `bot F` to `top F` of cells below `F` with the property `p`,
then every string has a refinement of cells with the property `p`. -/
theorem IsString.exists_refines {p : 𝓕 → Prop}
    (hp : ∀ F, ∃ l, S.IsString (S.bot F) (S.top F) l ∧ ∀ K ∈ l, K ≤ F ∧ p K)
    (h : S.IsString w m l) : ∃ l', S.IsString w m l' ∧ Refines l' l ∧ ∀ F ∈ l', p F := by
  induction l generalizing w with
  | nil => exact ⟨[], h, Refines.refl [], fun F hF => absurd hF List.not_mem_nil⟩
  | cons F l ih =>
    obtain ⟨l₁, h₁, hl₁⟩ := hp F
    obtain ⟨l₂, h₂, hr, hl₂⟩ := ih h.2
    refine ⟨l₁ ++ l₂, (h.1 ▸ h₁).append h₂, fun K hK => ?_, fun K hK => ?_⟩
    · rcases List.mem_append.1 hK with hK | hK
      · exact ⟨F, List.mem_cons_self, (hl₁ K hK).1⟩
      · obtain ⟨G, hG, hKG⟩ := hr K hK
        exact ⟨G, List.mem_cons_of_mem F hG, hKG⟩
    · rcases List.mem_append.1 hK with hK | hK
      · exact (hl₁ K hK).2
      · exact hl₂ K hK

end StringSystem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Set E} {f : E →ₗ[ℝ] ℝ}

theorem affineDim_segment {u v : E} (h : u ≠ v) : affineDim (segment ℝ u v) = 1 := by
  rw [affineDim, ← convexHull_pair, ← direction_affineSpan, affineSpan_convexHull,
    direction_affineSpan, vectorSpan_pair, finrank_span_singleton (vsub_ne_zero.2 h)]

variable [FiniteDimensional ℝ E] (hP : IsPolytope P) (hf : IsGeneric P f)

/-- From every vertex `w` of a cell `G` there is a string of edges of `G` to the maximal vertex. -/
theorem exists_isString_edges (G : Cell P) (w : ValueOrder P f) (hw : w.1 ∈ G.1.1) :
    ∃ l, (faceStringSystem hP hf).IsString w (maxVertex hP hf G) l ∧
      ∀ F ∈ l, F ≤ G ∧ affineDim F.1.1 = 1 := by
  have : Finite (ValueOrder P f) := hP.extremePoints_finite.to_subtype
  induction w using (wellFounded_gt (α := ValueOrder P f)).induction with
  | _ w ih =>
    by_cases hwt : w = maxVertex hP hf G
    · exact ⟨[], hwt, fun F hF => absurd hF List.not_mem_nil⟩
    have hGP := hP.of_isFace G.1.2
    have hlt := lt_maxVertex hP hf G hw fun h => hwt (Subtype.ext h)
    obtain ⟨v, hv, hwv⟩ := exists_adj_lt hGP ((mem_extremePoints_face G.1.2).2 ⟨w.2, hw⟩) f
      (maxVertex_mem hP hf G) hlt
    have hvP := ((mem_extremePoints_face G.1.2).1 hv.1)
    let v' : ValueOrder P f := ⟨v, hvP.1⟩
    obtain ⟨l, hl, hlG⟩ := ih v' (ValueOrder.lt_iff.2 hwv) hvP.2
    let F : Cell P := ⟨⟨segment ℝ w.1 v, G.1.2.trans hP hv.2.2⟩,
      ⟨w.1, left_mem_segment ℝ w.1 v, v, right_mem_segment ℝ w.1 v, hv.2.1.symm⟩⟩
    have hval : ∀ x ∈ segment ℝ w.1 v, f w.1 ≤ f x ∧ f x ≤ f v := by
      rintro x ⟨a, b, ha, hb, hab, rfl⟩
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      obtain rfl : a = 1 - b := by linarith
      constructor <;> nlinarith
    have hmin : w = minVertex hP hf F := Subtype.ext
      (eq_minVertex hP hf (F := F) (left_mem_segment ℝ w.1 v) fun x hx => (hval x hx).1)
    have hmax : v' = maxVertex hP hf F := Subtype.ext
      (eq_maxVertex hP hf (F := F) (right_mem_segment ℝ w.1 v) fun x hx => (hval x hx).2)
    refine ⟨F :: l, ⟨hmin.symm, ?_⟩, fun K hK => ?_⟩
    · change (faceStringSystem hP hf).IsString (maxVertex hP hf F) _ l
      rw [← hmax]
      exact hl
    · rcases List.mem_cons.1 hK with rfl | hK
      · exact ⟨hv.2.2.subset, affineDim_segment hv.2.1.symm⟩
      · exact hlG K hK

omit [FiniteDimensional ℝ E] in
theorem one_le_affineDim_cell [FiniteDimensional ℝ E] (F : Cell P) : 1 ≤ affineDim F.1.1 := by
  by_contra! hcon
  exact F.2.not_subsingleton (affineDim_eq_zero_iff_subsingleton.1 (Nat.lt_one_iff.1 hcon))

include hP in
/-- The minimal cells are the edges. -/
theorem isMin_cell {F : Cell P} (hF : affineDim F.1.1 = 1) : IsMin F := by
  intro G hG
  by_contra hcon
  have h1 : G.1 < F.1 := lt_of_le_of_ne hG fun h => hcon (Subtype.ext h).ge
  have h2 := faceRank_lt hP h1
  rw [faceRank_of_nonempty G.2.nonempty, faceRank_of_nonempty F.2.nonempty, hF] at h2
  have h3 := one_le_affineDim_cell G
  omega

/-- Below every cellular string there is a **monotone path**, that is, a string of edges. -/
theorem exists_monotonePath_le (σ : CellularString hP hf) :
    ∃ τ ≤ σ, ∀ F ∈ τ.1, affineDim F = 1 := by
  obtain ⟨l, hσ⟩ := σ.2.exists_map
  have hn := σ.2.nontrivial_polytope
  have h1 := (isCellularString_iff hP hf hn l).2 (hσ ▸ σ.2)
  obtain ⟨l', h2, hr, hl'⟩ := h1.exists_refines (p := fun F : Cell P => affineDim F.1.1 = 1)
    fun F => exists_isString_edges hP hf F _ (minVertex_mem hP hf F)
  refine ⟨⟨_, (isCellularString_iff hP hf hn l').1 h2⟩, ?_, fun F hF => ?_⟩
  · have h3 := refines_map.2 hr
    rw [hσ] at h3
    exact h3
  · obtain ⟨F', hF', rfl⟩ := List.mem_map.1 hF
    exact hl' F' hF'

/-- **The minimal cellular strings are the monotone paths**, the strings of edges. -/
theorem isMin_cellularString_iff (σ : CellularString hP hf) :
    IsMin σ ↔ ∀ F ∈ σ.1, affineDim F = 1 := by
  constructor
  · intro h
    obtain ⟨τ, hτ, hedge⟩ := exists_monotonePath_le hP hf σ
    rwa [h.eq_of_le hτ] at hedge
  · intro h τ hτ
    obtain ⟨l, hl⟩ := σ.2.exists_map
    obtain ⟨l', hl'⟩ := τ.2.exists_map
    have hn := σ.2.nontrivial_polytope
    have h1 := (isCellularString_iff hP hf hn l).2 (hl ▸ σ.2)
    have h2 := (isCellularString_iff hP hf hn l').2 (hl' ▸ τ.2)
    rw [CellularString.le_def, ← hl, ← hl'] at hτ
    have h3 := h1.eq_of_refines_of_isMin h2 (refines_map.1 hτ) fun F hF =>
      isMin_cell hP (h _ (hl ▸ List.mem_map_of_mem hF))
    refine Eq.le (Subtype.ext ?_)
    rw [← hl, ← hl', h3]

end TopComb.Polytopes
