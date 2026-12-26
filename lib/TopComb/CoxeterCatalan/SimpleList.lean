module

public import TopComb.CoxeterCatalan.CoxeterForm
public import TopComb.CoxeterCatalan.ReflectionLength

/-!
# Simple systems and Coxeter elements of finite reflection groups

Let `W` be a finite reflection group on `V` and let `x` be a vector that is orthogonal to no root.
The positive roots are the roots `v` with `0 < ⟪v, x⟫`. A *simple list* is a list `l` of linearly
independent positive roots such that every positive root in the span of `l` is a combination of `l`
with nonnegative coefficients. The product of the reflections at the vectors of a simple list is a
Coxeter element of the reflection subgroup that belongs to the span of `l`.

* `TopComb.CoxeterCatalan.IsSimpleList`, `TopComb.CoxeterCatalan.coxElt`: simple lists and their
  Coxeter elements. The definition does not depend on the order of the list.
* `TopComb.CoxeterCatalan.IsReflectionGroup.exists_isSimpleList`: there is a simple list that spans
  the space of all roots.
* `TopComb.CoxeterCatalan.IsSimpleList.vrefl_mem_posCone`: the reflection at a simple root permutes
  the other positive roots.
* `TopComb.CoxeterCatalan.IsSimpleList.rotation_induction`: **induction by rotation.** Let `l` be
  the list `α, l'` and `v ≠ 0` a vector in the positive cone of `l`. Replace `l` by the rotated list
  `l', α` and `v` by its image under the reflection at `α`. After finitely many steps the vector
  leaves the cone.

The last statement is the only place where the finiteness of `W` enters the proofs about Coxeter
elements. It replaces the use of the Coxeter plane or of reduced words of the longest element.

## References

* J. E. Humphreys, *Reflection groups and Coxeter groups*, Cambridge University Press, 1990.
* N. Reading, *Clusters, Coxeter-sortable elements and noncrossing partitions*, Trans. Amer. Math.
  Soc. 359 (2007), 5931–5958.
-/

@[expose] public section

open Module Submodule Set
open scoped RealInnerProductSpace NNReal

namespace TopComb.CoxeterCatalan

open AffineArrangement

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-! ### Positive cones -/

/-- The cone of the combinations of the vectors of a list with nonnegative coefficients. -/
def posCone (l : List V) : Submodule ℝ≥0 V := span ℝ≥0 {v | v ∈ l}

/-- The product of the reflections at the vectors of a list. -/
noncomputable def coxElt (l : List V) : V ≃ₗᵢ[ℝ] V := (l.map vrefl).prod

variable {W : Subgroup (V ≃ₗᵢ[ℝ] V)} {l l' : List V} {x α v w y : V} {a : ℝ}

theorem mem_posCone_of_mem (h : v ∈ l) : v ∈ posCone l := subset_span h

theorem smul_mem_posCone (ha : 0 ≤ a) (h : v ∈ posCone l) : a • v ∈ posCone l :=
  smul_mem _ (⟨a, ha⟩ : ℝ≥0) h

theorem posCone_le_span (h : v ∈ posCone l) : v ∈ span ℝ {v | v ∈ l} := by
  induction h using span_induction with
  | mem v hv => exact subset_span hv
  | zero => exact zero_mem _
  | add u v _ _ hu hv => exact add_mem hu hv
  | smul a v _ hv => exact smul_mem _ (a : ℝ) hv

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] in
theorem setOf_mem_cons (α : V) (l : List V) : {v | v ∈ α :: l} = insert α {v | v ∈ l} := by
  ext v
  simp

theorem mem_posCone_cons : v ∈ posCone (α :: l) ↔ ∃ a : ℝ, 0 ≤ a ∧ ∃ y ∈ posCone l,
    v = a • α + y := by
  rw [posCone, setOf_mem_cons, mem_span_insert]
  exact ⟨fun ⟨a, y, hy, h⟩ => ⟨a, a.2, y, hy, h⟩, fun ⟨a, ha, y, hy, h⟩ => ⟨⟨a, ha⟩, y, hy, h⟩⟩

theorem mem_span_cons : v ∈ span ℝ {v | v ∈ α :: l} ↔ ∃ a : ℝ, ∃ y ∈ span ℝ {v | v ∈ l},
    v = a • α + y := by
  rw [setOf_mem_cons, mem_span_insert]

theorem posCone_mono (h : ∀ v ∈ l, v ∈ posCone l') : posCone l ≤ posCone l' := span_le.2 h

theorem posCone_perm (h : l.Perm l') : posCone l = posCone l' := by
  rw [posCone, posCone]
  congr 1
  ext v
  exact h.mem_iff

theorem inner_nonneg_of_mem_posCone (hl : ∀ v ∈ l, 0 < ⟪v, x⟫) (hv : v ∈ posCone l) :
    0 ≤ ⟪v, x⟫ := by
  induction hv using span_induction with
  | mem v hv => exact (hl v hv).le
  | zero => rw [inner_zero_left]
  | add u v _ _ hu hv =>
    rw [inner_add_left]
    exact add_nonneg hu hv
  | smul a v _ hv =>
    change 0 ≤ ⟪(a : ℝ) • v, x⟫
    rw [real_inner_smul_left]
    exact mul_nonneg a.2 hv

theorem eq_zero_of_mem_posCone (hl : ∀ v ∈ l, 0 < ⟪v, x⟫) (hv : v ∈ posCone l)
    (h : ⟪v, x⟫ ≤ 0) : v = 0 := by
  induction l generalizing v with
  | nil =>
    have : {v : V | v ∈ ([] : List V)} = ∅ := by
      ext
      simp
    rw [posCone, this, span_empty] at hv
    exact hv
  | cons α l ih =>
    obtain ⟨a, ha, y, hy, rfl⟩ := mem_posCone_cons.1 hv
    have hl' : ∀ v ∈ l, 0 < ⟪v, x⟫ := fun v hv => hl v (List.mem_cons_of_mem _ hv)
    have h₁ := inner_nonneg_of_mem_posCone hl' hy
    have h₂ := hl α List.mem_cons_self
    rw [inner_add_left, real_inner_smul_left] at h
    have h₃ := mul_nonneg ha h₂.le
    have h₄ : a * ⟪α, x⟫ = 0 := by linarith
    rw [ih hl' hy (by linarith), (mul_eq_zero.1 h₄).resolve_right h₂.ne', zero_smul, zero_add]

theorem inner_pos_of_mem_posCone (hl : ∀ v ∈ l, 0 < ⟪v, x⟫) (hv : v ∈ posCone l) (h0 : v ≠ 0) :
    0 < ⟪v, x⟫ := by
  by_contra! h
  exact h0 (eq_zero_of_mem_posCone hl hv h)

/-! ### Simple lists -/

variable (W x) in
/-- **Simple lists**: lists of linearly independent positive roots `v`, `0 < ⟪v, x⟫`, such that
every positive root in the span is a combination with nonnegative coefficients. -/
structure IsSimpleList (l : List V) : Prop where
  nodup : l.Nodup
  linearIndepOn : LinearIndepOn ℝ id {v | v ∈ l}
  mem_roots : ∀ v ∈ l, v ∈ roots W
  pos : ∀ v ∈ l, 0 < ⟪v, x⟫
  mem_posCone : ∀ v ∈ roots W, 0 < ⟪v, x⟫ → v ∈ span ℝ {v | v ∈ l} → v ∈ posCone l

namespace IsSimpleList

theorem perm (h : IsSimpleList W x l) (hl : l.Perm l') : IsSimpleList W x l' := by
  have e : {v | v ∈ l'} = {v | v ∈ l} := by
    ext v
    exact hl.symm.mem_iff
  refine ⟨hl.nodup_iff.1 h.nodup, e ▸ h.linearIndepOn, fun v hv => h.mem_roots v (hl.mem_iff.2 hv),
    fun v hv => h.pos v (hl.mem_iff.2 hv), ?_⟩
  rw [e, ← posCone_perm hl]
  exact h.mem_posCone

theorem notMem_span (h : IsSimpleList W x (α :: l)) : α ∉ span ℝ {v | v ∈ l} := by
  have h₁ := h.linearIndepOn
  rw [setOf_mem_cons, linearIndepOn_id_insert (List.nodup_cons.1 h.nodup).1] at h₁
  exact h₁.2

/-- The coefficients of the first vector are unique. -/
theorem coeff_eq (h : IsSimpleList W x (α :: l)) {a b : ℝ} {y z : V}
    (hy : y ∈ span ℝ {v | v ∈ l}) (hz : z ∈ span ℝ {v | v ∈ l}) (e : a • α + y = b • α + z) :
    a = b ∧ y = z := by
  have h₁ : (a - b) • α = z - y := by
    rw [sub_smul, sub_eq_sub_iff_add_eq_add, e]
    exact add_comm _ _
  have h₂ : a = b := by
    by_contra hne
    refine h.notMem_span ?_
    rw [← inv_smul_smul₀ (sub_ne_zero.2 hne) α, h₁]
    exact smul_mem _ _ (sub_mem hz hy)
  exact ⟨h₂, by rwa [h₂, add_right_inj] at e⟩

theorem tail (h : IsSimpleList W x (α :: l)) : IsSimpleList W x l := by
  refine ⟨(List.nodup_cons.1 h.nodup).2, ?_, fun v hv => h.mem_roots v (List.mem_cons_of_mem _ hv),
    fun v hv => h.pos v (List.mem_cons_of_mem _ hv), fun v hv hv' hvl => ?_⟩
  · have h₁ := h.linearIndepOn
    rw [setOf_mem_cons] at h₁
    exact h₁.mono (subset_insert _ _)
  · obtain ⟨a, -, y, hy, e⟩ := mem_posCone_cons.1 (h.mem_posCone v hv hv' (by
      rw [setOf_mem_cons]
      exact span_mono (subset_insert _ _) hvl))
    have h₁ := h.coeff_eq (a := 0) (b := a) hvl (posCone_le_span hy) (by
      rw [zero_smul, zero_add]
      exact e)
    exact h₁.2 ▸ hy

theorem linearIndependent_get (h : IsSimpleList W x l) : LinearIndependent ℝ l.get := by
  have h₁ : LinearIndepOn ℝ id (range l.get) := by
    rw [Set.range_list_get]
    exact h.linearIndepOn
  exact (linearIndepOn_id_range_iff (List.nodup_iff_injective_get.1 h.nodup)).1 h₁

theorem ne_zero (h : IsSimpleList W x l) (hv : v ∈ l) : v ≠ 0 :=
  ne_zero_of_mem_roots (h.mem_roots v hv)

theorem coxElt_mem (h : IsSimpleList W x l) : coxElt l ∈ W :=
  W.list_prod_mem fun _ hg => by
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hg
    exact (h.mem_roots v hv).2

/-- If a combination of `α` and of the other simple roots is in the positive cone, then its
coefficients are nonnegative. -/
theorem of_mem_posCone (h : IsSimpleList W x (α :: l)) (hy : y ∈ span ℝ {v | v ∈ l})
    (hv : a • α + y ∈ posCone (α :: l)) : 0 ≤ a ∧ y ∈ posCone l := by
  obtain ⟨b, hb, z, hz, e⟩ := mem_posCone_cons.1 hv
  obtain ⟨rfl, rfl⟩ := h.coeff_eq hy (posCone_le_span hz) e
  exact ⟨hb, hz⟩

/-- **The reflection at a simple root `α` permutes the positive roots different from `α`.** -/
theorem vrefl_mem_posCone (h : IsSimpleList W x (α :: l)) (hx : ∀ v ∈ roots W, ⟪v, x⟫ ≠ 0)
    (hv : v ∈ roots W) (hvl : v ∈ posCone (α :: l)) (hne : v ≠ α) :
    vrefl α v ∈ posCone (α :: l) := by
  have hα := h.mem_roots α List.mem_cons_self
  obtain ⟨a, ha, y, hy, rfl⟩ := mem_posCone_cons.1 hvl
  have h₁ : vrefl α (a • α + y) = (a - 2 * ⟪α, a • α + y⟫) • α + y := by
    rw [vrefl_apply_of_mem_roots hα, sub_smul]
    abel
  have h₂ : vrefl α (a • α + y) ∈ roots W := apply_mem_roots hα.2 hv
  have h₃ : vrefl α (a • α + y) ∈ span ℝ {v | v ∈ α :: l} := by
    rw [h₁]
    exact mem_span_cons.2 ⟨_, y, posCone_le_span hy, rfl⟩
  rcases lt_or_gt_of_ne (hx _ h₂) with h₄ | h₄
  · exfalso
    have h₅ := h.mem_posCone _ (neg_mem_roots h₂) (by rw [inner_neg_left]; linarith) (neg_mem h₃)
    rw [h₁, neg_add, ← neg_smul] at h₅
    have h₆ := (h.of_mem_posCone (neg_mem (posCone_le_span hy)) h₅).2
    have hl' : ∀ v ∈ l, 0 < ⟪v, x⟫ := fun v hv => h.pos v (List.mem_cons_of_mem _ hv)
    have h₇ := inner_nonneg_of_mem_posCone hl' h₆
    rw [inner_neg_left] at h₇
    have h₈ : y = 0 := eq_zero_of_mem_posCone hl' hy (by linarith)
    subst h₈
    rw [add_zero] at hv hne
    rcases eq_or_eq_neg_of_smul hv.1 hα.1 rfl with h₉ | h₉
    · exact hne h₉
    · have := inner_nonneg_of_mem_posCone h.pos hvl
      rw [add_zero, h₉, inner_neg_left] at this
      linarith [h.pos α List.mem_cons_self]
  · exact h.mem_posCone _ h₂ h₄ h₃

section FiniteDimensional

variable [FiniteDimensional ℝ V]

/-- The moved space of the Coxeter element of a simple list is the span of the list. -/
theorem movedSpace_coxElt (h : IsSimpleList W x l) :
    movedSpace (coxElt l) = span ℝ {v | v ∈ l} := movedSpace_prod_vrefl h.linearIndependent_get

theorem mem_movedSpace_of_mem_posCone (h : IsSimpleList W x l) (hv : v ∈ posCone l) :
    v ∈ movedSpace (coxElt l) := h.movedSpace_coxElt ▸ posCone_le_span hv

omit [FiniteDimensional ℝ V] in
theorem _root_.TopComb.CoxeterCatalan.coxElt_cons (α : V) (l : List V) :
    coxElt (α :: l) = vrefl α * coxElt l := by
  rw [coxElt, List.map_cons, List.prod_cons, coxElt]

omit [FiniteDimensional ℝ V] in
/-- Rotation of the list is conjugation by the reflection at the first vector. -/
theorem _root_.TopComb.CoxeterCatalan.coxElt_append_singleton (α : V) (l : List V) :
    coxElt (l ++ [α]) = vrefl α * coxElt (α :: l) * (vrefl α)⁻¹ := by
  rw [coxElt_cons, vrefl_mul_cancel_left, vrefl_inv, coxElt, List.map_append, List.prod_append]
  simp [coxElt]

omit [FiniteDimensional ℝ V] in
theorem rotate (h : IsSimpleList W x (α :: l)) : IsSimpleList W x (l ++ [α]) :=
  h.perm (List.perm_append_singleton α l).symm

omit [FiniteDimensional ℝ V] in
theorem _root_.TopComb.CoxeterCatalan.posCone_rotate (α : V) (l : List V) :
    posCone (l ++ [α]) = posCone (α :: l) := posCone_perm (List.perm_append_singleton α l)

theorem tail_absLE (h : IsSimpleList W x (α :: l)) : AbsLE (coxElt l) (coxElt (α :: l)) := by
  have hα : AbsLE (vrefl α) (coxElt (α :: l)) :=
    (absLE_vrefl_iff (h.ne_zero List.mem_cons_self)).2
      (h.mem_movedSpace_of_mem_posCone (mem_posCone_of_mem List.mem_cons_self))
  have := hα.inv_mul
  rwa [vrefl_inv, coxElt_cons, vrefl_mul_cancel_left] at this

/-- The form of the Coxeter element of `α, l` vanishes on pairs `y, α` with `y` in the span of `l`.
-/
theorem coxForm_tail (h : IsSimpleList W x (α :: l)) (hy : y ∈ span ℝ {v | v ∈ l}) :
    coxForm (coxElt (α :: l)) y α = 0 := by
  have h₁ : y ∈ movedSpace (coxElt l) := h.tail.movedSpace_coxElt ▸ hy
  rw [← mem_movedSpace_vrefl_mul_iff (h.ne_zero List.mem_cons_self)
    (h.mem_movedSpace_of_mem_posCone (mem_posCone_of_mem List.mem_cons_self))
    (h.tail_absLE.movedSpace_le h₁), coxElt_cons, vrefl_mul_cancel_left]
  exact h₁

/-- The number `2 E v α` is the coefficient of the first simple root `α` in `v`. -/
theorem coxForm_head (h : IsSimpleList W x (α :: l)) (a : ℝ) (hy : y ∈ span ℝ {v | v ∈ l}) :
    coxForm (coxElt (α :: l)) (a • α + y) α = a / 2 := by
  have hα := h.mem_movedSpace_of_mem_posCone (mem_posCone_of_mem List.mem_cons_self)
  rw [coxForm_add_left, coxForm_smul_left, h.coxForm_tail hy, coxForm_self hα,
    inner_self_of_mem_roots (h.mem_roots α List.mem_cons_self), add_zero, mul_one_div]

/-- The reflection at the first simple root `α`: it replaces the coefficient of `α` by
`-2 E α v`. -/
theorem vrefl_head (h : IsSimpleList W x (α :: l)) (a : ℝ) (hy : y ∈ span ℝ {v | v ∈ l}) :
    vrefl α (a • α + y) = (-2 * coxForm (coxElt (α :: l)) α (a • α + y)) • α + y := by
  have hα := h.mem_movedSpace_of_mem_posCone (mem_posCone_of_mem List.mem_cons_self)
  have hv : a • α + y ∈ movedSpace (coxElt (α :: l)) := by
    rw [h.movedSpace_coxElt]
    exact mem_span_cons.2 ⟨a, y, hy, rfl⟩
  have h₁ := coxForm_add_swap hα hv
  rw [h.coxForm_head a hy] at h₁
  rw [vrefl_apply_of_mem_roots (h.mem_roots α List.mem_cons_self), ← h₁]
  match_scalars <;> ring

/-- A vector `v` of the positive cone with `E α v ≤ 0` stays in the cone under the reflection at the
first simple root `α`. -/
theorem vrefl_mem_of_coxForm_nonpos (h : IsSimpleList W x (α :: l)) (hv : v ∈ posCone (α :: l))
    (h₁ : coxForm (coxElt (α :: l)) α v ≤ 0) : vrefl α v ∈ posCone (α :: l) := by
  obtain ⟨a, -, y, hy, rfl⟩ := mem_posCone_cons.1 hv
  rw [h.vrefl_head a (posCone_le_span hy)]
  exact mem_posCone_cons.2 ⟨_, by linarith, y, hy, rfl⟩

/-- **The signs of the form**: if `α` is the first simple root, then `E α v ≤ 0` for all other
positive roots `v`. -/
theorem coxForm_head_nonpos (h : IsSimpleList W x (α :: l)) (hx : ∀ v ∈ roots W, ⟪v, x⟫ ≠ 0)
    (hv : v ∈ roots W) (hvl : v ∈ posCone (α :: l)) (hne : v ≠ α) :
    coxForm (coxElt (α :: l)) α v ≤ 0 := by
  have h₁ := h.vrefl_mem_posCone hx hv hvl hne
  obtain ⟨a, -, y, hy, rfl⟩ := mem_posCone_cons.1 hvl
  rw [h.vrefl_head a (posCone_le_span hy)] at h₁
  linarith [(h.of_mem_posCone (posCone_le_span hy) h₁).1]

theorem coxForm_head_nonneg (h : IsSimpleList W x (α :: l)) (hvl : v ∈ posCone (α :: l)) :
    0 ≤ coxForm (coxElt (α :: l)) v α := by
  obtain ⟨a, ha, y, hy, rfl⟩ := mem_posCone_cons.1 hvl
  rw [h.coxForm_head a (posCone_le_span hy)]
  linarith

/-- The form after a rotation of the list. -/
theorem coxForm_rotate (h : IsSimpleList W x (α :: l)) (hv : v ∈ span ℝ {v | v ∈ α :: l})
    (hw : w ∈ span ℝ {v | v ∈ α :: l}) :
    coxForm (coxElt (l ++ [α])) (vrefl α v) (vrefl α w) = coxForm (coxElt (α :: l)) v w := by
  rw [coxElt_append_singleton]
  exact coxForm_conj (h.movedSpace_coxElt ▸ hv) (h.movedSpace_coxElt ▸ hw)

/-- The Coxeter element of a simple list fixes no vector of the span except zero. -/
theorem eq_zero_of_coxElt_apply (h : IsSimpleList W x l) (hv : v ∈ span ℝ {v | v ∈ l})
    (h₁ : coxElt l v = v) : v = 0 :=
  inner_self_eq_zero.1 (inner_eq_zero_of_mem (h.movedSpace_coxElt ▸ hv) h₁)

/-- The positive cone contains no complete orbit of the inverse of the Coxeter element, except zero.
-/
theorem exists_notMem_posCone [Finite W] (h : IsSimpleList W x l) (h0 : v ≠ 0) :
    ∃ n : ℕ, ((coxElt l)⁻¹ ^ n) v ∉ posCone l := by
  by_contra! hv
  set g := (coxElt l)⁻¹ with hg
  have hgW : g ∈ W := W.inv_mem h.coxElt_mem
  obtain ⟨m, hm, hm'⟩ : ∃ m, 0 < m ∧ g ^ m = 1 := by
    obtain ⟨m, hm, h₁⟩ := (isOfFinOrder_of_finite (⟨g, hgW⟩ : W)).exists_pow_eq_one
    exact ⟨m, hm, congrArg Subtype.val h₁⟩
  set s := ∑ n ∈ Finset.range m, (g ^ n) v
  have h₁ : g s = s := by
    have h₂ : g s = ∑ n ∈ Finset.range m, (g ^ (n + 1)) v := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun n _ => by rw [pow_succ', mul_apply]
    have h₃ := Finset.sum_range_succ (fun n => (g ^ n) v) m
    rw [Finset.sum_range_succ', hm', pow_zero, add_left_inj] at h₃
    rw [h₂, h₃]
  have h₂ : s = 0 := by
    refine h.eq_zero_of_coxElt_apply (sum_mem fun n _ => posCone_le_span (hv n)) ?_
    nth_rw 1 [← h₁]
    exact apply_inv_apply _ _
  have h₃ : 0 < ⟪s, x⟫ := by
    rw [sum_inner]
    refine Finset.sum_pos (fun n _ => inner_pos_of_mem_posCone h.pos (hv n) fun h₄ => h0 ?_)
      ⟨0, Finset.mem_range.2 hm⟩
    exact (map_eq_zero_iff _ (g ^ n).injective).1 h₄
  rw [h₂, inner_zero_left] at h₃
  exact lt_irrefl _ h₃

/-- **Induction by rotation.** Let `l` be a simple list and `v ≠ 0` a vector of its positive cone. A
statement `P l v` is true if, for lists `α, l`,

* it is true for `v` with `0 < E α v`;
* it is true for `v` with `E α v ≤ 0` if it is true for the list `l, α` and the image of `v` under
  the reflection at `α`. -/
theorem rotation_induction [Finite W] {P : List V → V → Prop}
    (h₁ : ∀ α l v, IsSimpleList W x (α :: l) → v ∈ posCone (α :: l) → v ≠ 0 →
      0 < coxForm (coxElt (α :: l)) α v → P (α :: l) v)
    (h₂ : ∀ α l v, IsSimpleList W x (α :: l) → v ∈ posCone (α :: l) → v ≠ 0 →
      coxForm (coxElt (α :: l)) α v ≤ 0 → vrefl α v ∈ posCone (l ++ [α]) →
      P (l ++ [α]) (vrefl α v) → P (α :: l) v)
    (h : IsSimpleList W x l) (hv : v ∈ posCone l) (h0 : v ≠ 0) : P l v := by
  by_contra hP
  -- one complete rotation of the list
  have key : ∀ l₁ l₂ : List V, ∀ v ∈ posCone (l₁ ++ l₂), v ≠ 0 → IsSimpleList W x (l₁ ++ l₂) →
      ¬ P (l₁ ++ l₂) v → (coxElt l₁)⁻¹ v ∈ posCone (l₂ ++ l₁) ∧
        ¬ P (l₂ ++ l₁) ((coxElt l₁)⁻¹ v) := by
    intro l₁
    induction l₁ with
    | nil =>
      intro l₂ v hv _ _ hP
      rw [List.append_nil, coxElt, List.map_nil, List.prod_nil, inv_one, one_apply]
      exact ⟨hv, hP⟩
    | cons α l₁ ih =>
      intro l₂ v hv h0 h hP
      rw [List.cons_append] at hv h hP
      have h₃ : coxForm (coxElt (α :: (l₁ ++ l₂))) α v ≤ 0 := by
        by_contra! h₃
        exact hP (h₁ _ _ _ h hv h0 h₃)
      have h₄ := h.vrefl_mem_of_coxForm_nonpos hv h₃
      rw [← posCone_rotate] at h₄
      have h₅ : ¬ P (l₁ ++ l₂ ++ [α]) (vrefl α v) := fun h₅ => hP (h₂ _ _ _ h hv h0 h₃ h₄ h₅)
      have h₆ := h.rotate
      rw [List.append_assoc] at h₄ h₅ h₆
      have h₇ := ih (l₂ ++ [α]) (vrefl α v) h₄
        (fun h₇ => h0 ((map_eq_zero_iff _ (vrefl α).injective).1 h₇)) h₆ h₅
      rw [List.append_assoc, List.singleton_append] at h₇
      rwa [coxElt_cons, mul_inv_rev, vrefl_inv, mul_apply]
  have key' : ∀ n : ℕ, ((coxElt l)⁻¹ ^ n) v ∈ posCone l ∧ ¬ P l (((coxElt l)⁻¹ ^ n) v) := by
    intro n
    induction n with
    | zero => exact ⟨hv, hP⟩
    | succ n ih =>
      have h₃ := key l [] (((coxElt l)⁻¹ ^ n) v) (by rw [List.append_nil]; exact ih.1)
        (fun h₇ => h0 ((map_eq_zero_iff _ ((coxElt l)⁻¹ ^ n).injective).1 h₇))
        (by rwa [List.append_nil]) (by rw [List.append_nil]; exact ih.2)
      rwa [List.nil_append, ← mul_apply, ← pow_succ'] at h₃
  obtain ⟨n, hn⟩ := h.exists_notMem_posCone h0
  exact hn (key' n).1

end FiniteDimensional

end IsSimpleList

/-! ### Existence -/

/-- **Simple systems.** The positive roots of a finite group of isometries, with respect to a vector
`x` that is orthogonal to no root, have a simple system. -/
theorem exists_isSimpleList [Finite W] (hx : ∀ v ∈ roots W, ⟪v, x⟫ ≠ 0) :
    ∃ l, IsSimpleList W x l ∧ span ℝ {v | v ∈ l} = span ℝ (roots W) := by
  classical
  have hfin : Finite {v // v ∈ roots W ∧ 0 < ⟪v, x⟫} :=
    ((finite_roots (W := W)).inter_of_left {v | 0 < ⟪v, x⟫}).to_subtype
  have := Fintype.ofFinite {v // v ∈ roots W ∧ 0 < ⟪v, x⟫}
  let b : {v // v ∈ roots W ∧ 0 < ⟪v, x⟫} → V := Subtype.val
  have hb : ∀ i, 0 < ⟪b i, x⟫ := fun i => i.2.2
  obtain ⟨J, hJ, hgen⟩ := exists_simple_system hb fun i j => by
    have h₁ : vrefl (b i) (b j) ∈ roots W := apply_mem_roots i.2.1.2 j.2.1
    rw [← vrefl_apply]
    rcases lt_or_gt_of_ne (hx _ h₁) with h₂ | h₂
    · exact ⟨⟨_, neg_mem_roots h₁, by rw [inner_neg_left]; linarith⟩, -1, by simp [b]⟩
    · exact ⟨⟨_, h₁, h₂⟩, 1, by simp [b]⟩
  have hmem : ∀ v, v ∈ J.toList.map b ↔ ∃ i ∈ J, b i = v := fun v => by simp
  have hset : {v | v ∈ J.toList.map b} = b '' J := by
    ext v
    exact hmem v
  have hcone : ∀ i, b i ∈ posCone (J.toList.map b) := fun i => by
    obtain ⟨a, ha, haJ, h₁⟩ := hgen i
    rw [h₁]
    refine sum_mem fun j _ => ?_
    by_cases hj : j ∈ J
    · exact smul_mem_posCone (ha j) (mem_posCone_of_mem ((hmem _).2 ⟨j, hj, rfl⟩))
    · rw [haJ j hj, zero_smul]
      exact zero_mem _
  have hspan : ∀ v ∈ roots W, v ∈ span ℝ {v | v ∈ J.toList.map b} := fun v hv => by
    rcases lt_or_gt_of_ne (hx v hv) with h₂ | h₂
    · rw [← neg_neg v]
      exact neg_mem (posCone_le_span
        (hcone ⟨-v, neg_mem_roots hv, by rw [inner_neg_left]; linarith⟩))
    · exact posCone_le_span (hcone ⟨v, hv, h₂⟩)
  refine ⟨J.toList.map b, ⟨J.nodup_toList.map Subtype.val_injective, ?_, ?_, ?_,
    fun v hv hv' _ => hcone ⟨v, hv, hv'⟩⟩, le_antisymm (span_mono ?_) (span_le.2 hspan)⟩
  · rw [hset]
    refine LinearIndepOn.id_image (linearIndepOn_finset_iff.2 fun g hg => ?_)
    exact eq_zero_of_sum_smul_eq_zero_of_inner_nonpos (fun i _ => hb i) hJ hg
  all_goals
    intro v hv
    obtain ⟨i, -, rfl⟩ := (hmem v).1 hv
  · exact i.2.1
  · exact i.2.2
  · exact i.2.1

end TopComb.CoxeterCatalan
