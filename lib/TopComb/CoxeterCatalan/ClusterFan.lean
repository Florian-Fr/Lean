module

public import TopComb.CoxeterCatalan.SimpleList

/-!
# The cluster fan of a Coxeter element

Let `l` be a simple list of a finite reflection group, `c` its Coxeter element and `E` the bilinear
form of `c`. Two positive roots `v, w` are compatible if `E v w ≥ 0` and `E w v ≥ 0`. A *cluster
list* is a list of positive roots in the positive cone of `l` with `E w v = 0` and `E v w ≥ 0`
whenever `v` is before `w`. For Weyl groups these are the sets of pairwise compatible positive roots
in the sense of S. Fomin and A. Zelevinsky, and of N. Reading for arbitrary `c`.

* `TopComb.CoxeterCatalan.IsClusterList.absLE`: the product of the reflections of a cluster list is
  below `c`, and its moved space is the span of the list.
* `TopComb.CoxeterCatalan.IsSimpleList.exists_isClusterList`: **every vector of the positive cone is
  a combination, with positive coefficients, of the roots of a cluster list.**
* `TopComb.CoxeterCatalan.IsSimpleList.isClusterList_unique`: **this cluster list is unique** up to
  the order. So the cones of the cluster lists are a simplicial fan with the positive cone as
  support.

Both proofs are inductions by rotation.

## References

* S. Fomin and A. Zelevinsky, *Y-systems and generalized associahedra*, Ann. of Math. 158 (2003),
  977–1018.
* T. Brady and C. Watt, *Non-crossing partition lattices in finite real reflection groups*, Trans.
  Amer. Math. Soc. 360 (2008), 1983–2005.
* N. Reading, *Clusters, Coxeter-sortable elements and noncrossing partitions*, Trans. Amer. Math.
  Soc. 359 (2007), 5931–5958.
-/

@[expose] public section

open Module Submodule Set
open scoped RealInnerProductSpace NNReal

namespace TopComb.CoxeterCatalan

open AffineArrangement

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-! ### Combinations with positive coefficients -/

/-- The vector `v` is a combination of the vectors of a list with positive coefficients. -/
def IsPosComb : List V → V → Prop
  | [], v => v = 0
  | β :: m, v => ∃ a : ℝ, 0 < a ∧ IsPosComb m (v - a • β)

variable {W : Subgroup (V ≃ₗᵢ[ℝ] V)} {l m m' : List V} {x α β v w y : V}

theorem IsPosComb.map (g : V ≃ₗᵢ[ℝ] V) (h : IsPosComb m v) : IsPosComb (m.map g) (g v) := by
  induction m generalizing v with
  | nil =>
    obtain rfl : v = 0 := h
    exact map_zero g
  | cons β m ih =>
    obtain ⟨a, ha, h⟩ := h
    refine ⟨a, ha, ?_⟩
    rw [← map_smul, ← map_sub]
    exact ih h

theorem IsPosComb.append_singleton {a : ℝ} (ha : 0 < a) (h : IsPosComb m v) :
    IsPosComb (m ++ [α]) (v + a • α) := by
  induction m generalizing v with
  | nil =>
    obtain rfl : v = 0 := h
    exact ⟨a, ha, show 0 + a • α - a • α = 0 by abel⟩
  | cons β m ih =>
    obtain ⟨b, hb, h⟩ := h
    refine ⟨b, hb, ?_⟩
    rw [add_sub_right_comm]
    exact ih h

theorem IsPosComb.mem_span (h : IsPosComb m v) : v ∈ span ℝ {v | v ∈ m} := by
  induction m generalizing v with
  | nil =>
    obtain rfl : v = 0 := h
    exact zero_mem _
  | cons β m ih =>
    obtain ⟨a, -, h⟩ := h
    exact mem_span_cons.2 ⟨a, _, ih h, by abel⟩

/-- A linear functional that is nonnegative on the list is nonnegative on the combination. -/
theorem IsPosComb.nonneg (h : IsPosComb m v) (f : V →ₗ[ℝ] ℝ) (hf : ∀ β ∈ m, 0 ≤ f β) :
    0 ≤ f v := by
  induction m generalizing v with
  | nil =>
    obtain rfl : v = 0 := h
    exact (map_zero f).ge
  | cons β m ih =>
    obtain ⟨a, ha, h⟩ := h
    have h₁ := ih h fun β hβ => hf β (List.mem_cons_of_mem _ hβ)
    rw [map_sub, map_smul, smul_eq_mul] at h₁
    have := mul_nonneg ha.le (hf β List.mem_cons_self)
    linarith

/-- If the functional is moreover positive on one of the vectors, it is positive on the combination.
-/
theorem IsPosComb.pos (h : IsPosComb m v) (f : V →ₗ[ℝ] ℝ) (hf : ∀ β ∈ m, 0 ≤ f β) (hα : α ∈ m)
    (hf' : 0 < f α) : 0 < f v := by
  induction m generalizing v with
  | nil => simp at hα
  | cons β m ih =>
    obtain ⟨a, ha, h⟩ := h
    have h₀ : ∀ β ∈ m, 0 ≤ f β := fun β hβ => hf β (List.mem_cons_of_mem _ hβ)
    have h₁ := h.nonneg f h₀
    have h₂ := hf β List.mem_cons_self
    have h₃ : f (v - a • β) = f v - a * f β := by rw [map_sub, map_smul, smul_eq_mul]
    rcases List.mem_cons.1 hα with rfl | hα
    · have := mul_pos ha hf'
      linarith
    · have h₄ := ih h h₀ hα
      have := mul_nonneg ha.le h₂
      linarith

theorem IsPosComb.erase [DecidableEq V] (h : IsPosComb m v) (hα : α ∈ m) :
    ∃ a : ℝ, 0 < a ∧ IsPosComb (m.erase α) (v - a • α) := by
  induction m generalizing v with
  | nil => simp at hα
  | cons β m ih =>
    obtain ⟨a, ha, h⟩ := h
    by_cases hβ : β = α
    · subst hβ
      rw [List.erase_cons_head]
      exact ⟨a, ha, h⟩
    · rw [List.erase_cons_tail (by simpa using hβ)]
      obtain ⟨b, hb, h₁⟩ := ih h ((List.mem_cons.1 hα).resolve_left fun h => hβ h.symm)
      refine ⟨b, hb, a, ha, ?_⟩
      rwa [sub_right_comm]

/-- The form of `c` as a linear functional of the first argument. -/
noncomputable def coxFormLeft (c : V ≃ₗᵢ[ℝ] V) (y : V) : V →ₗ[ℝ] ℝ where
  toFun x := coxForm c x y
  map_add' x x' := coxForm_add_left x x' y
  map_smul' a x := coxForm_smul_left a x y

/-- A linear functional that is `E x ·` on the moved space of `c`. -/
noncomputable def coxFormRight (c : V ≃ₗᵢ[ℝ] V) (x : V) : V →ₗ[ℝ] ℝ :=
  innerₛₗ ℝ x - coxFormLeft c x

theorem coxFormRight_apply {c : V ≃ₗᵢ[ℝ] V} (hx : x ∈ movedSpace c) (hy : y ∈ movedSpace c) :
    coxFormRight c x y = coxForm c x y := by
  have := coxForm_add_swap hx hy
  change ⟪x, y⟫ - coxForm c y x = _
  linarith

/-! ### Cluster lists -/

variable (W l) in
/-- **Cluster lists**: lists of positive roots in the positive cone of `l` such that `E w v = 0` and
`E v w ≥ 0` if `v` is before `w`. -/
structure IsClusterList (m : List V) : Prop where
  mem : ∀ β ∈ m, β ∈ roots W ∧ β ∈ posCone l
  pairwise : m.Pairwise fun β γ => coxForm (coxElt l) γ β = 0 ∧ 0 ≤ coxForm (coxElt l) β γ

namespace IsSimpleList

variable [FiniteDimensional ℝ V]

theorem coxForm_self (h : IsSimpleList W x l) (hv : v ∈ roots W) (hvl : v ∈ posCone l) :
    coxForm (coxElt l) v v = 1 / 2 := by
  rw [CoxeterCatalan.coxForm_self (h.mem_movedSpace_of_mem_posCone hvl),
    inner_self_of_mem_roots hv]

/-- The roots of a cluster list are pairwise compatible. -/
theorem coxForm_nonneg_of_isClusterList (h : IsSimpleList W x l) (hm : IsClusterList W l m)
    (hv : v ∈ m) (hw : w ∈ m) : 0 ≤ coxForm (coxElt l) v w := by
  by_cases hvw : v = w
  · subst hvw
    rw [h.coxForm_self (hm.mem v hv).1 (hm.mem v hv).2]
    norm_num
  · have h₁ := hm.pairwise.imp (S := fun β γ => 0 ≤ coxForm (coxElt l) β γ ∧
      0 ≤ coxForm (coxElt l) γ β) fun h => ⟨h.2, h.1.ge⟩
    have h₂ : ∀ β ∈ m, 0 ≤ coxForm (coxElt l) β β ∧ 0 ≤ coxForm (coxElt l) β β := fun β hβ => by
      rw [h.coxForm_self (hm.mem β hβ).1 (hm.mem β hβ).2]
      norm_num
    exact (h₁.forall_of_forall_of_flip h₂ (h₁.imp fun h => h.symm) hv hw).1

theorem nodup_of_isClusterList (h : IsSimpleList W x l) (hm : IsClusterList W l m) : m.Nodup := by
  refine List.Pairwise.imp_of_mem (fun {β γ} hβ hγ h₁ => ?_) hm.pairwise
  rintro rfl
  have h₂ := h₁.1
  rw [h.coxForm_self (hm.mem β hβ).1 (hm.mem β hβ).2] at h₂
  norm_num at h₂

/-- The form on the images of vectors of the span of the tail `l` under the first reflection. -/
theorem coxForm_vrefl_tail (h : IsSimpleList W x (α :: l)) (hv : v ∈ span ℝ {v | v ∈ l})
    (hw : w ∈ span ℝ {v | v ∈ l}) :
    coxForm (coxElt (α :: l)) (vrefl α v) (vrefl α w) = coxForm (coxElt l) v w := by
  have hα := h.mem_movedSpace_of_mem_posCone (mem_posCone_of_mem List.mem_cons_self)
  have hv' : v ∈ movedSpace (coxElt l) := h.tail.movedSpace_coxElt ▸ hv
  have hw' : w ∈ movedSpace (coxElt l) := h.tail.movedSpace_coxElt ▸ hw
  have hv₁ := h.tail_absLE.movedSpace_le hv'
  have hw₁ := h.tail_absLE.movedSpace_le hw'
  rw [h.tail_absLE.coxForm_eq hv' hw']
  have e₁ := h.vrefl_head 0 hv
  have e₂ := h.vrefl_head 0 hw
  rw [zero_smul, zero_add] at e₁ e₂
  rw [e₁, e₂, coxForm_add_left, coxForm_smul_left,
    coxForm_add_right hα (smul_mem _ _ hα) hw₁, coxForm_add_right hv₁ (smul_mem _ _ hα) hw₁,
    coxForm_smul_right hα hα, coxForm_smul_right hv₁ hα, h.coxForm_tail hv,
    h.coxForm_self (h.mem_roots α List.mem_cons_self) (mem_posCone_of_mem List.mem_cons_self)]
  ring

/-- The images of the vectors of the span of the tail are the vectors `v` with `E α v = 0`. -/
theorem coxForm_head_vrefl (h : IsSimpleList W x (α :: l)) (hv : v ∈ span ℝ {v | v ∈ l}) :
    coxForm (coxElt (α :: l)) α (vrefl α v) = 0 := by
  have e₁ := h.vrefl_head 0 hv
  rw [zero_smul, zero_add] at e₁
  have e₂ := h.vrefl_head (-2 * coxForm (coxElt (α :: l)) α v) hv
  rw [← e₁, vrefl_vrefl] at e₂
  have := (h.coeff_eq (a := 0)
    (b := -2 * coxForm (coxElt (α :: l)) α (vrefl α v)) hv hv (by
      rw [zero_smul, zero_add]
      exact e₂)).1
  linarith

/-- A vector of the positive cone with `E α v = 0` is mapped to the positive cone of the tail. -/
theorem vrefl_mem_posCone_tail (h : IsSimpleList W x (α :: l)) (hv : v ∈ posCone (α :: l))
    (h0 : coxForm (coxElt (α :: l)) α v = 0) : vrefl α v ∈ posCone l := by
  obtain ⟨a, -, y, hy, rfl⟩ := mem_posCone_cons.1 hv
  rw [h.vrefl_head a (posCone_le_span hy), h0, mul_zero, zero_smul, zero_add]
  exact hy

/-- A cluster list of the tail gives a cluster list that contains the first simple root. -/
theorem isClusterList_append (h : IsSimpleList W x (α :: l)) (hx : ∀ v ∈ roots W, ⟪v, x⟫ ≠ 0)
    (hm : IsClusterList W l m) : IsClusterList W (α :: l) (m.map (vrefl α) ++ [α]) := by
  have hα := h.mem_roots α List.mem_cons_self
  have hmem : ∀ β ∈ m, vrefl α β ∈ posCone (α :: l) := fun β hβ => by
    refine h.vrefl_mem_posCone hx (hm.mem β hβ).1 ?_ ?_
    · exact mem_posCone_cons.2 ⟨0, le_rfl, β, (hm.mem β hβ).2, by rw [zero_smul, zero_add]⟩
    · rintro rfl
      exact h.notMem_span (posCone_le_span (hm.mem β hβ).2)
  refine ⟨fun γ hγ => ?_, ?_⟩
  · rcases List.mem_append.1 hγ with hγ | hγ
    · obtain ⟨β, hβ, rfl⟩ := List.mem_map.1 hγ
      exact ⟨apply_mem_roots hα.2 (hm.mem β hβ).1, hmem β hβ⟩
    · rw [List.mem_singleton.1 hγ]
      exact ⟨hα, mem_posCone_of_mem List.mem_cons_self⟩
  · rw [List.pairwise_append, List.pairwise_map]
    refine ⟨List.Pairwise.imp_of_mem (fun {β γ} hβ hγ h₁ => ?_) hm.pairwise,
      List.pairwise_singleton _ _, fun β hβ γ hγ => ?_⟩
    · have hβ' := posCone_le_span (hm.mem β hβ).2
      have hγ' := posCone_le_span (hm.mem γ hγ).2
      rw [h.coxForm_vrefl_tail hβ' hγ', h.coxForm_vrefl_tail hγ' hβ']
      exact h₁
    · obtain ⟨β', hβ', rfl⟩ := List.mem_map.1 hβ
      rw [List.mem_singleton.1 hγ]
      exact ⟨h.coxForm_head_vrefl (posCone_le_span (hm.mem β' hβ').2),
        h.coxForm_head_nonneg (hmem β' hβ')⟩

/-- If a cluster list contains the first simple root `α`, then the images of the other roots under
the reflection at `α` are a cluster list of the tail. -/
theorem isClusterList_tail [DecidableEq V] (h : IsSimpleList W x (α :: l))
    (hx : ∀ v ∈ roots W, ⟪v, x⟫ ≠ 0) (hm : IsClusterList W (α :: l) m) (hα : α ∈ m) :
    IsClusterList W l ((m.erase α).map (vrefl α)) ∧
      ∀ β ∈ m.erase α, coxForm (coxElt (α :: l)) α β = 0 := by
  have hnd := h.nodup_of_isClusterList hm
  have hmem : ∀ β ∈ m.erase α, β ∈ m ∧ coxForm (coxElt (α :: l)) α β = 0 := fun β hβ => by
    obtain ⟨h₂, h₃⟩ := hnd.mem_erase_iff.1 hβ
    exact ⟨h₃, le_antisymm (h.coxForm_head_nonpos hx (hm.mem β h₃).1 (hm.mem β h₃).2 h₂)
      (h.coxForm_nonneg_of_isClusterList hm hα h₃)⟩
  have hcone : ∀ β ∈ m.erase α, vrefl α β ∈ posCone l := fun β hβ =>
    h.vrefl_mem_posCone_tail (hm.mem β (hmem β hβ).1).2 (hmem β hβ).2
  refine ⟨⟨fun γ hγ => ?_, ?_⟩, fun β hβ => (hmem β hβ).2⟩
  · obtain ⟨β, hβ, rfl⟩ := List.mem_map.1 hγ
    exact ⟨apply_mem_roots (h.mem_roots α List.mem_cons_self).2 (hm.mem β (hmem β hβ).1).1,
      hcone β hβ⟩
  · rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem (fun {β γ} hβ hγ h₂ => ?_)
      (hm.pairwise.sublist List.erase_sublist)
    have hβ' := posCone_le_span (hcone β hβ)
    have hγ' := posCone_le_span (hcone γ hγ)
    rwa [← h.coxForm_vrefl_tail hβ' hγ', ← h.coxForm_vrefl_tail hγ' hβ', vrefl_vrefl, vrefl_vrefl]

/-- Rotation of cluster lists that do not contain the first simple root. -/
theorem isClusterList_rotate (h : IsSimpleList W x (α :: l))
    (hx : ∀ v ∈ roots W, ⟪v, x⟫ ≠ 0) (hm : IsClusterList W (α :: l) m) (hα : α ∉ m) :
    IsClusterList W (l ++ [α]) (m.map (vrefl α)) := by
  refine ⟨fun γ hγ => ?_, ?_⟩
  · obtain ⟨β, hβ, rfl⟩ := List.mem_map.1 hγ
    obtain ⟨h₁, h₂⟩ := hm.mem β hβ
    rw [posCone_rotate]
    exact ⟨apply_mem_roots (h.mem_roots α List.mem_cons_self).2 h₁,
      h.vrefl_mem_posCone hx h₁ h₂ fun h₃ => hα (h₃ ▸ hβ)⟩
  · rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem (fun {β γ} hβ hγ h₁ => ?_) hm.pairwise
    have hβ' := posCone_le_span (hm.mem β hβ).2
    have hγ' := posCone_le_span (hm.mem γ hγ).2
    rwa [h.coxForm_rotate hβ' hγ', h.coxForm_rotate hγ' hβ']

/-- The inverse rotation of cluster lists. -/
theorem isClusterList_rotate_symm (h : IsSimpleList W x (α :: l))
    (hx : ∀ v ∈ roots W, ⟪v, x⟫ ≠ 0) (hm : IsClusterList W (l ++ [α]) m) (hα : α ∉ m) :
    IsClusterList W (α :: l) (m.map (vrefl α)) := by
  have hmem : ∀ β ∈ m, vrefl α β ∈ posCone (α :: l) := fun β hβ => by
    obtain ⟨h₁, h₂⟩ := hm.mem β hβ
    rw [posCone_rotate] at h₂
    exact h.vrefl_mem_posCone hx h₁ h₂ fun h₃ => hα (h₃ ▸ hβ)
  refine ⟨fun γ hγ => ?_, ?_⟩
  · obtain ⟨β, hβ, rfl⟩ := List.mem_map.1 hγ
    exact ⟨apply_mem_roots (h.mem_roots α List.mem_cons_self).2 (hm.mem β hβ).1, hmem β hβ⟩
  · rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem (fun {β γ} hβ hγ h₁ => ?_) hm.pairwise
    have hβ' := posCone_le_span (hmem β hβ)
    have hγ' := posCone_le_span (hmem γ hγ)
    rwa [← h.coxForm_rotate hβ' hγ', ← h.coxForm_rotate hγ' hβ', vrefl_vrefl, vrefl_vrefl]

/-- If `E α v ≤ 0`, the first simple root `α` is not in the cluster list of `v`. -/
theorem notMem_of_coxForm_nonpos (h : IsSimpleList W x (α :: l))
    (hm : IsClusterList W (α :: l) m) (hv : IsPosComb m v) (hvl : v ∈ posCone (α :: l))
    (h0 : coxForm (coxElt (α :: l)) α v ≤ 0) : α ∉ m := by
  intro hα
  have hα' : α ∈ posCone (α :: l) := mem_posCone_of_mem List.mem_cons_self
  have h₁ := hv.pos (coxFormRight (coxElt (α :: l)) α) (fun β hβ => by
    rw [coxFormRight_apply (h.mem_movedSpace_of_mem_posCone hα')
      (h.mem_movedSpace_of_mem_posCone (hm.mem β hβ).2)]
    exact h.coxForm_nonneg_of_isClusterList hm hα hβ) hα (by
    rw [coxFormRight_apply (h.mem_movedSpace_of_mem_posCone hα')
      (h.mem_movedSpace_of_mem_posCone hα'),
      h.coxForm_self (h.mem_roots α List.mem_cons_self) hα']
    norm_num)
  rw [coxFormRight_apply (h.mem_movedSpace_of_mem_posCone hα')
    (h.mem_movedSpace_of_mem_posCone hvl)] at h₁
  exact h₁.not_ge h0

omit [FiniteDimensional ℝ V] in
theorem posCone_nil (hv : v ∈ posCone ([] : List V)) : v = 0 := by
  have : {v : V | v ∈ ([] : List V)} = ∅ := by
    ext
    simp
  rw [posCone, this, span_empty] at hv
  exact hv

variable [Finite W]

/-- **Existence of the cluster decomposition.** Every vector in the positive cone of a simple list
is a combination, with positive coefficients, of the roots of a cluster list. -/
theorem exists_isClusterList (h : IsSimpleList W x l) (hx : ∀ v ∈ roots W, ⟪v, x⟫ ≠ 0)
    (hv : v ∈ posCone l) : ∃ m, IsClusterList W l m ∧ IsPosComb m v := by
  have hnil : ∀ l, ∃ m, IsClusterList W l m ∧ IsPosComb m (0 : V) := fun l =>
    ⟨[], ⟨by simp, List.Pairwise.nil⟩, rfl⟩
  induction hn : l.length generalizing l v with
  | zero =>
    obtain rfl := List.length_eq_zero_iff.1 hn
    obtain rfl := posCone_nil hv
    exact hnil _
  | succ n ih =>
    by_cases h0 : v = 0
    · exact h0 ▸ hnil l
    refine h.rotation_induction (P := fun l v => l.length = n + 1 →
      ∃ m, IsClusterList W l m ∧ IsPosComb m v) ?_ ?_ hv h0 hn
    · intro α l v h hv h0 h₁ hn
      obtain ⟨a, -, y, hy, rfl⟩ := mem_posCone_cons.1 hv
      obtain ⟨m, hm, hmy⟩ := ih h.tail hy (by simpa using hn)
      refine ⟨_, h.isClusterList_append hx hm, ?_⟩
      have h₂ := (hmy.map (vrefl α)).append_singleton (α := α) (mul_pos two_pos h₁)
      have h₃ := congrArg (vrefl α) (h.vrefl_head a (posCone_le_span hy))
      rw [vrefl_vrefl, map_add, map_smul, vrefl_self (h.ne_zero List.mem_cons_self)] at h₃
      rwa [← h₃.trans (show _ = vrefl α y + (2 * coxForm (coxElt (α :: l)) α (a • α + y)) • α by
        module)] at h₂
    · intro α l v h hv h0 h₁ hv' ih hn
      obtain ⟨m, hm, hmv⟩ := ih (by simpa using hn)
      have hα' : α ∈ posCone (α :: l) := mem_posCone_of_mem List.mem_cons_self
      have hα : α ∉ m := by
        intro hα
        have hr := h.rotate
        have h₂ := hmv.pos (coxFormLeft (coxElt (l ++ [α])) α)
          (fun β hβ => hr.coxForm_nonneg_of_isClusterList hm hβ hα) hα (by
            change 0 < coxForm _ _ _
            rw [hr.coxForm_self (h.mem_roots α List.mem_cons_self) (hm.mem α hα).2]
            norm_num)
        change 0 < coxForm _ _ _ at h₂
        have h₃ : α = vrefl α (-α) := by
          rw [map_neg, vrefl_self (h.ne_zero List.mem_cons_self), neg_neg]
        nth_rw 3 [h₃] at h₂
        rw [h.coxForm_rotate (posCone_le_span hv) (neg_mem (posCone_le_span hα')),
          coxForm_neg_right (h.mem_movedSpace_of_mem_posCone hv)
            (h.mem_movedSpace_of_mem_posCone hα')] at h₂
        linarith [h.coxForm_head_nonneg hv]
      refine ⟨_, h.isClusterList_rotate_symm hx hm hα, ?_⟩
      have := hmv.map (vrefl α)
      rwa [vrefl_vrefl] at this

/-- **Uniqueness of the cluster decomposition.** Two cluster lists with a common combination with
positive coefficients have the same elements. -/
theorem isClusterList_unique (h : IsSimpleList W x l) (hx : ∀ v ∈ roots W, ⟪v, x⟫ ≠ 0)
    (hv : v ∈ posCone l) (hm : IsClusterList W l m) (hm' : IsClusterList W l m')
    (hmv : IsPosComb m v) (hmv' : IsPosComb m' v) : ∀ β, β ∈ m → β ∈ m' := by
  classical
  have hzero : ∀ l m, IsSimpleList W x l → IsClusterList W l m → IsPosComb m (0 : V) → m = [] := by
    intro l m h hm h₁
    by_contra h₂
    obtain ⟨β, hβ⟩ := List.exists_mem_of_ne_nil m h₂
    have hp : ∀ β ∈ m, 0 < innerₛₗ ℝ x β := fun β hβ => by
      change 0 < ⟪x, β⟫
      rw [real_inner_comm]
      exact inner_pos_of_mem_posCone h.pos (hm.mem β hβ).2 (ne_zero_of_mem_roots (hm.mem β hβ).1)
    have := h₁.pos (innerₛₗ ℝ x) (fun β hβ => (hp β hβ).le) hβ (hp β hβ)
    rw [map_zero] at this
    exact lt_irrefl _ this
  induction hn : l.length generalizing l v m m' with
  | zero =>
    obtain rfl := List.length_eq_zero_iff.1 hn
    obtain rfl := posCone_nil hv
    rw [hzero _ _ h hm hmv]
    simp
  | succ n ih =>
    by_cases h0 : v = 0
    · subst h0
      rw [hzero _ _ h hm hmv]
      simp
    refine h.rotation_induction (P := fun l v => l.length = n + 1 → ∀ m m', IsClusterList W l m →
      IsClusterList W l m' → IsPosComb m v → IsPosComb m' v → ∀ β, β ∈ m → β ∈ m')
      ?_ ?_ hv h0 hn m m' hm hm' hmv hmv'
    · intro α l v h hv h0 h₁ hn m m' hm hm' hmv hmv'
      have hαr := h.mem_roots α List.mem_cons_self
      have hα' : α ∈ posCone (α :: l) := mem_posCone_of_mem List.mem_cons_self
      have hαM := h.mem_movedSpace_of_mem_posCone hα'
      have hvM := h.mem_movedSpace_of_mem_posCone hv
      -- the first simple root is in the list, and the rest comes from the tail
      have key : ∀ m, IsClusterList W (α :: l) m → IsPosComb m v → α ∈ m ∧
          IsClusterList W l ((m.erase α).map (vrefl α)) ∧ IsPosComb ((m.erase α).map (vrefl α))
            (vrefl α (v - (2 * coxForm (coxElt (α :: l)) α v) • α)) := by
        intro m hm hmv
        have hle : ∀ β ∈ m, β ≠ α → coxForm (coxElt (α :: l)) α β ≤ 0 := fun β hβ hne =>
          h.coxForm_head_nonpos hx (hm.mem β hβ).1 (hm.mem β hβ).2 hne
        have hαm : α ∈ m := by
          by_contra hα
          have h₂ := hmv.nonneg (-coxFormRight (coxElt (α :: l)) α) fun β hβ => by
            rw [LinearMap.neg_apply, coxFormRight_apply hαM
              (h.mem_movedSpace_of_mem_posCone (hm.mem β hβ).2)]
            linarith [hle β hβ fun h₂ => hα (h₂ ▸ hβ)]
          rw [LinearMap.neg_apply, coxFormRight_apply hαM hvM] at h₂
          linarith
        obtain ⟨hmt, hmem⟩ := h.isClusterList_tail hx hm hαm
        refine ⟨hαm, hmt, ?_⟩
        obtain ⟨a, ha, h₂⟩ := hmv.erase hαm
        have h₃ : coxFormRight (coxElt (α :: l)) α (v - a • α) = 0 := by
          have h₄ : ∀ β ∈ m.erase α, coxFormRight (coxElt (α :: l)) α β = 0 := fun β hβ => by
            rw [coxFormRight_apply hαM
              (h.mem_movedSpace_of_mem_posCone (hm.mem β (List.mem_of_mem_erase hβ)).2)]
            exact hmem β hβ
          have h₅ := h₂.nonneg (coxFormRight (coxElt (α :: l)) α) fun β hβ => (h₄ β hβ).ge
          have h₆ := h₂.nonneg (-coxFormRight (coxElt (α :: l)) α) fun β hβ => by
            rw [LinearMap.neg_apply, h₄ β hβ, neg_zero]
          rw [LinearMap.neg_apply] at h₆
          linarith
        rw [map_sub, map_smul, smul_eq_mul, coxFormRight_apply hαM hvM,
          coxFormRight_apply hαM hαM, h.coxForm_self hαr hα'] at h₃
        have h₄ : a = 2 * coxForm (coxElt (α :: l)) α v := by linarith
        rw [← h₄]
        exact h₂.map (vrefl α)
      obtain ⟨-, h₂, h₃⟩ := key m hm hmv
      obtain ⟨hα, h₄, h₅⟩ := key m' hm' hmv'
      intro β hβ
      by_cases hβα : β = α
      · exact hβα ▸ hα
      have h₆ := ih h.tail (by
        have h₇ := h₃.mem_span
        obtain ⟨a, -, y, hy, e⟩ := mem_posCone_cons.1 hv
        have h₈ := h.vrefl_head a (posCone_le_span hy)
        rw [← e] at h₈
        rw [map_sub, map_smul, h₈, vrefl_self (h.ne_zero List.mem_cons_self), smul_neg, neg_mul,
          neg_smul]
        convert hy using 1
        abel) h₂ h₄ h₃ h₅ (by simpa using hn) (vrefl α β)
        (List.mem_map.2 ⟨β, (List.mem_erase_of_ne hβα).2 hβ, rfl⟩)
      obtain ⟨γ, hγ, h₇⟩ := List.mem_map.1 h₆
      exact (vrefl α).injective h₇ ▸ List.mem_of_mem_erase hγ
    · intro α l v h hv h0 h₁ hv' ih hn m m' hm hm' hmv hmv' β hβ
      have h₂ := h.notMem_of_coxForm_nonpos hm hmv hv h₁
      have h₃ := h.notMem_of_coxForm_nonpos hm' hmv' hv h₁
      obtain ⟨γ, hγ, h₄⟩ := List.mem_map.1 (ih (by simpa using hn) _ _
        (h.isClusterList_rotate hx hm h₂) (h.isClusterList_rotate hx hm' h₃)
        (hmv.map (vrefl α)) (hmv'.map (vrefl α)) (vrefl α β) (List.mem_map.2 ⟨β, hβ, rfl⟩))
      exact (vrefl α).injective h₄ ▸ hγ

end IsSimpleList

/-! ### Cluster lists and the absolute order -/

section AbsoluteOrder

variable [FiniteDimensional ℝ V]

/-- Let `m` be a list of nonzero vectors of the moved space of `c` with `E w v = 0` if `v` is before
`w`. Then the product of the reflections is below `c`, and its moved space is the span of `m`. -/
theorem absLE_coxElt_of_pairwise {c : V ≃ₗᵢ[ℝ] V} (h0 : ∀ v ∈ m, v ≠ 0)
    (hm : ∀ v ∈ m, v ∈ movedSpace c) (hp : m.Pairwise fun v w => coxForm c w v = 0) :
    AbsLE (coxElt m) c ∧ movedSpace (coxElt m) = span ℝ {v | v ∈ m} := by
  induction m generalizing c with
  | nil => exact ⟨AbsLE.one_left c, by simp [coxElt]⟩
  | cons β m ih =>
    have hβ0 := h0 β List.mem_cons_self
    have hβ := hm β List.mem_cons_self
    have hr : AbsLE (vrefl β) c := (absLE_vrefl_iff hβ0).2 hβ
    obtain ⟨h₁, h₂⟩ := List.pairwise_cons.1 hp
    have hm' : ∀ v ∈ m, v ∈ movedSpace (vrefl β * c) := fun v hv =>
      (mem_movedSpace_vrefl_mul_iff hβ0 hβ (hm v (List.mem_cons_of_mem _ hv))).2 (h₁ v hv)
    have hle : AbsLE (vrefl β * c) c := by
      have := hr.inv_mul
      rwa [vrefl_inv] at this
    obtain ⟨h₃, h₄⟩ := ih (c := vrefl β * c) (fun v hv => h0 v (List.mem_cons_of_mem _ hv)) hm'
      (List.Pairwise.imp_of_mem (fun {v w} hv hw h => by
        rwa [hle.coxForm_eq (hm' w hw) (hm' v hv)]) h₂)
    rw [← vrefl_inv β] at h₃
    obtain ⟨h₅, h₆⟩ := hr.mul_of_inv_mul h₃
    rw [coxElt_cons]
    refine ⟨h₆, ?_⟩
    have h₇ := h₅.sup_eq
    rw [vrefl_inv, vrefl_mul_cancel_left, h₄, movedSpace_vrefl hβ0] at h₇
    rw [← h₇, setOf_mem_cons, span_insert]

/-- **Cluster lists are noncrossing**: the product of the reflections of a cluster list is below the
Coxeter element, and its moved space is the span of the list. -/
theorem IsClusterList.absLE (h : IsSimpleList W x l) (hm : IsClusterList W l m) :
    AbsLE (coxElt m) (coxElt l) ∧ movedSpace (coxElt m) = span ℝ {v | v ∈ m} :=
  absLE_coxElt_of_pairwise (fun v hv => ne_zero_of_mem_roots (hm.mem v hv).1)
    (fun v hv => h.mem_movedSpace_of_mem_posCone (hm.mem v hv).2)
    (hm.pairwise.imp fun h => h.1)

end AbsoluteOrder

end TopComb.CoxeterCatalan
