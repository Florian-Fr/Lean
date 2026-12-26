module

public import TopComb.CoxeterCatalan.Lattice

/-!
# Extension of cluster lists

Let `l` be a simple list of a finite reflection group. A cluster list has at most as many roots as
`l`, and one can make it longer after some of the simple roots have been removed from `l`:

* `TopComb.CoxeterCatalan.IsSimpleList.of_sublist`,
  `TopComb.CoxeterCatalan.IsSimpleList.absLE_of_sublist`: sublists of a simple list are simple
  lists, and their Coxeter elements are below the one of the list.
* `TopComb.CoxeterCatalan.IsSimpleList.movedRank_coxElt_isClusterList`: the roots of a cluster list
  are linearly independent.
* `TopComb.CoxeterCatalan.IsSimpleList.exists_isClusterList_length_eq`: **every cluster list `m` of
  `l` is contained in a cluster list of a sublist `k` of `l` that has as many roots as `k`.** If the
  negatives of the simple roots that are not in `k` are added, the result is a cluster in the sense
  of S. Fomin and A. Zelevinsky with as many roots as `l`.

The proof of the last statement is an induction by rotation.

## References

* S. Fomin and A. Zelevinsky, *Y-systems and generalized associahedra*, Ann. of Math. 158 (2003),
  977–1018.
* N. Reading, *Clusters, Coxeter-sortable elements and noncrossing partitions*, Trans. Amer. Math.
  Soc. 359 (2007), 5931–5958.
-/

@[expose] public section

open Module Submodule Set
open scoped RealInnerProductSpace NNReal

namespace TopComb.CoxeterCatalan

open AffineArrangement

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {W : Subgroup (V ≃ₗᵢ[ℝ] V)} {k l m : List V} {x α β v w : V}

/-- The sum of a list is a combination with positive coefficients. -/
theorem isPosComb_sum (m : List V) : IsPosComb m m.sum := by
  induction m with
  | nil => rfl
  | cons β m ih =>
    refine ⟨1, one_pos, ?_⟩
    rwa [List.sum_cons, one_smul, add_sub_cancel_left]

/-- Let `m` be a list of nonzero vectors of the moved space of `c` with `E w v = 0` if `v` is before
`w`. Then the vectors are linearly independent, and the reflection length of the product of the
reflections is the length of `m`. -/
theorem movedRank_coxElt_of_pairwise [FiniteDimensional ℝ V] {c : V ≃ₗᵢ[ℝ] V}
    (h0 : ∀ v ∈ m, v ≠ 0) (hm : ∀ v ∈ m, v ∈ movedSpace c)
    (hp : m.Pairwise fun v w => coxForm c w v = 0) : movedRank (coxElt m) = m.length := by
  induction m with
  | nil => exact movedRank_one
  | cons β m ih =>
    have hβ0 := h0 β List.mem_cons_self
    have hβ := hm β List.mem_cons_self
    obtain ⟨h₁, h₂⟩ := List.pairwise_cons.1 hp
    have h₃ := ih (fun v hv => h0 v (List.mem_cons_of_mem _ hv))
      (fun v hv => hm v (List.mem_cons_of_mem _ hv)) h₂
    have h₄ := (absLE_coxElt_of_pairwise h0 hm hp).2
    have h₅ := (absLE_coxElt_of_pairwise (fun v hv => h0 v (List.mem_cons_of_mem _ hv))
      (fun v hv => hm v (List.mem_cons_of_mem _ hv)) h₂).2
    have h₆ : β ∉ span ℝ {v | v ∈ m} := fun h₇ => by
      have h₈ : span ℝ {v | v ∈ m} ≤ LinearMap.ker (coxFormLeft c β) :=
        span_le.2 fun v hv => h₁ v hv
      have h₉ : coxForm c β β = 0 := h₈ h₇
      rw [coxForm_self hβ] at h₉
      have := real_inner_self_pos.2 hβ0
      linarith
    have h₇ : movedRank (coxElt (β :: m)) ≤ (β :: m).length := by
      have := movedRank_prod_vrefl_le (β :: m)
      exact this
    have h₈ : span ℝ {v | v ∈ m} < span ℝ {v | v ∈ β :: m} := by
      refine lt_of_le_of_ne (span_mono fun v hv => List.mem_cons_of_mem _ hv) fun e => h₆ ?_
      rw [e]
      exact subset_span List.mem_cons_self
    have h₉ := finrank_lt_finrank_of_lt h₈
    rw [← h₄, ← h₅] at h₉
    change movedRank (coxElt m) < movedRank (coxElt (β :: m)) at h₉
    rw [List.length_cons] at h₇ ⊢
    omega

namespace IsSimpleList

/-- Sublists of simple lists are simple lists. -/
theorem of_sublist (h : IsSimpleList W x l) (hk : k.Sublist l) : IsSimpleList W x k := by
  obtain ⟨l', hl'⟩ := hk.exists_perm_append
  have h₁ := h.perm (hl'.trans List.perm_append_comm)
  clear hl' hk h
  induction l' with
  | nil => exact h₁
  | cons α l' ih => exact ih h₁.tail

variable [FiniteDimensional ℝ V]

theorem movedRank_coxElt (h : IsSimpleList W x l) : movedRank (coxElt l) = l.length :=
  movedRank_prod_eq_length_iff.2 h.linearIndependent_get

/-- The Coxeter element of a sublist is below the one of the list. -/
theorem absLE_of_sublist (h : IsSimpleList W x l) (hk : k.Sublist l) :
    AbsLE (coxElt k) (coxElt l) := by
  induction hk with
  | slnil => exact AbsLE.refl _
  | cons α _ ih => exact (ih h.tail).trans h.tail_absLE
  | cons_cons α hk ih =>
    rename_i k l
    have h₁ := ih h.tail
    have h₂ := h.movedRank_coxElt
    have h₃ := (h.of_sublist (hk.cons_cons α)).movedRank_coxElt
    have h₄ := h.tail.movedRank_coxElt
    have h₅ := (h.tail.of_sublist hk).movedRank_coxElt
    change movedRank _ + movedRank _ = movedRank _ at h₁ ⊢
    have h₆ : (coxElt (α :: k))⁻¹ * coxElt (α :: l) = (coxElt k)⁻¹ * coxElt l := by
      rw [coxElt_cons, coxElt_cons]
      group
    rw [h₆, h₂, h₃, List.length_cons, List.length_cons]
    omega

/-- **The roots of a cluster list are linearly independent**: the reflection length of the product
of the reflections is the number of the roots. -/
theorem movedRank_coxElt_isClusterList (h : IsSimpleList W x l) (hm : IsClusterList W l m) :
    movedRank (coxElt m) = m.length :=
  movedRank_coxElt_of_pairwise (fun v hv => ne_zero_of_mem_roots (hm.mem v hv).1)
    (fun v hv => h.mem_movedSpace_of_mem_posCone (hm.mem v hv).2)
    (hm.pairwise.imp fun h => h.1)

/-- If a cluster list of `l ++ [α]` contains the last simple root `α`, then the images of the other
roots under the reflection at `α` are a cluster list of `l`. -/
theorem isClusterList_init [DecidableEq V] (h : IsSimpleList W x (α :: l))
    (hx : ∀ v ∈ roots W, ⟪v, x⟫ ≠ 0) (hm : IsClusterList W (l ++ [α]) m) (hα : α ∈ m) :
    IsClusterList W l ((m.erase α).map (vrefl α)) := by
  have hr := h.rotate
  have hnd := hr.nodup_of_isClusterList hm
  have hα' : α ∈ posCone (α :: l) := mem_posCone_of_mem List.mem_cons_self
  have hcone : ∀ β ∈ m.erase α, vrefl α β ∈ posCone l := fun β hβ => by
    obtain ⟨h₂, h₃⟩ := hnd.mem_erase_iff.1 hβ
    obtain ⟨h₄, h₅⟩ := hm.mem β h₃
    rw [posCone_rotate] at h₅
    have h₆ := h.vrefl_mem_posCone hx h₄ h₅ h₂
    have h₇ := hr.coxForm_nonneg_of_isClusterList hm h₃ hα
    have h₈ : α = vrefl α (-α) := by
      rw [map_neg, vrefl_self (h.ne_zero List.mem_cons_self), neg_neg]
    rw [← vrefl_vrefl α β] at h₇
    nth_rw 4 [h₈] at h₇
    rw [h.coxForm_rotate (posCone_le_span h₆) (neg_mem (posCone_le_span hα')),
      coxForm_neg_right (h.mem_movedSpace_of_mem_posCone h₆)
        (h.mem_movedSpace_of_mem_posCone hα')] at h₇
    obtain ⟨a, ha, y, hy, e⟩ := mem_posCone_cons.1 h₆
    rw [e, h.coxForm_head a (posCone_le_span hy)] at h₇
    obtain rfl : a = 0 := by linarith
    rw [e, zero_smul, zero_add]
    exact hy
  refine ⟨fun γ hγ => ?_, ?_⟩
  · obtain ⟨β, hβ, rfl⟩ := List.mem_map.1 hγ
    exact ⟨apply_mem_roots (h.mem_roots α List.mem_cons_self).2
      (hm.mem β (List.mem_of_mem_erase hβ)).1, hcone β hβ⟩
  · rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem (fun {β γ} hβ hγ h₂ => ?_)
      (hm.pairwise.sublist List.erase_sublist)
    have key : ∀ β ∈ m.erase α, vrefl α β ∈ movedSpace (coxElt l) ∧
        vrefl α β ∈ span ℝ {v | v ∈ α :: l} := fun β hβ => by
      refine ⟨h.tail.mem_movedSpace_of_mem_posCone (hcone β hβ), ?_⟩
      exact mem_span_cons.2 ⟨0, _, posCone_le_span (hcone β hβ), by rw [zero_smul, zero_add]⟩
    obtain ⟨h₃, h₄⟩ := key β hβ
    obtain ⟨h₅, h₆⟩ := key γ hγ
    rw [h.tail_absLE.coxForm_eq h₃ h₅, h.tail_absLE.coxForm_eq h₅ h₃, ← h.coxForm_rotate h₄ h₆,
      ← h.coxForm_rotate h₆ h₄, vrefl_vrefl, vrefl_vrefl]
    exact h₂

/-- **Extension of cluster lists.** Every cluster list `m` of a simple list `l` is contained in a
cluster list of a sublist `k` of `l` that has as many roots as `k`. -/
theorem exists_isClusterList_length_eq [Finite W] (h : IsSimpleList W x l)
    (hx : ∀ v ∈ roots W, ⟪v, x⟫ ≠ 0) (hm : IsClusterList W l m) :
    ∃ k m', k.Sublist l ∧ IsClusterList W k m' ∧ m'.length = k.length ∧ m ⊆ m' := by
  classical
  induction hn : l.length generalizing l m with
  | zero =>
    obtain rfl := List.length_eq_zero_iff.1 hn
    have h₁ : m = [] := List.eq_nil_iff_forall_not_mem.2 fun β hβ =>
      ne_zero_of_mem_roots (hm.mem β hβ).1 (posCone_nil (hm.mem β hβ).2)
    exact ⟨[], [], List.Sublist.refl _, ⟨by simp, List.Pairwise.nil⟩, rfl, h₁ ▸ List.Subset.refl _⟩
  | succ n ih =>
    by_cases hm0 : m = []
    · exact ⟨[], [], List.nil_sublist _, ⟨by simp, List.Pairwise.nil⟩, rfl,
        hm0 ▸ List.Subset.refl _⟩
    have hv : m.sum ∈ posCone l := by
      clear hm0
      exact list_sum_mem fun β hβ => (hm.mem β hβ).2
    have h0 : m.sum ≠ 0 := by
      intro h₁
      obtain ⟨β, hβ⟩ := List.exists_mem_of_ne_nil m hm0
      have hp : ∀ β ∈ m, 0 < innerₛₗ ℝ x β := fun β hβ => by
        change 0 < ⟪x, β⟫
        rw [real_inner_comm]
        exact inner_pos_of_mem_posCone h.pos (hm.mem β hβ).2 (ne_zero_of_mem_roots (hm.mem β hβ).1)
      have := (isPosComb_sum m).pos (innerₛₗ ℝ x) (fun β hβ => (hp β hβ).le) hβ (hp β hβ)
      rw [h₁, map_zero] at this
      exact lt_irrefl _ this
    refine h.rotation_induction (P := fun l v => l.length = n + 1 → ∀ m, IsClusterList W l m →
      IsPosComb m v → ∃ k m', k.Sublist l ∧ IsClusterList W k m' ∧ m'.length = k.length ∧ m ⊆ m')
      ?_ ?_ hv h0 hn m hm (isPosComb_sum m)
    · -- the first simple root is in the list
      intro α l v h hv h0 h₁ hn m hm hmv
      have hαM := h.mem_movedSpace_of_mem_posCone (mem_posCone_of_mem List.mem_cons_self)
      have hα : α ∈ m := by
        by_contra hα
        have h₂ := hmv.nonneg (-coxFormRight (coxElt (α :: l)) α) fun β hβ => by
          rw [LinearMap.neg_apply, coxFormRight_apply hαM
            (h.mem_movedSpace_of_mem_posCone (hm.mem β hβ).2)]
          linarith [h.coxForm_head_nonpos hx (hm.mem β hβ).1 (hm.mem β hβ).2
            fun h₂ => hα (h₂ ▸ hβ)]
        rw [LinearMap.neg_apply, coxFormRight_apply hαM (h.mem_movedSpace_of_mem_posCone hv)] at h₂
        linarith
      obtain ⟨k, m', hk, hm', hlen, hsub⟩ := ih h.tail (h.isClusterList_tail hx hm hα).1
        (by simpa using hn)
      refine ⟨α :: k, m'.map (vrefl α) ++ [α], hk.cons_cons α,
        (h.of_sublist (hk.cons_cons α)).isClusterList_append hx hm', by simp [hlen], fun β hβ => ?_⟩
      by_cases hβα : β = α
      · simp [hβα]
      · refine List.mem_append_left _ (List.mem_map.2 ⟨vrefl α β, hsub (List.mem_map.2
          ⟨β, (List.mem_erase_of_ne hβα).2 hβ, rfl⟩), vrefl_vrefl α β⟩)
    · -- rotation
      intro α l v h hv h0 h₁ _ ih hn m hm hmv
      have hα := h.notMem_of_coxForm_nonpos hm hmv hv h₁
      obtain ⟨k, m', hk, hm', hlen, hsub⟩ := ih (by simpa using hn) _
        (h.isClusterList_rotate hx hm hα) (hmv.map (vrefl α))
      have hsub' : ∀ β ∈ m, vrefl α β ∈ m' ∧ vrefl α β ≠ α := fun β hβ => by
        refine ⟨hsub (List.mem_map.2 ⟨β, hβ, rfl⟩), fun e => ?_⟩
        have h₂ := congrArg (vrefl α) e
        rw [vrefl_vrefl, vrefl_self (h.ne_zero List.mem_cons_self)] at h₂
        have h₃ := inner_pos_of_mem_posCone h.pos (hm.mem β hβ).2
          (ne_zero_of_mem_roots (hm.mem β hβ).1)
        rw [h₂, inner_neg_left] at h₃
        linarith [h.pos α List.mem_cons_self]
      obtain ⟨k₁, k₂, rfl, hk₁, hk₂⟩ := List.sublist_append_iff.1 hk
      have hs := h.of_sublist (hk₁.cons_cons α)
      rcases List.sublist_singleton.1 hk₂ with rfl | rfl
      · rw [List.append_nil] at hm' hlen
        refine ⟨α :: k₁, m'.map (vrefl α) ++ [α], hk₁.cons_cons α, hs.isClusterList_append hx hm',
          by simp [hlen], fun β hβ => ?_⟩
        exact List.mem_append_left _ (List.mem_map.2 ⟨_, (hsub' β hβ).1, vrefl_vrefl α β⟩)
      · by_cases hα' : α ∈ m'
        · refine ⟨k₁, (m'.erase α).map (vrefl α), hk₁.cons α, hs.isClusterList_init hx hm' hα', ?_,
            fun β hβ => ?_⟩
          · rw [List.length_map, List.length_erase_of_mem hα', hlen, List.length_append,
              List.length_singleton, Nat.add_sub_cancel]
          · exact List.mem_map.2 ⟨_, (List.mem_erase_of_ne (hsub' β hβ).2).2 (hsub' β hβ).1,
              vrefl_vrefl α β⟩
        · refine ⟨α :: k₁, m'.map (vrefl α), hk₁.cons_cons α,
            hs.isClusterList_rotate_symm hx hm' hα', by simp [hlen], fun β hβ => ?_⟩
          exact List.mem_map.2 ⟨_, (hsub' β hβ).1, vrefl_vrefl α β⟩

end IsSimpleList

end TopComb.CoxeterCatalan
