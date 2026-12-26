module

public import TopComb.CoxeterCatalan.ClusterFan

/-!
# The noncrossing partitions of a finite reflection group form a lattice

Let `W` be a finite reflection group and `c` a Coxeter element, the product of the reflections of a
simple system in any order.

* `TopComb.CoxeterCatalan.IsSimpleList.exists_coxElt_eq`: **every noncrossing partition is a Coxeter
  element of a reflection subgroup.** If `w ≤ c` in the absolute order, then `w` is the product of
  the reflections of the simple system of the positive roots in the moved space `M(w)`, in a
  suitable order.
* `TopComb.CoxeterCatalan.IsSimpleList.exists_isGLB`: two noncrossing partitions have a greatest
  lower bound.
* `TopComb.CoxeterCatalan.IsCoxeterElement`: Coxeter elements of finite reflection groups.
* `TopComb.CoxeterCatalan.IsCoxeterElement.lattice`: **the poset `NC W c` of the noncrossing
  partitions is a lattice** (D. Bessis, with the classification; T. Brady and C. Watt, uniform).

The proof does not use the classification and holds for every Coxeter element, not only for
bipartite ones. As in the proof of Brady and Watt, the meet of `a` and `b` is found with the
simplicial fan of the cluster lists: a generic vector `u` in the cone of the positive roots in
`M(a) ∩ M(b)` has a decomposition with respect to `a` and one with respect to `b`. Both are
decompositions with respect to `c`, so they are the same, and the product of its reflections is the
meet.

## References

* D. Bessis, *The dual braid monoid*, Ann. Sci. École Norm. Sup. 36 (2003), 647–683.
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
variable {W : Subgroup (V ≃ₗᵢ[ℝ] V)} {l l₁ l₂ m : List V} {x α β v w y : V} {g c : V ≃ₗᵢ[ℝ] V}

theorem coxElt_append (l₁ l₂ : List V) : coxElt (l₁ ++ l₂) = coxElt l₁ * coxElt l₂ := by
  simp [coxElt]

theorem coxElt_map (g : V ≃ₗᵢ[ℝ] V) (l : List V) : coxElt (l.map g) = g * coxElt l * g⁻¹ := by
  induction l with
  | nil => simp [coxElt]
  | cons α l ih =>
    rw [List.map_cons, coxElt_cons, coxElt_cons, ih, vrefl_map]
    group

theorem vrefl_commute (h : ⟪v, w⟫ = 0) : vrefl v * vrefl w = vrefl w * vrefl v := by
  have : vrefl v w = w := by rw [vrefl_apply, h, mul_zero, zero_div, zero_smul, sub_zero]
  have h₁ := vrefl_map (vrefl v) w
  rw [this, vrefl_inv] at h₁
  nth_rw 2 [h₁]
  rw [mul_assoc, mul_assoc, vrefl_mul_self, mul_one]

theorem commute_coxElt (h : ∀ v ∈ l, ⟪v, α⟫ = 0) : vrefl α * coxElt l = coxElt l * vrefl α := by
  induction l with
  | nil => simp [coxElt]
  | cons β l ih =>
    rw [coxElt_cons, ← mul_assoc, ← vrefl_commute (h β List.mem_cons_self), mul_assoc,
      ih fun v hv => h v (List.mem_cons_of_mem _ hv), mul_assoc]

theorem mem_span_map_iff (g : V ≃ₗᵢ[ℝ] V) (l : List V) :
    g v ∈ span ℝ {v | v ∈ l.map g} ↔ v ∈ span ℝ {v | v ∈ l} := by
  have : {v | v ∈ l.map g} = (g.toLinearEquiv : V →ₗ[ℝ] V) '' {v | v ∈ l} := by
    ext v
    simp
  rw [this, span_image]
  constructor
  · rintro ⟨w, hw, h⟩
    exact g.injective h ▸ hw
  · exact fun h => ⟨v, h, rfl⟩

theorem map_mem_posCone (g : V ≃ₗᵢ[ℝ] V) (h : v ∈ posCone l) : g v ∈ posCone (l.map g) := by
  induction h using span_induction with
  | mem v hv => exact mem_posCone_of_mem (List.mem_map.2 ⟨v, hv, rfl⟩)
  | zero =>
    rw [map_zero]
    exact zero_mem _
  | add u v _ _ hu hv =>
    rw [map_add]
    exact add_mem hu hv
  | smul a v _ hv =>
    change g ((a : ℝ) • v) ∈ _
    rw [map_smul]
    exact smul_mem _ a hv

namespace IsSimpleList

/-- A simple root of the first position is extremal: if it is in the cone of other vectors of the
positive cone, it is a multiple of one of them. -/
theorem mem_of_mem_posCone (h : IsSimpleList W x (α :: l))
    (hm : ∀ v ∈ m, v ∈ roots W ∧ v ∈ posCone (α :: l)) (hα : α ∈ posCone m) : α ∈ m := by
  by_contra hαm
  have hl : ∀ v ∈ l, 0 < ⟪v, x⟫ := fun v hv => h.pos v (List.mem_cons_of_mem _ hv)
  have hα₀ := h.mem_roots α List.mem_cons_self
  suffices key : ∀ u ∈ posCone m, u = 0 ∨ ∃ a : ℝ, ∃ y ∈ posCone l, y ≠ 0 ∧ u = a • α + y by
    rcases key α hα with h₁ | ⟨a, y, hy, hy0, e⟩
    · exact h.ne_zero List.mem_cons_self h₁
    · refine hy0 (h.coeff_eq (a := 1) (b := a) (zero_mem _) (posCone_le_span hy) ?_).2.symm
      rw [one_smul, add_zero]
      exact e
  intro u hu
  induction hu using span_induction with
  | mem u hu =>
    obtain ⟨h₁, h₂⟩ := hm u hu
    obtain ⟨a, ha, y, hy, rfl⟩ := mem_posCone_cons.1 h₂
    refine Or.inr ⟨a, y, hy, ?_, rfl⟩
    rintro rfl
    have h₃ := inner_nonneg_of_mem_posCone h.pos h₂
    rw [add_zero] at h₁ h₃ hu
    rcases eq_or_eq_neg_of_smul h₁.1 hα₀.1 rfl with h₄ | h₄
    · exact hαm (h₄ ▸ hu)
    · rw [h₄, inner_neg_left] at h₃
      linarith [h.pos α List.mem_cons_self]
  | zero => exact Or.inl rfl
  | add u v _ _ hu hv =>
    rcases hu with rfl | ⟨a, y, hy, hy0, rfl⟩
    · rwa [zero_add]
    rcases hv with rfl | ⟨b, z, hz, hz0, rfl⟩
    · rw [add_zero]
      exact Or.inr ⟨a, y, hy, hy0, rfl⟩
    refine Or.inr ⟨a + b, y + z, add_mem hy hz, fun h₁ => ?_, by module⟩
    have h₂ := inner_pos_of_mem_posCone hl hy hy0
    have h₃ := inner_pos_of_mem_posCone hl hz hz0
    have h₄ : ⟪y + z, x⟫ = 0 := by rw [h₁, inner_zero_left]
    rw [inner_add_left] at h₄
    linarith
  | smul a v _ hv =>
    change (a : ℝ) • v = 0 ∨ ∃ b : ℝ, ∃ y ∈ posCone l, y ≠ 0 ∧ (a : ℝ) • v = b • α + y
    rcases hv with rfl | ⟨b, y, hy, hy0, rfl⟩
    · exact Or.inl (smul_zero _)
    by_cases ha : (a : ℝ) = 0
    · exact Or.inl (by rw [ha, zero_smul])
    · exact Or.inr ⟨a * b, (a : ℝ) • y, smul_mem_posCone a.2 hy, smul_ne_zero ha hy0, by module⟩

/-- Different simple roots have nonpositive inner products. -/
theorem inner_nonpos (h : IsSimpleList W x (α :: l)) (hx : ∀ v ∈ roots W, ⟪v, x⟫ ≠ 0)
    (hv : v ∈ l) : ⟪α, v⟫ ≤ 0 := by
  have hvl : v ∈ α :: l := List.mem_cons_of_mem _ hv
  have h₁ := h.vrefl_mem_posCone hx (h.mem_roots v hvl) (mem_posCone_of_mem hvl) (by
    rintro rfl
    exact (List.nodup_cons.1 h.nodup).1 hv)
  rw [vrefl_apply_of_mem_roots (h.mem_roots α List.mem_cons_self), sub_eq_neg_add,
    ← neg_smul] at h₁
  linarith [(h.of_mem_posCone (subset_span hv) h₁).1]

variable [FiniteDimensional ℝ V]

theorem mem_posCone_iff (h : IsSimpleList W x l) (hv : v ∈ roots W) :
    v ∈ posCone l ↔ v ∈ movedSpace (coxElt l) ∧ 0 < ⟪v, x⟫ := by
  rw [h.movedSpace_coxElt]
  exact ⟨fun h₁ =>
      ⟨posCone_le_span h₁, inner_pos_of_mem_posCone h.pos h₁ (ne_zero_of_mem_roots hv)⟩,
    fun h₁ => h.mem_posCone v hv h₁.2 h₁.1⟩

theorem of_append (h : IsSimpleList W x (l₁ ++ l₂)) :
    IsSimpleList W x l₂ ∧ AbsLE (coxElt l₂) (coxElt (l₁ ++ l₂)) := by
  induction l₁ with
  | nil => exact ⟨h, AbsLE.refl _⟩
  | cons α l₁ ih =>
    obtain ⟨h₁, h₂⟩ := ih h.tail
    exact ⟨h₁, h₂.trans h.tail_absLE⟩

/-- **Maximal noncrossing partitions.** Let `v` be a positive root. The product of the reflection at
`v` with the Coxeter element of a simple list is the Coxeter element of a simple list. -/
theorem exists_coxElt_eq_vrefl_mul [Finite W] (h : IsSimpleList W x l)
    (hx : ∀ v ∈ roots W, ⟪v, x⟫ ≠ 0) (hv : v ∈ roots W) (hvl : v ∈ posCone l) :
    ∃ m, IsSimpleList W x m ∧ coxElt m = vrefl v * coxElt l := by
  refine h.rotation_induction (P := fun l v => v ∈ roots W →
    ∃ m, IsSimpleList W x m ∧ coxElt m = vrefl v * coxElt l) ?_ ?_ hvl (ne_zero_of_mem_roots hv) hv
  · intro α l v h hvl _ h₁ hv
    have : v = α := by
      by_contra hne
      exact h₁.not_ge (h.coxForm_head_nonpos hx hv hvl hne)
    subst this
    exact ⟨l, h.tail, by rw [coxElt_cons, vrefl_mul_cancel_left]⟩
  · intro α l v h hvl _ h₁ hvl' ih hv
    have hαr := h.mem_roots α List.mem_cons_self
    have hα' : α ∈ posCone (α :: l) := mem_posCone_of_mem List.mem_cons_self
    obtain ⟨m, hm, hmc⟩ := ih (apply_mem_roots hαr.2 hv)
    have hr := h.rotate
    have hmc' : vrefl α * coxElt m * vrefl α = vrefl v * coxElt (α :: l) := by
      rw [hmc, vrefl_map, coxElt_append_singleton, vrefl_inv]
      simp only [mul_assoc, vrefl_mul_cancel_left, vrefl_mul_self, mul_one]
    have hle : AbsLE (coxElt m) (coxElt (l ++ [α])) := by
      have h₂ := ((absLE_vrefl_iff (ne_zero_of_mem_roots (apply_mem_roots hαr.2 hv))).2
        (hr.mem_movedSpace_of_mem_posCone hvl')).inv_mul
      rwa [vrefl_inv, ← hmc] at h₂
    have hcone : ∀ u ∈ roots W, u ∈ posCone m → u ∈ posCone (α :: l) := fun u hu hum => by
      rw [← posCone_rotate, hr.mem_posCone_iff hu]
      obtain ⟨h₂, h₃⟩ := (hm.mem_posCone_iff hu).1 hum
      exact ⟨hle.movedSpace_le h₂, h₃⟩
    by_cases hα : α ∈ span ℝ {v | v ∈ m}
    · -- the first simple root is one of the simple roots of `m`
      have hαm : α ∈ m := h.mem_of_mem_posCone
        (fun u hu => ⟨hm.mem_roots u hu, hcone u (hm.mem_roots u hu) (mem_posCone_of_mem hu)⟩)
        (hm.mem_posCone α hαr (h.pos α List.mem_cons_self) hα)
      obtain ⟨m₁, m₂, rfl⟩ := List.append_of_mem hαm
      have hperm : (m₁ ++ α :: m₂).Perm (α :: (m₁ ++ m₂)) := List.perm_middle
      have hm' := hm.perm hperm
      have hcomm : ∀ u ∈ m₂, ⟪u, α⟫ = 0 := fun u hu => by
        have hum : u ∈ m₁ ++ m₂ := List.mem_append_right _ hu
        have hum' : u ∈ m₁ ++ α :: m₂ := hperm.mem_iff.2 (List.mem_cons_of_mem _ hum)
        have hur := hm.mem_roots u hum'
        have huα : u ≠ α := by
          rintro rfl
          exact (List.nodup_cons.1 hm'.nodup).1 hum
        have hul := hcone u hur (mem_posCone_of_mem hum')
        have hur' : u ∈ posCone (l ++ [α]) := posCone_rotate α l ▸ hul
        have hαr' : α ∈ posCone (l ++ [α]) := posCone_rotate α l ▸ hα'
        -- the two signs
        have h₂ : coxForm (coxElt (l ++ [α])) u α = 0 := by
          obtain ⟨h₃, h₄⟩ := hm.of_append
          have hu₂ : u ∈ span ℝ {v | v ∈ m₂} := subset_span hu
          have h₅ := h₃.coxForm_tail hu₂
          rwa [(h₄.trans hle).coxForm_eq
            (h₃.mem_movedSpace_of_mem_posCone (mem_posCone_of_mem (List.mem_cons_of_mem _ hu)))
            (h₃.mem_movedSpace_of_mem_posCone (mem_posCone_of_mem List.mem_cons_self))] at h₅
        have h₃ : 0 ≤ coxForm (coxElt (l ++ [α])) α u := by
          have h₄ := h.vrefl_mem_posCone hx hur hul huα
          have h₅ : vrefl α u ≠ α := fun h₅ => by
            have h₆ : u = -α := by
              rw [← vrefl_vrefl α u, h₅, vrefl_self (h.ne_zero List.mem_cons_self)]
            have h₇ := h.pos α List.mem_cons_self
            have h₈ := hm.pos u hum'
            rw [h₆, inner_neg_left] at h₈
            linarith
          have h₆ := h.coxForm_head_nonpos hx (apply_mem_roots hαr.2 hur) h₄ h₅
          rw [← h.coxForm_rotate (posCone_le_span hα') (posCone_le_span h₄), vrefl_vrefl,
            vrefl_self (h.ne_zero List.mem_cons_self), coxForm_neg_left] at h₆
          linarith
        have h₄ := coxForm_add_swap (hr.mem_movedSpace_of_mem_posCone hur')
          (hr.mem_movedSpace_of_mem_posCone hαr')
        have h₅ := hm'.inner_nonpos hx hum
        rw [real_inner_comm] at h₅
        linarith
      refine ⟨_, hm', ?_⟩
      rw [← hmc', coxElt_append, coxElt_cons α m₂, commute_coxElt hcomm, coxElt_cons, coxElt_append]
      simp only [mul_assoc, vrefl_mul_self, mul_one]
    · -- the reflection maps `m` to a simple list
      have hne : ∀ u ∈ span ℝ {v | v ∈ m}, u ≠ α := fun u hu h₂ => hα (h₂ ▸ hu)
      have hset : {v | v ∈ m.map (vrefl α)} = (vrefl α).toLinearEquiv '' {v | v ∈ m} := by
        ext v
        simp
      refine ⟨m.map (vrefl α), ⟨hm.nodup.map (vrefl α).injective, ?_, ?_, ?_, ?_⟩, ?_⟩
      · rw [hset]
        refine LinearIndepOn.id_image ?_
        exact hm.linearIndepOn.map_injOn ((vrefl α).toLinearEquiv : V →ₗ[ℝ] V)
          (vrefl α).injective.injOn
      · intro u hu
        obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hu
        exact apply_mem_roots hαr.2 (hm.mem_roots w hw)
      · intro u hu
        obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hu
        have hwr := hm.mem_roots w hw
        exact inner_pos_of_mem_posCone h.pos (h.vrefl_mem_posCone hx hwr
          (hcone w hwr (mem_posCone_of_mem hw)) (hne w (subset_span hw)))
          (ne_zero_of_mem_roots (apply_mem_roots hαr.2 hwr))
      · intro u hu hu0 hum
        have h₂ : vrefl α u ∈ span ℝ {v | v ∈ m} := by
          rwa [← mem_span_map_iff (vrefl α), vrefl_vrefl]
        have hur := apply_mem_roots hαr.2 hu
        have huα : u ≠ α := by
          rintro rfl
          rw [vrefl_self (h.ne_zero List.mem_cons_self)] at h₂
          exact hα (neg_mem_iff.1 h₂)
        have hul : u ∈ posCone (α :: l) := by
          refine h.mem_posCone u hu hu0 ?_
          have h₃ : vrefl α u ∈ span ℝ {v | v ∈ l ++ [α]} := by
            rw [← hr.movedSpace_coxElt]
            refine hle.movedSpace_le ?_
            rwa [hm.movedSpace_coxElt]
          have h₄ : {v | v ∈ l ++ [α]} = {v | v ∈ α :: l} := by
            ext v
            exact (List.perm_append_singleton α l).mem_iff
          rw [h₄] at h₃
          rw [← vrefl_vrefl α u, vrefl_apply_of_mem_roots hαr]
          exact sub_mem h₃ (smul_mem _ _ (subset_span List.mem_cons_self))
        have h₃ := map_mem_posCone (vrefl α) (hm.mem_posCone _ hur (inner_pos_of_mem_posCone h.pos
          (h.vrefl_mem_posCone hx hu hul huα) (ne_zero_of_mem_roots hur)) h₂)
        rwa [vrefl_vrefl] at h₃
      · rw [coxElt_map, vrefl_inv, hmc']

/-- **Every noncrossing partition is a Coxeter element of a reflection subgroup.** Let `c` be the
Coxeter element of a simple list, and let `w ∈ W` with `w ≤ c` in the absolute order. Then `w` is
the Coxeter element of a simple list, which is the simple system of the positive roots in the moved
space of `w`. -/
theorem exists_coxElt_eq [Finite W] (hW : IsReflectionGroup W) (h : IsSimpleList W x l)
    (hx : ∀ v ∈ roots W, ⟪v, x⟫ ≠ 0) (hg : g ∈ W) (hgl : AbsLE g (coxElt l)) :
    ∃ m, IsSimpleList W x m ∧ coxElt m = g := by
  induction hn : movedRank (coxElt l * g⁻¹) generalizing l with
  | zero => exact ⟨l, h, mul_inv_eq_one.1 (movedRank_eq_zero_iff.1 hn)⟩
  | succ n ih =>
    obtain ⟨v, hv, hv'⟩ := hW.exists_mem_roots_movedSpace
      (W.mul_mem h.coxElt_mem (W.inv_mem hg)) (by
        intro h₁
        rw [h₁, movedRank_one] at hn
        omega)
    have hvc := hgl.mul_inv.movedSpace_le hv'
    -- the root can be chosen positive
    obtain ⟨u, hu, hul, hur, huv⟩ : ∃ u ∈ roots W, u ∈ posCone l ∧ vrefl u = vrefl v ∧
        u ∈ movedSpace (coxElt l * g⁻¹) := by
      rcases lt_or_gt_of_ne (hx v hv) with h₁ | h₁
      · exact ⟨-v, neg_mem_roots hv, (h.mem_posCone_iff (neg_mem_roots hv)).2 ⟨neg_mem hvc, by
          rw [inner_neg_left]
          linarith⟩, vrefl_neg v, neg_mem hv'⟩
      · exact ⟨v, hv, (h.mem_posCone_iff hv).2 ⟨hvc, h₁⟩, rfl, hv'⟩
    obtain ⟨m, hm, hmc⟩ := h.exists_coxElt_eq_vrefl_mul hx hu hul
    have h₁ := movedRank_vrefl_mul (ne_zero_of_mem_roots hu) huv
    have h₂ := movedRank_vrefl_mul (ne_zero_of_mem_roots hu)
      (h.mem_movedSpace_of_mem_posCone hul)
    have h₃ : coxElt m * g⁻¹ = vrefl u * (coxElt l * g⁻¹) := by rw [hmc, mul_assoc]
    refine ih hm (AbsLE.iff_right.2 ?_) (by rw [h₃]; omega)
    have h₄ := AbsLE.iff_right.1 hgl
    rw [h₃, hmc]
    omega

end IsSimpleList

/-! ### Meets -/

/-- **Generic vectors in cones.** Let `S` be a set of vectors and let `K i` be finitely many
subspaces that do not contain `S`. Then some vector in the cone of `S` is in no `K i`. -/
theorem exists_mem_span_nnreal_forall_notMem {ι : Type*} (s : Finset ι) (K : ι → Submodule ℝ V)
    (S : Set V) (h : ∀ i ∈ s, ∃ v ∈ S, v ∉ K i) :
    ∃ u ∈ span ℝ≥0 S, ∀ i ∈ s, u ∉ K i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, zero_mem _, by simp⟩
  | insert i s _ ih =>
    obtain ⟨u, hu, hus⟩ := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    obtain ⟨v, hv, hvi⟩ := h i (Finset.mem_insert_self i s)
    -- every subspace contains `u + t v` for at most one `t`
    have key : ∀ j ∈ insert i s, {t : ℝ≥0 | u + t • v ∈ K j}.Subsingleton := by
      intro j hj t ht t' ht'
      by_contra hne
      have h₁ : ((t : ℝ) - t') • v ∈ K j := by
        have h₂ := sub_mem ht ht'
        have h₃ : u + t • v - (u + t' • v) = ((t : ℝ) - t') • v := by
          change u + (t : ℝ) • v - (u + (t' : ℝ) • v) = _
          module
        rwa [h₃] at h₂
      have h₂ : v ∈ K j := by
        have h₃ : (t : ℝ) - t' ≠ 0 := sub_ne_zero.2 fun h₃ => hne (NNReal.coe_injective h₃)
        rw [← inv_smul_smul₀ h₃ v]
        exact smul_mem _ _ h₁
      rcases Finset.mem_insert.1 hj with rfl | hj
      · exact hvi h₂
      · refine hus j hj ?_
        have h₃ : u + (t : ℝ) • v ∈ K j := ht
        exact (add_mem_cancel_right (smul_mem _ _ h₂)).1 h₃
    have hfin : (⋃ j ∈ insert i s, {t : ℝ≥0 | u + t • v ∈ K j}).Finite :=
      (Finset.finite_toSet _).biUnion fun j hj => (key j hj).finite
    obtain ⟨t, ht⟩ := hfin.exists_notMem
    simp only [mem_iUnion, not_exists] at ht
    exact ⟨u + t • v, add_mem hu (smul_mem _ _ (subset_span hv)), fun j hj h₁ => ht j hj h₁⟩

section Meet

variable [FiniteDimensional ℝ V] [Finite W]

/-- The moved space of an element of a finite reflection group is spanned by roots. -/
theorem IsReflectionGroup.movedSpace_eq_span (hW : IsReflectionGroup W) (hg : g ∈ W) :
    movedSpace g = span ℝ (roots W ∩ movedSpace g) := by
  refine le_antisymm ?_ (span_le.2 inter_subset_right)
  obtain ⟨l, hl, rfl, hn⟩ := hW.exists_list hg
  have h₁ := movedRank_prod_eq_length_iff.1 hn.symm
  rw [movedSpace_prod_vrefl h₁]
  exact span_mono fun v hv => ⟨hl v hv, subset_span hv⟩

/-- **Meets of noncrossing partitions.** Two elements of `W` below the Coxeter element of a simple
list have a greatest lower bound in the absolute order. -/
theorem IsSimpleList.exists_isGLB (hW : IsReflectionGroup W) (h : IsSimpleList W x l)
    (hx : ∀ v ∈ roots W, ⟪v, x⟫ ≠ 0) {a b : V ≃ₗᵢ[ℝ] V} (ha : a ∈ W) (hal : AbsLE a (coxElt l))
    (hb : b ∈ W) (hbl : AbsLE b (coxElt l)) :
    ∃ d ∈ W, AbsLE d a ∧ AbsLE d b ∧ ∀ e ∈ W, AbsLE e a → AbsLE e b → AbsLE e d := by
  classical
  obtain ⟨la, hla, rfl⟩ := h.exists_coxElt_eq hW hx ha hal
  obtain ⟨lb, hlb, rfl⟩ := h.exists_coxElt_eq hW hx hb hbl
  -- the positive roots in both moved spaces, and a generic vector `u` in their cone
  set S : Set V := {v | v ∈ roots W ∧ v ∈ posCone la ∧ v ∈ posCone lb}
  have := Fintype.ofFinite W
  obtain ⟨u, hu, hu'⟩ := exists_mem_span_nnreal_forall_notMem
    (Finset.univ.filter fun g : W => ∃ v ∈ S, v ∉ movedSpace g.1) (fun g => movedSpace g.1) S
    fun g hg => (Finset.mem_filter.1 hg).2
  have hua : u ∈ posCone la := span_le.2 (show S ⊆ posCone la from fun v hv => hv.2.1) hu
  have hub : u ∈ posCone lb := span_le.2 (show S ⊆ posCone lb from fun v hv => hv.2.2) hu
  -- the decompositions with respect to both elements
  have key : ∀ m k, IsSimpleList W x m → AbsLE (coxElt m) (coxElt l) → IsClusterList W m k →
      IsClusterList W l k := by
    intro m k hm hml hk
    have hcone : ∀ β ∈ k, β ∈ posCone l := fun β hβ => by
      obtain ⟨h₁, h₂⟩ := hk.mem β hβ
      obtain ⟨h₃, h₄⟩ := (hm.mem_posCone_iff h₁).1 h₂
      exact (h.mem_posCone_iff h₁).2 ⟨hml.movedSpace_le h₃, h₄⟩
    refine ⟨fun β hβ => ⟨(hk.mem β hβ).1, hcone β hβ⟩,
      List.Pairwise.imp_of_mem (fun {β γ} hβ hγ h₁ => ?_) hk.pairwise⟩
    have hβ' := hm.mem_movedSpace_of_mem_posCone (hk.mem β hβ).2
    have hγ' := hm.mem_movedSpace_of_mem_posCone (hk.mem γ hγ).2
    rwa [hml.coxForm_eq hβ' hγ', hml.coxForm_eq hγ' hβ'] at h₁
  obtain ⟨k, hk, hku⟩ := hla.exists_isClusterList hx hua
  obtain ⟨k', hk', hku'⟩ := hlb.exists_isClusterList hx hub
  have hul : u ∈ posCone l := by
    refine span_le.2 (fun v hv => ?_) hu
    obtain ⟨h₃, h₄⟩ := (hla.mem_posCone_iff hv.1).1 hv.2.1
    exact (h.mem_posCone_iff hv.1).2 ⟨hal.movedSpace_le h₃, h₄⟩
  have hkk : ∀ β ∈ k, β ∈ k' := h.isClusterList_unique hx hul (key _ _ hla hal hk)
    (key _ _ hlb hbl hk') hku hku'
  obtain ⟨h₁, h₂⟩ := hk.absLE hla
  have hdW : coxElt k ∈ W := W.list_prod_mem fun g hg => by
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hg
    exact (hk.mem v hv).1.2
  have hdl := h₁.trans hal
  have hdb : AbsLE (coxElt k) (coxElt lb) := by
    rw [absLE_iff_movedSpace_le hdl hbl, h₂]
    exact span_le.2 fun β hβ => hlb.mem_movedSpace_of_mem_posCone (hk'.mem β (hkk β hβ)).2
  -- by the choice of `u` all roots of `S` are in the moved space of the product
  have hS : ∀ v ∈ S, v ∈ movedSpace (coxElt k) := by
    by_contra! h₃
    refine hu' ⟨coxElt k, hdW⟩ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h₃⟩) ?_
    rw [h₂]
    exact hku.mem_span
  refine ⟨coxElt k, hdW, h₁, hdb, fun e he hea heb => ?_⟩
  rw [absLE_iff_movedSpace_le (hea.trans hal) hdl, hW.movedSpace_eq_span he, span_le]
  rintro v ⟨hv, hve⟩
  have h₃ := hea.movedSpace_le hve
  have h₄ := heb.movedSpace_le hve
  rcases lt_or_gt_of_ne (hx v hv) with h₅ | h₅
  · have h₆ : 0 < ⟪-v, x⟫ := by
      rw [inner_neg_left]
      linarith
    exact neg_mem_iff.1 (hS (-v) ⟨neg_mem_roots hv,
      (hla.mem_posCone_iff (neg_mem_roots hv)).2 ⟨neg_mem h₃, h₆⟩,
      (hlb.mem_posCone_iff (neg_mem_roots hv)).2 ⟨neg_mem h₄, h₆⟩⟩)
  · exact hS v ⟨hv, (hla.mem_posCone_iff hv).2 ⟨h₃, h₅⟩, (hlb.mem_posCone_iff hv).2 ⟨h₄, h₅⟩⟩

end Meet

/-! ### The lattice -/

variable (W) in
/-- **Coxeter elements**: the products of the reflections of a simple system of a reflection group,
in any order. -/
def IsCoxeterElement (c : V ≃ₗᵢ[ℝ] V) : Prop :=
  ∃ (x : V) (l : List V), (∀ v ∈ roots W, ⟪v, x⟫ ≠ 0) ∧ IsSimpleList W x l ∧
    span ℝ {v | v ∈ l} = span ℝ (roots W) ∧ coxElt l = c

/-- Every finite group of isometries has a Coxeter element of its subgroup generated by reflections.
-/
theorem exists_isCoxeterElement [Finite W] : ∃ c ∈ W, IsCoxeterElement W c := by
  obtain ⟨x, hx⟩ := exists_regular (W := W)
  obtain ⟨l, hl, hs⟩ := exists_isSimpleList hx
  exact ⟨coxElt l, hl.coxElt_mem, x, l, hx, hl, hs, rfl⟩

namespace IsCoxeterElement

theorem mem (h : IsCoxeterElement W c) : c ∈ W := by
  obtain ⟨x, l, -, h, -, rfl⟩ := h
  exact h.coxElt_mem

variable [FiniteDimensional ℝ V]

/-- The moved space of a Coxeter element is the span of the roots. -/
theorem movedSpace_eq (h : IsCoxeterElement W c) : movedSpace c = span ℝ (roots W) := by
  obtain ⟨x, l, -, h, hs, rfl⟩ := h
  rw [h.movedSpace_coxElt, hs]

/-- Every reflection of the group is below every Coxeter element. -/
theorem absLE_vrefl (h : IsCoxeterElement W c) (hv : v ∈ roots W) : AbsLE (vrefl v) c :=
  (absLE_vrefl_iff (ne_zero_of_mem_roots hv)).2 (h.movedSpace_eq ▸ subset_span hv)

variable [Finite W] {c : W}

theorem exists_isGLB (hW : IsReflectionGroup W) (hc : IsCoxeterElement W c.1) (a b : NC W c) :
    ∃ d, IsGLB {a, b} d := by
  obtain ⟨x, l, hx, h, -, hl⟩ := hc
  obtain ⟨d, hd, h₁, h₂, h₃⟩ := h.exists_isGLB hW hx a.2.1
    (by rw [hl]; exact a.absLE) b.2.1 (by rw [hl]; exact b.absLE)
  refine ⟨⟨d, hd, h₁.trans a.absLE⟩, ?_, fun e he => ?_⟩
  · rintro e (rfl | rfl)
    · exact h₁
    · exact h₂
  · exact h₃ e.1 e.2.1 (he (mem_insert _ _)) (he (mem_insert_of_mem _ rfl))

/-- **The noncrossing partitions of a finite reflection group form a lattice**, for every Coxeter
element `c`. (D. Bessis, *The dual braid monoid*, 2003; T. Brady and C. Watt, *Non-crossing
partition lattices in finite real reflection groups*, 2008.) The order is the absolute order. -/
@[instance_reducible]
noncomputable def lattice (hW : IsReflectionGroup W) (hc : IsCoxeterElement W c.1) :
    Lattice (NC W c) where
  __ := (inferInstance : PartialOrder (NC W c))
  inf a b := (hc.exists_isGLB hW a b).choose
  inf_le_left a b := (hc.exists_isGLB hW a b).choose_spec.1 (mem_insert _ _)
  inf_le_right a b := (hc.exists_isGLB hW a b).choose_spec.1 (mem_insert_of_mem _ rfl)
  le_inf a b d h₁ h₂ := (hc.exists_isGLB hW b d).choose_spec.2 (by
    rintro e (rfl | rfl)
    · exact h₁
    · exact h₂)
  sup a b := NC.complInv (hc.exists_isGLB hW (NC.compl a) (NC.compl b)).choose
  le_sup_left a b := by
    have h := (hc.exists_isGLB hW (NC.compl a) (NC.compl b)).choose_spec.1 (mem_insert _ _)
    exact NC.kreweras.le_symm_apply.2 h
  le_sup_right a b := by
    have h := (hc.exists_isGLB hW (NC.compl a) (NC.compl b)).choose_spec.1
      (mem_insert_of_mem _ rfl)
    exact NC.kreweras.le_symm_apply.2 h
  sup_le a b d h₁ h₂ := by
    have h := (hc.exists_isGLB hW (NC.compl a) (NC.compl b)).choose_spec.2 (show NC.compl d ∈
      lowerBounds _ by
      rintro e (rfl | rfl)
      · exact NC.compl_le_compl_iff.2 h₁
      · exact NC.compl_le_compl_iff.2 h₂)
    exact NC.kreweras.symm_apply_le.2 h

end IsCoxeterElement

end TopComb.CoxeterCatalan
