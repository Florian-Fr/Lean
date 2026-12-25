module

public import TopComb.ConfigurationCells.Rays
public import TopComb.ConfigurationCells.TypeTrees

@[expose] public section

/-!
# Incidence numbers and trees

Let `l` and `a` be types of cells of the space of unordered configurations of `N + 1` points of
`ℝ^d` with `codim a = codim l + 1`.

* `mem_rayPerms_iff_gapLevel`: a permutation `σ` belongs to `rayPerms l a` if and only if two points
  that are separated in `a` on level `r` are separated in `l`, after renumbering, on a lower level,
  or on level `r` and in the same order;
* `card_rayPerms`: the number of elements of `rayPerms l a` is the multiplicity of the tree of `l`
  in the boundary of the tree of `a`.
-/

noncomputable section

namespace TopComb.ConfigurationCells

open CellTree

variable {d N : ℕ} {a l : Fin N → Fin d} {x : Tuple d N}

/-! ### Coordinates of the points of a cell -/

theorem lt_of_gapLevel (hx : x ∈ chart a) {i j : Fin (N + 1)} {r : Fin d}
    (h : GapLevel a i j r) : x i r < x j r := by
  obtain ⟨-, ⟨k, h₁, h₂, h₃⟩, h₄⟩ := h
  obtain rfl : a k = r := Fin.ext h₃
  exact hx i j k h₁ h₂ h₄

theorem eq_of_gapLevel (hx : x ∈ cell l) {i j : Fin (N + 1)} {r : ℕ} (h : GapLevel l i j r)
    {c : Fin d} (hc : c.1 < r) : x i c = x j c := by
  obtain ⟨hij, -, h⟩ := h
  obtain ⟨j, hj⟩ := j
  change i.1 < j at hij
  have key (m : ℕ) (hm : i.1 ≤ m) (hmj : m ≤ j) :
      x i c = x ⟨m, by omega⟩ c := by
    induction m, hm using Nat.le_induction with
    | base => rfl
    | succ m hm ih =>
      exact (ih (by omega)).trans ((hx ⟨m, by omega⟩).1 c
        (Fin.lt_def.mpr (hc.trans_le (h ⟨m, by omega⟩ hm hmj))))
  exact key j hij.le le_rfl

/-- The number of the gaps before the point `i` whose level is at most `c`. -/
def gapsBefore (l : Fin N → Fin d) (c : ℕ) (i : Fin (N + 1)) : ℕ :=
  ∑ k : Fin N, if k.1 < i.1 ∧ (l k).1 ≤ c then 1 else 0

theorem gapsBefore_le (l : Fin N → Fin d) (c : ℕ) (i : Fin (N + 1)) : gapsBefore l c i ≤ N := by
  refine (Finset.sum_le_card_nsmul _ _ 1 fun k _ ↦ ?_).trans (by simp)
  split_ifs <;> omega

theorem gapsBefore_eq {i j : Fin (N + 1)} {r c : ℕ} (h : GapLevel l i j r) (hc : c < r) :
    gapsBefore l c i = gapsBefore l c j := by
  refine Finset.sum_congr rfl fun k _ ↦ if_congr ?_ rfl rfl
  have h₁ := h.2.2 k
  have h₂ : i.1 < j.1 := h.1
  constructor <;> rintro ⟨h₃, h₄⟩ <;> refine ⟨?_, h₄⟩ <;> by_contra h₅
  · omega
  · have := h₁ (by omega) h₃
    omega

theorem gapsBefore_lt {i j : Fin (N + 1)} {r c : ℕ} (h : GapLevel l i j r) (hc : r ≤ c) :
    gapsBefore l c i < gapsBefore l c j := by
  obtain ⟨hij, ⟨k, h₁, h₂, h₃⟩, -⟩ := h
  have hij : i.1 < j.1 := hij
  refine Finset.sum_lt_sum (fun k _ ↦ ?_) ⟨k, Finset.mem_univ k, ?_⟩
  · split_ifs <;> omega
  · rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    exact Nat.one_pos

/-- The permutations of `rayPerms l a` in terms of the levels of the gaps. -/
theorem mem_rayPerms_iff_gapLevel {σ : Equiv.Perm (Fin (N + 1))} : σ ∈ rayPerms l a ↔
    ∀ i j r, GapLevel a i j r → GapLevel l (σ.symm i) (σ.symm j) r ∨
      ∃ r' < r, GapLevel l (σ.symm i) (σ.symm j) r' ∨ GapLevel l (σ.symm j) (σ.symm i) r' := by
  constructor
  · intro hσ i j r h
    obtain ⟨x, hx, hxσ⟩ := mem_rayPerms.mp hσ
    obtain ⟨k, -, -, hk⟩ := h.2.1
    obtain ⟨r, rfl⟩ : ∃ r' : Fin d, r'.1 = r := ⟨a k, hk⟩
    have h₁ := lt_of_gapLevel hx h
    have h₂ (i) : (x ∘ σ) (σ.symm i) = x i := congrArg x (σ.apply_symm_apply i)
    rcases lt_trichotomy (σ.symm i) (σ.symm j) with hij | hij | hij
    · obtain ⟨m, hm⟩ := exists_gapLevel l hij
      rcases lt_trichotomy m r.1 with hr | rfl | hr
      · exact .inr ⟨m, hr, .inl hm⟩
      · exact .inl hm
      · have := eq_of_gapLevel hxσ hm hr
        rw [h₂, h₂] at this
        exact absurd this h₁.ne
    · exact absurd (σ.symm.injective hij) h.1.ne
    · obtain ⟨m, hm⟩ := exists_gapLevel l hij
      rcases lt_trichotomy m r.1 with hr | rfl | hr
      · exact .inr ⟨m, hr, .inr hm⟩
      · have := lt_of_gapLevel (cell_subset_chart l hxσ) hm
        rw [h₂, h₂] at this
        exact absurd this h₁.not_gt
      · have := eq_of_gapLevel hxσ hm hr
        rw [h₂, h₂] at this
        exact absurd this h₁.ne'
  · intro h
    -- the coordinates count gaps; those of `a` are more important than those of `l`
    let y (i : Fin (N + 1)) (c : ℕ) : ℕ :=
      (N + 1) * gapsBefore a c i + gapsBefore l c (σ.symm i)
    have hlt {i j : Fin (N + 1)} {c : ℕ} (h : gapsBefore a c i < gapsBefore a c j) :
        y i c < y j c := by
      have h₁ := gapsBefore_le l c (σ.symm i)
      have h₂ := Nat.mul_le_mul_left (N + 1) (Nat.succ_le_of_lt h)
      rw [Nat.mul_succ] at h₂
      change _ + _ < _ + _
      omega
    refine mem_rayPerms.mpr ⟨fun i ↦ WithLp.toLp 2 fun c ↦ (y i c : ℝ), fun i j k h₁ h₂ h₃ ↦ ?_,
      fun k ↦ ?_⟩
    · have hk : GapLevel a i j (a k) := ⟨Fin.lt_def.mpr (h₁.trans_lt h₂), ⟨k, h₁, h₂, rfl⟩, h₃⟩
      exact Nat.cast_lt.mpr (hlt (gapsBefore_lt hk le_rfl))
    · have hk : GapLevel l k.castSucc k.succ (l k) := by
        refine ⟨Fin.castSucc_lt_succ, ⟨k, le_rfl, Nat.lt_succ_self _, rfl⟩, fun k' h₁ h₂ ↦ ?_⟩
        obtain rfl : k' = k := Fin.ext (by
          simp only [Fin.val_castSucc, Fin.val_succ] at h₁ h₂
          omega)
        exact le_rfl
      have hs (i) : σ.symm (σ i) = i := σ.symm_apply_apply i
      -- the level that separates the two points in `a`
      obtain ⟨r, hr⟩ : ∃ r, GapLevel a (σ k.castSucc) (σ k.succ) r ∨
          GapLevel a (σ k.succ) (σ k.castSucc) r := by
        rcases lt_or_gt_of_ne (σ.injective.ne (Fin.castSucc_lt_succ (i := k)).ne) with h | h
        · exact (exists_gapLevel a h).imp fun _ ↦ .inl
        · exact (exists_gapLevel a h).imp fun _ ↦ .inr
      have huniq {r'} (h : GapLevel l k.castSucc k.succ r') : r' = l k := by
        obtain ⟨k', h₁, h₂, h₃⟩ := h.2.1
        obtain rfl : k' = k := Fin.ext (by
          simp only [Fin.val_castSucc, Fin.val_succ] at h₁ h₂
          omega)
        exact h₃.symm
      have hnot {r'} : ¬ GapLevel l k.succ k.castSucc r' := fun h ↦
        absurd h.1 (Fin.castSucc_lt_succ (i := k)).not_gt
      have hle : (l k).1 < r ∨ (l k).1 = r ∧ GapLevel a (σ k.castSucc) (σ k.succ) r := by
        rcases hr with hr | hr <;> have h' := h _ _ _ hr <;> rw [hs, hs] at h'
        · rcases h' with h' | ⟨r', hr', h' | h'⟩
          · exact .inr ⟨(huniq h').symm, hr⟩
          · exact .inl (huniq h' ▸ hr')
          · exact absurd h' hnot
        · rcases h' with h' | ⟨r', hr', h' | h'⟩
          · exact absurd h' hnot
          · exact absurd h' hnot
          · exact .inl (huniq h' ▸ hr')
      have heq {c : ℕ} (hc : c < r) : gapsBefore a c (σ k.castSucc) = gapsBefore a c (σ k.succ) :=
        hr.elim (fun hr ↦ gapsBefore_eq hr hc) fun hr ↦ (gapsBefore_eq hr hc).symm
      refine ⟨fun c hc ↦ congrArg (Nat.cast (R := ℝ)) ?_, Nat.cast_lt.mpr ?_⟩
      · change _ + _ = _ + _
        rw [heq (by have := Fin.lt_def.mp hc; omega), hs, hs, gapsBefore_eq hk hc]
      · rcases hle with hr' | ⟨hr', hr⟩
        · change _ + _ < _ + _
          rw [heq hr', hs, hs]
          exact Nat.add_lt_add_left (gapsBefore_lt hk le_rfl) _
        · exact hlt (gapsBefore_lt hr hr'.ge)

/-! ### The multiplicity in the boundary -/

/-- The tree of a type without labels. -/
def shape (l : Fin N → Fin d) : CellTree Unit d := treeOf l fun _ ↦ ()

theorem mem_rayPerms_iff_mem_boundary (h : codim a = codim l + 1)
    {σ : Equiv.Perm (Fin (N + 1))} :
    σ ∈ rayPerms l a ↔ treeOf l σ ∈ boundary (treeOf a id) := by
  have h₁ := dim_treeOf_add_codim l σ
  have h₂ := dim_treeOf_add_codim a (id : Fin (N + 1) → Fin (N + 1))
  have hn : (List.ofFn (id : Fin (N + 1) → Fin (N + 1))).Nodup :=
    List.nodup_ofFn.mpr Function.injective_id
  have hp : (labels (treeOf l σ)).Perm (labels (treeOf a id)) := by
    rw [labels_treeOf, labels_treeOf]
    refine (List.perm_ext_iff_of_nodup (List.nodup_ofFn.mpr σ.injective) hn).mpr fun i ↦ ?_
    exact ⟨fun _ ↦ List.mem_ofFn.mpr ⟨i, rfl⟩, fun _ ↦ List.mem_ofFn.mpr (σ.surjective i)⟩
  have hr (i j r) : Rel (treeOf l σ) i j r ↔ GapLevel l (σ.symm i) (σ.symm j) r := by
    have := rel_treeOf_iff (l := l) σ.injective (i := σ.symm i) (j := σ.symm j) (r := r)
    rwa [σ.apply_symm_apply, σ.apply_symm_apply] at this
  rw [mem_rayPerms_iff_gapLevel, mem_boundary_iff (isFull_treeOf l σ) (isFull_treeOf a id)
    (by rwa [labels_treeOf]) hp (by omega)]
  refine forall₃_congr fun i j r ↦ imp_congr
    (rel_treeOf_iff (l := a) Function.injective_id).symm ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases h with h | ⟨r', hr', h | h⟩
    · exact .of_rel ((hr i j r).mpr h)
    · exact (((hr i j r').mpr h).low_of_lt hr').1
    · exact (((hr j i r').mpr h).low_of_lt hr').2
  · simpa only [hr] using h.exists_rel

open Classical in
/-- **Incidence numbers and trees.** For `codim a = codim l + 1` the number of elements of
`rayPerms l a` is the multiplicity of the tree of `l` in the boundary of the tree of `a`. -/
theorem card_rayPerms (h : codim a = codim l + 1) :
    (rayPerms l a).card = (boundary (shape a)).count (shape l) := by
  have hn : (labels (treeOf a (id : Fin (N + 1) → Fin (N + 1)))).Nodup := by
    rw [labels_treeOf]
    exact List.nodup_ofFn.mpr Function.injective_id
  have hs (l : Fin N → Fin d) (p : Fin (N + 1) → Fin (N + 1)) :
      map (fun _ ↦ ()) (treeOf l p) = shape l := map_treeOf _ l p
  rw [← hs a id, map_boundary, List.count, List.countP_map, List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup ((nodup_boundary hn (isFull_treeOf a id)).filter _)]
  refine Finset.card_bij (fun σ _ ↦ treeOf l σ) (fun σ hσ ↦ ?_) (fun σ _ τ _ h ↦ ?_) fun t ht ↦ ?_
  · simp only [List.mem_toFinset, List.mem_filter, Function.comp_apply, beq_iff_eq]
    exact ⟨(mem_rayPerms_iff_mem_boundary h).mp hσ, hs l σ⟩
  · exact Equiv.coe_fn_injective (eq_of_treeOf_eq h).2
  · simp only [List.mem_toFinset, List.mem_filter, Function.comp_apply, beq_iff_eq] at ht
    obtain ⟨ht, hl⟩ := ht
    have hp := perm_of_mem_boundary ht
    obtain ⟨l', p, rfl⟩ := exists_treeOf_eq (N := N)
      (isFull_of_mem_boundary ht (isFull_treeOf a id)) (by rw [hp.length_eq, labels_treeOf]; simp)
    rw [hs] at hl
    obtain rfl := (eq_of_treeOf_eq hl).1
    have hinj : Function.Injective p := by
      rw [← List.nodup_ofFn, ← labels_treeOf l' p]
      exact hp.nodup_iff.mpr hn
    let σ := Equiv.ofBijective p (Finite.injective_iff_bijective.mp hinj)
    exact ⟨σ, (mem_rayPerms_iff_mem_boundary h).mpr ht, rfl⟩

end TopComb.ConfigurationCells
