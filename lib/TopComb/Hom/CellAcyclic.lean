module

public import Mathlib.Order.UpperLower.Principal
public import Mathlib.Tactic.LinearCombination
public import TopComb.Hom.CellChains

/-!
# The chains of a product of simplices are acyclic

Let `η` be a cell, a product of simplices. The complex of all faces of `η`, with the augmentation,
is exact: every cycle of positive degree is a boundary, and so is every chain of degree `0` with
augmentation `0`.

The proof contracts one factor at a time. For `m ∈ η v`, inserting `m` in the factor `θ v` of a face
`θ`, with a sign, is a chain homotopy between the identity and the map that replaces the factor `v`
by the vertex `m`.

* `ProductComplex.exists_cellBoundary_eq_of_cellBoundary_eq_zero`,
  `ProductComplex.exists_cellBoundary_eq_of_cellAugmentation_eq_zero`: exactness.
-/

@[expose] public section

open Finset

namespace TopComb.ProductComplex

universe u v

variable {V W : Type u} [Fintype V] [LinearOrder V] [LinearOrder W]

section Insert

variable {η θ : V → NonemptyFinset W} {v : V} {m : W}

/-- The cell with the element `m` inserted in the factor `θ v`. -/
def ins (θ : V → NonemptyFinset W) (v : V) (m : W) : V → NonemptyFinset W :=
  Function.update θ v ⟨insert m (θ v).1, insert_nonempty _ _⟩

/-- The cell with the factor `θ v` replaced by the vertex `m`. -/
def proj (θ : V → NonemptyFinset W) (v : V) (m : W) : V → NonemptyFinset W :=
  Function.update θ v ⟨{m}, singleton_nonempty _⟩

omit [Fintype V] in
theorem coe_ins_self : (ins θ v m v).1 = insert m (θ v).1 := by simp [ins]

omit [Fintype V] in
theorem ins_of_ne {u : V} (hu : u ≠ v) : ins θ v m u = θ u := Function.update_of_ne hu _ _

omit [Fintype V] [LinearOrder W] in
theorem coe_proj_self : (proj θ v m v).1 = {m} := by simp [proj]

omit [Fintype V] [LinearOrder W] in
theorem proj_of_ne {u : V} (hu : u ≠ v) : proj θ v m u = θ u := Function.update_of_ne hu _ _

omit [Fintype V] in
theorem ins_le (hθ : θ ≤ η) (hm : m ∈ (η v).1) : ins θ v m ≤ η := by
  intro u
  rcases eq_or_ne u v with rfl | hu
  · change (ins θ u m u).1 ⊆ _
    rw [coe_ins_self]
    exact insert_subset hm (hθ u)
  · rw [ins_of_ne hu]
    exact hθ u

omit [Fintype V] [LinearOrder W] in
theorem proj_mono (hθ : θ ≤ η) : proj θ v m ≤ proj η v m := by
  intro u
  rcases eq_or_ne u v with rfl | hu
  · change (proj θ u m u).1 ⊆ (proj η u m u).1
    rw [coe_proj_self, coe_proj_self]
  · rw [proj_of_ne hu, proj_of_ne hu]
    exact hθ u

omit [Fintype V] [LinearOrder W] in
theorem proj_le (hm : m ∈ (η v).1) : proj η v m ≤ η := by
  intro u
  rcases eq_or_ne u v with rfl | hu
  · change (proj η u m u).1 ⊆ _
    rw [coe_proj_self]
    exact singleton_subset_iff.2 hm
  · rw [proj_of_ne hu]

omit [Fintype V] [LinearOrder W] in
theorem Iic_proj_le (hm : m ∈ (η v).1) :
    (LowerSet.Iic (proj η v m) : ProductComplex V W) ≤ LowerSet.Iic η :=
  LowerSet.Iic_le.2 (LowerSet.mem_Iic_iff.2 (proj_le hm))

omit [Fintype V] in
theorem one_lt_card_ins (hm : m ∉ (θ v).1) : 1 < #(ins θ v m v).1 := by
  rw [coe_ins_self, card_insert_of_notMem hm]
  have := (θ v).2.card_pos
  omega

theorem mem_facetIndex_ins (hm : m ∉ (θ v).1) :
    (⟨v, m⟩ : Σ _ : V, W) ∈ facetIndex (ins θ v m) :=
  mem_facetIndex.2 ⟨by rw [coe_ins_self]; exact mem_insert_self _ _, one_lt_card_ins hm⟩

omit [Fintype V] in
theorem del_ins (hm : m ∉ (θ v).1) : del (ins θ v m) v m = θ := by
  refine funext fun u => Subtype.ext ?_
  rw [coe_del (one_lt_card_ins hm)]
  split_ifs with hu
  · rw [hu, coe_ins_self, erase_insert hm]
  · rw [ins_of_ne hu]

theorem dim_ins (hm : m ∉ (θ v).1) : dim (ins θ v m) = dim θ + 1 := by
  rw [← dim_del (one_lt_card_ins hm) (mem_facetIndex.1 (mem_facetIndex_ins hm)).1, del_ins hm]

omit [Fintype V] in
theorem ins_del_self (h : 1 < #(θ v).1) (hm : m ∈ (θ v).1) : ins (del θ v m) v m = θ := by
  refine funext fun u => Subtype.ext ?_
  rcases eq_or_ne u v with rfl | hu
  · rw [coe_ins_self, coe_del_self h, insert_erase hm]
  · rw [ins_of_ne hu, del_of_ne hu]

theorem facetSign_mul_self (η : V → NonemptyFinset W) (v : V) (w : W) :
    facetSign η v w * facetSign η v w = 1 := by
  rw [facetSign, ← mul_pow]
  norm_num

/-- The facets of the cell with `m` inserted: the facet `θ`, the facets of `θ` with `m` inserted,
and, if `θ v` is a single vertex, the cell with this vertex replaced by `m`. -/
theorem mem_facetIndex_ins_iff (hm : m ∉ (θ v).1) {q : Σ _ : V, W} (hq : q ≠ ⟨v, m⟩) :
    q ∈ facetIndex (ins θ v m) ↔ q ∈ facetIndex θ ∨ q.1 = v ∧ (θ v).1 = {q.2} := by
  obtain ⟨u, w⟩ := q
  rw [mem_facetIndex, mem_facetIndex]
  dsimp only
  rcases eq_or_ne u v with rfl | hu
  · have hw : w ≠ m := fun h => hq (by rw [h])
    have h₁ := one_lt_card_ins hm
    rw [coe_ins_self] at h₁ ⊢
    simp only [mem_insert, hw, false_or, h₁, and_true, true_and]
    constructor
    · intro h
      rcases Nat.lt_or_ge 1 #(θ u).1 with h' | h'
      · exact Or.inl ⟨h, h'⟩
      · refine Or.inr (eq_singleton_iff_unique_mem.2 ⟨h, fun x hx => ?_⟩)
        exact card_le_one.1 h' _ hx _ h
    · rintro (h | h)
      · exact h.1
      · rw [h]
        exact mem_singleton_self w
  · rw [ins_of_ne hu]
    simp [hu]

omit [Fintype V] in
/-- If `θ v = {x}`, deleting `x` after the insertion of `m` replaces the vertex by `m`. -/
theorem del_ins_eq_proj (hm : m ∉ (θ v).1) {x : W} (hx : (θ v).1 = {x}) :
    del (ins θ v m) v x = proj θ v m := by
  refine funext fun u => Subtype.ext ?_
  rw [coe_del (one_lt_card_ins hm)]
  split_ifs with hu
  · subst hu
    have : m ≠ x := fun h => hm (by rw [hx, h]; exact mem_singleton_self _)
    rw [coe_ins_self, coe_proj_self, hx]
    ext y
    simp only [mem_erase, mem_insert, mem_singleton]
    constructor
    · tauto
    · rintro rfl
      exact ⟨this, Or.inl rfl⟩
  · rw [ins_of_ne hu, proj_of_ne hu]

/-- The two vertices of an edge factor have opposite signs. -/
theorem facetSign_mul_of_card_eq_two {x y : W} (hxy : x ≠ y) (h : (η v).1 = {x, y}) :
    facetSign η v x * facetSign η v y = -1 := by
  wlog hlt : x < y generalizing x y
  · rw [mul_comm]
    exact this hxy.symm (h.trans (pair_comm x y)) (hxy.lt_or_gt.resolve_left hlt)
  have h₁ : #{z ∈ (η v).1 | z < x} = 0 := by
    rw [h, card_eq_zero, filter_eq_empty_iff]
    intro z hz
    rcases mem_insert.1 hz with rfl | hz
    · exact lt_irrefl _
    · rw [mem_singleton.1 hz]
      exact hlt.not_gt
  have h₂ : #{z ∈ (η v).1 | z < y} = 1 := by
    rw [h, card_eq_one]
    refine ⟨x, ?_⟩
    ext z
    rw [mem_filter, mem_insert, mem_singleton, mem_singleton]
    exact ⟨fun h => h.1.resolve_right h.2.ne, fun h => ⟨Or.inl h, h ▸ hlt⟩⟩
  rw [facetSign, facetSign, facetExponent, facetExponent, h₁, h₂, zero_add, pow_add, pow_one,
    mul_comm, mul_assoc, ← mul_pow]
  norm_num

end Insert

section Contraction

variable (R : Type v) [Ring R] (η : V → NonemptyFinset W) (v : V) (m : W) (n : ℕ)

/-- The chain of the cell `θ` with `m` inserted in the factor `v`, with its sign, or `0` if
`m ∈ θ v`. -/
noncomputable def coneCell (θ : V → NonemptyFinset W) : Cell (LowerSet.Iic η) n →₀ R :=
  if m ∈ (θ v).1 then 0 else facetSign (ins θ v m) v m • cellChain R (LowerSet.Iic η) n (ins θ v m)

/-- The chain of the cell `θ` with the factor `v` replaced by `m`, or `0` if `θ v` has more than one
element. -/
noncomputable def projCell (θ : V → NonemptyFinset W) :
    Cell (LowerSet.Iic (proj η v m)) n →₀ R :=
  if #(θ v).1 = 1 then cellChain R (LowerSet.Iic (proj η v m)) n (proj θ v m) else 0

variable {η v m n}

omit [LinearOrder W] in
theorem dim_proj {θ : V → NonemptyFinset W} (h : #(θ v).1 = 1) : dim (proj θ v m) = dim θ := by
  refine sum_congr rfl fun u _ => ?_
  rcases eq_or_ne u v with rfl | hu
  · rw [coe_proj_self, h, card_singleton]
  · rw [proj_of_ne hu]

omit [LinearOrder W] in
theorem cellInclusionLin_projCell (hm : m ∈ (η v).1) {θ : V → NonemptyFinset W}
    (hθ : θ ≤ η) :
    cellInclusionLin R (Iic_proj_le hm) n (projCell R η v m n θ) =
      if #(θ v).1 = 1 then cellChain R (LowerSet.Iic η) n (proj θ v m) else 0 := by
  unfold projCell
  split_ifs with h
  · rw [cellInclusionLin_cellChain]
    exact LowerSet.mem_Iic_iff.2 (proj_mono hθ)
  · exact map_zero _

/-- The boundary of the cone over a cell. -/
theorem cellBoundary_coneCell (hm : m ∈ (η v).1) {θ : V → NonemptyFinset W} (hθ : θ ≤ η)
    (hd : dim θ = n) :
    cellBoundary R (LowerSet.Iic η) n (coneCell R η v m (n + 1) θ) =
      cellChain R (LowerSet.Iic η) n θ -
        (if #(θ v).1 = 1 then cellChain R (LowerSet.Iic η) n (proj θ v m) else 0) -
        ∑ q ∈ facetIndex θ, facetSign θ q.1 q.2 • coneCell R η v m n (del θ q.1 q.2) := by
  by_cases hmθ : m ∈ (θ v).1
  · rw [coneCell, ite_eq_left hmθ, map_zero]
    by_cases hc : #(θ v).1 = 1
    · have hs : (θ v).1 = {m} := by
        obtain ⟨x, hx⟩ := card_eq_one.1 hc
        rw [hx, mem_singleton] at hmθ
        rw [hx, hmθ]
      have hp : proj θ v m = θ := by
        refine funext fun u => Subtype.ext ?_
        rcases eq_or_ne u v with rfl | hu
        · rw [coe_proj_self, hs]
        · rw [proj_of_ne hu]
      rw [ite_eq_left hc, hp, sub_self, zero_sub, sum_eq_zero, neg_zero]
      intro q hq
      rw [mem_facetIndex] at hq
      have : v ≠ q.1 := by
        rintro rfl
        omega
      rw [coneCell, del_of_ne this, ite_eq_left hmθ, smul_zero]
    · have hc' : 1 < #(θ v).1 := lt_of_le_of_ne (θ v).2.card_pos (Ne.symm hc)
      have hp : (⟨v, m⟩ : Σ _ : V, W) ∈ facetIndex θ := mem_facetIndex.2 ⟨hmθ, hc'⟩
      rw [ite_eq_right hc, sub_zero, sum_eq_single_of_mem _ hp]
      · dsimp only
        rw [coneCell, ite_eq_right, ins_del_self hc' hmθ, smul_smul, facetSign_mul_self, one_smul,
          sub_self]
        rw [coe_del_self hc']
        exact notMem_erase _ _
      · intro q hq hne
        rw [coneCell, ite_eq_left, smul_zero]
        by_cases hv : v = q.1
        · subst hv
          rw [coe_del_self hc']
          refine mem_erase.2 ⟨fun h => hne ?_, hmθ⟩
          rw [h]
        · rw [del_of_ne hv]
          exact hmθ
  · have hp := mem_facetIndex_ins hmθ
    rw [coneCell, ite_eq_right hmθ, map_zsmul, cellBoundary_cellChain
      (LowerSet.mem_Iic_iff.2 (ins_le hθ hm)) (by rw [dim_ins hmθ, hd]), ← add_sum_erase _ _ hp,
      smul_add, smul_smul, facetSign_mul_self, one_smul]
    dsimp only
    rw [del_ins hmθ, sub_sub, sub_eq_add_neg, add_right_inj, smul_sum]
    have hsub : facetIndex θ ⊆ (facetIndex (ins θ v m)).erase ⟨v, m⟩ := fun q hq => by
      have hne : q ≠ ⟨v, m⟩ := by
        rintro rfl
        exact hmθ (mem_facetIndex.1 hq).1
      exact mem_erase.2 ⟨hne, (mem_facetIndex_ins_iff hmθ hne).2 (Or.inl hq)⟩
    rw [← sum_sdiff hsub, neg_add]
    congr 1
    · by_cases hc : #(θ v).1 = 1
      · obtain ⟨x, hx⟩ := card_eq_one.1 hc
        have hxm : m ≠ x := fun h => hmθ (by rw [hx, h]; exact mem_singleton_self _)
        have : (facetIndex (ins θ v m)).erase ⟨v, m⟩ \ facetIndex θ = {⟨v, x⟩} := by
          ext q
          rw [mem_sdiff, mem_erase, mem_singleton]
          constructor
          · rintro ⟨⟨hne, hq⟩, hq'⟩
            obtain ⟨h₁, h₂⟩ := ((mem_facetIndex_ins_iff hmθ hne).1 hq).resolve_left hq'
            rw [hx] at h₂
            obtain ⟨a, b⟩ := q
            dsimp only at h₁ h₂
            rw [h₁, singleton_injective h₂]
          · rintro rfl
            have hne : (⟨v, x⟩ : Σ _ : V, W) ≠ ⟨v, m⟩ := fun h => hxm (by cases h; rfl)
            refine ⟨⟨hne, (mem_facetIndex_ins_iff hmθ hne).2 (Or.inr ⟨rfl, hx⟩)⟩, fun h => ?_⟩
            have := (mem_facetIndex.1 h).2
            dsimp only at this
            omega
        rw [this, sum_singleton, ite_eq_left hc]
        dsimp only
        rw [del_ins_eq_proj hmθ hx, smul_smul, facetSign_mul_of_card_eq_two hxm, neg_one_smul]
        rw [coe_ins_self, hx]
      · rw [ite_eq_right hc, neg_zero, sdiff_eq_empty_iff_subset.2, sum_empty]
        intro q hq
        obtain ⟨hne, hq⟩ := mem_erase.1 hq
        refine ((mem_facetIndex_ins_iff hmθ hne).1 hq).resolve_right fun h => hc ?_
        rw [h.2, card_singleton]
    · rw [← sum_neg_distrib]
      refine sum_congr rfl fun q hq => ?_
      have hq' : q ∈ facetIndex (del (ins θ v m) v m) := by rwa [del_ins hmθ]
      have h₁ := facetSign_mul_comm hp hq'
      have h₂ := del_comm hp hq'
      have h₃ := (mem_facetIndex_del_symm hp hq').2.2
      dsimp only at h₁ h₂ h₃
      rw [del_ins hmθ] at h₁ h₂
      have h₄ : m ∉ (del θ q.1 q.2 v).1 := fun h => hmθ (del_le θ q.1 q.2 v h)
      have h₅ : ins (del θ q.1 q.2) v m = del (ins θ v m) q.1 q.2 := by
        rw [h₂, ins_del_self (mem_facetIndex.1 h₃).2 (mem_facetIndex.1 h₃).1]
      rw [coneCell, ite_eq_right h₄, h₅, smul_smul, smul_smul, ← neg_smul]
      congr 1
      have h₆ := facetSign_mul_self (ins θ v m) v m
      have h₇ := facetSign_mul_self (del (ins θ v m) q.1 q.2) v m
      linear_combination
        facetSign (ins θ v m) v m * facetSign (del (ins θ v m) q.1 q.2) v m * h₁ -
          facetSign θ q.1 q.2 * facetSign (del (ins θ v m) q.1 q.2) v m * h₆ -
          facetSign (ins θ v m) v m * facetSign (ins θ v m) q.1 q.2 * h₇

variable (η v m n)

/-- The contraction of the factor `v` to the vertex `m`, on chains. -/
noncomputable def coneLin :
    (Cell (LowerSet.Iic η) n →₀ R) →ₗ[R] (Cell (LowerSet.Iic η) (n + 1) →₀ R) :=
  Finsupp.linearCombination R fun θ => coneCell R η v m (n + 1) θ.1

/-- The projection of the factor `v` to the vertex `m`, on chains. -/
noncomputable def projLin :
    (Cell (LowerSet.Iic η) n →₀ R) →ₗ[R] (Cell (LowerSet.Iic (proj η v m)) n →₀ R) :=
  Finsupp.linearCombination R fun θ => projCell R η v m n θ.1

variable {η v m n}

theorem coneLin_cellChain {θ : V → NonemptyFinset W} (hθ : θ ≤ η) (hd : dim θ = n) :
    coneLin R η v m n (cellChain R (LowerSet.Iic η) n θ) = coneCell R η v m (n + 1) θ := by
  rw [cellChain_of_mem (LowerSet.mem_Iic_iff.2 hθ) hd, coneLin, Finsupp.linearCombination_single,
    one_smul]

/-- The contraction is a chain homotopy from the identity to the projection. -/
theorem cellBoundary_coneLin (hm : m ∈ (η v).1) (x : Cell (LowerSet.Iic η) (n + 1) →₀ R) :
    cellBoundary R (LowerSet.Iic η) (n + 1) (coneLin R η v m (n + 1) x) =
      x - cellInclusionLin R (Iic_proj_le hm) (n + 1) (projLin R η v m (n + 1) x) -
        coneLin R η v m n (cellBoundary R (LowerSet.Iic η) n x) := by
  suffices h : cellBoundary R (LowerSet.Iic η) (n + 1) ∘ₗ coneLin R η v m (n + 1) =
      LinearMap.id - cellInclusionLin R (Iic_proj_le hm) (n + 1) ∘ₗ
        projLin R η v m (n + 1) - coneLin R η v m n ∘ₗ cellBoundary R (LowerSet.Iic η) n from
    LinearMap.congr_fun h x
  refine cellChains_ext fun θ => ?_
  have hθ := LowerSet.mem_Iic_iff.1 θ.2.1
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply]
  rw [coneLin, projLin, Finsupp.linearCombination_single, Finsupp.linearCombination_single,
    one_smul, one_smul, cellInclusionLin_projCell R hm hθ,
    cellBoundary_coneCell R hm hθ θ.2.2, cellChain_coe, cellBoundary_single, map_sum]
  congr 1
  refine sum_congr rfl fun q hq => ?_
  have := dim_del (mem_facetIndex.1 hq).2 (mem_facetIndex.1 hq).1
  have := θ.2.2
  rw [map_zsmul, coneLin_cellChain R ((del_le _ _ _).trans hθ) (by omega)]

theorem cellBoundary_coneLin_zero (hm : m ∈ (η v).1) (x : Cell (LowerSet.Iic η) 0 →₀ R) :
    cellBoundary R (LowerSet.Iic η) 0 (coneLin R η v m 0 x) =
      x - cellInclusionLin R (Iic_proj_le hm) 0 (projLin R η v m 0 x) := by
  suffices h : cellBoundary R (LowerSet.Iic η) 0 ∘ₗ coneLin R η v m 0 =
      LinearMap.id - cellInclusionLin R (Iic_proj_le hm) 0 ∘ₗ
        projLin R η v m 0 from LinearMap.congr_fun h x
  refine cellChains_ext fun θ => ?_
  have hθ := LowerSet.mem_Iic_iff.1 θ.2.1
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply]
  rw [coneLin, projLin, Finsupp.linearCombination_single, Finsupp.linearCombination_single,
    one_smul, one_smul, cellInclusionLin_projCell R hm hθ,
    cellBoundary_coneCell R hm hθ θ.2.2, cellChain_coe, sum_eq_zero, sub_zero]
  intro q hq
  have := dim_del (mem_facetIndex.1 hq).2 (mem_facetIndex.1 hq).1
  have := θ.2.2
  omega

end Contraction

section Exact

variable {R : Type v} [Ring R]

omit [LinearOrder V] [LinearOrder W] in
/-- A cell of positive dimension has a factor with two elements. -/
theorem exists_one_lt_card {η : V → NonemptyFinset W} (h : dim η ≠ 0) :
    ∃ v, 1 < #(η v).1 := by
  by_contra! h'
  exact h (sum_eq_zero fun v _ => Nat.sub_eq_zero_of_le (h' v))

omit [LinearOrder W] in
theorem dim_proj_lt {η : V → NonemptyFinset W} {v : V} {m : W} (hv : 1 < #(η v).1)
    (hm : m ∈ (η v).1) : dim (proj η v m) < dim η := by
  refine dim_strictMono (lt_of_le_of_ne (proj_le hm) fun h => ?_)
  have := congrArg (fun θ => #(θ v).1) h
  simp only [coe_proj_self, card_singleton] at this
  omega

/-- **Exactness in positive degrees**: in the complex of all faces of `η`, every cycle of positive
degree is a boundary. -/
theorem exists_cellBoundary_eq_of_cellBoundary_eq_zero (η : V → NonemptyFinset W) (n : ℕ)
    (x : Cell (LowerSet.Iic η) (n + 1) →₀ R) (hx : cellBoundary R (LowerSet.Iic η) n x = 0) :
    ∃ y, cellBoundary R (LowerSet.Iic η) (n + 1) y = x := by
  induction h : dim η using Nat.strong_induction_on generalizing η with
  | _ d ih =>
  subst h
  by_cases hd : dim η = 0
  · have : IsEmpty (Cell (LowerSet.Iic η) (n + 1)) := ⟨fun θ => by
      have h₁ := dim_mono (LowerSet.mem_Iic_iff.1 θ.2.1)
      have h₂ := θ.2.2
      omega⟩
    exact ⟨0, Subsingleton.elim _ _⟩
  · obtain ⟨v, hv⟩ := exists_one_lt_card hd
    obtain ⟨m, hm⟩ := (η v).2
    have h₁ := cellBoundary_coneLin R hm x
    rw [hx, map_zero, sub_zero] at h₁
    have h₂ := congrArg (cellBoundary R (LowerSet.Iic η) n) h₁
    rw [cellBoundary_cellBoundary, map_sub, hx, zero_sub, eq_comm, neg_eq_zero,
      cellInclusionLin_cellBoundary] at h₂
    obtain ⟨y, hy⟩ := ih _ (dim_proj_lt hv hm) (proj η v m) _
      (cellInclusionLin_injective _ _ (h₂.trans (map_zero _).symm)) rfl
    refine ⟨coneLin R η v m (n + 1) x + cellInclusionLin R (Iic_proj_le hm) _ y, ?_⟩
    rw [map_add, cellInclusionLin_cellBoundary, hy, h₁, sub_add_cancel]

/-- **Exactness in degree `0`**: in the complex of all faces of `η`, every chain of degree `0` with
augmentation `0` is a boundary. -/
theorem exists_cellBoundary_eq_of_cellAugmentation_eq_zero (η : V → NonemptyFinset W)
    (x : Cell (LowerSet.Iic η) 0 →₀ R) (hx : cellAugmentation R (LowerSet.Iic η) x = 0) :
    ∃ y, cellBoundary R (LowerSet.Iic η) 0 y = x := by
  induction h : dim η using Nat.strong_induction_on generalizing η with
  | _ d ih =>
  subst h
  by_cases hd : dim η = 0
  · have huniq : ∀ θ : Cell (LowerSet.Iic η) 0, θ = ⟨η, LowerSet.mem_Iic_iff.2 le_rfl, hd⟩ :=
      fun θ => Subtype.ext <| (LowerSet.mem_Iic_iff.1 θ.2.1).eq_or_lt.resolve_right fun hlt => by
        have := dim_strictMono hlt
        omega
    refine ⟨0, ?_⟩
    rw [map_zero, eq_comm]
    ext θ
    have h₁ : x = Finsupp.single ⟨η, LowerSet.mem_Iic_iff.2 le_rfl, hd⟩ (x θ) := by
      ext θ'
      rw [huniq θ', huniq θ, Finsupp.single_eq_same]
    rw [h₁, cellAugmentation_single] at hx
    exact hx
  · obtain ⟨v, hv⟩ := exists_one_lt_card hd
    obtain ⟨m, hm⟩ := (η v).2
    have h₁ := cellBoundary_coneLin_zero R hm x
    have h₂ := congrArg (cellAugmentation R (LowerSet.Iic η)) h₁
    rw [cellAugmentation_cellBoundary, map_sub, hx, zero_sub, eq_comm, neg_eq_zero,
      cellAugmentation_cellInclusionLin] at h₂
    obtain ⟨y, hy⟩ := ih _ (dim_proj_lt hv hm) (proj η v m) _ h₂ rfl
    refine ⟨coneLin R η v m 0 x + cellInclusionLin R (Iic_proj_le hm) _ y, ?_⟩
    rw [map_add, cellInclusionLin_cellBoundary, hy, h₁, sub_add_cancel]

end Exact

end TopComb.ProductComplex
