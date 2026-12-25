module

public import TopComb.ConfigurationCells.CellBetti

@[expose] public section

/-!
# Adding a point to an unordered configuration

For `d ≥ 1` the map `stabilize d n : F(ℝ^d, n)/𝔖_n → F(ℝ^d, n + 1)/𝔖_{n+1}` adds a point whose first
coordinate is larger than those of the given points and whose other coordinates are zero. It maps
the cell and the chart of `l` to the cell and the chart of `extend l`, the map `l` followed by `0`
(`stabilize_mem_cellSet`, `stabilize_mem_chartSet`). So it maps the union `X_j` of the charts of
codimension at most `j` to the corresponding union, and the pull-back of the class of a cell is the
class of the cell `l` if the given cell is `extend l`, and zero otherwise
(`pull_stabilizeUpTo_cellClassMap`).
-/

noncomputable section

namespace TopComb.ConfigurationCells

open Module Topology Metric
open TopComb.Height (F R H)
open TopComb.Geometry (Vec Conf UnorderedEuclidean)
open TopComb.Postnikov (pull pull_comp pull_id)

variable {d N : ℕ} [NeZero d] {l : Fin N → Fin d} {i j : ℕ}

/-! ### The map -/

/-- The new point. -/
def newPoint {n : ℕ} (x : Fin n → Vec d) : Vec d :=
  WithLp.toLp 2 fun m ↦ if m = 0 then 1 + ∑ i, |x i 0| else 0

theorem lt_newPoint {n : ℕ} (x : Fin n → Vec d) (i : Fin n) : x i 0 < newPoint x 0 := by
  have h₁ := Finset.single_le_sum (f := fun i ↦ |x i 0|) (fun _ _ ↦ abs_nonneg _)
    (Finset.mem_univ i)
  have h₂ := le_abs_self (x i 0)
  change x i 0 < if (0 : Fin d) = 0 then 1 + ∑ i, |x i 0| else 0
  rw [ite_eq_left rfl]
  linarith

theorem continuous_newPoint {n : ℕ} : Continuous (newPoint (d := d) (n := n)) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun m ↦ ?_)
  split_ifs <;> fun_prop

/-- Add the new point as the last one. -/
def addPoint {n : ℕ} (x : Fin n → Vec d) : Fin (n + 1) → Vec d := Fin.snoc x (newPoint x)

@[simp] theorem addPoint_castSucc {n : ℕ} (x : Fin n → Vec d) (i : Fin n) :
    addPoint x i.castSucc = x i := Fin.snoc_castSucc (α := fun _ ↦ Vec d) _ _ _

@[simp] theorem addPoint_last {n : ℕ} (x : Fin n → Vec d) :
    addPoint x (Fin.last n) = newPoint x := Fin.snoc_last (α := fun _ ↦ Vec d) _ _

/-- Add a point to an ordered configuration. -/
def addPointConf (d n : ℕ) [NeZero d] : C(Conf d n, Conf d (n + 1)) :=
  ⟨fun x ↦ ⟨addPoint x.1, by
    intro i j h
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => rfl
      | cast j =>
        rw [addPoint_last, addPoint_castSucc] at h
        exact absurd (h ▸ lt_newPoint x.1 j) (lt_irrefl _)
    | cast i =>
      induction j using Fin.lastCases with
      | last =>
        rw [addPoint_last, addPoint_castSucc] at h
        exact absurd (h ▸ lt_newPoint x.1 i) (lt_irrefl _)
      | cast j =>
        rw [addPoint_castSucc, addPoint_castSucc] at h
        rw [x.2 h]⟩, by
    refine Continuous.subtype_mk (continuous_pi fun i ↦ ?_) _
    induction i using Fin.lastCases with
    | last =>
      simp only [addPoint_last]
      exact continuous_newPoint.comp continuous_subtype_val
    | cast i =>
      simp only [addPoint_castSucc]
      exact (continuous_apply i).comp continuous_subtype_val⟩

/-- **The stabilization map** `F(ℝ^d, n)/𝔖_n → F(ℝ^d, n + 1)/𝔖_{n+1}`, which adds a point with a
large first coordinate. -/
def stabilize (d n : ℕ) [NeZero d] : C(UnorderedEuclidean d n, UnorderedEuclidean d (n + 1)) where
  toFun := Quotient.map (addPointConf d n) fun x y ⟨σ, hσ⟩ ↦ by
    let τ : Equiv.Perm (Fin (n + 1)) :=
      (finSuccEquivLast.trans (Equiv.optionCongr σ)).trans finSuccEquivLast.symm
    refine ⟨τ, ?_⟩
    have hx : x.1 = y.1 ∘ σ.symm := congrArg Subtype.val hσ.symm
    have hn : newPoint x.1 = newPoint y.1 := by
      rw [hx, newPoint, newPoint]
      refine congrArg (WithLp.toLp 2) (funext fun m ↦ ?_)
      rw [← Equiv.sum_comp σ.symm fun i ↦ |y.1 i 0|]
      rfl
    refine Subtype.ext (funext fun i ↦ ?_)
    change addPoint y.1 (τ.symm i) = addPoint x.1 i
    induction i using Fin.lastCases with
    | last => simp [τ, hn, show (Equiv.optionCongr σ).symm none = none from rfl]
    | cast i => simp [τ, hx, show (Equiv.optionCongr σ).symm (some i) = some (σ.symm i) from rfl]
  continuous_toFun := (addPointConf d n).continuous.quotient_map' _

theorem stabilize_proj (p : Conf d (N + 1)) :
    stabilize d (N + 1) (proj d N p) = proj d (N + 1) (addPointConf d (N + 1) p) := rfl

/-! ### Cells and charts -/

/-- The type of the cell with the additional point. -/
def extend (l : Fin N → Fin d) : Fin (N + 1) → Fin d := Fin.snoc l 0

@[simp] theorem extend_castSucc (l : Fin N → Fin d) (k : Fin N) : extend l k.castSucc = l k :=
  Fin.snoc_castSucc (α := fun _ ↦ Fin d) _ _ _

@[simp] theorem extend_last (l : Fin N → Fin d) : extend l (Fin.last N) = 0 :=
  Fin.snoc_last (α := fun _ ↦ Fin d) _ _

theorem extend_injective : Function.Injective (extend (d := d) (N := N)) := fun l m h ↦
  funext fun k ↦ by rw [← extend_castSucc l, h, extend_castSucc]

theorem codim_extend (l : Fin N → Fin d) : codim (extend l) = codim l := by
  simp [codim, Fin.sum_univ_castSucc]

theorem addPoint_mem_chart {x : Tuple d N} (hx : x ∈ chart l) :
    addPoint x ∈ chart (N := N + 1) (extend l) := by
  intro i j k h₁ h₂ h₃
  induction i using Fin.lastCases with
  | last =>
    have := j.2
    rw [Fin.val_last] at h₁
    omega
  | cast i =>
    induction j using Fin.lastCases with
    | last =>
      have hk : extend l k = 0 := le_antisymm (extend_last l ▸ h₃ (Fin.last N) (by
        rw [Fin.val_last, Fin.val_castSucc]
        omega) (by simp)) (Fin.zero_le _)
      rw [hk, addPoint_last, addPoint_castSucc]
      exact lt_newPoint x i
    | cast j =>
      induction k using Fin.lastCases with
      | last =>
        rw [Fin.val_last, Fin.val_castSucc] at h₂
        omega
      | cast k =>
        rw [extend_castSucc, addPoint_castSucc, addPoint_castSucc]
        refine hx i j k h₁ h₂ fun k' h₄ h₅ ↦ ?_
        have := h₃ k'.castSucc h₄ h₅
        rwa [extend_castSucc, extend_castSucc] at this

theorem addPoint_mem_cell {x : Tuple d N} (hx : x ∈ cell l) :
    addPoint x ∈ cell (N := N + 1) (extend l) := by
  intro k
  induction k using Fin.lastCases with
  | last =>
    rw [extend_last, Fin.succ_last, addPoint_last, addPoint_castSucc]
    exact ⟨fun m hm ↦ absurd hm (not_lt.mpr (Fin.zero_le m)), lt_newPoint x _⟩
  | cast k =>
    rw [extend_castSucc, Fin.succ_castSucc, addPoint_castSucc, addPoint_castSucc]
    exact hx k

theorem stabilize_mem_chartSet {z : UnorderedEuclidean d (N + 1)} (hz : z ∈ chartSet l) :
    stabilize d (N + 1) z ∈ chartSet (N := N + 1) (extend l) := by
  obtain ⟨p, hp, rfl⟩ := hz
  exact ⟨_, addPoint_mem_chart hp, (stabilize_proj p).symm⟩

theorem stabilize_mem_cellSet {z : UnorderedEuclidean d (N + 1)} (hz : z ∈ cellSet l) :
    stabilize d (N + 1) z ∈ cellSet (N := N + 1) (extend l) := by
  obtain ⟨p, hp, rfl⟩ := hz
  exact ⟨_, addPoint_mem_cell hp, (stabilize_proj p).symm⟩

/-- A configuration is mapped to the cell of `l'` only if `l' = extend l` for its type `l`. -/
theorem exists_eq_extend {z : UnorderedEuclidean d (N + 1)} {l' : Fin (N + 1) → Fin d}
    (h : stabilize d (N + 1) z ∈ cellSet l') : ∃ l, l' = extend l ∧ z ∈ cellSet l := by
  obtain ⟨l, hl⟩ := exists_mem_cellSet z
  obtain ⟨p, hp, h₁⟩ := h
  obtain ⟨q, hq, h₂⟩ := stabilize_mem_cellSet hl
  exact ⟨l, eq_of_mem_cell hp hq (h₁.trans h₂.symm), hl⟩

/-- The stabilization map on the unions of the charts of codimension at most `j`. -/
def stabilizeUpTo (d N j : ℕ) [NeZero d] :
    C(chartUnion (upTo d N j), chartUnion (upTo d (N + 1) j)) :=
  ⟨fun z ↦ ⟨stabilize d (N + 1) z.1, by
    obtain ⟨l, hl, h⟩ := mem_chartUnion.mp z.2
    exact mem_chartUnion.mpr ⟨extend l, mem_upTo.mpr (codim_extend l ▸ mem_upTo.mp hl),
      stabilize_mem_chartSet h⟩⟩,
    ((stabilize d (N + 1)).continuous.comp continuous_subtype_val).subtype_mk _⟩

/-- The stabilization map on the link of a cell. -/
def stabilizeLink (l : Fin N → Fin d) :
    C(↥(chartSet l \ cellSet l), ↥(chartSet (extend l) \ cellSet (extend l))) :=
  ⟨fun z ↦ ⟨stabilize d (N + 1) z.1, stabilize_mem_chartSet z.2.1, fun h ↦ by
    obtain ⟨m, hm, hz⟩ := exists_eq_extend h
    exact z.2.2 (extend_injective hm ▸ hz)⟩,
    ((stabilize d (N + 1)).continuous.comp continuous_subtype_val).subtype_mk _⟩

/-! ### The classes of the links -/

section Constant

variable {X : Type} [TopologicalSpace X] {x y : H X i}

theorem IsConstant.add (hx : IsConstant x) (hy : IsConstant y) : IsConstant (x + y) := by
  obtain ⟨u, rfl⟩ := hx
  obtain ⟨v, rfl⟩ := hy
  exact ⟨u + v, map_add _ u v⟩

theorem IsConstant.smul (hx : IsConstant x) (c : F) : IsConstant (c • x) := by
  obtain ⟨u, rfl⟩ := hx
  exact ⟨c • u, (Postnikov.pull (ContinuousMap.const X ()) R i).hom.map_smul c u⟩

end Constant

/-- The normal coordinates of `extend l` do not depend on the last point. -/
theorem gaps_extend_congr {x y : Tuple d (N + 1)}
    (h : ∀ i : Fin (N + 1), x i.castSucc = y i.castSucc) :
    gaps (extend l) x = gaps (extend l) y := by
  ext ⟨⟨k, m⟩, hm⟩
  change x k.succ m - x k.castSucc m = y k.succ m - y k.castSucc m
  induction k using Fin.lastCases with
  | last => exact absurd (extend_last l ▸ hm) (not_lt.mpr (Fin.zero_le m))
  | cast k => rw [Fin.succ_castSucc, h, h]

/-- The direction of the normal coordinates after the stabilization has a section. -/
theorem exists_section_stabilizeLink (l : Fin N → Fin d) :
    ∃ g : C(sphere (0 : EuclideanSpace ℝ (GapIndex (extend l))) 1, ↥(chartSet l \ cellSet l)),
      ((linkDirection (extend l)).comp (stabilizeLink l)).comp g = ContinuousMap.id _ := by
  let E : Tuple d N →L[ℝ] Tuple d (N + 1) := ContinuousLinearMap.pi
    (Fin.lastCases (motive := fun _ ↦ Tuple d N →L[ℝ] Vec d) 0 fun i ↦ ContinuousLinearMap.proj i)
  have hE (x : Tuple d N) (i : Fin (N + 1)) : E x i.castSucc = x i :=
    congrArg (fun f : Tuple d N →L[ℝ] Vec d ↦ f x)
      (Fin.lastCases_castSucc (motive := fun _ ↦ Tuple d N →L[ℝ] Vec d) i)
  let T : Tuple d (N + 1) →L[ℝ] Tuple d N :=
    ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.proj i.castSucc
  have hP (x : Tuple d N) : gaps (extend l) (E x) = gaps (extend l) (addPoint x) :=
    gaps_extend_congr fun i ↦ by rw [hE, addPoint_castSucc]
  obtain ⟨p, hp⟩ := nonempty_cell l
  obtain ⟨g, ρ, hρ, hg⟩ := exists_direction_section (P := (gaps (extend l)).comp E)
    (s := T.comp (gapsSection (extend l)))
    (fun v ↦ (gaps_extend_congr fun i ↦ hE _ i).trans (gaps_gapsSection (extend l) v))
    (isOpen_chart l) (cell_subset_chart l hp)
    ((hP p).trans (mem_cell_iff.mp (addPoint_mem_cell hp)).2)
  have hgP (u) : gaps (extend l) (addPoint (g u)) = ρ • u.1 := (hP _).symm.trans (hg u).2
  have hgl (u) : g u ∈ Link l := ⟨(hg u).1, fun h₀ ↦ by
    have := (mem_cell_iff.mp (addPoint_mem_cell (mem_cell_iff.mpr ⟨(hg u).1, h₀⟩))).2
    exact smul_ne_zero hρ.ne' (ne_zero_of_mem_unit_sphere u) ((hgP u).symm.trans this)⟩
  refine ⟨⟨fun u ↦ linkEquiv l ⟨g u, hgl u⟩,
    (linkEquiv l).continuous.comp (g.continuous.subtype_mk _)⟩, ContinuousMap.ext fun u ↦ ?_⟩
  have h₁ : (linkDirection (extend l) (stabilizeLink l (linkEquiv l ⟨g u, hgl u⟩))).1 =
      ‖gaps (extend l) (addPoint (g u))‖⁻¹ • gaps (extend l) (addPoint (g u)) :=
    linkDirection_apply (addPoint_mem_chart (hg u).1) rfl
  refine Subtype.ext (h₁.trans ?_)
  rw [hgP, norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_eq_abs, abs_of_pos hρ,
    inv_smul_smul₀ hρ.ne']
  rfl

theorem not_isConstant_pull_stabilizeLink (hl : codim l = i + 1)
    {t : H ↥(chartSet (extend l) \ cellSet (extend l)) i} (ht : ¬ IsConstant t) :
    ¬ IsConstant (pull (stabilizeLink l) R i t) := by
  intro h
  obtain ⟨s, hs⟩ := exists_not_isConstant_sphere
    ((card_gapIndex (extend l)).trans ((codim_extend l).trans hl))
  obtain ⟨c, hc⟩ := exists_isConstant_sub_smul ((codim_extend l).trans hl) ht
    (pull (linkDirection (extend l)) R i s)
  obtain ⟨g, hg⟩ := exists_section_stabilizeLink l
  have h₁ := (hc.pull (stabilizeLink l)).add (h.smul c)
  have h₂ : pull (stabilizeLink l) R i (c • t) = c • pull (stabilizeLink l) R i t :=
    (pull (stabilizeLink l) R i).hom.map_smul c t
  rw [map_sub, h₂, sub_add_cancel] at h₁
  have h₃ := h₁.pull g
  rw [← pull_comp, ← pull_comp, ← ContinuousMap.comp_assoc, hg, pull_id] at h₃
  exact hs h₃

/-! ### The classes of the cells -/

/-- The stabilization map and the connecting maps of the cells of `l` and `extend l`. -/
theorem pull_stabilizeUpTo_cellDelta (h : codim l = j)
    (t : H ↥(chartSet (extend l) \ cellSet (extend l)) i) :
    pull (stabilizeUpTo d N j) R (i + 1) (cellDelta ((codim_extend l).trans h) i t) =
      cellDelta h i (pull (stabilizeLink l) R i t) := by
  have h' : codim (extend l) = j := (codim_extend l).trans h
  refine (pull_delta (isOpen_chartUnion (without j (extend l))) (isOpen_chartSet (extend l))
    (without_union h') (without_inter h')
    ((isOpen_chartUnion (without j l)).preimage continuous_subtype_val)
    ((isOpen_chartSet l).preimage continuous_subtype_val)
    (Set.eq_univ_of_forall fun z ↦ (without_union h).symm.subset z.2) (stabilizeUpTo d N j)
    (fun z hz ↦ ?_) (fun z hz ↦ stabilize_mem_chartSet hz)
    ((stabilizeLink l).comp (interMap (without_inter h))) (fun _ ↦ rfl) t).trans
      (congrArg _ (pull_comp _ _ R i t))
  refine (mem_without_iff h' (stabilizeUpTo d N j z).2).mpr fun hc ↦ ?_
  obtain ⟨m, hm, hzm⟩ := exists_eq_extend hc
  exact (mem_without_iff h z.2).mp hz (extend_injective hm ▸ hzm)

/-- The classes of the cells that are not of the form `extend l` have the pull-back zero. -/
theorem pull_stabilizeUpTo_cellDelta_eq_zero {l' : Fin (N + 1) → Fin d} (h : codim l' = j)
    (hl : ∀ l : Fin N → Fin d, l' ≠ extend l) (t : H ↥(chartSet l' \ cellSet l') i) :
    pull (stabilizeUpTo d N j) R (i + 1) (cellDelta h i t) = 0 := by
  refine pull_delta_eq_zero (isOpen_chartUnion (without j l')) (isOpen_chartSet l')
    (without_union h) (without_inter h) (stabilizeUpTo d N j) (fun z ↦ ?_) t
  refine (mem_without_iff h (stabilizeUpTo d N j z).2).mpr fun hc ↦ ?_
  obtain ⟨m, hm, -⟩ := exists_eq_extend hc
  exact hl m hm

/-- The cell with the additional point as an element of `CellIndex`. -/
abbrev extendIndex (l : CellIndex d N j) : CellIndex d (N + 1) j :=
  ⟨extend l.1, (codim_extend l.1).trans l.2⟩

theorem extendIndex_injective : Function.Injective (extendIndex (d := d) (N := N) (j := j)) :=
  fun _ _ h ↦ Subtype.ext (extend_injective (congrArg Subtype.val h))

/-- The class of the cell of `extend l` has the class of the cell of `l` as pull-back. -/
theorem pull_stabilizeUpTo_cellDelta_eq (h : codim l = i + 1)
    {t : H ↥(chartSet (extend l) \ cellSet (extend l)) i} (ht : ¬ IsConstant t)
    {t₀ : H ↥(chartSet l \ cellSet l) i} (ht₀ : ¬ IsConstant t₀) :
    pull (stabilizeUpTo d N (i + 1)) R (i + 1) (cellDelta ((codim_extend l).trans h) i t) =
      cellDelta h i t₀ := by
  have hne := not_isConstant_pull_stabilizeLink h ht
  obtain ⟨c, hc⟩ := exists_isConstant_sub_smul h ht₀ (pull (stabilizeLink l) R i t)
  have hc₀ : c ≠ 0 := by
    rintro rfl
    rw [zero_smul, sub_zero] at hc
    exact hne hc
  have hc₁ : c = 1 := Fin.eq_one_of_ne_zero c hc₀
  have h₁ := cellDelta_eq_zero_of_isConstant h hc
  rw [map_sub, sub_eq_zero, hc₁, one_smul] at h₁
  exact (pull_stabilizeUpTo_cellDelta h t).trans h₁

/-- **The stabilization map and the classes of the cells.** -/
theorem pull_stabilizeUpTo_cellClassMap (x : CellIndex d (N + 1) (i + 1) → F) :
    pull (stabilizeUpTo d N (i + 1)) R (i + 1) (cellClassMap d (N + 1) i x) =
      cellClassMap d N i (x ∘ extendIndex) := by
  let L := (pull (stabilizeUpTo d N (i + 1)) R (i + 1)).hom
  change L (∑ l', x l' • cellDelta l'.2 i (linkClass l')) =
    ∑ l, x (extendIndex l) • cellDelta l.2 i (linkClass l)
  rw [map_sum]
  refine (Fintype.sum_of_injective extendIndex extendIndex_injective
    (fun l ↦ x (extendIndex l) • cellDelta l.2 i (linkClass l))
    (fun l' ↦ L (x l' • cellDelta l'.2 i (linkClass l'))) (fun l' hl' ↦ ?_) fun l ↦ ?_).symm
  · have h : L (cellDelta l'.2 i (linkClass l')) = 0 :=
      pull_stabilizeUpTo_cellDelta_eq_zero l'.2 (fun l hl ↦ hl' ⟨⟨l, by
        rw [← codim_extend, ← hl, l'.2]⟩, Subtype.ext hl.symm⟩) _
    change L (x l' • cellDelta l'.2 i (linkClass l')) = 0
    rw [map_smul, h, smul_zero]
  · have h : L (cellDelta (extendIndex l).2 i (linkClass (extendIndex l))) =
        cellDelta l.2 i (linkClass l) :=
      pull_stabilizeUpTo_cellDelta_eq l.2 (not_isConstant_linkClass (extendIndex l))
        (not_isConstant_linkClass l)
    change _ = L (x (extendIndex l) • _)
    rw [map_smul, h]

end TopComb.ConfigurationCells
