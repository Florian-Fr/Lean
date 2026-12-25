module

public import TopComb.ConfigurationCells.Bound
public import TopComb.ConfigurationCells.ConnectingClass
public import TopComb.ConfigurationCells.Rays

@[expose] public section

/-!
# The class of a cell and its restrictions to the links of the next cells

Let `X_j` be the union of the charts of the cells of codimension at most `j`. A cell of type `l` and
codimension `j ≥ 1` gives a class `c` of `Hʲ(X_j; 𝔽₂)`. For a cell of type `a` and codimension
`j + 1` the link `chartSet a \ cellSet a` lies in `X_j` and has the cohomology of the sphere of
dimension `j`. The restriction of `c` to this link is not zero if and only if the cardinality of
`rayPerms l a` is odd (`exists_dualClass`).

The class is constructed on the preimage `Z` of `X_j` in the space of ordered configurations. The
cell of `l` is closed in `Z` and contained in the open set `chart l`. The connecting map of the
cover of `Z` by the complement of the cell and by the chart gives a class on `Z`, and `c` is its
transfer. The restriction of `c` to the link of `a` is a sum over the permutations `σ`. The summand
of `σ` vanishes if the renumbered chart `a` does not meet the cell of `l`. Otherwise it is the image
of a class under the connecting map of a cover of the link by two contractible sets, one of
which is the complement of a ray (`Rays`).
-/

noncomputable section

namespace TopComb.ConfigurationCells

open Module Topology Metric
open TopComb.Height (F R H)
open TopComb.Geometry (Vec Conf UnorderedEuclidean)
open TopComb.Postnikov (pull pull_comp pull_id)

variable {d N : ℕ} {a l : Fin N → Fin d} {j : ℕ}

/-- The indices of codimension at most `j`. -/
def upTo (d N j : ℕ) : Finset (Fin N → Fin d) := Finset.univ.filter fun l ↦ codim l ≤ j

@[simp] theorem mem_upTo : l ∈ upTo d N j ↔ codim l ≤ j := by simp [upTo]

theorem saturated_upTo (d N j : ℕ) : Saturated (upTo d N j) := fun _ hl _ h ↦
  mem_upTo.mpr (h.le.trans (mem_upTo.mp hl))

theorem mem_chartUnion {s : Finset (Fin N → Fin d)} {z : UnorderedEuclidean d (N + 1)} :
    z ∈ chartUnion s ↔ ∃ l ∈ s, z ∈ chartSet l := by simp [chartUnion]

/-- The link of a cell of codimension `j + 1` lies in the union of the charts of codimension at most
`j`. -/
theorem link_subset_chartUnion (h : codim a = j + 1) :
    chartSet a \ cellSet a ⊆ chartUnion (upTo d N j) := by
  classical
  rw [← chartUnion_inter (s := upTo d N j) (fun l hl l' h' ↦ ?_) (by simp [h])
    fun l hl ↦ (mem_upTo.mp hl).trans (by omega)]
  · exact Set.inter_subset_left
  · refine Finset.mem_insert_of_mem (mem_upTo.mpr ?_)
    rcases Finset.mem_insert.mp hl with rfl | hl
    · omega
    · exact h'.le.trans (mem_upTo.mp hl)

/-- The ordered configurations whose image lies in the union of the charts of codimension at most
`j`. -/
abbrev Upstairs (d N j : ℕ) : Set (Conf d (N + 1)) := proj d N ⁻¹' chartUnion (upTo d N j)

/-- A cell of codimension `j` is closed in the space `Upstairs d N j`. -/
theorem isOpen_notMem_cell (l : Fin N → Fin d) :
    IsOpen {p : Upstairs d N (codim l) | p.1.1 ∉ cell l} := by
  have hv : Continuous fun p : Upstairs d N (codim l) ↦ p.1.1 :=
    continuous_subtype_val.comp continuous_subtype_val
  have h₁ : IsOpen {p : Upstairs d N (codim l) | p.1.1 ∈ chart l ∧ gaps l p.1.1 ≠ 0} :=
    ((isOpen_chart l).preimage hv).inter
      (isOpen_ne_fun ((gaps l).continuous.comp hv) continuous_const)
  have h₂ : IsOpen (⋃ l' ∈ (upTo d N (codim l)).filter (· ≠ l),
      {p : Upstairs d N (codim l) | proj d N p.1 ∈ chartSet l'}) :=
    isOpen_biUnion fun l' _ ↦ (isOpen_chartSet l').preimage
      ((proj d N).continuous.comp continuous_subtype_val)
  have h₃ : IsOpen (⋃ σ : {σ : Equiv.Perm (Fin (N + 1)) // σ ≠ 1},
      {p : Upstairs d N (codim l) | p.1.1 ∘ σ.1 ∈ chart l}) :=
    isOpen_iUnion fun σ ↦ (isOpen_chart l).preimage ((compPerm d σ.1).continuous.comp hv)
  convert (h₁.union h₂).union h₃ using 1
  ext p
  simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, Finset.mem_filter]
  constructor
  · intro hp
    obtain ⟨l', hl', q, hq, hqp⟩ := mem_chartUnion.mp p.2
    by_cases he : l' = l
    · subst he
      obtain ⟨σ, hσ⟩ := proj_eq_iff.mp hqp
      by_cases h1 : σ = 1
      · subst h1
        have hpc : p.1.1 ∈ chart l' := (show q.1 = p.1.1 from hσ) ▸ hq
        exact .inl (.inl ⟨hpc, fun h₀ ↦ hp (mem_cell_iff.mpr ⟨hpc, h₀⟩)⟩)
      · exact .inr ⟨⟨σ, h1⟩, hσ ▸ hq⟩
    · exact .inl (.inr ⟨l', ⟨hl', he⟩, q, hq, hqp⟩)
  · rintro ((⟨-, hp⟩ | ⟨l', ⟨hl', he⟩, q, hq, hqp⟩) | ⟨σ, hσ⟩) hpl
    · exact hp (mem_cell_iff.mp hpl).2
    · exact he (eq_of_proj_eq hq hpl hqp
        ((mem_upTo.mp hl').antisymm (codim_le_of_proj_eq hq hpl hqp)))
    · exact σ.2 (eq_one_of_mem_chart (cell_subset_chart l hpl) hσ)

/-! ### The link of a chart in ordered configurations -/

/-- The part of a chart outside its cell. -/
abbrev Link (a : Fin N → Fin d) : Set (Tuple d N) := {x | x ∈ chart a ∧ gaps a x ≠ 0}

theorem proj_mem_link (x : Link a) :
    proj d N ⟨x.1, injective_of_mem_chart x.2.1⟩ ∈ chartSet a \ cellSet a := by
  refine ⟨⟨_, x.2.1, rfl⟩, ?_⟩
  rintro ⟨q, hq, h⟩
  have := congrArg Subtype.val (proj_injOn_chart (cell_subset_chart a hq) x.2.1 h)
  exact x.2.2 (mem_cell_iff.mp (this ▸ hq : x.1 ∈ cell a)).2

/-- The projection from the link in ordered configurations to the link in the space of
unordered configurations. -/
def linkEquiv (a : Fin N → Fin d) : Link a ≃ₜ ↥(chartSet a \ cellSet a) :=
  have hT : Link a ⊆ chart a := fun _ h ↦ h.1
  have ho : IsOpen (Link a) :=
    (isOpen_chart a).inter (isOpen_ne_fun (gaps a).continuous continuous_const)
  (isOpenEmbedding_chartMap hT ho).toIsEmbedding.toHomeomorph.trans (Homeomorph.setCongr (by
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      exact proj_mem_link x
    · rintro ⟨⟨p, hp, rfl⟩, h⟩
      exact ⟨⟨p.1, hp, fun h0 ↦ h ⟨p, mem_cell_iff.mpr ⟨hp, h0⟩, rfl⟩⟩, rfl⟩))

theorem comp_mem_upstairs (h : codim a = j + 1) (σ : Equiv.Perm (Fin (N + 1))) (x : Link a) :
    (⟨x.1 ∘ σ, (injective_of_mem_chart x.2.1).comp σ.injective⟩ : Conf d (N + 1)) ∈
      Upstairs d N j := by
  rw [Set.mem_preimage,
    (proj_eq_iff (q := ⟨x.1, injective_of_mem_chart x.2.1⟩)).mpr ⟨σ, rfl⟩]
  exact link_subset_chartUnion h (proj_mem_link x)

/-- The renumbering of the points of a link by a permutation. -/
def linkMap (h : codim a = j + 1) (σ : Equiv.Perm (Fin (N + 1))) : C(Link a, Upstairs d N j) :=
  ⟨fun x ↦ ⟨_, comp_mem_upstairs h σ x⟩,
    (((compPerm d σ).continuous.comp continuous_subtype_val).subtype_mk _).subtype_mk _⟩

/-! ### The summand of a permutation -/

section Summand

variable (l) in
/-- The complement of the cell in `Upstairs`. -/
abbrev offCell : Set (Upstairs d N (codim l)) := {p | p.1.1 ∉ cell l}

variable (l) in
/-- The chart in `Upstairs`. -/
abbrev inChart : Set (Upstairs d N (codim l)) := {p | p.1.1 ∈ chart l}

theorem isOpen_inChart (l : Fin N → Fin d) : IsOpen (inChart l) :=
  (isOpen_chart l).preimage (continuous_subtype_val.comp continuous_subtype_val)

theorem offCell_union_inChart (l : Fin N → Fin d) : offCell l ∪ inChart l = Set.univ :=
  Set.eq_univ_of_forall fun _ ↦ or_iff_not_imp_left.mpr fun h ↦
    cell_subset_chart l (not_not.mp h)

/-- The direction of the normal coordinates of the cell of `l`. -/
def normalDirection (l : Fin N → Fin d) :
    C(↥(offCell l ∩ inChart l), sphere (0 : EuclideanSpace ℝ (GapIndex l)) 1) :=
  unitVector ⟨fun p ↦ gaps l p.1.1.1, (gaps l).continuous.comp (continuous_subtype_val.comp
    (continuous_subtype_val.comp continuous_subtype_val))⟩
    fun p h ↦ p.2.1 (mem_cell_iff.mpr ⟨p.2.2, h⟩)

theorem normalDirection_eq {p : ↥(offCell l ∩ inChart l)}
    {u : sphere (0 : EuclideanSpace ℝ (GapIndex l)) 1} {ρ : ℝ} (hρ : 0 < ρ)
    (h : gaps l p.1.1.1 = ρ • u.1) : normalDirection l p = u :=
  unitVector_eq _ hρ h

/-- The class on `Upstairs` given by a class of the sphere of normal directions. -/
def orderedClass {i : ℕ} (s : H (sphere (0 : EuclideanSpace ℝ (GapIndex l)) 1) i) :
    H (Upstairs d N (codim l)) (i + 1) :=
  connecting (isOpen_notMem_cell l) (isOpen_inChart l) (offCell_union_inChart l) i
    (pull (normalDirection l) R i s)

variable {i : ℕ} (s : H (sphere (0 : EuclideanSpace ℝ (GapIndex l)) 1) i)
  (h : codim a = codim l + 1) {σ : Equiv.Perm (Fin (N + 1))}

theorem pull_linkMap_eq_zero (hσ : σ ∉ rayPerms l a) :
    pull (linkMap h σ) R (i + 1) (orderedClass s) = 0 := by
  let f : C(Link a, offCell l) := ⟨fun x ↦ ⟨linkMap h σ x, fun hx ↦
    hσ (mem_rayPerms.mpr ⟨x.1, x.2.1, hx⟩)⟩, (linkMap h σ).continuous.subtype_mk _⟩
  have := pull_comp f (ContinuousMap.subtypeVal (offCell l)) R (i + 1) (orderedClass s)
  rw [orderedClass, pull_subtypeVal_connecting, map_zero] at this
  exact this

/-- The part of `chart a` outside a closed ray is star-shaped. -/
theorem contractibleSpace_offRay {e : EuclideanSpace ℝ (GapIndex a)} (he : e ≠ 0) :
    ContractibleSpace {x | x ∈ chart a ∧ ¬ ∃ t : ℝ, 0 ≤ t ∧ gaps a x = t • e} := by
  obtain ⟨p, hp⟩ := nonempty_cell a
  obtain ⟨hp, hp₀⟩ := mem_cell_iff.mp hp
  have hc : Continuous fun ε : ℝ ↦ p + ε • gapsSection a e := by fun_prop
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp ((isOpen_chart a).preimage hc) 0 (by simpa using hp)
  have hq : p + (-(ε / 2)) • gapsSection a e ∈ chart a := hball (by
    rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_neg, abs_of_pos (half_pos hε)]
    exact half_lt_self hε)
  set q := p + (-(ε / 2)) • gapsSection a e
  have hgq : gaps a q = (-(ε / 2)) • e := by
    rw [map_add, hp₀, zero_add, map_smul, gaps_gapsSection]
  refine StarConvex.contractibleSpace (x := q) (fun x hx u v hu hv huv ↦ ⟨convex_chart a hq hx.1
    hu hv huv, ?_⟩) ⟨q, hq, ?_⟩
  · rintro ⟨t, ht, hxt⟩
    rw [map_add, map_smul, map_smul, hgq, smul_smul] at hxt
    have hv₀ : v ≠ 0 := by
      rintro rfl
      rw [zero_smul, add_zero] at hxt
      have : u * -(ε / 2) = t := smul_left_injective ℝ he hxt
      nlinarith
    refine hx.2 ⟨v⁻¹ * (t + u * (ε / 2)), by positivity, ?_⟩
    rw [mul_smul, add_smul, ← hxt, eq_inv_smul_iff₀ hv₀]
    module
  · rintro ⟨t, ht, hqt⟩
    have : -(ε / 2) = t := smul_left_injective ℝ he (hgq.symm.trans hqt)
    linarith

/-- The tuples `x` of `chart a` with `x ∘ σ ∈ chart l`. -/
abbrev commonChart (l a : Fin N → Fin d) (σ : Equiv.Perm (Fin (N + 1))) : Set (Tuple d N) :=
  chart a ∩ compPerm d σ ⁻¹' chart l

theorem isOpen_commonChart : IsOpen (commonChart l a σ) :=
  (isOpen_chart a).inter ((isOpen_chart l).preimage (compPerm d σ).continuous)

theorem convex_commonChart : Convex ℝ (commonChart l a σ) :=
  (convex_chart a).inter ((convex_chart l).linear_preimage (compPerm d σ).toLinearMap)

include h in
theorem commonChart_subset_link : commonChart l a σ ⊆ Link a := fun x hx ↦ ⟨hx.1, fun h₀ ↦ by
  have := codim_le_of_proj_eq (l' := a)
    (p := ⟨x ∘ σ, (injective_of_mem_chart hx.1).comp σ.injective⟩)
    (q := ⟨x, injective_of_mem_chart hx.1⟩) hx.2 (mem_cell_iff.mpr ⟨hx.1, h₀⟩)
    (proj_eq_iff.mpr ⟨σ, rfl⟩)
  omega⟩

/-- The tuples of a link whose renumbering lies in the chart of `l`. -/
abbrev linkInChart (l a : Fin N → Fin d) (σ : Equiv.Perm (Fin (N + 1))) : Set (Link a) :=
  {x | x.1 ∘ σ ∈ chart l}

/-- The tuples of a link whose renumbering does not lie in the cell of `l`. -/
abbrev linkOffCell (l a : Fin N → Fin d) (σ : Equiv.Perm (Fin (N + 1))) : Set (Link a) :=
  {x | x.1 ∘ σ ∉ cell l}

include h in
theorem contractibleSpace_linkInChart (hσ : σ ∈ rayPerms l a) :
    ContractibleSpace (linkInChart l a σ) := by
  obtain ⟨p, hp, hpσ⟩ := mem_rayPerms.mp hσ
  have := (convex_commonChart (l := l) (a := a) (σ := σ)).contractibleSpace
    ⟨p, hp, cell_subset_chart l hpσ⟩
  exact (innerHomeomorph (commonChart_subset_link h) (linkInChart l a σ) fun x ↦
    ⟨fun hx ↦ ⟨x.2.1, hx⟩, fun hx ↦ hx.2⟩).contractibleSpace

include h in
theorem contractibleSpace_linkOffCell (hσ : σ ∈ rayPerms l a) :
    ContractibleSpace (linkOffCell l a σ) := by
  obtain ⟨e, he, hray⟩ := exists_ray h hσ
  have := contractibleSpace_offRay (a := a) he
  refine (innerHomeomorph (A := {x | x ∈ chart a ∧ ¬ ∃ t : ℝ, 0 ≤ t ∧ gaps a x = t • e})
    (B := Link a) (fun x hx ↦ ⟨hx.1, fun h₀ ↦ hx.2 ⟨0, le_rfl, by rw [h₀, zero_smul]⟩⟩)
    (linkOffCell l a σ) fun x ↦ ?_).contractibleSpace
  refine (not_congr (hray x.1 x.2.1)).trans ⟨fun hx ↦ ⟨x.2.1, fun ⟨t, ht, hxt⟩ ↦ hx ⟨t, ?_, hxt⟩⟩,
    fun hx ⟨t, ht, hxt⟩ ↦ hx.2 ⟨t, ht.le, hxt⟩⟩
  refine lt_of_le_of_ne ht ?_
  rintro rfl
  exact x.2.2 (hxt.trans (zero_smul ℝ e))

include h in
/-- The sphere of normal directions of the cell of `l` is a retract of the intersection of
`linkOffCell` and `linkInChart`. -/
theorem exists_retraction (hσ : σ ∈ rayPerms l a)
    (f : C(↥(linkOffCell l a σ ∩ linkInChart l a σ), ↥(offCell l ∩ inChart l)))
    (hf : ∀ x, (f x).1.1.1 = x.1.1 ∘ σ) :
    ∃ g : C(sphere (0 : EuclideanSpace ℝ (GapIndex l)) 1, ↥(linkOffCell l a σ ∩ linkInChart l a σ)),
      ((normalDirection l).comp f).comp g = ContinuousMap.id _ := by
  obtain ⟨p, hp, hpσ⟩ := mem_rayPerms.mp hσ
  obtain ⟨g, ρ, hρ, hg⟩ := exists_direction_section (P := (gaps l).comp (compPerm d σ))
    (s := (compPerm d σ.symm).comp (gapsSection l)) (fun v ↦ by
      change gaps l ((gapsSection l v ∘ σ.symm) ∘ σ) = v
      rw [Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id, gaps_gapsSection])
    (isOpen_commonChart (l := l) (a := a) (σ := σ)) ⟨hp, cell_subset_chart l hpσ⟩
    (mem_cell_iff.mp hpσ).2
  have hmem (u) : g u ∘ σ ∉ cell l := fun hu ↦ smul_ne_zero hρ.ne' (ne_zero_of_mem_unit_sphere u)
    ((hg u).2.symm.trans (mem_cell_iff.mp hu).2)
  refine ⟨⟨fun u ↦ ⟨⟨g u, commonChart_subset_link h (hg u).1⟩, hmem u, (hg u).1.2⟩,
    (g.continuous.subtype_mk _).subtype_mk _⟩, ContinuousMap.ext fun u ↦ ?_⟩
  exact normalDirection_eq hρ ((congrArg (gaps l) (hf _)).trans (hg u).2)

theorem pull_linkMap_ne_zero (hs : ¬ IsConstant s) (hσ : σ ∈ rayPerms l a) :
    pull (linkMap h σ) R (i + 1) (orderedClass s) ≠ 0 := by
  have hU : IsOpen (linkOffCell l a σ) :=
    (isOpen_notMem_cell l).preimage (linkMap h σ).continuous
  have hV : IsOpen (linkInChart l a σ) := (isOpen_inChart l).preimage (linkMap h σ).continuous
  have hUV : linkOffCell l a σ ∪ linkInChart l a σ = Set.univ :=
    Set.eq_univ_of_forall fun _ ↦ or_iff_not_imp_left.mpr fun h ↦
      cell_subset_chart l (not_not.mp h)
  have := contractibleSpace_linkOffCell h hσ
  have := contractibleSpace_linkInChart h hσ
  have hfU : Set.MapsTo (linkMap h σ) (linkOffCell l a σ) (offCell l) := fun _ hx ↦ hx
  have hfV : Set.MapsTo (linkMap h σ) (linkInChart l a σ) (inChart l) := fun _ hx ↦ hx
  rw [orderedClass, pull_connecting (isOpen_notMem_cell l) (isOpen_inChart l)
    (offCell_union_inChart l) hU hV hUV (linkMap h σ) hfU hfV, ← pull_comp]
  intro h₀
  have h₁ := isConstant_of_connecting_eq_zero hU hV hUV h₀
  obtain ⟨g, hg⟩ := exists_retraction h hσ ⟨(hfU.inter_inter hfV).restrict,
    (linkMap h σ).continuous.restrict (hfU.inter_inter hfV)⟩ fun _ ↦ rfl
  have h₂ := h₁.pull g
  rw [← pull_comp, hg, pull_id] at h₂
  exact hs h₂

end Summand

/-- **The class of a cell.** Let `l` have codimension `j ≥ 1` and let `X_j` be the union of the
charts of codimension at most `j`. There is a class of `Hʲ(X_j; 𝔽₂)` whose restriction to the link
of each cell of type `a` and codimension `j + 1` is not zero if and only if the number of
permutations `σ` with `x ∘ σ ∈ cell l` for some `x ∈ chart a` is odd. -/
theorem exists_dualClass (hl : 1 ≤ codim l) :
    ∃ c : H (chartUnion (upTo d N (codim l))) (codim l), ∀ a, ∀ h : codim a = codim l + 1,
      res (link_subset_chartUnion h) (codim l) c ≠ 0 ↔ Odd (rayPerms l a).card := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, codim l = i + 1 := ⟨codim l - 1, by omega⟩
  obtain ⟨s, hs⟩ := exists_not_isConstant_sphere ((card_gapIndex l).trans hi)
  let hq := Geometry.configuration_cover d (N + 1)
  let B := chartUnion (upTo d N (codim l))
  let act : MulAction (Equiv.Perm (Fin (N + 1))) (Upstairs d N (codim l)) := preimageAction hq B
  have hq' := isQuotientCoveringMap_restrictPreimage hq (isOpen_chartUnion (upTo d N (codim l)))
  let π : C(Upstairs d N (codim l), B) := ⟨B.restrictPreimage (proj d N), hq'.continuous⟩
  obtain ⟨c, hc⟩ := exists_transfer (p := π) hq' (orderedClass s)
  have key : ∃ c : H B (i + 1), ∀ a, ∀ h : codim a = codim l + 1,
      res (link_subset_chartUnion h) (i + 1) c ≠ 0 ↔ Odd (rayPerms l a).card := by
    refine ⟨c, fun a h ↦ ?_⟩
    have h₁ : pull (linkEquiv a).toHomotopyEquiv.toFun R (i + 1)
        (res (link_subset_chartUnion h) (i + 1) c) =
        ∑ σ, pull (linkMap h σ⁻¹) R (i + 1) (orderedClass s) := by
      refine ((pull_comp (linkEquiv a).toHomotopyEquiv.toFun
        (ContinuousMap.inclusion (link_subset_chartUnion h)) R (i + 1) c).symm.trans
        (pull_comp (linkMap h 1) π R (i + 1) c)).trans ?_
      rw [hc, map_sum]
      exact Finset.sum_congr rfl fun σ _ ↦ (pull_comp _ _ R (i + 1) (orderedClass s)).symm
    have hL : finrank F (H (Link a) (i + 1)) = 1 := by
      rw [← (pullHomotopyEquiv (linkEquiv a).toHomotopyEquiv (i + 1)).finrank_eq,
        (isLink_chartSet a).finrank_eq, h, hi]
      simp [linkDim]
    rw [← (pullHomotopyEquiv (linkEquiv a).toHomotopyEquiv (i + 1)).map_ne_zero_iff,
      pullHomotopyEquiv_apply, h₁, sum_ne_zero_iff_odd hL]
    refine iff_of_eq (congrArg Odd (Finset.card_equiv (Equiv.inv _) fun σ ↦ ?_))
    rw [Finset.mem_filter, Equiv.inv_apply]
    by_cases hσ : σ⁻¹ ∈ rayPerms l a
    · simp [hσ, pull_linkMap_ne_zero s h hs hσ]
    · simp [hσ, pull_linkMap_eq_zero s h hσ]
  rwa [← hi] at key

end TopComb.ConfigurationCells
