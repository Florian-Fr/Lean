module

public import TopComb.ConfigurationCells.CellConnecting

@[expose] public section

/-!
# The class of a link and the incidence numbers

Let `l` be a cell of codimension `j = i + 1`. The direction of the normal coordinates maps the link
`chartSet l \ cellSet l` to the sphere of dimension `i`. The pull-back `t` of a class of the sphere
that does not come from a point has a class `cellDelta t` on the union `X_j` of the charts of
codimension at most `j`. The restriction of this class to the link of a cell of type `a` and
codimension `j + 1` is not zero if and only if the number of elements of `rayPerms l a` is odd
(`exists_linkClass`).

The preimage of the cell of `l` in the space of ordered configurations is the disjoint union of its
translates by the permutations. By `connecting_eq_sum` the pull-back of `cellDelta t` is the sum of
the translates of the class `orderedClass` of `DualClass`.
-/

noncomputable section

namespace TopComb.ConfigurationCells

open Module Topology Metric
open TopComb.Height (F R H)
open TopComb.Geometry (Vec Conf UnorderedEuclidean)
open TopComb.Postnikov (pull pull_comp pull_id)

variable {d N : ℕ} {a l : Fin N → Fin d} {i j : ℕ}

/-! ### Directions in the link -/

/-- The direction of the normal coordinates in the link of the cell of `l`. -/
def linkDirection (l : Fin N → Fin d) :
    C(↥(chartSet l \ cellSet l), sphere (0 : EuclideanSpace ℝ (GapIndex l)) 1) :=
  unitVector ⟨fun z ↦ gaps l ((linkEquiv l).symm z).1, by fun_prop⟩
    fun z ↦ ((linkEquiv l).symm z).2.2

/-- The direction in the link as a function of the ordered configuration. -/
theorem linkDirection_apply {z : ↥(chartSet l \ cellSet l)} {x : Tuple d N} (hx : x ∈ chart l)
    (hz : proj d N ⟨x, injective_of_mem_chart hx⟩ = z.1) :
    (linkDirection l z).1 = ‖gaps l x‖⁻¹ • gaps l x := by
  have hx₀ : gaps l x ≠ 0 := fun h ↦ z.2.2 ⟨_, mem_cell_iff.mpr ⟨hx, h⟩, hz⟩
  have h : (linkEquiv l).symm z = ⟨x, hx, hx₀⟩ :=
    (linkEquiv l).symm_apply_eq.mpr (Subtype.ext hz.symm)
  change ‖gaps l ((linkEquiv l).symm z).1‖⁻¹ • gaps l ((linkEquiv l).symm z).1 = _
  rw [h]

/-- The map `linkDirection` has a section. -/
theorem exists_section_linkDirection (l : Fin N → Fin d) :
    ∃ g : C(sphere (0 : EuclideanSpace ℝ (GapIndex l)) 1, ↥(chartSet l \ cellSet l)),
      (linkDirection l).comp g = ContinuousMap.id _ := by
  obtain ⟨p, hp⟩ := nonempty_cell l
  obtain ⟨hp, hp₀⟩ := mem_cell_iff.mp hp
  obtain ⟨g, ρ, hρ, hg⟩ := exists_direction_section (gaps_gapsSection l) (isOpen_chart l) hp hp₀
  have hgl (u) : g u ∈ Link l := ⟨(hg u).1, by
    rw [(hg u).2]
    exact smul_ne_zero hρ.ne' (ne_zero_of_mem_unit_sphere u)⟩
  refine ⟨⟨fun u ↦ linkEquiv l ⟨g u, hgl u⟩,
    (linkEquiv l).continuous.comp (g.continuous.subtype_mk _)⟩, ContinuousMap.ext fun u ↦ ?_⟩
  have h₁ : (linkDirection l (linkEquiv l ⟨g u, hgl u⟩)).1 = ‖gaps l (g u)‖⁻¹ • gaps l (g u) :=
    linkDirection_apply (hg u).1 rfl
  refine Subtype.ext (h₁.trans ?_)
  rw [(hg u).2, norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_eq_abs, abs_of_pos hρ,
    inv_smul_smul₀ hρ.ne']
  rfl

/-- The map `linkDirection` does not map classes that do not come from a point to classes that come
from a point. -/
theorem not_isConstant_pull_linkDirection
    {s : H (sphere (0 : EuclideanSpace ℝ (GapIndex l)) 1) i} (hs : ¬ IsConstant s) :
    ¬ IsConstant (pull (linkDirection l) R i s) := by
  obtain ⟨g, hg⟩ := exists_section_linkDirection l
  intro h
  have h₂ := h.pull g
  rw [← pull_comp, hg, pull_id] at h₂
  exact hs h₂

/-! ### The translates of the cell -/

/-- The renumbering of the points by a permutation. -/
def renumber (d N j : ℕ) (σ : Equiv.Perm (Fin (N + 1))) : C(Upstairs d N j, Upstairs d N j) :=
  ⟨fun p ↦ ⟨⟨p.1.1 ∘ σ, p.1.2.comp σ.injective⟩, by
      rw [Set.mem_preimage, (proj_eq_iff (q := p.1)).mpr ⟨σ, rfl⟩]
      exact p.2⟩,
    (((compPerm d σ).continuous.comp (continuous_subtype_val.comp
      continuous_subtype_val)).subtype_mk _).subtype_mk _⟩

/-- The projection from the ordered configurations to the union of the charts of codimension at most
`j`. -/
def upstairsProj (d N j : ℕ) : C(Upstairs d N j, chartUnion (upTo d N j)) :=
  ⟨fun p ↦ ⟨proj d N p.1, p.2⟩,
    ((proj d N).continuous.comp continuous_subtype_val).subtype_mk _⟩

/-- The pull-back of the class of a cell to the ordered configurations is the sum of the translates
of `orderedClass`. -/
theorem pull_upstairsProj_cellDelta (s : H (sphere (0 : EuclideanSpace ℝ (GapIndex l)) 1) i) :
    pull (upstairsProj d N (codim l)) R (i + 1)
        (cellDelta rfl i (pull (linkDirection l) R i s)) =
      ∑ σ, pull (renumber d N (codim l) σ) R (i + 1) (orderedClass s) := by
  let X := Upstairs d N (codim l)
  let S (σ : Equiv.Perm (Fin (N + 1))) : Set X := {p | p.1.1 ∘ σ ∈ cell l}
  let V (σ : Equiv.Perm (Fin (N + 1))) : Set X := {p | p.1.1 ∘ σ ∈ chart l}
  have hS (σ) : IsOpen (S σ)ᶜ :=
    (isOpen_notMem_cell l).preimage (renumber d N (codim l) σ).continuous
  have hV (σ) : IsOpen (V σ) := (isOpen_inChart l).preimage (renumber d N (codim l) σ).continuous
  have hSV (σ) : (S σ)ᶜ ∪ V σ = Set.univ := Set.eq_univ_of_forall fun p ↦
    or_iff_not_imp_left.mpr fun h ↦ cell_subset_chart l (not_not.mp h)
  have hd : Pairwise (Function.onFun Disjoint V) := fun σ τ hστ ↦
    Set.disjoint_left.mpr fun p hσ hτ ↦ hστ (by
      have h : (p.1.1 ∘ σ) ∘ (σ⁻¹ * τ : Equiv.Perm (Fin (N + 1))) ∈ chart l := by
        have : (p.1.1 ∘ σ) ∘ (σ⁻¹ * τ : Equiv.Perm (Fin (N + 1))) = p.1.1 ∘ τ := by
          funext k
          simp
        exact this ▸ hτ
      exact (inv_mul_eq_one.mp (eq_one_of_mem_chart hσ h)))
  let U : Set X := {p | proj d N p.1 ∈ chartUnion (without (codim l) l)}
  have hU : IsOpen U := (isOpen_chartUnion _).preimage
    ((proj d N).continuous.comp continuous_subtype_val)
  have hUS (p : X) : p ∈ U ↔ ∀ σ, p ∉ S σ := by
    refine (mem_without_iff rfl p.2).trans ((not_congr ⟨?_, ?_⟩).trans not_exists)
    · rintro ⟨q, hq, h⟩
      obtain ⟨σ, hσ⟩ := proj_eq_iff.mp h
      exact ⟨σ, show p.1.1 ∘ σ ∈ cell l from hσ ▸ hq⟩
    · rintro ⟨σ, hσ⟩
      exact ⟨⟨p.1.1 ∘ σ, p.1.2.comp σ.injective⟩, hσ, proj_eq_iff.mpr ⟨σ, rfl⟩⟩
  have hsub (σ) : (S σ)ᶜ ∩ V σ ⊆ U ∩ ⋃ τ, V τ := by
    refine fun p hp ↦ ⟨(hUS p).mpr fun τ hτ ↦ ?_, Set.mem_iUnion.mpr ⟨σ, hp.2⟩⟩
    by_cases hστ : τ = σ
    · subst hστ
      exact hp.1 hτ
    · exact Set.disjoint_left.mp (hd hστ) (cell_subset_chart l hτ) hp.2
  have h : U ∪ ⋃ τ, V τ = Set.univ := Set.eq_univ_of_forall fun p ↦ by
    by_cases hp : p ∈ U
    · exact .inl hp
    · obtain ⟨σ, hσ⟩ := not_forall.mp (mt (hUS p).mpr hp)
      exact .inr (Set.mem_iUnion.mpr ⟨σ, cell_subset_chart l (not_not.mp hσ)⟩)
  have hVl (p : X) (hp : p ∈ ⋃ τ, V τ) : proj d N p.1 ∈ chartSet l := by
    obtain ⟨σ, hσ⟩ := Set.mem_iUnion.mp hp
    exact ⟨⟨p.1.1 ∘ σ, p.1.2.comp σ.injective⟩, hσ, proj_eq_iff.mpr ⟨σ, rfl⟩⟩
  let f' : C(↥(U ∩ ⋃ τ, V τ), ↥(chartSet l \ cellSet l)) :=
    ⟨fun p ↦ ⟨proj d N p.1.1, hVl p.1 p.2.2, (mem_without_iff rfl p.1.2).mp p.2.1⟩,
      ((proj d N).continuous.comp (continuous_subtype_val.comp
        continuous_subtype_val)).subtype_mk _⟩
  rw [cellDelta, pull_delta (isOpen_chartUnion (without (codim l) l)) (isOpen_chartSet l)
    (without_union rfl) (without_inter rfl) hU (isOpen_iUnion hV) h (upstairsProj d N (codim l))
    (fun p hp ↦ hp) (fun p hp ↦ hVl p hp) f' (fun _ ↦ rfl),
    connecting_eq_sum hS hV hd hSV hU (isOpen_iUnion hV) h hUS rfl hsub]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hfU : Set.MapsTo (renumber d N (codim l) σ) (S σ)ᶜ (offCell l) := fun _ hp ↦ hp
  have hfV : Set.MapsTo (renumber d N (codim l) σ) (V σ) (inChart l) := fun _ hp ↦ hp
  let ρ : C(↥((S σ)ᶜ ∩ V σ), ↥(offCell l ∩ inChart l)) := ⟨(hfU.inter_inter hfV).restrict,
    (renumber d N (codim l) σ).continuous.restrict (hfU.inter_inter hfV)⟩
  have h₁ : ((linkDirection l).comp f').comp (ContinuousMap.inclusion (hsub σ)) =
      (normalDirection l).comp ρ := ContinuousMap.ext fun p ↦ Subtype.ext
    (linkDirection_apply p.2.2 (proj_eq_iff.mpr ⟨σ, rfl⟩))
  have h₂ : res (hsub σ) i (pull f' R i (pull (linkDirection l) R i s)) =
      pull ρ R i (pull (normalDirection l) R i s) := by
    rw [← pull_comp f', res_apply, ← pull_comp, h₁, pull_comp]
  rw [h₂]
  exact (pull_connecting (isOpen_notMem_cell l) (isOpen_inChart l) (offCell_union_inChart l) (hS σ)
    (hV σ) (hSV σ) (renumber d N (codim l) σ) hfU hfV _).symm

/-! ### Restrictions to the next links -/

/-- **The class of a link.** Let `l` have codimension `j = i + 1`. The link of `l` has a class `t`
of degree `i` that does not come from a point such that for all cells of type `a` and codimension
`j + 1` the restriction of `cellDelta t` to the link of `a` is not zero if and only if the number of
permutations `σ` with `x ∘ σ ∈ cell l` for some `x ∈ chart a` is odd. -/
theorem exists_linkClass (hl : codim l = j) (hj : j = i + 1) :
    ∃ t : H ↥(chartSet l \ cellSet l) i, ¬ IsConstant t ∧ ∀ a, ∀ h : codim a = j + 1,
      res (link_subset_chartUnion h) (i + 1) (cellDelta hl i t) ≠ 0 ↔
        Odd (rayPerms l a).card := by
  classical
  subst hl
  obtain ⟨s, hs⟩ := exists_not_isConstant_sphere ((card_gapIndex l).trans hj)
  refine ⟨pull (linkDirection l) R i s, not_isConstant_pull_linkDirection hs, fun a h ↦ ?_⟩
  have h₁ : pull (linkEquiv a).toHomotopyEquiv.toFun R (i + 1)
      (res (link_subset_chartUnion h) (i + 1) (cellDelta rfl i (pull (linkDirection l) R i s))) =
      ∑ σ, pull (linkMap h σ) R (i + 1) (orderedClass s) := by
    refine ((pull_comp (linkEquiv a).toHomotopyEquiv.toFun
      (ContinuousMap.inclusion (link_subset_chartUnion h)) R (i + 1) _).symm.trans
      (pull_comp (linkMap h 1) (upstairsProj d N (codim l)) R (i + 1) _)).trans ?_
    rw [pull_upstairsProj_cellDelta, map_sum]
    exact Finset.sum_congr rfl fun σ _ ↦ (pull_comp _ _ R (i + 1) (orderedClass s)).symm
  have hL : finrank F (H (Link a) (i + 1)) = 1 := by
    rw [← (pullHomotopyEquiv (linkEquiv a).toHomotopyEquiv (i + 1)).finrank_eq,
      (isLink_chartSet a).finrank_eq, h, hj]
    simp [linkDim]
  rw [← (pullHomotopyEquiv (linkEquiv a).toHomotopyEquiv (i + 1)).map_ne_zero_iff,
    pullHomotopyEquiv_apply, h₁, sum_ne_zero_iff_odd hL]
  refine iff_of_eq (congrArg (fun T : Finset _ ↦ Odd T.card) (Finset.ext fun σ ↦ ?_))
  rw [Finset.mem_filter]
  by_cases hσ : σ ∈ rayPerms l a
  · simp [hσ, pull_linkMap_ne_zero s h hs hσ]
  · simp [hσ, pull_linkMap_eq_zero s h hσ]

/-- In degree `i` every class of the link of a cell of codimension `i + 1` is the sum of a multiple
of a given class that does not come from a point and of a class that comes from a point. -/
theorem exists_isConstant_sub_smul (hl : codim l = i + 1) {t : H ↥(chartSet l \ cellSet l) i}
    (ht : ¬ IsConstant t) (x : H ↥(chartSet l \ cellSet l) i) :
    ∃ c : F, IsConstant (x - c • t) := by
  have hL := (isLink_chartSet l).finrank_eq i
  have := (isLink_chartSet l).finite i
  let K := LinearMap.range (pull (ContinuousMap.const ↥(chartSet l \ cellSet l) ()) R i).hom
  have hK : finrank F K = if i = 0 then 1 else 0 := by
    have hU := finrank_of_contractibleSpace (X := Unit) i
    rw [LinearMap.finrank_range_of_inj, hU.2]
    obtain ⟨z⟩ : Nonempty ↥(chartSet l \ cellSet l) := by
      by_contra hne
      rw [not_nonempty_iff] at hne
      rw [(isLink_zero (X := ↥(chartSet l \ cellSet l))).finrank_eq, hl] at hL
      simp [linkDim] at hL
    refine Function.LeftInverse.injective
      (g := pull (ContinuousMap.const Unit z) R i) fun u ↦ ?_
    exact (pull_comp _ _ R i u).symm.trans (pull_id u)
  have hlt : K < K ⊔ Submodule.span F {t} := by
    refine lt_of_le_of_ne le_sup_left fun h ↦ ht ?_
    have : t ∈ K := h ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self t)
    exact this
  have h₁ := Submodule.finrank_lt_finrank_of_lt hlt
  have htop : K ⊔ Submodule.span F {t} = ⊤ := Submodule.eq_top_of_finrank_eq (by
    refine le_antisymm (Submodule.finrank_le _) ?_
    rw [hL, hl]
    simp only [linkDim, ite_true]
    omega)
  obtain ⟨k, hk, v, hv, hx⟩ := Submodule.mem_sup.mp (htop ▸ Submodule.mem_top (x := x))
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
  exact ⟨c, by rw [← hx, add_sub_cancel_right]; exact hk⟩

end TopComb.ConfigurationCells
