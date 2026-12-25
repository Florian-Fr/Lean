module

public import TopComb.ConfigurationRestriction.SeparatedConfigurations
public import TopComb.ConfigurationRestriction.SplitCells

/-!
# Cocycles for the kernel of the restriction to pairs of configurations

Let `d = k + 1` and `a + b = N + 1` with `a, b ≥ 1`, and let `c` be the gap between the points `a`
and `a + 1`. The map `μ_s : F(ℝ^d, a)/𝔖_a × F(ℝ^d, b)/𝔖_b → F(ℝ^d, a + b)/𝔖_{a+b}` places the two
configurations in disjoint balls; here `s` is the negative of the first basis vector.

* `exists_cocycle_of_pull_eq_zero`: a class `x` of positive degree with `μ_s^* x = 0` is represented
  by a cocycle `z` of the complex of the cells with `z l = 0` for all `l` with `l c = 0`;
* `finrank_ker_add_le`: hence the dimension of the kernel of `μ_s^*` in degree `i + 1` is at most
  the dimension of the space of these cocycles modulo the coboundaries among them.

In terms of words the restriction of a cochain to the `l` with `l c = 0` is the deconcatenation. See
Section 4 of P. V. M. Blagojević, F. R. Cohen, M. C. Crabb, W. Lück and G. M. Ziegler, *Equivariant
cohomology of configuration spaces mod 2* (2021), arXiv:2004.12350.
-/

@[expose] public section

noncomputable section

open Module Topology
open TopComb.Height (F R H)
open TopComb.Geometry (Vec Conf UnorderedEuclidean)
open TopComb.Postnikov (pull pull_comp)
open TopComb.ConfigurationCells

namespace TopComb.ConfigurationRestriction

variable {k a b N i : ℕ} {c : Fin N}

/-- The charts with `l c = 0` consist of configurations with separated first coordinates. -/
theorem chartSet_subset_separatedSet {l : Fin N → Fin (k + 1)} (hc : c.1 + 1 = a)
    (hl : (l c).1 = 0) : chartSet l ⊆ separatedSet k a (N + 1) := by
  rintro _ ⟨p, hp, rfl⟩
  refine ⟨p, fun q q' h1 h2 ↦ ?_, rfl⟩
  have h := first_lt_of_mem_chart hp hl (p := q) (q := q') (by omega) (by omega)
  rwa [show l c = 0 from Fin.ext hl] at h

variable (k) in
/-- The map `μ_s` for `s = -e₀`, with values in the configurations of `N + 1 = a + b` points. -/
def splitMap (h : a + b = N + 1) : C(UnorderedEuclidean (k + 1) a × UnorderedEuclidean (k + 1) b,
    UnorderedEuclidean (k + 1) (N + 1)) :=
  (castMap (k + 1) h).comp (spherePairAt k a b (leftPole k))

/-- **Cocycles for the kernel of `μ_s^*`.** -/
theorem exists_cocycle_of_pull_eq_zero (h : a + b = N + 1) (hc : c.1 + 1 = a)
    {x : H (UnorderedEuclidean (k + 1) (N + 1)) (i + 1)}
    (hx : pull (splitMap k h) R (i + 1) x = 0) :
    ∃ z : CellIndex (k + 1) N (i + 1) → F, (∀ l, (l.1 c).1 = 0 → z l = 0) ∧
      coboundary (k + 1) N (i + 1) z = 0 ∧ cellClassMap (k + 1) N i z =
        pull (.subtypeVal (chartUnion (upTo (k + 1) N (i + 1)))) R (i + 1) x := by
  have h1 := pull_separatedSet_eq_zero h hx
  have hsub : chartUnion (splitTo (k + 1) c (i + 1)) ⊆ separatedSet k a (N + 1) :=
    Set.iUnion₂_subset fun l hl ↦ chartSet_subset_separatedSet hc (mem_splitTo.1 hl).2
  obtain ⟨z, hz, hzx⟩ := exists_cellClassMap_eq_of_res (c := c)
    (pull (.subtypeVal (chartUnion (upTo (k + 1) N (i + 1)))) R (i + 1) x) (by
      refine .trans (pull_comp (ContinuousMap.inclusion (chartUnion_mono (splitTo_subset _ c _)))
        (.subtypeVal _) R (i + 1) x).symm ?_
      refine .trans (pull_comp (ContinuousMap.inclusion hsub) (.subtypeVal _) R (i + 1) x) ?_
      rw [h1, map_zero])
  refine ⟨z, hz, ?_, hzx⟩
  rw [← linkValues_cellClassMap, LinearMap.comp_apply, hzx]
  exact LinearMap.mem_ker.1 ((range_pull_upTo (k + 1) N i).le ⟨x, rfl⟩)

/-- The cocycles of degree `j` that are zero on all `l` with `l c = 0`. -/
def splitCocycles (d : ℕ) (c : Fin N) (j : ℕ) : Submodule F (CellIndex d N j → F) where
  carrier := {z | (∀ l, (l.1 c).1 = 0 → z l = 0) ∧ coboundary d N j z = 0}
  add_mem' := fun ⟨h1, h2⟩ ⟨h3, h4⟩ ↦
    ⟨fun l hl ↦ by rw [Pi.add_apply, h1 l hl, h3 l hl, add_zero], by rw [map_add, h2, h4, add_zero]⟩
  zero_mem' := ⟨fun _ _ ↦ rfl, map_zero _⟩
  smul_mem' := fun r _ ⟨h1, h2⟩ ↦
    ⟨fun l hl ↦ by rw [Pi.smul_apply, h1 l hl, smul_zero], by rw [map_smul, h2, smul_zero]⟩

/-- **A bound for the kernel of `μ_s^*`** in positive degrees: its dimension is at most the
dimension of the space of the cocycles that are zero on all `l` with `l c = 0`, modulo the
coboundaries among them. -/
theorem finrank_ker_add_le (h : a + b = N + 1) (hc : c.1 + 1 = a) (i : ℕ) :
    finrank F (LinearMap.ker (pull (splitMap k h) R (i + 1)).hom) +
        finrank F ↥(splitCocycles (k + 1) c (i + 1) ⊓ LinearMap.range (coboundary (k + 1) N i)) ≤
      finrank F (splitCocycles (k + 1) c (i + 1)) := by
  let r := (pull (.subtypeVal (chartUnion (upTo (k + 1) N (i + 1)))) R (i + 1)).hom
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = splitCocycles (k + 1) c (i + 1) := ⟨_, rfl⟩
  have h1 : (LinearMap.ker (pull (splitMap k h) R (i + 1)).hom).map r ≤
      Z.map (cellClassMap (k + 1) N i) := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨z, hz, hz', h2⟩ := exists_cocycle_of_pull_eq_zero h hc hx
    exact ⟨z, hZ ▸ ⟨hz, hz'⟩, h2⟩
  rw [← hZ]
  have h2 := Submodule.finrank_mono h1
  rw [← (Submodule.equivMapOfInjective r (pull_upTo_injective (k + 1) N i) _).finrank_eq] at h2
  have h3 := LinearMap.finrank_range_add_finrank_ker ((cellClassMap (k + 1) N i).domRestrict Z)
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict, ker_cellClassMap] at h3
  have h4 := (Submodule.comapSubtypeEquivOfLe
    (inf_le_left : Z ⊓ LinearMap.range (coboundary (k + 1) N i) ≤ Z)).finrank_eq
  rw [Submodule.comap_inf, Submodule.comap_subtype_self, top_inf_eq] at h4
  exact (add_le_add h2 h4.symm.le).trans h3.le

/-! ### Degree zero -/

theorem nonempty_unordered (k n : ℕ) : Nonempty (UnorderedEuclidean (k + 1) n) := by
  cases n with
  | zero => exact ⟨Configuration.proj (k + 1) 0 ⟨Fin.elim0, fun i ↦ i.elim0⟩⟩
  | succ n =>
    obtain ⟨p, hp⟩ := nonempty_cell (0 : Fin n → Fin (k + 1))
    exact ⟨proj (k + 1) n ⟨p, injective_of_mem_chart (cell_subset_chart _ hp)⟩⟩

/-- In degree zero `μ_s^*` is injective. -/
theorem eq_zero_of_pull_splitMap_zero (h : a + b = N + 1)
    {x : H (UnorderedEuclidean (k + 1) (N + 1)) 0} (hx : pull (splitMap k h) R 0 x = 0) :
    x = 0 := by
  have h₁ : finrank F (H (UnorderedEuclidean (k + 1) (N + 1)) 0) = 1 := by
    obtain ⟨e⟩ := nonempty_linearEquiv_cohomology_zero (k + 1) N
    rw [e.finrank_eq, coboundary_zero, LinearMap.ker_zero, finrank_top,
      finrank_fintype_fun_eq_card, Fintype.card_eq_one_iff]
    refine ⟨⟨0, by simp [codim]⟩, fun l ↦ Subtype.ext (funext fun q ↦ Fin.ext ?_)⟩
    exact Finset.sum_eq_zero_iff.1 l.2 q (Finset.mem_univ q)
  obtain ⟨u, hu⟩ := exists_value_eq (fun _ : UnorderedEuclidean (k + 1) (N + 1) ↦ (1 : F))
    fun _ _ _ ↦ rfl
  obtain ⟨y⟩ := nonempty_unordered k a
  obtain ⟨z⟩ := nonempty_unordered k b
  have hv := congrArg (value (y, z)) hx
  have hu0 : u ≠ 0 := by
    rintro rfl
    exact zero_ne_one ((map_zero (value (splitMap k h (y, z)))).symm.trans (hu _))
  obtain ⟨r, rfl⟩ := exists_smul_eq_of_finrank_eq_one h₁ hu0 x
  rw [value_pull, map_smul, hu, map_zero, smul_eq_mul, mul_one] at hv
  rw [hv, zero_smul]

end TopComb.ConfigurationRestriction
