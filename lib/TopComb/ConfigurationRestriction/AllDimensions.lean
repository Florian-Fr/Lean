module

public import TopComb.ConfigurationRestriction.CocycleCriterion
public import TopComb.ConfigurationRestriction.TreeSplitting

/-!
# The injectivity theorem in all dimensions

Let `d = k + 1 ≥ 2`. For all `m` the map `ρ_m : Pe(ℝ^d, 2^m)/𝒮_m → F(ℝ^d, 2^m)/𝔖_{2^m}` given by the
Ptolemaic epicycles induces an injective map in mod-2 cohomology
(`pull_orbitSphereEpicycles_injective`). This is Theorem 4.1 of the source.

By the criterion of `CocycleCriterion` one needs a bound for the cocycles that are zero on all cells
`l` with `l c = 0`, where `c` is the middle gap, modulo coboundaries. Such a cocycle is a coboundary
if it vanishes also at the critical cells with `l c ≠ 0` (`splitRank_le_card`), and the number of
these cells is at most `C(m + k, m + 1)` (`card_critical_le`).

* `finrank_ker_halfMap_eq`: the kernel of the restriction to pairs of configurations of `2^m`
  points has the dimension `C(m + k, m + 1)`.

See Section 4 of P. V. M. Blagojević, F. R. Cohen, M. C. Crabb, W. Lück and G. M. Ziegler,
*Equivariant cohomology of configuration spaces mod 2* (2021), arXiv:2004.12350.
-/

@[expose] public section

noncomputable section

open Module
open TopComb.Height
open TopComb.Postnikov (pull)
open TopComb.ConfigurationCells

namespace TopComb.ConfigurationRestriction

variable {k N m : ℕ}

open Classical in
/-- The dimension of the space of the cocycles that are zero on all `l` with `l c = 0`, modulo
coboundaries, is at most the number of the critical cells with `l c ≠ 0`. -/
theorem splitRank_le_card (d : ℕ) (c : Fin N) (i : ℕ) : splitRank d c i ≤
    (((shapePairing d N).unmatched.filter fun l ↦ (l c).1 ≠ 0).filter
      fun l ↦ codim l = i + 1).card := by
  let T := ((shapePairing d N).unmatched.filter fun l ↦ (l c).1 ≠ 0).filter
    fun l ↦ codim l = i + 1
  let r : (CellIndex d N (i + 1) → F) →ₗ[F] ({l // l ∈ T} → F) :=
    LinearMap.funLeft F F fun l ↦ ⟨l.1, (Finset.mem_filter.mp l.2).2⟩
  let Z := splitCocycles d c (i + 1)
  have hker : LinearMap.ker (r.domRestrict Z) ≤
      (Z ⊓ LinearMap.range (coboundary d N i)).comap Z.subtype := by
    rintro ⟨z, hz⟩ hr
    refine ⟨hz, (shapePairing d N).mem_range_coboundary
      (fun a ha l hl ↦ even_card_of_mem_unmatched ha l hl) z hz.2 fun a ha ↦ ?_⟩
    by_cases h : (a.1 c).1 = 0
    · exact hz.1 a h
    · exact congrFun hr ⟨a.1, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨ha, h⟩, a.2⟩⟩
  have h₁ := Submodule.finrank_mono hker
  rw [(Submodule.comapSubtypeEquivOfLe
    (inf_le_left : Z ⊓ LinearMap.range (coboundary d N i) ≤ Z)).finrank_eq] at h₁
  have h₂ := LinearMap.finrank_range_add_finrank_ker (r.domRestrict Z)
  have h₃ := Submodule.finrank_le (LinearMap.range (r.domRestrict Z))
  rw [finrank_fintype_fun_eq_card, Fintype.card_coe] at h₃
  exact Nat.sub_le_iff_le_add.mpr (h₂.symm.le.trans (add_le_add h₃ h₁))

/-- **The bound for the cocycles.** Let `N + 1 = 2^{m+1}` and `c + 1 = 2^m`. The cocycles of
positive degree that are zero on all `l` with `l c = 0` form, modulo coboundaries, a space of
dimension at most `C(m + k, m + 1)`. -/
theorem sum_splitRank_le {c : Fin N} (hN : N + 1 = 2 ^ (m + 1)) (hc : c.1 + 1 = 2 ^ m) (n : ℕ) :
    ∑ i ∈ Finset.range n, splitRank (k + 1) c i ≤ (m + k).choose (m + 1) := by
  classical
  refine le_trans ?_ (card_critical_le (k := k) hN hc)
  refine (Finset.sum_le_sum fun i _ ↦ splitRank_le_card (k + 1) c i).trans ?_
  rw [← Finset.card_biUnion fun i _ j _ hij ↦ Finset.disjoint_left.mpr fun l hi hj ↦ hij (by
    have h₁ := (Finset.mem_filter.mp hi).2
    have h₂ := (Finset.mem_filter.mp hj).2
    omega)]
  exact Finset.card_le_card (Finset.biUnion_subset.mpr fun i _ ↦ Finset.filter_subset _ _)

/-- **Theorem 4.1 of arXiv:2004.12350.** Let `d = k + 1 ≥ 2` and `0 < ε < 1/3`. For all `m` the map
`ρ_m : Pe(ℝ^d, 2^m)/𝒮_m → F(ℝ^d, 2^m)/𝔖_{2^m}` given by the Ptolemaic epicycles induces an injective
map in mod-2 cohomology. -/
theorem pull_orbitSphereEpicycles_injective {ε : ℝ} (hk : 1 ≤ k) (h0 : 0 < ε) (h1 : ε < 1 / 3)
    (m i : ℕ) : Function.Injective (pull (orbitSphereEpicycles k h0 h1 m) R i) :=
  pull_orbitSphereEpicycles_injective_of_cocycles hk h0 h1
    (fun _ _ _ hN hc ↦ sum_splitRank_le hN hc _) m i

/-- **The kernel of the restriction to pairs of configurations.** For `d = k + 1 ≥ 2` and `s = -e₀`
the kernel of `μ_s^*` in the whole cohomology ring has the dimension `C(m + k, m + 1)`. -/
theorem finrank_ker_halfMap_eq (hk : 1 ≤ k) (m : ℕ) :
    finrank F (LinearMap.ker (pullLinear (halfMap k m (leftPole k)))) =
      (m + k).choose (m + 1) := by
  refine le_antisymm ?_ (choose_le_finrank_ker hk m (leftPole k))
  have key {n : ℕ} (h : 2 ^ m + 2 ^ m = n) (hn : n = 2 ^ (m + 1)) : finrank F (LinearMap.ker
      (pullLinear ((castMap (k + 1) h).comp (spherePairAt k (2 ^ m) (2 ^ m) (leftPole k))))) ≤
        (m + k).choose (m + 1) := by
    have h2 := Nat.one_le_two_pow (n := m)
    obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
    let c : Fin N := ⟨2 ^ m - 1, by omega⟩
    have hc : c.1 + 1 = 2 ^ m := Nat.sub_add_cancel h2
    exact (finrank_ker_pullLinear_splitMap_le h hc).trans (sum_splitRank_le hn hc _)
  exact key _ rfl

end TopComb.ConfigurationRestriction
