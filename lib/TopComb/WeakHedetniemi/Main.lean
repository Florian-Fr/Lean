module

public import TopComb.WeakHedetniemi.EquivariantMap
public import TopComb.WeakHedetniemi.ProductColoring
public import Mathlib.Order.Filter.AtTopBot.Tendsto

/-!
# Products of graphs of large chromatic number with five colors

For every `n` there are finite graphs `G`, `H` of chromatic number more than `n` such that the
categorical product `G × H` has a proper coloring with `5` colors
(`TopComb.WeakHedetniemi.exists_tensor_colorable_five`). So the Poljak–Rödl function, the least
chromatic number of a product of two finite graphs of chromatic number at least `n`, is at most `5`
(`TopComb.WeakHedetniemi.poljakRodl_le_five`) and does not tend to infinity
(`TopComb.WeakHedetniemi.not_tendsto_poljakRodl`). This answers the weak form of the conjecture of
Hedetniemi in the negative.

The construction and the proof are due to S. Raanes. The graphs are finite subgraphs of generalized
Borsuk graphs of the antipodal map and of the multiplication by a complex number of prime order `p`
on a sphere of large dimension. An equivariant map from the product of the two spheres to a sphere
of small dimension, on which the generator is almost antipodal, gives the coloring.

Version 1 of the paper states the bound `4`, with a map to `S²` on which the cyclic group of order
`2 p` acts by `-1` on a line and by a rotation on a plane. The subgroup of order `p` has two fixed
points on this sphere, so every equivariant self-map has degree `±1` modulo `p` and is not
null-homotopic, and the map is not available in this way. Here `-1` acts on a plane and the target
is `S³`, for which `TopComb.WeakHedetniemi.exists_nullhomotopic_commuting_twist` gives the maps. The
Borsuk graph of `S³` has a proper coloring with `5` colors. J. A. Zeiss pointed out this step of
version 1 and reports a correction with the bound `5`.

## References

* S. Raanes, *Counterexamples to the weak Hedetniemi Conjecture*, arXiv:2608.07818.
* J. A. Zeiss, *Hedetniemi's conjecture for Shannon OR-capacity: counterexamples and asymptotic
  separation*, arXiv:2610.41977, Section 3.1.
* S. Poljak, V. Rödl, *On the arc-chromatic number of a digraph*, J. Combin. Theory Ser. B 31
  (1981), 190–198.
-/

@[expose] public section

open Metric TopComb.Examples TopComb.KneserProducts

namespace TopComb.WeakHedetniemi

/-- For a complex number `z` of odd prime order `p` there is a continuous map `F` from the product
of two copies of the unit sphere of `ℂᵐ` to `S³` such that `F (-x, z y)` has distance at least
`2 - π / p` from `F (x, y)`. -/
theorem exists_map_complexSphere_prod {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (m : ℕ)
    {z : sphere (0 : ℂ) 1} (hz : orderOf z = p) :
    ∃ F : C(ComplexSphere m × ComplexSphere m, Sphere 3),
      ∀ x y, 2 - Real.pi / p ≤ dist (F (-x, z • y)) (F (x, y)) := by
  refine exists_map_prod_dist hp hp2 (τ := fun x : ComplexSphere m => -x)
    (ω := fun y : ComplexSphere m => z • y) continuous_neg neg_neg
    (fun x h => ?_) (isometry_smul_complexSphere z).continuous (fun y => ?_) fun y h => ?_
  · have h1 : -x.1 = x.1 := congrArg Subtype.val h
    have h2 : (2 : ℂ) • x.1 = 0 := by
      rw [two_smul]
      nth_rw 1 [← h1]
      exact neg_add_cancel _
    exact ne_zero_of_mem_unit_sphere x ((smul_eq_zero.1 h2).resolve_left two_ne_zero)
  · refine (congrFun (smul_iterate z p) y).trans ?_
    change z ^ p • y = y
    rw [← hz, pow_orderOf_eq_one, one_smul]
  · have h1 := dist_smul_complexSphere z y
    rw [h, dist_self, eq_comm, norm_eq_zero, sub_eq_zero] at h1
    have h2 : z = 1 := Subtype.ext h1.symm
    rw [h2, orderOf_one] at hz
    exact hp.ne_one hz.symm

/-- **Products of graphs of large chromatic number with five colors.** For every `n` there are
finite graphs `G`, `H` of chromatic number more than `n` such that the categorical product `G × H`
has a proper coloring with `5` colors. -/
theorem exists_tensor_colorable_five (n : ℕ) :
    ∃ (V W : Type) (_ : Finite V) (_ : Finite W) (G : SimpleGraph V) (H : SimpleGraph W),
      n < G.chromaticNumber ∧ n < H.chromaticNumber ∧ (tensor G H).Colorable 5 :=
  exists_of_forall_exists_map
    (fun _ hp hp2 m _ hz => exists_map_complexSphere_prod hp hp2 m hz) n

/-- **The Poljak–Rödl function is at most `5`.** -/
theorem poljakRodl_le_five (n : ℕ) : poljakRodl n ≤ 5 := by
  obtain ⟨V, W, _, _, G, H, hG, hH, h⟩ := exists_tensor_colorable_five n
  exact_mod_cast (poljakRodl_le_chromaticNumber hG.le hH.le).trans h.chromaticNumber_le

/-- The Poljak–Rödl function does not tend to infinity: the weak form of the conjecture of
Hedetniemi does not hold. -/
theorem not_tendsto_poljakRodl : ¬ Filter.Tendsto poljakRodl Filter.atTop Filter.atTop := by
  intro h
  obtain ⟨n, hn⟩ := (h.eventually_gt_atTop 5).exists
  exact (poljakRodl_le_five n).not_gt hn

end TopComb.WeakHedetniemi
