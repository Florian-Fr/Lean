module

public import TauCeti.AlgebraicTopology.FundamentalGroup.WedgeSum
public import TauCeti.Topology.CWComplex.Classical.WedgeCircles
public import TopComb.GraphBraid.UnorderedLeaves
public import TopComb.Morse.Wedge

/-!
# Braid groups of graphs with one vertex of degree at least three

Let `Γ` be a connected finite graph with exactly one vertex of degree at least three. Then the space
of `n` ordered points and the space of `n` unordered points on `Γ` are homotopy equivalent to wedges
of circles, and the braid groups of `Γ` are free groups. The number of circles is `1 - χ`, and the
Euler characteristic `χ` is given by Gal's formula
`TopComb.Multigraph.mk_eulerChar_mul_one_sub_pow`. For the star with `k ≥ 3` legs, the space of `n`
unordered points is a wedge of
`(k - 1) * (n + k - 2).choose (k - 1) + 1 - (n + k - 1).choose (k - 1)` circles; this is the case
of a tree with one vertex of degree at least three of the computation of the homology of tree braid
groups by D. Farley.

## Main results

* `TopComb.nonempty_fundamentalGroup_sphereBouquet_mulEquiv`: the fundamental group of a wedge of
  `m` circles is free of rank `m`.
* `TopComb.Multigraph.exists_homotopyEquiv_sphereBouquet_unordered`,
  `TopComb.Multigraph.exists_homotopyEquiv_sphereBouquet_ordered`: **the configuration spaces are
  wedges of circles.**
* `TopComb.Multigraph.exists_braidGroup_mulEquiv_freeGroup`,
  `TopComb.Multigraph.exists_pureBraidGroup_mulEquiv_freeGroup`: **the braid groups are free.**
* `TopComb.Multigraph.nonempty_homotopyEquiv_unordered_star`,
  `TopComb.Multigraph.nonempty_braidGroup_star_mulEquiv`: **unordered points on a star.**

## References

* R. Ghrist, *Configuration spaces and braid groups on graphs in robotics*, arXiv:math/9905023.
* D. Farley and L. Sabalka, *Discrete Morse theory and graph braid groups*, arXiv:math/0410539.
* D. Farley, *Homology of tree braid groups*, in: Topological and Asymptotic Aspects of Group
  Theory, Contemp. Math. 394 (2006), 101–112.
* Ś. R. Gal, *Euler characteristic of the configuration space of a complex*, arXiv:math/0202143.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction TauCeti TopComb.InverseBundle
open AbstractSimplicialComplex TauCeti.AbstractSimplicialComplex
open scoped ContinuousMap PowerSeries

namespace TopComb

/-! ### Wedges of circles -/

/-- A wedge of `m` circles in the category of topological spaces is homotopy equivalent to the wedge
sum of `m` copies of the unit circle. -/
theorem nonempty_homotopyEquiv_wedgeSum_circle (m : ℕ) :
    Nonempty ((WedgeSum fun _ : Fin m => (1 : Circle)) ≃ₕ TopCat.sphereBouquet m 1) := by
  have h0 : ConnGE (WedgeSum fun _ : Fin m => (1 : Circle)) (((1 : ℕ) : ℤ) - 1) :=
    connGE_zero_iff.2 inferInstance
  refine (nonempty_homotopyEquiv_sphereBouquet_iff (d := 1)
    (fun i hi => WedgeSum.isEmpty_cell_circleCWComplex hi) h0).2 ?_
  rw [cwEulerChar_eq_sum_range _ (N := 2) fun i hi => WedgeSum.isEmpty_cell_circleCWComplex hi,
    Finset.sum_range_succ, Finset.sum_range_one, Nat.card_unique,
    Nat.card_congr WedgeSum.circleCellOneEquiv, Nat.card_fin]
  simp

/-- **The fundamental group of a wedge of `m` circles is free of rank `m`**, at every base point. -/
theorem nonempty_fundamentalGroup_sphereBouquet_mulEquiv (m : ℕ) (x : TopCat.sphereBouquet m 1) :
    Nonempty (FundamentalGroup (TopCat.sphereBouquet m 1) x ≃* FreeGroup (Fin m)) := by
  obtain ⟨e⟩ := nonempty_homotopyEquiv_wedgeSum_circle m
  let b := WedgeSum.base fun _ : Fin m => (1 : Circle)
  have : PathConnectedSpace (WedgeSum fun _ : Fin m => (1 : Circle)) := inferInstance
  exact ⟨(e.symm.fundamentalGroupMulEquiv x).trans
    ((FundamentalGroup.fundamentalGroupMulEquivOfPath (PathConnectedSpace.somePath _ b)).trans
      (WedgeSum.circleFundamentalGroupMulEquiv (Fin m)))⟩

/-- A path-connected order complex of a finite poset without chains of three elements is homotopy
equivalent to a wedge of circles. -/
theorem exists_homotopyEquiv_sphereBouquet_orderComplex {P : Type} [PartialOrder P] [Finite P]
    [PathConnectedSpace (orderComplex P).Realization] (h : ∀ s ∈ orderComplex P, s.card ≤ 2) :
    ∃ m, Nonempty ((orderComplex P).Realization ≃ₕ TopCat.sphereBouquet m 1) := by
  let : LinearOrder P := IsWellOrder.linearOrder WellOrderingRel
  let := realizationCWComplex (orderComplex P)
  have := finite_realizationCWComplex (orderComplex P)
  have : FiniteCWType (orderComplex P).Realization :=
    (Homeomorph.Set.univ (orderComplex P).Realization).symm.finiteCWType
  obtain ⟨J, ⟨e⟩⟩ := exists_homotopyEquiv_sphereWedge_univ (X := (orderComplex P).Realization)
    (k := 1) (fun i hi => ⟨fun c => by
      have h3 := (realizationCellEquiv (orderComplex P) i c).2
      have h4 := h _ (realizationCellEquiv (orderComplex P) i c).1.2
      omega⟩) (connGE_zero_iff.2 inferInstance)
  have := finite_of_homotopyEquiv_sphereWedge e
  obtain ⟨e'⟩ := nonempty_homeomorph_sphereBouquet J 1
  exact ⟨_, ⟨e.trans e'.toHomotopyEquiv⟩⟩

namespace Multigraph

variable {V E : Type} [Finite V] [Finite E]

/-! ### Configuration spaces -/

/-- **Unordered points on a graph with one vertex of degree at least three.** The space of `n`
unordered points on such a connected graph is homotopy equivalent to a wedge of `m` circles, where
`1 - m` is its Euler characteristic. -/
theorem exists_homotopyEquiv_sphereBouquet_unordered (Γ : Multigraph V E)
    [ConnectedSpace Γ.Realization] (hΓ : {v | 3 ≤ Γ.degree v}.ncard = 1) (n : ℕ) :
    ∃ m : ℕ, eulerChar (Γ.UnorderedPoints n) = 1 - m ∧
      Nonempty (Γ.UnorderedPoints n ≃ₕ TopCat.sphereBouquet m 1) := by
  obtain ⟨w, hw⟩ := ncard_eq_one.1 hΓ
  have hw' : ∃ w, 3 ≤ Γ.degree w := ⟨w, by have := mem_singleton w; rwa [← hw] at this⟩
  obtain ⟨V', E', _, _, Γ', ⟨f⟩, h1, h2⟩ := exists_homeomorph_degree_ne_two Γ hw'
  have h3 : {v | 2 ≤ Γ'.degree v} = {v | 3 ≤ Γ'.degree v} := by
    ext v
    have := h1 v
    simp only [mem_ofPred_eq]
    omega
  obtain ⟨e⟩ := nonempty_homotopyEquiv_unordered_leafFreeOrbit Γ' n
  have := nonempty_edge_of_degree hw'
  have := pathConnectedSpace_unorderedPoints (Γ := Γ) n
  let g := (unorderedConfigurationCongr f n).toHomotopyEquiv.trans e
  have : PathConnectedSpace (orderComplex (Pattern.leafFreeOrbit Γ' n)).Realization :=
    g.pathConnectedSpace
  obtain ⟨m, ⟨e'⟩⟩ := exists_homotopyEquiv_sphereBouquet_orderComplex
    (P := Pattern.leafFreeOrbit Γ' n) fun s hs =>
      (card_le_of_mem_orderComplex_leafFreeOrbit hs).trans (by rw [h3, h2, hΓ]; omega)
  refine ⟨m, ?_, ⟨g.trans e'⟩⟩
  rw [eulerChar_eq_of_homotopyEquiv_sphereBouquet (g.trans e')]
  ring

/-- **Ordered points on a graph with one vertex of degree at least three.** The space of `n` ordered
points on such a connected graph is homotopy equivalent to a wedge of `m` circles, where `1 - m` is
its Euler characteristic. -/
theorem exists_homotopyEquiv_sphereBouquet_ordered (Γ : Multigraph V E)
    [ConnectedSpace Γ.Realization] (hΓ : {v | 3 ≤ Γ.degree v}.ncard = 1) (n : ℕ) :
    ∃ m : ℕ, eulerChar (OrderedConfiguration Γ.Realization n) = 1 - m ∧
      Nonempty (OrderedConfiguration Γ.Realization n ≃ₕ TopCat.sphereBouquet m 1) := by
  obtain ⟨w, hw⟩ := ncard_eq_one.1 hΓ
  have hw' : ∃ w, 3 ≤ Γ.degree w := ⟨w, by have := mem_singleton w; rwa [← hw] at this⟩
  obtain ⟨V', E', _, _, Γ', ⟨f⟩, h1, h2⟩ := exists_homeomorph_degree_ne_two Γ hw'
  have h3 : {v | 2 ≤ Γ'.degree v} = {v | 3 ≤ Γ'.degree v} := by
    ext v
    have := h1 v
    simp only [mem_ofPred_eq]
    omega
  obtain ⟨e⟩ := nonempty_homotopyEquiv_orderComplex_leafFree Γ' n
  have := pathConnectedSpace_orderedPoints hw' n
  let g := (configurationCongr f n).toHomotopyEquiv.trans e
  have : PathConnectedSpace (orderComplex (Pattern.leafFree Γ' n)).Realization :=
    g.pathConnectedSpace
  obtain ⟨m, ⟨e'⟩⟩ := exists_homotopyEquiv_sphereBouquet_orderComplex
    (P := Pattern.leafFree Γ' n) fun s hs =>
      (card_le_of_mem_orderComplex_leafFree hs).trans (by rw [h3, h2, hΓ]; omega)
  refine ⟨m, ?_, ⟨g.trans e'⟩⟩
  rw [eulerChar_eq_of_homotopyEquiv_sphereBouquet (g.trans e')]
  ring

/-- **The braid groups of a graph with one vertex of degree at least three are free.** The rank is
`1 - χ`, where `χ` is the Euler characteristic of the space of unordered points. -/
theorem exists_braidGroup_mulEquiv_freeGroup (Γ : Multigraph V E)
    [ConnectedSpace Γ.Realization] (hΓ : {v | 3 ≤ Γ.degree v}.ncard = 1) (n : ℕ)
    (x : OrderedConfiguration Γ.Realization n) :
    ∃ m : ℕ, eulerChar (Γ.UnorderedPoints n) = 1 - m ∧
      Nonempty (Γ.BraidGroup n x ≃* FreeGroup (Fin m)) := by
  obtain ⟨m, hm, ⟨e⟩⟩ := exists_homotopyEquiv_sphereBouquet_unordered Γ hΓ n
  obtain ⟨φ⟩ := nonempty_fundamentalGroup_sphereBouquet_mulEquiv m (e (unorder x))
  exact ⟨m, hm, ⟨(e.fundamentalGroupMulEquiv _).trans φ⟩⟩

/-- **The pure braid groups of a graph with one vertex of degree at least three are free.** The rank
is `1 - χ`, where `χ` is the Euler characteristic of the space of ordered points. -/
theorem exists_pureBraidGroup_mulEquiv_freeGroup (Γ : Multigraph V E)
    [ConnectedSpace Γ.Realization] (hΓ : {v | 3 ≤ Γ.degree v}.ncard = 1) (n : ℕ)
    (x : OrderedConfiguration Γ.Realization n) :
    ∃ m : ℕ, eulerChar (OrderedConfiguration Γ.Realization n) = 1 - m ∧
      Nonempty (Γ.PureBraidGroup n x ≃* FreeGroup (Fin m)) := by
  obtain ⟨m, hm, ⟨e⟩⟩ := exists_homotopyEquiv_sphereBouquet_ordered Γ hΓ n
  obtain ⟨φ⟩ := nonempty_fundamentalGroup_sphereBouquet_mulEquiv m (e x)
  exact ⟨m, hm, ⟨(e.fundamentalGroupMulEquiv _).trans φ⟩⟩

/-! ### Stars -/

/-- The star is connected. -/
instance connectedSpace_starGraph {k : ℕ} [NeZero k] :
    ConnectedSpace (starGraph k).Realization := by
  have hj : ∀ x : (starGraph k).Realization, Joined (.vertex none) x := fun x => by
    obtain ⟨i, t, ht, rfl⟩ := exists_eq_char_starGraph (Nat.pos_of_neZero k) x
    refine ⟨⟨⟨fun s => (starGraph k).char i (s * t), (continuous_char i).comp (by fun_prop)⟩,
      ?_, ?_⟩⟩
    · simp [starGraph]
    · simp
  have : PathConnectedSpace (starGraph k).Realization :=
    ⟨⟨.vertex none⟩, fun x y => (hj x).symm.trans (hj y)⟩
  infer_instance

/-- The centre is the only vertex of a star of degree at least three. -/
theorem ncard_three_le_degree_starGraph {k : ℕ} (hk : 3 ≤ k) :
    {v | 3 ≤ (starGraph k).degree v}.ncard = 1 := by
  refine ncard_eq_one.2 ⟨none, ext fun v => ?_⟩
  cases v with
  | none => exact iff_of_true (by rwa [mem_ofPred_eq, degree_starGraph_none]) rfl
  | some i =>
    refine iff_of_false (fun h => ?_) fun h => by cases h
    rw [mem_ofPred_eq, degree_starGraph_some] at h
    omega

/-- **The Euler characteristic of the space of `n` unordered points on a star** with `d + 1`
legs. -/
theorem eulerChar_unordered_star (d n : ℕ) :
    eulerChar ((starGraph (d + 1)).UnorderedPoints n) =
      (n + d).choose d - d * (n + d - 1).choose d := by
  have h := mk_eulerChar_mul_one_sub_pow (starGraph (d + 1))
  simp only [Fintype.prod_option, degree_starGraph_none, degree_starGraph_some, Nat.cast_one,
    sub_self, map_zero, zero_mul, add_zero, Finset.prod_const_one, mul_one, Nat.card_fin] at h
  have h1 := congrArg (· * (PowerSeries.mk 1 : ℤ⟦X⟧) ^ (d + 1)) h
  rw [mul_assoc, ← mul_pow, mul_comm (1 - PowerSeries.X), PowerSeries.mk_one_mul_one_sub_eq_one,
    one_pow, mul_one, PowerSeries.mk_one_pow_eq_mk_choose_add] at h1
  have h2 := congrArg (PowerSeries.coeff n) h1
  rw [PowerSeries.coeff_mk, add_mul, one_mul, mul_right_comm, mul_assoc, map_add,
    PowerSeries.coeff_C_mul] at h2
  rw [h2]
  cases n with
  | zero =>
    rw [PowerSeries.coeff_zero_mul_X]
    rcases d with _ | d
    · simp
    · simp
  | succ n =>
    rw [PowerSeries.coeff_succ_mul_X]
    simp only [PowerSeries.coeff_mk]
    rw [show n + 1 + d - 1 = d + n by omega, show n + 1 + d = d + (n + 1) by omega]
    push_cast
    ring

/-- **Unordered points on a star.** The space of `n` unordered points on a star with `k ≥ 3` legs is
homotopy equivalent to a wedge of
`(k - 1) * (n + k - 2).choose (k - 1) + 1 - (n + k - 1).choose (k - 1)` circles. -/
theorem nonempty_homotopyEquiv_unordered_star {k : ℕ} (hk : 3 ≤ k) (n : ℕ) :
    Nonempty ((starGraph k).UnorderedPoints n ≃ₕ TopCat.sphereBouquet
      ((k - 1) * (n + k - 2).choose (k - 1) + 1 - (n + k - 1).choose (k - 1)) 1) := by
  have : NeZero k := ⟨by omega⟩
  obtain ⟨m, hm, h⟩ := exists_homotopyEquiv_sphereBouquet_unordered (starGraph k)
    (ncard_three_le_degree_starGraph hk) n
  obtain ⟨d, rfl⟩ : ∃ d, k = d + 1 := ⟨k - 1, by omega⟩
  rw [eulerChar_unordered_star] at hm
  have h1 : (n + d).choose d + m = d * (n + d - 1).choose d + 1 := by
    have : ((n + d).choose d + m : ℤ) = d * (n + d - 1).choose d + 1 := by linarith
    exact_mod_cast this
  rw [show n + (d + 1) - 2 = n + d - 1 by omega, show n + (d + 1) - 1 = n + d by omega,
    Nat.add_sub_cancel, ← h1, Nat.add_sub_cancel_left]
  exact h

/-- **The braid groups of a star are free**, and the rank of the braid group on `n` strands of the
star with `k ≥ 3` legs is `(k - 1) * (n + k - 2).choose (k - 1) + 1 - (n + k - 1).choose (k - 1)`.
-/
theorem nonempty_braidGroup_star_mulEquiv {k : ℕ} (hk : 3 ≤ k) (n : ℕ)
    (x : OrderedConfiguration (starGraph k).Realization n) :
    Nonempty ((starGraph k).BraidGroup n x ≃* FreeGroup (Fin
      ((k - 1) * (n + k - 2).choose (k - 1) + 1 - (n + k - 1).choose (k - 1)))) := by
  obtain ⟨e⟩ := nonempty_homotopyEquiv_unordered_star hk n
  obtain ⟨φ⟩ := nonempty_fundamentalGroup_sphereBouquet_mulEquiv _ (e (unorder x))
  exact ⟨(e.fundamentalGroupMulEquiv _).trans φ⟩

/-- Three points on a star with three legs: the braid group is free of rank three. -/
example (x : OrderedConfiguration (starGraph 3).Realization 3) :
    Nonempty ((starGraph 3).BraidGroup 3 x ≃* FreeGroup (Fin 3)) :=
  nonempty_braidGroup_star_mulEquiv le_rfl 3 x

end Multigraph

end TopComb
