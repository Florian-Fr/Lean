module

public import TopComb.GraphAsymptotics.MultiplicityGrowth
public import TopComb.GraphAsymptotics.PaddedEstimate
public import TopComb.GraphBraid.OneVertex

/-!
# The growth of multiplicities in the homology of pure graph braid groups

Let `Γ` be a connected finite graph and let `F` be a field of characteristic zero. For a partition
`l` of `n`, the number `multConf F Γ l i k` is the multiplicity of the Specht module of the padded
partition `l[k] = (k - n, l₁, l₂, …)` in the homology `H_i(F_k(Γ); F)` of the space of `k` ordered
points on `Γ`. Let `Δ^i` be the maximal number of components of the graphs `Γ_S`, where `S` is a set
of `i` vertices of degree at least three and `Γ_S` arises from `Γ` if every vertex in `S` is
replaced by one leaf for each end of an edge.

If `Δ^i > 1`, then the multiplicity is a multiple of `k ^ (n + Δ^i - 1)` up to terms of smaller
growth, with a coefficient that is a sum over the sets `S` with `Δ^S = Δ^i`. The coefficient is zero
if `n > 0` and if in all these graphs `Γ_S` every component contains a vertex of degree at least
three. Hence the statement is an estimate of the difference.

## Main results

* `TopComb.Multigraph.isLittleO_multConf_sub_sum_explode`: **the multiplicities in terms of the
  graphs `Γ_S`.**
* `TopComb.Multigraph.isLittleO_multConf_sub`: **the leading term of the multiplicities.**
* `TopComb.Multigraph.isLittleO_multConf_sub_choose`,
  `TopComb.Multigraph.isLittleO_multConf_sub_of_maxEssential_le`: the two cases of Theorem 1.3 of
  arXiv:2510.00201.
* `TopComb.Multigraph.isEquivalent_multConf`: the first case as an equivalence.
* `TopComb.Multigraph.isEquivalent_finrank_unordered`: the Betti numbers of the spaces of unordered
  points.
* `TopComb.Multigraph.isEquivalent_multConf_starGraph`: the leading term for stars.

## References

* L. Hainaut, B. Knudsen, N. Wawrykow, *Representation asymptotics in the homology of pure graph
  braid groups*, arXiv:2510.00201, Theorems 1.1 and 1.3.
-/

@[expose] public section

noncomputable section

open Module TauCeti TopComb.InverseBundle TopComb.GraphAsymptotics Asymptotics Filter
open scoped Nat

namespace TopComb.Multigraph

variable {V E : Type} [Fintype V] {i n : ℕ}

/-! ### The coefficients -/

section Coefficients

variable {Γ : Multigraph V E}

/-- The number of multisets of `n` elements of a set with `Λ` elements as a binomial coefficient, in
the convention `binom (-1) (-1) = 1`. -/
theorem multichoose_eq_choose {Λ : ℕ} (h : n = 0 ∨ 0 < Λ) :
    Λ.multichoose n = (n + Λ - 1).choose (Λ - 1) := by
  rcases Nat.eq_zero_or_pos Λ with rfl | hΛ
  · obtain rfl := h.resolve_right (lt_irrefl 0)
    simp
  · rw [Nat.multichoose_eq, ← Nat.choose_symm_of_eq_add (by omega : Λ + n - 1 = Λ - 1 + n),
      add_comm Λ n]

theorem prod_degree_sub_two_pos {S : Finset V} (hS : S ∈ Γ.essentialSets i) :
    0 < ∏ w ∈ S, ((Γ.degree w : ℝ) - 2) :=
  Finset.prod_pos fun w hw => by
    have h : (3 : ℝ) ≤ Γ.degree w := mod_cast (mem_essentialSets.1 hS).1 w hw
    linarith

end Coefficients

variable [Finite E] (F : Type) [Field F] [CharZero F] (Γ : Multigraph V E)
  [ConnectedSpace Γ.Realization]

/-! ### The invariants of labellings -/

/-- **The invariants of labellings.** Let `Γ` be a connected finite graph with `Δ^i > 1`. For the
contents `c = paddedContent k α` with fixed `α`, the dimension of the space of the classes in
`H_i(F_k(Γ))` that are fixed by the permutations that preserve a labelling with content `c` is, up
to `o(k ^ (card α + Δ^i - 1))`, the sum over the sets `S` of `i` vertices of degree at least three
of `∏_{w ∈ S} (d(w) - 2)` times the number `partCount E^S Λ^S c`. -/
theorem isLittleO_labelledBetti_sub_partCount (hi : 1 < Γ.maxComponents i) :
    (fun c => (labelledBetti F Γ i c : ℝ) - ∑ S ∈ Γ.essentialSets i,
      (∏ w ∈ S, ((Γ.degree w : ℝ) - 2)) * partCount (Γ.numEssential S) (Γ.numInessential S) c)
        =o[paddedScale.filter] paddedScale.scale (Γ.maxComponents i - 1) := by
  obtain ⟨w, hw⟩ := exists_three_le_degree_of_one_lt_maxComponents hi
  obtain ⟨V', E', _, _, Γ', g, hg, f, -⟩ := Γ.exists_isSmoothing ⟨w, hw⟩
  have := f.surjective.connectedSpace f.continuous
  let := Fintype.ofFinite V'
  let := Fintype.ofFinite E'
  obtain ⟨w', rfl⟩ : w ∈ Set.range g := hg.range_eq ▸ (show Γ.degree w ≠ 2 by omega)
  rw [hg.degree_eq] at hw
  have : Nonempty E' := nonempty_edges_of_degree (by omega : 0 < Γ'.degree w')
  rw [hg.maxComponents_eq] at hi
  obtain ⟨l, hl, hl', h⟩ := exists_isLittleO_letterDim_iteratedCone_sub_partCount F Γ' ⟨w', hw⟩
    hg.degree_ne_two hi
  exact hg.isLittleO_labelledBetti_sub_partCount F f
    (isLittleO_labelledBetti_sub_partCount_of_letterDim F (fun v => Γ'.degree_ne_zero v)
      (by omega) hl hl' h)

/-! ### The multiplicities -/

section Multiplicities

variable {Γ} (l : n.Partition) (hi : 1 < Γ.maxComponents i)
include hi

/-- **The multiplicities in terms of exploded graphs**, Theorem 1.1 of arXiv:2510.00201 for the
multiplicities. Let `Γ` be a connected finite graph, let `F` be a field of characteristic zero, and
let `Δ^i > 1`. Let `l` be a partition of `n`. Then the multiplicity of the Specht module of `l[k]`
in `H_i(F_k(Γ))` is, up to `o(k ^ (n + Δ^i - 1))`, the sum over the sets `S` of `i` vertices of
degree at least three of `∏_{w ∈ S} (d(w) - 2)` times the multiplicity in `H_0(F_k(Γ_S))`. The
condition `Δ^i > 1` implies that `Γ` is not a circle. -/
theorem isLittleO_multConf_sub_sum_explode :
    (fun k => (multConf F Γ l i k : ℝ) - ∑ S ∈ Γ.essentialSets i,
      (∏ w ∈ S, ((Γ.degree w : ℝ) - 2)) * multConf F (Γ.explode S) l 0 k) =o[atTop] fun k : ℕ =>
        (k : ℝ) ^ (n + (Γ.maxComponents i - 1)) := by
  obtain ⟨w, hw⟩ := exists_three_le_degree_of_one_lt_maxComponents hi
  have : Nonempty E := nonempty_edges_of_degree (by omega : 0 < Γ.degree w)
  exact isLittleO_multConf_sub_sum_explode_of_partCount F
    (isLittleO_labelledBetti_sub_partCount F Γ hi) ⟨w, by omega⟩ l

/-- **The leading term of the multiplicities**, Theorem 1.3 of arXiv:2510.00201 in a form without
conditions on `l`. Let `Γ` be a connected finite graph, let `F` be a field of characteristic zero,
and let `Δ^i > 1`. For a partition `l` of `n`, the multiplicity of the Specht module of `l[k]` in
`H_i(F_k(Γ))` is, up to `o(k ^ (n + Δ^i - 1))`, equal to
`(∑_S dim V_l / (n + Δ^i - 1)! * multichoose Λ^S n * ∏_{w ∈ S} (d(w) - 2)) * k ^ (n + Δ^i - 1)`,
where the sum is over the sets `S` of `i` vertices of degree at least three with `Δ^S = Δ^i`. The
number `multichoose Λ^S n` of the multisets of `n` elements of a set with `Λ^S` elements is zero for
`Λ^S = 0` and `n > 0`. -/
theorem isLittleO_multConf_sub :
    (fun k => (multConf F Γ l i k : ℝ) -
      (∑ S ∈ (Γ.essentialSets i).filter fun S : Finset V => Γ.numComponents S = Γ.maxComponents i,
        (finrank F (spechtModule (R := F) l) : ℝ) / (n + (Γ.maxComponents i - 1))! *
          (Γ.numInessential S).multichoose n * ∏ w ∈ S, ((Γ.degree w : ℝ) - 2)) *
        (k : ℝ) ^ (n + (Γ.maxComponents i - 1))) =o[atTop] fun k : ℕ =>
          (k : ℝ) ^ (n + (Γ.maxComponents i - 1)) := by
  obtain ⟨w, hw⟩ := exists_three_le_degree_of_one_lt_maxComponents hi
  have : Nonempty E := nonempty_edges_of_degree (by omega : 0 < Γ.degree w)
  exact isLittleO_multConf_sub_of_partCount F (isLittleO_labelledBetti_sub_partCount F Γ hi)
    (by omega) l

/-- **Theorem 1.3 of arXiv:2510.00201, the first case**: the partition `l` is empty, or `Λ^S > 0`
for all `S` with `Δ^S = Δ^i`. The coefficients are binomial coefficients, in the convention
`binom (-1) (-1) = 1`. -/
theorem isLittleO_multConf_sub_choose (hl : n = 0 ∨ ∀ S ∈ Γ.essentialSets i,
    Γ.numComponents S = Γ.maxComponents i → 0 < Γ.numInessential S) :
    (fun k => (multConf F Γ l i k : ℝ) -
      (∑ S ∈ (Γ.essentialSets i).filter fun S : Finset V => Γ.numComponents S = Γ.maxComponents i,
        (finrank F (spechtModule (R := F) l) : ℝ) / (n + (Γ.maxComponents i - 1))! *
          (n + Γ.numInessential S - 1).choose (Γ.numInessential S - 1) *
            ∏ w ∈ S, ((Γ.degree w : ℝ) - 2)) *
        (k : ℝ) ^ (n + (Γ.maxComponents i - 1))) =o[atTop] fun k : ℕ =>
          (k : ℝ) ^ (n + (Γ.maxComponents i - 1)) := by
  refine (isLittleO_multConf_sub F l hi).congr_left fun k => ?_
  refine congrArg (_ - · * _) (Finset.sum_congr rfl fun S hS => ?_)
  rw [Finset.mem_filter] at hS
  rw [multichoose_eq_choose (hl.imp_right fun h => h S hS.1 hS.2)]

/-- **Theorem 1.3 of arXiv:2510.00201, the second case**: the size of `l` is at least `E^i`. The sum
is over the sets `S` with `Δ^S = Δ^i` and `Λ^S > 0`. -/
theorem isLittleO_multConf_sub_of_maxEssential_le (hl : Γ.maxEssential i ≤ n) :
    (fun k => (multConf F Γ l i k : ℝ) -
      (∑ S ∈ (Γ.essentialSets i).filter fun S : Finset V =>
          Γ.numComponents S = Γ.maxComponents i ∧ 0 < Γ.numInessential S,
        (finrank F (spechtModule (R := F) l) : ℝ) / (n + (Γ.maxComponents i - 1))! *
          (n + Γ.numInessential S - 1).choose (Γ.numInessential S - 1) *
            ∏ w ∈ S, ((Γ.degree w : ℝ) - 2)) *
        (k : ℝ) ^ (n + (Γ.maxComponents i - 1))) =o[atTop] fun k : ℕ =>
          (k : ℝ) ^ (n + (Γ.maxComponents i - 1)) := by
  obtain ⟨w, hw⟩ := exists_three_le_degree_of_one_lt_maxComponents hi
  have : Nonempty E := nonempty_edges_of_degree (by omega : 0 < Γ.degree w)
  refine (isLittleO_multConf_sub F l hi).congr_left fun k => ?_
  congr 2
  rw [← Finset.filter_filter]
  refine (Finset.sum_filter_of_ne (p := fun S : Finset V => 0 < Γ.numInessential S)
    fun S hS h => ?_).symm.trans (Finset.sum_congr rfl fun S hS => ?_)
  · rw [Finset.mem_filter] at hS
    by_contra h0
    have h1 : Γ.numInessential S = 0 := by omega
    have h2 := numComponents_eq_add (exists_ends_eq (Γ := Γ)) (S : Set V)
    have h3 := Γ.numEssential_le_maxEssential hS.1
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact h (by rw [h1, Nat.multichoose_zero_succ, Nat.cast_zero, mul_zero, zero_mul])
  · rw [multichoose_eq_choose (Or.inr (Finset.mem_filter.1 hS).2)]

/-- **The leading term of the multiplicities as an equivalence.** If `l` is empty, or if `Λ^S > 0`
for all `S` with `Δ^S = Δ^i`, then the coefficient in Theorem 1.3 of arXiv:2510.00201 is positive.
Hence the multiplicity is asymptotically equivalent to the leading term. -/
theorem isEquivalent_multConf (hl : n = 0 ∨ ∀ S ∈ Γ.essentialSets i,
    Γ.numComponents S = Γ.maxComponents i → 0 < Γ.numInessential S) :
    (fun k => (multConf F Γ l i k : ℝ)) ~[atTop] fun k : ℕ =>
      (∑ S ∈ (Γ.essentialSets i).filter fun S : Finset V => Γ.numComponents S = Γ.maxComponents i,
        (finrank F (spechtModule (R := F) l) : ℝ) / (n + (Γ.maxComponents i - 1))! *
          (n + Γ.numInessential S - 1).choose (Γ.numInessential S - 1) *
            ∏ w ∈ S, ((Γ.degree w : ℝ) - 2)) *
        (k : ℝ) ^ (n + (Γ.maxComponents i - 1)) := by
  have hne : (Γ.essentialSets i).Nonempty := by
    by_contra h
    rw [maxComponents, Finset.not_nonempty_iff_eq_empty.1 h, Finset.sup_empty] at hi
    exact absurd hi (Nat.not_lt_zero 1)
  obtain ⟨S, hS, hS'⟩ := Finset.exists_mem_eq_sup _ hne fun S : Finset V => Γ.numComponents S
  have hd : 0 < (finrank F (spechtModule (R := F) l) : ℝ) := by
    rw [finrank_spechtModule_eq]
    exact mod_cast finrank_spechtModule_pos l
  refine (isLittleO_multConf_sub_choose F l hi hl).trans_isBigO
    ((isBigO_refl _ _).const_mul_right (ne_of_gt (Finset.sum_pos (fun T hT => ?_)
      ⟨S, Finset.mem_filter.2 ⟨hS, hS'.symm⟩⟩)))
  rw [Finset.mem_filter] at hT
  have h1 : 0 < (n + Γ.numInessential T - 1).choose (Γ.numInessential T - 1) :=
    Nat.choose_pos (by
      have := hl.imp_right fun h => h T hT.1 hT.2
      omega)
  have h2 := prod_degree_sub_two_pos hT.1
  positivity

end Multiplicities

/-! ### Unordered points and stars -/

/-- **The Betti numbers of the spaces of unordered points.** Let `Γ` be a connected finite graph,
let `F` be a field of characteristic zero, and let `Δ^i > 1`. The `i`-th Betti number of the space
of `k` unordered points is asymptotically equivalent to
`(∑_S 1 / (Δ^i - 1)! * ∏_{w ∈ S} (d(w) - 2)) * k ^ (Δ^i - 1)`, where the sum is over the sets `S` of
`i` vertices of degree at least three with `Δ^S = Δ^i`. This is the case of the empty partition in
Theorem 1.3 of arXiv:2510.00201. -/
theorem isEquivalent_finrank_unordered (hi : 1 < Γ.maxComponents i) :
    (fun k => (finrank F (((AlgebraicTopology.singularHomologyFunctor.{0} (ModuleCat.{0} F) i).obj
        (ModuleCat.of F F)).obj (TopCat.of (Γ.UnorderedPoints k))) : ℝ)) ~[atTop] fun k : ℕ =>
      (∑ S ∈ (Γ.essentialSets i).filter fun S : Finset V => Γ.numComponents S = Γ.maxComponents i,
        1 / (Γ.maxComponents i - 1)! * ∏ w ∈ S, ((Γ.degree w : ℝ) - 2)) *
        (k : ℝ) ^ (Γ.maxComponents i - 1) := by
  obtain ⟨w, hw⟩ := exists_three_le_degree_of_one_lt_maxComponents hi
  have : Nonempty E := nonempty_edges_of_degree (by omega : 0 < Γ.degree w)
  cases nonempty_fintype E
  let l : Nat.Partition 0 := default
  have h1 : finrank F (spechtModule (R := F) l) = 1 := by
    have h2 := sum_kostkaNumber_mul_finrank_spechtModule (F := F) (n := 0) 0 rfl
    rw [Fintype.sum_unique] at h2
    exact Nat.eq_one_of_mul_eq_one_left (h2.trans
      (by simp [Multiset.countPerms, Finsupp.multinomial_eq]))
  have h2 := isEquivalent_multConf F l hi (Or.inl rfl)
  simp only [multConf_zero_eq_finrank_unordered F (fun v => Γ.degree_ne_zero v), h1, zero_add] at h2
  refine h2.congr_right (.of_forall fun k => ?_)
  refine congrArg (· * _) (Finset.sum_congr rfl fun S _ => ?_)
  simp

omit [Fintype V] [Finite E] [ConnectedSpace Γ.Realization] in
/-- **Stars.** For the star with `d ≥ 3` legs the coefficient is
`(d - 2) * dim V_l / (n + d - 1)! * binom (n + d - 1) (d - 1)`. -/
theorem isEquivalent_multConf_starGraph {d : ℕ} (hd : 3 ≤ d) (l : n.Partition) :
    (fun k => (multConf F (starGraph d) l 1 k : ℝ)) ~[atTop] fun k : ℕ =>
      (finrank F (spechtModule (R := F) l) : ℝ) / (n + (d - 1))! * (n + d - 1).choose (d - 1) *
        ((d : ℝ) - 2) * (k : ℝ) ^ (n + (d - 1)) := by
  classical
  have : NeZero d := ⟨by omega⟩
  have h1 : (starGraph d).essentialSets 1 = {{none}} := by
    have h2 : (starGraph d).essentialVertices = {none} := by
      ext v
      rw [mem_essentialVertices, Finset.mem_singleton]
      rcases v with _ | j
      · exact iff_of_true (hd.trans_eq degree_starGraph_none.symm) rfl
      · rw [degree_starGraph_some]
        simp
    rw [essentialSets, h2]
    rfl
  have h2 : (({none} : Finset (Option (Fin d))) : Set (Option (Fin d))) =
      {v | 3 ≤ (starGraph d).degree v} := by
    ext v
    rcases v with _ | j
    · simp [degree_starGraph_none, hd]
    · simp [degree_starGraph_some]
  have h3 : (starGraph d).numInessential ({none} : Finset (Option (Fin d))) = d := by
    rw [h2, numInessential_setOf_degree, Nat.card_fin]
    rintro (_ | j)
    · rw [degree_starGraph_none]
      omega
    · rw [degree_starGraph_some]
      omega
  have h4 : (starGraph d).numComponents ({none} : Finset (Option (Fin d))) = d := by
    rw [numComponents_eq_add exists_ends_eq, h3, h2, numEssential_setOf_degree, zero_add]
  have h5 : (starGraph d).maxComponents 1 = d := by
    rw [maxComponents, h1, Finset.sup_singleton, h4]
  have h6 := isEquivalent_multConf F (Γ := starGraph d) (i := 1) l (by omega)
    (Or.inr fun S hS _ => by
      rw [h1, Finset.mem_singleton] at hS
      rw [hS, h3]
      omega)
  have h7 : (((starGraph d).essentialSets 1).filter fun S : Finset (Option (Fin d)) =>
      (starGraph d).numComponents S = (starGraph d).maxComponents 1) = {{none}} := by
    rw [h1, Finset.filter_singleton, h4, h5, ite_eq_left rfl]
  rw [h7, h5] at h6
  simpa only [Finset.sum_singleton, Finset.prod_singleton, h3, degree_starGraph_none] using h6

end TopComb.Multigraph
