module

public import TopComb.GraphAsymptotics.Betti
public import TopComb.GraphAsymptotics.MultiplicityConf
public import TopComb.GraphAsymptotics.MultisetShift

/-!
# From the iterated cone to the growth of multiplicities

Let `Γ` be a finite graph, let `F` be a field of characteristic zero, and let `l` be a partition of
`n`. This file derives the growth of the multiplicities `multConf F Γ l i k` of the Specht modules
of the padded partitions `l[k]` in the homology of the spaces of `k` ordered points from an estimate
for the dimensions of the homology of the iterated cone. The scale for the contents
`paddedContent k α` is `k ^ (card α + Δ^i - 1)`.

The estimate for the iterated cone contains, for every set `S` of `i` vertices of degree at least
three, a product of operators applied to the numbers `partCount E^S Λ^S c`. In the scale of `Δ^i`
this product acts as the number `∏_{w ∈ S} (d(w) - 2)`. This gives the dimensions of the invariants
of the labellings, and these determine the multiplicities.

## Main results

* `TopComb.Multigraph.exists_three_le_degree_of_one_lt_maxComponents`: a connected graph with
  `Δ^i > 1` has a vertex of degree at least three.
* `TopComb.Multigraph.isLittleO_labelledBetti_sub_partCount_of_letterDim`: from the iterated cone to
  the dimensions of the invariants.
* `TopComb.Multigraph.IsSmoothing.isLittleO_labelledBetti_sub_partCount`: vertices of degree two
  can be removed.
* `TopComb.Multigraph.isLittleO_multConf_sub_sum_explode_of_partCount`: from the invariants to the
  multiplicities, in terms of the graphs `Γ_S`.
* `TopComb.Multigraph.isLittleO_multConf_sub_of_partCount`: from the invariants to the leading term
  of the multiplicities.

## References

* L. Hainaut, B. Knudsen, N. Wawrykow, *Representation asymptotics in the homology of pure graph
  braid groups*, arXiv:2510.00201, Theorems 1.1 and 1.3.
-/

@[expose] public section

noncomputable section

open CategoryTheory Module TopComb.GraphAsymptotics TauCeti Asymptotics Filter
open scoped Nat

namespace TopComb.Multigraph

/-! ### Connected graphs with several components after the explosion -/

section Components

universe u

variable {V E : Type u} {Γ : Multigraph V E}

/-- If no vertex of a connected graph is replaced, then the number of components is one. -/
theorem numComponents_empty [ConnectedSpace Γ.Realization] : Γ.numComponents ∅ = 1 := by
  have f := Γ.explodeEmptyHomeomorph
  have : ConnectedSpace (Γ.explode ∅).Realization :=
    f.symm.surjective.connectedSpace f.symm.continuous
  exact Nat.card_unique

/-- A connected graph with `Δ^i > 1` has a vertex of degree at least three. In particular it is not
a point, an interval or a circle. -/
theorem exists_three_le_degree_of_one_lt_maxComponents [Fintype V] [ConnectedSpace Γ.Realization]
    {i : ℕ} (hi : 1 < Γ.maxComponents i) : ∃ w, 3 ≤ Γ.degree w := by
  by_contra! h
  have h1 : Γ.essentialVertices = ∅ := Finset.eq_empty_of_forall_notMem fun v hv =>
    (h v).not_ge (mem_essentialVertices.1 hv)
  rcases Nat.eq_zero_or_pos i with rfl | hi'
  · rw [maxComponents, essentialSets, Finset.powersetCard_zero, Finset.sup_singleton,
      Finset.coe_empty, numComponents_empty] at hi
    exact hi.false
  · rw [maxComponents, essentialSets_eq_empty (by rwa [h1, Finset.card_empty]),
      Finset.sup_empty] at hi
    exact absurd hi (Nat.not_lt_zero 1)

end Components

variable {V E : Type} (F : Type) [Field F] {Γ : Multigraph V E}

/-! ### From the iterated cone to the invariants -/

/-- In the scale of `Δ^i`, the operators for the vertices of `S` act on the numbers
`partCount E^S Λ^S c` as the product of the numbers `d(w) - 2`. -/
theorem isLittleO_multisetShiftFactors_sub_partCount [Fintype V] [Finite E]
    (hV : ∀ v, ∃ e b, Γ.ends e b = v) {i : ℕ} (hi : 0 < Γ.maxComponents i) {S : Finset V}
    (hS : S ∈ Γ.essentialSets i) :
    (fun c => multisetShiftFactors (fun w => (Γ.degree w : ℝ) - 1) S
        (fun c => (partCount (Γ.numEssential S) (Γ.numInessential S) c : ℝ)) c -
      (∏ w ∈ S, ((Γ.degree w : ℝ) - 2)) * partCount (Γ.numEssential S) (Γ.numInessential S) c)
        =o[paddedScale.filter] paddedScale.scale (Γ.maxComponents i - 1) := by
  have h1 := Γ.numComponents_le_maxComponents hS
  have h2 : ∀ w : V, (Γ.degree w : ℝ) - 1 - 1 = Γ.degree w - 2 := fun w => by ring
  have h4 := numComponents_eq_add hV (S : Set V)
  rcases h1.eq_or_lt with h1 | h1
  · have h3 := isLittleO_multisetShiftFactors_partCount_sub (fun w => (Γ.degree w : ℝ) - 1) S
      (m := Γ.numEssential S) (n := Γ.numInessential S) (by omega)
    simp only [h2] at h3
    rw [← h1, h4]
    exact h3
  · have h3 : paddedScale.IsSmall (Γ.maxComponents i - 1)
        (partCount (Γ.numEssential S) (Γ.numInessential S)) :=
      (isPaddedBounded_partCount _ _).isSmall.of_le (by omega)
    exact (paddedScale.isLittleO_multisetShiftFactors _ S h3).sub (h3.const_mul_left _)

/-- **From the iterated cone to the invariants.** If the dimensions of the homology of the iterated
cone agree, up to functions in `o(paddedScale.scale (Δ^i - 1))`, with the sum over all sets `S` of
the products of the operators for the vertices of `S`, applied to the numbers `partCount E^S Λ^S c`,
then the dimensions of the invariants of labellings agree with the sum of these numbers with the
weights `∏_{w ∈ S} (d(w) - 2)`. -/
theorem isLittleO_labelledBetti_sub_partCount_of_letterDim [CharZero F] [Fintype V] [Fintype E]
    (hΓ : ∀ v, Γ.degree v ≠ 0) {i : ℕ} (hi : 0 < Γ.maxComponents i)
    {l : List ((E × Bool) × Bool)} (hl : (l.map fun h => Γ.starSubdivision.ends h.1 h.2).Nodup)
    (hl' : ∀ v, v ∈ Γ.starSubdivision.endVertices l ↔ Γ.starSubdivision.degree v ≠ 1)
    (h : (fun c : Multiset ℕ =>
        (letterDim (((iteratedCone (l.map Γ.starSubdivision.vertexDatum)).obj
          ((ChainComplex.single₀ _).obj (edgeWordModule (E × Bool) ℕ F))).homology i) ⟨c⟩ : ℝ) -
        ∑ S ∈ Γ.essentialSets i, multisetShiftFactors (fun w => (Γ.degree w : ℝ) - 1) S
          (fun c => (partCount (Γ.numEssential S) (Γ.numInessential S) c : ℝ)) c)
        =o[paddedScale.filter] paddedScale.scale (Γ.maxComponents i - 1)) :
    (fun c => (labelledBetti F Γ i c : ℝ) - ∑ S ∈ Γ.essentialSets i,
      (∏ w ∈ S, ((Γ.degree w : ℝ) - 2)) * partCount (Γ.numEssential S) (Γ.numInessential S) c)
        =o[paddedScale.filter] paddedScale.scale (Γ.maxComponents i - 1) := by
  refine (h.add (IsLittleO.fun_sum fun S hS => isLittleO_multisetShiftFactors_sub_partCount
    (exists_ends_eq_of_degree_ne_zero hΓ) hi hS)).congr_left fun c => ?_
  rw [labelledBetti_eq_letterDim_starSubdivision F hΓ hl hl', Finset.sum_sub_distrib]
  ring

/-- **Vertices of degree two can be removed**: the statement on the invariants for the graph `Γ'`
without vertices of degree two gives the statement for `Γ`. -/
theorem IsSmoothing.isLittleO_labelledBetti_sub_partCount {V' E' : Type} [Fintype V] [Fintype V']
    {Γ' : Multigraph V' E'} {g : V' ↪ V} (hg : Γ.IsSmoothing Γ' g)
    (f : Γ.Realization ≃ₜ Γ'.Realization) {i : ℕ}
    (h : (fun c => (labelledBetti F Γ' i c : ℝ) - ∑ S ∈ Γ'.essentialSets i,
      (∏ w ∈ S, ((Γ'.degree w : ℝ) - 2)) * partCount (Γ'.numEssential S) (Γ'.numInessential S) c)
        =o[paddedScale.filter] paddedScale.scale (Γ'.maxComponents i - 1)) :
    (fun c => (labelledBetti F Γ i c : ℝ) - ∑ S ∈ Γ.essentialSets i,
      (∏ w ∈ S, ((Γ.degree w : ℝ) - 2)) * partCount (Γ.numEssential S) (Γ.numInessential S) c)
        =o[paddedScale.filter] paddedScale.scale (Γ.maxComponents i - 1) := by
  rw [hg.maxComponents_eq]
  refine h.congr_left fun c => ?_
  rw [labelledBetti_congr F f, hg.sum_essentialSets]
  refine congrArg (_ - ·) (Finset.sum_congr rfl fun S _ => ?_)
  rw [Finset.coe_map, hg.numInessential_image, hg.numEssential_image, Finset.prod_map]
  simp only [hg.degree_eq]

/-! ### From the invariants to the multiplicities -/

section Leading

variable [CharZero F] [Fintype V] [Finite E] [Nonempty E] [ConnectedSpace Γ.Realization] {i n : ℕ}
  (h : (fun c => (labelledBetti F Γ i c : ℝ) - ∑ S ∈ Γ.essentialSets i,
    (∏ w ∈ S, ((Γ.degree w : ℝ) - 2)) * partCount (Γ.numEssential S) (Γ.numInessential S) c)
      =o[paddedScale.filter] paddedScale.scale (Γ.maxComponents i - 1))
include h

/-- **The multiplicities in terms of the graphs `Γ_S`.** The numbers `partCount E^S Λ^S c` are the
dimensions of the invariants of labellings in the homology in degree `0` for the graphs `Γ_S`. -/
theorem isLittleO_multConf_sub_sum_explode_of_partCount (hc : ∃ v, Γ.degree v ≠ 2)
    (l : n.Partition) :
    (fun k => (multConf F Γ l i k : ℝ) - ∑ S ∈ Γ.essentialSets i,
      (∏ w ∈ S, ((Γ.degree w : ℝ) - 2)) * multConf F (Γ.explode S) l 0 k) =o[atTop] fun k : ℕ =>
        (k : ℝ) ^ (n + (Γ.maxComponents i - 1)) := by
  classical
  cases nonempty_fintype E
  let R (j : Option (Γ.essentialSets i)) (k : ℕ) : Rep F (Equiv.Perm (Fin k)) :=
    j.elim (Γ.confRep F i k) fun S => (Γ.explode (S.1 : Set V)).confRep F 0 k
  let a (j : Option (Γ.essentialSets i)) : Multiset ℕ → ℕ :=
    j.elim (labelledBetti F Γ i) fun S => labelledBetti F (Γ.explode (S.1 : Set V)) 0
  let z (j : Option (Γ.essentialSets i)) : ℝ :=
    j.elim 1 fun S => -∏ w ∈ S.1, ((Γ.degree w : ℝ) - 2)
  have hR (j) (k : ℕ) : FiniteDimensional F (R j k) := by
    rcases j with _ | S
    · exact finite_homologyRep_orderedConfiguration (fun v => Γ.degree_ne_zero v) F i k
    · have := Fintype.ofFinite (Γ.ExplodeVertex (S.1 : Set V))
      exact finite_homologyRep_orderedConfiguration (Γ.degree_explode_ne_zero _) F 0 k
  have ha (j) (k : ℕ) (f : Fin k → ℕ) :
      finrank F (labellingInvariants (R j k).ρ f) = a j (Finset.univ.val.map f) := by
    rcases j with _ | S
    · exact finrank_labellingInvariants_confRep F (fun v => Γ.degree_ne_zero v) i f
    · have := Fintype.ofFinite (Γ.ExplodeVertex (S.1 : Set V))
      exact finrank_labellingInvariants_confRep F (Γ.degree_explode_ne_zero _) 0 f
  have h1 := isLittleO_paddedMult z (fun j k => (R j k).ρ) a ha l (Γ.maxComponents i - 1)
    fun α _ => ((isLittleO_paddedPower_iff.1 h) α).congr_left fun k => by
      rw [Fintype.sum_option, ← Finset.sum_coe_sort]
      simp only [z, a, Option.elim, one_mul, neg_mul, Finset.sum_neg_distrib,
        labelledBetti_explode_zero_eq_partCount F Γ (Or.inr hc), sub_eq_add_neg]
  refine h1.congr_left fun k => ?_
  rw [Fintype.sum_option, ← Finset.sum_coe_sort (Γ.essentialSets i)]
  simp only [z, R, Option.elim, one_mul, neg_mul, Finset.sum_neg_distrib, sub_eq_add_neg, multConf]
  rfl

/-- **The leading term of the multiplicities.** Only the sets `S` with `Δ^S = Δ^i` contribute to
it. -/
theorem isLittleO_multConf_sub_of_partCount (hi : 0 < Γ.maxComponents i) (l : n.Partition) :
    (fun k => (multConf F Γ l i k : ℝ) -
      (∑ S ∈ (Γ.essentialSets i).filter fun S : Finset V => Γ.numComponents S = Γ.maxComponents i,
        (finrank F (spechtModule (R := F) l) : ℝ) / (n + (Γ.maxComponents i - 1))! *
          (Γ.numInessential S).multichoose n * ∏ w ∈ S, ((Γ.degree w : ℝ) - 2)) *
        (k : ℝ) ^ (n + (Γ.maxComponents i - 1))) =o[atTop] fun k : ℕ =>
          (k : ℝ) ^ (n + (Γ.maxComponents i - 1)) := by
  classical
  cases nonempty_fintype E
  let d := Γ.maxComponents i - 1
  let g (m : ℕ) : ℝ := ∑ S ∈ (Γ.essentialSets i).filter fun S : Finset V =>
    Γ.numComponents S = Γ.maxComponents i,
      ((Γ.numInessential S).multichoose m : ℝ) / (m + d)! * ∏ w ∈ S, ((Γ.degree w : ℝ) - 2)
  have hV : ∀ v, ∃ e b, Γ.ends e b = v := exists_ends_eq
  have h1 (α : Multiset ℕ) (S) (hS : S ∈ Γ.essentialSets i) :
      (fun k => (∏ w ∈ S, ((Γ.degree w : ℝ) - 2)) *
        (partCount (Γ.numEssential S) (Γ.numInessential S) (paddedContent k α) : ℝ) -
        (if Γ.numComponents S = Γ.maxComponents i then
          α.countPerms * (((Γ.numInessential S).multichoose (Multiset.card α) : ℝ) /
            (Multiset.card α + d)! * ∏ w ∈ S, ((Γ.degree w : ℝ) - 2)) else 0) *
              (k : ℝ) ^ (Multiset.card α + d)) =o[atTop]
        fun k : ℕ => (k : ℝ) ^ (Multiset.card α + d) := by
    have h2 := numComponents_eq_add hV (S : Set V)
    split_ifs with h3
    · have h4 := (isLittleO_partCount_sub (m := Γ.numEssential S) (n := Γ.numInessential S)
        (by omega) α).const_mul_left (∏ w ∈ S, ((Γ.degree w : ℝ) - 2))
      rw [show Γ.numEssential S + Γ.numInessential S - 1 = d by simp only [d]; omega] at h4
      exact h4.congr_left fun k => by ring
    · have h4 := Γ.numComponents_le_maxComponents hS
      have h5 : paddedScale.IsSmall d (partCount (Γ.numEssential S) (Γ.numInessential S)) :=
        (isPaddedBounded_partCount _ _).isSmall.of_le (by simp only [d]; omega)
      refine ((isSmall_paddedScale_iff.1 h5 α).const_mul_left
        (∏ w ∈ S, ((Γ.degree w : ℝ) - 2))).congr_left fun k => ?_
      rw [zero_mul, sub_zero]
  have h2 (R : Fin 1 → (k : ℕ) → Rep F (Equiv.Perm (Fin k)))
      (_ : ∀ j k, FiniteDimensional F (R j k))
      (ha : ∀ j k (f : Fin k → ℕ), finrank F (labellingInvariants (R j k).ρ f) =
        labelledBetti F Γ i (Finset.univ.val.map f)) :=
    isLittleO_paddedMult_sub_finrank (fun _ : Fin 1 => 1) (fun j k => (R j k).ρ)
      (fun _ => labelledBetti F Γ i) ha l d g fun α _ => by
        refine ((isLittleO_paddedPower_iff.1 h α).add (IsLittleO.fun_sum (h1 α))).congr_left
          fun k => ?_
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_filter, ← Finset.mul_sum]
        simp only [Finset.univ_unique, Finset.sum_singleton, one_mul, g]
        ring
  refine (h2 (fun _ k => Γ.confRep F i k)
    (fun _ k => finite_homologyRep_orderedConfiguration (fun v => Γ.degree_ne_zero v) F i k)
    fun _ _ f => finrank_labellingInvariants_confRep F (fun v => Γ.degree_ne_zero v) i f).congr_left
      fun k => ?_
  simp only [Finset.univ_unique, Finset.sum_singleton, one_mul, g, Finset.mul_sum, multConf]
  refine congrArg (_ - · * _) (Finset.sum_congr rfl fun S _ => ?_)
  ring

end Leading

end TopComb.Multigraph
