module

public import TopComb.GraphAsymptotics.ConeTor
public import TopComb.GraphAsymptotics.ContentGrowth
public import TopComb.GraphAsymptotics.ExplodedComponents
public import TopComb.GraphBraid.StarDecomposition

/-!
# The growth of the Betti numbers of the ordered configuration spaces of a graph

Let `Γ` be a connected finite graph that is not a circle, and let `Λ^i` be the maximal number of
components without a vertex of degree at least three of a graph `Γ_S`, where `S` is a set of `i`
vertices of degree at least three and `Γ_S` arises from `Γ` if the vertices in `S` are replaced by
leaves. This file relates three forms of the growth of the `i`-th Betti number of the space `F_k(Γ)`
of `k` ordered points on `Γ`:

* the dimensions of the homology of an iterated cone, as a function on finite sets of labels;
* the numbers `mapWordCount E^S Λ^S k` for all sets `S`, with the weights `∏_{w ∈ S} (d(w) - 2)`;
* the leading term, a multiple of `k ^ (Λ^i - 1) * k!`.

## Main results

* `TopComb.Multigraph.letterDim_iteratedCone_starSubdivision`: the dimensions of the homology of the
  iterated cone for the subdivision of `Γ` are the Betti numbers of `F_k(Γ)`.
* `TopComb.Multigraph.isLittleO_bettiConf_sub_mapWordCount_of_letterDim`: from the iterated cone to
  the numbers `mapWordCount E^S Λ^S k`.
* `TopComb.Multigraph.IsSmoothing.isLittleO_bettiConf_sub_mapWordCount`: vertices of degree two can
  be removed.
* `TopComb.Multigraph.bettiConf_zero_eq_sum_essentialSets`: the exact formula in degree `0`.
* `TopComb.Multigraph.isLittleO_bettiConf_sub_sum_explode_of_mapWordCount`,
  `TopComb.Multigraph.isEquivalent_bettiConf_of_mapWordCount`: from these numbers to the Betti
  numbers of the graphs `Γ_S` in degree `0` and to the leading term.

## References

* L. Hainaut, B. Knudsen, N. Wawrykow, *Representation asymptotics in the homology of pure graph
  braid groups*, arXiv:2510.00201, Theorems 1.1 and 1.2.
-/

@[expose] public section

noncomputable section

open CategoryTheory Filter Asymptotics TopComb.GraphAsymptotics
open scoped Nat

universe u

namespace TopComb.Multigraph

variable {V E : Type u} (F : Type u) [Field F] {Γ : Multigraph V E}

/-! ### The dimensions for the iterated cone -/

section LetterDim

variable [Fintype V] [Fintype E] {I : Type}

/-- **The dimensions of the homology of the iterated cone are the Betti numbers** of the ordered
configuration spaces: the content is a set of `k` labels. -/
theorem letterDim_iteratedCone (hΓ : ∀ v, Γ.degree v ≠ 0) {l : List (E × Bool)}
    (hl : (l.map fun h => Γ.ends h.1 h.2).Nodup)
    (hl' : ∀ v, v ∈ Γ.endVertices l ↔ Γ.degree v ≠ 1) (i : ℕ) (c : Finset I) :
    letterDim (((iteratedCone (l.map Γ.vertexDatum)).obj
      ((ChainComplex.single₀ _).obj (edgeWordModule E I F))).homology i) ⟨c.val⟩ =
        bettiConf F Γ i c.card :=
  let ⟨e⟩ := nonempty_orderedHomologyEquiv_iteratedCone hΓ F hl hl' i ⟨c.val⟩ c.nodup
  e.finrank_eq.symm

/-- The dimensions of the homology of the iterated cone for the graph in which the midpoints of the
edges are vertices are the Betti numbers for the original graph. -/
theorem letterDim_iteratedCone_starSubdivision (hΓ : ∀ v, Γ.degree v ≠ 0)
    {l : List ((E × Bool) × Bool)} (hl : (l.map fun h => Γ.starSubdivision.ends h.1 h.2).Nodup)
    (hl' : ∀ v, v ∈ Γ.starSubdivision.endVertices l ↔ Γ.starSubdivision.degree v ≠ 1) (i : ℕ)
    (c : Finset I) :
    letterDim (((iteratedCone (l.map Γ.starSubdivision.vertexDatum)).obj
      ((ChainComplex.single₀ _).obj (edgeWordModule (E × Bool) I F))).homology i) ⟨c.val⟩ =
        bettiConf F Γ i c.card := by
  rw [letterDim_iteratedCone F _ hl hl', bettiConf_congr F Γ.starSubdivisionHomeomorph]
  rintro (v | e)
  · rw [degree_starSubdivision_inl]
    exact hΓ v
  · rw [degree_starSubdivision_inr]
    exact two_ne_zero

end LetterDim

/-! ### The numbers of components for all sets of vertices -/

/-- In the scale of `Λ^i`, the operators for the vertices of `S` act on the numbers
`mapWordCount E^S Λ^S k` as the product of the numbers `d(w) - 2`. -/
theorem isLittleO_shiftFactors_sub_mapWordCount [Fintype V] {i : ℕ} (hi : 0 < Γ.maxInessential i)
    {S : Finset V} (hS : S ∈ Γ.essentialSets i) :
    (fun k => shiftFactors (fun w => (Γ.degree w : ℝ) - 1) S
        (fun k => (mapWordCount (Γ.numEssential S) (Γ.numInessential S) k : ℝ)) k -
      (∏ w ∈ S, ((Γ.degree w : ℝ) - 2)) *
        mapWordCount (Γ.numEssential S) (Γ.numInessential S) k) =o[atTop]
      growthScale (Γ.maxInessential i - 1) := by
  have h1 := Γ.numInessential_le_maxInessential hS
  have h2 : ∀ w : V, (Γ.degree w : ℝ) - 1 - 1 = Γ.degree w - 2 := fun w => by ring
  rcases h1.eq_or_lt with h1 | h1
  · have h3 := isLittleO_shiftFactors_sub (fun w => (Γ.degree w : ℝ) - 1) S
      (isLittleO_mapWordCount_sub (Γ.numEssential S) (h1 ▸ hi : 1 ≤ Γ.numInessential S))
    simp only [h2] at h3
    rw [← h1]
    exact h3
  · have h3 := (isLittleO_mapWordCount (Γ.numEssential S) (Γ.numInessential S)).trans_isBigO
      (isBigO_growthScale (show _ ≤ Γ.maxInessential i - 1 by omega))
    exact (isLittleO_shiftFactors _ S h3).sub (h3.const_mul_left _)

/-- **From the iterated cone to the Betti numbers.** If the dimensions of the homology of the
iterated cone agree, up to `o(k ^ (Λ^i - 1) * k!)`, with the sum over all sets `S` of the products
of the operators for the vertices of `S`, applied to the numbers `mapWordCount E^S Λ^S k`, then the
Betti numbers agree with the sum of these numbers with the weights `∏_{w ∈ S} (d(w) - 2)`. -/
theorem isLittleO_bettiConf_sub_mapWordCount_of_letterDim [Fintype V] [Fintype E]
    (hΓ : ∀ v, Γ.degree v ≠ 0) {i : ℕ} (hi : 0 < Γ.maxInessential i)
    {l : List ((E × Bool) × Bool)} (hl : (l.map fun h => Γ.starSubdivision.ends h.1 h.2).Nodup)
    (hl' : ∀ v, v ∈ Γ.starSubdivision.endVertices l ↔ Γ.starSubdivision.degree v ≠ 1)
    (h : (fun c : Finset ℕ =>
        (letterDim (((iteratedCone (l.map Γ.starSubdivision.vertexDatum)).obj
          ((ChainComplex.single₀ _).obj (edgeWordModule (E × Bool) ℕ F))).homology i) ⟨c.val⟩ : ℝ) -
        ∑ S ∈ Γ.essentialSets i, contentShiftFactors (fun w => (Γ.degree w : ℝ) - 1) S
          (fun c => (mapWordCount (Γ.numEssential S) (Γ.numInessential S) c.card : ℝ)) c)
        =o[contentFilter ℕ] contentScale (Γ.maxInessential i - 1)) :
    (fun k => (bettiConf F Γ i k : ℝ) - ∑ S ∈ Γ.essentialSets i,
      (∏ w ∈ S, ((Γ.degree w : ℝ) - 2)) * mapWordCount (Γ.numEssential S) (Γ.numInessential S) k)
        =o[atTop] growthScale (Γ.maxInessential i - 1) := by
  have h1 : (fun k => (bettiConf F Γ i k : ℝ) - ∑ S ∈ Γ.essentialSets i,
      shiftFactors (fun w => (Γ.degree w : ℝ) - 1) S
        (fun k => (mapWordCount (Γ.numEssential S) (Γ.numInessential S) k : ℝ)) k)
      =o[atTop] growthScale (Γ.maxInessential i - 1) := by
    refine (isLittleO_comp_card_iff (I := ℕ)).1 (h.congr_left fun c => ?_)
    rw [letterDim_iteratedCone_starSubdivision F hΓ hl hl']
    refine congrArg (_ - ·) (Finset.sum_congr rfl fun S _ => ?_)
    exact congrFun (contentShiftFactors_comp_card _ S
      fun k => (mapWordCount (Γ.numEssential S) (Γ.numInessential S) k : ℝ)) c
  refine (h1.add (IsLittleO.sum fun S hS => isLittleO_shiftFactors_sub_mapWordCount hi hS)
    ).congr_left fun k => ?_
  rw [Finset.sum_apply, Finset.sum_sub_distrib]
  ring

/-- **Vertices of degree two can be removed**: the statement on the growth for the graph `Γ'`
without vertices of degree two gives the statement for `Γ`. -/
theorem IsSmoothing.isLittleO_bettiConf_sub_mapWordCount {V' E' : Type u} [Fintype V] [Fintype V']
    {Γ' : Multigraph V' E'} {g : V' ↪ V} (hg : Γ.IsSmoothing Γ' g)
    (f : Γ.Realization ≃ₜ Γ'.Realization) {i : ℕ}
    (h : (fun k => (bettiConf F Γ' i k : ℝ) - ∑ S ∈ Γ'.essentialSets i,
      (∏ w ∈ S, ((Γ'.degree w : ℝ) - 2)) *
        mapWordCount (Γ'.numEssential S) (Γ'.numInessential S) k)
          =o[atTop] growthScale (Γ'.maxInessential i - 1)) :
    (fun k => (bettiConf F Γ i k : ℝ) - ∑ S ∈ Γ.essentialSets i,
      (∏ w ∈ S, ((Γ.degree w : ℝ) - 2)) * mapWordCount (Γ.numEssential S) (Γ.numInessential S) k)
        =o[atTop] growthScale (Γ.maxInessential i - 1) := by
  rw [hg.maxInessential_eq]
  refine h.congr_left fun k => ?_
  rw [bettiConf_congr F f, hg.sum_essentialSets]
  refine congrArg (_ - ·) (Finset.sum_congr rfl fun S _ => ?_)
  rw [Finset.coe_map, hg.numInessential_image, hg.numEssential_image, Finset.prod_map]
  simp only [hg.degree_eq]

/-! ### Degree zero -/

variable (Γ) in
/-- If no vertex is replaced, then the realization does not change. -/
def explodeEmptyHomeomorph : (Γ.explode ∅).Realization ≃ₜ Γ.Realization := by
  classical
  refine (congrHomeomorph (Γ := Γ) (Γ' := Γ.explode ∅)
    (.ofBijective (fun v => .inl ⟨v, id⟩) ⟨fun v v' h => ?_, ?_⟩) (.refl E) (fun _ => false)
      fun e b => ?_).symm
  · exact congrArg Subtype.val (Sum.inl_injective h)
  · rintro (v | h)
    · exact ⟨v, rfl⟩
    · exact h.2.elim
  · rw [Bool.xor_false]
    exact (explode_ends_of_notMem id).symm

/-- **The formula in degree `0`** is an equality: the empty set is the only set of `0` vertices. For
a graph without a vertex of degree at least three, an interval, both sides are `k!`. -/
theorem bettiConf_zero_eq_sum_essentialSets [Fintype V] [Finite E] [Nonempty E]
    [ConnectedSpace Γ.Realization] (hc : ∃ v, Γ.degree v ≠ 2) (k : ℕ) :
    (bettiConf F Γ 0 k : ℝ) = ∑ S ∈ Γ.essentialSets 0, (∏ w ∈ S, ((Γ.degree w : ℝ) - 2)) *
      mapWordCount (Γ.numEssential S) (Γ.numInessential S) k := by
  rw [essentialSets, Finset.powersetCard_zero, Finset.sum_singleton, Finset.prod_empty, one_mul,
    Finset.coe_empty, ← bettiConf_congr F Γ.explodeEmptyHomeomorph,
    bettiConf_explode_zero_eq_mapWordCount F Γ (Or.inr hc)]

/-! ### The two forms of the leading term -/

section Leading

variable [Fintype V] {i : ℕ}
  (h : (fun k => (bettiConf F Γ i k : ℝ) - ∑ S ∈ Γ.essentialSets i,
    (∏ w ∈ S, ((Γ.degree w : ℝ) - 2)) * mapWordCount (Γ.numEssential S) (Γ.numInessential S) k)
      =o[atTop] growthScale (Γ.maxInessential i - 1))
include h

/-- **The Betti numbers in terms of the graphs `Γ_S`.** The numbers `mapWordCount E^S Λ^S k` are the
Betti numbers in degree `0` of the spaces of `k` ordered points on the graphs `Γ_S`. -/
theorem isLittleO_bettiConf_sub_sum_explode_of_mapWordCount [Finite E] [Nonempty E]
    [ConnectedSpace Γ.Realization] (hc : ∃ v, Γ.degree v ≠ 2) :
    (fun k => (bettiConf F Γ i k : ℝ) - ∑ S ∈ Γ.essentialSets i,
      (∏ w ∈ S, ((Γ.degree w : ℝ) - 2)) * bettiConf F (Γ.explode S) 0 k) =o[atTop] fun k =>
        (k : ℝ) ^ (Γ.maxInessential i - 1) * k ! := by
  simp only [bettiConf_explode_zero_eq_mapWordCount F Γ (Or.inr hc)]
  exact h

/-- **The leading term.** Only the sets `S` with `Λ^S = Λ^i` contribute to it, and its coefficient
is positive. -/
theorem isEquivalent_bettiConf_of_mapWordCount (hi : 0 < Γ.maxInessential i) :
    (fun k => (bettiConf F Γ i k : ℝ)) ~[atTop] fun k =>
      (∑ S ∈ (Γ.essentialSets i).filter fun S : Finset V =>
          Γ.numInessential S = Γ.maxInessential i,
        Real.exp (Γ.numEssential S) / (Γ.maxInessential i - 1).factorial *
          ∏ w ∈ S, ((Γ.degree w : ℝ) - 2)) *
        ((k : ℝ) ^ (Γ.maxInessential i - 1) * k.factorial) := by
  classical
  have h1 : ∀ S ∈ Γ.essentialSets i, (fun k => (∏ w ∈ S, ((Γ.degree w : ℝ) - 2)) *
      (mapWordCount (Γ.numEssential S) (Γ.numInessential S) k : ℝ) -
      (if Γ.numInessential S = Γ.maxInessential i then
        Real.exp (Γ.numEssential S) / (Γ.maxInessential i - 1).factorial *
          ∏ w ∈ S, ((Γ.degree w : ℝ) - 2) else 0) * growthScale (Γ.maxInessential i - 1) k)
      =o[atTop] growthScale (Γ.maxInessential i - 1) := by
    intro S hS
    split_ifs with h2
    · have h3 := (isLittleO_mapWordCount_sub (Γ.numEssential S)
        (h2 ▸ hi : 1 ≤ Γ.numInessential S)).const_mul_left (∏ w ∈ S, ((Γ.degree w : ℝ) - 2))
      rw [h2] at h3 ⊢
      exact h3.congr_left fun k => by ring
    · have h3 := (Γ.numInessential_le_maxInessential hS).lt_of_ne h2
      simp only [zero_mul, sub_zero]
      exact ((isLittleO_mapWordCount _ _).trans_isBigO
        (isBigO_growthScale (by omega))).const_mul_left _
  have hd : ∀ S ∈ Γ.essentialSets i, 0 < ∏ w ∈ S, ((Γ.degree w : ℝ) - 2) := fun S hS =>
    Finset.prod_pos fun w hw => by
      have h2 : 3 ≤ Γ.degree w := mem_essentialVertices.1 ((Finset.mem_powersetCard.1 hS).1 hw)
      have h3 : (3 : ℝ) ≤ Γ.degree w := mod_cast h2
      linarith
  obtain ⟨S, hS, hS'⟩ : ∃ S ∈ Γ.essentialSets i, Γ.numInessential S = Γ.maxInessential i := by
    have h2 : (Γ.essentialSets i).Nonempty := by
      by_contra h2
      rw [maxInessential, Finset.not_nonempty_iff_eq_empty.1 h2, Finset.sup_empty] at hi
      exact hi.false
    obtain ⟨S, hS, hS'⟩ := Finset.exists_mem_eq_sup _ h2 fun S : Finset V => Γ.numInessential S
    exact ⟨S, hS, hS'.symm⟩
  have hpos : 0 < ∑ S ∈ (Γ.essentialSets i).filter fun S : Finset V =>
      Γ.numInessential S = Γ.maxInessential i,
      Real.exp (Γ.numEssential S) / (Γ.maxInessential i - 1).factorial *
        ∏ w ∈ S, ((Γ.degree w : ℝ) - 2) :=
    Finset.sum_pos (fun T hT => mul_pos (by positivity) (hd T (Finset.mem_filter.1 hT).1))
      ⟨S, Finset.mem_filter.2 ⟨hS, hS'⟩⟩
  refine IsLittleO.trans_isBigO (g := growthScale (Γ.maxInessential i - 1)) ?_
    ((isBigO_refl _ _).const_mul_right hpos.ne')
  refine (h.add (IsLittleO.sum h1)).congr_left fun k => ?_
  rw [Finset.sum_apply, Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_filter, Pi.sub_apply,
    growthScale_apply]
  ring

end Leading

end TopComb.Multigraph
