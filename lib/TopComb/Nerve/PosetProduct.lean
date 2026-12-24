module

public import Mathlib.Order.Interval.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Coordinates
public import TopComb.Nerve.OrderComplexProduct

/-!
# Order complexes of products and of posets of intervals

For a poset `P` let `NonemptyInterval P` be the poset of the closed intervals of `P`, ordered by
inclusion. The map that sends an interval to the midpoint of its two endpoints induces a
homeomorphism from the realization of the order complex of `NonemptyInterval P` to the realization
of the order complex of `P`. It is linear on every closed simplex and maps every closed simplex into
a closed simplex; so the order complex of `NonemptyInterval P` is a subdivision of the order complex
of `P`. No finiteness is needed.

For products the map of `TopComb.Nerve.OrderComplexProduct` is a continuous bijection for arbitrary
posets; for finite posets it is a homeomorphism.

## Main definitions and results

* `TopComb.Nerve.intervalComplexHomeomorph`: the homeomorphism `|Δ(NonemptyInterval P)| ≃ |Δ(P)|`.
* `TopComb.Nerve.support_intervalComplexMap_subset_iff`: the image of a point `z` lies
  in the closed simplex of a chain `σ` if and only if all intervals in the support of `z` have their
  endpoints in `σ`.
* `TopComb.Nerve.orderComplexProdMap_bijective_of_poset`: the map
  `|Δ(P × Q)| → |Δ(P)| × |Δ(Q)|` is bijective for all posets `P` and `Q`.

## Implementation notes

A point of the order complex of `P` has nonnegative weights `x` with sum `1` on a chain. Twice these
weights are split into a lower half `α` and an upper half `β` of mass `1` each, such that every
element in the support of `α` is below every element in the support of `β`. The preimage of `x` is
the point with weights on a chain of pairs in `Pᵒᵈ × P` that has the marginals `α` and `β`.

## References

* J. W. Walker, *Canonical homeomorphisms of posets*, European J. Combin. 9 (1988), 97–107.
* D. Kozlov, *Combinatorial Algebraic Topology*, Theorems 10.19 and 10.21.
-/

@[expose] public section

noncomputable section

open AbstractSimplicialComplex TauCeti.AbstractSimplicialComplex Finsupp

namespace TopComb.Nerve

attribute [local instance] Classical.decEq

section Realization

variable {V : Type*}

/-- The points of the realization that are supported on a given finite set of vertices form a
compact set. -/
theorem isCompact_setOf_support_subset (K : AbstractSimplicialComplex V) (S : Finset V) :
    IsCompact {z : K.Realization | z.1.support ⊆ S} := by
  let L : PreAbstractSimplicialComplex V :=
    { faces := {σ | σ ∈ K ∧ σ ⊆ S}
      isRelLowerSet_faces := fun {_} hσ => ⟨K.isRelLowerSet_faces.prop_of_mem hσ.1,
        fun _ hsub hne => ⟨K.isRelLowerSet_faces.mem_of_le hσ.1 hsub hne, hsub.trans hσ.2⟩⟩ }
  have hL : L.faces.Finite := (S.powerset.finite_toSet).subset fun σ hσ =>
    Finset.mem_coe.2 (Finset.mem_powerset.2 hσ.2)
  convert K.isCompact_setOf_support_mem (L := L) (fun _ hσ => hσ.1) hL using 1
  ext z
  exact ⟨fun hz => ⟨support_mem K z, hz⟩, fun hz => hz.2⟩

/-- A map `ψ` into a compact subset of `X` is continuous if its composition with a continuous
injective map from `X` to a Hausdorff space is continuous. -/
theorem continuous_of_comp_injective {X Y T : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace T] [T2Space Y] {g : X → Y} (hg : Continuous g) (hi : Function.Injective g)
    {A : Set X} (hA : IsCompact A) {ψ : T → X} (hψ : ∀ t, ψ t ∈ A) (h : Continuous (g ∘ ψ)) :
    Continuous ψ := by
  refine continuous_iff_isClosed.2 fun F hF => ?_
  have : ψ ⁻¹' F = (g ∘ ψ) ⁻¹' (g '' (A ∩ F)) := by
    ext t
    refine ⟨fun ht => ⟨ψ t, ⟨hψ t, ht⟩, rfl⟩, fun ⟨x, hx, hxt⟩ => ?_⟩
    exact Set.mem_preimage.2 (hi hxt ▸ hx.2)
  rw [this]
  exact ((hA.inter_right hF).image hg).isClosed.preimage h

/-- A map from a closed simplex to a realization with values in a closed simplex is continuous if
its coordinates are continuous. -/
theorem continuous_realization_of_support {W T : Type*} [TopologicalSpace T]
    {K : AbstractSimplicialComplex W} (σ : TauCeti.SetLike.Face K) {f : T → K.Realization}
    (hs : ∀ t, (f t).1.support ⊆ σ.1) (hf : ∀ w, Continuous fun t => (f t).1 w) :
    Continuous f := by
  let g : T → StandardSimplex σ.1 := fun t => ⟨(f t).1, by
    rw [Finset.coe_image]
    exact mem_standardSimplex_iff.2 ⟨Realization.nonneg K _, Realization.sum_eq_one K _, hs t⟩⟩
  have hg : Continuous g := continuous_induced_rng.2 (continuous_pi hf)
  refine ((continuous_faceInclusion K σ).comp hg).congr fun t => Subtype.ext ?_
  exact faceInclusion_val K σ (g t)

end Realization

section Split

variable {P : Type*} [PartialOrder P]

/-- **Splitting weights on a chain.** Nonnegative weights `x` on a finite chain are a sum of
nonnegative weights `α` of a given mass `c` and `β`, such that every element of the support of `α`
is below every element of the support of `β`. -/
theorem exists_lower_upper_split (n : ℕ) (x : P →₀ ℝ) (hn : x.support.card = n)
    (hx : ∀ p, 0 ≤ x p) (hc : IsChain (· ≤ ·) (x.support : Set P)) (c : ℝ) (h0 : 0 ≤ c)
    (h1 : c ≤ x.sum fun _ r => r) :
    ∃ α β : P →₀ ℝ, (∀ p, 0 ≤ α p) ∧ (∀ p, 0 ≤ β p) ∧ α + β = x ∧ (α.sum fun _ r => r) = c ∧
      ∀ p ∈ α.support, ∀ q ∈ β.support, p ≤ q := by
  induction n generalizing x c with
  | zero =>
    have hx0 : x = 0 := by simpa using hn
    subst hx0
    exact ⟨0, 0, fun _ => le_rfl, fun _ => le_rfl, add_zero _,
      by simpa using (le_antisymm (by simpa using h1) h0).symm, by simp⟩
  | succ n ih =>
    have hne : x.support.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨a, ha, hmin⟩ := x.support.exists_minimal hne
    have hle : ∀ p ∈ x.support, a ≤ p := fun p hp => by
      by_cases hap : a = p
      · exact hap.le
      · exact (hc ha hp hap).elim id fun h => hmin hp h
    by_cases hca : c ≤ x a
    · refine ⟨single a c, x - single a c, fun p => ?_, fun p => ?_, add_sub_cancel _ _, by simp,
        fun p hp q hq => ?_⟩
      · by_cases h : a = p <;> simp [h, h0]
      · by_cases h : a = p
        · subst h
          simpa using hca
        · simpa [single_apply, h] using hx p
      · obtain rfl : p = a := by simpa using support_single_subset hp
        by_cases hpq : p = q
        · exact hpq.le
        · refine hle q (mem_support_iff.2 fun h => mem_support_iff.1 hq ?_)
          simp [h, hpq]
    · push Not at hca
      have hsum : (x.erase a).sum (fun _ r => r) + x a = x.sum fun _ r => r := by
        rw [add_comm]
        exact Finsupp.add_sum_erase' x a (fun _ r => r) fun _ => rfl
      have hsub : (x.erase a).support ⊆ x.support := by
        rw [support_erase]
        exact Finset.erase_subset _ _
      obtain ⟨α, β, hα, hβ, hαβ, hs, hl⟩ := ih (x.erase a)
        (by rw [support_erase, Finset.card_erase_of_mem ha, hn]; rfl)
        (fun p => by
          by_cases h : p = a
          · simp [h]
          · simpa [erase_ne h] using hx p)
        (hc.mono (Finset.coe_subset.2 hsub)) (c - x a) (by linarith) (by linarith)
      refine ⟨single a (x a) + α, β, fun p => ?_, hβ, ?_, ?_, fun p hp q hq => ?_⟩
      · by_cases h : a = p
        · subst h
          simpa using add_nonneg (hx a) (hα a)
        · simpa [single_apply, h] using hα p
      · rw [add_assoc, hαβ]
        exact Finsupp.single_add_erase a x
      · rw [sum_add_index' (fun _ => rfl) fun _ _ _ => rfl, hs, sum_single_index rfl]
        ring
      · have hq' : q ∈ x.support := by
          refine hsub (mem_support_iff.2 ?_)
          have h2 : 0 < β q := (hβ q).lt_of_ne' (mem_support_iff.1 hq)
          rw [← hαβ, Finsupp.add_apply]
          linarith [hα q]
        by_cases h : a = p
        · exact h ▸ hle q hq'
        · refine hl p (mem_support_iff.2 ?_) q hq
          simpa [single_apply, h] using mem_support_iff.1 hp

end Split

section Products

variable {P Q : Type*} [PartialOrder P] [PartialOrder Q]

/-- For all posets `P` and `Q` the two projections induce a bijective map from the realization of
the order complex of `P × Q` to the product of the realizations of the order complexes of `P` and
`Q`. -/
theorem orderComplexProdMap_bijective_of_poset :
    Function.Bijective (orderComplexProdMap (P := P) (Q := Q)) := by
  constructor
  · intro z z' h
    refine Subtype.ext (eq_of_mapDomain_eq_of_isChain_support _ _ (Realization.nonneg _ z)
      (Realization.nonneg _ z') (mem_orderComplex_iff.1 (support_mem _ z)).2
      (mem_orderComplex_iff.1 (support_mem _ z')).2 ?_ ?_)
    · rw [← orderComplexProdMap_fst, ← orderComplexProdMap_fst, h]
    · rw [← orderComplexProdMap_snd, ← orderComplexProdMap_snd, h]
  · intro p
    let K : AbstractSimplicialComplex (LinearExtension P) := orderComplex P
    let L : AbstractSimplicialComplex (LinearExtension Q) := orderComplex Q
    have hKL : K.orderedProd L = orderComplex (P × Q) := orderedProd_orderComplex
    have hs : (standardGeometricComplex (K.orderedProd L)).space =
        (standardGeometricComplex (orderComplex (P × Q))).space := by rw [hKL]; rfl
    obtain ⟨z, h₁, h₂⟩ := K.exists_realization_orderedProd L p.1 p.2
    refine ⟨⟨z.1, hs.le z.2⟩, Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)⟩
    · refine (orderComplexProdMap_fst _).trans ?_
      have := congrArg Subtype.val h₁
      simp only [PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val,
        PreAbstractSimplicialComplex.SimplicialMap.coe_domainRestrict,
        PreAbstractSimplicialComplex.SimplicialMap.coe_orderedProdFst] at this
      exact this
    · refine (orderComplexProdMap_snd _).trans ?_
      have := congrArg Subtype.val h₂
      simp only [PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val,
        PreAbstractSimplicialComplex.SimplicialMap.coe_domainRestrict,
        PreAbstractSimplicialComplex.SimplicialMap.coe_orderedProdSnd] at this
      exact this

end Products

section Intervals

variable {P : Type*} [PartialOrder P]

/-- The weights on the elements of `P` that are given by weights on intervals: half of the weight of
an interval goes to each of its two endpoints. -/
def midpointWeights (z : NonemptyInterval P →₀ ℝ) : P →₀ ℝ :=
  (1 / 2 : ℝ) • (z.mapDomain (fun I => I.fst) + z.mapDomain fun I => I.snd)

theorem midpointWeights_single (I : NonemptyInterval P) :
    midpointWeights (single I 1) = (1 / 2 : ℝ) • (single I.fst 1 + single I.snd 1) := by
  rw [midpointWeights, mapDomain_single, mapDomain_single]

theorem midpointWeights_add (z w : NonemptyInterval P →₀ ℝ) :
    midpointWeights (z + w) = midpointWeights z + midpointWeights w := by
  simp only [midpointWeights, mapDomain_add, ← smul_add]
  congr 1
  abel

theorem midpointWeights_smul (c : ℝ) (z : NonemptyInterval P →₀ ℝ) :
    midpointWeights (c • z) = c • midpointWeights z := by
  simp only [midpointWeights, mapDomain_smul, ← smul_add]
  rw [smul_comm]

private theorem mapDomain_apply_nonneg {V W : Type*} (f : V → W) {z : V →₀ ℝ} (hz : ∀ v, 0 ≤ z v)
    (w : W) :
    0 ≤ z.mapDomain f w := by
  rw [mapDomain, Finsupp.sum_apply]
  refine Finset.sum_nonneg fun u _ => ?_
  dsimp only
  rw [single_apply]
  split_ifs
  exacts [hz u, le_rfl]

theorem midpointWeights_nonneg {z : NonemptyInterval P →₀ ℝ} (hz : ∀ I, 0 ≤ z I) (p : P) :
    0 ≤ midpointWeights z p :=
  mul_nonneg (by norm_num) (add_nonneg (mapDomain_apply_nonneg _ hz p)
    (mapDomain_apply_nonneg _ hz p))

/-- The support of the weights on `P` consists of the endpoints of the intervals in the support. -/
theorem support_midpointWeights {z : NonemptyInterval P →₀ ℝ} (hz : ∀ I, 0 ≤ z I) :
    (midpointWeights z).support =
      z.support.image (fun I => I.fst) ∪ z.support.image fun I => I.snd := by
  rw [← support_mapDomain_of_nonneg hz, ← support_mapDomain_of_nonneg hz]
  ext p
  have h₁ := mapDomain_apply_nonneg (fun I : NonemptyInterval P => I.fst) hz p
  have h₂ := mapDomain_apply_nonneg (fun I : NonemptyInterval P => I.snd) hz p
  rw [Finset.mem_union, mem_support_iff, mem_support_iff, mem_support_iff, midpointWeights,
    Finsupp.smul_apply, Finsupp.add_apply, smul_eq_mul, Ne, mul_eq_zero,
    or_iff_right (by norm_num), add_eq_zero_iff_of_nonneg h₁ h₂, not_and_or]

theorem sum_midpointWeights (z : NonemptyInterval P →₀ ℝ) :
    ((midpointWeights z).sum fun _ r => r) = z.sum fun _ r => r := by
  rw [midpointWeights, sum_smul_index fun _ => rfl, ← Finsupp.mul_sum,
    sum_add_index' (fun _ => rfl) fun _ _ _ => rfl, sum_mapDomain_index (fun _ => rfl)
    fun _ _ _ => rfl, sum_mapDomain_index (fun _ => rfl) fun _ _ _ => rfl]
  ring

/-- The endpoints of the intervals of a chain of intervals form a chain. -/
theorem isChain_endpoints {S : Set (NonemptyInterval P)} (hS : IsChain (· ≤ ·) S) :
    IsChain (· ≤ ·) ((fun I => I.fst) '' S ∪ (fun I => I.snd) '' S) := by
  have key : ∀ I ∈ S, ∀ J ∈ S, (I.fst ≤ J.fst ∨ J.fst ≤ I.fst) ∧ I.fst ≤ J.snd ∧
      (I.snd ≤ J.snd ∨ J.snd ≤ I.snd) := by
    intro I hI J hJ
    rcases hS.total hI hJ with h | h
    · exact ⟨Or.inr h.1, I.fst_le_snd.trans h.2, Or.inl h.2⟩
    · exact ⟨Or.inl h.1, le_trans h.1 J.fst_le_snd, Or.inr h.2⟩
  rintro _ (⟨I, hI, rfl⟩ | ⟨I, hI, rfl⟩) _ (⟨J, hJ, rfl⟩ | ⟨J, hJ, rfl⟩) -
  · exact (key I hI J hJ).1
  · exact Or.inl (key I hI J hJ).2.1
  · exact Or.inr (key J hJ I hI).2.1
  · exact (key I hI J hJ).2.2

/-- The map from the realization of the order complex of the poset of intervals to the realization
of the order complex of `P` that sends every interval to the midpoint of its endpoints and is linear
on every closed simplex. -/
def intervalComplexMap (z : (orderComplex (NonemptyInterval P)).Realization) :
    (orderComplex P).Realization :=
  ⟨midpointWeights z.1, TauCeti.mem_standardGeometricComplex_space_iff.2
    ⟨midpointWeights_nonneg (Realization.nonneg _ z),
      (sum_midpointWeights z.1).trans (Realization.sum_eq_one _ z), by
      have h := mem_orderComplex_iff.1 (support_mem _ z)
      rw [support_midpointWeights (Realization.nonneg _ z)]
      refine mem_orderComplex_iff.2 ⟨(h.1.image _).inl, ?_⟩
      rw [Finset.coe_union, Finset.coe_image, Finset.coe_image]
      exact isChain_endpoints h.2⟩⟩

@[simp] theorem intervalComplexMap_val (z : (orderComplex (NonemptyInterval P)).Realization) :
    (intervalComplexMap z).1 = midpointWeights z.1 := rfl

/-- The image of a point `z` lies in the closed simplex with the vertices `σ` if and only if all
intervals in the support of `z` have their endpoints in `σ`. -/
theorem support_intervalComplexMap_subset_iff (z : (orderComplex (NonemptyInterval P)).Realization)
    (σ : Finset P) :
    (intervalComplexMap z).1.support ⊆ σ ↔ ∀ I ∈ z.1.support, I.fst ∈ σ ∧ I.snd ∈ σ := by
  rw [intervalComplexMap_val, support_midpointWeights (Realization.nonneg _ z),
    Finset.union_subset_iff, Finset.image_subset_iff, Finset.image_subset_iff, ← forall₂_and]

theorem continuous_intervalComplexMap : Continuous (intervalComplexMap (P := P)) := by
  refine continuous_iff_faceInclusion.2 fun τ => ?_
  have hτ := mem_orderComplex_iff.1 τ.2
  refine continuous_realization_of_support (K := orderComplex P)
    ⟨τ.1.image (fun I => I.fst) ∪ τ.1.image fun I => I.snd,
      mem_orderComplex_iff.2 ⟨(hτ.1.image _).inl, by
        rw [Finset.coe_union, Finset.coe_image, Finset.coe_image]
        exact isChain_endpoints hτ.2⟩⟩ (fun z => ?_) fun p => ?_
  · rw [Function.comp_apply, intervalComplexMap_val, faceInclusion_val,
      support_midpointWeights (StandardSimplex.nonneg z)]
    exact Finset.union_subset_union (Finset.image_subset_image (StandardSimplex.support_subset z))
      (Finset.image_subset_image (StandardSimplex.support_subset z))
  · have h (f : NonemptyInterval P → P) :
        Continuous fun z : StandardSimplex τ.1 => (z.1.mapDomain f) p := by
      refine ((continuous_apply p).comp (continuous_induced_dom.comp
        (StandardSimplex.continuous_map f))).congr fun z => ?_
      exact congrArg (fun w : P →₀ ℝ => w p) (StandardSimplex.map_val z f)
    refine ((continuous_const (y := (1 / 2 : ℝ))).mul
      ((h fun I => I.fst).add (h fun I => I.snd))).congr fun z => ?_
    rw [Function.comp_apply, intervalComplexMap_val, faceInclusion_val]
    rfl

open scoped Classical in
/-- The total weight of a set. -/
private def weightOn (s : Set P) (u : P →₀ ℝ) : ℝ := u.sum fun p r => if p ∈ s then r else 0

omit [PartialOrder P] in
private theorem weightOn_add (s : Set P) (u v : P →₀ ℝ) :
    weightOn s (u + v) = weightOn s u + weightOn s v :=
  sum_add_index' (fun _ => by simp) fun _ _ _ => by split_ifs <;> simp

open scoped Classical in
private theorem weightOn_mapDomain (s : Set P) (f : NonemptyInterval P → P)
    (z : NonemptyInterval P →₀ ℝ) :
    weightOn s (z.mapDomain f) = z.sum fun I r => if f I ∈ s then r else 0 :=
  sum_mapDomain_index (fun _ => by simp) fun _ _ _ => by split_ifs <;> simp

open scoped Classical in
private theorem eq_weightOn_sub (u : P →₀ ℝ) (p : P) :
    u p = weightOn (Set.Iic p) u - weightOn (Set.Iio p) u := by
  rw [weightOn, weightOn, Finsupp.sum, Finsupp.sum, ← Finset.sum_sub_distrib]
  have h : ∀ q ∈ u.support, ((if q ∈ Set.Iic p then u q else 0) -
      if q ∈ Set.Iio p then u q else 0) = if q = p then u q else 0 := by
    intro q _
    by_cases hq : q = p
    · simp [hq]
    · simp [lt_iff_le_and_ne, hq]
  rw [Finset.sum_congr rfl h, Finset.sum_ite_eq']
  split_ifs with hp
  · rfl
  · simpa using hp

open scoped Classical in
/-- The lower endpoints have weight `min 1 (2 x s)` on a lower set `s`, where `x` are the weights on
the elements of the poset. -/
private theorem weightOn_fst (z : (orderComplex (NonemptyInterval P)).Realization) {s : Set P}
    (hs : IsLowerSet s) : weightOn s (z.1.mapDomain fun I => I.fst) =
      min 1 (weightOn s (z.1.mapDomain (fun I => I.fst) + z.1.mapDomain fun I => I.snd)) := by
  have hz := Realization.nonneg _ z
  have h1 : ∑ I ∈ z.1.support, z.1 I = 1 := Realization.sum_eq_one _ z
  have hc := (mem_orderComplex_iff.1 (support_mem _ z)).2
  rw [weightOn_add, weightOn_mapDomain, weightOn_mapDomain, Finsupp.sum, Finsupp.sum]
  have ha : ∑ I ∈ z.1.support, (if I.fst ∈ s then z.1 I else 0) ≤ 1 := by
    rw [← h1]
    exact Finset.sum_le_sum fun I _ => by split_ifs; exacts [le_rfl, hz I]
  have hb : 0 ≤ ∑ I ∈ z.1.support, if I.snd ∈ s then z.1 I else 0 :=
    Finset.sum_nonneg fun I _ => by split_ifs; exacts [hz I, le_rfl]
  by_cases h : ∃ I ∈ z.1.support, I.snd ∈ s
  · obtain ⟨I, hI, hIs⟩ := h
    have : ∑ I ∈ z.1.support, (if I.fst ∈ s then z.1 I else 0) = 1 := by
      rw [← h1]
      refine Finset.sum_congr rfl fun J hJ => ite_eq_left (hs ?_ hIs)
      rcases hc.total (Finset.mem_coe.2 hI) (Finset.mem_coe.2 hJ) with h | h
      · exact h.1.trans I.fst_le_snd
      · exact J.fst_le_snd.trans h.2
    rw [this, min_eq_left (by linarith)]
  · push Not at h
    have h0 : ∑ I ∈ z.1.support, (if I.snd ∈ s then z.1 I else 0) = 0 :=
      Finset.sum_eq_zero fun I hI => ite_eq_right (h I hI)
    rw [h0, add_zero, min_eq_right ha]

theorem intervalComplexMap_injective : Function.Injective (intervalComplexMap (P := P)) := by
  intro z z' h
  have hsum : (z.1.mapDomain (fun I => I.fst) + z.1.mapDomain fun I => I.snd) =
      z'.1.mapDomain (fun I => I.fst) + z'.1.mapDomain fun I => I.snd := by
    have h2 : midpointWeights z.1 = midpointWeights z'.1 := congrArg Subtype.val h
    exact (smul_right_injective _ (by norm_num : (1 / 2 : ℝ) ≠ 0)) h2
  have hfst : z.1.mapDomain (fun I => I.fst) = z'.1.mapDomain fun I => I.fst := by
    ext p
    rw [eq_weightOn_sub, eq_weightOn_sub (z'.1.mapDomain _), weightOn_fst z (IsLowerSet.Iic p),
      weightOn_fst z (IsLowerSet.Iio p), weightOn_fst z' (IsLowerSet.Iic p),
      weightOn_fst z' (IsLowerSet.Iio p), hsum]
  have hsnd : z.1.mapDomain (fun I => I.snd) = z'.1.mapDomain fun I => I.snd := by
    rw [hfst] at hsum
    exact add_left_cancel hsum
  have hchain (z : (orderComplex (NonemptyInterval P)).Realization) : IsChain (· ≤ ·)
      ((z.1.mapDomain NonemptyInterval.toDualProd).support : Set (Pᵒᵈ × P)) := by
    rw [support_mapDomain_of_nonneg (Realization.nonneg _ z), Finset.coe_image]
    exact NonemptyInterval.toDualProd_mono.isChain_image
      (mem_orderComplex_iff.1 (support_mem _ z)).2
  refine Subtype.ext (mapDomain_injective NonemptyInterval.toDualProd_injective ?_)
  refine eq_of_mapDomain_eq_of_isChain_support _ _
    (mapDomain_apply_nonneg _ (Realization.nonneg _ z))
    (mapDomain_apply_nonneg _ (Realization.nonneg _ z'))
    (hchain z) (hchain z') ?_ ?_
  · rw [← mapDomain_comp, ← mapDomain_comp]
    have := congrArg (mapDomain OrderDual.toDual) hfst
    rwa [← mapDomain_comp, ← mapDomain_comp] at this
  · rw [← mapDomain_comp, ← mapDomain_comp]
    exact hsnd

theorem intervalComplexMap_surjective : Function.Surjective (intervalComplexMap (P := P)) := by
  intro x
  have hx := mem_orderComplex_iff.1 (support_mem _ x)
  have hsum : ((2 : ℝ) • x.1).sum (fun _ r => r) = 2 := by
    rw [sum_smul_index fun _ => rfl, ← Finsupp.mul_sum, Realization.sum_eq_one _ x, mul_one]
  have hsupp : ((2 : ℝ) • x.1).support = x.1.support := support_smul_eq two_ne_zero
  obtain ⟨α, β, hα, hβ, hαβ, hs, hl⟩ := exists_lower_upper_split _ ((2 : ℝ) • x.1) rfl
    (fun p => mul_nonneg zero_le_two (Realization.nonneg _ x p)) (by rw [hsupp]; exact hx.2) 1
    zero_le_one (by rw [hsum]; exact one_le_two)
  have hsβ : (β.sum fun _ r => r) = 1 := by
    have := hsum
    rw [← hαβ, sum_add_index' (fun _ => rfl) fun _ _ _ => rfl, hs] at this
    linarith
  have hαs : α.support ⊆ x.1.support := fun p hp => by
    rw [← hsupp, mem_support_iff, ← hαβ, Finsupp.add_apply]
    exact (add_pos_of_pos_of_nonneg ((hα p).lt_of_ne' (mem_support_iff.1 hp)) (hβ p)).ne'
  have hβs : β.support ⊆ x.1.support := fun p hp => by
    rw [← hsupp, mem_support_iff, ← hαβ, Finsupp.add_apply]
    exact (add_pos_of_nonneg_of_pos (hα p) ((hβ p).lt_of_ne' (mem_support_iff.1 hp))).ne'
  have hne {u : P →₀ ℝ} (hu : (u.sum fun _ r => r) = 1) : u.support.Nonempty :=
    support_nonempty_iff.2 fun h => by simp [h] at hu
  let a : (orderComplex Pᵒᵈ).Realization := ⟨α.mapDomain OrderDual.toDual,
    TauCeti.mem_standardGeometricComplex_space_iff.2 ⟨mapDomain_apply_nonneg _ hα,
      (sum_mapDomain_index (fun _ => rfl) fun _ _ _ => rfl).trans hs, by
      rw [support_mapDomain_of_nonneg hα]
      refine mem_orderComplex_iff.2 ⟨(hne hs).image _, ?_⟩
      rw [Finset.coe_image]
      rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ -
      exact (hx.2.total (hαs hp) (hαs hq)).symm⟩⟩
  let b : (orderComplex P).Realization := ⟨β,
    TauCeti.mem_standardGeometricComplex_space_iff.2 ⟨hβ, hsβ,
      mem_orderComplex_iff.2 ⟨hne hsβ, hx.2.mono (Finset.coe_subset.2 hβs)⟩⟩⟩
  obtain ⟨w, hw⟩ := orderComplexProdMap_bijective_of_poset.2 (a, b)
  have hw₁ : w.1.mapDomain Prod.fst = α.mapDomain OrderDual.toDual :=
    (orderComplexProdMap_fst w).symm.trans (congrArg (fun p => p.1.1) hw)
  have hw₂ : w.1.mapDomain Prod.snd = β :=
    (orderComplexProdMap_snd w).symm.trans (congrArg (fun p => p.2.1) hw)
  have hwr : (w.1.support : Set (Pᵒᵈ × P)) ⊆ Set.range NonemptyInterval.toDualProd := by
    rintro ⟨p, q⟩ hpq
    have hp : p ∈ (w.1.mapDomain Prod.fst).support := by
      rw [support_mapDomain_of_nonneg (Realization.nonneg _ w)]
      exact Finset.mem_image_of_mem _ hpq
    have hq : q ∈ (w.1.mapDomain Prod.snd).support := by
      rw [support_mapDomain_of_nonneg (Realization.nonneg _ w)]
      exact Finset.mem_image_of_mem _ hpq
    rw [hw₁, support_mapDomain_of_nonneg hα] at hp
    obtain ⟨p', hp', rfl⟩ := Finset.mem_image.1 hp
    exact ⟨⟨(p', q), hl p' hp' q (hw₂ ▸ hq)⟩, rfl⟩
  let z := w.1.comapDomain NonemptyInterval.toDualProd NonemptyInterval.toDualProd_injective.injOn
  have hz : z.mapDomain NonemptyInterval.toDualProd = w.1 :=
    mapDomain_comapDomain _ NonemptyInterval.toDualProd_injective _ hwr
  have hz₁ : z.mapDomain (fun I => I.fst) = α := by
    refine mapDomain_injective OrderDual.toDual.injective ?_
    rw [← hw₁, ← hz, ← mapDomain_comp, ← mapDomain_comp]
    rfl
  have hz₂ : z.mapDomain (fun I => I.snd) = β := by
    rw [← hw₂, ← hz, ← mapDomain_comp]
    rfl
  have hz0 : ∀ I, 0 ≤ z I := fun I => Realization.nonneg _ w _
  have hzs : (z.sum fun _ r => r) = 1 := by
    rw [← hs, ← hz₁]
    exact (sum_mapDomain_index (h := fun _ r => r) (fun _ => rfl) fun _ _ _ => rfl).symm
  refine ⟨⟨z, TauCeti.mem_standardGeometricComplex_space_iff.2 ⟨hz0, hzs,
    mem_orderComplex_iff.2 ⟨support_nonempty_iff.2 fun h => by simp [h] at hzs, ?_⟩⟩⟩, ?_⟩
  · intro I hI J hJ _
    have hmem {I : NonemptyInterval P} (hI : I ∈ z.support) :
        I.toDualProd ∈ (w.1.support : Set (Pᵒᵈ × P)) :=
      mem_support_iff.2 (show z I ≠ 0 from mem_support_iff.1 hI)
    exact (mem_orderComplex_iff.1 (support_mem _ w)).2.total (hmem hI) (hmem hJ)
  · refine Subtype.ext ?_
    rw [intervalComplexMap_val, midpointWeights, hz₁, hz₂, hαβ, smul_smul]
    norm_num

theorem intervalComplexMap_bijective : Function.Bijective (intervalComplexMap (P := P)) :=
  ⟨intervalComplexMap_injective, intervalComplexMap_surjective⟩

variable (P) in
/-- **The order complex of the poset of intervals.** For every poset `P` the map that sends an
interval to the midpoint of its endpoints induces a homeomorphism from the realization of the order
complex of the poset of closed intervals of `P` to the realization of the order complex of `P`. -/
def intervalComplexHomeomorph :
    (orderComplex (NonemptyInterval P)).Realization ≃ₜ (orderComplex P).Realization where
  toEquiv := Equiv.ofBijective intervalComplexMap intervalComplexMap_bijective
  continuous_toFun := continuous_intervalComplexMap
  continuous_invFun := by
    refine continuous_iff_faceInclusion.2 fun σ => ?_
    let S : Finset (NonemptyInterval P) := ((σ.1 ×ˢ σ.1).finite_toSet.preimage
      NonemptyInterval.toProd_injective.injOn).toFinset
    refine continuous_of_comp_injective continuous_intervalComplexMap intervalComplexMap_injective
      (isCompact_setOf_support_subset _ S) (fun t => ?_) ((continuous_faceInclusion _ σ).congr
        fun t => (Equiv.ofBijective_apply_symm_apply _ intervalComplexMap_bijective _).symm)
    intro I hI
    let z := (Equiv.ofBijective _ (intervalComplexMap_bijective (P := P))).symm
      (faceInclusion _ σ t)
    have h : (midpointWeights z.1).support ⊆ σ.1 := by
      have : (intervalComplexMap z).1 = t.1 := by
        rw [Equiv.ofBijective_apply_symm_apply _ intervalComplexMap_bijective, faceInclusion_val]
      rw [← intervalComplexMap_val, this]
      exact StandardSimplex.support_subset t
    rw [support_midpointWeights (Realization.nonneg _ z)] at h
    rw [Set.Finite.mem_toFinset]
    exact Finset.mem_coe.2 (Finset.mem_product.2
      ⟨h (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hI)),
        h (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hI))⟩)

@[simp] theorem intervalComplexHomeomorph_val
    (z : (orderComplex (NonemptyInterval P)).Realization) :
    (intervalComplexHomeomorph P z).1 = midpointWeights z.1 := rfl

end Intervals

end TopComb.Nerve
