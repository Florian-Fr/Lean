module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Homology.HomologicalComplex
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Tactic.Ring
public import TopComb.Hom.Cells

/-!
# The oriented cells of a complex of products of simplices and their chains

Let `V` and `W` be linearly ordered, `V` finite, and let `K` be a complex of products of simplices
with factors indexed by `V` and vertices in `W`. Every cell `η` has a standard orientation: each
simplex `η v` is oriented by the order of `W`, and the product by the order of `V`. The facets of
`η` are obtained by deleting one element `w` from a factor `η v` with at least two elements. The
incidence number of this facet in `η` is `(-1)^(k + d)`, where `k` is the number of elements of
`η v` that are smaller than `w`, and `d` is the dimension of the product of the simplices `η u`,
`u < v`.

* `ProductComplex.Cell K n`: the cells of dimension `n`.
* `ProductComplex.del η v w`: the facet; `ProductComplex.facetIndex η`: the pairs `(v, w)` that give
  facets, each facet once (`del_injOn`).
* `ProductComplex.facetSign η v w`: the sign; `ProductComplex.incidence θ η`: the incidence number.
* `ProductComplex.cellBoundary`, `ProductComplex.cellBoundary_cellBoundary`: the boundary and
  `∂ ∘ ∂ = 0`.
* `ProductComplex.cellChainComplex R K`: the chain complex, free on the cells of dimension `n` in
  degree `n`; `ProductComplex.cellAugmentation`: the sum of the coefficients in degree `0`.
* `ProductComplex.cellInclusion`: the inclusion of the chains of a subcomplex.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: Section 20.6.1, p. 369,
  with the formula (20.15).
-/

@[expose] public section

open Finset CategoryTheory

namespace TopComb.ProductComplex

universe u v

variable {V W : Type u} [Fintype V] [LinearOrder V] [LinearOrder W]

/-- The cells of dimension `n` of a complex of products of simplices. -/
abbrev Cell (K : ProductComplex V W) (n : ℕ) : Type u :=
  {η : V → NonemptyFinset W // η ∈ K ∧ dim η = n}

/-! ### Facets -/

section Facets

variable {η : V → NonemptyFinset W} {v v' : V} {w w' : W}

/-- The cell obtained from `η` by deleting the element `w` of the factor `η v`; if no other element
is left in this factor, the cell is not changed. -/
def del (η : V → NonemptyFinset W) (v : V) (w : W) : V → NonemptyFinset W :=
  if h : ((η v).1.erase w).Nonempty then Function.update η v ⟨(η v).1.erase w, h⟩ else η

/-- The pairs `(v, w)` with `w ∈ η v` such that `η v` has at least two elements. They index the
facets of the cell `η`. -/
def facetIndex (η : V → NonemptyFinset W) : Finset (Σ _ : V, W) :=
  univ.sigma fun v => if 1 < #(η v).1 then (η v).1 else ∅

omit [LinearOrder V] [LinearOrder W] in
@[simp] theorem mem_facetIndex {p : Σ _ : V, W} :
    p ∈ facetIndex η ↔ p.2 ∈ (η p.1).1 ∧ 1 < #(η p.1).1 := by
  unfold facetIndex
  rw [mem_sigma]
  split_ifs with h <;> simp [h]

omit [Fintype V] [LinearOrder V] in
theorem erase_nonempty (h : 1 < #(η v).1) (w : W) : ((η v).1.erase w).Nonempty := by
  rw [← card_pos]
  have := pred_card_le_card_erase (s := (η v).1) (a := w)
  omega

omit [Fintype V] in
theorem coe_del (h : 1 < #(η v).1) (w : W) (u : V) :
    (del η v w u).1 = if u = v then (η v).1.erase w else (η u).1 := by
  unfold del
  rw [dite_eq_left (erase_nonempty h w)]
  rcases eq_or_ne u v with rfl | hu
  · simp
  · rw [Function.update_of_ne hu, ite_eq_right hu]

omit [Fintype V] in
theorem coe_del_self (h : 1 < #(η v).1) (w : W) : (del η v w v).1 = (η v).1.erase w := by
  rw [coe_del h, ite_eq_left rfl]

omit [Fintype V] in
theorem del_of_ne {u : V} (hu : u ≠ v) (w : W) : del η v w u = η u := by
  unfold del
  split_ifs
  · rw [Function.update_of_ne hu]
  · rfl

omit [Fintype V] in
theorem del_le (η : V → NonemptyFinset W) (v : V) (w : W) : del η v w ≤ η := by
  intro u
  unfold del
  split_ifs with h
  · rcases eq_or_ne u v with rfl | hu
    · rw [Function.update_self]
      exact erase_subset _ _
    · rw [Function.update_of_ne hu]
  · exact le_rfl

omit [Fintype V] in
theorem card_del_self (h : 1 < #(η v).1) (hw : w ∈ (η v).1) :
    #(del η v w v).1 + 1 = #(η v).1 := by
  rw [coe_del_self h, card_erase_add_one hw]

/-- A facet has one dimension less than the cell. -/
theorem dim_del (h : 1 < #(η v).1) (hw : w ∈ (η v).1) : dim (del η v w) + 1 = dim η := by
  unfold dim
  rw [← add_sum_erase univ _ (mem_univ v),
    ← add_sum_erase univ (fun u => #(η u).1 - 1) (mem_univ v),
    sum_congr rfl fun u hu => by rw [del_of_ne (ne_of_mem_erase hu)]]
  have := card_del_self h hw
  omega

/-- Different pairs give different facets. -/
theorem del_injOn (η : V → NonemptyFinset W) :
    Set.InjOn (fun p : Σ _ : V, W => del η p.1 p.2) (facetIndex η) := by
  rintro ⟨v, w⟩ hp ⟨v', w'⟩ hq h
  rw [mem_coe, mem_facetIndex] at hp hq
  dsimp only at hp hq h
  have h₁ := congrArg Subtype.val (congrFun h v)
  rw [coe_del_self hp.2] at h₁
  rcases eq_or_ne v v' with rfl | hv
  · rw [coe_del_self hq.2] at h₁
    rw [erase_injOn _ hp.1 hq.1 h₁]
  · rw [del_of_ne hv] at h₁
    exact absurd h₁ (erase_ssubset hp.1).ne

/-- The facets of `η` are the cells below `η` of one dimension less. -/
theorem exists_del_eq {θ : V → NonemptyFinset W} (h : θ ≤ η) (hd : dim θ + 1 = dim η) :
    ∃ p ∈ facetIndex η, del η p.1 p.2 = θ := by
  have hlt : θ < η := lt_of_le_of_ne h fun h' => by rw [h'] at hd; omega
  obtain ⟨-, v, hv⟩ := Pi.lt_def.1 hlt
  obtain ⟨w, hw, hw'⟩ := exists_of_ssubset (show (θ v).1 ⊂ (η v).1 from hv)
  have hc : 1 < #(η v).1 := lt_of_le_of_lt (θ v).2.card_pos (card_lt_card hv)
  have hle : θ ≤ del η v w := by
    intro u
    change (θ u).1 ⊆ (del η v w u).1
    rw [coe_del hc]
    split_ifs with hu
    · subst hu
      exact fun x hx => mem_erase.2 ⟨fun hx' => hw' (hx' ▸ hx), h u hx⟩
    · exact h u
  refine ⟨⟨v, w⟩, mem_facetIndex.2 ⟨hw, hc⟩, (hle.eq_or_lt.resolve_right fun hlt' => ?_).symm⟩
  have h₁ := dim_strictMono hlt'
  have h₂ := dim_del hc hw
  omega

/-- After one deletion the second one is possible if and only if it was possible before, up to the
order of the two deletions. -/
theorem mem_facetIndex_del_symm {p q : Σ _ : V, W} (hp : p ∈ facetIndex η)
    (hq : q ∈ facetIndex (del η p.1 p.2)) :
    p ≠ q ∧ q ∈ facetIndex η ∧ p ∈ facetIndex (del η q.1 q.2) := by
  obtain ⟨v, w⟩ := p
  obtain ⟨v', w'⟩ := q
  rw [mem_facetIndex] at hp hq
  dsimp only at hp hq ⊢
  rcases eq_or_ne v' v with rfl | hv
  · have hc := card_del_self hp.2 hp.1
    rw [coe_del_self hp.2, mem_erase] at hq
    rw [coe_del_self hp.2] at hc
    have hq' : (⟨v', w'⟩ : Σ _ : V, W) ∈ facetIndex η := mem_facetIndex.2 ⟨hq.1.2, hp.2⟩
    have hc' := card_del_self (w := w') hp.2 hq.1.2
    refine ⟨fun h => hq.1.1 ?_, hq', ?_⟩
    · cases h; rfl
    · rw [mem_facetIndex]
      dsimp only
      refine ⟨?_, by omega⟩
      rw [coe_del_self hp.2]
      exact mem_erase.2 ⟨hq.1.1.symm, hp.1⟩
  · rw [del_of_ne hv] at hq
    refine ⟨fun h => hv ?_, mem_facetIndex.2 hq, ?_⟩
    · cases h; rfl
    · rw [mem_facetIndex]
      dsimp only
      rw [del_of_ne hv.symm]
      exact hp

/-- The two orders of deleting two elements give the same cell. -/
theorem del_comm {p q : Σ _ : V, W} (hp : p ∈ facetIndex η) (hq : q ∈ facetIndex (del η p.1 p.2)) :
    del (del η p.1 p.2) q.1 q.2 = del (del η q.1 q.2) p.1 p.2 := by
  obtain ⟨-, hq', hp'⟩ := mem_facetIndex_del_symm hp hq
  rw [mem_facetIndex] at hp hq hp' hq'
  refine funext fun u => Subtype.ext ?_
  rw [coe_del hq.2, coe_del hp'.2]
  by_cases h₁ : u = q.1 <;> by_cases h₂ : u = p.1
  · rw [ite_eq_left h₁, ite_eq_left h₂, ← h₁, ← h₂, coe_del_self (h₂ ▸ hp.2),
      coe_del_self (h₁ ▸ hq'.2), erase_right_comm]
  · rw [ite_eq_left h₁, ite_eq_right h₂, ← h₁, del_of_ne h₂, coe_del_self (h₁ ▸ hq'.2)]
  · rw [ite_eq_right h₁, ite_eq_left h₂, ← h₂, del_of_ne h₁, coe_del_self (h₂ ▸ hp.2)]
  · rw [ite_eq_right h₁, ite_eq_right h₂, del_of_ne h₂, del_of_ne h₁]

end Facets

/-! ### Signs -/

section Signs

variable {η : V → NonemptyFinset W} {v v' : V} {w w' : W}

/-- The number of elements of `η v` smaller than `w`, plus the dimension of the product of the
factors before `v`. -/
def facetExponent (η : V → NonemptyFinset W) (v : V) (w : W) : ℕ :=
  #{x ∈ (η v).1 | x < w} + ∑ u with u < v, (#(η u).1 - 1)

/-- The incidence number of the facet `del η v w` in `η` for the standard orientations. -/
def facetSign (η : V → NonemptyFinset W) (v : V) (w : W) : ℤ := (-1) ^ facetExponent η v w

/-- Deleting an element does not change the exponents of the elements before it. -/
theorem facetExponent_del_of_lt (h : 1 < #(η v').1) (hlt : v < v' ∨ v = v' ∧ w < w') :
    facetExponent (del η v' w') v w = facetExponent η v w := by
  unfold facetExponent
  have h₂ : ∑ u with u < v, (#(del η v' w' u).1 - 1) = ∑ u with u < v, (#(η u).1 - 1) := by
    refine sum_congr rfl fun u hu => ?_
    rw [del_of_ne]
    rintro rfl
    rcases hlt with h' | ⟨rfl, -⟩
    · exact absurd (mem_filter.1 hu).2 h'.not_gt
    · exact lt_irrefl _ (mem_filter.1 hu).2
  rw [h₂]
  congr 1
  rcases hlt with h' | ⟨rfl, hw⟩
  · rw [del_of_ne h'.ne]
  · rw [coe_del_self h]
    congr 1
    ext x
    simp only [mem_filter, mem_erase]
    exact ⟨fun hx => ⟨hx.1.2, hx.2⟩, fun hx => ⟨⟨(hx.2.trans hw).ne, hx.1⟩, hx.2⟩⟩

/-- Deleting an element lowers the exponents of the elements after it by one. -/
theorem facetExponent_del_of_gt (h : 1 < #(η v).1) (hw : w ∈ (η v).1)
    (hlt : v < v' ∨ v = v' ∧ w < w') :
    facetExponent (del η v w) v' w' + 1 = facetExponent η v' w' := by
  unfold facetExponent
  rcases hlt with h' | ⟨rfl, hw'⟩
  · rw [del_of_ne h'.ne', add_assoc]
    congr 1
    have hv : v ∈ univ.filter (· < v') := mem_filter.2 ⟨mem_univ _, h'⟩
    rw [← add_sum_erase _ _ hv, ← add_sum_erase _ (fun u => #(η u).1 - 1) hv,
      sum_congr rfl fun u hu => by rw [del_of_ne (ne_of_mem_erase hu)]]
    have := card_del_self h hw
    omega
  · have h₂ : ∑ u with u < v, (#(del η v w u).1 - 1) = ∑ u with u < v, (#(η u).1 - 1) :=
      sum_congr rfl fun u hu => by rw [del_of_ne (mem_filter.1 hu).2.ne]
    rw [h₂, coe_del_self h, filter_erase, add_right_comm, card_erase_add_one]
    exact mem_filter.2 ⟨hw, hw'⟩

/-- The two orders of deleting two elements have opposite signs. -/
theorem facetSign_mul_comm {p q : Σ _ : V, W} (hp : p ∈ facetIndex η)
    (hq : q ∈ facetIndex (del η p.1 p.2)) :
    facetSign η p.1 p.2 * facetSign (del η p.1 p.2) q.1 q.2 =
      -(facetSign η q.1 q.2 * facetSign (del η q.1 q.2) p.1 p.2) := by
  obtain ⟨hne, hq', -⟩ := mem_facetIndex_del_symm hp hq
  rw [mem_facetIndex] at hp hq'
  unfold facetSign
  rcases lt_trichotomy p.1 q.1 with h | h | h
  · rw [facetExponent_del_of_lt hq'.2 (Or.inl h), ← facetExponent_del_of_gt hp.2 hp.1 (Or.inl h)]
    ring
  · have h₂ : p.2 ≠ q.2 := fun h' => hne (Sigma.ext h (heq_of_eq h'))
    rcases h₂.lt_or_gt with h' | h'
    · rw [facetExponent_del_of_lt hq'.2 (Or.inr ⟨h, h'⟩),
        ← facetExponent_del_of_gt hp.2 hp.1 (Or.inr ⟨h, h'⟩)]
      ring
    · rw [facetExponent_del_of_lt hp.2 (Or.inr ⟨h.symm, h'⟩),
        ← facetExponent_del_of_gt hq'.2 hq'.1 (Or.inr ⟨h.symm, h'⟩)]
      ring
  · rw [facetExponent_del_of_lt hp.2 (Or.inl h), ← facetExponent_del_of_gt hq'.2 hq'.1 (Or.inl h)]
    ring

/-- The incidence number of `θ` in `η`: the sign of the pair `(v, w)` if `θ` is the facet given by
this pair, and `0` if `θ` is not a facet of `η`. -/
def incidence (θ η : V → NonemptyFinset W) : ℤ :=
  ∑ p ∈ facetIndex η, if del η p.1 p.2 = θ then facetSign η p.1 p.2 else 0

theorem incidence_del (h : 1 < #(η v).1) (hw : w ∈ (η v).1) :
    incidence (del η v w) η = facetSign η v w := by
  have hp : (⟨v, w⟩ : Σ _ : V, W) ∈ facetIndex η := mem_facetIndex.2 ⟨hw, h⟩
  unfold incidence
  rw [sum_eq_single_of_mem _ hp fun q hq hne => ite_eq_right fun h' => hne (del_injOn η hq hp h'),
    ite_eq_left rfl]

/-- The incidence number is not zero exactly for the facets. -/
theorem incidence_ne_zero_iff {θ : V → NonemptyFinset W} :
    incidence θ η ≠ 0 ↔ θ ≤ η ∧ dim θ + 1 = dim η := by
  constructor
  · intro h
    obtain ⟨p, hp, h'⟩ := exists_ne_zero_of_sum_ne_zero h
    have : del η p.1 p.2 = θ := by
      by_contra hne
      exact h' (ite_eq_right hne)
    rw [mem_facetIndex] at hp
    rw [← this]
    exact ⟨del_le _ _ _, dim_del hp.2 hp.1⟩
  · rintro ⟨h₁, h₂⟩
    obtain ⟨p, hp, rfl⟩ := exists_del_eq h₁ h₂
    rw [mem_facetIndex] at hp
    rw [incidence_del hp.2 hp.1]
    exact pow_ne_zero _ (by norm_num)

end Signs

/-! ### Chains -/

section Chains

variable (R : Type v) [Ring R]

/-- The chain of the cell `θ` with coefficient `1`, or `0` if `θ` is not a cell of `K` of dimension
`n`. -/
noncomputable def cellChain (K : ProductComplex V W) (n : ℕ) (θ : V → NonemptyFinset W) :
    K.Cell n →₀ R :=
  open scoped Classical in if h : θ ∈ K ∧ dim θ = n then Finsupp.single ⟨θ, h⟩ 1 else 0

variable {R} {K L : ProductComplex V W} {n : ℕ} {θ : V → NonemptyFinset W}

omit [LinearOrder V] [LinearOrder W] in
theorem cellChain_of_mem (h : θ ∈ K) (hd : dim θ = n) :
    cellChain R K n θ = Finsupp.single ⟨θ, h, hd⟩ 1 := dite_eq_left ⟨h, hd⟩

omit [LinearOrder V] [LinearOrder W] in
theorem cellChain_of_notMem (h : ¬ (θ ∈ K ∧ dim θ = n)) : cellChain R K n θ = 0 := dite_eq_right h

omit [LinearOrder V] [LinearOrder W] in
@[simp] theorem cellChain_coe (η : K.Cell n) : cellChain R K n η.1 = Finsupp.single η 1 :=
  cellChain_of_mem η.2.1 η.2.2

omit [LinearOrder V] [LinearOrder W] in
/-- Two linear maps on chains agree if they agree on the cells. -/
theorem cellChains_ext {M : Type*} [AddCommGroup M] [Module R M]
    {f g : (K.Cell n →₀ R) →ₗ[R] M}
    (h : ∀ η : K.Cell n, f (Finsupp.single η 1) = g (Finsupp.single η 1)) : f = g :=
  Finsupp.lhom_ext' fun η => LinearMap.ext_ring (h η)

variable (R K n)

/-- The cellular boundary for the standard orientations: `∂ η = ∑ ± del η v w`, the sum over the
elements `w` of the factors `η v` with at least two elements. -/
noncomputable def cellBoundary : (K.Cell (n + 1) →₀ R) →ₗ[R] (K.Cell n →₀ R) :=
  Finsupp.linearCombination R fun η =>
    ∑ p ∈ facetIndex η.1, facetSign η.1 p.1 p.2 • cellChain R K n (del η.1 p.1 p.2)

variable {R K n}

theorem cellBoundary_single (η : K.Cell (n + 1)) :
    cellBoundary R K n (Finsupp.single η 1) =
      ∑ p ∈ facetIndex η.1, facetSign η.1 p.1 p.2 • cellChain R K n (del η.1 p.1 p.2) := by
  rw [cellBoundary, Finsupp.linearCombination_single, one_smul]

theorem cellBoundary_cellChain (hθ : θ ∈ K) (hd : dim θ = n + 1) :
    cellBoundary R K n (cellChain R K (n + 1) θ) =
      ∑ p ∈ facetIndex θ, facetSign θ p.1 p.2 • cellChain R K n (del θ p.1 p.2) := by
  rw [cellChain_of_mem hθ hd, cellBoundary_single]

/-- The coefficients of the boundary are the incidence numbers. -/
theorem cellBoundary_single_apply (η : K.Cell (n + 1)) (θ : K.Cell n) :
    cellBoundary R K n (Finsupp.single η 1) θ = (incidence θ.1 η.1 : R) := by
  classical
  rw [cellBoundary_single, Finsupp.finsetSum_apply, incidence, Int.cast_sum]
  refine sum_congr rfl fun p hp => ?_
  rw [mem_facetIndex] at hp
  have hd := dim_del hp.2 hp.1
  rw [cellChain_of_mem (K.lower (del_le _ _ _) η.2.1) (by have := η.2.2; omega), Finsupp.smul_apply,
    Finsupp.single_apply]
  by_cases h : del η.1 p.1 p.2 = θ.1
  · rw [ite_eq_left h, ite_eq_left (Subtype.ext h)]
    simp
  · rw [ite_eq_right h, ite_eq_right fun h' => h (congrArg Subtype.val h')]
    simp

/-- The boundary of a boundary is zero. -/
theorem cellBoundary_cellBoundary (x : K.Cell (n + 2) →₀ R) :
    cellBoundary R K n (cellBoundary R K (n + 1) x) = 0 := by
  suffices h : cellBoundary R K n ∘ₗ cellBoundary R K (n + 1) = 0 from LinearMap.congr_fun h x
  refine cellChains_ext fun η => ?_
  rw [LinearMap.comp_apply, cellBoundary_single, map_sum, LinearMap.zero_apply]
  have hdim : ∀ p ∈ facetIndex η.1, dim (del η.1 p.1 p.2) = n + 1 := fun p hp => by
    rw [mem_facetIndex] at hp
    have := dim_del hp.2 hp.1
    have := η.2.2
    omega
  rw [sum_congr rfl fun p hp => by
    rw [map_zsmul, cellBoundary_cellChain (K.lower (del_le _ _ _) η.2.1) (hdim p hp), smul_sum],
    sum_sigma']
  refine sum_involution (fun x _ => ⟨x.2, x.1⟩) ?_ ?_ ?_ ?_
  · rintro ⟨p, q⟩ h
    rw [mem_sigma] at h
    dsimp only at h ⊢
    rw [smul_smul, smul_smul, facetSign_mul_comm h.1 h.2, del_comm h.1 h.2, neg_smul,
      neg_add_cancel]
  · rintro ⟨p, q⟩ h - h'
    rw [mem_sigma] at h
    exact (mem_facetIndex_del_symm h.1 h.2).1 (congrArg Sigma.fst h').symm
  · rintro ⟨p, q⟩ h
    rw [mem_sigma] at h ⊢
    exact (mem_facetIndex_del_symm h.1 h.2).2
  · intro x _
    rfl

variable (R K)

/-- The cellular chain complex of a complex of products of simplices for the standard orientations:
in degree `n` it is free on the cells of dimension `n`. -/
noncomputable def cellChainComplex : ChainComplex (ModuleCat.{max u v} R) ℕ :=
  ChainComplex.of (fun n => ModuleCat.of R (K.Cell n →₀ R))
    (fun n => ModuleCat.ofHom (cellBoundary R K n)) fun n => by
      ext1
      exact LinearMap.ext fun x => cellBoundary_cellBoundary (R := R) (K := K) (n := n) x

@[simp] theorem cellChainComplex_X (n : ℕ) :
    (cellChainComplex R K).X n = ModuleCat.of R (K.Cell n →₀ R) := rfl

@[simp] theorem cellChainComplex_d (n : ℕ) :
    (cellChainComplex R K).d (n + 1) n = ModuleCat.ofHom (cellBoundary R K n) :=
  ChainComplex.of_d (fun n => ModuleCat.of R (K.Cell n →₀ R))
    (fun n => ModuleCat.ofHom (cellBoundary R K n)) n

variable {R K} in
theorem cellChainComplex_d_apply (x : K.Cell (n + 1) →₀ R) :
    (cellChainComplex R K).d (n + 1) n x = cellBoundary R K n x := by
  rw [cellChainComplex_d]
  rfl

/-- The sum of the coefficients of a chain of dimension `0`. -/
noncomputable def cellAugmentation : (K.Cell 0 →₀ R) →ₗ[R] R :=
  Finsupp.linearCombination R fun _ => 1

omit [LinearOrder V] [LinearOrder W] in
@[simp] theorem cellAugmentation_single (η : K.Cell 0) (a : R) :
    cellAugmentation R K (Finsupp.single η a) = a := by simp [cellAugmentation]

variable {R K}

omit [LinearOrder V] [LinearOrder W] in
/-- The augmentation of a cell of dimension `0` is `1`. -/
theorem cellAugmentation_cellChain (hθ : θ ∈ K) (hd : dim θ = 0) :
    cellAugmentation R K (cellChain R K 0 θ) = 1 := by
  rw [cellChain_of_mem hθ hd, cellAugmentation_single]

omit [LinearOrder W] in
/-- An edge has exactly one factor with two elements. -/
theorem exists_card_eq_two_of_dim_eq_one (hd : dim θ = 1) :
    ∃ v, #(θ v).1 = 2 ∧ ∀ u ≠ v, #(θ u).1 = 1 := by
  have hpos : ∀ u, 0 < #(θ u).1 := fun u => (θ u).2.card_pos
  obtain ⟨v, -, hv⟩ : ∃ v ∈ univ, #(θ v).1 - 1 ≠ 0 := by
    by_contra! h
    rw [dim, sum_eq_zero h] at hd
    omega
  have h := add_sum_erase univ (fun u => #(θ u).1 - 1) (mem_univ v)
  change _ = dim θ at h
  rw [hd] at h
  have h₀ : ∑ u ∈ univ.erase v, (#(θ u).1 - 1) = 0 := by omega
  refine ⟨v, by omega, fun u hu => ?_⟩
  have := sum_eq_zero_iff.1 h₀ u (mem_erase.2 ⟨hu, mem_univ u⟩)
  have := hpos u
  omega

/-- The coefficients of the boundary of an edge sum to zero. -/
theorem cellAugmentation_cellBoundary (x : K.Cell 1 →₀ R) :
    cellAugmentation R K (cellBoundary R K 0 x) = 0 := by
  suffices h : cellAugmentation R K ∘ₗ cellBoundary R K 0 = 0 from LinearMap.congr_fun h x
  refine cellChains_ext fun η => ?_
  rw [LinearMap.comp_apply, cellBoundary_single, map_sum, LinearMap.zero_apply]
  have h₁ : ∀ p ∈ facetIndex η.1,
      cellAugmentation R K (facetSign η.1 p.1 p.2 • cellChain R K 0 (del η.1 p.1 p.2)) =
        (facetSign η.1 p.1 p.2 : R) := by
    intro p hp
    rw [mem_facetIndex] at hp
    have := dim_del hp.2 hp.1
    have := η.2.2
    rw [map_zsmul, cellAugmentation_cellChain (K.lower (del_le _ _ _) η.2.1) (by omega),
      zsmul_one]
  rw [sum_congr rfl h₁]
  obtain ⟨v, hv, hu⟩ := exists_card_eq_two_of_dim_eq_one η.2.2
  obtain ⟨a, b, hab, he⟩ := card_eq_two.1 hv
  wlog hlt : a < b generalizing a b
  · exact this b a hab.symm (he.trans (pair_comm a b)) (hab.lt_or_gt.resolve_left hlt)
  have hidx : facetIndex η.1 = {⟨v, a⟩, ⟨v, b⟩} := by
    ext ⟨u, w⟩
    rw [mem_facetIndex, mem_insert, mem_singleton]
    dsimp only
    rcases eq_or_ne u v with rfl | h
    · rw [hv, he]
      simp
    · simp [hu u h, h]
  have hne : (⟨v, a⟩ : Σ _ : V, W) ≠ ⟨v, b⟩ := fun h => hab (by cases h; rfl)
  rw [hidx, sum_pair hne]
  have hz : ∑ u with u < v, (#(η.1 u).1 - 1) = 0 := sum_eq_zero fun u h' => by
    rw [hu u (mem_filter.1 h').2.ne, Nat.sub_self]
  have ha : facetExponent η.1 v a = 0 := by
    unfold facetExponent
    rw [hz, he, add_zero, card_eq_zero, filter_eq_empty_iff]
    intro x hx
    rcases mem_insert.1 hx with rfl | hx
    · exact lt_irrefl _
    · rw [mem_singleton.1 hx]
      exact hlt.not_gt
  have hb : facetExponent η.1 v b = 1 := by
    unfold facetExponent
    rw [hz, he, add_zero, card_eq_one]
    refine ⟨a, ?_⟩
    ext x
    rw [mem_filter, mem_insert, mem_singleton, mem_singleton]
    exact ⟨fun h => h.1.resolve_right h.2.ne, fun h => ⟨Or.inl h, h ▸ hlt⟩⟩
  simp [facetSign, ha, hb]

/-! ### Subcomplexes -/

variable (R)

/-- The inclusion of the chains of a subcomplex in degree `n`. -/
noncomputable def cellInclusionLin (h : K ≤ L) (n : ℕ) : (K.Cell n →₀ R) →ₗ[R] (L.Cell n →₀ R) :=
  Finsupp.lmapDomain R R fun η => ⟨η.1, h η.2.1, η.2.2⟩

variable {R}

omit [LinearOrder V] [LinearOrder W] in
theorem cellInclusionLin_single (h : K ≤ L) (η : K.Cell n) (a : R) :
    cellInclusionLin R h n (Finsupp.single η a) = Finsupp.single ⟨η.1, h η.2.1, η.2.2⟩ a := by
  simp [cellInclusionLin]

omit [LinearOrder V] [LinearOrder W] in
theorem cellInclusionLin_cellChain (h : K ≤ L) (hθ : θ ∈ K) :
    cellInclusionLin R h n (cellChain R K n θ) = cellChain R L n θ := by
  by_cases hd : dim θ = n
  · rw [cellChain_of_mem hθ hd, cellChain_of_mem (h hθ) hd, cellInclusionLin_single]
  · rw [cellChain_of_notMem fun h' => hd h'.2, cellChain_of_notMem fun h' => hd h'.2, map_zero]

omit [LinearOrder V] [LinearOrder W] in
theorem cellInclusionLin_injective (h : K ≤ L) (n : ℕ) :
    Function.Injective (cellInclusionLin R h n) :=
  Finsupp.mapDomain_injective fun _ _ h' => Subtype.ext (Subtype.mk.inj h')

omit [LinearOrder V] [LinearOrder W] in
theorem cellAugmentation_cellInclusionLin (h : K ≤ L) (x : K.Cell 0 →₀ R) :
    cellAugmentation R L (cellInclusionLin R h 0 x) = cellAugmentation R K x := by
  suffices h' : cellAugmentation R L ∘ₗ cellInclusionLin R h 0 = cellAugmentation R K from
    LinearMap.congr_fun h' x
  refine cellChains_ext fun η => ?_
  rw [LinearMap.comp_apply, cellInclusionLin_single, cellAugmentation_single,
    cellAugmentation_single]

theorem cellInclusionLin_cellBoundary (h : K ≤ L) (x : K.Cell (n + 1) →₀ R) :
    cellBoundary R L n (cellInclusionLin R h (n + 1) x) =
      cellInclusionLin R h n (cellBoundary R K n x) := by
  suffices h' : cellBoundary R L n ∘ₗ cellInclusionLin R h (n + 1) =
      cellInclusionLin R h n ∘ₗ cellBoundary R K n from LinearMap.congr_fun h' x
  refine cellChains_ext fun η => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, cellInclusionLin_single, cellBoundary_single,
    cellBoundary_single, map_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [map_zsmul, cellInclusionLin_cellChain h (K.lower (del_le _ _ _) η.2.1)]

variable (R)

/-- The inclusion of the chains of a subcomplex, a chain map. -/
noncomputable def cellInclusion (h : K ≤ L) : cellChainComplex R K ⟶ cellChainComplex R L where
  f n := ModuleCat.ofHom (cellInclusionLin R h n)
  comm' := by
    rintro _ n rfl
    rw [cellChainComplex_d, cellChainComplex_d]
    ext1
    exact LinearMap.ext fun x => cellInclusionLin_cellBoundary h x

@[simp] theorem cellInclusion_f (h : K ≤ L) (n : ℕ) :
    (cellInclusion R h).f n = ModuleCat.ofHom (cellInclusionLin R h n) := rfl

end Chains

end TopComb.ProductComplex
