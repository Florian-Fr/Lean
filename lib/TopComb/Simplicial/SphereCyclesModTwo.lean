module

public import TopComb.Simplicial.Homology.Bridge
public import TopComb.Manifold.OpenSubset
public import TopComb.Manifold.FundamentalClassModTwo
public import TopComb.Simplicial.SphereFaces
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Finite
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Relabel.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.Restriction
public import TopComb.Simplicial.Homology.BlockJoin

/-!
# Mod-2 top cycles of a triangulated sphere

Let `K` be an abstract simplicial complex on a finite linearly ordered vertex type whose
realization is homeomorphic to the sphere `Sᵈ`, `d ≥ 1` (a finite triangulation of `Sᵈ`, not
necessarily combinatorial). Chains are the set-indexed chains of `TopComb.SetChain` with
coefficients in `ℤ/2`. Then:

* `TopComb.SphereCycles.bd_topChain`: the sum `A` of all `d`-simplices of `K` is a cycle, that is,
  every `(d - 1)`-simplex lies in an even number of `d`-simplices;
* `TopComb.SphereCycles.eq_zero_or_eq_topChain`: every `d`-cycle is `0` or `A`.

The proof compares simplicial and singular homology (TauCeti's
`orderedSimplicialHomologyIsoSingularHomology`, in the form
`TopComb.SetChain.isZero_singularHomology_iff_hZero`), since `K` has no simplices of dimension
above `d`, its `d`-cycles are its `d`-th homology. `Hₙ(Sᵈ; ℤ/2) ≠ 0`
(`TopComb.not_isZero_singularHomology_zmod_two`) gives a nonzero `d`-cycle `z`. For each
`d`-simplex `τ`, the realization of `K` without `τ` is a retract of `|K|` minus the barycenter of
`τ` (radial projection from the barycenter, `TopComb.SphereCycles.retract`), which is homeomorphic
to an open proper subset of `Sᵈ` and so has `H_d = 0`
(`TopComb.isZero_singularHomology_opens_of_ne_univ`).
Hence `K` without `τ` has no nonzero `d`-cycle, every nonzero `d`-cycle contains `τ`, and `z = A`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits AlgebraicTopology Finset Function AbstractSimplicialComplex
  TopComb.Examples

namespace TopComb.SphereCycles

instance (m : ℕ) : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) = m + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

instance (m : ℕ) : ConnectedSpace (Sphere (m + 1)) := by
  have h : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin (m + 2))) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin, Nat.one_lt_cast]
    omega
  have : PathConnectedSpace (Sphere (m + 1)) :=
    isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_sphere h 0 zero_le_one)
  infer_instance

section Retract

attribute [local instance] Classical.decEq

variable {α : Type*}

/-! ### Removing a maximal face -/

/-- `K` without a face `τ` that has at least two vertices and lies in no larger face. -/
def eraseFace (K : AbstractSimplicialComplex α) (τ : Finset α) (hτ : 2 ≤ #τ)
    (hmax : ∀ σ ∈ K, τ ⊆ σ → σ = τ) : AbstractSimplicialComplex α where
  faces := {σ | σ ∈ K ∧ σ ≠ τ}
  isRelLowerSet_faces := fun σ hσ => ⟨(K.isRelLowerSet_faces hσ.1).1, fun t hts ht =>
    ⟨(K.isRelLowerSet_faces hσ.1).2 hts ht, fun h => hσ.2 (hmax σ hσ.1 (h ▸ hts))⟩⟩
  singleton_mem v := ⟨K.singleton_mem v, fun h => by simp [← h] at hτ⟩

theorem mem_eraseFace {K : AbstractSimplicialComplex α} {τ : Finset α} {hτ : 2 ≤ #τ}
    {hmax : ∀ σ ∈ K, τ ⊆ σ → σ = τ} {σ : Finset α} :
    σ ∈ eraseFace K τ hτ hmax ↔ σ ∈ K ∧ σ ≠ τ := Iff.rfl

theorem eraseFace_le (K : AbstractSimplicialComplex α) (τ : Finset α) (hτ : 2 ≤ #τ)
    (hmax : ∀ σ ∈ K, τ ⊆ σ → σ = τ) : eraseFace K τ hτ hmax ≤ K :=
  fun _ hσ => hσ.1

/-! ### Points of a realization -/

variable [Fintype α]

/-- A function with nonnegative coordinates of sum `1`, supported in a face, is a point of the
realization. -/
theorem mem_space (K : AbstractSimplicialComplex α) {x : α →₀ ℝ} (hx : ∀ v, 0 ≤ x v)
    (hsum : ∑ v, x v = 1) {σ : Finset α} (hσ : σ ∈ K) (hsupp : x.support ⊆ σ) :
    x ∈ (standardGeometricComplex K).space := by
  rw [mem_realization_iff]
  refine ⟨σ, hσ, ?_⟩
  rw [Finset.coe_image]
  refine mem_standardSimplex_iff.mpr ⟨hx, ?_, hsupp⟩
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  exact hsum

theorem sum_coord (K : AbstractSimplicialComplex α) (x : K.Realization) : ∑ v, x.1 v = 1 := by
  have := Realization.sum_eq_one K x
  rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this

/-! ### Radial projection from the barycenter of a maximal face -/

variable (K : AbstractSimplicialComplex α) {τ : Finset α} (hτ : 2 ≤ #τ)
  (hτK : τ ∈ K) (hmax : ∀ σ ∈ K, τ ⊆ σ → σ = τ)

omit [Fintype α] in
include hτ in
theorem nonempty_of_two_le : τ.Nonempty := Finset.card_pos.1 (by omega)

/-- The minimum of the coordinates of `x` on `τ`. -/
def minOn {τ : Finset α} (hne : τ.Nonempty) (x : α → ℝ) : ℝ := τ.inf' hne x

/-- Radial projection from the barycenter of `τ`, in coordinates:
`x ↦ (x − μ 𝟙_τ) / (1 − #τ μ)` with `μ` the minimum of `x` on `τ`. -/
def projCoord {τ : Finset α} (hne : τ.Nonempty) (x : α → ℝ) : α → ℝ := fun v =>
  (x v - minOn hne x * (if v ∈ τ then 1 else 0)) / (1 - #τ * minOn hne x)

/-- The barycenter of `τ`. -/
def bary (τ : Finset α) : α →₀ ℝ :=
  Finsupp.equivFunOnFinite.symm fun v => if v ∈ τ then 1 / (#τ : ℝ) else 0

include hτK in
theorem bary_mem (hne : τ.Nonempty) : bary τ ∈ (standardGeometricComplex K).space := by
  refine mem_space K (fun v => ?_) ?_ hτK ?_
  · simp only [bary, Finsupp.coe_equivFunOnFinite_symm]
    split_ifs <;> positivity
  · simp only [bary, Finsupp.coe_equivFunOnFinite_symm]
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    have : (#τ : ℝ) ≠ 0 := by exact_mod_cast hne.card_pos.ne'
    field_simp
  · intro v hv
    by_contra h
    simp [bary, h] at hv

variable {K}

omit [Fintype α] in
theorem minOn_nonneg (hne : τ.Nonempty) (x : K.Realization) : 0 ≤ minOn hne (x.1 : α → ℝ) :=
  Finset.le_inf' hne _ fun v _ => Realization.nonneg K x v

omit [Fintype α] in
theorem card_mul_minOn_le (hne : τ.Nonempty) (x : K.Realization) :
    #τ * minOn hne (x.1 : α → ℝ) ≤ ∑ v ∈ τ, x.1 v := by
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_le_sum fun v hv => Finset.inf'_le _ hv

theorem sum_on_le (x : K.Realization) : ∑ v ∈ τ, x.1 v ≤ 1 := by
  rw [← sum_coord K x]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    fun v _ _ => Realization.nonneg K x v

/-- The denominator `1 − #τ μ` vanishes only at the barycenter. -/
theorem eq_bary_of_denom_eq_zero (hne : τ.Nonempty) (x : K.Realization)
    (h : 1 - #τ * minOn hne (x.1 : α → ℝ) = 0) : x.1 = bary τ := by
  set μ := minOn hne (x.1 : α → ℝ)
  have h1 : (#τ : ℝ) * μ = 1 := by linarith
  have hsτ : ∑ v ∈ τ, x.1 v = 1 :=
    le_antisymm (sum_on_le x) (h1 ▸ card_mul_minOn_le hne x)
  -- on `τ` every coordinate equals `μ`
  have hτeq : ∀ v ∈ τ, x.1 v = μ := by
    have hle : ∀ v ∈ τ, μ ≤ x.1 v := fun v hv => Finset.inf'_le _ hv
    have hsum0 : ∑ v ∈ τ, (x.1 v - μ) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hsτ, h1, sub_self]
    have := (Finset.sum_eq_zero_iff_of_nonneg fun v hv => sub_nonneg.2 (hle v hv)).1 hsum0
    exact fun v hv => by linarith [this v hv]
  -- off `τ` every coordinate vanishes
  have hoff : ∀ v ∉ τ, x.1 v = 0 := by
    have hsplit := sum_coord K x
    rw [← Finset.sum_add_sum_compl τ, hsτ, add_eq_left] at hsplit
    have := (Finset.sum_eq_zero_iff_of_nonneg fun v _ => Realization.nonneg K x v).1 hsplit
    exact fun v hv => this v (Finset.mem_compl.2 hv)
  have hμ : μ = 1 / #τ := by
    have : (#τ : ℝ) ≠ 0 := by exact_mod_cast hne.card_pos.ne'
    field_simp
    linarith
  ext v
  simp only [bary, Finsupp.coe_equivFunOnFinite_symm]
  split_ifs with hv
  · rw [hτeq v hv, hμ]
  · exact hoff v hv

omit [Fintype α] in
include hmax in
/-- If the support of `x` is not `τ`, the minimum of `x` on the maximal face `τ` is `0`. -/
theorem minOn_eq_zero (hne : τ.Nonempty) (x : K.Realization) (hx : x.1.support ≠ τ) :
    minOn hne (x.1 : α → ℝ) = 0 := by
  refine le_antisymm ?_ (minOn_nonneg hne x)
  have : ¬ τ ⊆ x.1.support := fun h => hx (hmax _ (support_mem K x) h)
  obtain ⟨v, hvτ, hv⟩ := Finset.not_subset.1 this
  have : x.1 v = 0 := Finsupp.notMem_support_iff.1 hv
  exact this ▸ Finset.inf'_le _ hvτ

variable (K) in
/-- The points of `|K|` other than the barycenter of `τ`. -/
abbrev Punctured (τ : Finset α) : Type _ := {x : K.Realization // x.1 ≠ bary τ}

theorem denom_pos (hne : τ.Nonempty) (x : Punctured K τ) :
    0 < 1 - #τ * minOn hne (x.1.1 : α → ℝ) := by
  have hle : (#τ : ℝ) * minOn hne (x.1.1 : α → ℝ) ≤ 1 :=
    (card_mul_minOn_le hne x.1).trans (sum_on_le x.1)
  rcases hle.lt_or_eq with h | h
  · linarith
  · exact absurd (eq_bary_of_denom_eq_zero hne x.1 (by linarith)) x.2

include hmax in
theorem projCoord_mem (hne : τ.Nonempty) (x : Punctured K τ) :
    Finsupp.equivFunOnFinite.symm (projCoord hne (x.1.1 : α → ℝ)) ∈
      (standardGeometricComplex (eraseFace K τ hτ hmax)).space := by
  set μ := minOn hne (x.1.1 : α → ℝ) with hμ
  have hd := denom_pos hne x
  rw [← hμ] at hd
  set y := Finsupp.equivFunOnFinite.symm (projCoord hne (x.1.1 : α → ℝ)) with hy
  have hyv : ∀ v, y v = (x.1.1 v - μ * (if v ∈ τ then 1 else 0)) / (1 - #τ * μ) :=
    fun v => by
    simp [hy, projCoord, hμ]
  have hnum : ∀ v, 0 ≤ x.1.1 v - μ * (if v ∈ τ then 1 else 0) := fun v => by
    split_ifs with hv
    · rw [mul_one, sub_nonneg]
      exact Finset.inf'_le (fun w => x.1.1 w) hv
    · rw [mul_zero, sub_zero]
      exact Realization.nonneg K x.1 v
  have hsupp : y.support ⊆ x.1.1.support := fun v hv => by
    rw [Finsupp.mem_support_iff] at hv ⊢
    intro h0
    apply hv
    rw [hyv, h0]
    split_ifs with hvτ
    · have : μ ≤ 0 := h0 ▸ Finset.inf'_le (fun w => x.1.1 w) hvτ
      have : μ = 0 := le_antisymm this (minOn_nonneg hne x.1)
      simp [this]
    · simp
  have hsum : ∑ v, y v = 1 := by
    simp only [hyv, ← Finset.sum_div]
    have hc : ∑ v, μ * (if v ∈ τ then (1 : ℝ) else 0) = #τ * μ := by
      rw [← Finset.mul_sum, Finset.sum_boole, mul_comm]
      simp
    rw [div_eq_one_iff_eq hd.ne', Finset.sum_sub_distrib, sum_coord K x.1, hc]
  refine mem_space _ (fun v => div_nonneg (hnum v) hd.le) hsum ?_ subset_rfl
  have hne' : y.support.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, Finsupp.support_eq_empty] at h
    simp [h] at hsum
  refine ⟨(K.isRelLowerSet_faces (support_mem K x.1)).2 hsupp hne', fun hyτ => ?_⟩
  obtain ⟨v, hvτ, hv⟩ := Finset.exists_mem_eq_inf' hne (fun w => x.1.1 w)
  have hy0 : y v = 0 := by
    have : μ = x.1.1 v := hv
    rw [hyv]
    simp [hvτ, this]
  exact (Finsupp.mem_support_iff.1 (hyτ ▸ hvτ)) hy0

/-- The radial projection from the barycenter of `τ`, a retraction of `|K|` minus the barycenter
onto `|K ∖ τ|`. -/
def retract (hne : τ.Nonempty) (x : Punctured K τ) : (eraseFace K τ hτ hmax).Realization :=
  ⟨_, projCoord_mem hτ hmax hne x⟩

theorem continuous_retract (hne : τ.Nonempty) : Continuous (retract hτ hmax hne) := by
  rw [((eraseFace K τ hτ hmax).isClosedEmbedding_realization_coe
    (Set.toFinite _)).continuous_iff]
  refine continuous_pi fun v => ?_
  have hc : Continuous fun x : Punctured K τ => (x.1.1 : α → ℝ) :=
    (continuous_realization_coe K).comp continuous_subtype_val
  have hμ : Continuous fun x : Punctured K τ => minOn hne (x.1.1 : α → ℝ) :=
    Continuous.finset_inf'_apply hne fun w _ => (continuous_apply w).comp hc
  change Continuous fun x : Punctured K τ => projCoord hne (x.1.1 : α → ℝ) v
  simp only [projCoord]
  exact (((continuous_apply v).comp hc).sub (hμ.mul continuous_const)).div
    (continuous_const.sub (continuous_const.mul hμ)) fun x => (denom_pos hne x).ne'

/-- The inclusion of `|K ∖ τ|` into `|K|` minus the barycenter of `τ`. -/
def incl (hne : τ.Nonempty) (y : (eraseFace K τ hτ hmax).Realization) : Punctured K τ :=
  ⟨realizationMap (eraseFace_le K τ hτ hmax) y, fun h => by
    have hs := support_mem _ y
    rw [mem_eraseFace] at hs
    apply hs.2
    rw [← realizationMap_val (eraseFace_le K τ hτ hmax) y, h]
    ext v
    simp only [bary, Finsupp.mem_support_iff, Finsupp.coe_equivFunOnFinite_symm]
    split_ifs with hv
    · simp only [hv, iff_true]
      have : (#τ : ℝ) ≠ 0 := by exact_mod_cast hne.card_pos.ne'
      simpa using this
    · simp [hv]⟩

theorem continuous_incl (hne : τ.Nonempty) : Continuous (incl hτ hmax hne) :=
  (continuous_realizationMap _).subtype_mk _

theorem retract_incl (hne : τ.Nonempty) (y : (eraseFace K τ hτ hmax).Realization) :
    retract hτ hmax hne (incl hτ hmax hne y) = y := by
  have hs := support_mem _ y
  rw [mem_eraseFace] at hs
  have hval : (incl hτ hmax hne y).1.1 = y.1 := realizationMap_val _ y
  have hμ : minOn hne ((incl hτ hmax hne y).1.1 : α → ℝ) = 0 :=
    minOn_eq_zero hmax hne _ (hval ▸ hs.2)
  have hμ' : minOn hne (y.1 : α → ℝ) = 0 := hval ▸ hμ
  apply Subtype.ext
  ext v
  change projCoord hne _ v = _
  simp [projCoord, hμ', hval]

end Retract

/-! ### Homology -/

section Homology

attribute [local instance] Classical.decEq

variable {α : Type} [Fintype α]

/-- The singular homology functor with coefficients `ℤ/2` in degree `k`. -/
abbrev H2 (k : ℕ) : TopCat.{0} ⥤ ModuleCat.{0} (ZMod 2) :=
  (singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) k).obj zmodTwo


variable {m : ℕ} {K : AbstractSimplicialComplex α} (h : K.Realization ≃ₜ Sphere (m + 1))

omit [Fintype α] in
include h in
theorem card_le {σ : Finset α} (hσ : σ ∈ K) : #σ ≤ m + 2 :=
  card_le_of_injective_sphere h.continuous h.injective hσ

omit [Fintype α] in
include h in
/-- `H_{m+1}(|K|; ℤ/2) ≠ 0`. -/
theorem not_isZero : ¬ IsZero ((H2 (m + 1)).obj (TopCat.of K.Realization)) := by
  intro hz
  apply not_isZero_singularHomology_zmod_two (M := Sphere (m + 1))
    (EuclideanSpace ℝ (Fin (m + 1))) finrank_euclideanSpace_fin
  exact hz.of_iso ((H2 (m + 1)).mapIso (TopCat.isoOfHomeo h)).symm

include h in
/-- `|K ∖ τ|` has no homology in degree `m + 1`, for a face `τ` with `m + 2` vertices. -/
theorem isZero_eraseFace {τ : Finset α} (hτ : 2 ≤ #τ) (hτK : τ ∈ K)
    (hmax : ∀ σ ∈ K, τ ⊆ σ → σ = τ) :
    IsZero ((H2 (m + 1)).obj (TopCat.of (eraseFace K τ hτ hmax).Realization)) := by
  have hne := nonempty_of_two_le hτ
  let b : K.Realization := ⟨bary τ, bary_mem K hτK hne⟩
  let U : TopologicalSpace.Opens (Sphere (m + 1)) := ⟨{p | p ≠ h b}, isOpen_ne⟩
  have hU : (U : Set (Sphere (m + 1))) ≠ Set.univ := fun hU => by
    have : h b ∈ (U : Set (Sphere (m + 1))) := hU ▸ Set.mem_univ _
    exact this rfl
  have hz := isZero_singularHomology_opens_of_ne_univ zmodTwo
    (M := Sphere (m + 1)) (E := EuclideanSpace ℝ (Fin (m + 1))) finrank_euclideanSpace_fin U hU
    (k := m + 1) le_rfl
  -- `|K ∖ τ| → U → |K ∖ τ|` is the identity
  let i : C(TopCat.of (eraseFace K τ hτ hmax).Realization, TopCat.of U) :=
    ⟨fun y => ⟨h (incl hτ hmax hne y).1, fun hb => (incl hτ hmax hne y).2 (by
      have := congrArg Subtype.val (h.injective hb)
      exact this)⟩,
      ((h.continuous.comp (continuous_subtype_val.comp (continuous_incl hτ hmax hne))).subtype_mk
        _)⟩
  let r : C(TopCat.of U, TopCat.of (eraseFace K τ hτ hmax).Realization) :=
    ⟨fun p => retract hτ hmax hne ⟨h.symm p.1, fun hb => p.2 (by
      have : h.symm p.1 = b := Subtype.ext hb
      rw [← this, h.apply_symm_apply])⟩,
      (continuous_retract hτ hmax hne).comp
        ((h.symm.continuous.comp continuous_subtype_val).subtype_mk _)⟩
  have hri : TopCat.ofHom i ≫ TopCat.ofHom r = 𝟙 _ := TopCat.ext fun y => by
    change retract hτ hmax hne ⟨h.symm (h (incl hτ hmax hne y).1), _⟩ = y
    simp only [Homeomorph.symm_apply_apply]
    exact retract_incl hτ hmax hne y
  rw [IsZero.iff_id_eq_zero, ← (H2 (m + 1)).map_id, ← hri, Functor.map_comp,
    hz.eq_zero_of_src ((H2 (m + 1)).map (TopCat.ofHom r)), comp_zero]

end Homology

/-! ### Top cycles -/

section TopChain

variable {α : Type*} [Fintype α]

open Classical in
/-- The `ℤ/2`-chain of all faces of `K` with `n` vertices. -/
def topChain (K : AbstractSimplicialComplex α) (n : ℕ) : Finset α →₀ ZMod 2 :=
  Finsupp.equivFunOnFinite.symm fun σ => if σ ∈ K ∧ #σ = n then 1 else 0

open Classical in
theorem topChain_apply (K : AbstractSimplicialComplex α) (n : ℕ) (σ : Finset α) :
    topChain K n σ = if σ ∈ K ∧ #σ = n then 1 else 0 := rfl

end TopChain

section Cycles

open SetChain

variable {α : Type} [LinearOrder α] [Fintype α] {m : ℕ} {K : AbstractSimplicialComplex α}
  (h : K.Realization ≃ₜ Sphere (m + 1))

include h in
/-- A `(m + 1)`-cycle of `K` with no coefficient at a face `τ` with `m + 2` vertices is `0`. -/
theorem eq_zero_of_apply_eq_zero {z : Finset α →₀ ZMod 2}
    (hz : supp (ZMod 2) (cxFaces K) (m + 2) z) (hbd : bd (ZMod 2) z = 0) {τ : Finset α}
    (hτK : τ ∈ K) (hτ : #τ = m + 2) (hzτ : z τ = 0) :
    z = 0 := by
  have hmax : ∀ σ ∈ K, τ ⊆ σ → σ = τ := fun σ hσ hτσ =>
    (Finset.eq_of_subset_of_card_le hτσ (hτ ▸ card_le h hσ)).symm
  have h2 : 2 ≤ #τ := by omega
  have hH := (isZero_singularHomology_iff_hZero (R := ZMod 2) (K := eraseFace K τ h2 hmax) m).1
    (isZero_eraseFace h h2 hτK hmax)
  have hz' : supp (ZMod 2) (cxFaces (eraseFace K τ h2 hmax)) (m + 2) z := by
    rw [supp_iff] at hz ⊢
    intro s hs
    obtain ⟨hsK, hsc⟩ := hz s hs
    refine ⟨?_, hsc⟩
    rcases hsK with hs0 | hsK
    · exact Or.inl hs0
    · exact Or.inr ⟨hsK, fun hsτ => hs (hsτ ▸ hzτ)⟩
  obtain ⟨y, hy, rfl⟩ := hH z hz' hbd
  have : y = 0 := by
    ext s
    by_contra hys
    obtain ⟨hsK, hsc⟩ := ((supp_iff _).1 hy) s hys
    rcases hsK with hs0 | hsK
    · simp [hs0] at hsc
    · have := card_le h hsK.1
      omega
  rw [this, map_zero]

include h in
/-- Every nonzero `(m + 1)`-cycle of a triangulated `S^{m+1}` is the sum of all its
`(m + 1)`-simplices. -/
theorem eq_topChain_of_ne_zero {z : Finset α →₀ ZMod 2}
    (hz : supp (ZMod 2) (cxFaces K) (m + 2) z)
    (hbd : bd (ZMod 2) z = 0) (hz0 : z ≠ 0) : z = topChain K (m + 2) := by
  classical
  ext σ
  rw [topChain_apply]
  split_ifs with hσ
  · by_contra hzσ
    have : z σ = 0 := by
      generalize z σ = a at hzσ
      revert a
      decide
    exact hz0 (eq_zero_of_apply_eq_zero h hz hbd hσ.1 hσ.2 this)
  · by_contra hzσ
    obtain ⟨hsK, hsc⟩ := ((supp_iff _).1 hz) σ hzσ
    rcases hsK with hs0 | hsK
    · simp [hs0] at hsc
    · exact hσ ⟨hsK, hsc⟩

include h in
/-- `bd_topChain` for a vertex type in `Type`, the universe of the homology comparison. -/
theorem bd_topChain₀ : bd (ZMod 2) (topChain K (m + 2)) = 0 := by
  have hH := mt (isZero_singularHomology_iff_hZero (R := ZMod 2) (K := K) m).2 (not_isZero h)
  simp only [HZero, not_forall] at hH
  obtain ⟨z, hz, hbd, hnot⟩ := hH
  have hz0 : z ≠ 0 := by
    rintro rfl
    exact hnot ⟨0, by simp [supp], by simp⟩
  rw [← eq_topChain_of_ne_zero h hz hbd hz0]
  exact hbd

include h in
/-- `eq_zero_or_eq_topChain` for a vertex type in `Type`, the universe of the homology
comparison. -/
theorem eq_zero_or_eq_topChain₀ {z : Finset α →₀ ZMod 2}
    (hz : supp (ZMod 2) (cxFaces K) (m + 2) z) (hbd : bd (ZMod 2) z = 0) :
    z = 0 ∨ z = topChain K (m + 2) := by
  by_cases hz0 : z = 0
  · exact Or.inl hz0
  · exact Or.inr (eq_topChain_of_ne_zero h hz hbd hz0)

end Cycles

/-! ### Triangulated spheres inside a larger complex -/

section Pre

open SetChain

variable {α : Type*} [LinearOrder α] [Fintype α] {m : ℕ}

open Classical in
/-- The `ℤ/2`-chain of all faces of a precomplex `S` with `n` vertices. -/
def faceChain (S : PreAbstractSimplicialComplex α) (n : ℕ) : Finset α →₀ ZMod 2 :=
  Finsupp.equivFunOnFinite.symm fun σ => if σ ∈ S ∧ #σ = n then 1 else 0

omit [LinearOrder α] in
open Classical in
theorem faceChain_apply (S : PreAbstractSimplicialComplex α) (n : ℕ) (σ : Finset α) :
    faceChain S n σ = if σ ∈ S ∧ #σ = n then 1 else 0 := rfl

/-- The vertices of a precomplex. -/
def vertSet (S : PreAbstractSimplicialComplex α) : Set α := {v | {v} ∈ S}

omit [LinearOrder α] [Fintype α] in
theorem subset_vertSet {S : PreAbstractSimplicialComplex α} {σ : Finset α} (hσ : σ ∈ S) :
    (σ : Set α) ⊆ vertSet S := fun v hv =>
  (S.isRelLowerSet_faces hσ).2 (Finset.singleton_subset_iff.2 hv) (Finset.singleton_nonempty v)

noncomputable instance (S : PreAbstractSimplicialComplex α) : Fintype (vertSet S) :=
  Fintype.ofFinite _

/-- The number of vertices of `S`. -/
abbrev nVerts (S : PreAbstractSimplicialComplex α) : ℕ := Fintype.card (vertSet S)

/-- The vertices of `S`, numbered in increasing order: `Fin (nVerts S) ↪o α`. The relabelling
to `Fin N` puts the comparison with singular homology (in universe `0`) within reach of vertex
types in any universe. -/
def vertEmb (S : PreAbstractSimplicialComplex α) : Fin (nVerts S) ↪o α :=
  (Fintype.orderIsoFinOfCardEq (vertSet S) rfl).toOrderEmbedding.trans (OrderEmbedding.subtype _)

theorem vertEmb_mem (S : PreAbstractSimplicialComplex α) (i : Fin (nVerts S)) :
    vertEmb S i ∈ vertSet S :=
  ((Fintype.orderIsoFinOfCardEq (vertSet S) rfl) i).2

theorem exists_vertEmb_eq {S : PreAbstractSimplicialComplex α} {v : α} (hv : v ∈ vertSet S) :
    ∃ i, vertEmb S i = v :=
  ⟨(Fintype.orderIsoFinOfCardEq (vertSet S) rfl).symm ⟨v, hv⟩, by simp [vertEmb]⟩

/-- A precomplex as an abstract simplicial complex on its vertices `Fin (nVerts S)`. -/
def onVerts (S : PreAbstractSimplicialComplex α) : AbstractSimplicialComplex (Fin (nVerts S)) where
  faces := {s | s.map (vertEmb S).toEmbedding ∈ S}
  isRelLowerSet_faces := fun s hs => ⟨Finset.map_nonempty.1 (S.isRelLowerSet_faces hs).1,
    fun t hts ht => (S.isRelLowerSet_faces hs).2 (Finset.map_subset_map.2 hts)
      (Finset.map_nonempty.2 ht)⟩
  singleton_mem i := by
    change ({i} : Finset _).map (vertEmb S).toEmbedding ∈ S
    rw [Finset.map_singleton]
    exact vertEmb_mem S i

theorem mem_onVerts {S : PreAbstractSimplicialComplex α} {s : Finset (Fin (nVerts S))} :
    s ∈ onVerts S ↔ s.map (vertEmb S).toEmbedding ∈ S := Iff.rfl

theorem exists_map_eq {S : PreAbstractSimplicialComplex α} {u : Finset α} (hu : u ∈ S) :
    ∃ s : Finset (Fin (nVerts S)), s.map (vertEmb S).toEmbedding = u := by
  classical
  refine ⟨u.preimage (vertEmb S) (vertEmb S).injective.injOn, ?_⟩
  ext v
  simp only [Finset.mem_map, Finset.mem_preimage, RelEmbedding.coe_toEmbedding]
  refine ⟨fun ⟨i, hi, hiv⟩ => hiv ▸ hi, fun hv => ?_⟩
  obtain ⟨i, rfl⟩ := exists_vertEmb_eq (subset_vertSet hu hv)
  exact ⟨i, hv, rfl⟩

theorem map_onVerts (S : PreAbstractSimplicialComplex α) :
    (onVerts S).toPreAbstractSimplicialComplex.map (vertEmb S).toEmbedding = S := by
  classical
  refine SetLike.ext fun u => ?_
  rw [PreAbstractSimplicialComplex.mem_map_iff]
  constructor
  · rintro ⟨s, hs, rfl⟩
    rw [← Finset.map_eq_image]
    exact hs
  · intro hu
    obtain ⟨s, rfl⟩ := exists_map_eq hu
    exact ⟨s, hu, Finset.map_eq_image _ _ |>.symm⟩

theorem cmap_topChain (S : PreAbstractSimplicialComplex α) (n : ℕ) :
    cmap (ZMod 2) (vertEmb S) (topChain (onVerts S) n) = faceChain S n := by
  classical
  ext u
  rw [faceChain_apply]
  by_cases hu : u ∈ S
  · obtain ⟨s, rfl⟩ := exists_map_eq hu
    rw [cmap_apply_map, topChain_apply, mem_onVerts, Finset.card_map]
  · simp only [hu, false_and, ↓reduceIte]
    by_contra hne
    obtain ⟨s, hs, rfl⟩ := exists_of_cmap_ne_zero hne
    rw [topChain_apply] at hs
    split_ifs at hs with h
    · exact hu (mem_onVerts.1 h.1)
    · exact hs rfl

variable {A : AbstractSimplicialComplex α} {S : PreAbstractSimplicialComplex α}
  (hS : S ≤ A.toPreAbstractSimplicialComplex)
  (h : {x : A.Realization // x.1.support ∈ S} ≃ₜ Sphere (m + 1))

/-- The realization of `onVerts S` is the polyhedron of `S`. -/
def onVertsHomeomorph : (onVerts S).Realization ≃ₜ {x : A.Realization // x.1.support ∈ S} :=
  (onVerts S).toPreAbstractSimplicialComplex.realizationRelabelingHomeomorph
    (vertEmb S).toEmbedding (map_onVerts S) rfl hS

include hS h in
/-- **The sum of the top simplices of a triangulated sphere is a cycle**, for a triangulation that
is a subcomplex `S` of a larger complex. -/
theorem bd_faceChain : bd (ZMod 2) (faceChain S (m + 2)) = 0 := by
  rw [← cmap_topChain, bd_cmap, bd_topChain₀ ((onVertsHomeomorph hS).trans h), map_zero]

include hS h in
/-- **Every top cycle of a triangulated sphere is `0` or the sum of all top simplices**, for a
triangulation that is a subcomplex `S` of a larger complex. -/
theorem eq_zero_or_eq_faceChain {z : Finset α →₀ ZMod 2}
    (hz : supp (ZMod 2) (S : Set (Finset α)) (m + 2) z) (hbd : bd (ZMod 2) z = 0) :
    z = 0 ∨ z = faceChain S (m + 2) := by
  classical
  let e := (vertEmb S).toEmbedding
  have hinj : Function.Injective (Finset.map e) := Finset.map_injective e
  have hrange : ↑z.support ⊆ Set.range (Finset.map e) := fun u hu => by
    obtain ⟨hu, -⟩ := (supp_iff _).1 hz u (Finsupp.mem_support_iff.1 hu)
    exact exists_map_eq hu
  set z' := Finsupp.comapDomain (Finset.map e) z hinj.injOn
  have hzz : cmap (ZMod 2) (vertEmb S) z' = z := Finsupp.mapDomain_comapDomain _ hinj z hrange
  have hz' : supp (ZMod 2) (cxFaces (onVerts S)) (m + 2) z' := by
    rw [supp_iff]
    intro s hs
    obtain ⟨hsS, hsc⟩ := (supp_iff _).1 hz _ hs
    exact ⟨Or.inr (mem_onVerts.2 hsS), by simpa [e] using hsc⟩
  have hbd' : bd (ZMod 2) z' = 0 := by
    apply Finsupp.mapDomain_injective hinj
    change cmap (ZMod 2) (vertEmb S) (bd (ZMod 2) z') = cmap (ZMod 2) (vertEmb S) 0
    rw [← bd_cmap, hzz, hbd, map_zero]
  rcases eq_zero_or_eq_topChain₀ ((onVertsHomeomorph hS).trans h) hz' hbd' with h0 | h1
  · left
    rw [← hzz, h0, map_zero]
  · right
    rw [← hzz, h1, cmap_topChain]

end Pre

/-! ### Triangulated spheres, any universe -/

section General

open SetChain

variable {α : Type*} [LinearOrder α] [Fintype α] {m : ℕ} {K : AbstractSimplicialComplex α}
  (h : K.Realization ≃ₜ Sphere (m + 1))

variable (K) in
/-- The polyhedron of the faces of `K`, as a subspace of `|K|`, is `|K|`. -/
def supportSelfHomeomorph :
    {x : K.Realization // x.1.support ∈ K.toPreAbstractSimplicialComplex} ≃ₜ K.Realization :=
  (Homeomorph.setCongr (s := {x : K.Realization | x.1.support ∈
    K.toPreAbstractSimplicialComplex}) (t := Set.univ)
    (Set.eq_univ_of_forall (support_mem K))).trans (Homeomorph.Set.univ _)

omit [LinearOrder α] in
theorem topChain_eq_faceChain (n : ℕ) :
    topChain K n = faceChain K.toPreAbstractSimplicialComplex n := rfl

include h in
/-- **The sum of the top simplices of a triangulated sphere is a cycle**: every face with `m + 1`
vertices lies in an even number of faces with `m + 2` vertices. -/
theorem bd_topChain : bd (ZMod 2) (topChain K (m + 2)) = 0 := by
  rw [topChain_eq_faceChain]
  exact bd_faceChain le_rfl ((supportSelfHomeomorph K).trans h)

include h in
/-- **Every top cycle of a triangulated sphere is `0` or the sum of all top simplices.** -/
theorem eq_zero_or_eq_topChain {z : Finset α →₀ ZMod 2}
    (hz : supp (ZMod 2) (K.toPreAbstractSimplicialComplex : Set (Finset α)) (m + 2) z)
    (hbd : bd (ZMod 2) z = 0) : z = 0 ∨ z = topChain K (m + 2) := by
  rw [topChain_eq_faceChain]
  exact eq_zero_or_eq_faceChain le_rfl ((supportSelfHomeomorph K).trans h) hz hbd

end General

end TopComb.SphereCycles
