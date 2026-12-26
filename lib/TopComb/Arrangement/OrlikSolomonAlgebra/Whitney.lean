module

public import TopComb.Arrangement.HyperplaneMatroid
public import TopComb.Arrangement.OrlikSolomonAlgebra.BrokenCircuits
public import TopComb.Arrangement.Poincare.HyperplaneLattice
public import TopComb.Arrangement.Zaslavsky.Graphic
public import TopComb.CohenMacaulay.Matroid

/-!
# Whitney's theorem on broken circuits

Let `M` be a finite matroid on a linearly ordered set, with the rank function `r`.

* `TopComb.nbcSets M`: the finite set of the nbc sets of `M`.
* `TopComb.sum_powerset_rank_eq_sum_nbcSets`: **Whitney's theorem.** For every function `f` on the
  natural numbers with values in an abelian group,
  `∑ (-1) ^ |T| f (r T)`, over all sets `T` of elements, is `∑ (-1) ^ |S| f |S|`, over the nbc
  sets `S`.
* `TopComb.matroidCharPoly M`: the characteristic polynomial of `M`, and
  `TopComb.matroidCharPoly_eq_sum_nbcSets`: up to signs, its coefficients are the numbers of the
  nbc sets with a given number of elements.
* `TopComb.AffineArrangement.coeff_charPoly_eq_card_nbcSets`: the same for the characteristic
  polynomial of a central arrangement of hyperplanes, with the matroid of the linear forms.
* `TopComb.AffineArrangement.card_coloring_eq_sum_nbcSets`: the number of proper colorings of a
  graph with `q` colors is `∑ (-1) ^ |S| q ^ (n - |S|)`, over the nbc sets of the cycle matroid of
  the graph.

## References

* H. Whitney, *A logical expansion in mathematics*, Bull. Amer. Math. Soc. 38 (1932), 572–579.
* A. Björner, *The homology and shellability of matroids and geometric lattices*, in: Matroid
  applications, Cambridge University Press, 1992, Section 7.4.
-/

@[expose] public section

open Set Matroid Module

namespace TopComb

section Matroid

variable {α : Type*} [LinearOrder α] (M : Matroid α) [M.Finite]

open Classical in
/-- The finite set of the nbc sets of a finite matroid. -/
noncomputable def nbcSets : Finset (Finset α) :=
  M.ground_finite.toFinset.powerset.filter fun S : Finset α => IsNBC M S

variable {M}

@[simp] theorem mem_nbcSets {S : Finset α} : S ∈ nbcSets M ↔ IsNBC M (S : Set α) := by
  classical
  rw [nbcSets, Finset.mem_filter, Finset.mem_powerset, ← Finset.coe_subset, Finite.coe_toFinset]
  exact and_iff_right_of_imp fun h => h.subset_ground

theorem toNat_eRk_insert_of_isLoop {β : Type*} {M : Matroid β} {e : β} (he : M.IsLoop e)
    (T : Set β) : (M.eRk (insert e T)).toNat = (M.eRk T).toNat := by
  rw [← M.eRk_closure_eq (insert e T), closure_insert_eq_of_mem_closure
    (M.closure_subset_closure (empty_subset T) he), M.eRk_closure_eq]

theorem eRk_delete_of_notMem {β : Type*} (M : Matroid β) {e : β} {T : Set β} (he : e ∉ T) :
    (M ＼ {e}).eRk T = M.eRk T := by
  obtain ⟨I, hI⟩ := (M ＼ {e}).exists_isBasis' T
  rw [← hI.encard_eq_eRk]
  rw [delete_isBasis'_iff, sdiff_singleton_eq_self he] at hI
  exact hI.encard_eq_eRk

theorem eRk_contract_add_one {β : Type*} {M : Matroid β} {e : β} (he : M.IsNonloop e)
    {T : Set β} (hT : e ∉ T) : (M ／ {e}).eRk T + 1 = M.eRk (insert e T) := by
  have hi : M.Indep {e} := he.indep
  obtain ⟨I, hI, heI⟩ := hi.subset_isBasis'_of_subset (X := insert e T)
    (singleton_subset_iff.2 (mem_insert e T))
  have h1 := hI.contract_isBasis'_sdiff_sdiff_of_subset heI
  rw [insert_sdiff_self_of_notMem hT] at h1
  rw [← h1.encard_eq_eRk, encard_sdiff_singleton_add_one (heI rfl), hI.encard_eq_eRk]

variable (M) in
/-- **Whitney's theorem on broken circuits**, in a general form: for every function `f` on the
natural numbers, the sum of `(-1) ^ |T| f (r T)` over all sets `T` of elements is the sum of
`(-1) ^ |S| f |S|` over the sets `S` that contain no broken circuit. -/
theorem sum_powerset_rank_eq_sum_nbcSets {A : Type*} [AddCommGroup A] (f : ℕ → A) :
    ∑ T ∈ M.ground_finite.toFinset.powerset, (-1 : ℤ) ^ T.card • f (M.eRk T).toNat =
      ∑ S ∈ nbcSets M, (-1 : ℤ) ^ S.card • f S.card := by
  classical
  obtain ⟨n, hn⟩ : ∃ n, M.ground_finite.toFinset.card = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing M f with
  | _ n ih =>
  by_cases hl : M.Loopless
  swap
  · have h0 : nbcSets M = ∅ := Finset.eq_empty_of_forall_notMem fun S hS =>
      hl (mem_nbcSets.1 hS).loopless
    rw [loopless_iff_forall_not_isLoop] at hl
    push Not at hl
    obtain ⟨e, heE, he⟩ := hl
    rw [h0, Finset.sum_empty, ← Finset.insert_erase (M.ground_finite.mem_toFinset.2 heE),
      Finset.sum_powerset_insert (Finset.notMem_erase _ _), ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun T hT => ?_
    have heT : e ∉ T := fun h => Finset.notMem_erase _ _ (Finset.mem_powerset.1 hT h)
    rw [Finset.coe_insert, toNat_eRk_insert_of_isLoop he, Finset.card_insert_of_notMem heT,
      pow_succ, mul_neg_one, neg_smul, add_neg_cancel]
  rcases M.E.eq_empty_or_nonempty with hE | hE
  · have h1 : M.ground_finite.toFinset = ∅ := by simpa using hE
    have h2 : nbcSets M = {∅} := by
      ext S
      rw [mem_nbcSets, Finset.mem_singleton]
      refine ⟨fun h => ?_, ?_⟩
      · have := h.subset_ground
        rwa [hE, subset_empty_iff, Finset.coe_eq_empty] at this
      · rintro rfl
        rw [Finset.coe_empty]
        exact isNBC_empty_iff.2 hl
    rw [h1, h2, Finset.powerset_empty, Finset.sum_singleton, Finset.sum_singleton,
      Finset.coe_empty, eRk_empty]
    rfl
  obtain ⟨e, he⟩ := M.ground_finite.exists_maximal hE
  have he' : e ∈ upperBounds M.E := fun y hy => (le_total y e).elim id fun h' => he.2 hy h'
  have hnl : M.IsNonloop e := M.isNonloop_of_loopless he.1
  have heE : e ∈ M.ground_finite.toFinset := M.ground_finite.mem_toFinset.2 he.1
  have hD : (M ＼ {e}).ground_finite.toFinset = M.ground_finite.toFinset.erase e := by
    ext x
    simp [and_comm]
  have hC : (M ／ {e}).ground_finite.toFinset = M.ground_finite.toFinset.erase e := by
    ext x
    simp [and_comm]
  have hlt : (M.ground_finite.toFinset.erase e).card < n := hn ▸ Finset.card_erase_lt_of_mem heE
  have ih1 := ih _ hlt (M ＼ {e}) f (by rw [hD])
  have ih2 := ih _ hlt (M ／ {e}) (fun k => f (k + 1)) (by rw [hC])
  have hnbc : nbcSets M = nbcSets (M ＼ {e}) ∪ (nbcSets (M ／ {e})).image (insert e) := by
    ext S
    simp only [Finset.mem_union, Finset.mem_image, mem_nbcSets, isNBC_delete_iff he' hnl,
      isNBC_contract_iff he' hnl, Finset.mem_coe]
    constructor
    · intro h
      by_cases heS : e ∈ S
      · refine .inr ⟨S.erase e, ⟨?_, Finset.notMem_erase _ _⟩, Finset.insert_erase heS⟩
        rwa [← Finset.coe_insert, Finset.insert_erase heS]
      · exact .inl ⟨h, heS⟩
    · rintro (h | ⟨T, h, rfl⟩)
      · exact h.1
      · rw [Finset.coe_insert]
        exact h.1
  have hdisj : Disjoint (nbcSets (M ＼ {e})) ((nbcSets (M ／ {e})).image (insert e)) := by
    refine Finset.disjoint_left.2 fun S hS hS' => ?_
    obtain ⟨T, -, rfl⟩ := Finset.mem_image.1 hS'
    exact ((isNBC_delete_iff he' hnl).1 (mem_nbcSets.1 hS)).2
      (Finset.mem_coe.2 (Finset.mem_insert_self e T))
  have hmem : ∀ T ∈ nbcSets (M ／ {e}), e ∉ T := fun T hT h =>
    ((isNBC_contract_iff he' hnl).1 (mem_nbcSets.1 hT)).2 (Finset.mem_coe.2 h)
  rw [hnbc, Finset.sum_union hdisj, ← ih1, Finset.sum_image fun S hS T hT h => by
      rw [← Finset.erase_insert (hmem S hS), h, Finset.erase_insert (hmem T hT)],
    ← Finset.insert_erase heE, Finset.sum_powerset_insert (Finset.notMem_erase _ _), hD]
  congr 1
  · refine Finset.sum_congr rfl fun T hT => ?_
    rw [eRk_delete_of_notMem M fun h =>
      Finset.notMem_erase _ _ (Finset.mem_powerset.1 hT (Finset.mem_coe.1 h))]
  · have h1 : ∀ S ∈ nbcSets (M ／ {e}), (-1 : ℤ) ^ (insert e S).card • f (insert e S).card =
        -((-1 : ℤ) ^ S.card • f (S.card + 1)) := fun S hS => by
      rw [Finset.card_insert_of_notMem (hmem S hS), pow_succ, mul_neg_one, neg_smul]
    rw [Finset.sum_congr rfl h1, Finset.sum_neg_distrib, ← ih2, hC, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun T hT => ?_
    have heT : e ∉ T := fun h => Finset.notMem_erase _ _ (Finset.mem_powerset.1 hT h)
    have h2 : (M ／ {e}).eRk T ≠ ⊤ := eRk_ne_top_iff.2 ((M ／ {e}).isRkFinite_of_finite
        T.finite_toSet)
    have h3 : (M.eRk (insert e (T : Set α))).toNat = ((M ／ {e}).eRk T).toNat + 1 := by
      rw [← eRk_contract_add_one hnl (mt Finset.mem_coe.1 heT),
        ENat.toNat_add h2 ENat.one_ne_top, ENat.toNat_one]
    rw [Finset.card_insert_of_notMem heT, Finset.coe_insert, h3, pow_succ, mul_neg_one, neg_smul]

open Polynomial

omit [LinearOrder α] in
variable (M) in
/-- **The characteristic polynomial of a finite matroid** of rank `r`: the sum of
`(-1) ^ |T| X ^ (r - r(T))` over all sets `T` of elements. -/
noncomputable def matroidCharPoly : ℤ[X] :=
  ∑ T ∈ M.ground_finite.toFinset.powerset,
    (-1 : ℤ) ^ T.card • Polynomial.X ^ (M.eRank.toNat - (M.eRk T).toNat)

variable (M) in
/-- **Whitney's theorem**: the characteristic polynomial of a finite matroid of rank `r` is the sum
of `(-1) ^ |S| X ^ (r - |S|)` over the sets `S` that contain no broken circuit. -/
theorem matroidCharPoly_eq_sum_nbcSets : matroidCharPoly M =
    ∑ S ∈ nbcSets M, (-1 : ℤ) ^ S.card • Polynomial.X ^ (M.eRank.toNat - S.card) :=
  sum_powerset_rank_eq_sum_nbcSets M fun k => (Polynomial.X : ℤ[X]) ^ (M.eRank.toNat - k)

/-- An nbc set has at most as many elements as the rank. -/
theorem card_le_of_mem_nbcSets {S : Finset α} (hS : S ∈ nbcSets M) :
    S.card ≤ M.eRank.toNat := by
  have h1 := (mem_nbcSets.1 hS).indep.encard_le_eRank
  rw [encard_coe_eq_coe_finsetCard] at h1
  exact ENat.toNat_le_toNat h1 (M.eRank_ne_top_iff.2 inferInstance)

/-- **The coefficients of the characteristic polynomial** of a finite matroid of rank `i + j`: the
coefficient of `X ^ j` is `(-1) ^ i` times the number of the nbc sets with `i` elements. -/
theorem coeff_matroidCharPoly {i j : ℕ} (hij : i + j = M.eRank.toNat) :
    (matroidCharPoly M).coeff j = (-1) ^ i * ((nbcSets M).filter fun S => S.card = i).card := by
  rw [matroidCharPoly_eq_sum_nbcSets, Polynomial.finsetSum_coeff, Finset.card_filter, Nat.cast_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun S hS => ?_
  have h1 := card_le_of_mem_nbcSets hS
  rw [AddMonoidAlgebra.coeff_smul_apply, coeff_X_pow]
  by_cases h : S.card = i
  · rw [ite_eq_left (by omega), ite_eq_left h, h]
    simp
  · rw [ite_eq_right (by omega), ite_eq_right h]
    simp

/-- The characteristic polynomial of a matroid with a loop is zero. -/
theorem matroidCharPoly_eq_zero (h : ¬ M.Loopless) : matroidCharPoly M = 0 := by
  rw [matroidCharPoly_eq_sum_nbcSets, Finset.eq_empty_of_forall_notMem (s := nbcSets M) fun S hS =>
    h (mem_nbcSets.1 hS).loopless, Finset.sum_empty]

end Matroid

/-! ### Arrangements of hyperplanes and graphs -/

section Linear

variable {k W ι : Type*} [Field k] [AddCommGroup W] [Module k W] [Finite ι] {f : ι → W}

instance : (linearMatroid (k := k) f).Finite := ⟨toFinite _⟩

/-- The rank of a set in the matroid of a family of vectors is the dimension of its span. -/
theorem eRk_linearMatroid (T : Set ι) :
    (linearMatroid (k := k) f).eRk T = finrank k (Submodule.span k (f '' T)) := by
  obtain ⟨I, hI⟩ := (linearMatroid (k := k) f).exists_isBasis T (subset_univ T)
  have hspan : Submodule.span k (f '' I) = Submodule.span k (f '' T) := by
    refine le_antisymm (Submodule.span_mono (image_mono hI.subset)) (Submodule.span_le.2 ?_)
    rintro _ ⟨x, hx, rfl⟩
    exact mem_closure_linearMatroid_iff.1 (hI.subset_closure hx)
  have := Fintype.ofFinite I
  rw [← hI.isBasis'.encard_eq_eRk, ← hspan, image_eq_range,
    finrank_span_eq_card (b := fun x : I => f x)
    hI.indep, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, (toFinite I).cast_ncard_eq]

/-- The matroid of a family of nonzero vectors has no loops. -/
theorem loopless_linearMatroid (hf : ∀ i, f i ≠ 0) : (linearMatroid (k := k) f).Loopless := by
  refine loopless_iff_forall_isNonloop.2 fun i _ => ?_
  rw [← indep_singleton, linearMatroid_indep_iff]
  exact LinearIndepOn.singleton (hf i)

end Linear

namespace AffineArrangement

open Polynomial

variable {ι K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- **The characteristic polynomial of a central arrangement in terms of the matroid of its linear
forms**: it is `∑ (-1) ^ |T| X ^ (dim V - r(T))`. -/
theorem charPoly_centralForms_eq_sum [Fintype ι] [FiniteDimensional K V] (l : ι → V →ₗ[K] K) :
    charPoly (centralForms l) = ∑ T : Finset ι, (-1 : ℤ) ^ T.card •
      (Polynomial.X : ℤ[X]) ^ (finrank K V - ((linearMatroid (k := K) l).eRk T).toNat) := by
  classical
  rw [charPoly, charPolyOn, Finset.powerset_univ]
  refine Finset.sum_congr rfl fun T _ => ?_
  have h0 : (0 : V) ∈ flat (centralForms l) ⊤ T := (mem_flat_centralForms l).2 fun i _ => map_zero _
  have h1 : (flat (centralForms l) ⊤ T).direction =
      (Submodule.span K (l '' T) : Submodule K (Dual K V)).dualCoannihilator := by
    ext v
    rw [mem_direction_flat h0, Submodule.mem_dualCoannihilator]
    simp only [AffineSubspace.direction_top, Submodule.mem_top, true_and]
    refine ⟨fun h g hg => ?_, fun h i hi => h _ (Submodule.subset_span ⟨i, hi, rfl⟩)⟩
    induction hg using Submodule.span_induction with
    | mem g hg => obtain ⟨i, hi, rfl⟩ := hg; exact h i hi
    | zero => rfl
    | add g g' _ _ hg hg' => rw [LinearMap.add_apply, hg, hg', add_zero]
    | smul c g _ hg => rw [LinearMap.smul_apply, hg, smul_zero]
  have h2 := Subspace.finrank_add_finrank_dualCoannihilator_eq
    (Submodule.span K (l '' (T : Set ι)) : Subspace K (Dual K V))
  rw [ite_eq_left ⟨0, h0⟩, h1, eRk_linearMatroid, ENat.toNat_natCast, zsmul_eq_mul]
  push_cast
  congr 2
  exact Nat.eq_sub_of_add_eq' h2

/-- **Whitney's theorem for central arrangements**: the characteristic polynomial is the sum of
`(-1) ^ |S| X ^ (dim V - |S|)` over the sets `S` of hyperplanes that contain no broken circuit. -/
theorem charPoly_centralForms_eq_sum_nbcSets [Fintype ι] [LinearOrder ι] [FiniteDimensional K V]
    (l : ι → V →ₗ[K] K) : charPoly (centralForms l) =
      ∑ S ∈ nbcSets (linearMatroid (k := K) l),
        (-1 : ℤ) ^ S.card • (Polynomial.X : ℤ[X]) ^ (finrank K V - S.card) := by
  rw [charPoly_centralForms_eq_sum, ← sum_powerset_rank_eq_sum_nbcSets (linearMatroid (k := K) l)
    fun k => (Polynomial.X : ℤ[X]) ^ (finrank K V - k)]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext T
  simp

/-- The rank of the matroid of linear forms is at most the dimension of the space. -/
theorem card_le_finrank_of_mem_nbcSets [Fintype ι] [LinearOrder ι] [FiniteDimensional K V]
    {l : ι → V →ₗ[K] K} {S : Finset ι} (hS : S ∈ nbcSets (linearMatroid (k := K) l)) :
    S.card ≤ finrank K V := by
  have h := (mem_nbcSets.1 hS).indep
  rw [linearMatroid_indep_iff] at h
  have h1 := LinearIndependent.fintype_card_le_finrank (R := K) (M := Dual K V) h
  rw [Subspace.dual_finrank_eq] at h1
  simpa using h1

/-- **The coefficients of the characteristic polynomial of a central arrangement** in a space of
dimension `i + j`: the coefficient of `X ^ j` is `(-1) ^ i` times the number of the sets of `i`
hyperplanes that contain no broken circuit. -/
theorem coeff_charPoly_eq_card_nbcSets [Fintype ι] [LinearOrder ι] [FiniteDimensional K V]
    (l : ι → V →ₗ[K] K) {i j : ℕ} (hij : i + j = finrank K V) :
    (charPoly (centralForms l)).coeff j =
      (-1) ^ i * ((nbcSets (linearMatroid (k := K) l)).filter fun S => S.card = i).card := by
  rw [charPoly_centralForms_eq_sum_nbcSets, Polynomial.finsetSum_coeff, Finset.card_filter,
      Nat.cast_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun S hS => ?_
  have h1 := card_le_finrank_of_mem_nbcSets hS
  rw [AddMonoidAlgebra.coeff_smul_apply, coeff_X_pow]
  by_cases h : S.card = i
  · rw [ite_eq_left (by omega), ite_eq_left h, h]
    simp
  · rw [ite_eq_right (by omega), ite_eq_right h]
    simp

/-- **The chromatic polynomial and broken circuits** (H. Whitney): the number of the proper
colorings of a graph on `n` vertices with `q` colors is the sum of `(-1) ^ |S| q ^ (n - |S|)` over
the sets `S` of edges that contain no broken circuit of the matroid of the graph, for any linear
order of the edges. The matroid of the graph is given by the linear forms `x a - x b` for the edges
`(a, b)`. -/
theorem card_coloring_eq_sum_nbcSets {W : Type*} [LinearOrder W] [Fintype W] (G : SimpleGraph W)
    [Fintype {p : W × W // p.1 < p.2 ∧ G.Adj p.1 p.2}]
    [LinearOrder {p : W × W // p.1 < p.2 ∧ G.Adj p.1 p.2}] (q : ℕ) :
    (Nat.card (G.Coloring (Fin q)) : ℤ) =
      ∑ S ∈ nbcSets (linearMatroid (k := K) fun p => (pairForm K (edgePairs G) p).linear),
        (-1 : ℤ) ^ S.card * (q : ℤ) ^ (Fintype.card W - S.card) := by
  rw [← eval_charPoly_graphForm (K := K) G q]
  have h := charPoly_centralForms_eq_sum_nbcSets fun p => (pairForm K (edgePairs G) p).linear
  have h' : (centralForms fun p => (pairForm K (edgePairs G) p).linear) =
      pairForm K (edgePairs G) := rfl
  rw [h'] at h
  rw [h, Polynomial.eval_finsetSum, finrank_fintype_fun_eq_card]
  simp

end AffineArrangement

end TopComb
