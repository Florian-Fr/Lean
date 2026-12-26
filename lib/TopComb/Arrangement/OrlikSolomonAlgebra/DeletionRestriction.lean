module

public import TopComb.Arrangement.OrlikSolomonAlgebra.NbcBasis

/-!
# Deletion and restriction for the Orlik–Solomon algebra

Let `M` be a finite matroid, `e` an element of `M` that is not a loop, and `R` a commutative ring.
The Orlik–Solomon algebras of the deletion `M ＼ {e}`, of `M`, and of the contraction `M ／ {e}`,
which is the matroid of the restriction of an arrangement to the hyperplane `e`, form a short exact
sequence

`0 → A(M ＼ {e}) → A(M) → A(M ／ {e}) → 0`.

The first map is the homomorphism of algebras that preserves the generators. The second map lowers
the degree by one; it sends `e_e a` to the class of `a`, for a product `a` of generators different
from `e_e`, and it sends such products `a` to zero. If `e` is parallel to another element, then the
contraction has a loop and its algebra is zero.

## Main definitions and results

* `deletionHom e`: the first map.
* `restrictionMap e`: the second map.
* `injective_deletionHom`, `exact_deletionHom_restrictionMap`, `surjective_restrictionMap`: **the
  deletion–restriction sequence is exact.**

## References

* P. Orlik, H. Terao, *Arrangements of Hyperplanes*, Springer, 1992, Section 3.2.
* P. Orlik, L. Solomon, *Combinatorics and topology of complements of hyperplanes*, Invent. Math. 56
  (1980), 167–189.
-/

@[expose] public section

open Set Matroid Module ExteriorAlgebra

namespace TopComb.OrlikSolomon

variable {α : Type*} {M : Matroid α} {R : Type*} [CommRing R] {e : α}

/-! ### The first map -/

open Classical in
variable (R) in
/-- The endomorphism of the exterior algebra that sends one generator to zero and preserves the
other generators. -/
noncomputable def killGenerator (e : α) :
    ExteriorAlgebra R (α →₀ R) →ₐ[R] ExteriorAlgebra R (α →₀ R) :=
  ExteriorAlgebra.map (Finsupp.linearCombination R fun x : α =>
    if x = e then 0 else Finsupp.single x (1 : R))

theorem killGenerator_ι_self : killGenerator R e (ι R (Finsupp.single e 1)) = 0 := by
  classical
  rw [killGenerator, ExteriorAlgebra.map_apply_ι, Finsupp.linearCombination_single, one_smul,
    ite_eq_left rfl, map_zero]

theorem killGenerator_ι {x : α} (hx : x ≠ e) :
    killGenerator R e (ι R (Finsupp.single x 1)) = ι R (Finsupp.single x 1) := by
  classical
  rw [killGenerator, ExteriorAlgebra.map_apply_ι, Finsupp.linearCombination_single, one_smul,
    ite_eq_right hx]

theorem killGenerator_wedgeList {l : List α} (hl : e ∉ l) :
    killGenerator R e (wedgeList R l) = wedgeList R l := by
  rw [map_wedgeList, wedgeList]
  exact congrArg _ (List.map_congr_left fun x hx => killGenerator_ι fun h => hl (h ▸ hx))

theorem killGenerator_exteriorBoundary {l : List α} (hl : e ∉ l) :
    killGenerator R e (exteriorBoundary R α (wedgeList R l)) =
      exteriorBoundary R α (wedgeList R l) := by
  rw [exteriorBoundary_wedgeList, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, killGenerator_wedgeList fun h => hl (List.mem_of_mem_eraseIdx h)]

variable (M R e) in
/-- **The homomorphism from the algebra of the deletion** that preserves the generators of the
elements different from `e`. -/
noncomputable def deletionHom : ElementAlgebra (M ＼ {e}) R →ₐ[R] ElementAlgebra M R :=
  lift ((toElementAlgebra M R).comp (killGenerator R e))
    (fun l hl hC => by
      rw [delete_isCircuit_iff, disjoint_singleton_right] at hC
      rw [AlgHom.comp_apply, killGenerator_exteriorBoundary hC.2,
        toElementAlgebra_exteriorBoundary hl hC.1])
    fun x hx => by
      rw [AlgHom.comp_apply]
      rcases eq_or_ne x e with rfl | hxe
      · rw [killGenerator_ι_self, map_zero]
      · rw [killGenerator_ι hxe]
        exact gen_eq_zero fun h => hx ⟨h, hxe⟩

theorem deletionHom_mono {l : List α} (hl : e ∉ l) :
    deletionHom M R e (mono (M ＼ {e}) R l) = mono M R l := by
  change toElementAlgebra M R (killGenerator R e (wedgeList R l)) = _
  rw [killGenerator_wedgeList hl]
  rfl

theorem deletionHom_gen {x : α} (hx : x ≠ e) :
    deletionHom M R e (gen (M ＼ {e}) R x) = gen M R x := by
  have h := deletionHom_mono (M := M) (R := R) (e := e) (l := [x]) (by simpa using hx.symm)
  rwa [mono_cons, mono_cons, mono_nil, mono_nil, mul_one, mul_one] at h

/-! ### The second map -/

variable (R) in
/-- The contraction of the exterior algebra with the coordinate of a generator. -/
noncomputable def generatorContraction (e : α) :
    ExteriorAlgebra R (α →₀ R) →ₗ[R] ExteriorAlgebra R (α →₀ R) :=
  CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R (α →₀ R))) (Finsupp.lapply e)

theorem generatorContraction_ι_mul (m : α →₀ R) (a : ExteriorAlgebra R (α →₀ R)) :
    generatorContraction R e (ι R m * a) = m e • a - ι R m * generatorContraction R e a :=
  CliffordAlgebra.contractLeft_ι_mul ..

theorem generatorContraction_wedgeList {l : List α} (hl : e ∉ l) :
    generatorContraction R e (wedgeList R l) = 0 := contractLeft_lapply_wedgeList_of_notMem R hl

theorem generatorContraction_exteriorBoundary {l : List α} (hl : e ∉ l) :
    generatorContraction R e (exteriorBoundary R α (wedgeList R l)) = 0 := by
  rw [exteriorBoundary_wedgeList, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [map_zsmul, generatorContraction_wedgeList fun h => hl (List.mem_of_mem_eraseIdx h), smul_zero]

/-- The boundary of a dependent product is zero in the algebra. -/
theorem toElementAlgebra_exteriorBoundary_of_not_indep {l : List α} (hE : {x | x ∈ l} ⊆ M.E)
    (h : ¬ M.Indep {x | x ∈ l}) :
    toElementAlgebra M R (exteriorBoundary R α (wedgeList R l)) = 0 := by
  rw [← groundContraction_wedgeList hE, ← derivation_toElementAlgebra]
  exact (congrArg _ (mono_eq_zero h)).trans (map_zero _)

/-- A list that contains a given element once is a permutation of a list that begins with it. -/
theorem exists_perm_cons {l : List α} (hl : l.Nodup) (he : e ∈ l) :
    ∃ m, l.Perm (e :: m) ∧ e ∉ m ∧ m.Nodup := by
  classical
  exact ⟨l.erase e, List.perm_cons_erase he, hl.not_mem_erase, hl.erase e⟩

theorem restriction_exteriorBoundary (he : M.IsNonloop e) {l : List α} (hl : l.Nodup)
    (hC : M.IsCircuit {x | x ∈ l}) :
    toElementAlgebra (M ／ {e}) R (exteriorBoundary R α (wedgeList R l)) = 0 ∧
      toElementAlgebra (M ／ {e}) R
        (generatorContraction R e (exteriorBoundary R α (wedgeList R l))) = 0 := by
  by_cases hel : e ∈ l
  · obtain ⟨m, hm, hem, hmn⟩ := exists_perm_cons hl hel
    have hset : {x | x ∈ l} = insert e {x | x ∈ m} := by
      ext x
      simp [hm.mem_iff]
    have hmE : {x | x ∈ m} ⊆ (M ／ {e}).E := fun x hx => ⟨hC.subset_ground (hset ▸ .inr hx),
      fun h => hem (h ▸ hx)⟩
    have hmI : ¬ (M ／ {e}).Indep {x | x ∈ m} := fun h => by
      rw [he.contractElem_indep_iff, ← hset] at h
      exact hC.not_indep h.2
    have h0 : gen (M ／ {e}) R e = 0 := gen_eq_zero fun h => h.2 rfl
    have key : toElementAlgebra (M ／ {e}) R (exteriorBoundary R α (wedgeList R (e :: m))) = 0 ∧
        toElementAlgebra (M ／ {e}) R
          (generatorContraction R e (exteriorBoundary R α (wedgeList R (e :: m)))) = 0 := by
      rw [exteriorBoundary_wedgeList_cons]
      constructor
      · rw [map_sub, map_mul]
        change mono (M ／ {e}) R m - gen (M ／ {e}) R e * _ = 0
        rw [mono_eq_zero hmI, h0, zero_mul, sub_zero]
      · rw [map_sub, generatorContraction_wedgeList hem, generatorContraction_ι_mul,
          generatorContraction_exteriorBoundary hem, mul_zero, sub_zero, zero_sub,
          Finsupp.single_eq_same, one_smul, map_neg,
          toElementAlgebra_exteriorBoundary_of_not_indep hmE hmI, neg_zero]
    rcases wedgeList_perm R hm with h | h
    · rwa [h]
    · rw [h, map_neg, map_neg, map_neg, map_neg, key.1, key.2, neg_zero]
      exact ⟨rfl, rfl⟩
  · refine ⟨toElementAlgebra_exteriorBoundary_of_not_indep (fun x hx => ⟨hC.subset_ground hx,
      fun h => hel (h ▸ hx)⟩) fun h => ?_, ?_⟩
    · rw [he.contractElem_indep_iff] at h
      exact hC.not_indep (h.2.subset (subset_insert _ _))
    · rw [generatorContraction_exteriorBoundary hel, map_zero]

/-- The contraction maps the ideal for `M` to the ideal for the contraction of `e`. -/
theorem generatorContraction_mem (he : M.IsNonloop e) {a : ExteriorAlgebra R (α →₀ R)}
    (ha : a ∈ elementIdeal M R) :
    toElementAlgebra (M ／ {e}) R a = 0 ∧
      toElementAlgebra (M ／ {e}) R (generatorContraction R e a) = 0 := by
  induction ha using Submodule.span_induction with
  | mem a ha =>
    rcases ha with ⟨l, hl, hC, rfl⟩ | ⟨x, hx, rfl⟩
    · exact restriction_exteriorBoundary he hl hC
    · refine ⟨gen_eq_zero fun h => hx h.1, ?_⟩
      have hxe : e ≠ x := fun h => hx (h ▸ he.mem_ground)
      have h := generatorContraction_wedgeList (R := R) (e := e) (l := [x]) (by simpa using hxe)
      rw [wedgeList_cons, wedgeList_nil, mul_one] at h
      rw [h, map_zero]
  | zero => exact ⟨map_zero _, by rw [map_zero, map_zero]⟩
  | add x y _ _ hx hy =>
    exact ⟨by rw [map_add, hx.1, hy.1, add_zero],
      by rw [map_add, map_add, hx.2, hy.2, add_zero]⟩
  | smul b a _ h =>
    rw [smul_eq_mul]
    refine ⟨by rw [map_mul, h.1, mul_zero], ?_⟩
    induction b using CliffordAlgebra.left_induction with
    | algebraMap r => rw [← Algebra.smul_def, map_smul, map_smul, h.2, smul_zero]
    | add x y hx hy => rw [add_mul, map_add, map_add, hx, hy, add_zero]
    | ι_mul x m hx =>
      rw [mul_assoc]
      erw [generatorContraction_ι_mul]
      rw [map_sub, map_smul, map_mul, map_mul, h.1, hx, mul_zero, mul_zero, smul_zero, sub_zero]

variable (R) in
/-- **The map to the algebra of the contraction.** It lowers the degree by one, sends `e_e a` to the
class of `a`, for a product `a` of generators different from `e_e`, and sends `a` to zero. -/
noncomputable def restrictionMap (he : M.IsNonloop e) :
    ElementAlgebra M R →ₗ[R] ElementAlgebra (M ／ {e}) R :=
  Submodule.mapQ ((elementIdeal M R).restrictScalars R)
    ((elementIdeal (M ／ {e}) R).restrictScalars R) (generatorContraction R e) fun _ ha =>
      toElementAlgebra_eq_zero_iff.1 (generatorContraction_mem he ha).2

theorem restrictionMap_mono (he : M.IsNonloop e) {l : List α} (hl : e ∉ l) :
    restrictionMap R he (mono M R l) = 0 := by
  change toElementAlgebra (M ／ {e}) R (generatorContraction R e (wedgeList R l)) = 0
  rw [generatorContraction_wedgeList hl, map_zero]

theorem restrictionMap_mono_cons (he : M.IsNonloop e) {l : List α} (hl : e ∉ l) :
    restrictionMap R he (mono M R (e :: l)) = mono (M ／ {e}) R l := by
  change toElementAlgebra (M ／ {e}) R (generatorContraction R e (wedgeList R (e :: l))) = _
  rw [wedgeList_cons, generatorContraction_ι_mul, generatorContraction_wedgeList hl, mul_zero,
    sub_zero, Finsupp.single_eq_same, one_smul]
  rfl

/-- **The second map is surjective.** -/
theorem surjective_restrictionMap (he : M.IsNonloop e) :
    Function.Surjective (restrictionMap R he) := by
  rw [← LinearMap.range_eq_top, eq_top_iff, ← span_range_mono, Submodule.span_le]
  rintro _ ⟨l, rfl⟩
  by_cases hl : e ∈ l
  · have h : mono (M ／ {e}) R l = 0 := mono_eq_zero fun h => (h.subset_ground hl).2 rfl
    rw [h]
    exact zero_mem _
  · exact ⟨_, restrictionMap_mono_cons he hl⟩

/-- The composition of the two maps is zero. -/
theorem restrictionMap_deletionHom (he : M.IsNonloop e) (a : ElementAlgebra (M ＼ {e}) R) :
    restrictionMap R he (deletionHom M R e a) = 0 := by
  have ha : a ∈ Submodule.span R (range (mono (M ＼ {e}) R)) := by
    rw [span_range_mono]
    exact Submodule.mem_top
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨l, rfl⟩ := ha
    by_cases hl : e ∈ l
    · have h : mono (M ＼ {e}) R l = 0 := mono_eq_zero fun h => (h.subset_ground hl).2 rfl
      rw [h, map_zero, map_zero]
    · rw [deletionHom_mono hl, restrictionMap_mono he hl]
  | zero => rw [map_zero, map_zero]
  | add a b _ _ ha hb => rw [map_add, map_add, ha, hb, add_zero]
  | smul r a _ ha => rw [map_smul, map_smul, ha, smul_zero]

/-! ### Exactness -/

/-- There is a linear order in which a given element is the greatest. -/
theorem exists_linearOrder_le (e : α) : ∃ o : LinearOrder α, ∀ y, o.le y e := by
  classical
  let _ : LinearOrder α := linearOrderOfSTO (WellOrderingRel (α := α))
  let f : α → WithTop α := fun x => if x = e then ⊤ else x
  have hf : Function.Injective f := fun x y h => by
    by_cases hx : x = e <;> by_cases hy : y = e
    · rw [hx, hy]
    · simp [f, hx, hy] at h
    · simp [f, hx, hy] at h
    · simpa [f, hx, hy] using h
  refine ⟨LinearOrder.lift' f hf, fun y => ?_⟩
  change f y ≤ f e
  simp [f]

/-- The algebra of a matroid with a loop is zero. -/
theorem subsingleton_of_not_loopless (h : ¬ M.Loopless) : Subsingleton (ElementAlgebra M R) := by
  rw [loopless_iff_forall_not_isLoop] at h
  push Not at h
  obtain ⟨x, hx, hl⟩ := h
  have h1 := toElementAlgebra_exteriorBoundary (M := M) (R := R) (l := [x]) (by simp)
    (by simpa using singleton_isCircuit.2 hl)
  rw [exteriorBoundary_wedgeList_cons, wedgeList_nil, exteriorBoundary_one, mul_zero, sub_zero,
    map_one] at h1
  exact subsingleton_of_zero_eq_one h1.symm

variable [M.Finite]

/-- **The first map is injective.** -/
theorem injective_deletionHom (he : M.IsNonloop e) :
    Function.Injective (deletionHom M R e) := by
  by_cases hM : M.Loopless
  swap
  · have : ¬ (M ＼ {e}).Loopless := fun h => hM (by
      rw [loopless_iff_forall_not_isLoop] at h ⊢
      intro x hx hl
      have hxe : x ≠ e := fun h => he.not_isLoop (h ▸ hl)
      exact h x ⟨hx, hxe⟩ (delete_isLoop_iff.2 ⟨hl, hxe⟩))
    have := subsingleton_of_not_loopless (R := R) this
    exact Function.injective_of_subsingleton _
  obtain ⟨o, ho⟩ := exists_linearOrder_le e
  have hub : e ∈ upperBounds M.E := fun y _ => ho y
  have hS : ∀ S : nbcSets (M ＼ {e}), IsNBC M (S.1 : Set α) ∧ e ∉ S.1 := fun S =>
    (isNBC_delete_iff hub he).1 (mem_nbcSets.1 S.2)
  have : (M ＼ {e}).Loopless := by
    rw [loopless_iff_forall_not_isLoop] at hM ⊢
    exact fun x hx hl => hM x hx.1 (delete_isLoop_iff.1 hl).1
  have hli : LinearIndependent R fun S : nbcSets (M ＼ {e}) =>
      (deletionHom M R e).toLinearMap (nbcBasis (M ＼ {e}) R S) := by
    convert (linearIndependent_nbcMono (M := M) R).comp (fun S : nbcSets (M ＼ {e}) =>
      (⟨S.1, mem_nbcSets.2 (hS S).1⟩ : nbcSets M)) (fun S T h =>
        Subtype.ext (congrArg (fun S : nbcSets M => S.1) h)) using 1
    funext S
    rw [nbcBasis_apply]
    exact deletionHom_mono fun h => (hS S).2 ((Finset.mem_sort _).1 h)
  refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
  refine (nbcBasis (M ＼ {e}) R).repr.map_eq_zero_iff.1 (hli ?_)
  rw [map_zero]
  refine Eq.trans ?_ ha
  conv_rhs => rw [← (nbcBasis (M ＼ {e}) R).linearCombination_repr a]
  exact (Finsupp.apply_linearCombination R (deletionHom M R e).toLinearMap _ _).symm

section Order

variable [LinearOrder α]

omit [M.Finite] in
/-- The product for a set that contains `e`, up to the sign, as a product with first factor `e`. -/
theorem nbcMono_eq_or_eq_neg {S : Finset α} (heS : e ∈ S) :
    nbcMono M R S = mono M R (e :: (S.erase e).sort) ∨
      nbcMono M R S = -mono M R (e :: (S.erase e).sort) := by
  have hnot : e ∉ (S.erase e).sort := fun h => Finset.notMem_erase e S ((Finset.mem_sort _).1 h)
  refine mono_perm ((List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _)
    (List.nodup_cons.2 ⟨hnot, Finset.sort_nodup _ _⟩)).2 fun x => ?_)
  rw [List.mem_cons, Finset.mem_sort, Finset.mem_sort, Finset.mem_erase]
  by_cases hx : x = e
  · simp [hx, heS]
  · simp [hx]

/-- A linear map from the algebra of the contraction with given values on the nbc basis. -/
theorem exists_linearMap_nbcMono {W : Type*} [AddCommGroup W] [Module R W] (N : Matroid α)
    [N.Finite]
    (f : Finset α → W) : ∃ τ : ElementAlgebra N R →ₗ[R] W,
      ∀ T : Finset α, IsNBC N (T : Set α) → τ (nbcMono N R T) = f T := by
  by_cases h : N.Loopless
  · refine ⟨(nbcBasis N R).constr R fun T => f T.1, fun T hT => ?_⟩
    have h1 := (nbcBasis N R).constr_basis R (fun T => f T.1) ⟨T, mem_nbcSets.2 hT⟩
    rwa [nbcBasis_apply] at h1
  · exact ⟨0, fun T hT => (h hT.loopless).elim⟩

omit [M.Finite] in
/-- The map in the other direction: it inverts the second map modulo the image of the first map. -/
theorem linearMap_restrictionMap_eq (he : M.IsNonloop e) (hub : e ∈ upperBounds M.E)
    {τ : ElementAlgebra (M ／ {e}) R →ₗ[R]
      ElementAlgebra M R ⧸ LinearMap.range (deletionHom M R e).toLinearMap}
    (hτ : ∀ T : Finset α, IsNBC (M ／ {e}) (T : Set α) → τ (nbcMono (M ／ {e}) R T) =
      Submodule.Quotient.mk (gen M R e * nbcMono M R T))
    {S : Finset α} (hS : IsNBC M (S : Set α)) : τ (restrictionMap R he (nbcMono M R S)) =
      Submodule.Quotient.mk (nbcMono M R S) := by
  by_cases heS : e ∈ S
  · have hT : IsNBC (M ／ {e}) ((S.erase e : Finset α) : Set α) := by
      rw [isNBC_contract_iff hub he, ← Finset.coe_insert, Finset.insert_erase heS]
      exact ⟨hS, Finset.notMem_erase e S⟩
    have hnot : e ∉ (S.erase e).sort := fun h => Finset.notMem_erase e S ((Finset.mem_sort _).1 h)
    have h1 : τ (restrictionMap R he (mono M R (e :: (S.erase e).sort))) =
        Submodule.Quotient.mk (mono M R (e :: (S.erase e).sort)) := by
      rw [restrictionMap_mono_cons he hnot, mono_cons]
      exact hτ _ hT
    rcases nbcMono_eq_or_eq_neg (M := M) (R := R) heS with h | h
    · rw [h, h1]
    · rw [h, map_neg, map_neg, h1, Submodule.Quotient.mk_neg]
  · have hnot : e ∉ S.sort := fun h => heS ((Finset.mem_sort _).1 h)
    rw [nbcMono, restrictionMap_mono he hnot, map_zero, eq_comm, Submodule.Quotient.mk_eq_zero]
    exact ⟨mono (M ＼ {e}) R (S.sort (· ≤ ·)), deletionHom_mono hnot⟩

end Order

/-- **The deletion–restriction sequence is exact** in the middle. -/
theorem exact_deletionHom_restrictionMap (he : M.IsNonloop e) :
    Function.Exact (deletionHom M R e) (restrictionMap R he) := by
  intro a
  constructor
  swap
  · rintro ⟨b, rfl⟩
    exact restrictionMap_deletionHom he b
  intro ha
  by_cases hM : M.Loopless
  swap
  · have := subsingleton_of_not_loopless (R := R) hM
    exact ⟨0, Subsingleton.elim _ _⟩
  obtain ⟨o, ho⟩ := exists_linearOrder_le e
  have hub : e ∈ upperBounds M.E := fun y _ => ho y
  let I := LinearMap.range (deletionHom M R e).toLinearMap
  obtain ⟨τ, hτ⟩ := exists_linearMap_nbcMono (R := R) (M ／ {e})
    fun T => (Submodule.Quotient.mk (gen M R e * nbcMono M R T) : ElementAlgebra M R ⧸ I)
  have key : τ ∘ₗ restrictionMap R he = I.mkQ :=
    (nbcBasis M R).ext fun S => by
      rw [nbcBasis_apply]
      exact linearMap_restrictionMap_eq he hub hτ (mem_nbcSets.1 S.2)
  have h : I.mkQ a = 0 := by
    rw [← key, LinearMap.comp_apply, ha, map_zero]
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h
  exact h

end TopComb.OrlikSolomon
