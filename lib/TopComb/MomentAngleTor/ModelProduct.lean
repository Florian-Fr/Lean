module

public import TopComb.MomentAngleTor.ModelClass
public import TopComb.PolyhedralProducts.MomentAngle

/-!
# The comparison map is multiplicative

The map `modelClass` from the cocycles of the finite Koszul model to the cohomology ring of the
complement of the coordinate subspaces preserves products. For the strands of two disjoint sets `I`
and `J` the product of two sorted words is a word in the letters of `I ∪ J` in another order, and
these words are homotopic. For intersecting sets both products are zero.

## Main definitions and statements

* `TopComb.MomentAngleTor.strand_mul`: the products of strands of disjoint sets, with the sign.
* `TopComb.MomentAngleTor.exists_modelMap_mul_sub`: the homotopy for disjoint sets.
* `TopComb.MomentAngleTor.modelClass_mul`: products.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti Finset TopComb.PolyhedralProducts TopComb.MomentAngleRing

namespace TopComb.MomentAngleTor

/-! ### Signs and words -/

section Words

variable {ι : Type} [LinearOrder ι] {R : Type} [CommRing R]

theorem swapSign_mul_self {ι : Type*} [LinearOrder ι] (R : Type*) [CommRing R] (I J : Finset ι) :
    swapSign R I J * swapSign R I J = 1 := by
  rw [swapSign, ← prod_mul_distrib]
  exact prod_eq_one fun i _ => low_mul_self R i J

/-- A word depends only on the part of `ρ` in the list. -/
theorem LetterSystem.word_congr {T : Type*} [Ring T] [Algebra R T] {S : ι → Type*}
    [∀ i, Ring (S i)] (A : LetterSystem ι R T S) {L : List ι} {ρ ρ' : Finset ι}
    (h : ∀ i ∈ L, i ∈ ρ ↔ i ∈ ρ') : A.word L ρ = A.word L ρ' := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    have hL : L.toFinset \ ρ = L.toFinset \ ρ' := by
      ext i
      simp only [mem_sdiff, List.mem_toFinset]
      exact and_congr_right fun hi => not_congr (h i (List.mem_cons_of_mem _ hi))
    rw [A.word_cons, A.word_cons, consFam, consFam, hL,
      ih fun i hi => h i (List.mem_cons_of_mem _ hi)]
    exact if_congr (h x List.mem_cons_self) rfl rfl

/-- A term of the product of two strands that is not zero belongs to the union. -/
theorem InStrand.mul {I J : Finset ι} {a b : KoszulModel ι R} (ha : InStrand I a)
    (hb : InStrand J b) : InStrand (I ∪ J) (a * b) := by
  intro α ρ h
  rw [model_mul_apply]
  refine Finset.sum_eq_zero fun α' hα => Finset.sum_eq_zero fun ρ' hρ => ?_
  rw [mem_powerset] at hα hρ
  by_cases h₁ : α' ∪ ρ' = I
  · rw [hb (α \ α') (ρ \ ρ') fun h₂ => h ?_, mul_zero, mul_zero]
    rw [← h₁, ← h₂]
    ext i
    have := @hα i
    have := @hρ i
    simp only [mem_union, mem_sdiff]
    tauto
  · rw [ha _ _ h₁, zero_mul, mul_zero]

/-- **Products of strands of intersecting sets** lie in the ideal. -/
theorem InStrand.mul_mem_of_not_disjoint {I J : Finset ι} {a b : KoszulModel ι R}
    (ha : InStrand I a) (hb : InStrand J b) (h : ¬ Disjoint I J) (F : Set (Finset ι)) :
    a * b ∈ modelIdeal R F := by
  intro α ρ _ hd
  obtain ⟨i, hI, hJ⟩ := Finset.not_disjoint_iff.mp h
  have hdi : i ∈ α → i ∉ ρ := fun h => Finset.disjoint_left.mp hd h
  rw [model_mul_apply]
  refine Finset.sum_eq_zero fun α' hα => Finset.sum_eq_zero fun ρ' hρ => ?_
  rw [mem_powerset] at hα hρ
  by_cases h₁ : α' ∪ ρ' = I
  · rw [hb (α \ α') (ρ \ ρ') fun h₂ => ?_, mul_zero, mul_zero]
    rw [← h₁, mem_union] at hI
    rw [← h₂, mem_union, mem_sdiff, mem_sdiff] at hJ
    have := @hα i
    have := @hρ i
    tauto
  · rw [ha _ _ h₁, zero_mul, mul_zero]

/-- **The product of the strands of two disjoint sets**: the product is
`(a * b) (I ∪ J) θ = ± a I (θ ∩ I) * b J (θ ∩ J)` with the sign of the permutation that sorts
`I ∖ θ` followed by `J ∖ θ`. -/
theorem strand_mul {I J : Finset ι} {a b : KoszulModel ι R} (ha : InStrand I a)
    (h : Disjoint I J) {θ : Finset ι} (hθ : θ ⊆ I ∪ J) :
    strand (a * b) (I ∪ J) θ =
      swapSign R (I \ θ) (J \ θ) * (strand a I (θ ∩ I) * strand b J (θ ∩ J)) := by
  have hIJ (i : ι) : i ∈ I → i ∉ J := fun h' => Finset.disjoint_left.mp h h'
  have e₁ : ((I ∪ J) \ θ) \ (I \ θ) = J \ θ := by
    ext i
    have := hIJ i
    simp only [mem_union, mem_sdiff]
    tauto
  have e₂ : θ \ (θ ∩ I) = θ ∩ J := by
    ext i
    have := hIJ i
    have := @hθ i
    simp only [mem_union] at this
    simp only [mem_inter, mem_sdiff]
    tauto
  have e₃ (L : Finset ι) : L \ (θ ∩ L) = L \ θ := by
    ext i
    simp only [mem_inter, mem_sdiff]
    tauto
  rw [strand, model_mul_apply, sum_eq_single (I \ θ), sum_eq_single (θ ∩ I), e₁, e₂, strand,
    strand, e₃, e₃]
  · intro ρ' hρ hne
    rw [ha (I \ θ) ρ' fun h' => hne ?_, zero_mul, mul_zero]
    ext i
    have h₁ := Finset.ext_iff.mp h' i
    have : i ∈ ρ' → i ∈ θ := fun h => mem_powerset.mp hρ h
    simp only [mem_union, mem_sdiff] at h₁
    simp only [mem_inter]
    tauto
  · exact fun h' => absurd (mem_powerset.mpr inter_subset_left) h'
  · intro α' hα hne
    refine Finset.sum_eq_zero fun ρ' hρ => ?_
    rw [ha α' ρ' fun h' => hne ?_, zero_mul, mul_zero]
    ext i
    have h₁ := Finset.ext_iff.mp h' i
    have h₂ : i ∈ ρ' → i ∈ θ := fun h => mem_powerset.mp hρ h
    have h₃ : i ∈ α' → i ∈ (I ∪ J) \ θ := fun h => mem_powerset.mp hα h
    simp only [mem_union, mem_sdiff] at h₁ h₃
    simp only [mem_sdiff]
    tauto
  · exact fun h' => absurd (mem_powerset.mpr (sdiff_subset_sdiff subset_union_left subset_rfl)) h'

/-- The part of a function for the set `I`, as an element of the model. -/
def strandProj (I : Finset ι) (a : KoszulModel ι R) : KoszulModel ι R := fun α ρ =>
  if α ∪ ρ = I then a α ρ else 0

theorem inStrand_strandProj (I : Finset ι) (a : KoszulModel ι R) : InStrand I (strandProj I a) :=
  fun _ _ h => ite_eq_right h

theorem sum_strandProj [Fintype ι] (a : KoszulModel ι R) : ∑ I, strandProj I a = a := by
  refine KoszulModel.ext fun α ρ => ?_
  have h : (∑ I, strandProj I a) α ρ = ∑ I, strandProj I a α ρ := by
    have h₁ : (∑ I, strandProj I a) α = ∑ I, strandProj I a α := TwistedAlgebra.sum_apply _ _ _
    rw [h₁]
    exact TwistedAlgebra.sum_apply _ _ _
  rw [h]
  exact (sum_ite_eq univ (α ∪ ρ) fun _ => a α ρ).trans (ite_eq_left (mem_univ _))

theorem modelD_strandProj_mem [Fintype ι] {F : Set (Finset ι)} (I : Finset ι)
    {a : KoszulModel ι R} (h : modelD a ∈ modelIdeal R F) :
    modelD (strandProj I a) ∈ modelIdeal R F := by
  intro α ρ hρ hd
  have key (i : ι) (hi : i ∈ ρ) : insert i α ∪ ρ.erase i = α ∪ ρ := by
    rw [insert_union, ← union_insert, insert_erase hi]
  rw [modelD_apply _ hd]
  by_cases hI : α ∪ ρ = I
  · rw [← h α ρ hρ hd, modelD_apply _ hd]
    exact sum_congr rfl fun i hi => congrArg _ (ite_eq_left ((key i hi).trans hI))
  · refine Finset.sum_eq_zero fun i hi => ?_
    have : strandProj I a (insert i α) (ρ.erase i) = 0 :=
      ite_eq_right fun h' => hI ((key i hi).symm.trans h')
    rw [this, mul_zero]

end Words

/-! ### Products of classes -/

variable {R : Type} [CommRing R] {ι : Type} [Fintype ι] [LinearOrder ι]
  {K : PreAbstractSimplicialComplex ι}

/-- **Products of the images of two strands** are the image of the product, up to a coboundary and
a cochain that vanishes on the small simplices. -/
theorem exists_modelMap_mul_sub {I J : Finset ι} (hIJ : Disjoint I J) {F : Set (Finset ι)}
    (hF : IsLowerSet F) {a b : KoszulModel ι R} (ha : InStrand I a) (hb : InStrand J b)
    (hab : modelD (a * b) ∈ modelIdeal R F) :
    ∃ e, modelMap R a * modelMap R b - modelMap R (a * b) - cochD e ∈ famVan R F := by
  have hnd : (I.sort (· ≤ ·) ++ J.sort (· ≤ ·)).Nodup := by
    refine List.nodup_append.mpr ⟨I.sort_nodup _, J.sort_nodup _, fun i hi j hj e => ?_⟩
    exact Finset.disjoint_left.mp hIJ ((Finset.mem_sort _).mp hi)
      (e ▸ (Finset.mem_sort _).mp hj)
  have hto : (I.sort (· ≤ ·) ++ J.sort (· ≤ ·)).toFinset = I ∪ J := by
    rw [List.toFinset_append, Finset.sort_toFinset, Finset.sort_toFinset]
  have hperm : (I.sort (· ≤ ·) ++ J.sort (· ≤ ·)).Perm ((I ∪ J).sort (· ≤ ·)) :=
    List.perm_of_nodup_nodup_toFinset_eq hnd ((I ∪ J).sort_nodup _)
      (by rw [hto, Finset.sort_toFinset])
  obtain ⟨h, h₁, -, h₃⟩ := (letters R ι).exists_homotopy_of_perm hperm hnd
  let c := strand (a * b) (I ∪ J)
  -- the product of the images is the sum over the words of the concatenated list
  have hprod : modelMap R a * modelMap R b = ∑ θ ∈ (I ∪ J).powerset,
      c θ • (letters R ι).word (I.sort (· ≤ ·) ++ J.sort (· ≤ ·)) θ := by
    rw [ha.modelMap_eq, hb.modelMap_eq, Finset.sum_mul_sum, ← sum_product']
    have hdis (i : ι) : i ∈ I → i ∉ J := fun h' => Finset.disjoint_left.mp hIJ h'
    refine Finset.sum_bij' (fun p _ => p.1 ∪ p.2) (fun θ _ => (θ ∩ I, θ ∩ J)) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      rw [mem_product, mem_powerset, mem_powerset] at hp
      exact mem_powerset.mpr (union_subset_union hp.1 hp.2)
    · intro θ _
      exact mem_product.mpr ⟨mem_powerset.mpr inter_subset_right,
        mem_powerset.mpr inter_subset_right⟩
    · rintro ⟨ρ, τ⟩ hp
      rw [mem_product, mem_powerset, mem_powerset] at hp
      refine Prod.ext ?_ ?_ <;> ext i <;> have := hdis i <;> have := @hp.1 i <;>
        have := @hp.2 i <;> simp only [mem_inter, mem_union] <;> tauto
    · intro θ hθ
      ext i
      have : i ∈ θ → i ∈ I ∪ J := fun h => mem_powerset.mp hθ h
      simp only [mem_union] at this
      simp only [mem_inter, mem_union]
      tauto
    · rintro ⟨ρ, τ⟩ hp
      rw [mem_product, mem_powerset, mem_powerset] at hp
      have e₁ : (ρ ∪ τ) ∩ I = ρ := by
        ext i
        have := hdis i
        have := @hp.1 i
        have := @hp.2 i
        simp only [mem_inter, mem_union]
        tauto
      have e₂ : (ρ ∪ τ) ∩ J = τ := by
        ext i
        have := hdis i
        have := @hp.1 i
        have := @hp.2 i
        simp only [mem_inter, mem_union]
        tauto
      have w₁ : sortedWord R I ρ = (letters R ι).word (I.sort (· ≤ ·)) (ρ ∪ τ) :=
        LetterSystem.word_congr _ fun i hi => by
          have := hdis i ((Finset.mem_sort _).mp hi)
          have := @hp.2 i
          simp only [mem_union]
          tauto
      have w₂ : sortedWord R J τ = (letters R ι).word (J.sort (· ≤ ·)) (ρ ∪ τ) :=
        LetterSystem.word_congr _ fun i hi => by
          have h₁ := hdis i
          have := (Finset.mem_sort _).mp hi
          have := @hp.1 i
          simp only [mem_union]
          tauto
      dsimp only [c]
      rw [strand_mul ha hIJ (union_subset_union hp.1 hp.2), e₁, e₂,
        LetterSystem.word_append _ hnd, Finset.sort_toFinset, Finset.sort_toFinset, w₁, w₂,
        smul_mul_smul_comm, smul_smul]
      congr 1
      linear_combination -(strand a I ρ * strand b J τ) *
        swapSign_mul_self R (I \ (ρ ∪ τ)) (J \ (ρ ∪ τ))
  refine ⟨∑ θ ∈ (I ∪ J).powerset, c θ • h θ, ?_⟩
  have hdiff : modelMap R a * modelMap R b - modelMap R (a * b) =
      cochD (∑ θ ∈ (I ∪ J).powerset, c θ • h θ) +
        ∑ θ ∈ (I ∪ J).powerset, strandDiff R (I ∪ J) c θ • h θ := by
    rw [hprod, (ha.mul hb).modelMap_eq, ← sum_smul_famDiff, map_sum, ← sum_sub_distrib,
      ← sum_add_distrib]
    refine sum_congr rfl fun θ _ => ?_
    have := h₁ θ
    rw [hto] at this
    rw [map_smul, ← smul_add, ← smul_sub]
    exact congrArg (c θ • ·) this
  rw [hdiff, add_sub_cancel_left]
  refine Submodule.sum_mem _ fun θ hθ => mem_famVan.mpr fun σ hσ => ?_
  rw [map_smul, ← modelD_strand _ (mem_powerset.mp hθ)]
  by_cases hθF : θ ∈ F
  · rw [strand, hab _ θ hθF sdiff_disjoint, zero_smul]
  · obtain ⟨i, hi, hi'⟩ := Finset.not_subset.mp fun h' => hθF (hF h' hσ)
    have hiL : i ∈ I.sort (· ≤ ·) ++ J.sort (· ≤ ·) := by
      rw [← List.mem_toFinset, hto]
      exact mem_powerset.mp hθ hi
    rw [openRes_eq_zero R hi' (h₃ i hiL θ hi), smul_zero]

omit [LinearOrder ι] in
/-- The inclusion of the moment-angle complex into the complement gives an isomorphism of the
cohomology rings. -/
theorem bijective_ringPull_complement : Function.Bijective (ringPull R
    (complementHomotopyEquiv K fun _ : ι => ℂ).toFun) :=
  bijective_cohomologyRingMap _ fun n => by
    have := (complementHomotopyEquiv K fun _ : ι => ℂ).isIso_singularCohomologyMap
      (ModuleCat.of R R) R (ModuleCat.of R R) n
    exact (asIso (TopCat.singularCohomologyMap (R := ModuleCat.of R R) (k := R)
      (M := ModuleCat.of R R) (TopCat.ofHom (complementHomotopyEquiv K fun _ : ι => ℂ).toFun)
        n)).toLinearEquiv.bijective

/-- Products of classes in the parts for intersecting sets are zero in the cohomology ring of the
complement. -/
theorem complement_mul_eq_zero {I J : Finset ι} (hIJ : ¬ Disjoint I J)
    {y z : CohomologyRing R (Complement K)} (hy : y ∈ cohomologyPart R (hReset K) I)
    (hz : z ∈ cohomologyPart R (hReset K) J) : y * z = 0 := by
  have hcomm (i : ι) : (resetOn (hReset K) {i}).comp
      (complementHomotopyEquiv K fun _ : ι => ℂ).toFun =
      (complementHomotopyEquiv K fun _ : ι => ℂ).toFun.comp
        (resetOn (resetClosed_momentAngleComplex K) {i}) := rfl
  apply bijective_ringPull_complement.1
  rw [map_mul, map_zero]
  exact mul_eq_zero_of_not_disjoint hIJ (ringPull_mem_cohomologyPart _ hcomm hy)
    (ringPull_mem_cohomologyPart _ hcomm hz)

theorem mul_mem_modelCocycles {a b : KoszulModel ι R} (ha : a ∈ modelCocycles R K)
    (hb : b ∈ modelCocycles R K) : a * b ∈ modelCocycles R K := by
  rw [mem_modelCocycles, modelD_mul]
  exact Submodule.add_mem _ (mul_mem_modelIdeal (isLowerSet_augFaces K) (Or.inl ha))
    (mul_mem_modelIdeal (isLowerSet_augFaces K) (Or.inr hb))

theorem represents_zero_of_mem {a : KoszulModel ι R} (ha : a ∈ modelIdeal R (augFaces K)) :
    Represents K a 0 := by
  refine ⟨0, map_zero _, map_zero (cohClassHom (R := R)), ?_⟩
  rw [zero_sub]
  exact Submodule.neg_mem _ (complRes_mem_iff.mpr (modelMap_mem_famVan (isLowerSet_augFaces K) ha))

theorem represents_mul_of_inStrand {I J : Finset ι} {a b : modelCocycles R K}
    (ha : InStrand I a.1) (hb : InStrand J b.1) :
    Represents K (a.1 * b.1) (modelClass R K a * modelClass R K b) := by
  by_cases hIJ : Disjoint I J
  · obtain ⟨y, hy, hyc, hya⟩ := represents_modelClass a
    obtain ⟨z, hz, hzc, hzb⟩ := represents_modelClass b
    obtain ⟨e, he⟩ := exists_modelMap_mul_sub hIJ (isLowerSet_augFaces K) ha hb
      (mul_mem_modelCocycles a.2 b.2)
    refine ⟨y * z - cochD (cochMap (complIncl K) e), ?_, ?_, ?_⟩
    · rw [map_sub, mul_cocycle hy hz, cochD_cochD, sub_zero]
    · rw [cohClass_sub (mul_cocycle hy hz) (cochD_cochD _),
        (cohClass_eq_zero_iff (cochD_cochD _)).mpr ⟨_, rfl⟩, sub_zero, cohClass_mul hy hz, hyc, hzc]
    · have h₁ := complRes_mem_iff.mpr he
      have h₂ := mul_mem_cochVan_left z hya
      have h₃ := mul_mem_cochVan_right (cochMap (complIncl K) (modelMap R a.1)) hzb
      have := Submodule.add_mem _ (Submodule.add_mem _ h₂ h₃) h₁
      rw [map_sub, map_sub, map_mul, cochMap_cochD] at this
      convert this using 1
      noncomm_ring
  · rw [complement_mul_eq_zero hIJ (modelClass_mem_cohomologyPart a ha)
      (modelClass_mem_cohomologyPart b hb)]
    exact represents_zero_of_mem (ha.mul_mem_of_not_disjoint hb hIJ _)

theorem Represents.sum {κ : Type*} (t : Finset κ) {a : κ → KoszulModel ι R}
    {c : κ → CohomologyRing R (Complement K)} (h : ∀ k ∈ t, Represents K (a k) (c k)) :
    Represents K (∑ k ∈ t, a k) (∑ k ∈ t, c k) := by
  classical
  induction t using Finset.induction_on with
  | empty => exact represents_zero_of_mem (Submodule.zero_mem _)
  | insert k t hk ih =>
    rw [sum_insert hk, sum_insert hk]
    exact (h k (mem_insert_self k t)).add (ih fun j hj => h j (mem_insert_of_mem hj))

/-- **The comparison map preserves products.** -/
theorem modelClass_mul (a b : modelCocycles R K) :
    modelClass R K ⟨a.1 * b.1, mul_mem_modelCocycles a.2 b.2⟩ =
      modelClass R K a * modelClass R K b := by
  refine modelClass_eq _ ?_
  let a' (I : Finset ι) : modelCocycles R K := ⟨strandProj I a.1, modelD_strandProj_mem I a.2⟩
  let b' (I : Finset ι) : modelCocycles R K := ⟨strandProj I b.1, modelD_strandProj_mem I b.2⟩
  have ha : a = ∑ I, a' I := Subtype.ext (by
    rw [AddSubmonoidClass.coe_finsetSum]
    exact (sum_strandProj a.1).symm)
  have hb : b = ∑ I, b' I := Subtype.ext (by
    rw [AddSubmonoidClass.coe_finsetSum]
    exact (sum_strandProj b.1).symm)
  have h := Represents.sum (K := K) univ fun I _ => Represents.sum (K := K) univ fun J _ =>
    represents_mul_of_inStrand (a := a' I) (b := b' J) (inStrand_strandProj I a.1)
      (inStrand_strandProj J b.1)
  have h₁ : ∑ I, ∑ J, (a' I).1 * (b' J).1 = a.1 * b.1 := by
    rw [← Finset.sum_mul_sum]
    exact congrArg₂ (· * ·) (sum_strandProj a.1) (sum_strandProj b.1)
  have h₂ : ∑ I, ∑ J, modelClass R K (a' I) * modelClass R K (b' J) =
      modelClass R K a * modelClass R K b := by
    rw [← Finset.sum_mul_sum, ← map_sum, ← map_sum, ← ha, ← hb]
  rwa [h₁, h₂] at h

/-- The comparison map preserves the unit. -/
theorem represents_one : Represents K (1 : KoszulModel ι R) 1 := by
  have h : InStrand ∅ (1 : KoszulModel ι R) := by
    intro α ρ h
    rw [ne_eq, union_eq_empty, not_and_or] at h
    rw [TwistedAlgebra.one_apply]
    rcases h with h | h
    · rw [ite_eq_right h]
      rfl
    · split_ifs
      · exact ite_eq_right h
      · rfl
  have h₁ : modelMap R (1 : KoszulModel ι R) = 1 := by
    rw [h.modelMap_eq, powerset_empty, sum_singleton, sortedWord, Finset.sort_empty,
      LetterSystem.word_nil]
    exact one_smul R _
  refine ⟨1, ?_, cohClass_one, ?_⟩
  · have := cochD_mul (1 : CochRing R (Complement K)) 1
    rw [map_one cochEps, one_mul, mul_one, one_mul] at this
    exact left_eq_add.mp this
  · rw [h₁, map_one, sub_self]
    exact Submodule.zero_mem _

end TopComb.MomentAngleTor
