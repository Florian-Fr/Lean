module

public import TopComb.MomentAngleRing.Multigrading
public import TopComb.KunnethProducts.Kunneth

/-!
# Products of parts for disjoint sets of coordinates

Let `P ⊆ Q` be subspaces of a product `∏ X i` that are closed under replacing coordinates by the
base points `a i`, and let `I` and `J` be disjoint sets of coordinates. If `P` and `Q` have the same
sections for `I` and for `J`, then the classes of the parts of `H*(P)` for `I` and for `J` extend
to `Q`, so that their products are restrictions of classes of the part of `H*(Q)` for `I ∪ J`. If
the section `Q_{I ∪ J}` is the product `Q_I × Q_J`, then, over a field and under a finiteness
condition, every class of the part for `I ∪ J` of `H*(Q)` is a sum of products. In this way the
product of the parts of `H*(P)` for `I` and `J` is the image of a restriction map.

## Main statements

* `TopComb.MomentAngleRing.map_cohomologyPart_inclusion`: extension of classes.
* `TopComb.MomentAngleRing.mul_mem_map_cohomologyPart`: products are restrictions, over any ring.
* `TopComb.MomentAngleRing.cohomologyPart_mul_cohomologyPart`: over a field the product of the
  parts for `I` and `J` is the part for `I ∪ J`, if `Q_{I ∪ J} = Q_I × Q_J`.
* `TopComb.MomentAngleRing.injective_crossMap`: the cross product over a field is injective.
* `TopComb.MomentAngleRing.mul_ne_zero_of_mem_cohomologyPart`: products of nonzero classes of the
  two parts are nonzero in this case.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory TauCeti TopComb.PolyhedralProducts Module TensorProduct

namespace TopComb.MomentAngleRing

variable {ι : Type} [DecidableEq ι] [Fintype ι] {X : ι → Type} [∀ i, TopologicalSpace (X i)]
  {a : ∀ i, X i} {P Q : Set (∀ i, X i)} {hP : ResetClosed a P} {hQ : ResetClosed a Q}
  {I J : Finset ι}

section Ring

variable {R : Type} [CommRing R]

/-- The map `Q → P` that replaces the coordinates outside `I` by the base points. -/
def foldMap (hI : ∀ x ∈ Q, Iᶜ.piecewise a x ∈ P) : C(Q, P) :=
  ⟨fun x => ⟨Iᶜ.piecewise a x.1, hI _ x.2⟩, (continuous_piecewise_val a Q Iᶜ).subtype_mk _⟩

/-- **Extension of classes.** If `P ⊆ Q` have the same section for `I`, then the restriction maps
the part of `H*(Q)` for `I` onto the part of `H*(P)` for `I`. -/
theorem map_cohomologyPart_inclusion (h : P ⊆ Q) (hI : ∀ x ∈ Q, Iᶜ.piecewise a x ∈ P) :
    (cohomologyPart R hQ I).map (ringPull R (ContinuousMap.inclusion h)).toLinearMap =
      cohomologyPart R hP I := by
  refine le_antisymm ?_ fun z hz => ?_
  · rintro _ ⟨w, hw, rfl⟩
    exact ringPull_mem_cohomologyPart (ContinuousMap.inclusion h) (fun _ => rfl) hw
  · refine ⟨ringPull R (foldMap hI) z, ringPull_mem_cohomologyPart (foldMap hI) (fun i => ?_) hz,
      ?_⟩
    · refine ContinuousMap.ext fun x => Subtype.ext ?_
      exact congrArg (fun x : Q => x.1) (ContinuousMap.congr_fun
        ((resetOn_comp hQ {i} Iᶜ).trans ((congrArg (resetOn hQ) (Finset.union_comm _ _)).trans
          (resetOn_comp hQ Iᶜ {i}).symm)) x)
    · refine (ringPull_comp R (foldMap hI) (ContinuousMap.inclusion h) z).symm.trans ?_
      exact ringPull_resetOn_of_mem hz disjoint_compl_left

/-- **Products are restrictions.** If `P ⊆ Q` have the same sections for `I` and for `J`, then the
products of classes of the parts of `H*(P)` for `I` and `J` are restrictions of classes of the part
of `H*(Q)` for `I ∪ J`. The coefficients are any commutative ring. -/
theorem mul_mem_map_cohomologyPart (h : P ⊆ Q) (hI : ∀ x ∈ Q, Iᶜ.piecewise a x ∈ P)
    (hJ : ∀ x ∈ Q, Jᶜ.piecewise a x ∈ P) {y z : CohomologyRing R (TopCat.of P)}
    (hy : y ∈ cohomologyPart R hP I) (hz : z ∈ cohomologyPart R hP J) :
    y * z ∈ (cohomologyPart R hQ (I ∪ J)).map
      (ringPull R (ContinuousMap.inclusion h)).toLinearMap := by
  rw [← map_cohomologyPart_inclusion (hQ := hQ) h hI] at hy
  rw [← map_cohomologyPart_inclusion (hQ := hQ) h hJ] at hz
  obtain ⟨y, hy, rfl⟩ := hy
  obtain ⟨z, hz, rfl⟩ := hz
  exact ⟨y * z, mul_mem_cohomologyPart hy hz, map_mul (ringPull R _) y z⟩

/-- The classes that come from the section for `I` are sums of classes of the parts for the subsets
of `I`. -/
theorem range_ringPull_sectionProjection_le :
    LinearMap.range (ringPull R (sectionProjection hQ I)).toLinearMap ≤
      ⨆ A : {A : Finset ι // A ⊆ I}, cohomologyPart R hQ A.1 := by
  have h := (isInternal_cohomologyPart R (resetClosed_coordinateSection hQ I)).submodule_iSup_eq_top
  rw [LinearMap.range_eq_map, ← h, Submodule.map_iSup]
  refine iSup_le fun A => le_trans ?_ (le_iSup _
    ⟨A.map (Function.Embedding.subtype _), Finset.map_subtype_subset A⟩)
  rintro _ ⟨w, hw, rfl⟩
  rw [SetLike.mem_coe, mem_cohomologyPart] at hw
  refine mem_cohomologyPart.mpr ⟨fun i hi => ?_, fun i hi => ?_⟩
  · obtain ⟨i, hi', rfl⟩ := Finset.mem_map.mp
      (show i ∈ A.map (Function.Embedding.subtype _) from hi)
    refine (ringPull_comp R _ _ w).symm.trans ?_
    refine (congrArg (fun f => ringPull R f w)
      (sectionProjection_comp_resetOn (hP := hQ) i)).trans ?_
    rw [ringPull_comp, hw.1 i hi', map_zero]
  · refine (ringPull_comp R _ _ w).symm.trans ?_
    by_cases hI : i ∈ I
    · refine (congrArg (fun f => ringPull R f w)
        (sectionProjection_comp_resetOn (hP := hQ) ⟨i, hI⟩)).trans ?_
      rw [ringPull_comp, hw.2 ⟨i, hI⟩ fun h => hi (Finset.mem_map.mpr ⟨_, h, rfl⟩)]
      rfl
    · rw [sectionProjection_comp_resetOn_of_notMem hI]
      rfl

/-! ### The section of a product -/

/-- The point of `Q_{I ∪ J}` with given coordinates in the disjoint sets `I` and `J`. -/
def glueSections (hIJ : Disjoint I J)
    (hG : ∀ x, Iᶜ.piecewise a x ∈ Q → Jᶜ.piecewise a x ∈ Q → (I ∪ J)ᶜ.piecewise a x ∈ Q) :
    C(coordinateSection a Q I × coordinateSection a Q J, coordinateSection a Q (I ∪ J)) where
  toFun p := ⟨fun i => if h : i.1 ∈ I then p.1.1 ⟨i.1, h⟩ else
      p.2.1 ⟨i.1, (Finset.mem_union.mp i.2).resolve_left h⟩, by
    have h := hG (fun i => if h : i ∈ I then p.1.1 ⟨i, h⟩ else if h : i ∈ J then p.2.1 ⟨i, h⟩
      else a i) (by
        refine (congrArg (· ∈ Q) (funext fun i => ?_)).mpr p.1.2
        by_cases h : i ∈ I <;> simp [Finset.piecewise, h]) (by
        refine (congrArg (· ∈ Q) (funext fun i => ?_)).mpr p.2.2
        by_cases h : i ∈ J
        · simp [Finset.piecewise, h, Finset.disjoint_right.mp hIJ h]
        · simp [Finset.piecewise, h])
    refine (congrArg (· ∈ Q) (funext fun i => ?_)).mpr h
    by_cases h : i ∈ I <;> by_cases h' : i ∈ J <;> simp [Finset.piecewise, h, h']⟩
  continuous_toFun := by
    refine (continuous_pi fun i => ?_).subtype_mk _
    by_cases h : i.1 ∈ I
    · simp only [h, dite_true]
      exact (continuous_apply _).comp (continuous_subtype_val.comp continuous_fst)
    · simp only [h, dite_false]
      exact (continuous_apply _).comp (continuous_subtype_val.comp continuous_snd)

variable (hQ) in
/-- **The section for `I ∪ J` is a product** of the sections for the disjoint sets `I` and `J`, if
the points can be glued. -/
def sectionProdHomeomorph (hIJ : Disjoint I J)
    (hG : ∀ x, Iᶜ.piecewise a x ∈ Q → Jᶜ.piecewise a x ∈ Q → (I ∪ J)ᶜ.piecewise a x ∈ Q) :
    coordinateSection a Q (I ∪ J) ≃ₜ coordinateSection a Q I × coordinateSection a Q J where
  toFun := sectionToProd hQ I J
  invFun := glueSections hIJ hG
  left_inv x := Subtype.ext (funext fun i => by
    by_cases h : i.1 ∈ I
    · refine (dite_eq_left h).trans ?_
      exact dite_eq_left i.2
    · refine (dite_eq_right h).trans ?_
      exact dite_eq_left i.2)
  right_inv p := by
    refine Prod.ext (Subtype.ext (funext fun i => ?_)) (Subtype.ext (funext fun i => ?_))
    · refine (dite_eq_left (Finset.mem_union_left J i.2)).trans ?_
      exact dite_eq_left i.2
    · refine (dite_eq_left (Finset.mem_union_right I i.2)).trans ?_
      exact dite_eq_right (Finset.disjoint_right.mp hIJ i.2)
  continuous_toFun := (sectionToProd hQ I J).continuous
  continuous_invFun := (glueSections hIJ hG).continuous

theorem glueSections_comp_sectionToProd (hIJ : Disjoint I J)
    (hG : ∀ x, Iᶜ.piecewise a x ∈ Q → Jᶜ.piecewise a x ∈ Q → (I ∪ J)ᶜ.piecewise a x ∈ Q) :
    (glueSections hIJ hG).comp (sectionToProd hQ I J) = .id _ :=
  ContinuousMap.ext (sectionProdHomeomorph hQ hIJ hG).symm_apply_apply

theorem sectionToProd_comp_glueSections (hIJ : Disjoint I J)
    (hG : ∀ x, Iᶜ.piecewise a x ∈ Q → Jᶜ.piecewise a x ∈ Q → (I ∪ J)ᶜ.piecewise a x ∈ Q) :
    (sectionToProd hQ I J).comp (glueSections hIJ hG) = .id _ :=
  ContinuousMap.ext (sectionProdHomeomorph hQ hIJ hG).apply_symm_apply

end Ring

/-! ### Coefficients in a field -/

section Field

variable {F : Type} [Field F]

/-- The Künneth theorem for two factors in terms of submodules: every class of `Y × Z` is a sum of
products of classes of the two factors. -/
theorem range_ringPull_fst_mul_range_ringPull_snd {Y Z : Type} [TopologicalSpace Y]
    [TopologicalSpace Z] (hZ : ∀ p, Module.Finite F (CohomologyGroup F (TopCat.of Z) p)) :
    LinearMap.range (ringPull F (ContinuousMap.fst : C(Y × Z, Y))).toLinearMap *
      LinearMap.range (ringPull F (ContinuousMap.snd : C(Y × Z, Z))).toLinearMap = ⊤ := by
  obtain ⟨B, hB⟩ := exists_basis_cohomologyRing_prod hZ
    (Basis.ofVectorSpace F (CohomologyRing F (TopCat.of Y)))
      (Basis.ofVectorSpace F (CohomologyRing F (TopCat.of Z)))
  rw [eq_top_iff, ← B.span_eq, Submodule.span_le]
  rintro _ ⟨⟨i, j⟩, rfl⟩
  rw [hB]
  exact Submodule.mul_mem_mul ⟨_, rfl⟩ ⟨_, rfl⟩

section Cross

variable (F) (Y Z : Type) [TopologicalSpace Y] [TopologicalSpace Z]

/-- The cross product on the tensor product of the cohomology rings. -/
def crossMap : CohomologyRing F (TopCat.of Y) ⊗[F] CohomologyRing F (TopCat.of Z) →ₗ[F]
    CohomologyRing F (TopCat.of (Y × Z)) :=
  TensorProduct.lift ((LinearMap.mul F _).compl₁₂
    (ringPull F (ContinuousMap.fst : C(Y × Z, Y))).toLinearMap
      (ringPull F (ContinuousMap.snd : C(Y × Z, Z))).toLinearMap)

variable {Y Z}

theorem crossMap_tmul (y : CohomologyRing F (TopCat.of Y)) (z : CohomologyRing F (TopCat.of Z)) :
    crossMap F Y Z (y ⊗ₜ z) = ringPull F (ContinuousMap.fst : C(Y × Z, Y)) y *
      ringPull F (ContinuousMap.snd : C(Y × Z, Z)) z := rfl

/-- The Künneth theorem: the cross product is injective. -/
theorem injective_crossMap (hZ : ∀ p, Module.Finite F (CohomologyGroup F (TopCat.of Z) p)) :
    Function.Injective (crossMap F Y Z) := by
  let b := Basis.ofVectorSpace F (CohomologyRing F (TopCat.of Y))
  let b' := Basis.ofVectorSpace F (CohomologyRing F (TopCat.of Z))
  obtain ⟨B, hB⟩ := exists_basis_cohomologyRing_prod hZ b b'
  let f := (b.tensorProduct b').equiv B (Equiv.refl _)
  have hf : f.toLinearMap = crossMap F Y Z := by
    refine (b.tensorProduct b').ext fun ⟨i, j⟩ => ?_
    refine ((b.tensorProduct b').equiv_apply (i, j) B (Equiv.refl _)).trans ((hB i j).trans ?_)
    rw [Basis.tensorProduct_apply]
    rfl
  rw [← hf]
  exact f.injective

end Cross

/-- Over a field the cross product of two nonzero classes is nonzero. -/
theorem cross_ne_zero {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    (hZ : ∀ p, Module.Finite F (CohomologyGroup F (TopCat.of Z) p))
    {y : CohomologyRing F (TopCat.of Y)} {z : CohomologyRing F (TopCat.of Z)} (hy : y ≠ 0)
    (hz : z ≠ 0) : ringPull F (ContinuousMap.fst : C(Y × Z, Y)) y *
      ringPull F (ContinuousMap.snd : C(Y × Z, Z)) z ≠ 0 := by
  let b := Basis.ofVectorSpace F (CohomologyRing F (TopCat.of Y))
  let b' := Basis.ofVectorSpace F (CohomologyRing F (TopCat.of Z))
  rw [← crossMap_tmul, Ne, map_eq_zero_iff _ (injective_crossMap F hZ)]
  intro h₀
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp fun h' => hy (b.repr.map_eq_zero_iff.mp h')
  obtain ⟨j, hj⟩ := Finsupp.ne_iff.mp fun h' => hz (b'.repr.map_eq_zero_iff.mp h')
  have h₁ := Basis.tensorProduct_repr_tmul_apply b b' y z i j
  rw [h₀, map_zero, smul_eq_mul] at h₁
  exact mul_ne_zero hj hi h₁.symm

/-- The restriction of a class of `Q_I × Q_J` to `Q` is a sum of products of classes that come from
`Q_I` and from `Q_J`. -/
theorem ringPull_sectionToProd_mem
    (hfin : ∀ p, Module.Finite F (CohomologyGroup F (TopCat.of (coordinateSection a Q J)) p))
    (w : CohomologyRing F (TopCat.of (coordinateSection a Q I × coordinateSection a Q J))) :
    ringPull F (sectionProjection hQ (I ∪ J)) (ringPull F (sectionToProd hQ I J) w) ∈
      LinearMap.range (ringPull F (sectionProjection hQ I)).toLinearMap *
        LinearMap.range (ringPull F (sectionProjection hQ J)).toLinearMap := by
  let g : CohomologyRing F (TopCat.of (coordinateSection a Q I × coordinateSection a Q J)) →ₗ[F]
      CohomologyRing F (TopCat.of Q) := (ringPull F (sectionProjection hQ (I ∪ J))).toLinearMap ∘ₗ
    (ringPull F (sectionToProd hQ I J)).toLinearMap
  have hg : ⊤ ≤ (LinearMap.range (ringPull F (sectionProjection hQ I)).toLinearMap *
      LinearMap.range (ringPull F (sectionProjection hQ J)).toLinearMap).comap g := by
    rw [← range_ringPull_fst_mul_range_ringPull_snd hfin, Submodule.mul_le]
    rintro _ ⟨y, rfl⟩ _ ⟨z, rfl⟩
    have h := Submodule.mul_mem_mul (LinearMap.mem_range_self
      (ringPull F (sectionProjection hQ I)).toLinearMap y) (LinearMap.mem_range_self
        (ringPull F (sectionProjection hQ J)).toLinearMap z)
    exact Eq.mp (congrArg (· ∈ LinearMap.range (ringPull F (sectionProjection hQ I)).toLinearMap *
      LinearMap.range (ringPull F (sectionProjection hQ J)).toLinearMap) (pull_mul_pull_eq y z)) h
  exact hg (Submodule.mem_top (x := w))

variable (hIJ : Disjoint I J)
  (hG : ∀ x, Iᶜ.piecewise a x ∈ Q → Jᶜ.piecewise a x ∈ Q → (I ∪ J)ᶜ.piecewise a x ∈ Q)
  (hfin : ∀ p, Module.Finite F (CohomologyGroup F (TopCat.of (coordinateSection a Q J)) p))

include hIJ hG hfin

/-- **The product of the parts for disjoint sets**: over a field, if the section for `I ∪ J` is the
product of the sections for `I` and `J`, then the part for `I ∪ J` consists of the sums of products
of classes of the parts for `I` and `J`. -/
theorem cohomologyPart_mul_cohomologyPart :
    cohomologyPart F hQ I * cohomologyPart F hQ J = cohomologyPart F hQ (I ∪ J) := by
  have hle (A B : Finset ι) :
      cohomologyPart F hQ A * cohomologyPart F hQ B ≤ cohomologyPart F hQ (A ∪ B) :=
    Submodule.mul_le.mpr fun _ hy _ hz => mul_mem_cohomologyPart hy hz
  refine le_antisymm (hle I J) fun w hw => ?_
  let w' := ringPull F (glueSections hIJ hG) (ringPull F (sectionInclusion a Q (I ∪ J)) w)
  have hw' : w = ringPull F (sectionProjection hQ (I ∪ J))
      (ringPull F (sectionToProd hQ I J) w') := by
    have h₁ : ringPull F (sectionToProd hQ I J) w' =
        ringPull F (sectionInclusion a Q (I ∪ J)) w := by
      rw [← ringPull_comp, glueSections_comp_sectionToProd, ringPull_id]
    rw [h₁, ← ringPull_comp, sectionInclusion_comp_sectionProjection]
    exact (ringPull_resetOn_of_mem hw disjoint_compl_left).symm
  have h₂ : w ∈ LinearMap.range (ringPull F (sectionProjection hQ I)).toLinearMap *
      LinearMap.range (ringPull F (sectionProjection hQ J)).toLinearMap := by
    rw [hw']
    exact ringPull_sectionToProd_mem hfin w'
  have h₄ := mul_le_mul' (range_ringPull_sectionProjection_le (R := F) (hQ := hQ) (I := I))
    (range_ringPull_sectionProjection_le (R := F) (hQ := hQ) (I := J)) h₂
  have h₅ : (⨆ A : {A : Finset ι // A ⊆ I}, cohomologyPart F hQ A.1) *
      (⨆ B : {B : Finset ι // B ⊆ J}, cohomologyPart F hQ B.1) ≤
        cohomologyPart F hQ I * cohomologyPart F hQ J ⊔
          ⨆ (T : Finset ι) (_ : T ≠ I ∪ J), cohomologyPart F hQ T := by
    rw [Submodule.iSup_mul]
    refine iSup_le fun A => ?_
    rw [Submodule.mul_iSup]
    refine iSup_le fun B => ?_
    by_cases hAB : A.1 ∪ B.1 = I ∪ J
    · have hA : A.1 = I := Finset.Subset.antisymm A.2 fun i hi =>
        (Finset.mem_union.mp (hAB ▸ Finset.mem_union_left J hi : i ∈ A.1 ∪ B.1)).resolve_right
          fun h => Finset.disjoint_left.mp hIJ hi (B.2 h)
      have hB : B.1 = J := Finset.Subset.antisymm B.2 fun i hi =>
        (Finset.mem_union.mp (hAB ▸ Finset.mem_union_right I hi : i ∈ A.1 ∪ B.1)).resolve_left
          fun h => Finset.disjoint_left.mp hIJ (A.2 h) hi
      rw [hA, hB]
      exact le_sup_left
    · exact (hle _ _).trans (le_sup_of_le_right (le_iSup₂_of_le _ hAB le_rfl))
  obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp (h₅ h₄)
  have hv' : v ∈ cohomologyPart F hQ (I ∪ J) := by
    rw [← sub_eq_of_eq_add' huv.symm]
    exact sub_mem hw (hle I J hu)
  have := (Submodule.disjoint_def.mp ((isInternal_cohomologyPart F hQ).submodule_iSupIndep
    (I ∪ J))) v hv' hv
  rw [← huv, this, add_zero]
  exact hu

/-- Over a field, if the section for `I ∪ J` is the product of the sections for `I` and `J`, then
the products of nonzero classes of the parts for `I` and `J` are nonzero. -/
theorem mul_ne_zero_of_mem_cohomologyPart {y z : CohomologyRing F (TopCat.of Q)}
    (hy : y ∈ cohomologyPart F hQ I) (hz : z ∈ cohomologyPart F hQ J) (hy₀ : y ≠ 0) (hz₀ : z ≠ 0) :
    y * z ≠ 0 := by
  have h (T : Finset ι) {w : CohomologyRing F (TopCat.of Q)} (hw : w ∈ cohomologyPart F hQ T) :
      ringPull F (sectionProjection hQ T) (ringPull F (sectionInclusion a Q T) w) = w := by
    rw [← ringPull_comp, sectionInclusion_comp_sectionProjection]
    exact ringPull_resetOn_of_mem hw disjoint_compl_left
  have hy₁ : ringPull F (sectionInclusion a Q I) y ≠ 0 := fun h' => hy₀ (by
    rw [← h I hy, h', map_zero])
  have hz₁ : ringPull F (sectionInclusion a Q J) z ≠ 0 := fun h' => hz₀ (by
    rw [← h J hz, h', map_zero])
  rw [← h I hy, ← h J hz, pull_mul_pull_eq]
  intro h₀
  have h₁ := congrArg (ringPull F (sectionInclusion a Q (I ∪ J))) h₀
  rw [map_zero, ← ringPull_comp, sectionProjection_comp_sectionInclusion, ringPull_id] at h₁
  refine cross_ne_zero hfin hy₁ hz₁ ?_
  have h₂ := congrArg (ringPull F (glueSections hIJ hG)) h₁
  rwa [map_zero, ← ringPull_comp, sectionToProd_comp_glueSections, ringPull_id] at h₂

end Field

end TopComb.MomentAngleRing
