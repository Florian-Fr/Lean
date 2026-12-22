module

public import TopComb.Cohomology.BorelBasics
public import TopComb.Cohomology.BorelVectorBundle
public import TopComb.Cohomology.LerayHirschProduct

/-!
# The Leray–Hirsch theorem for the Borel construction

Let `G` be a discrete group acting on a space `X`. The bundle `p_X : X_G = EG ×_G X → BG` is a
product over the image of every open set `W ⊆ EG` whose `G`-translates are pairwise disjoint (a
sheet of the covering `EG → BG`): `(e, x) ↦ [e, x]` is a homeomorphism from
`(W ∩ q⁻¹ S) × X` onto `p_X⁻¹ S` for every open `S ⊆ q(W)`, lying over the homeomorphism
`W ∩ q⁻¹ S ≅ S` (`TopComb.borelChartHomeomorph`, `TopComb.borelChartBaseHomeomorph`). Its fibre
inclusions `x ↦ [e, x]` are homotopic to `j : x ↦ [e₀, x]`, since `EG` is path connected. Hence, by
the Leray–Hirsch theorem for local products (`TopComb.bijective_absLerayHirsch_of_localProduct`):

* `TopComb.bijective_borelLerayHirsch`: **the Leray–Hirsch theorem for `X_G → BG`**, field
  coefficients: if `Hᵖ(X; k)` is finite dimensional in each degree and the classes
  `c p i ∈ Hᵖ_G(X; k)` restrict under `j^*` to a basis of `Hᵖ(X; k)`, then
  `∏_{p + q = m} ∏_{i} H^q(BG; k) ⟶ Hᵐ_G(X; k)`, `(a_{p,q,i}) ↦ ∑ p_X^*a_{p,q,i} ⌣ c p i`, is
  bijective in every degree.

This is T. tom Dieck, *Transformation Groups*, de Gruyter 1987, III.(1.14), p. 181, for discrete
`G`, single spaces and field coefficients. The book uses a model of `EG` with finite skeleta; here
the colimit over finite unions of sheets replaces them.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Set TopCat Topology
  AlgebraicTopology TauCeti

namespace TopComb

variable {G : Type} [Group G]

/-- Every point of `EG` lies in an open set whose `G`-translates are pairwise disjoint. -/
theorem exists_isOpen_sheet (e : universalGSpace G) :
    ∃ W : Set (universalGSpace G), IsOpen W ∧ e ∈ W ∧
      ∀ g : G, ((g • ·) '' W ∩ W).Nonempty → g = 1 := by
  obtain ⟨U, hU, hd⟩ := (isQuotientCoveringMap_classifyingSpaceProj G).disjoint e
  exact ⟨interior U, isOpen_interior, mem_interior_iff_mem_nhds.2 hU, fun g hg ↦
    hd g (hg.mono (inter_subset_inter (image_mono interior_subset) interior_subset))⟩

section Sheet

variable {W : Set (universalGSpace G)} (hd : ∀ g : G, ((g • ·) '' W ∩ W).Nonempty → g = 1)
include hd

theorem eq_one_of_smul_mem_sheet {a b : universalGSpace G} (ha : a ∈ W) (hb : b ∈ W) {g : G}
    (h : g • b = a) : g = 1 :=
  hd g ⟨a, ⟨b, hb, h⟩, ha⟩

theorem injOn_classifyingSpaceProj_sheet : InjOn (classifyingSpaceProj G) W := by
  intro a ha b hb hab
  obtain ⟨g, hg⟩ := ((isQuotientCoveringMap_classifyingSpaceProj G).apply_eq_iff_mem_orbit).1 hab
  have hg' : g • b = a := hg
  rw [eq_one_of_smul_mem_sheet hd ha hb hg', one_smul] at hg'
  exact hg'.symm

variable {X : Type} [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]
  {S : Set (classifyingSpace G)}

/-- The map `(W ∩ q⁻¹ S) × X → p_X⁻¹ S`, `(e, x) ↦ [e, x]`. -/
def borelChartFun (S : Set (classifyingSpace G)) :
    ↥(W ∩ classifyingSpaceProj G ⁻¹' S) × X → ↥(borelBaseProj G X ⁻¹' S) :=
  fun z ↦ ⟨borelMk G z.1.1 z.2, by simpa using z.1.2.2⟩

omit hd [ContinuousConstSMul G X] in
theorem continuous_borelChartFun : Continuous (borelChartFun (G := G) (X := X) (W := W) S) :=
  (continuous_quotient_mk'.comp ((continuous_subtype_val.comp continuous_fst).prodMk
    continuous_snd)).subtype_mk _

omit [ContinuousConstSMul G X] in
theorem bijective_borelChartFun (hS : S ⊆ classifyingSpaceProj G '' W) :
    Function.Bijective (borelChartFun (G := G) (X := X) (W := W) S) := by
  refine ⟨fun z z' hzz ↦ ?_, fun y ↦ ?_⟩
  · obtain ⟨g, hg₁, hg₂⟩ := borelMk_eq_borelMk_iff.1 (congrArg Subtype.val hzz)
    obtain rfl := eq_one_of_smul_mem_sheet hd z.1.2.1 z'.1.2.1 hg₁
    rw [one_smul] at hg₁ hg₂
    exact Prod.ext (Subtype.ext hg₁.symm) hg₂.symm
  · obtain ⟨⟨e, x⟩, he⟩ := borelMk_surjective y.1
    have hy : classifyingSpaceProj G e ∈ S := by
      have := y.2
      simp only [mem_preimage, ← he, borelBaseProj_mk] at this
      exact this
    obtain ⟨w, hw, hwe⟩ := hS hy
    obtain ⟨g, rfl⟩ := ((isQuotientCoveringMap_classifyingSpaceProj G).apply_eq_iff_mem_orbit).1
      hwe.symm
    refine ⟨(⟨w, hw, show classifyingSpaceProj G w ∈ S by rw [hwe]; exact hy⟩, g⁻¹ • x),
      Subtype.ext ?_⟩
    simp only [borelChartFun, ← he]
    rw [← borelMk_smul_left]

omit hd in
theorem isOpenMap_borelChartFun (hW : IsOpen W) (hSo : IsOpen S) :
    IsOpenMap (borelChartFun (G := G) (X := X) (W := W) S) := by
  have hA : IsOpen (W ∩ classifyingSpaceProj G ⁻¹' S) :=
    hW.inter (hSo.preimage (continuous_classifyingSpaceProj G))
  have h₁ : IsOpenMap (fun z : ↥(W ∩ classifyingSpaceProj G ⁻¹' S) × X ↦ (z.1.1, z.2)) :=
    hA.isOpenEmbedding_subtypeVal.isOpenMap.prodMap IsOpenMap.id
  have h₂ := ((isQuotientCoveringMap_borelMk G X).isOpenQuotientMap.isOpenMap).comp h₁
  exact h₂.codRestrict _

/-- **The product chart of `X_G → BG` over an open set inside a sheet**: `(e, x) ↦ [e, x]` is a
homeomorphism `(W ∩ q⁻¹ S) × X ≃ p_X⁻¹ S`. -/
def borelChartHomeomorph (hW : IsOpen W) (hSo : IsOpen S) (hS : S ⊆ classifyingSpaceProj G '' W) :
    ↥(W ∩ classifyingSpaceProj G ⁻¹' S) × X ≃ₜ ↥(borelBaseProj G X ⁻¹' S) :=
  (Equiv.ofBijective _ (bijective_borelChartFun hd hS)).toHomeomorphOfContinuousOpen
    continuous_borelChartFun (isOpenMap_borelChartFun hW hSo)

/-- The map `W ∩ q⁻¹ S → S` restricting `q`. -/
def borelChartBaseFun (S : Set (classifyingSpace G)) :
    ↥(W ∩ classifyingSpaceProj G ⁻¹' S) → ↥S :=
  fun x ↦ ⟨classifyingSpaceProj G x.1, x.2.2⟩

/-- The base of the product chart: `q` restricts to a homeomorphism `W ∩ q⁻¹ S ≃ S`. -/
def borelChartBaseHomeomorph (hW : IsOpen W) (hSo : IsOpen S)
    (hS : S ⊆ classifyingSpaceProj G '' W) :
    ↥(W ∩ classifyingSpaceProj G ⁻¹' S) ≃ₜ ↥S :=
  have hbij : Function.Bijective (borelChartBaseFun (W := W) S) :=
    ⟨fun x y hxy ↦ Subtype.ext (injOn_classifyingSpaceProj_sheet hd x.2.1 y.2.1
      (congrArg Subtype.val hxy)), fun s ↦ by
      obtain ⟨w, hw, hws⟩ := hS s.2
      exact ⟨⟨w, hw, show classifyingSpaceProj G w ∈ S by rw [hws]; exact s.2⟩,
        Subtype.ext hws⟩⟩
  have hA : IsOpen (W ∩ classifyingSpaceProj G ⁻¹' S) :=
    hW.inter (hSo.preimage (continuous_classifyingSpaceProj G))
  (Equiv.ofBijective _ hbij).toHomeomorphOfContinuousOpen
    (((continuous_classifyingSpaceProj G).comp continuous_subtype_val).subtype_mk _)
    (((isQuotientCoveringMap_classifyingSpaceProj G).isOpenQuotientMap.isOpenMap.comp
      hA.isOpenEmbedding_subtypeVal.isOpenMap).codRestrict _)

end Sheet

section LerayHirsch

variable {X : Type} [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]

/-- The fibre inclusion `x ↦ [e, x]` over `q(e)`. -/
def borelFiberInclAt (e : universalGSpace G) : C(X, borelSpace G X) :=
  ⟨fun x ↦ borelMk G e x, continuous_quotient_mk'.comp (continuous_const.prodMk continuous_id)⟩

omit [ContinuousConstSMul G X] in
/-- The fibre inclusions are homotopic to `j : x ↦ [e₀, x]`, since `EG` is path connected. -/
theorem borelFiberInclAt_homotopic (e : universalGSpace G) :
    (borelFiberInclAt (X := X) e).Homotopic (borelFiberIncl G X) := by
  have hpc : PathConnectedSpace (universalGSpace G) := inferInstance
  let γ : Path e (universalGSpaceBasepoint G) := (PathConnectedSpace.joined _ _).somePath
  exact ⟨{ toFun := fun tx ↦ borelMk G (γ tx.1) tx.2
           continuous_toFun := continuous_quotient_mk'.comp
             ((γ.continuous.comp continuous_fst).prodMk continuous_snd)
           map_zero_left := fun x ↦ by simp only [Path.source]; rfl
           map_one_left := fun x ↦ by simp [borelFiberIncl_apply] }⟩

omit [ContinuousConstSMul G X] in
theorem singularCohomologyMap_borelFiberInclAt (k : Type) [Field k] (e : universalGSpace G)
    (n : ℕ) :
    TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k) (M := ModuleCat.of k k)
      (ofHom (borelFiberInclAt (X := X) e)) n =
      TopCat.singularCohomologyMap (ofHom (borelFiberIncl G X)) n :=
  TopCat.Homotopy.congr_singularCohomologyMap (f := ofHom (borelFiberInclAt (X := X) e))
    (g := ofHom (borelFiberIncl G X)) (borelFiberInclAt_homotopic e).some _ k _ n

/-- **The Leray–Hirsch theorem for `X_G → BG`, field coefficients.** Let `G` be a discrete group
acting on `X`, `k` a field, `Hᵖ(X; k)` finite dimensional in each degree, and
`c p i ∈ Hᵖ_G(X; k)` finitely many classes in each degree whose restrictions `j^*(c p i)` to the
fibre `j : X → X_G`, `x ↦ [e₀, x]`, form a basis of `Hᵖ(X; k)`. Then the Leray–Hirsch map
`∏_{p + q = m} ∏_{i} H^q(BG; k) ⟶ Hᵐ_G(X; k)`, `(a_{p,q,i}) ↦ ∑ p_X^*a_{p,q,i} ⌣ c p i`, is
bijective in every degree. -/
theorem bijective_borelLerayHirsch (k : Type) [Field k] {ι : ℕ → Type} [∀ p, Fintype (ι p)]
    (c : ∀ p, ι p → (TopCat.of (borelSpace G X)).singularCohomology (ModuleCat.of k k) k
      (ModuleCat.of k k) p)
    (hX : ∀ p, Module.Finite k ((TopCat.of X).singularCohomology (ModuleCat.of k k) k
      (ModuleCat.of k k) p))
    (hc : ∀ p, LinearIndependent k
        (fun i ↦ TopCat.singularCohomologyMap (ofHom (borelFiberIncl G X)) p (c p i)) ∧
      ⊤ ≤ Submodule.span k
        (range fun i ↦ TopCat.singularCohomologyMap (ofHom (borelFiberIncl G X)) p (c p i)))
    (m : ℕ) :
    Function.Bijective (absLerayHirsch (ModuleCat.of k k) (TopCat.of (borelSpace G X))
      (ofHom (borelBaseProj G X)) c m) := by
  choose W hWo hWe hWd using exists_isOpen_sheet (G := G)
  refine bijective_absLerayHirsch_of_localProduct (ofHom (borelBaseProj G X)) (TopCat.of X) c hX
    (V := fun e ↦ classifyingSpaceProj G '' W e) (fun e ↦
      (isQuotientCoveringMap_classifyingSpaceProj G).isOpenQuotientMap.isOpenMap _ (hWo e))
    (eq_univ_of_forall fun b ↦ ?_) (fun S hSo hSV ↦ ?_) m
  · obtain ⟨e, rfl⟩ := (isQuotientCoveringMap_classifyingSpaceProj G).isOpenQuotientMap.surjective b
    exact mem_iUnion.2 ⟨e, e, hWe e, rfl⟩
  · obtain ⟨e, hSe⟩ := hSV
    let H := borelChartHomeomorph (X := X) (hWd e) (hWo e) hSo hSe
    let B := borelChartBaseHomeomorph (hWd e) (hWo e) hSo hSe
    refine ⟨TopCat.of ↥(W e ∩ classifyingSpaceProj G ⁻¹' S), (isoOfHomeo H).hom,
      (isoOfHomeo B).hom, inferInstance, inferInstance,
      TopCat.ext fun z ↦ Subtype.ext ?_, fun x p ↦ ?_⟩
    · show borelBaseProj G X (borelMk G z.1.1 z.2) = classifyingSpaceProj G z.1.1
      exact borelBaseProj_mk _ _
    have hx : prodFiberInclusion _ (TopCat.of X) x ≫ (isoOfHomeo H).hom ≫
        ofHom (ContinuousMap.subtypeVal _) = ofHom (borelFiberInclAt x.1) :=
      TopCat.ext fun y ↦ by
        rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, prodFiberInclusion_apply]
        rfl
    rw [hx, singularCohomologyMap_borelFiberInclAt]
    exact hc p

end LerayHirsch

section Tensor

open scoped TensorProduct

variable {X : Type} [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]
variable (G X) (k : Type) [Field k]

/-- The source of the tensor form of the Leray–Hirsch map in degree `n`:
`⨁_{p + q = n} Hᵖ(BG; k) ⊗ H^q(X; k)`. -/
abbrev BorelTensorSource (n : ℕ) : Type :=
  DirectSum {pq : ℕ × ℕ // pq.1 + pq.2 = n} fun pq ↦
    (TopCat.of (classifyingSpace G)).singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k)
      pq.1.1 ⊗[k] (TopCat.of X).singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) pq.1.2

/-- **The tensor form of the Leray–Hirsch map**
`⨁_{p + q = n} Hᵖ(BG; k) ⊗ H^q(X; k) → Hⁿ_G(X; k)`, `u ⊗ v ↦ p_X^*u ⌣ t(v)`, for linear maps
`t : H^q(X; k) → H^q_G(X; k)`. -/
def borelLerayHirschTensor
    (t : ∀ n, (TopCat.of X).singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) n →ₗ[k]
      borelCohomology G X (ModuleCat.of k k) k (ModuleCat.of k k) n) (n : ℕ) :
    BorelTensorSource G X k n →ₗ[k] borelCohomology G X (ModuleCat.of k k) k (ModuleCat.of k k) n :=
  DirectSum.toModule k _ _ fun pq ↦ TensorProduct.lift
    ((borelCupAction k (ModuleCat.of k k) pq.1.1 pq.1.2 n pq.2).compl₂ (t pq.1.2))

variable {G X k}

section Coordinates

/-- The coordinates of `⨁_{p + q = n} Hᵖ(BG) ⊗ H^q(X)` in a basis `b` of `H^*(X)`:
`u ⊗ v ↦ (b.repr v i • u)_i`. -/
def tensorCoord {ι : ℕ → Type} [∀ q, Fintype (ι q)] [∀ q, DecidableEq (ι q)]
    (b : ∀ q, Module.Basis (ι q) k ((TopCat.of X).singularCohomology (ModuleCat.of k k) k
      (ModuleCat.of k k) q)) (n : ℕ) :
    BorelTensorSource G X k n →ₗ[k]
      LHSource (ModuleCat.of k k) (ι := ι) (TopCat.of (classifyingSpace G)) n :=
  DirectSum.toModule k _ _ fun pq ↦ TensorProduct.lift (LinearMap.mk₂ k
    (fun u v ↦ ∑ i : ι pq.1.2, Pi.single
      (⟨⟨(pq.1.2, pq.1.1), by have := pq.2; simp only at this ⊢; omega⟩, i⟩ : LHIndex ι n)
      ((b pq.1.2).repr v i • u))
    (fun u u' v ↦ by simp only [smul_add, Pi.single_add, Finset.sum_add_distrib])
    (fun r u v ↦ by simp only [smul_comm _ r, Pi.single_smul, Finset.smul_sum])
    (fun u v v' ↦ by
      simp only [map_add, Finsupp.add_apply, add_smul, Pi.single_add, Finset.sum_add_distrib])
    (fun r u v ↦ by
      simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, mul_smul, Pi.single_smul,
        Finset.smul_sum]))

/-- The inverse of `TopComb.tensorCoord`: `(a_j) ↦ ∑ a_j ⊗ b_j`. -/
def tensorUncoord {ι : ℕ → Type} [∀ q, Fintype (ι q)] [∀ q, DecidableEq (ι q)]
    (b : ∀ q, Module.Basis (ι q) k ((TopCat.of X).singularCohomology (ModuleCat.of k k) k
      (ModuleCat.of k k) q)) (n : ℕ) :
    LHSource (ModuleCat.of k k) (ι := ι) (TopCat.of (classifyingSpace G)) n →ₗ[k]
      BorelTensorSource G X k n :=
  ∑ j : LHIndex ι n, DirectSum.lof k {pq : ℕ × ℕ // pq.1 + pq.2 = n} (fun pq ↦
    (TopCat.of (classifyingSpace G)).singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k)
      pq.1.1 ⊗[k] (TopCat.of X).singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k)
        pq.1.2) ⟨(j.1.1.2, j.1.1.1), j.add_eq⟩ ∘ₗ
    (TensorProduct.mk k _ _).flip (b j.1.1.1 j.2) ∘ₗ LinearMap.proj j

section CoordLemmas

variable {ι : ℕ → Type} [∀ q, Fintype (ι q)] [∀ q, DecidableEq (ι q)]
  (b : ∀ q, Module.Basis (ι q) k ((TopCat.of X).singularCohomology (ModuleCat.of k k) k
    (ModuleCat.of k k) q)) {n : ℕ}

omit [MulAction G X] [ContinuousConstSMul G X] in
theorem tensorCoord_lof (pq : {pq : ℕ × ℕ // pq.1 + pq.2 = n})
    (u : (TopCat.of (classifyingSpace G)).singularCohomology (ModuleCat.of k k) k
      (ModuleCat.of k k) pq.1.1)
    (v : (TopCat.of X).singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) pq.1.2) :
    tensorCoord b n (DirectSum.lof k _ (fun pq ↦
      (TopCat.of (classifyingSpace G)).singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k)
        pq.1.1 ⊗[k] (TopCat.of X).singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k)
          pq.1.2) pq (u ⊗ₜ v)) =
      ∑ i : ι pq.1.2, Pi.single
        (⟨⟨(pq.1.2, pq.1.1), by have := pq.2; simp only at this ⊢; omega⟩, i⟩ : LHIndex ι n)
        ((b pq.1.2).repr v i • u) := by
  rw [tensorCoord, DirectSum.toModule_lof, TensorProduct.lift.tmul, LinearMap.mk₂_apply]

omit [MulAction G X] [ContinuousConstSMul G X] in
theorem tensorUncoord_single (j : LHIndex ι n)
    (x : (TopCat.of (classifyingSpace G)).singularCohomology (ModuleCat.of k k) k
      (ModuleCat.of k k) j.1.1.2) :
    tensorUncoord b n (Pi.single j x) = DirectSum.lof k {pq : ℕ × ℕ // pq.1 + pq.2 = n}
      (fun pq ↦ (TopCat.of (classifyingSpace G)).singularCohomology (ModuleCat.of k k) k
        (ModuleCat.of k k) pq.1.1 ⊗[k] (TopCat.of X).singularCohomology (ModuleCat.of k k) k
          (ModuleCat.of k k) pq.1.2) ⟨(j.1.1.2, j.1.1.1), j.add_eq⟩
      (TensorProduct.mk k _ _ x (b j.1.1.1 j.2)) := by
  rw [tensorUncoord, LinearMap.sum_apply, Finset.sum_eq_single j (fun j' _ hj ↦ by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.proj_apply,
      Pi.single_eq_of_ne hj, map_zero, map_zero]) (by simp)]
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.proj_apply, Pi.single_eq_same]
  rfl

omit [MulAction G X] [ContinuousConstSMul G X] in
theorem tensorUncoord_comp_tensorCoord :
    tensorUncoord (G := G) b n ∘ₗ tensorCoord b n = LinearMap.id := by
  refine DirectSum.linearMap_ext k fun pq ↦ TensorProduct.ext' fun u v ↦ ?_
  obtain ⟨⟨p, q⟩, hpq⟩ := pq
  simp only [LinearMap.comp_apply, LinearMap.id_apply]
  rw [tensorCoord_lof, map_sum]
  simp only [tensorUncoord_single, TensorProduct.mk_apply]
  conv_rhs => rw [← (b q).sum_repr v, TensorProduct.tmul_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [TensorProduct.smul_tmul]

omit [MulAction G X] [ContinuousConstSMul G X] in
theorem tensorCoord_comp_tensorUncoord :
    tensorCoord (G := G) b n ∘ₗ tensorUncoord b n = LinearMap.id := by
  refine LinearMap.pi_ext fun j x ↦ ?_
  rw [LinearMap.comp_apply, tensorUncoord_single, TensorProduct.mk_apply, tensorCoord_lof,
    LinearMap.id_apply]
  obtain ⟨⟨⟨p, q⟩, hpq⟩, i⟩ := j
  simp only [Module.Basis.repr_self]
  rw [Finset.sum_eq_single i (fun i' _ hi ↦ by
    rw [Finsupp.single_eq_of_ne hi, zero_smul, Pi.single_zero]) (by simp)]
  rw [Finsupp.single_eq_same, one_smul]

omit [MulAction G X] [ContinuousConstSMul G X] in
theorem bijective_tensorCoord : Function.Bijective (tensorCoord (G := G) b n) :=
  ⟨Function.LeftInverse.injective (g := tensorUncoord b n)
      fun x ↦ LinearMap.congr_fun (tensorUncoord_comp_tensorCoord b) x,
    Function.RightInverse.surjective (g := tensorUncoord b n)
      fun y ↦ LinearMap.congr_fun (tensorCoord_comp_tensorUncoord b) y⟩

end CoordLemmas

end Coordinates

/-- **The Leray–Hirsch theorem for `X_G → BG` in tensor form**, field coefficients: if
`H^q(X; k)` is finite dimensional in each degree and `t` is a cohomology extension of the fibre
(`j^* ∘ t = id`), then `⨁_{p + q = n} Hᵖ(BG; k) ⊗ H^q(X; k) → Hⁿ_G(X; k)`,
`u ⊗ v ↦ p_X^*u ⌣ t(v)`, is bijective in every degree. -/
theorem bijective_borelLerayHirschTensor
    (t : ∀ n, (TopCat.of X).singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) n →ₗ[k]
      borelCohomology G X (ModuleCat.of k k) k (ModuleCat.of k k) n)
    (ht : ∀ n v, TopCat.singularCohomologyMap (ofHom (borelFiberIncl G X)) n (t n v) = v)
    (hX : ∀ q, Module.Finite k ((TopCat.of X).singularCohomology (ModuleCat.of k k) k
      (ModuleCat.of k k) q)) (n : ℕ) :
    Function.Bijective (borelLerayHirschTensor G X k t n) := by
  classical
  let ι : ℕ → Type := fun q ↦ Fin (Module.finrank k ((TopCat.of X).singularCohomology
    (ModuleCat.of k k) k (ModuleCat.of k k) q))
  let b : ∀ q, Module.Basis (ι q) k ((TopCat.of X).singularCohomology (ModuleCat.of k k) k
      (ModuleCat.of k k) q) := fun q ↦ haveI := hX q; Module.finBasis k _
  let c : ∀ p, ι p → (TopCat.of (borelSpace G X)).singularCohomology (ModuleCat.of k k) k
      (ModuleCat.of k k) p := fun p i ↦ t p (b p i)
  have hcj : ∀ p i, TopCat.singularCohomologyMap (ofHom (borelFiberIncl G X)) p (c p i) = b p i :=
    fun p i ↦ ht p (b p i)
  have hΨ := bijective_borelLerayHirsch k c hX (fun p ↦ by
    simp only [hcj]
    exact ⟨(b p).linearIndependent, (b p).span_eq.ge⟩) n
  have hunit : (ρ_ (ModuleCat.of k k)).hom = (λ_ (ModuleCat.of k k)).hom :=
    (unitors_equal (C := ModuleCat.{0} k)).symm
  have hgen (pq : {pq : ℕ × ℕ // pq.1 + pq.2 = n}) u v :
      borelLerayHirschTensor G X k t n (DirectSum.lof k _ (fun pq ↦
        (TopCat.of (classifyingSpace G)).singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k)
          pq.1.1 ⊗[k] (TopCat.of X).singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k)
            pq.1.2) pq (u ⊗ₜ v)) =
        absLerayHirsch (ModuleCat.of k k) (TopCat.of (borelSpace G X)) (ofHom (borelBaseProj G X))
          c n (tensorCoord (G := G) b n (DirectSum.lof k _ (fun pq ↦
            (TopCat.of (classifyingSpace G)).singularCohomology (ModuleCat.of k k) k
              (ModuleCat.of k k) pq.1.1 ⊗[k] (TopCat.of X).singularCohomology (ModuleCat.of k k) k
                (ModuleCat.of k k) pq.1.2) pq (u ⊗ₜ v))) := by
    obtain ⟨⟨p, q⟩, hpq⟩ := pq
    rw [tensorCoord_lof, map_sum]
    simp only [absLerayHirsch_single]
    rw [borelLerayHirschTensor, DirectSum.toModule_lof, TensorProduct.lift.tmul,
      LinearMap.compl₂_apply]
    conv_lhs => rw [← (b q).sum_repr v]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, map_smul, map_smul, LinearMap.map_smul₂, borelCupAction_apply, hunit,
      borelBaseCohomologyPullback_def]
    rfl
  have hall (x : BorelTensorSource G X k n) : borelLerayHirschTensor G X k t n x =
      absLerayHirsch (ModuleCat.of k k) (TopCat.of (borelSpace G X)) (ofHom (borelBaseProj G X))
        c n (tensorCoord (G := G) b n x) := by
    induction x using DirectSum.induction_on with
    | zero => simp only [map_zero]; rfl
    | of pq y =>
      induction y using TensorProduct.inductionOn with
      | tmul u v => exact hgen pq u v
      | add y y' hy hy' => simp only [map_add, hy, hy']; rfl
    | add x x' hx hx' => simp only [map_add, hx, hx']; rfl
  have hc := bijective_tensorCoord (G := G) b (n := n)
  refine ⟨fun x y hxy ↦ hc.1 (hΨ.1 ?_), fun z ↦ ?_⟩
  · rw [← hall, ← hall]
    exact hxy
  · obtain ⟨a, ha⟩ := hΨ.2 z
    obtain ⟨x, rfl⟩ := hc.2 a
    exact ⟨x, (hall x).trans ha⟩

end Tensor

end TopComb
