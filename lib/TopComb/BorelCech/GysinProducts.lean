module

public import TopComb.BorelCech.GysinFree
public import TopComb.BorelCech.Products
public import TopComb.CechBorel.CupCommutative
public import TopComb.CechBorel.TrivialGroup

/-!
# Products in the Gysin sequence of a free action

* `BorelCech.cechCup_comm`, `BorelCech.cup_comm`: graded commutativity of the products of Čech
  cohomology and of the cohomology of associated spaces.
* `BorelCech.FreeGysin.boundary_cup`: `∂(x ∪ π^*b) = ∂x ∪ b` for the boundary map `∂` of the Gysin
  sequence of a free action and a class `b` of the orbit space.
* `BorelCech.FreeGysin.boundary_pullback_cup`: `∂(π^*b ∪ x) = (−1)^{|b|} b ∪ ∂x`, for an even
  degree `d` of the Thom class.
* `BorelCech.FreeGysin.boundary_naturality`: naturality for equivariant maps.

Compare Bredon, *Introduction to Compact Transformation Groups*, p. 162.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory Topology MulAction TauCeti TauCeti.MappingCylinder TopComb.Cech
  TopComb.Cech.EvenThom

universe u v

namespace TopComb.BorelCech

section Commutative

variable {R : Type v} [CommRing R] {M₁ M₂ M₃ : ModuleCat.{max u v} R}

/-- **Graded commutativity of the product of Čech cohomology**: `x ∪ y = (−1)^{pq} y ∪ x`. -/
theorem cechCup_comm {X : Type u} [TopologicalSpace X] {A B C : Set X} (μ : M₁ →ₗ[R] M₂ →ₗ[R] M₃)
    (μ' : M₂ →ₗ[R] M₁ →ₗ[R] M₃) (hμ : ∀ a b, μ' b a = μ a b) (hC : C ⊆ A ∪ B) (hC' : C ⊆ B ∪ A)
    {p q n : ℕ} (h : p + q = n) (h' : q + p = n) (x : Cech.cohomology PUnit.{1} X A M₁ p)
    (y : Cech.cohomology PUnit.{1} X B M₂ q) :
    Cech.cup μ hC h x y = (-1 : R) ^ (p * q) • Cech.cup μ' hC' h' y x := by
  obtain ⟨x, rfl⟩ := (CechBorel.trivialGroupIso A M₁ p).toLinearEquiv.surjective x
  obtain ⟨y, rfl⟩ := (CechBorel.trivialGroupIso B M₂ q).toLinearEquiv.surjective y
  refine (CechBorel.trivialGroupIso_cup μ hC h x y).symm.trans (Eq.trans ?_
    (congrArg ((-1 : R) ^ (p * q) • ·) (CechBorel.trivialGroupIso_cup μ' hC' h' y x)))
  rw [CechBorel.cup_comm ⟨μ, fun _ _ _ => rfl⟩ ⟨μ', fun _ _ _ => rfl⟩ hμ hC hC' h h' x y]
  exact map_smul _ _ _

/-- **Graded commutativity of the product** of associated spaces: `x ∪ y = (−1)^{pq} y ∪ x`. -/
theorem cup_comm {G : Type*} [Group G] {E X : Type u} [TopologicalSpace E] [TopologicalSpace X]
    [MulAction G E] [MulAction G X] {A B C : Set X} (μ : M₁ →ₗ[R] M₂ →ₗ[R] M₃)
    (μ' : M₂ →ₗ[R] M₁ →ₗ[R] M₃) (hμ : ∀ a b, μ' b a = μ a b) (hC : C ⊆ A ∪ B) (hC' : C ⊆ B ∪ A)
    {p q n : ℕ} (h : p + q = n) (h' : q + p = n) (x : cohomologyOver G E X A M₁ p)
    (y : cohomologyOver G E X B M₂ q) :
    cup μ hC h x y = (-1 : R) ^ (p * q) • cup μ' hC' h' y x :=
  cechCup_comm μ μ' hμ _ _ h h' x y

end Commutative

namespace FreeGysin

section Products

variable {G : Type} [Group G] {P : Type u} [TopologicalSpace P] [MulAction G P] [T2Space P]
  [ParacompactSpace P] [T2Space (orbitRel.Quotient G P)] [ParacompactSpace (orbitRel.Quotient G P)]
  {R : Type v} [CommRing R] {M₁ M₂ M₃ : ModuleCat.{max u v} R} {K : Set (orbitRel.Quotient G P)}
  (hK : IsClosed K) {d : ℕ} {u : Cech.cohomology PUnit.{1} (OrbitCyl G P) (orbitCylBottom G P)
    (Smith.fieldCoeff.{v, u} R) d} (hu : EvenThom.IsThom (proj (orbitMk G P)).continuous u K)
  (μ : M₁ →ₗ[R] M₂ →ₗ[R] M₃)

/-- `Ȟⁿ(P, π⁻¹K) ≅ Ȟⁿ(P ∪ M_π|K, M_π|K)` and the product with a class of `B`. -/
theorem bottomEquiv_cup {n q r : ℕ} (h : n + q = r)
    (x : Cech.cohomology PUnit.{1} P (orbitMk G P ⁻¹' K) M₁ n)
    (b : Cech.cohomology PUnit.{1} (orbitRel.Quotient G P) ∅ M₂ q) :
    bottomEquiv M₃ hK r (Cech.cup μ (subset_union_left (t := ∅)) h x
        ((orbitPullback M₂ ∅ q).hom b)) =
      cupIn μ (subset_union_left (t := ∅)) cylinderOver_subset cylinderOver_subset subset_rfl h
        (bottomEquiv M₁ hK n x) ((cylinderPullback M₂ ∅ q).hom b) := by
  apply (bijective_bottomRestrict M₃ hK r).1
  rw [bottomRestrict_bottomEquiv, cohomologyToIn_cup μ (subset_union_left (t := ∅))
    (subset_univ _) (subset_univ _) subset_rfl h, ← bottomRestrict_bottomEquiv M₁ hK]
  refine Eq.trans ?_ (cohomologyInMap_cupIn μ (incl (orbitMk G P)).continuous
    (punit_equivariant _) (subset_union_left (t := ∅)) (subset_union_left (t := ∅))
    cylinderOver_subset cylinderOver_subset subset_rfl (subset_univ _) (subset_univ _) subset_rfl
    univ_subset_incl_preimage preimage_incl_cylinderOver.ge (empty_subset _)
    univ_subset_incl_preimage preimage_incl_cylinderOver.ge h _ _).symm
  refine congrArg _ ?_
  exact (cohomologyMap_cohomologyMap_apply M₂ q (incl (orbitMk G P)).continuous
    (proj (orbitMk G P)).continuous (orbitMk G P).continuous
    (fun x => by rw [incl_apply, proj_mkCyl]) (empty_subset _) (empty_subset _)
    (empty_subset _) b).symm

/-- **The boundary map of the Gysin sequence and the products** (compare Bredon, *Introduction to
Compact Transformation Groups*, p. 162): `∂(x ∪ π^*b) = ∂x ∪ b` for `x ∈ Ȟⁿ(P, π⁻¹K; M₁)` and
`b ∈ Ȟ^q(B; M₂)`. -/
theorem boundary_cup {n q r i j : ℕ} (h : n + q = r) (hi : d + i = n + 1) (hj : d + j = r + 1)
    (hij : i + q = j) (x : Cech.cohomology PUnit.{1} P (orbitMk G P ⁻¹' K) M₁ n)
    (b : Cech.cohomology PUnit.{1} (orbitRel.Quotient G P) ∅ M₂ q) :
    boundary M₃ hK hu hj (Cech.cup μ (subset_union_left (t := ∅)) h x
        ((orbitPullback M₂ ∅ q).hom b)) =
      Cech.cup μ (subset_union_left (t := ∅)) hij (boundary M₁ hK hu hi x) b := by
  apply (thomEquiv M₃ hu hj).injective
  rw [thomEquiv_apply, thomCup_boundary, bottomEquiv_cup hK μ h,
    cohomologyInConnecting_cupIn μ _ _ _ _ h (by omega : n + 1 + q = r + 1),
    ← thomCup_boundary M₁ hK hu hi, thomEquiv_apply, thomCup_apply, thomCup_apply]
  rw [cylinderPullback, Cech.cohomologyMap_cup (proj (orbitMk G P)).continuous
    (punit_equivariant _) μ (subset_union_left (t := ∅)) (subset_union_left (t := ∅)) subset_rfl
    (empty_subset _) subset_rfl hij]
  exact Cech.cup_assoc _ _ _ _ (Smith.smulPairing R M₁) μ μ (Smith.smulPairing R M₃)
    (fun (a : ULift.{u} R) b c => LinearMap.congr_fun (map_smul μ a.down b) c) hi _ hij hj u _ _

/-- The sign in the product formula of the boundary map. -/
theorem neg_one_pow_eq (hd : Even d) {q n i : ℕ} (hi : d + i = n + 1) :
    (-1 : R) ^ (q * n) = (-1) ^ (q + q * i) := by
  obtain ⟨e, he⟩ := hd
  have : q * n + 2 * q = q + q * i + 2 * (q * e) := by
    have : n + 1 = e + e + i := by omega
    have : q * (n + 1) = q * (e + e + i) := congrArg (q * ·) this
    rw [mul_add, mul_add, mul_add, mul_one] at this
    omega
  have h' := congrArg ((-1 : R) ^ ·) this
  simpa only [pow_add, pow_mul, neg_one_sq, one_pow, mul_one] using h'

/-- **The boundary map of the Gysin sequence is linear over the cohomology of the orbit space** up
to sign: `∂(π^*b ∪ x) = (−1)^q b ∪ ∂x` for `b ∈ Ȟ^q(B; M₁)` and `x ∈ Ȟⁿ(P, π⁻¹K; M₂)`, if the
degree `d` of the Thom class is even. -/
theorem boundary_pullback_cup (hd : Even d) {n q r i j : ℕ} (h : q + n = r) (hi : d + i = n + 1)
    (hj : d + j = r + 1) (hij : q + i = j)
    (b : Cech.cohomology PUnit.{1} (orbitRel.Quotient G P) ∅ M₁ q)
    (x : Cech.cohomology PUnit.{1} P (orbitMk G P ⁻¹' K) M₂ n) :
    boundary M₃ hK hu hj (Cech.cup μ (subset_union_right (s := ∅)) h
        ((orbitPullback M₁ ∅ q).hom b) x) =
      (-1 : R) ^ q • Cech.cup μ (subset_union_right (s := ∅)) hij b
        (boundary M₂ hK hu hi x) := by
  have h₁ := cechCup_comm μ μ.flip (fun _ _ => rfl)
    (subset_union_right (s := (∅ : Set P)) (t := orbitMk G P ⁻¹' K)) subset_union_left h
    (by omega : n + q = r) ((orbitPullback M₁ ∅ q).hom b) x
  have h₂ := cechCup_comm μ μ.flip (fun _ _ => rfl)
    (subset_union_right (s := (∅ : Set (orbitRel.Quotient G P))) (t := K)) subset_union_left hij
    (by omega : i + q = j) b (boundary M₂ hK hu hi x)
  refine (congrArg _ h₁).trans (Eq.trans ?_ (congrArg ((-1 : R) ^ q • ·) h₂).symm)
  rw [map_smul, smul_smul, ← pow_add]
  refine congrArg₂ _ ?_ (boundary_cup hK hu μ.flip _ hi hj _ x b)
  exact neg_one_pow_eq hd hi

end Products

section Naturality

variable {G : Type} [Group G] {P P' : Type u} [TopologicalSpace P] [MulAction G P] [T2Space P]
  [ParacompactSpace P] [T2Space (orbitRel.Quotient G P)] [ParacompactSpace (orbitRel.Quotient G P)]
  [TopologicalSpace P'] [MulAction G P'] [T2Space P'] [ParacompactSpace P']
  [T2Space (orbitRel.Quotient G P')] [ParacompactSpace (orbitRel.Quotient G P')]
  {R : Type v} [CommRing R] (M : ModuleCat.{max u v} R) {K : Set (orbitRel.Quotient G P)}
  {K' : Set (orbitRel.Quotient G P')} (hK : IsClosed K) (hK' : IsClosed K') {d : ℕ}
  {u : Cech.cohomology PUnit.{1} (OrbitCyl G P) (orbitCylBottom G P)
    (Smith.fieldCoeff.{v, u} R) d}
  {u' : Cech.cohomology PUnit.{1} (OrbitCyl G P') (orbitCylBottom G P')
    (Smith.fieldCoeff.{v, u} R) d}
  {f : P' → P} (hf : Continuous f) (hfe : ∀ (g : G) x, f (g • x) = g • f x)
  (hff : (cohomologyMap .rel _ d (orbitCylMap hf hfe).continuous (punit_equivariant _)
    (orbitCylMap_preimage_bottom hf hfe).ge).hom u = u')
  (hKK : K' ⊆ EvenThom.orbitQuotientMap hf hfe ⁻¹' K)

include hKK in
omit [T2Space P] [ParacompactSpace P] [T2Space (orbitRel.Quotient G P)]
  [ParacompactSpace (orbitRel.Quotient G P)] [T2Space P'] [ParacompactSpace P']
  [T2Space (orbitRel.Quotient G P')] [ParacompactSpace (orbitRel.Quotient G P')] in
theorem orbitMk_preimage_subset : orbitMk G P' ⁻¹' K' ⊆ f ⁻¹' (orbitMk G P ⁻¹' K) :=
  fun _ hy => hKK hy

include hKK in
omit [T2Space P] [ParacompactSpace P] [T2Space (orbitRel.Quotient G P)]
  [ParacompactSpace (orbitRel.Quotient G P)] [T2Space P'] [ParacompactSpace P']
  [T2Space (orbitRel.Quotient G P')] [ParacompactSpace (orbitRel.Quotient G P')] in
theorem cylinderOver_subset_preimage :
    cylinderOver K' ⊆ orbitCylMap hf hfe ⁻¹' cylinderOver K := fun m hm =>
  (congrArg (· ∈ K) (proj_orbitCylMap hf hfe m)).mpr (hKK hm)

include hKK in
omit [T2Space P] [ParacompactSpace P] [T2Space (orbitRel.Quotient G P)]
  [ParacompactSpace (orbitRel.Quotient G P)] [T2Space P'] [ParacompactSpace P']
  [T2Space (orbitRel.Quotient G P')] [ParacompactSpace (orbitRel.Quotient G P')] in
theorem bottom_union_subset_preimage : orbitCylBottom G P' ∪ cylinderOver K' ⊆
    orbitCylMap hf hfe ⁻¹' (orbitCylBottom G P ∪ cylinderOver K) :=
  union_subset_union (orbitCylMap_preimage_bottom hf hfe).ge
    (cylinderOver_subset_preimage hf hfe hKK)

include hff in
omit [T2Space P] [ParacompactSpace P] [T2Space (orbitRel.Quotient G P)]
  [ParacompactSpace (orbitRel.Quotient G P)] [T2Space P'] [ParacompactSpace P']
  [T2Space (orbitRel.Quotient G P')] [ParacompactSpace (orbitRel.Quotient G P')] in
/-- **Naturality of the Euler class.** -/
theorem cohomologyMap_euler :
    (cohomologyMap .rel _ d (EvenThom.orbitQuotientMap hf hfe).continuous (punit_equivariant _)
      (empty_subset _)).hom (euler u) = euler u' := by
  subst hff
  have hc : Continuous fun b => mkBase (orbitMk G P) (EvenThom.orbitQuotientMap hf hfe b) :=
    (mkBase (orbitMk G P)).continuous.comp (EvenThom.orbitQuotientMap hf hfe).continuous
  exact (cohomologyMap_cohomologyMap_apply _ d (EvenThom.orbitQuotientMap hf hfe).continuous
    (mkBase (orbitMk G P)).continuous hc (fun _ => rfl) (empty_subset _) (empty_subset _)
    (empty_subset _) u).trans
    (cohomologyMap_cohomologyMap_apply _ d (mkBase (orbitMk G P')).continuous
      (orbitCylMap hf hfe).continuous hc
      (fun b => TopComb.MappingCylinder.cylMap_mkBase _ _ _ b) (empty_subset _) _
      (empty_subset _) u).symm

include hff in
omit [T2Space P] [ParacompactSpace P] [T2Space (orbitRel.Quotient G P)]
  [ParacompactSpace (orbitRel.Quotient G P)] [T2Space P'] [ParacompactSpace P']
  [T2Space (orbitRel.Quotient G P')] [ParacompactSpace (orbitRel.Quotient G P')] in
/-- **Naturality of the Thom map.** -/
theorem cohomologyMap_thomCup {i n : ℕ} (h : d + i = n)
    (a : Cech.cohomology PUnit.{1} (orbitRel.Quotient G P) K M i) :
    (cohomologyMap .rel M n (orbitCylMap hf hfe).continuous (punit_equivariant _)
        (bottom_union_subset_preimage hf hfe hKK)).hom (thomCup M u K h a) =
      thomCup M u' K' h ((cohomologyMap .rel M i (EvenThom.orbitQuotientMap hf hfe).continuous
        (punit_equivariant _) hKK).hom a) := by
  subst hff
  have hc : Continuous fun m => proj (orbitMk G P) (orbitCylMap hf hfe m) :=
    (proj (orbitMk G P)).continuous.comp (orbitCylMap hf hfe).continuous
  rw [thomCup_apply, Cech.cohomologyMap_cup (orbitCylMap hf hfe).continuous (punit_equivariant _)
    (Smith.smulPairing R M) subset_rfl subset_rfl (orbitCylMap_preimage_bottom hf hfe).ge
    (cylinderOver_subset_preimage hf hfe hKK) _ h, thomCup_apply]
  refine congrArg _ ?_
  exact (cohomologyMap_cohomologyMap_apply M i (orbitCylMap hf hfe).continuous
    (proj (orbitMk G P)).continuous hc (fun _ => rfl) (cylinderOver_subset_preimage hf hfe hKK)
    subset_rfl (cylinderOver_subset_preimage hf hfe hKK) a).trans
    (cohomologyMap_cohomologyMap_apply M i (proj (orbitMk G P')).continuous
      (EvenThom.orbitQuotientMap hf hfe).continuous hc (fun m => (proj_orbitCylMap hf hfe m).symm)
      subset_rfl hKK (cylinderOver_subset_preimage hf hfe hKK) a).symm

/-- Naturality of the excision `Ȟⁿ(P, π⁻¹K) ≅ Ȟⁿ(P ∪ M_π|K, M_π|K)`. -/
theorem bottomEquiv_naturality (n : ℕ)
    (x : Cech.cohomology PUnit.{1} P (orbitMk G P ⁻¹' K) M n) :
    bottomEquiv M hK' n ((cohomologyMap .rel M n hf (punit_equivariant _)
        (orbitMk_preimage_subset hf hfe hKK)).hom x) =
      (cohomologyInMap .rel M n (orbitCylMap hf hfe).continuous (punit_equivariant _)
        cylinderOver_subset cylinderOver_subset (bottom_union_subset_preimage hf hfe hKK)
        (cylinderOver_subset_preimage hf hfe hKK)).hom (bottomEquiv M hK n x) := by
  apply (bijective_bottomRestrict M hK' n).1
  have hc : Continuous fun y => orbitCylMap hf hfe (incl (orbitMk G P') y) :=
    (orbitCylMap hf hfe).continuous.comp (incl (orbitMk G P')).continuous
  have hci : ∀ y, incl (orbitMk G P) (f y) = orbitCylMap hf hfe (incl (orbitMk G P') y) :=
    fun y => by rw [incl_apply, incl_apply, orbitCylMap_mkCyl]
  have hA : univ ⊆ (fun y => orbitCylMap hf hfe (incl (orbitMk G P') y)) ⁻¹'
      (orbitCylBottom G P ∪ cylinderOver K) := fun y _ =>
    bottom_union_subset_preimage hf hfe hKK (univ_subset_incl_preimage (mem_univ y))
  have hB : orbitMk G P' ⁻¹' K' ⊆ (fun y => orbitCylMap hf hfe (incl (orbitMk G P') y)) ⁻¹'
      cylinderOver K := fun y hy =>
    cylinderOver_subset_preimage hf hfe hKK (preimage_incl_cylinderOver.ge hy)
  rw [bottomRestrict_bottomEquiv]
  refine Eq.trans ?_ (cohomologyInMap_cohomologyInMap_apply M n (incl (orbitMk G P')).continuous
    (orbitCylMap hf hfe).continuous hc (fun _ => rfl) _ _ _ _ _ _ _ hA hB _).symm
  refine Eq.trans ?_ (cohomologyInMap_cohomologyInMap_apply M n hf (incl (orbitMk G P)).continuous
    hc hci (subset_univ (orbitMk G P' ⁻¹' K')) (subset_univ (orbitMk G P ⁻¹' K))
    (cylinderOver_subset (K := K)) (subset_univ _) (orbitMk_preimage_subset hf hfe hKK)
      univ_subset_incl_preimage
    preimage_incl_cylinderOver.ge hA hB _)
  refine Eq.trans ?_ (congrArg _ (bottomRestrict_bottomEquiv M hK n x).symm)
  exact (cohomologyInMap_cohomologyToIn' M n hf (subset_univ _) _ x).symm

variable (hu : EvenThom.IsThom (proj (orbitMk G P)).continuous u K)
  (hu' : EvenThom.IsThom (proj (orbitMk G P')).continuous u' K')

include hff in
/-- **Naturality of the boundary map of the Gysin sequence** for an equivariant map `f : P' → P`
with `f^*u = u'`: `∂(f^*x) = f̄^*(∂x)`. -/
theorem boundary_naturality {i n : ℕ} (h : d + i = n + 1)
    (x : Cech.cohomology PUnit.{1} P (orbitMk G P ⁻¹' K) M n) :
    boundary M hK' hu' h ((cohomologyMap .rel M n hf (punit_equivariant _)
        (orbitMk_preimage_subset hf hfe hKK)).hom x) =
      (cohomologyMap .rel M i (EvenThom.orbitQuotientMap hf hfe).continuous (punit_equivariant _)
        hKK).hom (boundary M hK hu h x) := by
  apply (thomEquiv M hu' h).injective
  rw [thomEquiv_apply, thomCup_boundary, thomEquiv_apply,
    ← cohomologyMap_thomCup M hf hfe hff hKK h, thomCup_boundary, bottomEquiv_naturality M hK hK'
      hf hfe hKK n x]
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (cohomologyInMap_comp_cohomologyInConnecting (k := .rel) (M := M) (n := n)
      (hBA := cylinderOver_subset (K := K')) (hBA' := cylinderOver_subset (K := K))
      (orbitCylMap hf hfe).continuous (punit_equivariant _)
      (bottom_union_subset_preimage hf hfe hKK) (cylinderOver_subset_preimage hf hfe hKK)))
    (bottomEquiv M hK n x)

end Naturality

end FreeGysin

end TopComb.BorelCech
