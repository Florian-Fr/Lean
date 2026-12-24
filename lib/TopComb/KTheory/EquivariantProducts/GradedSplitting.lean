module

public import TopComb.KTheory.EquivariantProducts.GradedRing
public import TopComb.KTheory.EquivariantProducts.GradedLocalization

/-!
# The splitting of the localized graded ring of equivariant K-theory

Let `G` be a finite group, `p` a prime number and `X` a compact Hausdorff `G`-space. The canonical
map from the localization `K_G^*(X)_(p)` at `p` to the product of the localizations
`K_G^*(X)_{q(H, p)}` at the prime ideals `q(H, p)` of the Burnside ring, where `H` runs through the
`p`-regular Cartan subgroups up to conjugation, is **an isomorphism of graded rings**
(`TopComb.gradedKCartanEquiv`):

* it is an isomorphism of rings, and also linear over the Burnside ring;
* the localizations are graded rings by `TopComb.localizedGradedRing`, and an element is homogeneous
  of degree `m` if and only if all its components are so
  (`TopComb.gradedKCartanEquiv_mem_grading_iff`); on the homogeneous components the isomorphism is
  the splitting of the groups `K_G^m(X)` (`TopComb.gradedKCartanEquiv_component`);
* it is natural in `X` (`TopComb.gradedKCartanEquiv_natural`).

For a closed `G`-subspace `A` there is a corresponding splitting of the graded group
`K_G^*(X, A)` (`TopComb.gradedKPairCartanEquiv`).

Compare T. tom Dieck, *Transformation Groups*, de Gruyter 1987, IV.(10.21), p. 291.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti DirectSum

universe u

namespace TopComb

open BurnsideRing PointedGSpace GTopPair

/-! ### Algebras which need not be commutative -/

section Algebra

variable {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
  {R : Type*} [Ring R] [Algebra (BurnsideRing G) R]

/-- The maps between the localizations of an algebra, not necessarily commutative, are
multiplicative. -/
theorem pToMark_mul_of_ring (S : Subgroup G) (x y : LocalizedModule (pSubmonoid G p) R) :
    pToMark R S p (x * y) = pToMark R S p x * pToMark R S p y := by
  induction x using LocalizedModule.induction_on with
  | h m d =>
    induction y using LocalizedModule.induction_on with
    | h n e =>
      rw [LocalizedModule.mk_mul_mk, pToMark_mk, pToMark_mk, pToMark_mk, LocalizedModule.mk_mul_mk]
      rfl

variable (R p) [Module (repRing ℂ G) R] [IsScalarTower (BurnsideRing G) (repRing ℂ G) R]

/-- The splitting of the localization of an algebra over `R(G)`, not necessarily commutative, as an
isomorphism of rings. -/
def cartanRingEquivOfRing : LocalizedModule (pSubmonoid G p) R ≃+*
    ∀ i : RegularCartanClass G p, LocalizedModule (primeIdeal i.val.out p).primeCompl R where
  toEquiv := (cartanProductEquiv R ℂ p).toEquiv
  map_mul' x y := funext fun i ↦ pToMark_mul_of_ring i.val.out x y
  map_add' x y := map_add (cartanProductEquiv R ℂ p) x y

theorem cartanRingEquivOfRing_apply (x : LocalizedModule (pSubmonoid G p) R) :
    cartanRingEquivOfRing p R x = cartanProductEquiv R ℂ p x := rfl

end Algebra

variable {G : Type u} [Group G] [TopologicalSpace G] [Finite G] (p : ℕ) [Fact p.Prime]

/-! ### The splitting of the graded groups of a pair -/

section Pair

variable (P : GTopPair G)

/-- The splitting of the localization of `K_G^*(X, A) = ⨁_m K_G^m(X, A)`. -/
def gradedKPairCartanEquiv : LocalizedModule (pSubmonoid G p) (⨁ m, GradedK P m) ≃ₗ[BurnsideRing G]
    ∀ i : RegularCartanClass G p,
      LocalizedModule (primeIdeal i.val.out p).primeCompl (⨁ m, GradedK P m) :=
  cartanProductEquiv (⨁ m, GradedK P m) ℂ p

theorem gradedKPairCartanEquiv_mk (y : ⨁ m, GradedK P m) (d : pSubmonoid G p)
    (i : RegularCartanClass G p) :
    gradedKPairCartanEquiv p P (LocalizedModule.mk y d) i = LocalizedModule.mk y
      (⟨d, pSubmonoid_le_primeCompl i.val.out d.2⟩ : (primeIdeal i.val.out p).primeCompl) :=
  cartanProductEquiv_mk _ ℂ p y d i

variable {P}

/-- On the homogeneous components the splitting is the splitting of the groups `K_G^m(X, A)`. -/
theorem gradedKPairCartanEquiv_component (m : ℤ)
    (y : LocalizedModule (pSubmonoid G p) (GradedK P m)) (i : RegularCartanClass G p) :
    gradedKPairCartanEquiv p P (localizedComponent _ (GradedK P) m y) i =
      localizedComponent _ (GradedK P) m (integralKCartanEquiv p m P y i) := by
  induction y using LocalizedModule.induction_on with
  | h a d =>
    rw [localizedComponent_mk, gradedKPairCartanEquiv_mk]
    refine Eq.trans ?_ (congrArg (localizedComponent _ (GradedK P) m)
      (cartanProductEquiv_mk (GradedK P m) ℂ p a d i)).symm
    exact (localizedComponent_mk _ (GradedK P) m a _).symm

/-- An element of `K_G^*(X, A)_(p)` is homogeneous of degree `m` if and only if its components in
the localizations `K_G^*(X, A)_{q(H, p)}` are so. -/
theorem gradedKPairCartanEquiv_mem_grading_iff (m : ℤ)
    (x : LocalizedModule (pSubmonoid G p) (⨁ m, GradedK P m)) :
    x ∈ localizedGrading _ (GradedK P) m ↔
      ∀ i, gradedKPairCartanEquiv p P x i ∈ localizedGrading _ (GradedK P) m := by
  constructor
  · rintro ⟨y, rfl⟩ i
    exact ⟨_, (gradedKPairCartanEquiv_component p m y i).symm⟩
  · intro h
    choose y hy using h
    obtain ⟨z, hz⟩ := (integralKCartanEquiv p m P).surjective y
    refine ⟨z, (gradedKPairCartanEquiv p P).injective (funext fun i ↦ ?_)⟩
    exact (gradedKPairCartanEquiv_component p m z i).trans
      ((congrArg (localizedComponent _ (GradedK P) m) (congrFun hz i)).trans (hy i))

end Pair

/-! ### The isomorphism of graded rings -/

section Ring

variable (X : Type u) [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] [CompactSpace X]
  [T2Space X]

/-- **The splitting of the graded ring `K_G^*(X)_(p)`** as an isomorphism of rings
`K_G^*(X)_(p) ≅ ∏ K_G^*(X)_{q(H, p)}`; the product runs through the `p`-regular Cartan subgroups `H`
of `G`, up to conjugation. -/
def gradedKCartanEquiv :
    LocalizedModule (pSubmonoid G p) (⨁ m, GradedK (ofSpace X : GTopPair G) m) ≃+*
      ∀ i : RegularCartanClass G p, LocalizedModule (primeIdeal i.val.out p).primeCompl
        (⨁ m, GradedK (ofSpace X : GTopPair G) m) :=
  cartanRingEquivOfRing p _

/-- The isomorphism is the canonical map to the localizations. -/
theorem gradedKCartanEquiv_mk (y : ⨁ m, GradedK (ofSpace X : GTopPair G) m) (d : pSubmonoid G p)
    (i : RegularCartanClass G p) :
    gradedKCartanEquiv p X (LocalizedModule.mk y d) i = LocalizedModule.mk y
      (⟨d, pSubmonoid_le_primeCompl i.val.out d.2⟩ : (primeIdeal i.val.out p).primeCompl) :=
  cartanProductEquiv_mk _ ℂ p y d i

theorem gradedKCartanEquiv_apply
    (x : LocalizedModule (pSubmonoid G p) (⨁ m, GradedK (ofSpace X : GTopPair G) m)) :
    gradedKCartanEquiv p X x = gradedKPairCartanEquiv p (ofSpace X) x := rfl

variable {X}

/-- On the homogeneous components the isomorphism is the splitting of the groups `K_G^m(X)`. -/
theorem gradedKCartanEquiv_component (m : ℤ)
    (y : LocalizedModule (pSubmonoid G p) (GradedK (ofSpace X : GTopPair G) m))
    (i : RegularCartanClass G p) :
    gradedKCartanEquiv p X (localizedComponent _ (GradedK (ofSpace X : GTopPair G)) m y) i =
      localizedComponent _ (GradedK (ofSpace X : GTopPair G)) m
        (integralKCartanEquiv p m (ofSpace X) y i) :=
  gradedKPairCartanEquiv_component p m y i

/-- **The isomorphism respects the gradings**: an element of `K_G^*(X)_(p)` is homogeneous of degree
`m` if and only if all its components are so. -/
theorem gradedKCartanEquiv_mem_grading_iff (m : ℤ)
    (x : LocalizedModule (pSubmonoid G p) (⨁ m, GradedK (ofSpace X : GTopPair G) m)) :
    x ∈ localizedGrading _ (GradedK (ofSpace X : GTopPair G)) m ↔
      ∀ i, gradedKCartanEquiv p X x i ∈
        localizedGrading _ (GradedK (ofSpace X : GTopPair G)) m :=
  gradedKPairCartanEquiv_mem_grading_iff p m x

variable {Y : Type u} [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y] [CompactSpace Y]
  [T2Space Y]

variable {p} in
/-- The homomorphism of the localizations `S⁻¹K_G^*(Y) → S⁻¹K_G^*(X)` induced by a map
`f : X → Y`. -/
def localizedGradedKMap (S : Submonoid (BurnsideRing G)) (f : EquivariantMap G X Y) :
    LocalizedModule S (⨁ m, GradedK (ofSpace Y : GTopPair G) m) →+*
      LocalizedModule S (⨁ m, GradedK (ofSpace X : GTopPair G) m) where
  toFun := LocalizedModule.map S ((gradedKMap f).toLinearMap.restrictScalars (BurnsideRing G))
  map_one' := by
    rw [OreLocalization.one_def, OreLocalization.one_def]
    exact (LocalizedModule.map_mk S _ _ 1).trans
      (congrArg (LocalizedModule.mk · 1) (map_one (gradedKMap f)))
  map_zero' := map_zero _
  map_add' := map_add _
  map_mul' x y := by
    induction x using LocalizedModule.induction_on with
    | h a s =>
      induction y using LocalizedModule.induction_on with
      | h b t =>
        rw [LocalizedModule.mk_mul_mk, LocalizedModule.map_mk, LocalizedModule.map_mk,
          LocalizedModule.map_mk, LocalizedModule.mk_mul_mk]
        exact congrArg (LocalizedModule.mk · (s * t)) (map_mul (gradedKMap f) a b)

theorem localizedGradedKMap_mk (S : Submonoid (BurnsideRing G)) (f : EquivariantMap G X Y)
    (y : ⨁ m, GradedK (ofSpace Y : GTopPair G) m) (s : S) :
    localizedGradedKMap S f (LocalizedModule.mk y s) = LocalizedModule.mk (gradedKMap f y) s :=
  LocalizedModule.map_mk S _ _ s

/-- **The isomorphism is natural in `X`.** -/
theorem gradedKCartanEquiv_natural (f : EquivariantMap G X Y)
    (y : LocalizedModule (pSubmonoid G p) (⨁ m, GradedK (ofSpace Y : GTopPair G) m))
    (i : RegularCartanClass G p) :
    gradedKCartanEquiv p X (localizedGradedKMap _ f y) i =
      localizedGradedKMap _ f (gradedKCartanEquiv p Y y i) := by
  induction y using LocalizedModule.induction_on with
  | h a d => rw [localizedGradedKMap_mk, gradedKCartanEquiv_mk, gradedKCartanEquiv_mk,
      localizedGradedKMap_mk]

end Ring

end TopComb
