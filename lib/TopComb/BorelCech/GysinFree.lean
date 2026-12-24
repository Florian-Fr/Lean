module

public import TopComb.BorelCech.GysinCover
public import TopComb.Cech.Gysin

/-!
# The Gysin sequence of a class with the Thom property

Let the group `G` act on a paracompact Hausdorff space `P` with orbit map `π : P → B`, and let
`u ∈ Ȟᵈ(M_π, P; R)` be a class with the Thom property on the mapping cylinder `M_π`
(`Cech.EvenThom.IsThom`), with **Euler class** `e = s^*u ∈ Ȟᵈ(B; R)`, `s : B → M_π` the zero section
(`BorelCech.FreeGysin.euler`). For a closed `K ⊆ B` and every `R`-module `M` the **Gysin sequence**

`⋯ → Ȟⁱ(B, K; M) --e ∪--> Ȟᵈ⁺ⁱ(B, K; M) --π^*--> Ȟᵈ⁺ⁱ(P, π⁻¹K; M) --∂--> Ȟⁱ⁺¹(B, K; M) → ⋯`

is exact, `π^*` is bijective in the degrees `< d − 1` and injective in degree `d − 1`. For free
actions with finitely many slices the class `u` is constructed in `BorelCech/GysinThom.lean`. For
the circle and a finitistic space `B` this is the Gysin sequence of Bredon, *Introduction to Compact
Transformation Groups*, p. 161.

The sequence is that of the triple `(M_π, P ∪ M_π|K, M_π|K)`, as in `Cech/Gysin.lean`.

* `BorelCech.FreeGysin.exact_eulerCup_pullback`, `BorelCech.FreeGysin.exact_pullback_boundary`,
  `BorelCech.FreeGysin.exact_boundary_eulerCup`: exactness.
* `BorelCech.FreeGysin.bijective_orbitPullback`, `BorelCech.FreeGysin.injective_orbitPullback`: the
  low degrees.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory Topology MulAction TauCeti TauCeti.MappingCylinder TopComb.Cech
  TopComb.Cech.EvenThom

universe u v

namespace TopComb.BorelCech

/-! ### The sequence of a class with the Thom property -/

namespace FreeGysin

section Maps

variable {G : Type} [Group G] {P : Type u} [TopologicalSpace P] [MulAction G P] {R : Type v}
  [CommRing R] (M : ModuleCat.{max u v} R) {K : Set (orbitRel.Quotient G P)}

/-- The part `M_π|K` of the mapping cylinder of the orbit map over `K ⊆ B`. -/
abbrev cylinderOver (K : Set (orbitRel.Quotient G P)) : Set (OrbitCyl G P) :=
  proj (orbitMk G P) ⁻¹' K

theorem cylinderOver_subset : cylinderOver K ⊆ orbitCylBottom G P ∪ cylinderOver K :=
  subset_union_right

/-- `π^* : Ȟⁿ(B, K; M) → Ȟⁿ(P, π⁻¹K; M)`. -/
abbrev orbitPullback (K : Set (orbitRel.Quotient G P)) (n : ℕ) :
    Cech.cohomology PUnit.{1} (orbitRel.Quotient G P) K M n ⟶
      Cech.cohomology PUnit.{1} P (orbitMk G P ⁻¹' K) M n :=
  cohomologyMap .rel M n (orbitMk G P).continuous (punit_equivariant _) subset_rfl

/-- `p^* : Ȟⁿ(B, K; M) → Ȟⁿ(M_π, M_π|K; M)` for the projection `p : M_π → B`. -/
abbrev cylinderPullback (K : Set (orbitRel.Quotient G P)) (n : ℕ) :
    Cech.cohomology PUnit.{1} (orbitRel.Quotient G P) K M n ⟶
      Cech.cohomology PUnit.{1} (OrbitCyl G P) (cylinderOver K) M n :=
  cohomologyMap .rel M n (proj (orbitMk G P)).continuous (punit_equivariant _) subset_rfl

theorem preimage_incl_cylinderOver :
    incl (orbitMk G P) ⁻¹' cylinderOver K = orbitMk G P ⁻¹' K := by
  ext x
  rw [mem_preimage, mem_preimage, mem_preimage, incl_apply, proj_mkCyl]

theorem univ_subset_incl_preimage :
    univ ⊆ incl (orbitMk G P) ⁻¹' (orbitCylBottom G P ∪ cylinderOver K) :=
  fun y _ => Or.inl (mem_range_self y)

/-- The restriction `Ȟⁿ(P ∪ M_π|K, M_π|K; M) → Ȟⁿ(P, π⁻¹K; M)` to the face `P`. -/
abbrev bottomRestrict (K : Set (orbitRel.Quotient G P)) (n : ℕ) :
    cohomologyIn PUnit.{1} (OrbitCyl G P) (cylinderOver_subset (K := K)) M n ⟶
      cohomologyIn PUnit.{1} P (subset_univ (orbitMk G P ⁻¹' K)) M n :=
  cohomologyInMap .rel M n (incl (orbitMk G P)).continuous (punit_equivariant _)
    (subset_univ _) cylinderOver_subset univ_subset_incl_preimage preimage_incl_cylinderOver.ge

variable {d : ℕ} (u : Cech.cohomology PUnit.{1} (OrbitCyl G P) (orbitCylBottom G P)
  (Smith.fieldCoeff.{v, u} R) d)

/-- **The Euler class** `e = s^*u ∈ Ȟᵈ(B; R)` of a class `u ∈ Ȟᵈ(M_π, P; R)`, `s : B → M_π` the
zero section. -/
def euler : Cech.cohomology PUnit.{1} (orbitRel.Quotient G P) ∅ (Smith.fieldCoeff.{v, u} R) d :=
  (cohomologyMap .rel _ d (mkBase (orbitMk G P)).continuous (punit_equivariant _)
    (empty_subset _)).hom u

/-- **The product with a class** `e ∈ Ȟᵈ(B; R)`: `Ȟⁱ(B, K; M) → Ȟⁿ(B, K; M)`, `a ↦ e ∪ a`, for
`d + i = n`. -/
def eulerCup {B : Type u} [TopologicalSpace B]
    (e : Cech.cohomology PUnit.{1} B ∅ (Smith.fieldCoeff.{v, u} R) d) (K : Set B) {i n : ℕ}
    (h : d + i = n) :
    Cech.cohomology PUnit.{1} B K M i →ₗ[R] Cech.cohomology PUnit.{1} B K M n :=
  Cech.cup (Smith.smulPairing R M) (subset_union_right : K ⊆ ∅ ∪ K) h e

/-- **The Thom map** `Ȟⁱ(B, K; M) → Ȟⁿ(M_π, P ∪ M_π|K; M)`, `a ↦ u ∪ p^*a`, for `d + i = n`. -/
def thomCup (K : Set (orbitRel.Quotient G P)) {i n : ℕ} (h : d + i = n) :
    Cech.cohomology PUnit.{1} (orbitRel.Quotient G P) K M i →ₗ[R]
      Cech.cohomology PUnit.{1} (OrbitCyl G P) (orbitCylBottom G P ∪ cylinderOver K) M n :=
  (Cech.cup (Smith.smulPairing R M) subset_rfl h u).comp (cylinderPullback M K i).hom

theorem thomCup_apply {i n : ℕ} (h : d + i = n)
    (a : Cech.cohomology PUnit.{1} (orbitRel.Quotient G P) K M i) :
    thomCup M u K h a = Cech.cup (Smith.smulPairing R M)
      (subset_rfl : orbitCylBottom G P ∪ cylinderOver K ⊆ _) h u ((cylinderPullback M K i).hom a) :=
  rfl

end Maps

section Sequence

variable {G : Type} [Group G] {P : Type u} [TopologicalSpace P] [MulAction G P] [T2Space P]
  [ParacompactSpace P] [T2Space (orbitRel.Quotient G P)] [ParacompactSpace (orbitRel.Quotient G P)]
  {R : Type v}
  [CommRing R] (M : ModuleCat.{max u v} R) {K : Set (orbitRel.Quotient G P)} (hK : IsClosed K)

include hK in
theorem bijective_bottomRestrict (n : ℕ) : Function.Bijective (bottomRestrict M K n).hom :=
  bijective_cohomologyInMap_of_isClosedEmbedding_of_subset M n
    (isClosedEmbedding_incl (f := orbitMk G P)) (hK.preimage (proj _).continuous)
    cylinderOver_subset subset_union_left subset_rfl preimage_incl_cylinderOver

/-- `Ȟⁿ(P, π⁻¹K; M) ≅ Ȟⁿ(P ∪ M_π|K, M_π|K; M)`, by excision. -/
def bottomEquiv (n : ℕ) : Cech.cohomology PUnit.{1} P (orbitMk G P ⁻¹' K) M n ≃ₗ[R]
    cohomologyIn PUnit.{1} (OrbitCyl G P) (cylinderOver_subset (K := K)) M n :=
  (LinearEquiv.ofBijective _ (bijective_cohomologyToIn_univ M n _)).trans
    (LinearEquiv.ofBijective _ (bijective_bottomRestrict M hK n)).symm

theorem bottomRestrict_bottomEquiv (n : ℕ)
    (y : Cech.cohomology PUnit.{1} P (orbitMk G P ⁻¹' K) M n) :
    (bottomRestrict M K n).hom (bottomEquiv M hK n y) =
      (cohomologyToIn PUnit.{1} .rel (subset_univ _) M n).hom y :=
  LinearEquiv.apply_ofBijective_symm_apply (h := bijective_bottomRestrict M hK n) _ _

/-- The square of `π^*` and the restriction `Ȟⁿ(M_π, M_π|K) → Ȟⁿ(P ∪ M_π|K, M_π|K)`. -/
theorem bottomEquiv_orbitPullback (n : ℕ)
    (b : Cech.cohomology PUnit.{1} (orbitRel.Quotient G P) K M n) :
    bottomEquiv M hK n ((orbitPullback M K n).hom b) =
      (cohomologyToIn PUnit.{1} .rel cylinderOver_subset M n).hom
        ((cylinderPullback M K n).hom b) := by
  apply (bijective_bottomRestrict M hK n).1
  rw [bottomRestrict_bottomEquiv]
  have e := cohomologyMap_comp_cohomologyToIn (k := .rel) (M := M) (n := n)
    (incl (orbitMk G P)).continuous (punit_equivariant (incl (orbitMk G P)))
    (hBA := subset_univ (orbitMk G P ⁻¹' K)) (hBA' := cylinderOver_subset (K := K))
    univ_subset_incl_preimage preimage_incl_cylinderOver.ge
  have e' := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom e) ((cylinderPullback M K n).hom b)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at e'
  rw [← e', cohomologyMap_cohomologyMap_apply M n (incl (orbitMk G P)).continuous
    (proj (orbitMk G P)).continuous (orbitMk G P).continuous
    (fun x => by rw [incl_apply, proj_mkCyl]) preimage_incl_cylinderOver.ge subset_rfl subset_rfl]

theorem bijective_cylinderPullback (n : ℕ) :
    Function.Bijective (cylinderPullback M K n).hom :=
  bijective_cohomologyMap_proj (orbitMk G P) M n K

variable {d : ℕ} (u : Cech.cohomology PUnit.{1} (OrbitCyl G P) (orbitCylBottom G P)
  (Smith.fieldCoeff.{v, u} R) d)

/-- **The Euler class pulled back to the mapping cylinder** is the restriction of `u` to
`Ȟᵈ(M_π; R)`. -/
theorem cylinderPullback_euler :
    (cohomologyMap .rel _ d (proj (orbitMk G P)).continuous (punit_equivariant _)
      (empty_subset _)).hom (euler u) =
      (cohomologyMapOfSubset PUnit.{1} .rel (empty_subset (orbitCylBottom G P)) _ d).hom u := by
  have hF := cohomologyMap_eq_of_homotopy (k := .rel) (M := Smith.fieldCoeff.{v, u} R) (n := d)
    (TopComb.MappingCylinder.slide (orbitMk G P)).symm (A := ∅) (B := orbitCylBottom G P)
    (fun _ _ hx => hx.elim) (empty_subset _) (empty_subset _)
  rw [euler, cohomologyMap_cohomologyMap_apply _ d (proj (orbitMk G P)).continuous
    (mkBase (orbitMk G P)).continuous
    ((mkBase (orbitMk G P)).comp (proj (orbitMk G P))).continuous
    (fun _ => rfl) (empty_subset _) (empty_subset _) (empty_subset _),
    ← cohomologyMap_id_eq_cohomologyMapOfSubset _ d (empty_subset _) (empty_subset _)]
  exact congrArg (fun φ => (ModuleCat.Hom.hom φ) u) hF

/-- **The restriction `Ȟⁿ(M_π, P ∪ M_π|K) → Ȟⁿ(M_π, M_π|K)` is the product with the Euler class**
under the Thom map and `p^*`. -/
theorem cylinderPullback_eulerCup {i n : ℕ} (h : d + i = n)
    (a : Cech.cohomology PUnit.{1} (orbitRel.Quotient G P) K M i) :
    (cylinderPullback M K n).hom (eulerCup M (euler u) K h a) =
      (cohomologyMapOfSubset PUnit.{1} .rel cylinderOver_subset M n).hom (thomCup M u K h a) := by
  have h₁ := Cech.cohomologyMap_cup (proj (orbitMk G P)).continuous (punit_equivariant _)
    (Smith.smulPairing R M) (subset_union_right : K ⊆ ∅ ∪ K)
    (subset_union_right : cylinderOver K ⊆ ∅ ∪ cylinderOver K) (empty_subset _) subset_rfl
    subset_rfl h (euler u) a
  have h₂ := cohomologyMapOfSubset_cup (G := PUnit.{1}) (Smith.smulPairing R M)
    (subset_rfl : orbitCylBottom G P ∪ cylinderOver K ⊆ _)
    (subset_union_right : cylinderOver K ⊆ ∅ ∪ cylinderOver K) (empty_subset _) subset_rfl
    cylinderOver_subset h u ((cylinderPullback M K i).hom a)
  rw [cylinderPullback_euler] at h₁
  rw [cohomologyMapOfSubset_refl, ModuleCat.hom_id, LinearMap.id_apply] at h₂
  rw [thomCup_apply]
  exact h₁.trans h₂.symm

variable {u} (hu : EvenThom.IsThom (proj (orbitMk G P)).continuous u K)

/-- **The Thom isomorphism** `Ȟⁱ(B, K; M) ≅ Ȟⁿ(M_π, P ∪ M_π|K; M)`, `a ↦ u ∪ p^*a`, for
`d + i = n`. -/
def thomEquiv {i n : ℕ} (h : d + i = n) :
    Cech.cohomology PUnit.{1} (orbitRel.Quotient G P) K M i ≃ₗ[R]
      Cech.cohomology PUnit.{1} (OrbitCyl G P) (orbitCylBottom G P ∪ cylinderOver K) M n :=
  LinearEquiv.ofBijective (thomCup M u K h) (((EvenThom.isThom_iff _ u).1 hu M).1 i n h)

omit [T2Space P] [ParacompactSpace P] [T2Space (orbitRel.Quotient G P)]
  [ParacompactSpace (orbitRel.Quotient G P)] in
theorem thomEquiv_apply {i n : ℕ} (h : d + i = n)
    (a : Cech.cohomology PUnit.{1} (orbitRel.Quotient G P) K M i) :
    thomEquiv M hu h a = thomCup M u K h a :=
  rfl

/-- **The boundary map of the Gysin sequence** `∂ : Ȟⁿ(P, π⁻¹K; M) → Ȟⁱ(B, K; M)`, `d + i = n + 1`:
the connecting map of the triple `(M_π, P ∪ M_π|K, M_π|K)` followed by the inverse Thom
isomorphism. -/
def boundary {i n : ℕ} (h : d + i = n + 1) :
    Cech.cohomology PUnit.{1} P (orbitMk G P ⁻¹' K) M n →ₗ[R]
      Cech.cohomology PUnit.{1} (orbitRel.Quotient G P) K M i :=
  (thomEquiv M hu h).symm.toLinearMap ∘ₗ
    (cohomologyInConnecting PUnit.{1} .rel cylinderOver_subset M n).hom ∘ₗ
    (bottomEquiv M hK n).toLinearMap

theorem thomCup_boundary {i n : ℕ} (h : d + i = n + 1)
    (y : Cech.cohomology PUnit.{1} P (orbitMk G P ⁻¹' K) M n) :
    thomCup M u K h (boundary M hK hu h y) =
      (cohomologyInConnecting PUnit.{1} .rel cylinderOver_subset M n).hom (bottomEquiv M hK n y) :=
  LinearEquiv.apply_symm_apply (thomEquiv M hu h) _

include hK hu in
/-- **The Gysin sequence, exactness at `Ȟⁿ(B, K; M)`**, `d + i = n`:
`Ȟⁱ(B, K) --e ∪--> Ȟⁿ(B, K) --π^*--> Ȟⁿ(P, π⁻¹K)`. -/
theorem exact_eulerCup_pullback {i n : ℕ} (h : d + i = n) :
    Function.Exact (eulerCup M (euler u) K h) (orbitPullback M K n).hom :=
  exact_of_ladder
    (exact_cohomologyMapOfSubset_cohomologyToIn PUnit.{1} .rel cylinderOver_subset M n)
    (thomEquiv M hu h).surjective (bijective_cylinderPullback M n).1
    (bottomEquiv M hK n).injective (map_zero _) (fun a => cylinderPullback_eulerCup M u h a)
    (fun b => bottomEquiv_orbitPullback M hK n b)

/-- **The Gysin sequence, exactness at `Ȟⁿ(P, π⁻¹K; M)`**, `d + i = n + 1`:
`Ȟⁿ(B, K) --π^*--> Ȟⁿ(P, π⁻¹K) --∂--> Ȟⁱ(B, K)`. -/
theorem exact_pullback_boundary {i n : ℕ} (h : d + i = n + 1) :
    Function.Exact (orbitPullback M K n).hom (boundary M hK hu h) :=
  exact_of_ladder
    (exact_cohomologyToIn_connecting PUnit.{1} .rel cylinderOver_subset M n)
    (bijective_cylinderPullback M n).2 (bottomEquiv M hK n).injective
    (thomEquiv M hu h).injective (map_zero _) (fun b => bottomEquiv_orbitPullback M hK n b)
    (fun y => thomCup_boundary M hK hu h y)

/-- **The Gysin sequence, exactness at `Ȟⁱ(B, K; M)`**, `d + i = n + 1`:
`Ȟⁿ(P, π⁻¹K) --∂--> Ȟⁱ(B, K) --e ∪--> Ȟⁿ⁺¹(B, K)`. -/
theorem exact_boundary_eulerCup {i n : ℕ} (h : d + i = n + 1) :
    Function.Exact (boundary M hK hu h) (eulerCup M (euler u) K h) :=
  exact_of_ladder
    (exact_connecting_cohomologyMapOfSubset PUnit.{1} .rel cylinderOver_subset M n)
    (bottomEquiv M hK n).surjective (thomEquiv M hu h).injective
    (bijective_cylinderPullback M (n + 1)).1 (map_zero _)
    (fun y => thomCup_boundary M hK hu h y) (fun a => cylinderPullback_eulerCup M u h a)

include hK hu in
/-- **The Gysin sequence in the degrees `≤ d − 1`**: `π^* : Ȟⁿ(B, K; M) → Ȟⁿ(P, π⁻¹K; M)` is
injective for `n < d`. -/
theorem injective_orbitPullback {n : ℕ} (hn : n < d) :
    Function.Injective (orbitPullback M K n).hom := by
  have := (hu M).2 n hn
  have hi : Function.Injective
      (cohomologyToIn PUnit.{1} .rel (cylinderOver_subset (K := K)) M n).hom := by
    refine (injective_iff_map_eq_zero _).2 fun y hy => ?_
    obtain ⟨x, rfl⟩ := (exact_cohomologyMapOfSubset_cohomologyToIn PUnit.{1} .rel
      (cylinderOver_subset (K := K)) M n y).1 hy
    rw [Subsingleton.elim x 0, map_zero]
  have e : bottomEquiv M hK n ∘ (orbitPullback M K n).hom =
      (cohomologyToIn PUnit.{1} .rel cylinderOver_subset M n).hom ∘ (cylinderPullback M K n).hom :=
    funext fun b => bottomEquiv_orbitPullback M hK n b
  refine Function.Injective.of_comp (f := bottomEquiv M hK n) ?_
  rw [e]
  exact hi.comp (bijective_cylinderPullback M n).1

include hK hu in
/-- **The Gysin sequence in the degrees `< d − 1`**: `π^* : Ȟⁿ(B, K; M) → Ȟⁿ(P, π⁻¹K; M)` is
bijective for `n + 1 < d`. -/
theorem bijective_orbitPullback {n : ℕ} (hn : n + 1 < d) :
    Function.Bijective (orbitPullback M K n).hom := by
  refine ⟨injective_orbitPullback M hK hu (by omega), ?_⟩
  have := (hu M).2 (n + 1) hn
  have hs : Function.Surjective
      (cohomologyToIn PUnit.{1} .rel (cylinderOver_subset (K := K)) M n).hom := fun z =>
    (exact_cohomologyToIn_connecting PUnit.{1} .rel (cylinderOver_subset (K := K)) M n z).1
      (Subsingleton.elim _ _)
  have e : bottomEquiv M hK n ∘ (orbitPullback M K n).hom =
      (cohomologyToIn PUnit.{1} .rel cylinderOver_subset M n).hom ∘ (cylinderPullback M K n).hom :=
    funext fun b => bottomEquiv_orbitPullback M hK n b
  intro z
  obtain ⟨b, hb⟩ := (hs.comp (bijective_cylinderPullback M n).2) (bottomEquiv M hK n z)
  exact ⟨b, (bottomEquiv M hK n).injective ((congrFun e b).trans hb)⟩

end Sequence

end FreeGysin

end TopComb.BorelCech
