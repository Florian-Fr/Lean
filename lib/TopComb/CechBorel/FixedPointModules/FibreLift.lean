module

public import TopComb.CechBorel.FixedPointModules.PairLocalization
public import TopComb.ClassifyingSpaces.FiniteSkeleta.PairDoubles
public import TopComb.RelativeLerayHirsch.Borel

/-!
# Extension of scalars for pairs whose cohomology lifts

Let `G` be a discrete group, `K` a field and `(F, B)` a pair of `G`-spaces with finite dimensional
groups `Hⁿ(F, B; K)`, and suppose that the classes of `H*(F, B; K)` lift to `H*_G(F, B; K)`. By the
Leray–Hirsch theorem the lifts of a basis are a basis of `H*_G(F, B; K)` over `H*(BG; K)`. So for a
linear functional `η` on `H*(BG; K)` the classes of the lifts span
`H*_G(F, B; K) ⊗_{H*(BG; K)} K_η`, and if `η` vanishes in the degrees that are not divisible by `m`,
this respects the residue classes of the degrees modulo `m`.

* `TopComb.FixedPointModules.fibreRestriction`: the restriction `H*_G(F, B; K) → H*(F, B; K)`;
* `TopComb.FixedPointModules.liftClasses`: the map `H*(F, B; K) → H*_G(F, B; K)` given by lifts;
* `TopComb.FixedPointModules.mk_mem_map_liftClasses`: the generation statement;
* `TopComb.FixedPointModules.bijective_of_triangular`: a linear map of a graded module that is the
  identity up to terms of lower degree is bijective.

This is a part of T. tom Dieck, *Transformation Groups* (de Gruyter 1987), III.(4.34).
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti AlgebraicTopology Set MonoidalCategory
open TopComb.RelativeDouble
open scoped DirectSum

namespace TopComb.FixedPointModules

/-! ### Triangular maps -/

section Triangular

variable {K : Type*} [CommRing K] {V : ℕ → Type*} [∀ n, AddCommGroup (V n)] [∀ n, Module K (V n)]
  {f : (⨁ n, V n) →ₗ[K] ⨁ n, V n}

/-- An endomorphism of a graded module that maps a homogeneous element of degree `n` to itself, up
to a sum of elements of lower degree, is bijective. -/
theorem bijective_of_triangular
    (h₁ : ∀ (n i : ℕ) (x : V n), n < i → f (DirectSum.lof K ℕ V n x) i = 0)
    (h₂ : ∀ (n : ℕ) (x : V n), f (DirectSum.lof K ℕ V n x) n = x) : Function.Bijective f := by
  classical
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
    by_contra hne
    have hs : x.support.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      exact fun h ↦ hne (DFinsupp.support_eq_empty.1 h)
    let m := x.support.max' hs
    have hm : x m ≠ 0 := DFinsupp.mem_support_iff.1 (x.support.max'_mem hs)
    refine hm ?_
    have h₃ : f x m = x m := by
      conv_lhs => rw [← DirectSum.sum_support_of x, map_sum]
      rw [DirectSum.sum_apply, Finset.sum_eq_single m]
      · exact h₂ m (x m)
      · intro j hj hjm
        exact h₁ j m (x j) (lt_of_le_of_ne (x.support.le_max' j hj) hjm)
      · exact fun h ↦ absurd (x.support.max'_mem hs) h
    rw [← h₃, hx, DirectSum.zero_apply]
  · suffices h : ∀ (n : ℕ) (y : V n), DirectSum.lof K ℕ V n y ∈ LinearMap.range f by
      intro y
      rw [← LinearMap.mem_range, ← DirectSum.sum_support_of y]
      exact Submodule.sum_mem _ fun n _ ↦ h n (y n)
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro y
      let z := f (DirectSum.lof K ℕ V n y) - DirectSum.lof K ℕ V n y
      have hz : z ∈ LinearMap.range f := by
        rw [← DirectSum.sum_support_of z]
        refine Submodule.sum_mem _ fun i hi ↦ ?_
        rcases lt_trichotomy i n with h | h | h
        · exact ih i h (z i)
        · subst h
          refine absurd ?_ (DFinsupp.mem_support_iff.1 hi)
          change f (DirectSum.lof K ℕ V i y) i - DirectSum.lof K ℕ V i y i = 0
          rw [h₂, sub_eq_zero]
          exact (DirectSum.of_eq_same i y).symm
        · refine absurd ?_ (DFinsupp.mem_support_iff.1 hi)
          change f (DirectSum.lof K ℕ V n y) i - DirectSum.lof K ℕ V n y i = 0
          rw [h₁ n i y h, zero_sub, neg_eq_zero]
          exact DirectSum.of_eq_of_ne _ _ _ h.ne'
      have h := Submodule.sub_mem _ (LinearMap.mem_range_self f (DirectSum.lof K ℕ V n y)) hz
      rwa [sub_sub_cancel] at h

end Triangular

/-! ### The restriction to the fibre and lifts -/

/-- The product `g^*a ⌣ u` with the class of a base. -/
theorem pullbackCup_eq_cup {K : Type} [CommRing K] (P : TopPair.{0}) {Z : TopCat.{0}}
    (g : P.fst ⟶ Z) {n q m : ℕ} (h : q + n = m) (u : PairCohomology.Group K P n)
    (a : CohomologyGroup K Z q) :
    P.pullbackCup (ModuleCat.of K K) g n q m h u a =
      PairCohomology.cup h (cohomologyMap g q a) u := by
  have h₁ : (ρ_ (ModuleCat.of K K)).hom = (λ_ (𝟙_ (ModuleCat.{0} K))).hom :=
    (unitors_equal (C := ModuleCat.{0} K)).symm
  refine (TopPair.pullbackCup_apply P g h u a).trans ?_
  exact congrArg (fun φ ↦ P.singularCup K (λ_ (𝟙_ (ModuleCat.{0} K))).inv φ q n m h
    (cohomologyMap g q a) u) h₁

section Lift

variable (K : Type) [Field K] {G : Type} [Group G] {F : Type} [TopologicalSpace F] [MulAction G F]
  [ContinuousConstSMul G F] (B : SubMulAction G F)

/-- The groups `Hⁿ(F, B; K)`, without group action. -/
abbrev PlainGroup (n : ℕ) : Type := PairCohomology.Group K (pair (B : Set F)) n

/-- **The restriction to the fibre** `Hⁿ_G(F, B; K) → Hⁿ(F, B; K)` along `f ↦ [e, f]`, for the base
point `e` of `EG`. -/
def fibreRestriction (n : ℕ) :
    PairCohomology.Group K (borelPair B) n →ₗ[K] PlainGroup K B n :=
  (TopPair.singularCohomologyMap (R := ModuleCat.of K K) (k := K) (M := ModuleCat.of K K)
    (borelPairFiberInclAt B (universalGSpaceBasepoint G)) n).hom

variable {K B} (l : ∀ n, PlainGroup K B n →ₗ[K] PairCohomology.Group K (borelPair B) n)

/-- The map `H*(F, B; K) → H*_G(F, B; K)` given by linear maps in the single degrees. -/
def liftClasses : (⨁ n, PlainGroup K B n) →ₗ[K] PairTotal K B :=
  DirectSum.toModule K ℕ _ fun n ↦ PairCohomology.of n ∘ₗ l n

/-- The map on a homogeneous class. -/
theorem liftClasses_of (n : ℕ) (y : PlainGroup K B n) :
    liftClasses l (PairCohomology.of n y) = PairCohomology.of n (l n y) :=
  DirectSum.toModule_lof K n y

variable (η : BaseRing K G →ₗ[K] K)

/-- The map `H*(F, B; K) → H*_G(F, B; K) ⊗_{H*(BG; K)} K_η` given by linear maps in the single
degrees. -/
def liftSpecialized : (⨁ n, PlainGroup K B n) →ₗ[K] PairSpecialized K B η :=
  (scalarRelations (pairAction K B) η).mkQ ∘ₗ liftClasses l

variable (hl : ∀ n y, fibreRestriction K B n (l n y) = y)
  (hfin : ∀ n, Module.Finite K (PlainGroup K B n))

include hl hfin

/-- **Generation by lifts**: let `l` be a linear section of the restriction to the fibre, and let
`η` vanish in the degrees that are not divisible by `m`. The class in
`H*_G(F, B; K) ⊗_{H*(BG; K)} K_η` of an element of degree `n` is the class of a lift of a sum of
elements of `H*(F, B; K)` of degrees congruent to `n` modulo `m`. -/
theorem mk_mem_map_liftClasses {m : ℕ} (hη : ∀ a, ¬ m ∣ a → ∀ b, η (cohomologyOf a b) = 0) (n : ℕ)
    (x : PairCohomology.Group K (borelPair B) n) :
    (Submodule.Quotient.mk (PairCohomology.of n x) : PairSpecialized K B η) ∈
      (LinearMap.range (residueProjection (K := K) m (PlainGroup K B) n)).map
        (liftSpecialized l η) := by
  classical
  let β := fun i ↦ Module.finBasis K (PlainGroup K B i)
  have hβ (i : ℕ) : (fun j ↦ TopPair.singularCohomologyMap (R := ModuleCat.of K K) (k := K)
      (M := ModuleCat.of K K) (borelPairFiberInclAt B (universalGSpaceBasepoint G)) i
        (l i (β i j))) = β i := funext fun j ↦ hl i (β i j)
  obtain ⟨a, ha⟩ := (bijective_pairLerayHirsch_borelBaseProj B (k := K)
    (fun i j ↦ l i (β i j)) (universalGSpaceBasepoint G) (fun i ↦ by
      rw [hβ i]
      exact ⟨(β i).linearIndependent, (β i).span_eq.ge⟩) n).2 x
  have hx : (Submodule.Quotient.mk (PairCohomology.of n x) : PairSpecialized K B η) =
      ∑ j : LHIndex _ n, Submodule.Quotient.mk (PairCohomology.of n
        ((borelPair B).pullbackCup (ModuleCat.of K K) (TopCat.ofHom (borelBaseProj G F))
          j.1.1.1 j.1.1.2 n j.add_eq (l j.1.1.1 (β j.1.1.1 j.2)) (a j))) := by
    have h := congrArg (fun z ↦ (scalarRelations (pairAction K B) η).mkQ (PairCohomology.of n z))
      (ha.symm.trans (pairLerayHirsch_apply (ModuleCat.of K K) (borelPair B)
        (Y := TopCat.of (classifyingSpace G)) (TopCat.ofHom (borelBaseProj G F))
        (fun i j ↦ l i (β i j)) n a))
    refine h.trans ?_
    rw [map_sum, map_sum]
    rfl
  rw [hx]
  refine Submodule.sum_mem _ fun j _ ↦ ?_
  let y : PlainGroup K B j.1.1.1 := β j.1.1.1 j.2
  have h₁ : PairCohomology.of n ((borelPair B).pullbackCup (ModuleCat.of K K)
      (TopCat.ofHom (borelBaseProj G F)) j.1.1.1 j.1.1.2 n j.add_eq (l j.1.1.1 y) (a j)) =
        pairAction K B (cohomologyOf j.1.1.2 (a j)) (PairCohomology.of j.1.1.1 (l _ y)) := by
    refine Eq.trans ?_ (pairAction_of_eq K B j.add_eq (a j) (l _ y)).symm
    exact congrArg (PairCohomology.of n) (pullbackCup_eq_cup (borelPair B)
      (TopCat.ofHom (borelBaseProj G F)) j.add_eq _ _)
  have h₂ : (Submodule.Quotient.mk (PairCohomology.of n
      ((borelPair B).pullbackCup (ModuleCat.of K K) (TopCat.ofHom (borelBaseProj G F))
        j.1.1.1 j.1.1.2 n j.add_eq (l j.1.1.1 y) (a j))) : PairSpecialized K B η) =
      η (cohomologyOf j.1.1.2 (a j)) • Submodule.Quotient.mk
        (PairCohomology.of j.1.1.1 (l j.1.1.1 y)) :=
    (congrArg (Submodule.Quotient.mk (p := scalarRelations (pairAction K B) η)) h₁).trans
      (ScalarQuotient.mk_apply _ _)
  rw [h₂]
  by_cases hm : m ∣ j.1.1.2
  · refine Submodule.smul_mem _ _ ⟨PairCohomology.of j.1.1.1 y, ⟨PairCohomology.of j.1.1.1 y, ?_⟩,
      ?_⟩
    · have hn : ((n : ℕ) : ZMod m) = (j.1.1.1 : ℕ) := by
        have h₃ := congrArg (Nat.cast (R := ZMod m)) j.add_eq
        rwa [Nat.cast_add, (ZMod.natCast_eq_zero_iff _ _).2 hm, zero_add, eq_comm] at h₃
      rw [hn]
      exact residueProjection_lof_self (K := K) _ y
    · exact congrArg (Submodule.Quotient.mk) (liftClasses_of l _ y)
  · rw [hη _ hm, zero_smul]
    exact Submodule.zero_mem _

/-- The classes of the lifts span the extension of scalars. -/
theorem surjective_liftSpecialized : Function.Surjective (liftSpecialized l η) := by
  intro q
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  rw [← LinearMap.mem_range]
  induction x using DirectSum.induction_on with
  | zero => exact Submodule.zero_mem _
  | add x y hx hy => exact Submodule.add_mem _ hx hy
  | of n x =>
    obtain ⟨y, -, hy⟩ := mk_mem_map_liftClasses l η hl hfin (m := 1)
      (fun a ha ↦ absurd (one_dvd a) ha) n x
    exact ⟨y, hy⟩

/-- **The graded pieces**: if `η` vanishes in the degrees that are not divisible by `m`, the part of
`H*_G(F, B; K) ⊗_{H*(BG; K)} K_η` in a residue class `d` consists of the classes of the lifts of
elements of `H*(F, B; K)` with degrees in `d`. -/
theorem map_liftSpecialized {m : ℕ} (hη : ∀ a, ¬ m ∣ a → ∀ b, η (cohomologyOf a b) = 0)
    (d : ZMod m) :
    (LinearMap.range (residueProjection (K := K) m (PlainGroup K B) d)).map
      (liftSpecialized l η) = PairSpecialized.part K m d := by
  apply le_antisymm
  · rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩
    refine ⟨liftClasses l (residueProjection m _ d y), ⟨liftClasses l y, ?_⟩, rfl⟩
    refine (residueProjection_comm (liftClasses l) (fun n i z hi ↦ ?_) d y).symm
    refine (congrArg (fun w : PairTotal K B ↦ w i) (liftClasses_of l n z)).trans ?_
    refine DirectSum.of_eq_of_ne _ _ _ ?_
    rintro rfl
    exact hi rfl
  · rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    induction x using DirectSum.induction_on with
    | zero => rw [map_zero, map_zero]; exact Submodule.zero_mem _
    | add x y hx hy => rw [map_add, map_add]; exact Submodule.add_mem _ hx hy
    | of n x =>
      by_cases hn : (n : ZMod m) = d
      · subst hn
        change (scalarRelations (pairAction K B) η).mkQ (residueProjection m _ _
          (DirectSum.lof K ℕ _ n x)) ∈ _
        rw [residueProjection_lof_self]
        exact mk_mem_map_liftClasses l η hl hfin hη n x
      · change (scalarRelations (pairAction K B) η).mkQ (residueProjection m _ _
          (DirectSum.lof K ℕ _ n x)) ∈ _
        rw [residueProjection_lof_of_ne hn, map_zero]
        exact Submodule.zero_mem _

end Lift

end TopComb.FixedPointModules
