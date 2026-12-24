module

public import TopComb.ClassifyingSpaces.CircleActions.RelativeCohomologyModule
public import TopComb.BorelFreeModules.LerayHirschBasis
public import TopComb.Cohomology.IntegralLerayHirsch.Borel

/-!
# The Leray–Hirsch theorem for pairs in terms of bases, coefficients in a commutative ring

Let `P` be a pair, `g` a map from its ambient space to `Y` and `K` a commutative ring. If the
Leray–Hirsch maps `(a_{p,q,i}) ↦ ∑ g^* a_{p,q,i} ⌣ c p i` of classes `c p i ∈ Hᵖ(P; K)`, finitely
many in every degree, are bijective, the classes form a basis of `H*(P; K)` over `H*(Y; K)`
(`TopComb.SerrePages.exists_basis_pairPullbackModule`). For fields this is
`TopComb.exists_basis_pairPullbackModule`; the proof is the same.

For a principal ideal domain `k` and a pair `(F, A)` with `H_*(F, A; k)` finitely generated in every
degree, classes of `(F_G, A_G)` that restrict to a basis of `H*(F, A; k)` form a basis of
`H*(F_G, A_G; k)` over `H*(BG; k)` (`TopComb.SerrePages.exists_basis_borelPair`).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Set TopCat Topology TauCeti AlgebraicTopology Module MonoidalCategory

namespace TopComb.SerrePages

section Family

open PairCohomology

variable {K : Type} [CommRing K] {P : TopPair.{0}} {Y : TopCat.{0}} (g : P.fst ⟶ Y) {ι : ℕ → Type}
  (c : ∀ p, ι p → PairCohomology.Group K P p)

/-- The total cohomology `H*(P; K)` of a pair as a module over `H*(Y; K)` through a map `g` from the
ambient space to `Y`: `a · y = g^* a ⌣ y`. -/
abbrev pairPullbackModule : Module (CohomologyRing K Y) (Total K P) :=
  Module.compHom _ (cohomologyRingMap (K := K) g).toRingHom

/-- The Leray–Hirsch map `(a_{p,i}) ↦ ∑ g^* a_{p,i} · c p i` of a family of relative classes with
values in the total cohomology. -/
def familyPairLerayHirsch : ((Σ p, ι p) →₀ CohomologyRing K Y) →ₗ[K] Total K P :=
  Finsupp.lsum K fun s ↦
    (LinearMap.toSpanSingleton (CohomologyRing K P.fst) (Total K P) (of s.1 (c s.1 s.2))
      ).restrictScalars K ∘ₗ (cohomologyRingMap g).toLinearMap

theorem familyPairLerayHirsch_single (s : Σ p, ι p) (x : CohomologyRing K Y) :
    familyPairLerayHirsch g c (Finsupp.single s x) =
      cohomologyRingMap g x • of s.1 (c s.1 s.2) :=
  Finsupp.lsum_single K _ s x

variable [∀ p, Fintype (ι p)]

omit [∀ p, Fintype (ι p)] in
/-- The relative cup product with the right unitor as pairing of values is the product of the graded
module. -/
theorem pairSingularCup_rightUnitor_eq {p q n : ℕ} (h : p + q = n) (a : CohomologyGroup K P.fst p)
    (b : PairCohomology.Group K P q) :
    P.singularCup K (λ_ (𝟙_ (ModuleCat.{0} K))).inv (ρ_ (ModuleCat.of K K)).hom p q n h a b =
      cup h a b := by
  have h' : (ρ_ (𝟙_ (ModuleCat.{0} K))).hom = (λ_ (𝟙_ (ModuleCat.{0} K))).hom :=
    unitors_equal.symm
  exact congrArg (fun μ : 𝟙_ (ModuleCat.{0} K) ⊗ 𝟙_ (ModuleCat.{0} K) ⟶ 𝟙_ (ModuleCat.{0} K) ↦
    P.singularCup K (λ_ (𝟙_ (ModuleCat.{0} K))).inv μ p q n h a b) h'

theorem pairLerayHirsch_single {m : ℕ} [DecidableEq (LHIndex ι m)] (j₀ : LHIndex ι m)
    (a : CohomologyGroup K Y j₀.1.1.2) :
    pairLerayHirsch (ModuleCat.of K K) P g c m (Pi.single j₀ a) =
      cup j₀.add_eq (cohomologyMap g j₀.1.1.2 a) (c j₀.1.1.1 j₀.2) := by
  rw [pairLerayHirsch_apply, Finset.sum_eq_single j₀ (fun b _ hb ↦ by
    rw [Pi.single_eq_of_ne hb, map_zero]) (by simp), Pi.single_eq_same, TopPair.pullbackCup_apply]
  exact pairSingularCup_rightUnitor_eq _ _ _

/-- The components of the Leray–Hirsch map of a family are the Leray–Hirsch maps in the single
degrees. -/
theorem familyPairLerayHirsch_apply (f : (Σ p, ι p) →₀ CohomologyRing K Y) (m : ℕ) :
    familyPairLerayHirsch g c f m = pairLerayHirsch (ModuleCat.of K K) P g c m
      (fun j ↦ f ⟨j.1.1.1, j.2⟩ j.1.1.2) := by
  classical
  induction f using Finsupp.induction_linear with
  | zero =>
    rw [map_zero]
    exact (map_zero (pairLerayHirsch (ModuleCat.of K K) P g c m)).symm
  | add f f' hf hf' =>
    rw [map_add]
    refine (congrArg₂ (· + ·) hf hf').trans ?_
    exact (map_add (pairLerayHirsch (ModuleCat.of K K) P g c m) _ _).symm
  | single s x =>
    obtain ⟨p, i⟩ := s
    rw [familyPairLerayHirsch_single]
    induction x using DirectSum.induction_on with
    | zero =>
      rw [map_zero, zero_smul, Finsupp.single_zero]
      exact (map_zero (pairLerayHirsch (ModuleCat.of K K) P g c m)).symm
    | add x y hx hy =>
      rw [map_add, add_smul, Finsupp.single_add]
      refine (congrArg₂ (· + ·) hx hy).trans ?_
      exact (map_add (pairLerayHirsch (ModuleCat.of K K) P g c m) _ _).symm
    | of q a =>
      change (cohomologyRingMap g (cohomologyOf q a) • of p (c p i)) m = _
      rw [cohomologyRingMap_of, cohomologyOf_smul_of (n := q + p) rfl]
      by_cases hm : q + p = m
      · subst hm
        refine (DirectSum.of_eq_same _ _).trans ?_
        let j₀ : LHIndex ι (q + p) := ⟨⟨(p, q), add_comm p q⟩, i⟩
        have h : (fun j : LHIndex ι (q + p) ↦ (Finsupp.single (⟨p, i⟩ : Σ p, ι p)
            (cohomologyOf q a) : (Σ p, ι p) →₀ CohomologyRing K Y) ⟨j.1.1.1, j.2⟩ j.1.1.2) =
              Pi.single j₀ a := by
          funext j
          obtain ⟨⟨⟨p', q'⟩, hpq⟩, i'⟩ := j
          by_cases hp : (⟨p, i⟩ : Σ p, ι p) = ⟨p', i'⟩
          · cases hp
            obtain rfl : q' = q := by simp only at hpq; omega
            refine Eq.trans ?_ (Pi.single_eq_same (M := fun j : LHIndex ι (q' + p) ↦
              CohomologyGroup K Y j.1.1.2) j₀ a).symm
            simp only [Finsupp.single_eq_same]
            exact DirectSum.of_eq_same _ _
          · rw [Pi.single_eq_of_ne fun h ↦ hp
              (congrArg (fun j : LHIndex ι (q + p) ↦ (⟨j.1.1.1, j.2⟩ : Σ p, ι p)) h).symm]
            simp only [Finsupp.single_eq_of_ne' hp]
            rfl
        refine Eq.trans ?_ (congrArg _ h.symm)
        exact (pairLerayHirsch_single g c j₀ a).symm
      · refine (DirectSum.of_eq_of_ne _ _ _ (Ne.symm hm)).trans ?_
        refine Eq.trans (map_zero (pairLerayHirsch (ModuleCat.of K K) P g c m)).symm
          (congrArg _ (funext fun j ↦ ?_))
        obtain ⟨⟨⟨p', q'⟩, hpq⟩, i'⟩ := j
        by_cases hp : (⟨p, i⟩ : Σ p, ι p) = ⟨p', i'⟩
        · cases hp
          have hq : q' ≠ q := fun h ↦ hm (by simp only at hpq; omega)
          simp only [Finsupp.single_eq_same]
          exact (DirectSum.of_eq_of_ne q q' a hq).symm
        · simp only [Finsupp.single_eq_of_ne' hp]
          rfl

theorem bijective_familyPairLerayHirsch
    (h : ∀ m, Function.Bijective (pairLerayHirsch (ModuleCat.of K K) P g c m)) :
    Function.Bijective (familyPairLerayHirsch g c) := by
  classical
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun f hf ↦ Finsupp.ext fun s ↦ DFinsupp.ext fun q ↦ ?_
    obtain ⟨p, i⟩ := s
    have h₀ := (familyPairLerayHirsch_apply g c f (p + q)).symm.trans
      (congrArg (fun x : Total K P ↦ x (p + q)) hf)
    exact congrFun ((h (p + q)).1 (h₀.trans (map_zero _).symm)) ⟨⟨(p, q), rfl⟩, i⟩
  · intro y
    induction y using DirectSum.induction_on with
    | zero => exact ⟨0, map_zero _⟩
    | add y z hy hz =>
      obtain ⟨a, rfl⟩ := hy
      obtain ⟨b, rfl⟩ := hz
      exact ⟨a + b, map_add _ _ _⟩
    | of m b =>
      obtain ⟨a, rfl⟩ := (h m).2 b
      refine ⟨∑ j : LHIndex ι m, Finsupp.single ⟨j.1.1.1, j.2⟩ (cohomologyOf j.1.1.2 (a j)), ?_⟩
      rw [map_sum, pairLerayHirsch_apply]
      refine Eq.trans ?_ (map_sum (of m) _ _).symm
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [familyPairLerayHirsch_single, cohomologyRingMap_of, cohomologyOf_smul_of j.add_eq]
      refine congrArg _ (Eq.trans ?_ (TopPair.pullbackCup_apply _ _ _ _ _).symm)
      exact (pairSingularCup_rightUnitor_eq _ _ _).symm

/-- **The Leray–Hirsch theorem for pairs in terms of bases.** If the Leray–Hirsch maps of the
relative classes `c p i` are bijective in every degree, the classes form a basis of `H*(P; K)` over
`H*(Y; K)`. -/
theorem exists_basis_pairPullbackModule
    (h : ∀ m, Function.Bijective (pairLerayHirsch (ModuleCat.of K K) P g c m)) :
    letI := pairPullbackModule (K := K) g
    ∃ b : Basis (Σ p, ι p) (CohomologyRing K Y) (Total K P),
      ∀ s, b s = of s.1 (c s.1 s.2) := by
  let _ := pairPullbackModule (K := K) g
  let φ : ((Σ p, ι p) →₀ CohomologyRing K Y) →ₗ[CohomologyRing K Y] Total K P :=
    { toFun := familyPairLerayHirsch g c
      map_add' := map_add _
      map_smul' := fun a f ↦ by
        induction f using Finsupp.induction_linear with
        | zero => rw [smul_zero, map_zero, smul_zero]
        | add f f' hf hf' => rw [smul_add, map_add, hf, hf', map_add, smul_add]
        | single s x =>
          rw [Finsupp.smul_single, familyPairLerayHirsch_single, familyPairLerayHirsch_single,
            smul_eq_mul, map_mul, mul_smul]
          rfl }
  refine ⟨Basis.ofRepr (LinearEquiv.ofBijective φ (bijective_familyPairLerayHirsch g c h)).symm,
    fun s ↦ ?_⟩
  refine (familyPairLerayHirsch_single g c s 1).trans ?_
  rw [map_one, one_smul]

end Family

section BorelBasis

open PairCohomology IntegralLerayHirsch

variable {G : Type} [Group G] {F : Type} [TopologicalSpace F] [MulAction G F]
  [ContinuousConstSMul G F] (A : SubMulAction G F) {k : Type} [CommRing k] [IsDomain k]
  [IsPrincipalIdealRing k]

/-- **Bases of the equivariant cohomology of a pair, principal ideal domains.** Let `H_*(F, A; k)`
be finitely generated in every degree. Classes `c p i ∈ Hᵖ(F_G, A_G; k)`, finitely many in every
degree, whose restrictions to the fibre form a basis of `Hᵖ(F, A; k)` for every `p` are a basis of
`H*(F_G, A_G; k)` over `H*(BG; k)`. -/
theorem exists_basis_borelPair {ι : ℕ → Type} [∀ p, Fintype (ι p)]
    (hA : HasFiniteHomology (F := TopCat.of F) k (A : Set F))
    (c : ∀ p, ι p → PairCohomology.Group k (borelPair A) p) (e : universalGSpace G)
    (hc : ∀ p : ℕ,
      LinearIndependent k
          (fun i ↦ TopPair.singularCohomologyMap (borelPairFiberInclAt A e) p (c p i)) ∧
        ⊤ ≤ Submodule.span k (range fun i ↦
          TopPair.singularCohomologyMap (borelPairFiberInclAt A e) p (c p i))) :
    letI := pairPullbackModule (K := k) (P := borelPair A) (Y := TopCat.of (classifyingSpace G))
      (TopCat.ofHom (borelBaseProj G F))
    ∃ b : Basis (Σ p, ι p) (CohomologyRing k (TopCat.of (classifyingSpace G)))
        (Total k (borelPair A)),
      ∀ s, b s = PairCohomology.of s.1 (c s.1 s.2) :=
  exists_basis_pairPullbackModule (P := borelPair A) (Y := TopCat.of (classifyingSpace G)) _ c
    (bijective_borelBaseProj A hA c e hc)

end BorelBasis

end TopComb.SerrePages
