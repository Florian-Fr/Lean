module

public import TopComb.ClassifyingSpaces.CyclicPeriodicity.ProductMonomials
public import TopComb.Cohomology.BorelLerayHirsch

/-!
# Bases of cohomology rings over the cohomology ring of the base

For a map `g : E → Y` the cohomology ring `H*(E; K)` is a module over `H*(Y; K)` through `g^*`
(`pullbackModule`). If the Leray-Hirsch maps of a family of classes `c p i ∈ Hᵖ(E; K)` are
bijective in every degree, the classes form a basis of this module (`exists_basis_pullbackModule`).

For a discrete group `G`, a field `k` and a `G`-space `X` whose cohomology groups are finite
dimensional this applies to the projection `X_G → BG` of the Borel construction: classes of
`H*_G(X; k)` whose restrictions to the fibre form a `k`-basis of `H*(X; k)` are a basis of
`H*_G(X; k)` over `H*(BG; k)` (`exists_basis_borelCohomologyRing`). If the restriction to the
fibre is surjective, `H*_G(X; k)` is a free `H*(BG; k)`-module (`free_borelCohomologyRing`).

This is part of III.(1.18) of T. tom Dieck, *Transformation Groups*, p. 182.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicTopology TauCeti Module TopCat

namespace TopComb

section Family

variable {K : Type} [Field K] {E Y : TopCat.{0}} (g : E ⟶ Y) {ι : ℕ → Type} [∀ p, Fintype (ι p)]
  (c : ∀ p, ι p → CohomologyGroup K E p)

/-- The Leray-Hirsch map `(a_{p,i}) ↦ ∑ g^* a_{p,i} · c p i` of a family of classes, with values
in the cohomology ring. -/
def familyLerayHirsch : ((Σ p, ι p) →₀ CohomologyRing K Y) →ₗ[K] CohomologyRing K E :=
  Finsupp.lsum K fun s ↦
    LinearMap.mulRight K (cohomologyOf s.1 (c s.1 s.2)) ∘ₗ (cohomologyRingMap g).toLinearMap

omit [∀ p, Fintype (ι p)] in
/-- The Leray-Hirsch map of a family on a single class. -/
theorem familyLerayHirsch_single (s : Σ p, ι p) (x : CohomologyRing K Y) :
    familyLerayHirsch g c (Finsupp.single s x) =
      cohomologyRingMap g x * cohomologyOf s.1 (c s.1 s.2) :=
  Finsupp.lsum_single K _ s x

/-- The components of the Leray-Hirsch map of a family are the Leray-Hirsch maps in the single
degrees. -/
theorem familyLerayHirsch_apply (f : (Σ p, ι p) →₀ CohomologyRing K Y) (m : ℕ) :
    familyLerayHirsch g c f m = absLerayHirsch (ModuleCat.of K K) E g c m
      (fun j ↦ f ⟨j.1.1.1, j.2⟩ j.1.1.2) := by
  classical
  induction f using Finsupp.induction_linear with
  | zero =>
    rw [map_zero]
    exact (map_zero (absLerayHirsch (ModuleCat.of K K) E g c m)).symm
  | add f f' hf hf' =>
    rw [map_add]
    refine (congrArg₂ (· + ·) hf hf').trans ?_
    exact (map_add (absLerayHirsch (ModuleCat.of K K) E g c m) _ _).symm
  | single s x =>
    obtain ⟨p, i⟩ := s
    rw [familyLerayHirsch_single]
    induction x using DirectSum.induction_on with
    | zero =>
      rw [map_zero, zero_mul, Finsupp.single_zero]
      exact (map_zero (absLerayHirsch (ModuleCat.of K K) E g c m)).symm
    | add x y hx hy =>
      rw [map_add, add_mul, Finsupp.single_add]
      refine (congrArg₂ (· + ·) hx hy).trans ?_
      exact (map_add (absLerayHirsch (ModuleCat.of K K) E g c m) _ _).symm
    | of q a =>
      change (cohomologyRingMap g (cohomologyOf q a) * cohomologyOf p (c p i)) m = _
      rw [cohomologyRingMap_of, cohomologyOf_mul (n := q + p) rfl]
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
        exact ((absLerayHirsch_single (ModuleCat.of K K) E g c j₀ a).trans
          (singularCup_rightUnitor_eq _ _ _)).symm
      · refine (DirectSum.of_eq_of_ne _ _ _ (Ne.symm hm)).trans ?_
        refine Eq.trans (map_zero (absLerayHirsch (ModuleCat.of K K) E g c m)).symm
          (congrArg _ (funext fun j ↦ ?_))
        obtain ⟨⟨⟨p', q'⟩, hpq⟩, i'⟩ := j
        by_cases hp : (⟨p, i⟩ : Σ p, ι p) = ⟨p', i'⟩
        · cases hp
          have hq : q' ≠ q := fun h ↦ hm (by simp only at hpq; omega)
          simp only [Finsupp.single_eq_same]
          exact (DirectSum.of_eq_of_ne q q' a hq).symm
        · simp only [Finsupp.single_eq_of_ne' hp]
          rfl

/-- The Leray-Hirsch map of a family with values in the cohomology ring is bijective if the
Leray-Hirsch maps in the single degrees are. -/
theorem bijective_familyLerayHirsch
    (h : ∀ m, Function.Bijective (absLerayHirsch (ModuleCat.of K K) E g c m)) :
    Function.Bijective (familyLerayHirsch g c) := by
  classical
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun f hf ↦ Finsupp.ext fun s ↦ DFinsupp.ext fun q ↦ ?_
    obtain ⟨p, i⟩ := s
    have h₀ := (familyLerayHirsch_apply g c f (p + q)).symm.trans
      (congrArg (fun x : CohomologyRing K E ↦ x (p + q)) hf)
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
      rw [map_sum, absLerayHirsch_apply]
      refine Eq.trans ?_ (map_sum (cohomologyOf m) _ _).symm
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [familyLerayHirsch_single, cohomologyRingMap_of, cohomologyOf_mul j.add_eq]
      exact congrArg _ (singularCup_rightUnitor_eq _ _ _).symm

/-- The cohomology ring `H*(E; K)` as a module over `H*(Y; K)` through `g^*`:
`a · y = g^* a ⌣ y`. -/
abbrev pullbackModule : Module (CohomologyRing K Y) (CohomologyRing K E) :=
  Module.compHom _ (cohomologyRingMap (K := K) g).toRingHom

/-- **The Leray-Hirsch theorem in terms of bases.** If the Leray-Hirsch maps of the classes `c p i`
are bijective in every degree, the classes form a basis of `H*(E; K)` over `H*(Y; K)`. -/
theorem exists_basis_pullbackModule
    (h : ∀ m, Function.Bijective (absLerayHirsch (ModuleCat.of K K) E g c m)) :
    letI := pullbackModule (K := K) g
    ∃ b : Basis (Σ p, ι p) (CohomologyRing K Y) (CohomologyRing K E),
      ∀ s, b s = cohomologyOf s.1 (c s.1 s.2) := by
  let _ := pullbackModule (K := K) g
  let φ : ((Σ p, ι p) →₀ CohomologyRing K Y) →ₗ[CohomologyRing K Y] CohomologyRing K E :=
    { toFun := familyLerayHirsch g c
      map_add' := map_add _
      map_smul' := fun a f ↦ by
        induction f using Finsupp.induction_linear with
        | zero => rw [smul_zero, map_zero, smul_zero]
        | add f f' hf hf' => rw [smul_add, map_add, hf, hf', map_add, smul_add]
        | single s x =>
          rw [Finsupp.smul_single, familyLerayHirsch_single, familyLerayHirsch_single, smul_eq_mul,
            map_mul, mul_assoc]
          rfl }
  refine ⟨Basis.ofRepr (LinearEquiv.ofBijective φ (bijective_familyLerayHirsch g c h)).symm,
    fun s ↦ ?_⟩
  refine (familyLerayHirsch_single g c s 1).trans ?_
  rw [map_one, one_mul]

end Family

section Borel

variable {G X : Type} [Group G] [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]
  {k : Type} [Field k]

/-- **Bases of equivariant cohomology.** Let `Hᵖ(X; k)` be finite dimensional for all `p`. Classes
`c p i ∈ Hᵖ_G(X; k)` whose restrictions to the fibre form a basis of `Hᵖ(X; k)` for every `p` are a
basis of `H*_G(X; k)` over `H*(BG; k)`. -/
theorem exists_basis_borelCohomologyRing {ι : ℕ → Type} [∀ p, Fintype (ι p)]
    (c : ∀ p, ι p → CohomologyGroup k (TopCat.of (borelSpace G X)) p)
    (hX : ∀ p, Module.Finite k (CohomologyGroup k (TopCat.of X) p))
    (hc : ∀ p, LinearIndependent k
        (fun i ↦ cohomologyMap (K := k) (ofHom (borelFiberIncl G X)) p (c p i)) ∧
      ⊤ ≤ Submodule.span k (Set.range fun i ↦
        cohomologyMap (K := k) (ofHom (borelFiberIncl G X)) p (c p i))) :
    letI := pullbackModule (K := k) (ofHom (borelBaseProj G X))
    ∃ b : Basis (Σ p, ι p) (CohomologyRing k (TopCat.of (classifyingSpace G)))
        (CohomologyRing k (TopCat.of (borelSpace G X))),
      ∀ s, b s = cohomologyOf s.1 (c s.1 s.2) :=
  exists_basis_pullbackModule _ c (bijective_borelLerayHirsch k c hX hc)

/-- If `Hᵖ(X; k)` is finite dimensional for all `p` and the restriction to the fibre is surjective
in every degree, there are classes `c p i ∈ Hᵖ_G(X; k)`, `i < dim Hᵖ(X; k)`, that restrict to a
basis of `H*(X; k)` and form a basis of `H*_G(X; k)` over `H*(BG; k)`. -/
theorem exists_basis_borelCohomologyRing_of_surjective
    (hX : ∀ p, Module.Finite k (CohomologyGroup k (TopCat.of X) p))
    (h : ∀ p, Function.Surjective (cohomologyMap (K := k) (ofHom (borelFiberIncl G X)) p)) :
    letI := pullbackModule (K := k) (ofHom (borelBaseProj G X))
    ∃ (c : ∀ p, Fin (finrank k (CohomologyGroup k (TopCat.of X) p)) →
          CohomologyGroup k (TopCat.of (borelSpace G X)) p)
      (b : Basis (Σ p, Fin (finrank k (CohomologyGroup k (TopCat.of X) p)))
        (CohomologyRing k (TopCat.of (classifyingSpace G)))
        (CohomologyRing k (TopCat.of (borelSpace G X)))),
      (∀ s, b s = cohomologyOf s.1 (c s.1 s.2)) ∧ ∀ p, ∃ β : Basis
        (Fin (finrank k (CohomologyGroup k (TopCat.of X) p))) k (CohomologyGroup k (TopCat.of X) p),
        ∀ i, β i = cohomologyMap (ofHom (borelFiberIncl G X)) p (c p i) := by
  let β := fun p ↦ Module.finBasis k (CohomologyGroup k (TopCat.of X) p)
  choose r hr using h
  have hrβ : ∀ p, (fun i ↦ cohomologyMap (K := k) (ofHom (borelFiberIncl G X)) p (r p (β p i))) =
      β p := fun p ↦ funext fun i ↦ hr p (β p i)
  obtain ⟨b, hb⟩ := exists_basis_borelCohomologyRing (fun p i ↦ r p (β p i)) hX fun p ↦ by
    rw [hrβ p]
    exact ⟨(β p).linearIndependent, (β p).span_eq.ge⟩
  exact ⟨fun p i ↦ r p (β p i), b, hb, fun p ↦ ⟨β p, fun i ↦ (hr p (β p i)).symm⟩⟩

/-- If the restriction to the fibre is surjective, `H*_G(X; k)` is a free `H*(BG; k)`-module. -/
theorem free_borelCohomologyRing (hX : ∀ p, Module.Finite k (CohomologyGroup k (TopCat.of X) p))
    (h : ∀ p, Function.Surjective (cohomologyMap (K := k) (ofHom (borelFiberIncl G X)) p)) :
    letI := pullbackModule (K := k) (ofHom (borelBaseProj G X))
    Module.Free (CohomologyRing k (TopCat.of (classifyingSpace G)))
      (CohomologyRing k (TopCat.of (borelSpace G X))) := by
  let _ := pullbackModule (K := k) (ofHom (borelBaseProj G X))
  obtain ⟨-, b, -⟩ := exists_basis_borelCohomologyRing_of_surjective (G := G) hX h
  exact Module.Free.of_basis b

end Borel

end TopComb
