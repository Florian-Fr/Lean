module

public import Mathlib.Algebra.Homology.Homotopy
public import TauCeti.Algebra.Homology.ModuleCat.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.InducedChainMap
public import TopComb.Trisp.Homology

/-!
# Chapter 3, Section 5: Chain complexes, chain maps and chain homotopies

D. N. Kozlov, *Combinatorial Algebraic Topology*, Section 3.5, pp. 51–55: Definitions 3.27–3.31,
Propositions 3.30, 3.32 and 3.33. Remarks 3.34–3.36 are in `Chapter3.Section5Functoriality`.

A chain complex of modules over a commutative ring `R` is an object of
`ChainComplex (ModuleCat R) ℤ`. Its differential from degree `n + 1` to degree `n` is
`C.d (n + 1) n`, and `C.d i j` is zero if `i ≠ j + 1`. Morphisms are composed from left to right. A
cochain complex is an object of `CochainComplex (ModuleCat R) ℤ`. -/

@[expose] public section

open CategoryTheory Limits HomologicalComplex TauCeti TopComb

universe v u

namespace CombinatorialAlgebraicTopology

variable {R : Type u} [CommRing R]

/-! ### Chain complexes and their homology -/

/-- **Definition 3.27** (p. 51): in a chain complex of modules over a commutative ring, the
composite of two consecutive differentials is zero. Conversely, every sequence of modules and
homomorphisms with this property is a chain complex. -/
theorem definition_3_27 :
    (∀ (C : ChainComplex (ModuleCat.{v} R) ℤ) (n : ℤ),
      C.d (n + 1 + 1) (n + 1) ≫ C.d (n + 1) n = 0) ∧
    ∀ (X : ℤ → ModuleCat.{v} R) (d : ∀ n, X (n + 1) ⟶ X n), (∀ n, d (n + 1) ≫ d n = 0) →
      ∃ C : ChainComplex (ModuleCat.{v} R) ℤ, ∃ h : ∀ n, C.X n = X n,
        ∀ n, C.d (n + 1) n = eqToHom (h (n + 1)) ≫ d n ≫ eqToHom (h n).symm :=
  ⟨fun C n => C.d_comp_d _ _ _, fun X d hd => ⟨ChainComplex.of X d hd, fun _ => rfl, fun n => by
    simp⟩⟩

/-- **Definition 3.28** (p. 51): the homology of a chain complex in degree `n` is the quotient of
the module of the cycles, which is the kernel of the differential from degree `n` to degree `n - 1`,
by the module of the boundaries, which is the image of the differential from degree `n + 1` to
degree `n`. The map to the homology is the class map. -/
theorem definition_3_28 (C : ChainComplex (ModuleCat.{v} R) ℤ) (n : ℤ) :
    LinearMap.range (C.d (n + 1) n).hom ≤ LinearMap.ker (C.d n (n - 1)).hom ∧
    Function.Surjective (C.moduleCatKerHomologyClass (n := n) (ChainComplex.next ℤ n)) ∧
    ∀ z, C.moduleCatKerHomologyClass (n := n) (ChainComplex.next ℤ n) z = 0 ↔
      (z : C.X n) ∈ LinearMap.range (C.d (n + 1) n).hom := by
  refine ⟨C.range_d_le_ker_d n _ _, C.moduleCatKerHomologyClass_surjective _, fun z => ?_⟩
  rw [C.moduleCatKerHomologyClass_eq_moduleCatHomologyClass]
  exact C.moduleCatHomologyClass_eq_zero_iff (ChainComplex.next ℤ n)
    (LinearMap.ker (C.d n (n - 1)).hom).subtype _ (ChainComplex.prev ℤ n) z

/-- **The cohomology of a cochain complex** (p. 51) in degree `n` is the quotient of the kernel of
the differential from degree `n` to degree `n + 1` by the image of the differential from degree
`n - 1` to degree `n`. -/
theorem section_3_5_cochain_complex (C : CochainComplex (ModuleCat.{v} R) ℤ) (n : ℤ) :
    C.d n (n + 1) ≫ C.d (n + 1) (n + 1 + 1) = 0 ∧
    LinearMap.range (C.d (n - 1) n).hom ≤ LinearMap.ker (C.d n (n + 1)).hom ∧
    Function.Surjective (C.moduleCatKerHomologyClass (n := n) (CochainComplex.next ℤ n)) ∧
    ∀ z, C.moduleCatKerHomologyClass (n := n) (CochainComplex.next ℤ n) z = 0 ↔
      (z : C.X n) ∈ LinearMap.range (C.d (n - 1) n).hom := by
  refine ⟨C.d_comp_d _ _ _, C.range_d_le_ker_d n _ _, C.moduleCatKerHomologyClass_surjective _,
    fun z => ?_⟩
  rw [C.moduleCatKerHomologyClass_eq_moduleCatHomologyClass]
  exact C.moduleCatHomologyClass_eq_zero_iff (CochainComplex.next ℤ n)
    (LinearMap.ker (C.d n (n + 1)).hom).subtype _ (CochainComplex.prev ℤ n) z

/-! ### Chain maps -/

/-- **Definition 3.29** (p. 52) with (3.14): a chain map is a family of homomorphisms that commutes
with the differentials. -/
theorem definition_3_29 (C D : ChainComplex (ModuleCat.{v} R) ℤ) :
    (∀ (φ : C ⟶ D) (n : ℤ), φ.f (n + 1) ≫ D.d (n + 1) n = C.d (n + 1) n ≫ φ.f n) ∧
    ∀ f : ∀ n, C.X n ⟶ D.X n, (∀ n, f (n + 1) ≫ D.d (n + 1) n = C.d (n + 1) n ≫ f n) →
      ∃! φ : C ⟶ D, ∀ n, φ.f n = f n := by
  refine ⟨fun φ n => φ.comm _ _, fun f hf => ⟨⟨f, ?_⟩, fun n => rfl, fun ψ hψ => ?_⟩⟩
  · rintro i j (rfl : j + 1 = i)
    exact hf j
  · ext1 n
    exact hψ n

/-- **Proposition 3.30** (p. 52) with (3.15) and (3.16): a chain map sends boundaries to boundaries
and cycles to cycles, and the induced homomorphism of the homology groups sends the class of a cycle
`z` to the class of its image. -/
theorem proposition_3_30 {C D : ChainComplex (ModuleCat.{v} R) ℤ} (φ : C ⟶ D) (n : ℤ) :
    (LinearMap.range (C.d (n + 1) n).hom).map (φ.f n).hom ≤ LinearMap.range (D.d (n + 1) n).hom ∧
    (LinearMap.ker (C.d n (n - 1)).hom).map (φ.f n).hom ≤ LinearMap.ker (D.d n (n - 1)).hom ∧
    ∀ (z : LinearMap.ker (C.d n (n - 1)).hom) (hz : φ.f n z ∈ LinearMap.ker (D.d n (n - 1)).hom),
      homologyMap φ n (C.moduleCatKerHomologyClass (n := n) (ChainComplex.next ℤ n) z) =
        D.moduleCatKerHomologyClass (n := n) (ChainComplex.next ℤ n) ⟨φ.f n z, hz⟩ := by
  refine ⟨?_, ?_, fun z hz => homologyMap_moduleCatKerHomologyClass _ φ z⟩
  · rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩
    exact ⟨φ.f (n + 1) y, congrArg (fun g => g.hom y) (φ.comm (n + 1) n)⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact φ.d_apply_eq_zero_of_d_apply_eq_zero _ _ _ hz

/-- **Functoriality of homology** (p. 53): the identity induces the identity, and a composition of
chain maps induces the composition of the induced homomorphisms. -/
theorem section_3_5_functorial {C D E : ChainComplex (ModuleCat.{v} R) ℤ} (φ : C ⟶ D) (ψ : D ⟶ E)
    (n : ℤ) : homologyMap (𝟙 C) n = 𝟙 _ ∧
      homologyMap (φ ≫ ψ) n = homologyMap φ n ≫ homologyMap ψ n :=
  ⟨homologyMap_id C n, homologyMap_comp φ ψ n⟩

/-! ### Chain homotopies -/

/-- **Definition 3.31** (p. 53) with (3.17): two chain maps `φ` and `ψ` are chain homotopic if and
only if there are homomorphisms `Φ n` from degree `n` of the first complex to degree `n + 1` of the
second one such that `Φ (n - 1) ∘ ∂ + ∂ ∘ Φ n = φ n - ψ n` for all `n`. The identity is stated here
in degree `n + 1`. -/
theorem definition_3_31 {C D : ChainComplex (ModuleCat.{v} R) ℤ} (φ ψ : C ⟶ D) :
    Nonempty (Homotopy φ ψ) ↔ ∃ Φ : ∀ n : ℤ, C.X n ⟶ D.X (n + 1),
      ∀ n, C.d (n + 1) n ≫ Φ n + Φ (n + 1) ≫ D.d (n + 1 + 1) (n + 1) =
        φ.f (n + 1) - ψ.f (n + 1) := by
  constructor
  · rintro ⟨h⟩
    refine ⟨fun n => h.hom n (n + 1), fun n => ?_⟩
    rw [h.comm (n + 1), dNext_eq h.hom (show (ComplexShape.down ℤ).Rel (n + 1) n from rfl),
      prevD_eq h.hom (show (ComplexShape.down ℤ).Rel (n + 1 + 1) (n + 1) from rfl),
      add_sub_cancel_right]
  · rintro ⟨Φ, hΦ⟩
    let h : ∀ i j, (ComplexShape.down ℤ).Rel j i → (C.X i ⟶ D.X j) := fun i j hij =>
      Φ i ≫ eqToHom (congrArg D.X (show i + 1 = j from hij))
    have hf : φ - ψ = Homotopy.nullHomotopicMap' h := by
      ext1 m
      obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, (sub_add_cancel m 1).symm⟩
      rw [Homotopy.nullHomotopicMap'_f (show (ComplexShape.down ℤ).Rel (n + 1 + 1) (n + 1) from rfl)
        (show (ComplexShape.down ℤ).Rel (n + 1) n from rfl), sub_f_apply, ← hΦ]
      simp [h]
    exact ⟨Homotopy.equivSubZero.symm ((Homotopy.ofEq hf).trans (Homotopy.nullHomotopy' h))⟩

/-- **Chain homotopy is an equivalence relation** (p. 53). -/
theorem section_3_5_equivalence (C D : ChainComplex (ModuleCat.{v} R) ℤ) :
    Equivalence fun φ ψ : C ⟶ D => Nonempty (Homotopy φ ψ) :=
  ⟨fun φ => ⟨Homotopy.refl φ⟩, fun ⟨h⟩ => ⟨h.symm⟩, fun ⟨h⟩ ⟨h'⟩ => ⟨h.trans h'⟩⟩

/-- **Proposition 3.32** (p. 53): if there is a chain homotopy between two chain maps, then the
induced homomorphisms of the homology groups are equal. -/
theorem proposition_3_32 {C D : ChainComplex (ModuleCat.{v} R) ℤ} {φ ψ : C ⟶ D} (h : Homotopy φ ψ)
    (n : ℤ) : homologyMap φ n = homologyMap ψ n :=
  h.homologyMap_eq n

/-! ### The simplicial chain complexes of a trisp -/

/-- **The simplicial chain complexes** (p. 54): the simplicial chain complex of a trisp with
coefficients in a commutative ring is the complex of the free modules on the simplices with the
boundary maps of Section 3.2. The augmented simplicial chain complex has in addition the ring in
degree `-1`; its degrees are shifted by one here, and the reduced homology of the trisp in degree
`n` is the homology of the augmented complex. The simplicial cochain complex is in
`definition_3_22_hom`. -/
theorem section_3_5_simplicial (S : GluingData.{u}) :
    Nonempty (S.chainComplex (ModuleCat.of R R) ≅ S.freeChains R) ∧
    (∀ n, (S.freeChains R).X n = ModuleCat.of R (S.Simplex n →₀ R) ∧
      (S.freeChains R).d (n + 1) n = ModuleCat.ofHom (S.boundary R n)) ∧
    ∀ n, S.reducedHomology (ModuleCat.of R R) n =
      (S.augmentedChainComplex (ModuleCat.of R R)).homology (n + 1) :=
  ⟨⟨S.freeChainsIso R⟩, fun n => ⟨rfl, S.freeChains_d R n⟩, fun _ => rfl⟩

/-! ### Simplicial maps -/

section Simplicial

open PreAbstractSimplicialComplex

variable {V W : Type u} [LinearOrder V] [LinearOrder W] {K : AbstractSimplicialComplex V}
  {L : AbstractSimplicialComplex W} (R)

/-- **The convention on p. 55**: for a tuple `v` of vertices that span a simplex, `[v₀, …, vₙ]` is
zero if two of the vertices are equal, a permutation of the vertices multiplies it by the sign of
the permutation, and the usual formula for the boundary holds for all these tuples. -/
theorem section_3_5_convention {n : ℕ} :
    (∀ v : Fin (n + 1) → V, ¬Function.Injective v →
      OrderedSimplicialChain.tupleChain (K := K) R v = 0) ∧
    (∀ (v : Fin (n + 1) → V) (σ : Equiv.Perm (Fin (n + 1))),
      OrderedSimplicialChain.tupleChain (K := K) R (v ∘ σ) =
        Equiv.Perm.sign σ • OrderedSimplicialChain.tupleChain (K := K) R v) ∧
    ∀ v : Fin (n + 2) → V, Finset.univ.image v ∈ K →
      OrderedSimplicialChain.boundary R n (OrderedSimplicialChain.tupleChain (K := K) R v) =
        ∑ i : Fin (n + 2), (-1 : R) ^ (i : ℕ) •
          OrderedSimplicialChain.tupleChain (K := K) R (v ∘ i.succAbove) :=
  ⟨fun _ hv => OrderedSimplicialChain.tupleChain_eq_zero_of_not_injective hv,
    fun v σ => OrderedSimplicialChain.tupleChain_comp_perm v σ,
    fun _ hv => OrderedSimplicialChain.boundary_tupleChain hv⟩

/-- **Proposition 3.33** (p. 54): a simplicial map `f` between abstract simplicial complexes induces
a chain map of the simplicial chain complexes, which sends `[v₀, …, vₙ]` to `[f v₀, …, f vₙ]`, and
hence homomorphisms of the homology groups: they send the class of a cycle `z` to the class of its
image. -/
theorem proposition_3_33 (f : SimplicialMap K.toPreAbstractSimplicialComplex
    L.toPreAbstractSimplicialComplex) :
    ∃ φ : ∀ n, OrderedSimplicialChain K R n →ₗ[R] OrderedSimplicialChain L R n,
      (∀ (n : ℕ) (v : Fin (n + 1) → V), Finset.univ.image v ∈ K →
        φ n (OrderedSimplicialChain.tupleChain R v) =
          OrderedSimplicialChain.tupleChain R (f ∘ v)) ∧
      (∀ n, OrderedSimplicialChain.boundary R n ∘ₗ φ (n + 1) =
        φ n ∘ₗ OrderedSimplicialChain.boundary R n) ∧
      (∀ n, (orderedSimplicialChainComplexMap R f).f n =
        eqToHom (orderedSimplicialChainComplex_X R n) ≫ ModuleCat.ofHom (φ n) ≫
          eqToHom (orderedSimplicialChainComplex_X R n).symm) ∧
      ∀ (n m : ℕ) (hm : (ComplexShape.down ℕ).next n = m)
        (z : LinearMap.ker ((orderedSimplicialChainComplex K R).d n m).hom),
        ∃ hz, homologyMap (orderedSimplicialChainComplexMap R f) n
          ((orderedSimplicialChainComplex K R).moduleCatKerHomologyClass hm z) =
            (orderedSimplicialChainComplex L R).moduleCatKerHomologyClass hm
              ⟨(orderedSimplicialChainComplexMap R f).f n z, hz⟩ :=
  ⟨fun n => OrderedSimplicialChain.map R f n,
    fun _ _ hv => OrderedSimplicialChain.map_tupleChain f hv,
    fun n => OrderedSimplicialChain.boundary_comp_map f n,
    fun n => orderedSimplicialChainComplexMap_f R f n,
    fun _ _ hm z => ⟨_, homologyMap_moduleCatKerHomologyClass hm _ z⟩⟩

end Simplicial

end CombinatorialAlgebraicTopology
