module

public import TopComb.AlgebraicHelly.ShatterHomologyRanks
public import TopComb.Simplicial.SingularFreeChains
public import Mathlib.LinearAlgebra.Finsupp.Supported

/-!
# Singular-chain diagrams indexed by intersections

Ambient singular chains whose simplex images lie in a specified
intersection form the contravariant subchain diagram used for the
finite approximation. The initial finite diagram retains a witness of
every nonempty intersection, and each finite chain submodule has compact
image support inside its prescribed set.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicTopology Convexity

universe u

namespace TopComb.AlgebraicHelly

variable (X : TopCat.{u}) (K : Type u) [Field K]

/-- The singular chains of degree `q` of `X` with coefficients in `K`. -/
abbrev SingularChainSpace (q : ℕ) :=
  C(StdSimplex ℝ (Fin (q+1)), X) →₀ K

/-- Singular chains supported on simplices whose entire images lie in B. -/
def supportedSingularChains (B : Set X) (q : ℕ) : Submodule K (SingularChainSpace X K q) :=
  Finsupp.supported K K {σ | Set.range σ ⊆ B}

theorem supportedSingularChains_mono {B B' : Set X} (h : B ⊆ B') (q : ℕ) :
    supportedSingularChains X K B q ≤ supportedSingularChains X K B' q :=
  Finsupp.supported_mono (fun _ hσ => hσ.trans h)

theorem supportedSingularChains_boundary (B : Set X) (q : ℕ) :
    Submodule.map (singularBoundary X K q) (supportedSingularChains X K B (q+1)) ≤
      supportedSingularChains X K B q := by
  classical
  rw [supportedSingularChains, Finsupp.supported_eq_span_single, Submodule.map_span]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨_, ⟨σ,hσ,rfl⟩,rfl⟩
  rw [singularBoundary_single]
  refine Submodule.sum_mem _ fun i _ => ?_
  refine zsmul_mem ?_ _
  apply Finsupp.single_mem_supported
  rintro _ ⟨y,rfl⟩
  exact hσ ⟨simplexFaceMap i y,rfl⟩

variable {ι : Type u} [DecidableEq ι] [Fintype ι]

/-- The intersection indexed by a finite set of labels. -/
def familyIntersection (A : ι → Set X) (S : Finset ι) : Set X := ⋂ i ∈ S, A i

omit [DecidableEq ι] [Fintype ι] in
theorem familyIntersection_antitone (A : ι → Set X) {S T : Finset ι} (h : S ⊆ T) :
    familyIntersection X A T ⊆ familyIntersection X A S := by
  intro x hx
  exact Set.mem_iInter₂.mpr fun i hi => Set.mem_iInter₂.mp hx i (h hi)

/-- The original singular support diagram for arbitrary subsets. -/
def singularIntersectionDiagram (A : ι → Set X) :
    SubchainDiagram (K := K) (C := SingularChainSpace X K) (ι := Finset ι) (singularBoundary X K) where
  V S q := supportedSingularChains X K (familyIntersection X A S) q
  antitone h q := supportedSingularChains_mono X K (familyIntersection_antitone X A h) q
  boundary _S q := supportedSingularChains_boundary X K _ q

/-- The index sets whose members have a common point. -/
abbrev ShatterNonemptyIntersections (A : ι → Set X) :=
  {S : Finset ι // (familyIntersection X A S).Nonempty}

/-- A chosen point in a nonempty intersection. -/
def shatterWitness (A : ι → Set X) (S : ShatterNonemptyIntersections X A) : X :=
  Classical.choose S.property

omit [DecidableEq ι] [Fintype ι] in
theorem shatterWitness_mem (A : ι → Set X) (S : ShatterNonemptyIntersections X A) :
    shatterWitness X A S ∈ familyIntersection X A S.val :=
  Classical.choose_spec S.property

/-- The singular chain of degree zero given by the chosen point. -/
def shatterWitnessChain (A : ι → Set X) (S : ShatterNonemptyIntersections X A) :
    SingularChainSpace X K 0 :=
  Finsupp.single (ContinuousMap.const _ (shatterWitness X A S)) 1

/-- The span of the chosen points for the index sets that contain `S`. -/
def shatterWitnessChainsAt (A : ι → Set X) (S : Finset ι) :
    Submodule K (SingularChainSpace X K 0) :=
  Submodule.span K (shatterWitnessChain X K A '' {T : ShatterNonemptyIntersections X A | S ⊆ T.val})

/-- A finite initial subchain diagram retaining every witness point. -/
def witnessSubchainDiagram (A : ι → Set X) :
    SubchainDiagram (K := K) (C := SingularChainSpace X K) (ι := Finset ι) (singularBoundary X K) where
  V S q := match q with
    | 0 => shatterWitnessChainsAt X K A S
    | _+1 => ⊥
  antitone h q := by
    cases q with
    | zero =>
      apply Submodule.span_mono
      exact Set.image_mono (fun T hT => h.trans hT)
    | succ q => exact le_rfl
  boundary S q := by
    change Submodule.map _ ⊥ ≤ _
    simp

omit [DecidableEq ι] in
theorem witnessSubchainDiagram_fg (A : ι → Set X) (S : Finset ι) (q : ℕ) :
    ((witnessSubchainDiagram X K A).V S q).FG := by
  cases q with
  | zero =>
    exact Submodule.fg_span (Set.toFinite _)
  | succ q => exact Submodule.fg_bot

omit [DecidableEq ι] [Fintype ι] in
theorem witnessSubchainDiagram_le (A : ι → Set X) (S : Finset ι) (q : ℕ) :
    (witnessSubchainDiagram X K A).V S q ≤ (singularIntersectionDiagram X K A).V S q := by
  cases q with
  | succ q => exact bot_le
  | zero =>
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨T,hT,rfl⟩
    apply Finsupp.single_mem_supported
    rintro _ ⟨z,rfl⟩
    exact familyIntersection_antitone X A hT (shatterWitness_mem X A T)

omit [DecidableEq ι] [Fintype ι] in
/-- Each nonempty intersection has a nonzero single witness chain. -/
theorem exists_witness_chain (A : ι → Set X) (S : Finset ι)
    (hS : (familyIntersection X A S).Nonempty) :
    ∃ x ∈ familyIntersection X A S,
      Finsupp.single (ContinuousMap.const (StdSimplex ℝ (Fin 1)) x) (1:K) ∈
        (witnessSubchainDiagram X K A).V S 0 ∧
      Finsupp.single (ContinuousMap.const (StdSimplex ℝ (Fin 1)) x) (1:K) ≠ 0 := by
  let T : ShatterNonemptyIntersections X A := ⟨S,hS⟩
  refine ⟨shatterWitness X A T, shatterWitness_mem X A T, ?_, by simp⟩
  exact Submodule.subset_span ⟨T, by exact Finset.Subset.rfl, rfl⟩

/-- A finitely generated singular-chain submodule supported inside B
has a compact image support contained in B. -/
theorem exists_compact_singular_support {B : Set X} {q : ℕ}
    (D : Submodule K (SingularChainSpace X K q)) (hD : D.FG)
    (hDA : D ≤ supportedSingularChains X K B q) :
    ∃ L : Set X, IsCompact L ∧ L ⊆ B ∧ D ≤ supportedSingularChains X K L q := by
  classical
  obtain ⟨s, hs, hspan⟩ := Submodule.fg_def.mp hD
  let _ : Fintype s := hs.fintype
  let L : Set X := ⋃ z : s, ⋃ σ : z.val.support, Set.range (σ.val : C(StdSimplex ℝ (Fin (q+1)), X))
  have hsA : ∀ z : s, z.val ∈ supportedSingularChains X K B q :=
    fun z => hDA (hspan ▸ Submodule.subset_span z.property)
  refine ⟨L, isCompact_iUnion (fun z => isCompact_iUnion (fun σ => isCompact_range σ.val.continuous)),
    ?_, ?_⟩
  · intro x hx
    obtain ⟨z, hz⟩ := Set.mem_iUnion.mp hx
    obtain ⟨σ, hσ⟩ := Set.mem_iUnion.mp hz
    exact ((Finsupp.mem_supported K _).mp (hsA z) σ.property) hσ
  · rw [← hspan]
    refine Submodule.span_le.mpr ?_
    intro z hz
    refine (Finsupp.mem_supported K _).mpr fun σ hσ => ?_
    intro x hx
    exact Set.mem_iUnion.mpr ⟨⟨z,hz⟩, Set.mem_iUnion.mpr ⟨⟨σ,hσ⟩,hx⟩⟩

omit [DecidableEq ι] in
/-- Instantiate the finite enlargement theorem on singular chains,
with witness chains at stage zero and no positive chain spaces above d. -/
theorem exists_singular_boundary_stages (A : ι → Set X) (d : ℕ) :
    ∃ T : ℕ → SubchainDiagram (K := K) (C := SingularChainSpace X K) (ι := Finset ι) (singularBoundary X K),
      T 0 = witnessSubchainDiagram X K A ∧
      (∀ j S q, (T j).V S q ≤ (singularIntersectionDiagram X K A).V S q) ∧
      (∀ j S q, ((T j).V S q).FG) ∧
      (∀ j S q, (T j).V S q ≤ (T (j+1)).V S q) ∧
      (∀ j S q, d < q → (T j).V S q = ⊥) ∧
      (∀ j S q, q < d → (T j).V S q ⊓
        Submodule.map (singularBoundary X K q) ((singularIntersectionDiagram X K A).V S (q+1)) ≤
        Submodule.map (singularBoundary X K q) ((T (j+1)).V S (q+1))) := by
  obtain ⟨T,h0,hA,hF,hmono,hhigh,hfill⟩ :=
    SubchainDiagram.exists_boundary_stages (C := SingularChainSpace X K) (singularBoundary X K)
      (singularIntersectionDiagram X K A) (witnessSubchainDiagram X K A)
      (witnessSubchainDiagram_le X K A) (witnessSubchainDiagram_fg X K A) d
  refine ⟨T,h0,hA,hF,hmono,?_,hfill⟩
  intro j S q hq
  rw [hhigh j S q hq]
  cases q with
  | zero => omega
  | succ q => rfl

end TopComb.AlgebraicHelly
