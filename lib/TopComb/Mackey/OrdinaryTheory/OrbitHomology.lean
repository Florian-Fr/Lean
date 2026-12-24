module

public import TopComb.Mackey.OrdinaryTheory.CompactSupports
public import TopComb.Mackey.OrdinaryTheory.AdditiveChainMaps

/-!
# The homology of orbit spaces as a Bredon homology theory

T. tom Dieck, *Transformation Groups*, de Gruyter 1987, II (9.9): for an abelian group `K`, the
Mackey functor `M(S) = Abb(S/G, K)` and relative `G`-complexes `(X, A)` there is a natural
isomorphism `H_*(X, A; M) ≅ H_*(X/G, A/G; K)`.

* `orbitHomology K n P`: the group `H_n(X/G, A/G; K)`;
* `orbitTransformation K`: the natural transformation of homology theories
  `H_*(X, A; M) → H_*(X/G, A/G; K)` on all pairs of `G`-spaces;
* `bijective_orbitTransformation`: it is an isomorphism on relative `G`-complexes;
* `orbitHomologyEquiv`: the isomorphism in the single degrees.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MulAction Opposite HomologicalComplex TopPair

namespace TopComb

universe u

variable {G : Type u} [Group G] [Finite G]

open GSpacePair

section Transformation

variable (K : Type u) [AddCommGroup K]

/-- The Mackey functor `S ↦ Abb(S/G, K)`. -/
local notation "𝐌" => MackeyFunctor.orbitFunctions G K

/-- The chain maps `C_*(X, A; M) → C_*(X/G, A/G; K)`, `k · [C] ↦ k · [p C]`. -/
def orbitComparisonChainMap (P : GSpacePair G) :
    AdditiveChainMap ((𝐌).bredonChains.obj P) ((orbitSingularChains G K).obj P) where
  f n := orbitComparisonHom K P n
  comm i j x := by
    by_cases h : j + 1 = i
    · subst h
      exact orbitComparisonHom_d K x
    · have h1 := ConcreteCategory.congr_hom (((𝐌).bredonChains.obj P).shape i j h) x
      have h2 := ConcreteCategory.congr_hom (((orbitSingularChains G K).obj P).shape i j h)
        (orbitComparisonHom K P i x)
      exact ((congrArg _ h1).trans (map_zero _)).trans h2.symm

/-- The singular homology group `H_n(X/G, A/G; K)` of the pair of orbit spaces. -/
abbrev orbitHomology (n : ℕ) (P : GSpacePair G) : ModuleCat.{u} ℤ :=
  TopPair.singularHomology ((orbitPair G).obj P) (coeffModule K) n

/-- The homomorphisms `H_n(X, A; M) → H_n(X/G, A/G; K)`. -/
def orbitHomologyHom (n : ℕ) (P : GSpacePair G) :
    ((𝐌).bredonHomology n).obj P →+ orbitHomology K n P :=
  (orbitComparisonChainMap K P).homologyHom n

theorem orbitHomologyHom_naturality (n : ℕ) {P Q : GSpacePair G} (f : P ⟶ Q)
    (x : ((𝐌).bredonHomology n).obj P) :
    orbitHomologyHom K n Q (((𝐌).bredonHomology n).map f x) =
      TopPair.singularHomologyMap ((orbitPair G).map f) (coeffModule K) n
        (orbitHomologyHom K n P x) :=
  AdditiveChainMap.homologyHom_naturality (orbitComparisonChainMap K P)
    (orbitComparisonChainMap K Q) ((𝐌).bredonChains.map f) ((orbitSingularChains G K).map f)
    (fun _ x => orbitComparisonHom_map K f x) n x

/-- **The natural transformation `H_*(X, A; M) → H_*(X/G, A/G; K)`** of equivariant homology
theories, for `M(S) = Abb(S/G, K)`. -/
def orbitTransformation : EquivariantHomologyTheory.Transformation (𝐌).bredonHomologyTheory
    (orbitHomologyTheory G K) where
  app
    | Int.ofNat n, P => orbitHomologyHom K n P
    | Int.negSucc _, _ => (0 : PUnit →+ PUnit)
  naturality q P Q f x := by
    cases q with
    | ofNat n => exact orbitHomologyHom_naturality K n f x
    | negSucc n => exact Subsingleton.elim (α := PUnit) _ _
  app_δ q P x := by
    cases q with
    | ofNat n =>
      exact AdditiveChainMap.homologyHom_δ ((𝐌).shortExact_bredonSequence P)
        (shortExact_orbitSingularChains K P) (orbitComparisonChainMap K _)
        (orbitComparisonChainMap K _) (orbitComparisonChainMap K P)
        (fun _ x => orbitComparisonHom_map K P.inclMap x)
        (fun _ x => orbitComparisonHom_map K P.toPairMap x) (n + 1) n rfl x
    | negSucc n => exact Subsingleton.elim (α := PUnit) _ _

/-- The identification of a complex with its image in a larger universe. -/
def uliftDownChainMap (P : GSpacePair G) : AdditiveChainMap ((orbitSingularChainsUp G K).obj P)
    ((orbitSingularChains G K).obj P) where
  f _ := AddEquiv.ulift.toAddMonoidHom
  comm _ _ _ := rfl

theorem bijective_orbitHomologyHom_iff (P : GSpacePair G) :
    (∀ n, Function.Bijective (orbitHomologyHom K n P)) ↔
      QuasiIso ((orbitComparison G K).app P) := by
  have h : ∀ n, ⇑(orbitHomologyHom K n P) = ⇑((uliftDownChainMap K P).homologyHom n) ∘
      homologyMap ((orbitComparison G K).app P) n := fun n => funext fun x => by
    have h1 := AdditiveChainMap.homologyHom_naturality (orbitComparisonChainMap K P)
      (uliftDownChainMap K P) ((orbitComparison G K).app P) (𝟙 _) (fun _ _ => rfl) n x
    rw [homologyMap_id] at h1
    exact h1.symm
  have hd : ∀ n, Function.Bijective ((uliftDownChainMap K P).homologyHom n) :=
    (uliftDownChainMap K P).bijective_homologyHom fun _ => AddEquiv.ulift.bijective
  rw [quasiIso_iff]
  refine forall_congr' fun n => ?_
  rw [quasiIsoAt_iff_isIso_homologyMap, h n]
  exact (Function.Bijective.of_comp_iff' (hd n) _).trans
    (ConcreteCategory.isIso_iff_bijective _).symm

variable [TopologicalSpace G] [DiscreteTopology G] {X : Type u} [TopologicalSpace X]
  [MulAction G X] [ContinuousSMul G X] {C D : Set X} (L : RelGCWComplex G C D)

/-- **`H_n(X, A; M) ≅ H_n(X/G, A/G; K)` for relative `G`-complexes** (tom Dieck, *Transformation
Groups*, II (9.9)). -/
theorem bijective_orbitHomologyHom (n : ℕ) :
    Function.Bijective (orbitHomologyHom K n L.spacePair) :=
  (bijective_orbitHomologyHom_iff K _).2 (quasiIso_orbitComparison L K) n

/-- The transformation of theories is an isomorphism on relative `G`-complexes. -/
theorem bijective_orbitTransformation (q : ℤ) :
    Function.Bijective ((orbitTransformation K).app q L.spacePair) := by
  cases q with
  | ofNat n => exact bijective_orbitHomologyHom K L n
  | negSucc n => exact ⟨fun _ _ _ => rfl, fun _ => ⟨PUnit.unit, rfl⟩⟩

/-- The isomorphism `H_n(X, A; M) ≅ H_n(X/G, A/G; K)` for relative `G`-complexes. -/
def orbitHomologyEquiv (n : ℕ) : ((𝐌).bredonHomology n).obj L.spacePair ≃+
    orbitHomology K n L.spacePair :=
  AddEquiv.ofBijective _ (bijective_orbitHomologyHom K L n)

end Transformation

end TopComb
