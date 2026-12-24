module

public import TopComb.CompactClassifyingFiltration.BorelBaseThom
public import TopComb.CompactClassifyingFiltration.FreeComplex
public import TopComb.BurnsideRingLie.FiniteGroups

/-!
# Chapter III, Section 1: Exercises (1.19), 1 and 2 for topological and compact Lie groups

T. tom Dieck, *Transformation Groups*, III.(1.19), p. 183.

Exercise 1 asks for display (1.10), the Thom isomorphism of a representation, as a special case of
Proposition (1.14), the Leray–Hirsch theorem. For a topological group `G`, `G`-spaces `F` and `X`,
an invariant subset `A ⊆ F` and a commutative ring `k`:

* `exercise_III_1_19_1_pair_topological`: Proposition (1.14) for a pair `(F, A)` over `BG`;
* `exercise_III_1_19_1_base_topological`: Proposition (1.14) for the pair `(F × X, A × X)` over
  `X_G`, whose fibre is `(F, A)`;
* `exercise_III_1_19_1_topological`: display (1.10) for the pair `(DV, SV)` of a complex
  representation `V` with invariant norm, by applying the preceding statement to one class;
* `exercise_III_1_19_1_topological_nonzero`: the same for `(V, V ∖ {0})`, without a norm.

The classes are finitely many in every degree. No condition on the homology of `(F, A)` and no
principal ideal domain are used.

Exercise 2 asks for a model of `EG` that is a `G`-complex with finite skeleta, for a compact Lie
group `G`: `exercise_III_1_19_2_lie`. For a finite group this contains the statement for finite
groups (`exercise_III_1_19_2_lie_finite`).
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicTopology TauCeti TopComb MulAction Set Module TopCat

namespace TomDieck

universe u

section LerayHirsch

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {F X : Type}
  [TopologicalSpace F] [MulAction G F] [ContinuousSMul G F] [TopologicalSpace X] [MulAction G X]
  [ContinuousSMul G X] {k : Type} [CommRing k] {ι : ℕ → Type} [∀ p, Fintype (ι p)]

/-- **Exercise (1.19), 1** (p. 183), Proposition (1.14) (p. 181) for a pair, a topological group `G`
and a commutative ring `k`: let `A` be an invariant subset of the `G`-space `F` and let
`c p i ∈ Hᵖ_G(F, A; k)` be finitely many classes in every degree that restrict to a basis of
`Hᵖ(F, A; k)` on a fibre `f ↦ [e, f]`. Then `∏_{p + q = m} ∏_i H^q(BG; k) → Hᵐ_G(F, A; k)`,
`(a_{p,q,i}) ↦ ∑ p_F^*a_{p,q,i} ⌣ c p i`, is bijective in every degree `m`. -/
theorem exercise_III_1_19_1_pair_topological (A : SubMulAction G F)
    (c : ∀ p, ι p → PairCohomology.Group k (JoinBorel.pair A) p) (e : MilnorJoin G)
    (hc : ∀ p, LinearIndependent k
        (fun i ↦ TopPair.singularCohomologyMap (JoinBorel.fiberAt A e) p (c p i)) ∧
      ⊤ ≤ Submodule.span k (range fun i ↦
        TopPair.singularCohomologyMap (JoinBorel.fiberAt A e) p (c p i))) (m : ℕ) :
    Function.Bijective (pairLerayHirsch (ModuleCat.of k k) (JoinBorel.pair A)
      (JoinBorel.projHom G F) c m) :=
  (JoinBorel.chartSystem A k).bijective_pairLerayHirsch
    (JoinBorel.isFibre_fiberAt (k := k) A e) (fun q ↦ Basis.mk (hc q).1 (hc q).2) c
    (fun q i ↦ Basis.mk_apply (hc q).1 (hc q).2 i) m

/-- **Exercise (1.19), 1** (p. 183), Proposition (1.14) (p. 181) for a pair over `X_G`, a
topological group `G` and a commutative ring `k`: let `A` be an invariant subset of `F` and let
`c p i ∈ Hᵖ_G(F × X, A × X; k)` be finitely many classes in every degree. Let `S ⊆ X` be a set such
that every point of `X` can be moved by an element of `G` into the path component of a point of `S`,
for instance `S = X`. For every `x ∈ S` let the classes restrict to a basis of `Hᵖ(F, A; k)` on a
fibre `f ↦ [e, (f, x)]`. Then `∏_{p + q = m} ∏_i H^q_G(X; k) → Hᵐ_G(F × X, A × X; k)`,
`(a_{p,q,i}) ↦ ∑ pr^*a_{p,q,i} ⌣ c p i`, is bijective in every degree `m`. -/
theorem exercise_III_1_19_1_base_topological (A : SubMulAction G F)
    (c : ∀ p, ι p → PairCohomology.Group k (JoinBorel.pair (JoinBorel.prodSub A X)) p) (S : Set X)
    (hS : ∀ x : X, ∃ s ∈ S, ∃ g : G, Joined s (g • x))
    (hc : ∀ x ∈ S, ∃ e : MilnorJoin G, ∀ p, LinearIndependent k
        (fun i ↦ TopPair.singularCohomologyMap (JoinBorel.baseFiberAt A e x) p (c p i)) ∧
      ⊤ ≤ Submodule.span k (range fun i ↦
        TopPair.singularCohomologyMap (JoinBorel.baseFiberAt A e x) p (c p i))) (m : ℕ) :
    Function.Bijective (pairLerayHirsch (ModuleCat.of k k)
      (JoinBorel.pair (JoinBorel.prodSub A X)) (JoinBorel.baseProjHom G F X) c m) :=
  JoinBorel.bijective_pairLerayHirsch_baseProjHom A c S hS hc m

end LerayHirsch

section Thom

variable (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (X : Type)
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] (V : Type) [NormedAddCommGroup V]
  [NormedSpace ℂ V] [FiniteDimensional ℂ V] [DistribMulAction G V] [SMulCommClass G ℂ V]
  [ContinuousSMul G V] (k : Type) [CommRing k]

/-- **Exercise (1.19), 1** (p. 183): display (1.10) (p. 179) as a special case of (1.14), for a
topological group `G` and a commutative ring `k`. Let `V` be a complex representation of `G` with
invariant norm, with unit disc `DV` and unit sphere `SV`, and let `r = dim_ℝ V = 2 dim_ℂ V`. There
is a class `t ∈ Hʳ_G(DV × X, SV × X; k)` that restricts to a generator of `Hʳ(DV, SV; k)` on every
fibre `v ↦ [e, (v, x)]`, and for every such class the map
`Hᵖ_G(X; k) → Hᵖ⁺ʳ_G(DV × X, SV × X; k)`, `a ↦ pr^*a ⌣ t`, is bijective in every degree. -/
theorem exercise_III_1_19_1_topological (hV : ∀ (g : G) (v : V), ‖g • v‖ = ‖v‖) :
    finrank ℝ V = 2 * finrank ℂ V ∧
      (∃ t : PairCohomology.Group k (JoinBorel.pair (JoinBorel.sphereSub G X V hV)) (finrank ℝ V),
        ∀ (e : MilnorJoin G) (x : X), Submodule.span k {(TopPair.singularCohomologyMap
          (JoinBorel.discFiberAt hV e x) (finrank ℝ V) t)} = ⊤) ∧
      ∀ t : PairCohomology.Group k (JoinBorel.pair (JoinBorel.sphereSub G X V hV)) (finrank ℝ V),
        (∀ (e : MilnorJoin G) (x : X), Submodule.span k {(TopPair.singularCohomologyMap
          (JoinBorel.discFiberAt hV e x) (finrank ℝ V) t)} = ⊤) →
          ∀ (p m : ℕ) (h : p + finrank ℝ V = m), Function.Bijective
            ((JoinBorel.pair (JoinBorel.sphereSub G X V hV)).pullbackCup (ModuleCat.of k k)
              (TopCat.ofHom (JoinBorel.induced (JoinBorel.discProj G X V hV))) _ p m h t) :=
  ⟨finrank_real_eq_two_mul_finrank_complex, JoinBorel.exists_generator_disc X hV k,
    fun t ht p m h ↦ JoinBorel.bijective_pullbackCup_disc hV t univ
      (fun x ↦ ⟨x, trivial, 1, by rw [one_smul]⟩)
      (fun x _ ↦ ⟨Lashof.origin G, ht _ x⟩) p m h⟩

/-- **Exercise (1.19), 1** (p. 183): display (1.10) (p. 179) as a special case of (1.14), for the
pair `(V, V₀)`, `V₀ = V ∖ {0}`, of a complex representation of a topological group `G` and a
commutative ring `k`. There is a class `t ∈ Hʳ_G(V × X, V₀ × X; k)`, `r = dim_ℝ V = 2 dim_ℂ V`, that
restricts to a generator of `Hʳ(V, V₀; k)` on every fibre `v ↦ [e, (v, x)]`, and for every such
class the map `Hᵖ_G(X; k) → Hᵖ⁺ʳ_G(V × X, V₀ × X; k)`, `a ↦ pr^*a ⌣ t`, is bijective in every
degree. -/
theorem exercise_III_1_19_1_topological_nonzero :
    finrank ℝ V = 2 * finrank ℂ V ∧
      (∃ t : PairCohomology.Group k (JoinBorel.pair (JoinBorel.nonzeroSub G X V)) (finrank ℝ V),
        ∀ (e : MilnorJoin G) (x : X), Submodule.span k {(TopPair.singularCohomologyMap
          (JoinBorel.nonzeroFiberAt V e x) (finrank ℝ V) t)} = ⊤) ∧
      ∀ t : PairCohomology.Group k (JoinBorel.pair (JoinBorel.nonzeroSub G X V)) (finrank ℝ V),
        (∀ (e : MilnorJoin G) (x : X), Submodule.span k {(TopPair.singularCohomologyMap
          (JoinBorel.nonzeroFiberAt V e x) (finrank ℝ V) t)} = ⊤) →
          ∀ (p m : ℕ) (h : p + finrank ℝ V = m), Function.Bijective
            ((JoinBorel.pair (JoinBorel.nonzeroSub G X V)).pullbackCup (ModuleCat.of k k)
              (TopCat.ofHom (JoinBorel.induced (JoinBorel.vecProj G X V))) _ p m h t) :=
  ⟨finrank_real_eq_two_mul_finrank_complex, JoinBorel.exists_generator_nonzero G X V k,
    fun t ht p m h ↦ JoinBorel.bijective_pullbackCup_nonzero t univ
      (fun x ↦ ⟨x, trivial, 1, by rw [one_smul]⟩)
      (fun x _ ↦ ⟨Lashof.origin G, ht _ x⟩) p m h⟩

end Thom

/-- **Exercise (1.19), 2** (p. 183): for a compact Lie group `G` there is a model of `EG` which is a
`G`-complex with finite skeleta. It is a contractible space `E` with a free action of `G` and a
`G`-complex; all cells are free cells `G × Dⁿ`, there are finitely many in every dimension, and the
skeleta are compact. It is a model of `EG` in the sense of the classifying spaces of families of
subgroups: `E` is a numerable free `G`-space, and every numerable free `G`-space has a `G`-map to
`E`, unique up to `G`-homotopy. -/
theorem exercise_III_1_19_2_lie (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) :
    ∃ (E : Type u) (_ : TopologicalSpace E) (_ : MulAction G E) (_ : ContinuousSMul G E)
      (K : GCWComplex G (Set.univ : Set E)), ContractibleSpace E ∧
        (∀ (g : G) (x : E), g • x = x → g = 1) ∧ (∀ n j, K.isotropy n j = ⊥) ∧
          (∀ n, Finite (K.cell n) ∧ IsCompact (K.skeleton n)) ∧
            IsFamilyClassifying ({⊥} : Set (Subgroup G)) E := by
  obtain ⟨E, h₁, h₂, h₃, K, hE, hfree, hK, hfin, -⟩ := exists_contractible_free_complex_lie G hG
  exact ⟨E, h₁, h₂, h₃, K, hE, hfree, hK, hfin, K.isFamilyClassifying_of_free hfree⟩

/-- **Exercise (1.19), 2** (p. 183), comparison: a finite discrete group is a compact Lie group, and
`exercise_III_1_19_2_lie` contains the statement `exercise_III_1_19_2` for finite groups. -/
theorem exercise_III_1_19_2_lie_finite (G : Type) [Group G] [TopologicalSpace G]
    [DiscreteTopology G] [Finite G] :
    ∃ (E : Type) (_ : TopologicalSpace E) (_ : MulAction G E) (_ : ContinuousSMul G E)
      (K : GCWComplex G (Set.univ : Set E)), ContractibleSpace E ∧
        (∀ (g : G) (x : E), g • x = x → g = 1) ∧ (∀ n j, K.isotropy n j = ⊥) ∧
          ∀ n, Finite (K.cell n) ∧ IsCompact (K.skeleton n) := by
  obtain ⟨E, h₁, h₂, h₃, K, hE, hfree, hK, hfin, -⟩ :=
    exercise_III_1_19_2_lie G isFiniteDimRealLieGroup_of_finite
  exact ⟨E, h₁, h₂, h₃, K, hE, hfree, hK, hfin⟩

end TomDieck
