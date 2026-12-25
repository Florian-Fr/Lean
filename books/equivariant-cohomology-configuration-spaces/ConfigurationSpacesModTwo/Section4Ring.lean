module

public import TopComb.ConfigurationProducts.PolynomialRing

/-!
# The ring structure on the homology (Section 4.3.2)

Theorem 4.18 for `2 ≤ d < ∞`, where `d = k + 2`. The space `C_d(n)` of the little cubes operad is
`CubeConfiguration (Fin d) n` (Definition 7.8), and `C_d(n)/𝔖_n` is
`ConfigurationProducts.UnorderedCubes (Fin d) n`.

* The bigraded vector space `T_d` is `ConfigurationProducts.CubesRing k`, the direct sum of the
  groups `H_i(C_d(n)/𝔖_n; 𝔽₂)` for `n, i ≥ 0`. This is the homology of the disjoint union of the
  spaces `C_d(n)/𝔖_n` in the text. The inclusion of the summand of bidegree `(n, i)` is
  `ConfigurationProducts.bidegreeClass k n i`.
* The product is the homology cross product followed by the map induced by the structural map
  `μ(-, -; c₁, c₂)` of the operad, for an arbitrary `(c₁, c₂) ∈ C_d(2)` (`theorem_4_18_product`,
  `theorem_4_18_map`). The unit is the generator of `H₀(C_d(0)/𝔖_0)` (`theorem_4_18_unit`).
* The variables of the ring `R_d` correspond to the sequences `1 ≤ i₁ ≤ ⋯ ≤ i_s ≤ d - 1`, `s ≥ 0`;
  the empty sequence corresponds to `u₀`. The variable for `I = (i₁, …, i_s)` has the bidegree
  `(2^s, i₁ + 2 i₂ + ⋯ + 2^{s-1} i_s)`, the bidegree of `Q_I u₀`.

The isomorphism `R_d ≅ T_d` maps the variable of `I` to a class of this bidegree. As in the text the
generators are indexed by the symbols `Q_I u₀`; they are not identified with the values of the
homology operations.
-/

@[expose] public section

noncomputable section

open TopComb TopComb.Height TopComb.ConfigurationProducts TopComb.ConfigurationCells
open TopComb.Geometry (UnorderedEuclidean)

namespace ConfigurationSpacesModTwo

variable {k a b n : ℕ}

/-- The evaluation at the centres of the cubes gives isomorphisms
`H_*(C_d(n)/𝔖_n; 𝔽₂) ≅ H_*(F(ℝ^d, n)/𝔖_n; 𝔽₂)`. -/
theorem theorem_4_18_evaluation (d n : ℕ) :
    ∃ (ev : C(UnorderedCubes (Fin d) n, UnorderedEuclidean d n))
      (e : HomologySum (UnorderedCubes (Fin d) n) ≃ₗ[F] HomologySum (UnorderedEuclidean d n)),
      (∀ c, ev (cubesProj _ n c) = Configuration.proj d n (evCentres (Fin d) n c)) ∧
        ∀ w, e w = pushSum ev w :=
  ⟨(unorderedCubesEquiv d n).toFun, pushSumEquiv (unorderedCubesEquiv d n),
    fun c ↦ unorderedCubesEquiv_proj c, fun _ ↦ rfl⟩

/-- The map `C_d(n₁)/𝔖 × C_d(n₂)/𝔖 → C_d(n₁ + n₂)/𝔖` in the definition of the product is induced by
the structural map `μ(b₁, b₂; c)` of the little cubes operad. The numbers `∑ nᵢ` and `n₁ + n₂` of
cubes are identified. -/
theorem theorem_4_18_map {d : ℕ} (n : Fin 2 → ℕ) (x : ∀ i, CubeConfiguration (Fin d) (n i))
    (c : CubeConfiguration (Fin d) 2) :
    pairUnion (n 0) (n 1) c (cubesProj _ _ (x 0), cubesProj _ _ (x 1)) =
      castCubes _ (Fin.sum_univ_two n)
        (cubesProj _ _ ((littleCubes.{0} (Fin d)).comp n x c)) :=
  pairUnion_eq_comp n x c

/-- **The product (71)** of `T_d`: for every `c ∈ C_d(2)` the product of `u ∈ H_p(C_d(a)/𝔖_a)` and
`v ∈ H_q(C_d(b)/𝔖_b)` is the image of the cross product `u × v` under the map induced by
`μ(-, -; c)`. It has the bidegree `(a + b, p + q)`. -/
theorem theorem_4_18_product (c : CubeConfiguration (Fin (k + 2)) 2) {p q : ℕ}
    (u : HomologyGroup (UnorderedCubes (Fin (k + 2)) a) p)
    (v : HomologyGroup (UnorderedCubes (Fin (k + 2)) b) q) :
    bidegreeClass k a p u * bidegreeClass k b q v = bidegreeClass k (a + b) (p + q)
      (pushHomology (pairUnion a b c) (p + q) (homologyCross p q u v)) :=
  bidegreeClass_mul c u v

/-- The unit of `T_d` is the generator of `H₀(C_d(0)/𝔖_0; 𝔽₂)`. -/
theorem theorem_4_18_unit :
    (1 : CubesRing k) = bidegreeClass k 0 0 (pointClass (UnorderedCubes (Fin (k + 2)) 0)) := rfl

/-- **Theorem 4.18**, for `d = k + 2`. The ring `T_d = ⨁ H_*(C_d(n)/𝔖_n; 𝔽₂)` is isomorphic to the
polynomial ring `R_d` with one variable for every sequence `I = (i₁, …, i_s)` with
`1 ≤ i₁ ≤ ⋯ ≤ i_s ≤ d - 1`, `s ≥ 0`. The variable of `I` corresponds to a class in
`H_i(C_d(2^s)/𝔖_{2^s}; 𝔽₂)` with `i = i₁ + 2 i₂ + ⋯ + 2^{s-1} i_s`, and the variable of the empty
sequence corresponds to the generator `u₀` of `H₀(C_d(1)/𝔖_1; 𝔽₂)`. -/
theorem theorem_4_18 (k : ℕ) : ∃ (q : ∀ I : IndexSequence (k + 1),
    HomologyGroup (UnorderedCubes (Fin (k + 2)) (2 ^ I.1.length)) (lowerDegree I.1))
    (e : MvPolynomial (IndexSequence (k + 1)) F ≃ₐ[F] CubesRing k),
      (∀ I, e (.X I) = bidegreeClass k _ _ (q I)) ∧
        q (emptySequence (k + 1)) = pointClass (UnorderedCubes (Fin (k + 2)) 1) :=
  exists_polynomialRing k

/-- **A criterion for polynomial generators**, for `d = k + 2`. Let `q_I` be classes of the
bidegrees of the symbols `Q_I u₀`. If they generate every group `H_i(C_d(n)/𝔖_n; 𝔽₂)`, `n ≥ 1`,
together with the products of classes of positive weight, then `X_I ↦ q_I` is an isomorphism
`R_d → T_d`. -/
theorem theorem_4_18_criterion (q : ∀ I : IndexSequence (k + 1),
    HomologyGroup (UnorderedCubes (Fin (k + 2)) (2 ^ I.1.length)) (lowerDegree I.1))
    (hq : ∀ n i, 1 ≤ n → decomposables k n i ⊔ Submodule.span F {w | ∃ I,
      bidegreeClass k n i w = bidegreeClass k _ _ (q I)} = ⊤) :
    Function.Bijective (MvPolynomial.aeval (R := F) fun I ↦ bidegreeClass k _ _ (q I)) :=
  polynomialMap_bijective hq

end ConfigurationSpacesModTwo
