module

public import TopComb.CompactLie.LieBridge
public import TopComb.TransformationGroups.SigmaHomology.ComplementaryArc
public import TopComb.TransformationGroups.SigmaHomology.IntervalSelfEquivalences
public import TopComb.TransformationGroups.SigmaHomology.IntervalUniqueness
public import TopComb.TransformationGroups.SigmaHomology.KnotManifoldHomology

/-!
# Complements to Theorem V.2.1, Example V.7.4 and Theorem V.11.5

Statements of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972):
Theorem V.2.1 (p. 230) for `n - d - 1 = 0`, the statements of Example V.7.4 (p. 263) over the arc
`I`, and the remarks on Theorem V.11.5 (p. 291).

Encodings.

* *Theorem V.2.1.* As in `CompactTransformationGroups/ChapterV/ComplementaryDimension.lean`, with
  `n = d + 1`. "`dim M^G = 0`" is read as: some point of `M^G` is isolated in `M^G`
  (`TopComb.IsLocallyEuclideanAt _ 0`). A cohomology 0-sphere is a pair of points, `M* = M/G` is
  `orbitRel.Quotient G M`, a contractible 1-manifold with boundary is an arc `I`, and the unit
  sphere of `ℝᵈ⁺¹ × ℝ` is `TopComb.SuspensionSphere d`.
* *Example V.7.4.* As in `CompactTransformationGroups/ChapterV/HalfTurns.lean`. The orbit structure
  of `I`, type `O(n - 1)` at `0` and `1` and type `O(n - 2)` between them, is
  `TopComb.intervalOrbitStructure n`, and `S^{n-1} × S^{n-1}` over `I` is
  `TopComb.sigmaTorusSpaceOver hn`, with the projection `(x, y) ↦ (1 - x · y)/2`. The set
  `[X, A; Y, S]` of homotopy classes of maps of pairs is `TopComb.PairClasses X Y A S`, and the set
  of classes of self-equivalences over `I`, modulo homotopy through self-equivalences over `I`, is
  `TopComb.SpaceOver.SelfEquivalenceClasses`. `N = O(2)` is `TopComb.O2` and
  `S = O(1) × O(1) ⊆ O(2)` is `TopComb.axisSubgroup`.
* *Theorem V.11.5.* As in `CompactTransformationGroups/ChapterV/KnotManifolds.lean`. Cohomology is
  Čech cohomology, and homology is singular homology with integral coefficients,
  `TopComb.IntegralHomology`.

* Theorem V.2.1 for `n - d - 1 = 0`: `theorem_V_2_1_zero`, `theorem_V_2_1_zero_classification`,
  `theorem_V_2_1_zero_unique`, `theorem_V_2_1_zero_simplyConnected`.
* Example V.7.4 over `I`: `example_V_7_4_interval`, `example_V_7_4_interval_selfEquivalences`.
* The remarks on Theorem V.11.5: `remark_V_11_5_finite`, `remark_V_11_5_homology`,
  `remark_V_11_5_homology_branched`.
-/

@[expose] public section

noncomputable section

open Set MulAction Matrix Metric TopComb TauCeti

open scoped ContDiff

namespace CompactTransformationGroups

universe u

section ComplementaryDimension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Hm : Type*} [TopologicalSpace Hm] (J : ModelWithCorners ℝ E Hm)
  {G : Type u} [TopologicalSpace G] [ChartedSpace Hm G] [Group G] [LieGroup J ∞ G]
  [CompactSpace G]

include J in
/-- **Theorem V.2.1 for `n - d - 1 = 0`** (Bredon, *Introduction to Compact Transformation Groups*,
Theorem V.2.1, p. 230). Let the compact Lie group `G` act locally smoothly on a compact
`(d + 1)`-manifold `M` which is a cohomology `(d + 1)`-sphere, with principal orbits of dimension
`d = dim G/H`, and suppose that some fixed point is isolated in `M^G`. Then

* all nonfixed orbits are principal and are equivalent to `Sᵈ` with one orthogonal `G`-action;
* `M^G` consists of two points;
* `M*` is an arc, with the two fixed points over its ends;
* there is a cross section in `M^H` for the orbit map `M → M*`. -/
theorem theorem_V_2_1_zero {d : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin (d + 1))) M] [T2Space M] [SecondCountableTopology M]
    [CompactSpace M] [MulAction G M] [ContinuousSMul G M] (hM : IsLocallySmooth G M)
    (hS : Cech.IsIntCohomologySphere M (d + 1)) {H : Subgroup G} (hH : IsPrincipalIsotropy G M H)
    (hd : coveringDim (G ⧸ H) = d)
    (hF : ∃ (x : M) (hx : x ∈ fixedPoints G M),
      IsLocallyEuclideanAt (⟨x, hx⟩ : fixedPoints G M) 0) :
    (∃ ρ : G →* Matrix.orthogonalGroup (Fin (d + 1)) ℝ, Continuous ρ ∧
      ∀ x : M, x ∉ fixedPoints G M → IsPrincipalOrbit G x ∧
        ∃ e : orbit G x ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
          ∀ (g : G) (y : orbit G x),
            (e (g • y) : EuclideanSpace ℝ (Fin (d + 1))) = orthogonalOp ρ g (e y)) ∧
    (∃ x₀ x₁ : M, x₀ ≠ x₁ ∧ fixedPoints G M = {x₀, x₁}) ∧
    (∃ e : orbitRel.Quotient G M ≃ₜ unitInterval, ∀ x : M, x ∈ fixedPoints G M ↔
      (e (Quotient.mk _ x) : ℝ) = 0 ∨ (e (Quotient.mk _ x) : ℝ) = 1) ∧
    ∃ σ : C(orbitRel.Quotient G M, M), (∀ q, Quotient.mk (orbitRel G M) (σ q) = q) ∧
      ∀ q, H ≤ stabilizer G (σ q) := by
  obtain ⟨x₀, hx₀, hloc⟩ := hF
  have hG := isFiniteDimRealLieGroup_of_lieGroup J G
  have hMe : Cech.IsLocallyEuclidean (d + 1) M := Cech.isLocallyEuclidean_of_chartedSpace
  obtain ⟨⟨x₁, x₂, h₁₂, hfix⟩, hpr, e, he, σ, hσ⟩ :=
    exists_fixedPoints_eq_pair hG hM hMe hS hH hd hx₀ hloc
  obtain ⟨ρ, hρ, htr, -, F, hF⟩ := exists_suspension_homeomorph hG hM hMe hS hH hd hx₀ hloc
  exact ⟨⟨ρ, hρ, fun x hx => ⟨hpr x hx, exists_orbit_homeomorph_of_suspension htr F hF hx⟩⟩,
    ⟨x₁, x₂, h₁₂, hfix⟩, ⟨e, he⟩, σ, hσ⟩

include J in
/-- **The spaces of Theorem V.2.1 for `n - d - 1 = 0`** (Bredon, *Introduction to Compact
Transformation Groups*, Theorem V.2.1, p. 230). In the situation of `theorem_V_2_1_zero` there are a
continuous homomorphism `ρ : G → O(d + 1)`, transitive on `Sᵈ` and with isotropy group `H` at a unit
vector, and an equivariant homeomorphism of `M` onto the unit sphere of `ℝᵈ⁺¹ × ℝ`, `G` acting
by `ρ` on `ℝᵈ⁺¹` and trivially on `ℝ`. -/
theorem theorem_V_2_1_zero_classification {d : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin (d + 1))) M] [T2Space M] [SecondCountableTopology M]
    [CompactSpace M] [MulAction G M] [ContinuousSMul G M] (hM : IsLocallySmooth G M)
    (hS : Cech.IsIntCohomologySphere M (d + 1)) {H : Subgroup G} (hH : IsPrincipalIsotropy G M H)
    (hd : coveringDim (G ⧸ H) = d)
    (hF : ∃ (x : M) (hx : x ∈ fixedPoints G M),
      IsLocallyEuclideanAt (⟨x, hx⟩ : fixedPoints G M) 0) :
    ∃ ρ : G →* Matrix.orthogonalGroup (Fin (d + 1)) ℝ, Continuous ρ ∧
      (∀ u v : EuclideanSpace ℝ (Fin (d + 1)), ‖u‖ = 1 → ‖v‖ = 1 → ∃ g, orthogonalOp ρ g u = v) ∧
      (∃ v : EuclideanSpace ℝ (Fin (d + 1)), ‖v‖ = 1 ∧ ∀ g, orthogonalOp ρ g v = v ↔ g ∈ H) ∧
      ∃ F : M ≃ₜ SuspensionSphere d, ∀ (g : G) x,
        (F (g • x)).1.fst = orthogonalOp ρ g (F x).1.fst ∧ (F (g • x)).1.snd = (F x).1.snd := by
  obtain ⟨x₀, hx₀, hloc⟩ := hF
  exact exists_suspension_homeomorph (isFiniteDimRealLieGroup_of_lieGroup J G) hM
    Cech.isLocallyEuclidean_of_chartedSpace hS hH hd hx₀ hloc

include J in
/-- **The correspondence of Theorem V.2.1 for `n - d - 1 = 0`** (Bredon, *Introduction to Compact
Transformation Groups*, Theorem V.2.1, p. 230). The orbit space `M*` is an arc for all actions as in
`theorem_V_2_1_zero`; correspondingly, two such actions on `M` and `N` with the same principal
isotropy group `H` are equivalent. -/
theorem theorem_V_2_1_zero_unique {d : ℕ} {M N : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin (d + 1))) M] [T2Space M] [SecondCountableTopology M]
    [CompactSpace M] [MulAction G M] [ContinuousSMul G M] (hM : IsLocallySmooth G M)
    (hS : Cech.IsIntCohomologySphere M (d + 1)) {H : Subgroup G} (hH : IsPrincipalIsotropy G M H)
    (hd : coveringDim (G ⧸ H) = d)
    (hF : ∃ (x : M) (hx : x ∈ fixedPoints G M),
      IsLocallyEuclideanAt (⟨x, hx⟩ : fixedPoints G M) 0)
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin (d + 1))) N] [T2Space N]
    [SecondCountableTopology N] [CompactSpace N] [MulAction G N] [ContinuousSMul G N]
    (hN : IsLocallySmooth G N) (hSN : Cech.IsIntCohomologySphere N (d + 1))
    (hHN : IsPrincipalIsotropy G N H)
    (hFN : ∃ (x : N) (hx : x ∈ fixedPoints G N),
      IsLocallyEuclideanAt (⟨x, hx⟩ : fixedPoints G N) 0) :
    ∃ F : M ≃ₜ N, ∀ (g : G) x, F (g • x) = g • F x := by
  obtain ⟨x₀, hx₀, hloc⟩ := hF
  obtain ⟨y₀, hy₀, hlocN⟩ := hFN
  exact exists_homeomorph_of_isolated (isFiniteDimRealLieGroup_of_lieGroup J G) hM
    Cech.isLocallyEuclidean_of_chartedSpace hS hH hd hx₀ hloc hN
    Cech.isLocallyEuclidean_of_chartedSpace hSN hHN hy₀ hlocN

include J in
/-- **Simple connectivity in Theorem V.2.1 for `n - d - 1 = 0`** (Bredon, *Introduction to Compact
Transformation Groups*, Theorem V.2.1, p. 230). In the situation of `theorem_V_2_1_zero`, where `M*`
is an arc, `M` is simply connected if and only if `d ≥ 1`. For `d = 0` the manifold `M` is a circle
on which `G` acts through a reflection. -/
theorem theorem_V_2_1_zero_simplyConnected {d : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin (d + 1))) M] [T2Space M] [SecondCountableTopology M]
    [CompactSpace M] [MulAction G M] [ContinuousSMul G M] (hM : IsLocallySmooth G M)
    (hS : Cech.IsIntCohomologySphere M (d + 1)) {H : Subgroup G} (hH : IsPrincipalIsotropy G M H)
    (hd : coveringDim (G ⧸ H) = d)
    (hF : ∃ (x : M) (hx : x ∈ fixedPoints G M),
      IsLocallyEuclideanAt (⟨x, hx⟩ : fixedPoints G M) 0) :
    SimplyConnectedSpace (orbitRel.Quotient G M) ∧ (SimplyConnectedSpace M ↔ 1 ≤ d) := by
  obtain ⟨-, -, ⟨e, -⟩, -⟩ := theorem_V_2_1_zero J hM hS hH hd hF
  obtain ⟨-, -, -, -, F, -⟩ := theorem_V_2_1_zero_classification J hM hS hH hd hF
  have : ContractibleSpace unitInterval :=
    (convex_Icc (𝕜 := ℝ) (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  have := e.toHomotopyEquiv.contractibleSpace
  refine ⟨inferInstance, ?_⟩
  rw [← SuspensionSphere.simplyConnectedSpace_iff]
  exact ⟨fun _ => F.symm.toHomotopyEquiv.simplyConnectedSpace,
    fun _ => F.toHomotopyEquiv.simplyConnectedSpace⟩

end ComplementaryDimension

/-! ### Example V.7.4 over the arc -/

/-- **Example V.7.4, the `O(n)`-spaces over `I`** (Bredon, *Introduction to Compact Transformation
Groups*, Example V.7.4, p. 263). For `n ≥ 2` there is, up to equivalence over `I`, just one
Hausdorff `O(n)`-space over `I` with orbit type `O(n)/O(n - 1)` at the ends and `O(n)/O(n - 2)`
between them, namely `S^{n-1} × S^{n-1}` with the diagonal action. -/
theorem example_V_7_4_interval {n : ℕ} (hn : 2 ≤ n) {W : Type u} [TopologicalSpace W] [T2Space W]
    [MulAction (orthogonalGroup (Fin n) ℝ) W] [ContinuousSMul (orthogonalGroup (Fin n) ℝ) W]
    (s : SpaceOver (intervalOrbitStructure n) W) : (sigmaTorusSpaceOver hn).Equivalent s :=
  sigmaTorusSpaceOver_equivalent hn s

/-- **Example V.7.4, the self-equivalences over `I`** (Bredon, *Introduction to Compact
Transformation Groups*, Example V.7.4, p. 263). For `n ≥ 2` the homotopy classes of
self-equivalences of `S^{n-1} × S^{n-1}` over `I` correspond to `[I, ∂I; O(2), O(1) × O(1)]`: the
class of `γ` corresponds to the class of the self-equivalence which acts on the point
`(e₀, cos(πt) e₀ + sin(πt) e₁)` of the cross section by the matrix `γ(t)` in the plane of `e₀`,
`e₁`. -/
theorem example_V_7_4_interval_selfEquivalences {n : ℕ} (hn : 2 ≤ n) :
    ∃ F : PairClasses unitInterval O2 {0, 1} (axisSubgroup : Set O2) ≃
        (sigmaTorusSpaceOver hn).SelfEquivalenceClasses,
      ∀ γ : PairMap unitInterval O2 {0, 1} (axisSubgroup : Set O2),
        ∃ f : (sigmaTorusSpaceOver hn).SelfEquivalence,
          F (Quotient.mk _ γ) = Quotient.mk _ f ∧ ∀ t : unitInterval,
            (f.1 (torusSection hn (Real.pi * t))).fst =
                (γ.1 t).ent 0 0 • sigmaE0 hn + (γ.1 t).ent 1 0 • sigmaE1 hn ∧
              (f.1 (torusSection hn (Real.pi * t))).snd =
                Real.cos (Real.pi * t) •
                    ((γ.1 t).ent 0 0 • sigmaE0 hn + (γ.1 t).ent 1 0 • sigmaE1 hn) +
                  Real.sin (Real.pi * t) •
                    ((γ.1 t).ent 0 1 • sigmaE0 hn + (γ.1 t).ent 1 1 • sigmaE1 hn) :=
  ⟨pairClassesSelfEquiv hn, fun γ => ⟨pairSelfEquiv hn γ, rfl, pairMove_torusSection hn γ⟩⟩

/-! ### The remarks on Theorem V.11.5 -/

section KnotManifolds

variable
  (oB : HomologicalOrientation (sphere (0 : EuclideanSpace ℝ (Fin (1 + 2 + 1))) 1)
    (EuclideanSpace ℝ (Fin (1 + 2))) (1 + 2))
  {A : Set (sphere (0 : EuclideanSpace ℝ (Fin (1 + 2 + 1))) 1)} (hA : IsClosed A)
  [ChartedSpace (EuclideanSpace ℝ (Fin 1)) A]
  (oA : HomologicalOrientation A (EuclideanSpace ℝ (Fin 1)) 1)
  (eA : A ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (1 + 1))) 1)
  (hflat : ∀ a ∈ A, IsLocallyFlatAt 1 A a) {n : ℕ} (hn : 2 ≤ n)
  {M : Type} [TopologicalSpace M] [T2Space M] [MulAction (orthogonalGroup (Fin n) ℝ) M]
  [ContinuousSMul (orthogonalGroup (Fin n) ℝ) M]
  (s : SpaceOver (knotStructure n (range (closedBallCollar (EuclideanSpace ℝ
    (Fin (1 + 2 + 1)))).bottom) ((closedBallCollar _).bottom '' A)) M)
  (hs : (closedBallCollar _).IsAmenable hA oB oA hn s)

include oB hA oA eA hflat hn hs

/-- **`Hⁿ⁺¹(M^{2n+1}(Σ); ℤ)` is finite** (Bredon, *Introduction to Compact Transformation Groups*,
the remarks on Theorem V.11.5, p. 291), for a tame knot `Σ ⊂ S³` and `n ≥ 2`; its order is odd. -/
theorem remark_V_11_5_finite :
    Finite (Cech.cohomology PUnit.{1} M ∅ Cech.intCoeff.{0} (n + 1)) ∧
      Odd (Nat.card (Cech.cohomology PUnit.{1} M ∅ Cech.intCoeff.{0} (n + 1))) :=
  finite_and_odd_cohomology_knotSpace oB hA oA hflat eA hn s hs

/-- **The homology of `M^{2n+1}(Σ)`** (Bredon, *Introduction to Compact Transformation Groups*, the
remarks on Theorem V.11.5, p. 291), for a tame knot `Σ ⊂ S³` and odd `n ≥ 2`: `H₀ ≅ ℤ`,
`H_{2n+1} ≅ ℤ`, `H_n` is finite of odd order, and all other homology groups vanish. -/
theorem remark_V_11_5_homology (ho : Odd n) :
    Nonempty (IntegralHomology 0 M ≃+ ℤ) ∧ Nonempty (IntegralHomology (2 * n + 1) M ≃+ ℤ) ∧
    (Finite (IntegralHomology n M) ∧ Odd (Nat.card (IntegralHomology n M))) ∧
    ∀ i, i ≠ 0 → i ≠ n → i ≠ 2 * n + 1 → Subsingleton (IntegralHomology i M) :=
  homology_knotSpace_of_odd oB hA oA hflat eA hn s hs ho

/-- **`H_n(M^{2n+1}(Σ)) ≅ H₁(M³(Σ))`** (Bredon, *Introduction to Compact Transformation Groups*, the
remarks on Theorem V.11.5, p. 291), for a tame knot `Σ ⊂ S³`, odd `n ≥ 2` and the double covering
`N = M³(Σ)` of `S³` branched along `Σ`: the groups `H_n(M)`, `Hⁿ⁺¹(M)`, `H²(N)` and `H₁(N)` with
integral coefficients are isomorphic. -/
theorem remark_V_11_5_homology_branched (ho : Odd n) {N : Type} [TopologicalSpace N]
    [CompactSpace N] {q : N → sphere (0 : EuclideanSpace ℝ (Fin (1 + 2 + 1))) 1}
    (hq : IsBranchedDoubleCover q A) :
    Nonempty (IntegralHomology n M ≃+ Cech.cohomology PUnit.{1} M ∅ Cech.intCoeff.{0} (n + 1)) ∧
    Nonempty (Cech.cohomology PUnit.{1} M ∅ Cech.intCoeff.{0} (n + 1) ≃+
      Cech.cohomology PUnit.{1} N ∅ Cech.intCoeff.{0} 2) ∧
    Nonempty (Cech.cohomology PUnit.{1} N ∅ Cech.intCoeff.{0} 2 ≃+ IntegralHomology 1 N) :=
  nonempty_homology_knotSpace_equiv oB hA oA hflat eA hn s hs ho hq

end KnotManifolds

end CompactTransformationGroups
