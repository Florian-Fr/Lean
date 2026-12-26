module

public import Mathlib.RingTheory.Regular.Flat
public import TopComb.BorelCech.CircleGysin
public import TopComb.BurnsideRingLie.FiniteGroups
public import TopComb.FaceRing.Shellable
public import TopComb.QuasitoricManifolds.CohomologyRing
public import TopComb.QuasitoricManifolds.SignPowers

/-!
# The cohomology rings of quasitoric manifolds and small covers

Let `K` be a simplicial complex whose faces have at most `d` vertices, and let `Λ` be a
characteristic function for `K`. If `K` is shellable, or if `K` is Cohen–Macaulay over a field `k`
of coefficients, the linear forms of the rows of `Λ` are a regular sequence on the face ring.
Therefore the cohomology ring of the space `M(K, Λ)` is the face ring modulo these linear forms.

* `isWeaklyRegular_of_isShellingOrder`: the linear forms are a regular sequence for shellable
  complexes, over every commutative ring.
* `exists_quasitoricCohomologyEquiv_of_isShellingOrder`: **the cohomology ring of a quasitoric
  manifold** with coefficients in an arbitrary commutative ring, for a shellable complex.
* `exists_quasitoricCohomologyEquiv_of_isCohenMacaulay`: the same with coefficients in a field `k`,
  for complexes that are Cohen–Macaulay over `k`.
* `exists_smallCoverCohomologyEquiv_of_isShellingOrder`,
  `exists_smallCoverCohomologyEquiv_of_isCohenMacaulay`: **the mod 2 cohomology ring of a small
  cover.**

## References

* M. W. Davis, T. Januszkiewicz, *Convex polytopes, Coxeter orbifolds and torus actions*, Duke
  Math. J. 62 (1991), 417–451.
* B. Kind, P. Kleinschmidt, *Schälbare Cohen-Macaulay-Komplexe und ihre Parametrisierung*,
  Math. Z. 167 (1979), 173–179.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction TauCeti TopComb.FaceRing TopComb.PolyhedralProducts
  PreAbstractSimplicialComplex RingTheory.Sequence

namespace TopComb.QuasitoricManifolds

/-! ### Shellable complexes -/

/-- **Linear systems of parameters of shellable complexes are regular sequences**, over every
commutative ring: the face ring is a free module over the polynomial ring. -/
theorem isWeaklyRegular_of_isShellingOrder {ι R : Type*} [CommRing R] [Fintype ι]
    {d m : ℕ} {F : Fin m → Finset ι} (hm : 0 < m) (hF : IsShellingOrder d F)
    {Θ : Matrix (Fin (d + 1)) ι R} (hΘ : ∀ j, SpansFace Θ (F j)) :
    IsWeaklyRegular ((ofFacets F).StanleyReisnerRing R)
      ((List.finRange (d + 1)).map fun j => paramMap (ofFacets F) Θ (MvPolynomial.X j)) := by
  let A := MvPolynomial (Fin (d + 1)) R
  let B := (ofFacets F).StanleyReisnerRing R
  let : Algebra A B := (paramMap (ofFacets F) Θ).toRingHom.toAlgebra
  have : Module.Free A B := Module.Free.of_basis (restrictionBasis hm hF hΘ)
  have h := IsWeaklyRegular.of_flat (S := B)
    (MvPolynomial.isWeaklyRegular_map_X (R := R) (List.finRange (d + 1))
      (List.nodup_finRange (d + 1)))
  rwa [List.map_map] at h

/-- The image of a characteristic function under a homomorphism of rings. -/
theorem IsCharacteristic.map {ι S R : Type*} [CommRing S] [CommRing R] {d : ℕ}
    {K : PreAbstractSimplicialComplex ι} {Λ : Matrix (Fin d) ι S} (h : IsCharacteristic K Λ)
    (f : S →+* R) : IsCharacteristic K (Λ.map f) := by
  classical
  intro σ hσ
  obtain ⟨N, hN⟩ := spansFace_iff.mp (h σ hσ)
  refine spansFace_iff.mpr ⟨N.map f, ?_⟩
  have h₁ := congrArg (fun M : Matrix σ σ S => M.map f) hN
  simp only [Matrix.map_mul, Matrix.map_one f (map_zero f) (map_one f)] at h₁
  exact h₁

/-- The facets of a shelling are faces. -/
theorem facet_mem_ofFacets {ι : Type*} {d m : ℕ} {F : Fin m → Finset ι} (hF : IsShellingOrder d F)
    (j : Fin m) : F j ∈ ofFacets F := by
  classical
  refine mem_ofFacets_iff.mpr ⟨?_, j, subset_rfl⟩
  exact Finset.card_pos.mp (by rw [card_facet hF j]; omega)

section General

variable {S G E ι : Type} [CommRing S] [CommGroup G] [TopologicalSpace G] [PowerGroup S G]
  [IsTopologicalGroup G] [NormedAddCommGroup E] [NormedSpace ℝ E] [MulAction G E]
  [SphereAction G E] [ContinuousSMul G E] [CompactSpace G] [Fintype ι] [DecidableEq ι] {d : ℕ}
  {R : Type} [CommRing R] [Algebra S R] (c : LineClass S G R)

/-- **The cohomology ring of `M(K, Λ)` for a shellable complex `K`**, with coefficients in an
arbitrary commutative ring. -/
theorem exists_cohomologyRingEquiv_of_isShellingOrder
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (e : MvPolynomial ι R ≃ₐ[R] CohomologyRing R (TopCat.of (ι → MilnorJoin.Base G)))
    (he : ∀ i, e (MvPolynomial.X i) = ringPull R (ContinuousMap.eval i :
      C(ι → MilnorJoin.Base G, MilnorJoin.Base G)) (cohomologyOf c.degree c.cls))
    {m : ℕ} {F : Fin m → Finset ι} (hm : 0 < m) (hF : IsShellingOrder d F)
    {Λ : Matrix (Fin (d + 1)) ι S} (hΛ : IsCharacteristic (ofFacets F) Λ) :
    ∃ Φ : ParamQuotient (ofFacets F) (Λ.map (algebraMap S R)) ≃ₐ[R]
        CohomologyRing R (TopCat.of (toricSpace G E (ofFacets F) Λ)),
      ∀ i (f : C(toricSpace G E (ofFacets F) Λ, MilnorJoin.Base G)), IsVertexMap i f →
        Φ (paramQuotientMk _ _ (MvPolynomial.stanleyReisnerVar R (ofFacets F).faceIdeal i)) =
          ringPull R f (cohomologyOf c.degree c.cls) :=
  exists_cohomologyRingEquiv c hG e he hΛ
    ⟨F ⟨0, hm⟩, mem_augFaces.mpr (Or.inr (facet_mem_ofFacets hF _)), card_facet hF _⟩
    (isWeaklyRegular_of_isShellingOrder hm hF fun j =>
      hΛ.map (algebraMap S R) _ (facet_mem_ofFacets hF j))

end General

/-! ### Quasitoric manifolds -/

section Quasitoric

variable {ι : Type} [Fintype ι] {d : ℕ}

/-- `f : M(K, Λ) → BS¹` is a classifying map of the canonical complex line bundle of the vertex
`i`. -/
abbrev IsCircleVertexMap {K : PreAbstractSimplicialComplex ι} {Λ : Matrix (Fin d) ι ℤ} (i : ι)
    (f : C(quasitoricSpace K Λ, MilnorJoin.Base Circle)) : Prop :=
  IsVertexMap (G := Circle) (E := ℂ) i f

/-- The canonical complex line bundle of every vertex has a classifying map. -/
theorem exists_isCircleVertexMap {K : PreAbstractSimplicialComplex ι} {Λ : Matrix (Fin d) ι ℤ}
    (hΛ : IsCharacteristic K Λ) (i : ι) :
    ∃ f : C(quasitoricSpace K Λ, MilnorJoin.Base Circle), IsCircleVertexMap i f :=
  exists_isVertexMap BorelCech.isFiniteDimRealLieGroup_circle hΛ i

variable [DecidableEq ι]

/-- **The cohomology ring of a quasitoric manifold** (M. W. Davis and T. Januszkiewicz, *Convex
polytopes, Coxeter orbifolds and torus actions*, 1991), for shellable complexes and an arbitrary
commutative ring `R` of coefficients: `H*(M(K, Λ); R) ≅ R[K]/(θ_1, …, θ_d)`, where `θ_j` is the
linear form of the `j`-th row of `Λ`. The variable of the vertex `i` corresponds to the first Chern
class of the canonical line bundle of `i`. -/
theorem exists_quasitoricCohomologyEquiv_of_isShellingOrder (R : Type) [CommRing R] {m : ℕ}
    {F : Fin m → Finset ι} (hm : 0 < m) (hF : IsShellingOrder d F)
    {Λ : Matrix (Fin (d + 1)) ι ℤ} (hΛ : IsCharacteristic (ofFacets F) Λ) :
    ∃ Φ : ParamQuotient (ofFacets F) (Λ.map (algebraMap ℤ R)) ≃ₐ[R]
        CohomologyRing R (TopCat.of (quasitoricSpace (ofFacets F) Λ)),
      ∀ i (f : C(quasitoricSpace (ofFacets F) Λ, MilnorJoin.Base Circle)), IsCircleVertexMap i f →
        Φ (paramQuotientMk _ _ (MvPolynomial.stanleyReisnerVar R (ofFacets F).faceIdeal i)) =
          ringPull R f (cohomologyOf 2 (circleChern R)) := by
  obtain ⟨e, he⟩ := exists_circlePowerRingEquiv_fintype ι R
  exact exists_cohomologyRingEquiv_of_isShellingOrder (circleClass R)
    BorelCech.isFiniteDimRealLieGroup_circle e he hm hF hΛ

/-- **The cohomology ring of a quasitoric manifold** with coefficients in a field `k`, for a pure
complex of dimension `d` that is Cohen–Macaulay over `k`. For example `K` can be a triangulation of
the sphere of dimension `d`. -/
theorem exists_quasitoricCohomologyEquiv_of_isCohenMacaulay (k : Type) [Field k]
    {K : PreAbstractSimplicialComplex ι} (hK : IsCohenMacaulay k K) (hpure : K.IsPure d)
    (hne : K ≠ ⊥) {Λ : Matrix (Fin (d + 1)) ι ℤ} (hΛ : IsCharacteristic K Λ) :
    ∃ Φ : ParamQuotient K (Λ.map (algebraMap ℤ k)) ≃ₐ[k]
        CohomologyRing k (TopCat.of (quasitoricSpace K Λ)),
      ∀ i (f : C(quasitoricSpace K Λ, MilnorJoin.Base Circle)), IsCircleVertexMap i f →
        Φ (paramQuotientMk _ _ (MvPolynomial.stanleyReisnerVar k K.faceIdeal i)) =
          ringPull k f (cohomologyOf 2 (circleChern k)) := by
  obtain ⟨e, he⟩ := exists_circlePowerRingEquiv_fintype ι k
  exact exists_cohomologyRingEquiv (circleClass k) BorelCech.isFiniteDimRealLieGroup_circle e he hΛ
    (exists_mem_augFaces_card_eq hpure hne)
    (isWeaklyRegular_paramMap_of_spansFace hK hpure hne (hΛ.map (algebraMap ℤ k)))

end Quasitoric

/-! ### Small covers -/

section SmallCover

variable {ι : Type} [Fintype ι] {d : ℕ}

/-- `f : M(K, Λ) → B{±1}` is a classifying map of the canonical real line bundle of the vertex
`i`. -/
abbrev IsSignVertexMap {K : PreAbstractSimplicialComplex ι} {Λ : Matrix (Fin d) ι (ZMod 2)}
    (i : ι) (f : C(smallCover K Λ, MilnorJoin.Base ℤˣ)) : Prop :=
  IsVertexMap (G := ℤˣ) (E := ℝ) i f

/-- The canonical real line bundle of every vertex has a classifying map. -/
theorem exists_isSignVertexMap {K : PreAbstractSimplicialComplex ι}
    {Λ : Matrix (Fin d) ι (ZMod 2)} (hΛ : IsCharacteristic K Λ) (i : ι) :
    ∃ f : C(smallCover K Λ, MilnorJoin.Base ℤˣ), IsSignVertexMap i f :=
  exists_isVertexMap isFiniteDimRealLieGroup_of_finite hΛ i

variable [DecidableEq ι]

/-- **The mod 2 cohomology ring of a small cover** (M. W. Davis and T. Januszkiewicz, *Convex
polytopes, Coxeter orbifolds and torus actions*, 1991), for shellable complexes:
`H*(M(K, Λ); 𝔽₂) ≅ 𝔽₂[K]/(θ_1, …, θ_d)`, where `θ_j` is the linear form of the `j`-th row of `Λ`.
The variable of the vertex `i` corresponds to the first Stiefel–Whitney class of the canonical line
bundle of `i`. -/
theorem exists_smallCoverCohomologyEquiv_of_isShellingOrder {m : ℕ}
    {F : Fin m → Finset ι} (hm : 0 < m) (hF : IsShellingOrder d F)
    {Λ : Matrix (Fin (d + 1)) ι (ZMod 2)} (hΛ : IsCharacteristic (ofFacets F) Λ) :
    ∃ Φ : ParamQuotient (ofFacets F) Λ ≃ₐ[ZMod 2]
        CohomologyRing (ZMod 2) (TopCat.of (smallCover (ofFacets F) Λ)),
      ∀ i (f : C(smallCover (ofFacets F) Λ, MilnorJoin.Base ℤˣ)), IsSignVertexMap i f →
        Φ (paramQuotientMk _ _
            (MvPolynomial.stanleyReisnerVar (ZMod 2) (ofFacets F).faceIdeal i)) =
          ringPull (ZMod 2) f (cohomologyOf 1 universalSign) := by
  obtain ⟨e, he⟩ := exists_signPowerRingEquiv ι
  exact exists_cohomologyRingEquiv_of_isShellingOrder signClass
    isFiniteDimRealLieGroup_of_finite e he hm hF hΛ

/-- **The mod 2 cohomology ring of a small cover**, for a pure complex of dimension `d` that is
Cohen–Macaulay over `𝔽₂`. For example `K` can be a triangulation of the sphere of dimension `d`. -/
theorem exists_smallCoverCohomologyEquiv_of_isCohenMacaulay
    {K : PreAbstractSimplicialComplex ι} (hK : IsCohenMacaulay (ZMod 2) K) (hpure : K.IsPure d)
    (hne : K ≠ ⊥) {Λ : Matrix (Fin (d + 1)) ι (ZMod 2)} (hΛ : IsCharacteristic K Λ) :
    ∃ Φ : ParamQuotient K Λ ≃ₐ[ZMod 2] CohomologyRing (ZMod 2) (TopCat.of (smallCover K Λ)),
      ∀ i (f : C(smallCover K Λ, MilnorJoin.Base ℤˣ)), IsSignVertexMap i f →
        Φ (paramQuotientMk _ _ (MvPolynomial.stanleyReisnerVar (ZMod 2) K.faceIdeal i)) =
          ringPull (ZMod 2) f (cohomologyOf 1 universalSign) := by
  obtain ⟨e, he⟩ := exists_signPowerRingEquiv ι
  exact exists_cohomologyRingEquiv signClass isFiniteDimRealLieGroup_of_finite e he hΛ
    (exists_mem_augFaces_card_eq hpure hne) (isWeaklyRegular_paramMap_of_spansFace hK hpure hne hΛ)

end SmallCover

end TopComb.QuasitoricManifolds
