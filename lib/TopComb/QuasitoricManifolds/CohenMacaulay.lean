module

public import TopComb.FaceNumbers.SimplicialSphere
public import TopComb.QuasitoricManifolds.BettiNumbers
public import TopComb.QuasitoricManifolds.IntegralForms

/-!
# Quasitoric manifolds and small covers of triangulated spheres

The boundary complex of a simplicial polytope is a triangulation of a sphere, and triangulations of
spheres are Cohen–Macaulay over every field. The results for shellable complexes are proved here for
Cohen–Macaulay complexes, and stated for triangulated spheres.

* `exists_quasitoricCohomologyEquiv_int_of_homeomorph_sphere`: **the integral cohomology ring of a
  quasitoric manifold**, `H*(M(K, Λ); ℤ) ≅ ℤ[K]/(θ_1, …, θ_d)`, for a triangulation `K` of the
  sphere of dimension `d - 1`. The general form for complexes that are Cohen–Macaulay over all prime
  fields is `exists_quasitoricCohomologyEquiv_int`.
* `exists_smallCoverCohomologyEquiv_of_homeomorph_sphere`: **the mod 2 cohomology ring of a small
  cover.**
* `finrank_quasitoricCohomology_of_isCohenMacaulay`,
  `finrank_smallCoverCohomology_of_isCohenMacaulay`: the Betti numbers are the `h`-numbers of `K`.

## References

* M. W. Davis, T. Januszkiewicz, *Convex polytopes, Coxeter orbifolds and torus actions*, Duke
  Math. J. 62 (1991), 417–451.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction TauCeti TopComb.FaceRing TopComb.PolyhedralProducts Module Metric
  PreAbstractSimplicialComplex RingTheory.Sequence TopComb.FaceNumbers

namespace TopComb.QuasitoricManifolds

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ} {K : PreAbstractSimplicialComplex ι}

/-! ### Integral coefficients -/

/-- **The integral cohomology ring of a quasitoric manifold** (M. W. Davis and T. Januszkiewicz,
*Convex polytopes, Coxeter orbifolds and torus actions*, 1991), for a pure complex of dimension `d`
that is Cohen–Macaulay over `ℚ` and over the field `ℤ/p` for every prime `p`. The variable of the
vertex `i` corresponds to the first Chern class of the canonical line bundle of `i`. -/
theorem exists_quasitoricCohomologyEquiv_int
    (hK : ∀ (p : ℕ) [Fact p.Prime], IsCohenMacaulay (ZMod p) K) (hQ : IsCohenMacaulay ℚ K)
    (hpure : K.IsPure d) (hne : K ≠ ⊥) {Λ : Matrix (Fin (d + 1)) ι ℤ}
    (hΛ : IsCharacteristic K Λ) :
    ∃ Φ : ParamQuotient K Λ ≃ₐ[ℤ] CohomologyRing ℤ (TopCat.of (quasitoricSpace K Λ)),
      ∀ i (f : C(quasitoricSpace K Λ, MilnorJoin.Base Circle)), IsCircleVertexMap i f →
        Φ (paramQuotientMk _ _ (MvPolynomial.stanleyReisnerVar ℤ K.faceIdeal i)) =
          ringPull ℤ f (cohomologyOf 2 (circleChern ℤ)) := by
  obtain ⟨e, he⟩ := exists_circlePowerRingEquiv_fintype ι ℤ
  refine exists_cohomologyRingEquiv (circleClass ℤ) BorelCech.isFiniteDimRealLieGroup_circle e he
    hΛ (exists_mem_augFaces_card_eq hpure hne)
    (isWeaklyRegular_int_of_forall_prime (fun p hp => ?_) ?_)
  · have : Fact p.Prime := ⟨hp⟩
    exact isWeaklyRegular_paramMap_of_spansFace (hK p) hpure hne
      (hΛ.map (algebraMap ℤ (ZMod p)))
  · exact isWeaklyRegular_paramMap_of_spansFace hQ hpure hne (hΛ.map (algebraMap ℤ ℚ))

/-- **The integral cohomology ring of a quasitoric manifold** (M. W. Davis and T. Januszkiewicz,
*Convex polytopes, Coxeter orbifolds and torus actions*, 1991): if the polyhedron of `K` is a sphere
of dimension `d`, and `Λ` is a characteristic function with values in `ℤ^{d + 1}`, then
`H*(M(K, Λ); ℤ) ≅ ℤ[K]/(θ_1, …, θ_{d + 1})`. The variable of the vertex `i` corresponds to the first
Chern class of the canonical line bundle of `i`. -/
theorem exists_quasitoricCohomologyEquiv_int_of_homeomorph_sphere
    (h : Nerve.Poly K ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)
    {Λ : Matrix (Fin (d + 1)) ι ℤ} (hΛ : IsCharacteristic K Λ) :
    ∃ Φ : ParamQuotient K Λ ≃ₐ[ℤ] CohomologyRing ℤ (TopCat.of (quasitoricSpace K Λ)),
      ∀ i (f : C(quasitoricSpace K Λ, MilnorJoin.Base Circle)), IsCircleVertexMap i f →
        Φ (paramQuotientMk _ _ (MvPolynomial.stanleyReisnerVar ℤ K.faceIdeal i)) =
          ringPull ℤ f (cohomologyOf 2 (circleChern ℤ)) :=
  have hK := K.faces.toFinite
  exists_quasitoricCohomologyEquiv_int (fun _ _ => isCohenMacaulay_of_homeomorph_sphere hK h)
    (isCohenMacaulay_of_homeomorph_sphere hK h) (isPure_of_homeomorph_sphere hK h)
    (ne_bot_of_homeomorph_sphere h) hΛ

/-- **The mod 2 cohomology ring of a small cover** (M. W. Davis and T. Januszkiewicz, *Convex
polytopes, Coxeter orbifolds and torus actions*, 1991): if the polyhedron of `K` is a sphere of
dimension `d`, and `Λ` is a characteristic function with values in `𝔽₂^{d + 1}`, then
`H*(M(K, Λ); 𝔽₂) ≅ 𝔽₂[K]/(θ_1, …, θ_{d + 1})`. The variable of the vertex `i` corresponds to the
first Stiefel–Whitney class of the canonical line bundle of `i`. -/
theorem exists_smallCoverCohomologyEquiv_of_homeomorph_sphere
    (h : Nerve.Poly K ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)
    {Λ : Matrix (Fin (d + 1)) ι (ZMod 2)} (hΛ : IsCharacteristic K Λ) :
    ∃ Φ : ParamQuotient K Λ ≃ₐ[ZMod 2] CohomologyRing (ZMod 2) (TopCat.of (smallCover K Λ)),
      ∀ i (f : C(smallCover K Λ, MilnorJoin.Base ℤˣ)), IsSignVertexMap i f →
        Φ (paramQuotientMk _ _ (MvPolynomial.stanleyReisnerVar (ZMod 2) K.faceIdeal i)) =
          ringPull (ZMod 2) f (cohomologyOf 1 universalSign) :=
  have hK := K.faces.toFinite
  exists_smallCoverCohomologyEquiv_of_isCohenMacaulay
    (isCohenMacaulay_of_homeomorph_sphere hK h) (isPure_of_homeomorph_sphere hK h)
    (ne_bot_of_homeomorph_sphere h) hΛ

/-! ### Betti numbers -/

/-- **The Betti numbers of a quasitoric manifold** (M. W. Davis and T. Januszkiewicz, 1991) with
coefficients in a field `k`, for a pure complex of dimension `d` that is Cohen–Macaulay over `k`:
`b_{2i} = h_i(K)`, and the cohomology vanishes in the odd degrees. -/
theorem finrank_quasitoricCohomology_of_isCohenMacaulay (k : Type) [Field k]
    (hK : IsCohenMacaulay k K) (hpure : K.IsPure d) (hne : K ≠ ⊥) {Λ : Matrix (Fin (d + 1)) ι ℤ}
    (hΛ : IsCharacteristic K Λ) :
    (∀ i, (finrank k (CohomologyGroup k (TopCat.of (quasitoricSpace K Λ)) (2 * i)) : ℤ) =
      K.hNumber (d + 1) i) ∧
      ∀ p, Odd p → Subsingleton (CohomologyGroup k (TopCat.of (quasitoricSpace K Λ)) p) := by
  obtain ⟨Φ, hΦ⟩ := exists_quasitoricCohomologyEquiv_of_isCohenMacaulay k hK hpure hne hΛ
  obtain ⟨h₁, h₂⟩ := nonempty_gradedPiece_equiv Φ two_ne_zero fun i => by
    obtain ⟨f, hf⟩ := exists_isCircleVertexMap hΛ i
    exact ⟨_, (hΦ i f hf).trans (cohomologyRingMap_of _ _ _)⟩
  refine ⟨fun i => ?_, fun p hp => h₂ p fun h =>
    Nat.not_even_iff_odd.mpr hp (even_iff_two_dvd.mpr h)⟩
  obtain ⟨e⟩ := h₁ i
  rw [← e.finrank_eq]
  exact finrank_gradedPiece_of_spansFace hK hpure hne (hΛ.map (algebraMap ℤ k)) i

/-- **The mod 2 Betti numbers of a small cover** (M. W. Davis and T. Januszkiewicz, 1991), for a
pure complex of dimension `d` that is Cohen–Macaulay over `𝔽₂`: `b_i = h_i(K)`. -/
theorem finrank_smallCoverCohomology_of_isCohenMacaulay (hK : IsCohenMacaulay (ZMod 2) K)
    (hpure : K.IsPure d) (hne : K ≠ ⊥) {Λ : Matrix (Fin (d + 1)) ι (ZMod 2)}
    (hΛ : IsCharacteristic K Λ) (i : ℕ) :
    (finrank (ZMod 2) (CohomologyGroup (ZMod 2) (TopCat.of (smallCover K Λ)) i) : ℤ) =
      K.hNumber (d + 1) i := by
  obtain ⟨Φ, hΦ⟩ := exists_smallCoverCohomologyEquiv_of_isCohenMacaulay hK hpure hne hΛ
  obtain ⟨h₁, -⟩ := nonempty_gradedPiece_equiv Φ one_ne_zero fun i => by
    obtain ⟨f, hf⟩ := exists_isSignVertexMap hΛ i
    exact ⟨_, (hΦ i f hf).trans (cohomologyRingMap_of _ _ _)⟩
  obtain ⟨e⟩ := h₁ i
  rw [one_mul] at e
  rw [← e.finrank_eq]
  exact finrank_gradedPiece_of_spansFace hK hpure hne hΛ i

end TopComb.QuasitoricManifolds
