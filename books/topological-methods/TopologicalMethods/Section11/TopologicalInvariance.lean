module

public import TopComb.ConstructibleComplexes.ProjectiveSpaces
public import TopComb.FaceNumbers.SimplicialSphere
public import TopComb.LocalHomology.Balls
public import TopComb.LocalHomology.Buchsbaum
public import TopComb.LocalHomology.Munkres

/-!
# Section 11: the topological invariance of the Cohen–Macaulay property

A. Björner, *Topological methods*, Theorem 11.8 and its consequences, p. 1856.

`Nerve.Poly K` is the space of the complex `K`. The complexes in this file are finite.
`LocalHomology.IsHomologyAcyclicBelow R X d` says that the reduced singular homology `H̃_i(X; R)`
vanishes for `i < d`, and `LocalHomology.IsLocallyAcyclicBelow R X d` says that the relative
singular homology `H_i(X, X ∖ {p}; R)` vanishes for all points `p` of `X` and all `i < d`.
-/

@[expose] public section

open CategoryTheory Limits Metric Module TauCeti PreAbstractSimplicialComplex TopComb

namespace TopologicalMethods

variable {R : Type} [CommRing R] {X : Type} [TopologicalSpace X] {d : ℕ} {ι κ : Type*} [Finite ι]
  [Finite κ] [DecidableEq ι] [DecidableEq κ] {K : PreAbstractSimplicialComplex ι}
  {L : PreAbstractSimplicialComplex κ}

/-- **Theorem 11.8** (p. 1856), the theorem of Munkres: let `K` be a finite complex of dimension `d`
whose space is homeomorphic to `X`. Then `K` is CM/`R` if and only if `H̃_i(X; R) = 0` and
`H_i(X, X ∖ {p}; R) = 0` for all `p ∈ X` and all `i < d`. Here `R` is any commutative ring. -/
theorem theorem_11_8 (hd : ∀ σ ∈ K, σ.card ≤ d + 1) (hσ : ∃ σ ∈ K, σ.card = d + 1)
    (e : Nerve.Poly K ≃ₜ X) : IsCohenMacaulay R K ↔
      (∀ i < d, IsZero ((reducedSingularHomologyFunctor (ModuleCat.of R R) i).obj (TopCat.of X))) ∧
        ∀ p : X, ∀ i < d, IsZero (localHomology (ModuleCat.of R R) {p} i) :=
  LocalHomology.isCohenMacaulay_iff_of_homeomorph hd hσ e

/-- **Before Theorem 11.8** (p. 1856): whether a finite complex is CM/`R` depends only on the
topology of its space. -/
theorem section_11_invariance (e : Nerve.Poly K ≃ₜ Nerve.Poly L) :
    IsCohenMacaulay R K ↔ IsCohenMacaulay R L :=
  LocalHomology.isCohenMacaulay_congr e

/-- **After Theorem 11.8** (p. 1856), manifolds: if `M` is a manifold of dimension `d` and the
reduced homology of `M` vanishes below the degree `d`, every finite triangulation of `M` is CM. -/
theorem section_11_manifold [T1Space X] [ChartedSpace (EuclideanSpace ℝ (Fin d)) X]
    (h : LocalHomology.IsHomologyAcyclicBelow R X d) (e : Nerve.Poly K ≃ₜ X) :
    IsCohenMacaulay R K :=
  LocalHomology.isCohenMacaulay_of_homologyManifold
    (fun x _ hi => LocalHomology.isZero_of_chartedSpace x hi) h e

/-- **After Theorem 11.8** (p. 1856), manifolds with boundary: if `M` is a manifold with boundary of
dimension `d ≥ 1` and the reduced homology of `M` vanishes below the degree `d`, every finite
triangulation of `M` is CM. -/
theorem section_11_manifold_boundary [NeZero d] [T1Space X] [ChartedSpace (EuclideanHalfSpace d) X]
    (h : LocalHomology.IsHomologyAcyclicBelow R X d) (e : Nerve.Poly K ≃ₜ X) :
    IsCohenMacaulay R K :=
  LocalHomology.isCohenMacaulay_of_homologyManifold
    (fun x _ hi => LocalHomology.isZero_of_chartedSpace_halfSpace x hi) h e

/-- **After Theorem 11.8** (p. 1856), (1): every triangulation of the `d`-sphere is CM/`ℤ`, and it
is CM over every commutative ring. -/
theorem section_11_sphere {S : Type*} [CommRing S]
    (e : Nerve.Poly K ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) : IsCohenMacaulay S K :=
  FaceNumbers.isCohenMacaulay_of_homeomorph_sphere (Set.toFinite _) e

/-- **After Theorem 11.8** (p. 1856), (1): every triangulation of the `d`-ball is CM/`ℤ`, and it is
CM over every commutative ring. -/
theorem section_11_ball {S : Type*} [CommRing S]
    (e : Nerve.Poly K ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) : IsCohenMacaulay S K :=
  LocalHomology.isCohenMacaulay_of_homeomorph_closedBall e

/-- **After Theorem 11.8** (p. 1856), (2): a triangulation of the real projective space of dimension
`d ≥ 2` is CM/`k` if and only if the characteristic of the field `k` is not `2`. The real projective
line is a circle, and its triangulations are CM over every field. -/
theorem section_11_projectiveSpace {k : Type*} [Field k] (hd : 2 ≤ d)
    (e : Nerve.Poly K ≃ₜ RealProjectiveSpace d) : IsCohenMacaulay k K ↔ ringChar k ≠ 2 := by
  rw [Coefficients.isCohenMacaulay_field_iff_of_homeomorph_realProjectiveSpace hd e, not_iff_not]
  rw [← Nat.cast_ofNat, ringChar.spec, Nat.dvd_prime Nat.prime_two]
  exact or_iff_right (CharP.ringChar_ne_one)

end TopologicalMethods
