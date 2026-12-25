module

public import TopComb.TransformationGroups.KnotSpaceConverse

/-!
# The invariant of a symmetric family of Gram matrices

Let `X` be a compact contractible `(k + 3)`-manifold with boundary `B`, let `A ⊆ B` be a closed
oriented `k`-manifold, and let `σ` be a homeomorphism of `B` with `σ(A) = A`. For a family `S` of
Gram matrices over `X` with `S ∘ σ = S` on `B`, the invariants `γ_a(S)` and `γ_{σ(a)}(S)` at a
locally flat point `a` of `A` agree up to a sign that depends on `a` only, not on `S`
(`TopComb.BoundaryCollar.exists_unit_knotDegree_symm`). So such a family is determined up to
homotopy of its angle by the invariants at one point of every orbit of `σ`.

This is used for the doubles of families over a half disk, for Section VI.7 of G. E. Bredon,
*Introduction to Compact Transformation Groups* (Academic Press, 1972), pp. 336–337.
-/

@[expose] public section

noncomputable section

open Set Function Topology TopologicalSpace MulAction Matrix Module TauCeti

namespace TopComb.BoundaryCollar

open AlexanderDuality

attribute [local instance] continuousSMul_orthogonalGroup_euclideanSpace

variable {B X : Type} [TopologicalSpace B] [TopologicalSpace X] (c : BoundaryCollar B X)
  {A : Set B} (hA : IsClosed A) {k : ℕ}
  [T2Space B] [SecondCountableTopology B] [CompactSpace B]
  [ChartedSpace (EuclideanSpace ℝ (Fin (k + 2))) B]
  (oB : HomologicalOrientation B (EuclideanSpace ℝ (Fin (k + 2))) (k + 2))
  [ChartedSpace (EuclideanSpace ℝ (Fin k)) A]
  (oA : HomologicalOrientation A (EuclideanSpace ℝ (Fin k)) k)

/-- **The invariant in a flat chart**: let `e : ℝᵏ × ℂ → B` be an open embedding with
`e⁻¹(A) = ℝᵏ × 0` and `e(0, 0) = a`. There is a sign `u` such that for every family of Gram
matrices the invariant at `a` is `u` times the degree of the angle on the circle `z ↦ e(0, z)`. -/
theorem exists_unit_knotDegree_eq {e : C(EuclideanSpace ℝ (Fin k) × ℂ, B)}
    (he : IsOpenEmbedding e) (heA : ∀ p, e p ∈ A ↔ p.2 = 0) {a : A} (ha : (a : B) = e (0, 0)) :
    ∃ u : ℤˣ, ∀ (S : C(X, gramCone)) (h : IsGramFamily (range c.bottom) (c.bottom '' A) S),
      c.knotDegree hA oB oA h a =
        u * ((c.knotAngle hA h).comp (linkingCircle hA e heA 0)).circleDegree := by
  have := isCompact_iff_compactSpace.1 hA.isCompact
  obtain ⟨g, hg, hgm⟩ := exists_meridian_eq oB finrank_euclideanSpace_fin hA oA
    finrank_euclideanSpace_fin rfl he heA 0 ha
  obtain ⟨u, hu⟩ := exists_circlePairing_generator hg
  exact ⟨u, fun S h => (congrArg (circlePairing (c.knotAngle hA h)) hgm).trans
    ((circlePairing_map _ _ _).trans (hu _))⟩

/-- **Invariants at symmetric points**: let `σ` be a homeomorphism of `B` with `σ(A) = A`, and let
`A` be locally flat at `a`. There is a sign `u` such that `γ_{σ(a)}(S) = u γ_a(S)` for every family
`S` of Gram matrices with `S ∘ σ = S` on `B`. -/
theorem exists_unit_knotDegree_symm (σ : B ≃ₜ B) (hσ : ∀ b, σ b ∈ A ↔ b ∈ A) (a : A)
    (ha : IsLocallyFlatAt k A (a : B)) :
    ∃ u : ℤˣ, ∀ (S : C(X, gramCone)) (h : IsGramFamily (range c.bottom) (c.bottom '' A) S),
      (∀ b, S (c.bottom (σ b)) = S (c.bottom b)) →
        c.knotDegree hA oB oA h ⟨σ a, (hσ a).2 a.2⟩ = u * c.knotDegree hA oB oA h a := by
  obtain ⟨e, he, heA, hea⟩ := ha
  let e' : C(EuclideanSpace ℝ (Fin k) × ℂ, B) := ⟨fun p => σ (e p), by fun_prop⟩
  have heA' (p) : e' p ∈ A ↔ p.2 = 0 := (hσ _).trans (heA p)
  obtain ⟨u, hu⟩ := c.exists_unit_knotDegree_eq hA oB oA he heA hea.symm
  obtain ⟨u', hu'⟩ := c.exists_unit_knotDegree_eq hA oB oA (e := e')
    (σ.isOpenEmbedding.comp he) heA' (a := ⟨σ a, (hσ a).2 a.2⟩) (congrArg σ hea).symm
  refine ⟨u' * u⁻¹, fun S h hS => ?_⟩
  have hc : (c.knotAngle hA h).comp (linkingCircle hA e' heA' 0) =
      (c.knotAngle hA h).comp (linkingCircle hA e heA 0) := by
    ext z
    have h₁ := coe_gramAngle h (c.complHomeomorph hA (linkingCircle hA e' heA' 0 z))
    have h₂ := coe_gramAngle h (c.complHomeomorph hA (linkingCircle hA e heA 0 z))
    refine h₁.trans (Eq.trans ?_ h₂.symm)
    exact congrArg (fun q : gramCone => q.1.2 / (q.1.1 : ℂ)) (hS (e (0, z)))
  rw [hu' S h, hu S h, hc, Units.val_mul, mul_assoc, Units.inv_mul_cancel_left]

end TopComb.BoundaryCollar
