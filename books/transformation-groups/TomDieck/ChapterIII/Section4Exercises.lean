module

public import TopComb.EquivariantHomotopy.TorusRepInfinite.TameSpheres

/-!
# Section III.4: Exercise (4.45).5

T. tom Dieck, *Transformation Groups*, p. 209, Exercise 5 of (4.45), on degrees of maps between
generalized homotopy representations of a torus. It is used in part (i) of the proof of
Theorem (5.16).
-/

@[expose] public section

noncomputable section

namespace TomDieck

open MulAction TopComb TopComb.HomotopyRep TopComb.HomotopySphere TopComb.ConeCohomology

/-- **Exercise III(4.45).5** (p. 209). Let `T` be a torus and let `f : X → Y` be a `T`-map between
generalized homotopy representations. Assume that `Dim X(H) = Dim Y(H)` for all finite `p`-groups
`H ⊆ T`, for all primes `p`, and that the degree of `f^T` is `±1` if `X^T` is not empty. Then `f`
has degree `±1`. The degrees are taken for arbitrary orientations. -/
theorem exercise_III_4_45_5 {T X Y : Type} [CommGroup T] [TopologicalSpace T]
    [IsTopologicalGroup T] [CompactSpace T] [TopologicalSpace X] [MulAction T X]
    [TopologicalSpace Y] [MulAction T Y] {d d' : Subgroup T → ℕ} {k : ℕ}
    (e : T ≃ₜ* (Fin k → Circle)) (hX : Generalized X d) (hY : Generalized Y d') (f : GMap T X Y)
    (hd : ∀ (p : ℕ) (H : Subgroup T), p.Prime → Finite H → IsPGroup p H → d H = d' H)
    (hf : ∀ (n : ℕ) (_ : d ⊤ = n + 1) (_ : d' ⊤ = n + 1)
      (a : ConeOrientation (fixedPoints (⊤ : Subgroup T) X) (n + 1))
      (b : ConeOrientation (fixedPoints (⊤ : Subgroup T) Y) (n + 1)),
      coneDegree a b (fixedPointsMap f.1 f.2 ⊤) = 1 ∨
        coneDegree a b (fixedPointsMap f.1 f.2 ⊤) = -1)
    {n : ℕ} (hn : d ⊥ = n + 1) (a : ConeOrientation X (n + 1)) (b : ConeOrientation Y (n + 1)) :
    coneDegree a b f.1 = 1 ∨ coneDegree a b f.1 = -1 := by
  have : T2Space T := e.toHomeomorph.symm.t2Space
  have hbot : IsClosed ((⊥ : Subgroup T) : Set T) := by
    rw [Subgroup.coe_bot]
    exact isClosed_singleton
  have hi (Z : Type) [TopologicalSpace Z] [MulAction T Z]
      (h : HasIndex (fixedPoints (⊥ : Subgroup T) Z) (n + 1)) : HasIndex Z (n + 1) := by
    have h1 : fixedPoints (⊥ : Subgroup T) Z = Set.univ := Set.eq_univ_of_forall fun z g => by
      obtain ⟨g, rfl⟩ := g
      exact one_smul T z
    exact ⟨((Homeomorph.Set.univ Z).symm.trans
      (Homeomorph.setCongr h1.symm)).toHomotopyEquiv.trans h.some⟩
  have hn' : d' ⊥ = n + 1 := (hd 2 ⊥ Nat.prime_two inferInstance IsPGroup.of_bot).symm.trans hn
  refine Int.isUnit_iff.mp ((TorusRep.isTameSphere_of_generalized hX).isUnit_degree e
    (TorusRep.isTameSphere_of_generalized hY) f hd (fun m hmX hmY a b => ?_)
    (hi X (hn ▸ hX.spheres ⊥ hbot)) (hi Y (hn' ▸ hY.spheres ⊥ hbot)) a b)
  exact Int.isUnit_iff.mpr (hf m ((hX.spheres ⊤ isClosed_univ).unique hmX)
    ((hY.spheres ⊤ isClosed_univ).unique hmY) a b)

end TomDieck
