module

public import TopComb.Index.EquivHopf.SphereJoin

/-!
# Chapter 1, §1.1.4. Joins of spheres

The join coordinate is the squared norm of the second block in the orthogonal
direct sum. Each factor map acts on its own block of the unit sphere.
-/

@[expose] public section

open Module TauCeti TopComb TopComb.Examples TopComb.EquivHopf

namespace KushkuleyBalanov

variable {a b : ℕ} (f : C(Sphere a, Sphere a)) (g : C(Sphere b, Sphere b))

/-- **Remark 1.2** (pp. 19–20). The degree of a join of self-maps of
positive-dimensional spheres is the product of the degrees. -/
theorem remark_1_2 (ha : 0 < a) (hb : 0 < b)
    (o : HomologicalOrientation (Sphere a) (EuclideanSpace ℝ (Fin a)) a)
    (p : HomologicalOrientation (Sphere b) (EuclideanSpace ℝ (Fin b)) b)
    (q : HomologicalOrientation (Sphere (a + b + 1))
      (EuclideanSpace ℝ (Fin (a + b + 1))) (a + b + 1)) :
    q.degree q finrank_euclideanSpace_fin (sphereJoinMap f g) =
      o.degree o finrank_euclideanSpace_fin f * p.degree p finrank_euclideanSpace_fin g :=
  degree_sphereJoinMap f g ha hb o p q

variable {G : Type*} [Group G]

local notation "R" n => G →* (EuclideanSpace ℝ (Fin (n + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (n + 1)))

/-- **Remark 1.2** (pp. 19–20). Joins of equivariant sphere maps are equivariant
for the direct sums of the orthogonal representations. -/
theorem remark_1_2_equivariant (τ : R a) (σ : R b)
    (hτ : ∀ k v, ‖τ k v‖ = ‖v‖) (hσ : ∀ k v, ‖σ k v‖ = ‖v‖) (τ' : R a) (σ' : R b)
    (hτ' : ∀ k v, ‖τ' k v‖ = ‖v‖) (hσ' : ∀ k v, ‖σ' k v‖ = ‖v‖)
    (hf : ∀ k x, f (sphereActionHom τ hτ k x) = sphereActionHom τ' hτ' k (f x))
    (hg : ∀ k y, g (sphereActionHom σ hσ k y) = sphereActionHom σ' hσ' k (g y))
    (k : G) (z : Sphere (a + b + 1)) :
    sphereJoinMap f g
      (sphereActionHom (joinRepresentation τ σ) (norm_joinRepresentation τ σ hτ hσ) k z) =
      sphereActionHom (joinRepresentation τ' σ') (norm_joinRepresentation τ' σ' hτ' hσ') k
        (sphereJoinMap f g z) :=
  sphereJoinMap_equivariant f g τ σ hτ hσ τ' σ' hτ' hσ' hf hg k z

end KushkuleyBalanov
