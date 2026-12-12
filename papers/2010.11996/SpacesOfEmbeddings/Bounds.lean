import TopComb.Embedding.Lower
import TopComb.Embedding.Upper
import TopComb.Index.Crosspolytope

/-!
# Coindex of embedding spaces of spheres and simplex boundaries

The exact bounds in Corollary 1.4 and the sphere case of Corollary 5.3 of arXiv:2010.11996.
Coindex is expressed using existence of equivariant maps from each nonnegative-dimensional
sphere, so the empty-space case is included without truncated subtraction.
-/

noncomputable section

open Topology TopComb TopComb.Examples TopComb.Embedding

namespace SpacesOfEmbeddings

local notation "E" d:max => EuclideanSpace ℝ (Fin d)

/-- The boundary of the `(p+1)`-simplex, as in Corollary 1.4 of arXiv:2010.11996. -/
abbrev boundarySimplex (p : ℕ) : Cx (p+1) := (Cx.full (p+1)).skel p

/-- Corollary 1.4 of arXiv:2010.11996, including `d = p`, when the almost-embedding
space is empty. -/
theorem corollary_1_4 {p d : ℕ} (hpd : p ≤ d) (hbits : DisjointBits p (d-p)) (q : ℕ) :
    CoindexGE (aembFlip (boundarySimplex p) d d) q ↔ q+p+1 ≤ d := by
  constructor
  · intro h
    by_contra hn
    have hq : d-p ≤ q := by omega
    have hu := not_coindexGE_aemb_of_configuration (boundarySimplex p) hbits
      (boundarySphereMap p) (boundarySphereMap_disjoint p)
    have hd : p + (d-p) = d := by omega
    rw [hd] at hu
    exact hu (h.of_le hq)
  · intro hq
    apply coindexGE_aemb_of_emb (boundarySimplex p)
    exact coindexGE_emb_of_dimension (simplexSpaceEmbedding (boundarySimplex p))
      (simplexSpaceEmbedding_isEmbedding (boundarySimplex p)) (by omega)

/-- Corollary 5.3 of arXiv:2010.11996 for the sphere, equivalently Equation (1) in
the introduction. -/
theorem corollary_5_3_sphere {p d : ℕ} (hpd : p ≤ d)
    (hbits : DisjointBits p (d-p)) (q : ℕ) :
    CoindexGE (embFlip (Sphere p) d d) q ↔ q+p+1 ≤ d := by
  constructor
  · intro h
    by_contra hn
    have hq : d-p ≤ q := by omega
    have hne (x : Sphere p) : x ≠ -x := by
      intro he
      apply sphere_vector_ne_zero x
      ext i
      have hi := congrArg (fun z : Sphere p => z.val i) he
      change x.val i = -x.val i at hi
      change x.val i = 0
      linarith
    have hu := not_coindexGE_emb_of_configuration hbits (ContinuousMap.id (Sphere p)) hne
    have hd : p + (d-p) = d := by omega
    rw [hd] at hu
    exact hu (h.of_le hq)
  · intro hq
    exact coindexGE_emb_of_dimension
      (⟨Subtype.val, continuous_subtype_val⟩ : C(Sphere p, E (p+1)))
      IsEmbedding.subtypeVal (by omega)

end SpacesOfEmbeddings
