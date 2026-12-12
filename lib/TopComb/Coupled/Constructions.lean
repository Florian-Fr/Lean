module

public import TopComb.Coupled.Basic
public import TopComb.Embedding.Bilinear
public import TopComb.Embedding.MomentCurve

@[expose] public section

/-!
# Coupled embeddings from nonsingular bilinear maps

Lemma 2.3 and Corollary 2.4 of arXiv:2107.09816: a bilinear map is coupled injective
exactly when it is nonsingular, and composition with embeddings of the two factors gives
coupled embeddings. Real and complex polynomial multiplication give the numerical bounds.
Composition with almost-embeddings of two complexes gives coupled almost-embeddings.

With the moment-curve embedding of a complex of dimension at most `p` in `ℝ^(2p+1)`, polynomial
multiplication gives the universal upper bound `2p+2q+1` of Theorem 1.9, and the inclusion of a
sphere gives the upper bound of Corollary 2.4 for a space paired with a sphere.
-/

noncomputable section

namespace TopComb.Coupled

open TopComb.Embedding Examples

local notation "E" d:max => EuclideanSpace ℝ (Fin d)

/-- Bilinearity factors a rectangular difference into the two input differences.
The identity in the proof of Lemma 2.3 of arXiv:2107.09816. -/
theorem rectangularDifference_bilinear {a b d : ℕ} (B : E a →ₗ[ℝ] E b →ₗ[ℝ] E d)
    (x₁ x₂ : E a) (y₁ y₂ : E b) :
    rectangularDifference (fun z => B z.1 z.2) x₁ x₂ y₁ y₂ = B (x₁-x₂) (y₁-y₂) := by
  simp only [rectangularDifference, map_sub, LinearMap.sub_apply]
  abel

/-- Lemma 2.3 of arXiv:2107.09816, in the rectangular-difference formulation. -/
theorem isCoupledEmbedding_bilinear_iff {a b d : ℕ}
    (B : E a →ₗ[ℝ] E b →ₗ[ℝ] E d) :
    IsCoupledEmbedding (fun z => B z.1 z.2) ↔ Nonsingular B := by
  constructor
  · intro h x y hzero
    by_cases hx : x = 0
    · exact Or.inl hx
    by_cases hy : y = 0
    · exact Or.inr hy
    exact False.elim (h x 0 y 0 hx hy (by
      simpa only [rectangularDifference_bilinear, sub_zero] using hzero))
  · intro h x₁ x₂ y₁ y₂ hx hy hzero
    rw [rectangularDifference_bilinear] at hzero
    rcases h _ _ hzero with hx' | hy'
    · exact hx (sub_eq_zero.mp hx')
    · exact hy (sub_eq_zero.mp hy')

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Composition with maps of the two factors gives a continuous bilinear construction.
The map used in Corollary 2.4 of arXiv:2107.09816. -/
def bilinearComposition {a b d : ℕ} (B : E a →ₗ[ℝ] E b →ₗ[ℝ] E d)
    (f : C(X, E a)) (g : C(Y, E b)) : C(X × Y, E d) :=
  ⟨fun z => B (f z.1) (g z.2), (continuous_bilinear B).comp
    ((f.continuous.comp continuous_fst).prodMk (g.continuous.comp continuous_snd))⟩

/-- A nonsingular bilinear map composed with continuous injections is a coupled embedding.
Corollary 2.4 of arXiv:2107.09816. -/
theorem coupledEmbeddable_of_nonsingular {a b d : ℕ}
    (B : E a →ₗ[ℝ] E b →ₗ[ℝ] E d) (hB : Nonsingular B)
    (f : C(X, E a)) (hf : Function.Injective f)
    (g : C(Y, E b)) (hg : Function.Injective g) : CoupledEmbeddable X Y d :=
  ⟨bilinearComposition B f g, ((isCoupledEmbedding_bilinear_iff B).2 hB).comp hf hg⟩

/-- Polynomial multiplication gives the numerical bound of Corollary 2.4 of
arXiv:2107.09816 from embeddings of the factors. -/
theorem coupledEmbeddable_polynomial {p q : ℕ}
    (f : C(X, E (p+1))) (hf : Function.Injective f)
    (g : C(Y, E (q+1))) (hg : Function.Injective g) :
    CoupledEmbeddable X Y (p+q+1) :=
  coupledEmbeddable_of_nonsingular (polynomialBilinear p q)
    (polynomialBilinear_nonsingular p q) f hf g hg

/-- Complex polynomial multiplication improves the bound when both input dimensions are even.
Lemma 2.2 and Corollary 2.4 of arXiv:2107.09816. -/
theorem coupledEmbeddable_complexPolynomial {p q : ℕ} (hp : Odd p) (hq : Odd q)
    (f : C(X, E (p+1))) (hf : Function.Injective f)
    (g : C(Y, E (q+1))) (hg : Function.Injective g) : CoupledEmbeddable X Y (p+q) := by
  obtain ⟨B, hB⟩ := exists_nonsingular_complex hp hq
  exact coupledEmbeddable_of_nonsingular B hB f hf g hg

/-- The rectangular difference of a bilinear composition factors through the differences of
the two factor maps. -/
theorem rectangularDifference_bilinearComposition {a b d : ℕ}
    (B : E a →ₗ[ℝ] E b →ₗ[ℝ] E d) (f : C(X, E a)) (g : C(Y, E b)) (x₁ x₂ : X) (y₁ y₂ : Y) :
    rectangularDifference (bilinearComposition B f g) x₁ x₂ y₁ y₂ =
      B (f x₁ - f x₂) (g y₁ - g y₂) :=
  rectangularDifference_bilinear B (f x₁) (f x₂) (g y₁) (g y₂)

/-- A nonsingular bilinear map composed with almost-embeddings of two complexes is a coupled
almost-embedding. The upper bounds of Corollary 4.9 of arXiv:2107.09816. -/
theorem coupledAlmostEmbeddable_of_nonsingular {N M a b d : ℕ} {K : Cx N} {L : Cx M}
    (B : E a →ₗ[ℝ] E b →ₗ[ℝ] E d) (hB : Nonsingular B)
    (f : C(K.space, E a)) (hf : f ∈ AEmb K a) (g : C(L.space, E b)) (hg : g ∈ AEmb L b) :
    CoupledAlmostEmbeddable K L d := by
  refine ⟨bilinearComposition B f g, fun x₁ x₂ y₁ y₂ hx hy h => ?_⟩
  rw [rectangularDifference_bilinearComposition] at h
  rcases hB _ _ h with h | h
  · exact hf x₁ x₂ hx (sub_eq_zero.mp h)
  · exact hg y₁ y₂ hy (sub_eq_zero.mp h)

/-- Any two finite complexes with dimensions at most `p` and `q` coupled embed in
`ℝ^(2p+2q+1)`. This is the universal upper bound in Theorem 1.9 of arXiv:2107.09816. -/
theorem coupledEmbeddable_of_face_card_le {N M p q : ℕ} (K : Cx N) (L : Cx M)
    (hK : ∀ s ∈ K.faces, s.card ≤ p+1) (hL : ∀ s ∈ L.faces, s.card ≤ q+1) :
    CoupledEmbeddable K.space L.space (2*p+2*q+1) :=
  coupledEmbeddable_polynomial (momentCurveMap K (2*p+1)) (momentCurveMap_injective K hK)
    (momentCurveMap L (2*q+1)) (momentCurveMap_injective L hL)

/-- The corresponding universal coupled almost-embedding bound.
The upper bound in Theorem 1.9 of arXiv:2107.09816. -/
theorem coupledAlmostEmbeddable_of_face_card_le {N M p q : ℕ} (K : Cx N) (L : Cx M)
    (hK : ∀ s ∈ K.faces, s.card ≤ p+1) (hL : ∀ s ∈ L.faces, s.card ≤ q+1) :
    CoupledAlmostEmbeddable K L (2*p+2*q+1) :=
  (coupledEmbeddable_of_face_card_le K L hK hL).coupledAlmostEmbeddable

/-- Pairing an embedded space with a sphere gives the polynomial upper bound of
Corollary 2.4 of arXiv:2107.09816. -/
theorem coupledEmbeddable_with_sphere {p q : ℕ}
    (f : C(X, E (p+1))) (hf : Function.Injective f) :
    CoupledEmbeddable X (Sphere q) (p+q+1) :=
  coupledEmbeddable_polynomial f hf
    (⟨Subtype.val, continuous_subtype_val⟩ : C(Sphere q, E (q+1))) Subtype.val_injective

end TopComb.Coupled
