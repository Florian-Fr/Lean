module

public import TopComb.Simplicial.DegreeModTwo

/-!
# Section 2.4: the mod-2 degree of simplicial maps

Proposition 2.4.1 of J. Matoušek, *Using the Borsuk–Ulam Theorem* (Universitext, 2003; corrected
2nd printing 2008), the three claims of Tucker's proof of Tucker's lemma (as presented by
Lefschetz). With coordinates `x₀, …, xₙ₋₁` of `ℝⁿ`, the book's hemispheres
`Hₖ^± = {x ∈ Sⁿ⁻¹ : ±x_{k+1} ≥ 0, x_{k+2} = ⋯ = xₙ = 0}` are `TopComb.Hemi.hemi n k (±1)`.

* A triangulation `T` of `Bⁿ` "as described above" (p. 43) is a `TopComb.HemisphereTriangulation n
  V`: a `BallTriangulation` (an abstract complex `T.K` on the vertex set `V`, a homeomorphism `T.h`
  of its polyhedron with `Bⁿ`, the boundary subcomplex `T.boundary` triangulating `Sⁿ⁻¹`, and the
  vertex map `T.ν` realizing `x ↦ -x` on it) with subcomplexes `T.P k`, `T.N k` triangulating
  `Hₖ^+` and `Hₖ^-` (`k < n`). The book's `K` is `T.boundary`.
* An antipodally symmetric finite triangulation `L` of `Sⁿ⁻¹` is a `TopComb.SphereTriangulation n W`
  (an abstract complex `L.K`, a homeomorphism `L.h` of its polyhedron with `Sⁿ⁻¹ ⊆ ℝⁿ`, and the
  simplicial vertex map `L.ν` realizing `x ↦ -x`).
* A simplicial map `f : V(K) → V(L)` of `K` into `L` is a map `f : V → W` with `f(σ) ∈ L` for
  every face `σ` of `T.boundary`; its values off `V(K)` play no role.
* The `(n − 1)`-simplices of `L` are its faces `τ` with `n` vertices, and
  `TopComb.preimageCount T.toBallTriangulation f τ` is the number of `(n − 1)`-simplices `σ` of `K`
  with `f(σ) = τ`. The book's `deg₂(f) = 0` ("even degree") and `deg₂(f) = 1` ("odd degree") are the
  two alternatives of (i): every `(n − 1)`-simplex of `L` has an even, resp. odd, number of
  preimages.
-/

@[expose] public section

noncomputable section

open TopComb

namespace UsingBorsukUlam

/-- **Proposition 2.4.1(i)**, J. Matoušek, *Using the Borsuk–Ulam Theorem*, pp. 43–44. Let `T` be a
triangulation of `Bⁿ` respecting the hemispheres `Hₖ^±`, `K = T.boundary` its part triangulating
`Sⁿ⁻¹`, `L` a finite antipodally symmetric triangulation of `Sⁿ⁻¹`, and `f` a simplicial map of `K`
into `L`. Either each `(n − 1)`-simplex of `L` has an even number of preimages (`deg₂(f) = 0`), or
each has an odd number (`deg₂(f) = 1`). -/
theorem proposition_2_4_1_i {n : ℕ} {V W : Type*} [DecidableEq W]
    (T : HemisphereTriangulation n V) (L : SphereTriangulation n W) (f : V → W)
    (hf : ∀ σ ∈ T.boundary, σ.image f ∈ L.K) :
    (∀ τ ∈ L.K, τ.card = n → Even (preimageCount T.toBallTriangulation f τ)) ∨
      (∀ τ ∈ L.K, τ.card = n → Odd (preimageCount T.toBallTriangulation f τ)) :=
  DegreeModTwo.even_or_odd T.toBallTriangulation L f hf

/-- **Proposition 2.4.1(ii)**, J. Matoušek, *Using the Borsuk–Ulam Theorem*, p. 44. In the setting
of (i), if `f̄` is a simplicial map of `T` into `L` and `f` is its restriction to `V(K)`, then
`deg₂(f) = 0`: each `(n − 1)`-simplex of `L` has an even number of preimages. -/
theorem proposition_2_4_1_ii {n : ℕ} {V W : Type*} [DecidableEq W]
    (T : HemisphereTriangulation n V) (L : SphereTriangulation n W) (f f' : V → W)
    (hf' : ∀ σ ∈ T.K, σ.image f' ∈ L.K) (hres : ∀ v, {v} ∈ T.boundary → f' v = f v) :
    ∀ τ ∈ L.K, τ.card = n → Even (preimageCount T.toBallTriangulation f τ) := by
  intro τ hτ hc
  have heq : preimageCount T.toBallTriangulation f τ =
      preimageCount T.toBallTriangulation f' τ := by
    unfold preimageCount
    congr 1
    ext σ
    simp only [Set.mem_ofPred_eq]
    refine and_congr_right fun hσ => and_congr_right fun _ => ?_
    rw [Finset.image_congr fun v hv => (hres v ((T.boundary.isRelLowerSet_faces hσ).2
      (Finset.singleton_subset_iff.2 hv) (Finset.singleton_nonempty v))).symm]
  rw [heq]
  exact DegreeModTwo.even_of_extends T.toBallTriangulation L f' hf' τ hτ hc

/-- **Proposition 2.4.1(iii)**, J. Matoušek, *Using the Borsuk–Ulam Theorem*, p. 44. In the setting
of (i), if `f` is antipodal, then `deg₂(f) = 1`: each `(n − 1)`-simplex of `L` has an odd number of
preimages. -/
theorem proposition_2_4_1_iii {n : ℕ} {V W : Type*} [DecidableEq W]
    (T : HemisphereTriangulation n V) (L : SphereTriangulation n W) (f : V → W)
    (hf : ∀ σ ∈ T.boundary, σ.image f ∈ L.K)
    (hanti : ∀ v, {v} ∈ T.boundary → f (T.ν v) = L.ν (f v)) :
    ∀ τ ∈ L.K, τ.card = n → Odd (preimageCount T.toBallTriangulation f τ) :=
  DegreeModTwo.odd_of_antipodal T L f hf hanti

/-- **Proposition 2.4.1**, J. Matoušek, *Using the Borsuk–Ulam Theorem*, pp. 43–44: parts (i), (ii)
and (iii) together (`proposition_2_4_1_i`, `proposition_2_4_1_ii`, `proposition_2_4_1_iii`). -/
theorem proposition_2_4_1 {n : ℕ} {V W : Type*} [DecidableEq W]
    (T : HemisphereTriangulation n V) (L : SphereTriangulation n W) (f : V → W)
    (hf : ∀ σ ∈ T.boundary, σ.image f ∈ L.K) :
    ((∀ τ ∈ L.K, τ.card = n → Even (preimageCount T.toBallTriangulation f τ)) ∨
      (∀ τ ∈ L.K, τ.card = n → Odd (preimageCount T.toBallTriangulation f τ))) ∧
    (∀ f' : V → W, (∀ σ ∈ T.K, σ.image f' ∈ L.K) → (∀ v, {v} ∈ T.boundary → f' v = f v) →
      ∀ τ ∈ L.K, τ.card = n → Even (preimageCount T.toBallTriangulation f τ)) ∧
    ((∀ v, {v} ∈ T.boundary → f (T.ν v) = L.ν (f v)) →
      ∀ τ ∈ L.K, τ.card = n → Odd (preimageCount T.toBallTriangulation f τ)) :=
  ⟨proposition_2_4_1_i T L f hf, fun f' hf' hres => proposition_2_4_1_ii T L f f' hf' hres,
    proposition_2_4_1_iii T L f hf⟩

end UsingBorsukUlam
