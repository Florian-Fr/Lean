module

public import TopComb.Smooth.WhitneyLine
public import TopComb.TransformationGroups.SphereHomogeneous

/-!
# Functional structures on certain orbit spaces: Section VI.5

Statements of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press,
1972), Theorem VI.5.1 (p. 321), Lemma VI.5.2 (p. 323), Corollaries VI.5.3 and VI.5.4 (p. 324) and
Theorem VI.5.5 (p. 325), and Exercises VI.1 and VI.2 (p. 366).

Encodings. `ℝᵐ = EuclideanSpace ℝ (Fin m)`, `ℝ^{m+1} = ℝ × ℝᵐ` with coordinates `(x, y)`, and
`ℝⁿ⁺ᵐ = ℝⁿ × ℝᵐ`. A function `f` on `ℝ₊ × ℝᵐ` is a function on `ℝ × ℝᵐ` whose values for `x < 0`
play no role. It is `C^∞` on `ℝ₊ × ℝᵐ` (`TopComb.Whitney.SmoothHalf f`) in the sense of the book:
it extends locally to smooth functions on `ℝ × ℝᵐ` (every point `p` with `p.1 ≥ 0` has a
neighbourhood `V` and a function smooth on `V` that agrees with `f` on `V ∩ (ℝ₊ × ℝᵐ)`); by
Theorem VI.5.1 this is equivalent to `ContDiffOn` on the closed half-space
(`TopComb.Whitney.smoothHalf_iff_contDiffOn`). The partial derivatives `∂ⁱφ/∂xⁱ (0, y)` are
`iteratedDeriv i (fun x => φ (x, y)) 0`.

`O(n)` is `Matrix.orthogonalGroup (Fin n) ℝ` acting on `ℝⁿ` by matrices, `G` is a subgroup
(closed, as in the book), and `G` acts on `ℝⁿ⁺ᵐ = ℝⁿ × ℝᵐ` through the first factor (the scoped
instance `TopComb.Whitney.firstFactorMulAction`). The orbit space is `orbitRel.Quotient` with the
quotient topology and `π` is the projection. A functional structure
(`TopComb.Whitney.FunctionalStructure`) assigns to every open set a subalgebra of the continuous
real functions on it, stable under restriction and local; `ℝⁿ × ℝᵐ` carries the smooth functions
(`TopComb.Whitney.smoothStructure`), `ℝ₊ × ℝᵐ` the functions smooth in the sense above
(`TopComb.Whitney.halfSpaceStructure`), and the orbit space the induced structure (`f` is smooth
iff `f ∘ π` is, `TopComb.Whitney.FunctionalStructure.coinduced`). A diffeomorphism of functional
structures is a homeomorphism `φ` such that `φ` and `φ⁻¹` pull smooth functions back to smooth
functions (`TopComb.Whitney.FunctionalStructure.IsIso`). A diffeomorphism of `ℝ₊ × ℝᵐ` is a
`TopComb.Whitney.HalfDiffeo`: functions preserving `ℝ₊ × ℝᵐ`, inverse to each other there, both
smooth on `ℝ₊ × ℝᵐ`; it fixes the boundary when `f(0, y) = (0, y)`.

* Theorem VI.5.1: `theorem_VI_5_1`.
* Lemma VI.5.2: `lemma_VI_5_2`.
* Corollary VI.5.3: `corollary_VI_5_3`.
* Corollary VI.5.4: `corollary_VI_5_4`.
* Theorem VI.5.5: `theorem_VI_5_5`.
* Exercise VI.1: `exercise_VI_1`.
* Exercise VI.2: `exercise_VI_2`.

In Exercises VI.1 and VI.2, `ℤ₂` is `ℤˣ` acting on `ℝ` by multiplication, `ℝ/ℤ₂` is
`TopComb.Whitney.LineQuot`, `ℝ₊` is the half-space of `ℝ × Unit` (`ℝ₊ × ℝ⁰`), the homeomorphism
`[x] ↦ |x|^r` is `TopComb.Whitney.powHomeomorph r`, and the structure on `ℝ/ℤ₂` making it a
diffeomorphism is `TopComb.Whitney.powStructure r`. The homeomorphism of `ℝ/ℤ₂` induced by an
equivariant (odd) homeomorphism `F` of `ℝ` is `TopComb.Whitney.quotHomeomorph F`.
-/

@[expose] public section

noncomputable section

open MulAction Matrix TopComb TopComb.Whitney
open scoped ContDiff Manifold TopComb.Whitney

namespace CompactTransformationGroups

/-- **Theorem VI.5.1** (Whitney, p. 321). Let `f` be a function on `ℝ₊ × ℝᵐ` and
`h(x, y) = f(x², y)` on `ℝ^{m+1}`. If `h` is `C^∞`, then `f` is `C^∞` on `ℝ₊ × ℝᵐ`. -/
theorem theorem_VI_5_1 {m : ℕ} (f : ℝ × EuclideanSpace ℝ (Fin m) → ℝ)
    (hf : ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin m) => f (q.1 ^ 2, q.2)) :
    SmoothHalf f :=
  smoothHalf_of_contDiff_sq hf

/-- **Lemma VI.5.2** (p. 323). Given `C^∞` functions `g₀, g₁, g₂, …` on `ℝᵐ`, there is a `C^∞`
function `φ : ℝ^{m+1} → ℝ` (coordinates `x, y₁, …, yₘ`) with `∂ⁱφ/∂xⁱ (0, y) = gᵢ(y)` for all
`i` and all `y ∈ ℝᵐ`. -/
theorem lemma_VI_5_2 {m : ℕ} (g : ℕ → EuclideanSpace ℝ (Fin m) → ℝ)
    (hg : ∀ i, ContDiff ℝ ∞ (g i)) :
    ∃ φ : ℝ × EuclideanSpace ℝ (Fin m) → ℝ, ContDiff ℝ ∞ φ ∧
      ∀ i y, iteratedDeriv i (fun x => φ (x, y)) 0 = g i y :=
  exists_contDiff_iteratedDeriv_eq g hg

/-- **Corollary VI.5.3** (p. 324). For `n ≥ 1` and `θ(x, y) = (‖x‖², y)` from `ℝⁿ⁺ᵐ` to
`ℝ₊ × ℝᵐ`, a function `f` is `C^∞` on `ℝ₊ × ℝᵐ` iff `f ∘ θ` is `C^∞` on `ℝⁿ⁺ᵐ`. -/
theorem corollary_VI_5_3 {n m : ℕ} (hn : 0 < n) (f : ℝ × EuclideanSpace ℝ (Fin m) → ℝ) :
    SmoothHalf f ↔ ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) =>
      f (‖q.1‖ ^ 2, q.2) := by
  have : NeZero n := ⟨hn.ne'⟩
  exact smoothHalf_iff_contDiff_comp (V := EuclideanSpace ℝ (Fin n))

/-- **Corollary VI.5.4** (p. 324). Let `G ⊆ O(n)` be a closed subgroup, transitive on the unit
sphere `Sⁿ⁻¹` (`n ≥ 1`), acting on `ℝⁿ⁺ᵐ = ℝⁿ × ℝᵐ` through the first factor. The map
`φ : ℝⁿ⁺ᵐ/G → ℝ₊ × ℝᵐ` with `φ ∘ π = θ`, `θ(x, y) = (‖x‖², y)`, is a diffeomorphism of
functionally structured spaces, the orbit space carrying the structure induced by the orbit map
`π`. -/
theorem corollary_VI_5_4 {n m : ℕ} (hn : 0 < n) (G : Subgroup (orthogonalGroup (Fin n) ℝ))
    (_hG : IsClosed (G : Set (orthogonalGroup (Fin n) ℝ)))
    (htrans : ∀ x y : EuclideanSpace ℝ (Fin n), ‖x‖ = 1 → ‖y‖ = 1 → ∃ g : G, g • x = y) :
    ∃ φ : orbitRel.Quotient G (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) ≃ₜ
        halfSpace (EuclideanSpace ℝ (Fin m)),
      (∀ q, (φ (Quotient.mk _ q) : ℝ × EuclideanSpace ℝ (Fin m)) = (‖q.1‖ ^ 2, q.2)) ∧
      ((smoothStructure _).coinduced (orbitProj G _ _)).IsIso (halfSpaceStructure _) φ := by
  have : NeZero n := ⟨hn.ne'⟩
  have hnorm : ∀ (g : G) (x : EuclideanSpace ℝ (Fin n)), ‖g • x‖ = ‖x‖ :=
    fun g x => norm_orthogonalGroup_smul (g : orthogonalGroup (Fin n) ℝ) x
  exact ⟨orbitHomeomorph hnorm htrans, fun q => orbitHomeomorph_mk hnorm htrans q,
    isIso_orbitHomeomorph hnorm htrans⟩

/-- **Theorem VI.5.5** (p. 325). Let `f = (f₀, f₁)` be a diffeomorphism of `ℝ₊ × ℝᵐ` fixing the
boundary, `f(0, y) = (0, y)`, and define `ψ : ℝⁿ⁺ᵐ → ℝⁿ⁺ᵐ` by
`ψ(x, y) = (f₀(‖x‖², y)^{1/2} x / ‖x‖, f₁(‖x‖², y))`. Then `ψ` is a diffeomorphism, equivariant
for every subgroup `G ⊆ O(n)`, covering `f`: `θ ψ = f θ`. -/
theorem theorem_VI_5_5 {n m : ℕ} (f : HalfDiffeo (EuclideanSpace ℝ (Fin m)))
    (hf : ∀ y, f.toFun (0, y) = (0, y)) :
    ∃ ψ : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) ≃ₘ^∞⟮
        𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)),
        𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))⟯
        (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)),
      (∀ q, ψ q = (√(f.toFun (‖q.1‖ ^ 2, q.2)).1 • ‖q.1‖⁻¹ • q.1,
        (f.toFun (‖q.1‖ ^ 2, q.2)).2)) ∧
      (∀ (G : Subgroup (orthogonalGroup (Fin n) ℝ)) (g : G) q, ψ (g • q) = g • ψ q) ∧
      ∀ q, ((‖(ψ q).1‖ ^ 2, (ψ q).2) : ℝ × EuclideanSpace ℝ (Fin m)) =
        f.toFun (‖q.1‖ ^ 2, q.2) := by
  refine ⟨liftDiffeomorph f hf, fun q => rfl, fun G g q => ?_,
    normSqMap_liftMap f.mapsTo_toFun hf⟩
  exact liftMap_smul (fun g x => norm_orthogonalGroup_smul (g : orthogonalGroup (Fin n) ℝ) x)
    f.toFun g q

/-- **Exercise VI.1** (p. 366). Let `ℤ₂` act on `ℝ` by `x ↦ -x`, let `r > 0`, and give `ℝ/ℤ₂`
the structure for which the homeomorphism `ℝ/ℤ₂ → ℝ₊` induced by `x ↦ |x|^r` is a diffeomorphism.
This structure is natural (each equivariant diffeomorphism of `ℝ` induces a diffeomorphism of
`ℝ/ℤ₂`) iff `r = 2/n` for some integer `n`. -/
theorem exercise_VI_1 (r : ℝ) (hr : 0 < r) :
    (∀ (F : ℝ ≃ₘ^∞⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ ℝ) (hF : ∀ x, F (-x) = -F x),
      (powStructure r hr).IsIso (powStructure r hr) (quotHomeomorph F.toHomeomorph hF)) ↔
      ∃ n : ℤ, r = 2 / n :=
  isNatural_iff_int r hr

/-- **Exercise VI.2** (p. 366). In Exercise VI.1, the structure is liftable (each
diffeomorphism of `ℝ/ℤ₂` is induced by an equivariant diffeomorphism of `ℝ`) iff `r = 2m` for
some integer `m`. -/
theorem exercise_VI_2 (r : ℝ) (hr : 0 < r) :
    (∀ e : LineQuot ≃ₜ LineQuot, (powStructure r hr).IsIso (powStructure r hr) e →
      ∃ (F : ℝ ≃ₘ^∞⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ ℝ) (hF : ∀ x, F (-x) = -F x),
        ∀ q, quotHomeomorph F.toHomeomorph hF q = e q) ↔
      ∃ m : ℤ, r = 2 * m :=
  isLiftable_iff_int r hr

end CompactTransformationGroups
