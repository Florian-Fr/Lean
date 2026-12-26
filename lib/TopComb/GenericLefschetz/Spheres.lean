module

public import TopComb.GenericLefschetz.OpenSets
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# The generic Lefschetz theorem, the Hall–Laman relations and biased Poincaré duality for spheres

Let `L` be a triangulation of the sphere `S^d` on the finite set `ι`, and `R[L]` its face ring over
the real numbers. A matrix `Θ` with `d + 1` rows gives an Artinian reduction `A = R[L] / (Θ)`. The
top degree of `A` is `d + 1`.

* `TopComb.GenericLefschetz.genericLefschetz_of_homeomorph_sphere`: **Theorem I** of K. Adiprasito,
  *Combinatorial Lefschetz theorems beyond positivity*, arXiv:1812.10454: for all `Θ` in an open
  dense set and all `ℓ` in an open dense set of elements of degree one, the maps
  `A_k → A_{d + 1 - k}`, `a ↦ a ℓ ^ (d + 1 - 2 k)`, are isomorphisms for `2 k ≤ d + 1`, and the form
  `Q (a, b) = deg (a b ℓ ^ (d + 1 - 2 k))` on `A_k` is nondegenerate on every squarefree monomial
  ideal and on its annihilator (*Hall–Laman relations*).
* `TopComb.GenericLefschetz.biasedPoincareDuality_of_homeomorph_sphere`: **Theorem II** of the same
  paper: for all `Θ` in an open dense set, and `2 k ≤ d + 1`, the pairing
  `(a, b) ↦ deg (a b)` of `I_k` with `I_{d + 1 - k}` is nondegenerate in the first factor, for every
  squarefree monomial ideal `I`.
* `TopComb.GenericLefschetz.genericLefschetz_of_isGorensteinStar`,
  `TopComb.GenericLefschetz.biasedPoincareDuality_of_isGorensteinStar`: the same for homology
  spheres over the field with two elements.
* `TopComb.GenericLefschetz.genericLefschetz_of_isCombinatorialSphere`,
  `TopComb.GenericLefschetz.biasedPoincareDuality_of_isCombinatorialSphere`: the case of
  combinatorial (PL) spheres, as in the introduction of the paper.

The proof is by anisotropy in characteristic two (S. Papadakis and V. Petrotou, arXiv:2012.09815)
and specialization to characteristic zero (K. Karu and E. Xiao, arXiv:2204.07758). Biased pairings
are also studied by K. Adiprasito, S. Papadakis and V. Petrotou, *Anisotropy, biased pairings, and
the Lefschetz property for pseudomanifolds and cycles*, arXiv:2101.07245.
-/

@[expose] public section

open PreAbstractSimplicialComplex PaperLib.PreAbstractSimplicialComplex TopComb.FaceRing
  TopComb.GTheorem Module

namespace TopComb.GenericLefschetz

/-! ### The relations in terms of bilinear forms -/

section Forms

variable {ι K : Type*} [Fintype ι] [Field K] {n : ℕ} {L : PreAbstractSimplicialComplex ι}
  {Θ : Matrix (Fin n) ι K} {ℓ : ParamQuotient L Θ}

namespace HasHallLamanRelations

variable (h : HasHallLamanRelations L Θ ℓ)
include h

/-- The Hodge–Riemann form is nondegenerate on squarefree monomial ideals. -/
theorem nondegenerate_ideal {k : ℕ} (hk : 2 * k ≤ n) (deg : gradedPiece L Θ n ≃ₗ[K] K)
    (S : Set (Finset ι)) : ((hodgeRiemannForm deg.toLinearMap h.isLefschetzAlgebra.mem hk).restrict
      (idealPiece (gradedPiece L Θ) (squarefreeIdeal L Θ S) k)).Nondegenerate := by
  rw [nondegenerate_restrict_iff deg.injective, map_idealPiece]
  exact h.isNondegenerateOn_ideal S k hk

/-- The Hodge–Riemann form is nondegenerate on the annihilators of squarefree monomial ideals. -/
theorem nondegenerate_annihilator {k : ℕ} (hk : 2 * k ≤ n) (deg : gradedPiece L Θ n ≃ₗ[K] K)
    (S : Set (Finset ι)) : ((hodgeRiemannForm deg.toLinearMap h.isLefschetzAlgebra.mem hk).restrict
      (idealPiece (gradedPiece L Θ) (squarefreeIdeal L Θ S).annihilator k)).Nondegenerate := by
  rw [nondegenerate_restrict_iff deg.injective, map_idealPiece]
  exact h.isNondegenerateOn_annihilator S k hk

/-- **Poincaré duality**: the pairing of `A k` with `A (n - k)` is nondegenerate. -/
theorem nondegenerate_poincarePairing {k : ℕ} (hk : k ≤ n) (deg : gradedPiece L Θ n ≃ₗ[K] K) :
    (poincarePairing deg.toLinearMap hk).Nondegenerate := by
  have h0 : ∀ a b, poincarePairing deg.toLinearMap hk a b = 0 → (a * b : ParamQuotient L Θ) = 0 :=
    fun a b h1 => congrArg Subtype.val (deg.map_eq_zero_iff.mp h1)
  constructor
  · intro x hx
    by_contra hne
    obtain ⟨y, hy, h1⟩ := h.isLefschetzAlgebra.exists_mul_ne_zero hk x.2
      fun h => hne (Subtype.ext h)
    exact h1 (h0 x ⟨y, hy⟩ (hx ⟨y, hy⟩))
  · intro y hy
    by_contra hne
    obtain ⟨x, hx, h1⟩ := h.isLefschetzAlgebra.exists_mul_ne_zero (Nat.sub_le n k) y.2
      fun h => hne (Subtype.ext h)
    rw [Nat.sub_sub_self hk] at hx
    exact h1 (by rw [mul_comm]; exact h0 ⟨x, hx⟩ y (hy ⟨x, hx⟩))

/-- **Biased Poincaré duality**: the pairing of `I ∩ A k` with `I ∩ A (n - k)` is nondegenerate in
the first factor, for every squarefree monomial ideal `I` and `2 k ≤ n`. -/
theorem separatingLeft_ideal {k : ℕ} (hk : 2 * k ≤ n) (hk' : k ≤ n)
    (deg : gradedPiece L Θ n ≃ₗ[K] K) (S : Set (Finset ι)) :
    ((poincarePairing deg.toLinearMap hk').domRestrict₁₂
      (idealPiece (gradedPiece L Θ) (squarefreeIdeal L Θ S) k)
      (idealPiece (gradedPiece L Θ) (squarefreeIdeal L Θ S) (n - k))).SeparatingLeft := by
  intro x hx
  by_contra hne
  obtain ⟨y, hyI, hy, h1⟩ := (h.isNondegenerateOn_ideal S k hk).exists_mul_ne_zero_of_ideal hk
    h.isLefschetzAlgebra.mem x.2 x.1.2 fun h => hne (Subtype.ext (Subtype.ext h))
  exact h1 (congrArg Subtype.val (deg.map_eq_zero_iff.mp (hx ⟨⟨y, hy⟩, hyI⟩)))

end HasHallLamanRelations

end Forms

/-! ### Open dense sets of reductions -/

section Real

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {L : PreAbstractSimplicialComplex ι} {d : ℕ}

/-- **The Hall–Laman relations over topological fields of characteristic zero.** Let `L` be a
complex of dimension `d` that is Gorenstein* over the field with two elements, and `𝕜` a topological
field of characteristic zero without isolated points, for instance the real, complex or `p`-adic
numbers. The strong Lefschetz property and the Hall–Laman relations hold for all linear forms `Θ` in
an open dense set and all linear forms `ℓ` in an open dense set that depends on `Θ`. -/
theorem exists_isOpen_dense_hasHallLamanRelations (hL : IsGorensteinStar (ZMod 2) L d)
    (𝕜 : Type*) [Field 𝕜] [CharZero 𝕜] [TopologicalSpace 𝕜] [IsTopologicalRing 𝕜] [T1Space 𝕜]
    [PerfectSpace 𝕜] : ∃ 𝓤 : Set (Matrix (Fin (d + 1)) ι 𝕜), IsOpen 𝓤 ∧ Dense 𝓤 ∧ ∀ Θ ∈ 𝓤,
      ∃ 𝓛 : Set (ι → 𝕜), IsOpen 𝓛 ∧ Dense 𝓛 ∧ ∀ c ∈ 𝓛,
        HasHallLamanRelations L Θ (linearClass L Θ c) := by
  obtain ⟨δ, hδ, h⟩ := exists_polynomial_rat hL
  have h1 : MvPolynomial.map (algebraMap ℚ 𝕜) δ ≠ 0 := fun h0 => hδ
    (MvPolynomial.map_injective _ (algebraMap ℚ 𝕜).injective (h0.trans (map_zero _).symm))
  obtain ⟨𝓤, hU, hU', h2⟩ := exists_isOpen_dense_of_polynomial h1
  refine ⟨𝓤, hU, hU', fun Θ hΘ => ?_⟩
  obtain ⟨𝓛, h3, h4, h5⟩ := h2 Θ hΘ
  exact ⟨𝓛, h3, h4, fun c hc => h 𝕜 Θ c (by
    rw [MvPolynomial.aeval_def, ← MvPolynomial.eval_map]
    exact h5 c hc)⟩

/-- **The generic Lefschetz theorem and the Hall–Laman relations for homology spheres** (compare
Theorem I of K. Adiprasito, *Combinatorial Lefschetz theorems beyond positivity*, arXiv:1812.10454).
Let `L` be a complex of dimension `d` on a finite set that is Gorenstein* over the field with two
elements: the link of every face, including the empty face, has the homology of a sphere of its
dimension modulo two. See `TopComb.GenericLefschetz.genericLefschetz_of_homeomorph_sphere` for the
notation. -/
theorem genericLefschetz_of_isGorensteinStar (hL : IsGorensteinStar (ZMod 2) L d) :
    ∃ 𝓤 : Set (Matrix (Fin (d + 1)) ι ℝ), IsOpen 𝓤 ∧ Dense 𝓤 ∧ ∀ Θ ∈ 𝓤,
      (∀ σ ∈ L, SpansFace Θ σ) ∧ finrank ℝ (gradedPiece L Θ (d + 1)) = 1 ∧
      ∀ [TopologicalSpace (gradedPiece L Θ 1)] [IsTopologicalAddGroup (gradedPiece L Θ 1)]
        [ContinuousSMul ℝ (gradedPiece L Θ 1)] [T2Space (gradedPiece L Θ 1)],
      ∃ 𝓛 : Set (gradedPiece L Θ 1), IsOpen 𝓛 ∧ Dense 𝓛 ∧
        ∀ ℓ ∈ 𝓛, ∀ (k : ℕ) (hk : 2 * k ≤ d + 1),
          Function.Bijective (lefschetzMap ℓ.2 hk) ∧
          ∀ (deg : gradedPiece L Θ (d + 1) ≃ₗ[ℝ] ℝ) (S : Set (Finset ι)),
            ((hodgeRiemannForm deg.toLinearMap ℓ.2 hk).restrict
              (idealPiece _ (squarefreeIdeal L Θ S) k)).Nondegenerate ∧
            ((hodgeRiemannForm deg.toLinearMap ℓ.2 hk).restrict
              (idealPiece _ (squarefreeIdeal L Θ S).annihilator k)).Nondegenerate := by
  obtain ⟨𝓤, hU, hU', h⟩ := exists_isOpen_dense_hasHallLamanRelations hL ℝ
  refine ⟨𝓤, hU, hU', fun Θ hΘ => ?_⟩
  obtain ⟨𝓛, h1, h2, h3⟩ := h Θ hΘ
  obtain ⟨c₀, hc₀⟩ := h2.nonempty
  refine ⟨(h3 c₀ hc₀).spansFace, (h3 c₀ hc₀).isLefschetzAlgebra.finrank_top, ?_⟩
  intro _ _ _ _
  -- The projection of the coefficient vectors to the part of degree one.
  let f : (ι → ℝ) →ₗ[ℝ] gradedPiece L Θ 1 :=
    { toFun := fun c => ⟨linearClass L Θ c, linearClass_mem c⟩
      map_add' := fun c c' => Subtype.ext (by
        simp only [linearClass, Pi.add_apply, add_mul, Finset.sum_add_distrib, map_add,
          Submodule.coe_add])
      map_smul' := fun a c => Subtype.ext (by
        change ringReduction L Θ _ = a • ringReduction L Θ _
        rw [← map_smul, Finset.smul_sum]
        refine congrArg _ (Finset.sum_congr rfl fun v _ => ?_)
        rw [Pi.smul_apply, smul_eq_mul, MvPolynomial.C_mul, mul_assoc,
          MvPolynomial.smul_eq_C_mul]) }
  have hf : Function.Surjective f := fun ⟨x, hx⟩ => by
    obtain ⟨c, hc⟩ := exists_linearClass_eq hx
    exact ⟨c, Subtype.ext hc⟩
  refine ⟨f '' 𝓛, f.isOpenMap_of_finiteDimensional hf _ h1,
    hf.denseRange.dense_image f.continuous_of_finiteDimensional h2, ?_⟩
  rintro _ ⟨c, hc, rfl⟩ k hk
  have h4 := h3 c hc
  exact ⟨h4.isLefschetzAlgebra.bijective_lefschetzMap hk, fun deg S =>
    ⟨h4.nondegenerate_ideal hk deg S, h4.nondegenerate_annihilator hk deg S⟩⟩

/-- **Biased Poincaré duality for homology spheres** (compare Theorem II of K. Adiprasito,
*Combinatorial Lefschetz theorems beyond positivity*, arXiv:1812.10454). Let `L` be a complex of
dimension `d` on a finite set that is Gorenstein* over the field with two elements. See
`TopComb.GenericLefschetz.biasedPoincareDuality_of_homeomorph_sphere` for the notation. -/
theorem biasedPoincareDuality_of_isGorensteinStar (hL : IsGorensteinStar (ZMod 2) L d) :
    ∃ 𝓤 : Set (Matrix (Fin (d + 1)) ι ℝ), IsOpen 𝓤 ∧ Dense 𝓤 ∧ ∀ Θ ∈ 𝓤,
      (∀ σ ∈ L, SpansFace Θ σ) ∧ finrank ℝ (gradedPiece L Θ (d + 1)) = 1 ∧
      ∀ (deg : gradedPiece L Θ (d + 1) ≃ₗ[ℝ] ℝ) (k : ℕ) (hk : k ≤ d + 1),
        (poincarePairing deg.toLinearMap hk).Nondegenerate ∧
        (2 * k ≤ d + 1 → ∀ S : Set (Finset ι),
          ((poincarePairing deg.toLinearMap hk).domRestrict₁₂
            (idealPiece _ (squarefreeIdeal L Θ S) k)
            (idealPiece _ (squarefreeIdeal L Θ S) (d + 1 - k))).SeparatingLeft) := by
  obtain ⟨𝓤, hU, hU', h⟩ := exists_isOpen_dense_hasHallLamanRelations hL ℝ
  refine ⟨𝓤, hU, hU', fun Θ hΘ => ?_⟩
  obtain ⟨𝓛, -, h2, h3⟩ := h Θ hΘ
  obtain ⟨c, hc⟩ := h2.nonempty
  have h4 := h3 c hc
  exact ⟨h4.spansFace, h4.isLefschetzAlgebra.finrank_top, fun deg k hk =>
    ⟨h4.nondegenerate_poincarePairing hk deg, fun hk2 S => h4.separatingLeft_ideal hk2 hk deg S⟩⟩

/-- **The generic Lefschetz theorem and the Hall–Laman relations for triangulated spheres** (Theorem
I of K. Adiprasito, *Combinatorial Lefschetz theorems beyond positivity*, arXiv:1812.10454, there
for PL spheres). Let `L` be a triangulation of the sphere of dimension `d` on the finite set `ι`.

A real matrix `Θ` with `d + 1` rows gives the linear forms `∑ v, Θ i v x_v` and the quotient `A` of
the face ring `ℝ[L]` by them, with the graded pieces `A_k = gradedPiece L Θ k`. There is an open
dense set `𝓤` of matrices such that for all `Θ` in `𝓤`:

* `Θ` is a linear system of parameters, that is, `A` is an Artinian reduction, and `A_{d + 1}` has
  dimension one, so that there is an isomorphism `deg` of `A_{d + 1}` with `ℝ`;
* there is an open dense set `𝓛` of the vector space `A_1`, for its topology as a real vector space
  of finite dimension, such that for all `ℓ` in `𝓛` and all `k` with `2 k ≤ d + 1`
  1. (*generic Lefschetz property*) the map `A_k → A_{d + 1 - k}`, `a ↦ a ℓ ^ (d + 1 - 2 k)`, is an
     isomorphism, and
  2. (*Hall–Laman relations*) the form `Q (a, b) = deg (a b ℓ ^ (d + 1 - 2 k))` on `A_k` is
     nondegenerate on the part of degree `k` of every squarefree monomial ideal, and of the
     annihilator of every squarefree monomial ideal.

In the notation of the paper the sphere has the dimension `d - 1` and the top degree of `A` is `d`.
The open dense set of linear forms depends on `Θ`; the pairs `(Θ, ℓ)` with these properties contain
the points where a nonzero polynomial with rational coefficients does not vanish, by
`TopComb.GenericLefschetz.exists_polynomial_rat`.

The proof is different from the proof in the paper: it is by anisotropy in characteristic two (S.
Papadakis and V. Petrotou, arXiv:2012.09815) and specialization (K. Karu and E. Xiao,
arXiv:2204.07758). -/
theorem genericLefschetz_of_homeomorph_sphere
    (e : Nerve.Poly L ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    ∃ 𝓤 : Set (Matrix (Fin (d + 1)) ι ℝ), IsOpen 𝓤 ∧ Dense 𝓤 ∧ ∀ Θ ∈ 𝓤,
      (∀ σ ∈ L, SpansFace Θ σ) ∧ finrank ℝ (gradedPiece L Θ (d + 1)) = 1 ∧
      ∀ [TopologicalSpace (gradedPiece L Θ 1)] [IsTopologicalAddGroup (gradedPiece L Θ 1)]
        [ContinuousSMul ℝ (gradedPiece L Θ 1)] [T2Space (gradedPiece L Θ 1)],
      ∃ 𝓛 : Set (gradedPiece L Θ 1), IsOpen 𝓛 ∧ Dense 𝓛 ∧
        ∀ ℓ ∈ 𝓛, ∀ (k : ℕ) (hk : 2 * k ≤ d + 1),
          Function.Bijective (lefschetzMap ℓ.2 hk) ∧
          ∀ (deg : gradedPiece L Θ (d + 1) ≃ₗ[ℝ] ℝ) (S : Set (Finset ι)),
            ((hodgeRiemannForm deg.toLinearMap ℓ.2 hk).restrict
              (idealPiece _ (squarefreeIdeal L Θ S) k)).Nondegenerate ∧
            ((hodgeRiemannForm deg.toLinearMap ℓ.2 hk).restrict
              (idealPiece _ (squarefreeIdeal L Θ S).annihilator k)).Nondegenerate :=
  genericLefschetz_of_isGorensteinStar (LocalHomology.isGorensteinStar_of_homeomorph_sphere e)

/-- **Biased Poincaré duality for triangulated spheres** (Theorem II of K. Adiprasito,
*Combinatorial Lefschetz theorems beyond positivity*, arXiv:1812.10454, there for PL spheres; see
also K. Adiprasito, S. Papadakis and V. Petrotou, arXiv:2101.07245). Let `L` be a triangulation of
the sphere of dimension `d` on the finite set `ι`. There is an open dense set `𝓤` of real matrices
with `d + 1` rows such that for all `Θ` in `𝓤`:

* `Θ` is a linear system of parameters, and the part `A_{d + 1}` of the reduction `A = ℝ[L] / (Θ)`
  has dimension one;
* for every isomorphism `deg` of `A_{d + 1}` with `ℝ` and `k ≤ d + 1` the pairing
  `(a, b) ↦ deg (a b)` of `A_k` with `A_{d + 1 - k}` is nondegenerate, and for `2 k ≤ d + 1` and
  every squarefree monomial ideal `I` its restriction to `I_k` and `I_{d + 1 - k}` is nondegenerate
  in the first factor: for `x ≠ 0` in `I_k` there is `y` in `I_{d + 1 - k}` with `deg (x y) ≠ 0`.

In the notation of the paper the sphere has the dimension `d - 1` and the top degree of `A` is `d`.
-/
theorem biasedPoincareDuality_of_homeomorph_sphere
    (e : Nerve.Poly L ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    ∃ 𝓤 : Set (Matrix (Fin (d + 1)) ι ℝ), IsOpen 𝓤 ∧ Dense 𝓤 ∧ ∀ Θ ∈ 𝓤,
      (∀ σ ∈ L, SpansFace Θ σ) ∧ finrank ℝ (gradedPiece L Θ (d + 1)) = 1 ∧
      ∀ (deg : gradedPiece L Θ (d + 1) ≃ₗ[ℝ] ℝ) (k : ℕ) (hk : k ≤ d + 1),
        (poincarePairing deg.toLinearMap hk).Nondegenerate ∧
        (2 * k ≤ d + 1 → ∀ S : Set (Finset ι),
          ((poincarePairing deg.toLinearMap hk).domRestrict₁₂
            (idealPiece _ (squarefreeIdeal L Θ S) k)
            (idealPiece _ (squarefreeIdeal L Θ S) (d + 1 - k))).SeparatingLeft) :=
  biasedPoincareDuality_of_isGorensteinStar (LocalHomology.isGorensteinStar_of_homeomorph_sphere e)

/-- **The generic Lefschetz theorem and the Hall–Laman relations for PL spheres** (Theorem I of K.
Adiprasito, *Combinatorial Lefschetz theorems beyond positivity*, arXiv:1812.10454). This is the
case of `TopComb.GenericLefschetz.genericLefschetz_of_homeomorph_sphere` in which `L` is a
combinatorial sphere. -/
theorem genericLefschetz_of_isCombinatorialSphere (hL : IsCombinatorialSphere L d) :
    ∃ 𝓤 : Set (Matrix (Fin (d + 1)) ι ℝ), IsOpen 𝓤 ∧ Dense 𝓤 ∧ ∀ Θ ∈ 𝓤,
      (∀ σ ∈ L, SpansFace Θ σ) ∧ finrank ℝ (gradedPiece L Θ (d + 1)) = 1 ∧
      ∀ [TopologicalSpace (gradedPiece L Θ 1)] [IsTopologicalAddGroup (gradedPiece L Θ 1)]
        [ContinuousSMul ℝ (gradedPiece L Θ 1)] [T2Space (gradedPiece L Θ 1)],
      ∃ 𝓛 : Set (gradedPiece L Θ 1), IsOpen 𝓛 ∧ Dense 𝓛 ∧
        ∀ ℓ ∈ 𝓛, ∀ (k : ℕ) (hk : 2 * k ≤ d + 1),
          Function.Bijective (lefschetzMap ℓ.2 hk) ∧
          ∀ (deg : gradedPiece L Θ (d + 1) ≃ₗ[ℝ] ℝ) (S : Set (Finset ι)),
            ((hodgeRiemannForm deg.toLinearMap ℓ.2 hk).restrict
              (idealPiece _ (squarefreeIdeal L Θ S) k)).Nondegenerate ∧
            ((hodgeRiemannForm deg.toLinearMap ℓ.2 hk).restrict
              (idealPiece _ (squarefreeIdeal L Θ S).annihilator k)).Nondegenerate :=
  (FaceNumbers.nonempty_homeomorph_sphere_of_isCombinatorialSphere hL).elim
    genericLefschetz_of_homeomorph_sphere

/-- **Biased Poincaré duality for PL spheres** (Theorem II of K. Adiprasito, *Combinatorial
Lefschetz theorems beyond positivity*, arXiv:1812.10454). This is the case of
`TopComb.GenericLefschetz.biasedPoincareDuality_of_homeomorph_sphere` in which `L` is a
combinatorial sphere. -/
theorem biasedPoincareDuality_of_isCombinatorialSphere (hL : IsCombinatorialSphere L d) :
    ∃ 𝓤 : Set (Matrix (Fin (d + 1)) ι ℝ), IsOpen 𝓤 ∧ Dense 𝓤 ∧ ∀ Θ ∈ 𝓤,
      (∀ σ ∈ L, SpansFace Θ σ) ∧ finrank ℝ (gradedPiece L Θ (d + 1)) = 1 ∧
      ∀ (deg : gradedPiece L Θ (d + 1) ≃ₗ[ℝ] ℝ) (k : ℕ) (hk : k ≤ d + 1),
        (poincarePairing deg.toLinearMap hk).Nondegenerate ∧
        (2 * k ≤ d + 1 → ∀ S : Set (Finset ι),
          ((poincarePairing deg.toLinearMap hk).domRestrict₁₂
            (idealPiece _ (squarefreeIdeal L Θ S) k)
            (idealPiece _ (squarefreeIdeal L Θ S) (d + 1 - k))).SeparatingLeft) :=
  (FaceNumbers.nonempty_homeomorph_sphere_of_isCombinatorialSphere hL).elim
    biasedPoincareDuality_of_homeomorph_sphere

end Real

end TopComb.GenericLefschetz
