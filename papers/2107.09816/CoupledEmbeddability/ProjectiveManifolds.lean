module

public import CoupledEmbeddability.Bounds
public import TopComb.Embedding.HemiIcosahedron
public import TopComb.Embedding.HurwitzRadon
public import TopComb.Embedding.ProjectivePlaneSeven
public import TopComb.Embedding.KuehnelBanchoff.Map

@[expose] public section

/-! # Coupled embeddings of projective planes

Example 3.4 and the manifold cases of Corollary 4.9 of arXiv:2107.09816. Quaternionic
bilinear maps give the exact coupled embedding dimension of `ℝP² × S^k`. Octonionic bilinear
maps give the stated upper bound for `ℂP² × S^k` when `k` is not divisible by eight, and
polynomial multiplication with the embedding `ℂP² → ℝ⁷` gives it when `k` is divisible by eight.
The lower bounds for `ℂP² × S^k` restrict coupled embeddings along
`KuehnelBanchoff.kuehnelBanchoffMap`, a continuous map `|Σ_{ℂP²}| → ℂP²` that separates points
with disjoint supports, to coupled almost-embeddings of `Σ_{ℂP²} × S^k`.
-/

noncomputable section

open TopComb TopComb.Examples TopComb.Embedding TopComb.Coupled

namespace CoupledEmbeddability

local notation "E" d:max => EuclideanSpace ℝ (Fin d)

/-- Example 3.4 of arXiv:2107.09816: the two real projective planes coupled embed in `ℝ⁴`. -/
theorem example_3_4 :
    CoupledEmbeddable (TauCeti.RealProjectiveSpace 2) (TauCeti.RealProjectiveSpace 2) 4 := by
  obtain ⟨B, hB⟩ := exists_nonsingular_quaternion_multiple 1
  exact coupledEmbeddable_of_nonsingular B hB rp2Embedding rp2Embedding_injective
    rp2Embedding rp2Embedding_injective

/-- Corollary 4.9(1) of arXiv:2107.09816 for the manifold `ℝP²`:
`d(ℝP², S^k) = 4⌊k/4⌋ + 4`. -/
theorem corollary_4_9_1_manifold (k d : ℕ) :
    CoupledEmbeddable (TauCeti.RealProjectiveSpace 2) (Sphere k) d ↔ 4 * (k / 4) + 4 ≤ d := by
  constructor
  · rintro ⟨f, hf⟩
    let g : C(rp2Six.space × Sphere k, E d) :=
      ⟨fun z => f (hemiIcosahedronMap z.1, z.2),
        f.continuous.comp
          ((hemiIcosahedronMap.continuous.comp continuous_fst).prodMk continuous_snd)⟩
    have hg : IsCoupledEmbedding g := by
      intro x₁ x₂ y₁ y₂ hx hy
      exact hf (hemiIcosahedronMap x₁) (hemiIcosahedronMap x₂) y₁ y₂
        (hemiIcosahedronMap_injective.ne hx) hy
    exact corollary_4_9_1_lower ⟨g, hg.almostSphere (K := rp2Six)⟩
  · intro hd
    obtain ⟨B, hB⟩ := exists_nonsingular_quaternion_multiple (k / 4 + 1)
    obtain ⟨A⟩ : Nonempty (E (k + 1) →ₗᵢ[ℝ] E (4 * (k / 4 + 1))) :=
      EuclideanSpace.nonempty_linearIsometry_iff_finrank_le.mpr
        (by simpa using (show k + 1 ≤ 4 * (k / 4 + 1) by omega))
    let g : C(Sphere k, E (4 * (k / 4 + 1))) :=
      ⟨fun y => A y.val, A.continuous.comp continuous_subtype_val⟩
    exact (coupledEmbeddable_of_nonsingular B hB rp2Embedding rp2Embedding_injective g
      (A.injective.comp Subtype.val_injective)).mono (by omega)

/-- The upper bound of Corollary 4.9(2) of arXiv:2107.09816 for the manifold `ℂP²`: coupled
embeddings in every dimension `d ≥ 8(⌊k/8⌋+1)`, which is the paper's `8⌈k/8⌉` when `k` is not
divisible by eight. -/
theorem corollary_4_9_2_manifold_upper {k d : ℕ} (hd : 8 * (k / 8 + 1) ≤ d) :
    CoupledEmbeddable (TauCeti.ComplexProjectiveSpace 2) (Sphere k) d := by
  obtain ⟨B, hB⟩ := exists_nonsingular_octonion_multiple (k / 8 + 1)
  obtain ⟨A⟩ : Nonempty (E (k + 1) →ₗᵢ[ℝ] E (8 * (k / 8 + 1))) :=
    EuclideanSpace.nonempty_linearIsometry_iff_finrank_le.mpr
      (by simpa using (show k + 1 ≤ 8 * (k / 8 + 1) by omega))
  let g : C(Sphere k, E (8 * (k / 8 + 1))) :=
    ⟨fun y => A y.val, A.continuous.comp continuous_subtype_val⟩
  exact (coupledEmbeddable_of_nonsingular B hB cp2Embedding cp2Embedding_injective g
    (A.injective.comp Subtype.val_injective)).mono hd

/-- The upper bound of Corollary 4.9(2) of arXiv:2107.09816 for the manifold `ℂP²` and sphere
dimensions divisible by eight: coupled embeddings in every dimension `d ≥ 8q + 7`. -/
theorem corollary_4_9_2_manifold_upper_multiple {q d : ℕ} (hd : 8 * q + 7 ≤ d) :
    CoupledEmbeddable (TauCeti.ComplexProjectiveSpace 2) (Sphere (8 * q)) d := by
  obtain ⟨B, hB⟩ := exists_nonsingular_polynomial 6 (8 * q)
  let g : C(Sphere (8 * q), E (8 * q + 1)) := ⟨Subtype.val, continuous_subtype_val⟩
  exact (coupledEmbeddable_of_nonsingular B hB cp2Embedding7 cp2Embedding7_injective g
    Subtype.val_injective).mono (by omega)

/-- A coupled embedding of `ℂP² × S^k` restricts along `kuehnelBanchoffMap` to a coupled
almost-embedding of `Σ_{ℂP²} × S^k`. -/
private theorem cp2Nine_of_manifold {k d : ℕ}
    (h : CoupledEmbeddable (TauCeti.ComplexProjectiveSpace 2) (Sphere k) d) :
    CoupledAlmostEmbeddableSphere cp2Nine k d := by
  obtain ⟨f, hf⟩ := h
  let g : C(cp2Nine.space × Sphere k, E d) :=
    ⟨fun z => f (KuehnelBanchoff.kuehnelBanchoffMap z.1, z.2),
      f.continuous.comp
        ((KuehnelBanchoff.kuehnelBanchoffMap.continuous.comp continuous_fst).prodMk
          continuous_snd)⟩
  refine ⟨g, fun x₁ x₂ y₁ y₂ hx hy => ?_⟩
  exact hf (KuehnelBanchoff.kuehnelBanchoffMap x₁) (KuehnelBanchoff.kuehnelBanchoffMap x₂) y₁ y₂
    (KuehnelBanchoff.kuehnelBanchoffMap_ne x₁ x₂ hx) hy

/-- Corollary 4.9(2) of arXiv:2107.09816 for the manifold `ℂP²` and sphere dimensions divisible
by eight: `d(ℂP², S^{8q}) = 8q + 7`. -/
theorem corollary_4_9_2_manifold_multiple (q d : ℕ) :
    CoupledEmbeddable (TauCeti.ComplexProjectiveSpace 2) (Sphere (8 * q)) d ↔ 8 * q + 7 ≤ d :=
  ⟨fun h => corollary_4_9_2_lower_multiple (cp2Nine_of_manifold h),
    corollary_4_9_2_manifold_upper_multiple⟩

/-- Corollary 4.9(2) of arXiv:2107.09816 for the manifold `ℂP²` and the other sphere
dimensions: `d(ℂP², S^k) = 8⌈k/8⌉`, where `k/8+1 = ⌈k/8⌉`. -/
theorem corollary_4_9_2_manifold {k : ℕ} (hk : k % 8 ≠ 0) (d : ℕ) :
    CoupledEmbeddable (TauCeti.ComplexProjectiveSpace 2) (Sphere k) d ↔ 8 * (k / 8 + 1) ≤ d :=
  ⟨fun h => corollary_4_9_2_lower_nonmultiple hk (cp2Nine_of_manifold h),
    corollary_4_9_2_manifold_upper⟩

end CoupledEmbeddability
