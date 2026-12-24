module

public import TopComb.TransformationGroups.LensClassificationSigma
public import TopComb.TransformationGroups.LensSpaceBrieskornOrbit

/-!
# The fixed point set of `O(n-2)` on `W_k^{2n-1}` and the index of `W_k^{2n-1}`

G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972), Theorem V.9.2
(p. 275). The `O(n)`-space `W_k^{2n-1} = {z₀^k + z₁² + ⋯ + zₙ² = 0, |z₀|² + ‖z‖² = 1}`
(`TopComb.OrthBrieskorn n k 1`) contains `W_k^{2m-1}` as the points with `zⱼ = 0` for `j ≥ m`
(`TopComb.OrthBrieskorn.extendMap`), and this is the fixed point set of the subgroup `O(n-m)` of
the matrices fixing `e₀, …, e_{m-1}` (`TopComb.OrthBrieskorn.fixedOrthogonalHomeomorph`). For
`m = 2` it is `W_k^3 ≅ L(k, 1)`, so:

* `TopComb.nonempty_addEquiv_singularH₁_fixedPoints_orthBrieskorn`:
  `H₁(F(O(n-2), W_k^{2n-1}); ℤ) ≅ ℤ_k` for `k ≥ 1`;
* `TopComb.eq_of_equivariantHomeomorph_sigmaSpace_orthBrieskorn`: if `Σ_j^{2n-1}` and
  `W_k^{2n-1}` are equivalent `O(n)`-spaces, `j ≥ 0`, `k ≥ 1`, then `j = k`;
* `TopComb.eq_of_sigmaSpaceOver_equivalent_orthBrieskornSpaceOver`: the same for an equivalence
  over `D²`.
-/

@[expose] public section

noncomputable section

open Set Function MulAction Matrix

namespace TopComb

variable {m n : ℕ}

/-! ### The inclusion `ℂᵐ ⊆ ℂⁿ` -/

/-- The inclusion `ℂᵐ ⊆ ℂⁿ` of the first `m` coordinates. -/
def complexExtend (m n : ℕ) (z : EuclideanSpace ℂ (Fin m)) : EuclideanSpace ℂ (Fin n) :=
  ofReIm (coordExtend m n (reVec z)) (coordExtend m n (imVec z))

theorem continuous_complexExtend : Continuous (complexExtend m n) :=
  continuous_ofReIm.comp ((continuous_coordExtend.comp continuous_reVec).prodMk
    (continuous_coordExtend.comp continuous_imVec))

theorem orthInvariant_complexExtend (hm : m ≤ n) (z : EuclideanSpace ℂ (Fin m)) :
    orthInvariant (complexExtend m n z) = orthInvariant z := by
  rw [orthInvariant_eq, orthInvariant_eq, complexExtend, reVec_ofReIm, imVec_ofReIm,
    norm_coordExtend hm, norm_coordExtend hm, inner_coordExtend hm]

theorem norm_complexExtend (hm : m ≤ n) (z : EuclideanSpace ℂ (Fin m)) :
    ‖complexExtend m n z‖ = ‖z‖ := by
  have h := congrArg Prod.fst (orthInvariant_complexExtend hm z)
  simp only [orthInvariant] at h
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq, h]

theorem sum_sq_complexExtend (hm : m ≤ n) (z : EuclideanSpace ℂ (Fin m)) :
    ∑ j, complexExtend m n z j ^ 2 = ∑ j, z j ^ 2 :=
  congrArg Prod.snd (orthInvariant_complexExtend hm z)

theorem complexExtend_injective (hm : m ≤ n) : Injective (complexExtend m n) := by
  intro z z' h
  have h1 : reVec z = reVec z' := coordExtend_injective hm (by
    simpa [complexExtend] using congrArg reVec h)
  have h2 : imVec z = imVec z' := coordExtend_injective hm (by
    simpa [complexExtend] using congrArg imVec h)
  rw [← ofReIm_reVec_imVec z, ← ofReIm_reVec_imVec z', h1, h2]

/-- **`F(O(n-m), ℂⁿ) = ℂᵐ`.** -/
theorem forall_orthSmul_eq_iff (z : EuclideanSpace ℂ (Fin n)) (hm : m ≤ n) :
    (∀ A ∈ orthogonalStabilizer n m, orthSmul A z = z) ↔
      ∃ z' : EuclideanSpace ℂ (Fin m), complexExtend m n z' = z := by
  constructor
  · intro h
    have hre : ∀ A ∈ orthogonalStabilizer n m, A • reVec z = reVec z := fun A hA => by
      rw [← reVec_orthSmul, h A hA]
    have him : ∀ A ∈ orthogonalStabilizer n m, A • imVec z = imVec z := fun A hA => by
      rw [← imVec_orthSmul, h A hA]
    refine ⟨ofReIm (coordRestrict hm (reVec z)) (coordRestrict hm (imVec z)), ?_⟩
    rw [complexExtend, reVec_ofReIm, imVec_ofReIm,
      coordExtend_coordRestrict hm ((forall_smul_eq_iff n m _).1 hre),
      coordExtend_coordRestrict hm ((forall_smul_eq_iff n m _).1 him), ofReIm_reVec_imVec]
  · rintro ⟨z', rfl⟩ A hA
    rw [orthSmul, complexExtend, reVec_ofReIm, imVec_ofReIm,
      (forall_smul_eq_iff n m _).2 (coord_coordExtend_eq_zero _) A hA,
      (forall_smul_eq_iff n m _).2 (coord_coordExtend_eq_zero _) A hA]

namespace OrthBrieskorn

variable {k : ℕ} {r : ℝ}

/-- **The inclusion `W_k^{2m-1} ⊆ W_k^{2n-1}`**, `zⱼ = 0` for `j ≥ m`. -/
def extendMap (hm : m ≤ n) (k : ℕ) (r : ℝ) : C(OrthBrieskorn m k r, OrthBrieskorn n k r) where
  toFun w := ⟨(w.1.1, complexExtend m n w.1.2), by
    rw [norm_complexExtend hm]; exact w.2.1, by
    rw [sum_sq_complexExtend hm]; exact w.2.2⟩
  continuous_toFun := (continuous_fst.comp continuous_subtype_val).prodMk
    (continuous_complexExtend.comp (continuous_snd.comp continuous_subtype_val)) |>.subtype_mk _

theorem coe_extendMap (hm : m ≤ n) (w : OrthBrieskorn m k r) :
    ((extendMap hm k r w : OrthBrieskorn n k r) : ℂ × EuclideanSpace ℂ (Fin n)) =
      (w.1.1, complexExtend m n w.1.2) :=
  rfl

theorem extendMap_injective (hm : m ≤ n) : Injective (extendMap hm k r) := by
  intro w w' h
  have h' := congrArg Subtype.val h
  rw [coe_extendMap, coe_extendMap, Prod.ext_iff] at h'
  exact Subtype.ext (Prod.ext h'.1 (complexExtend_injective hm h'.2))

/-- **`F(O(n-m), W_k^{2n-1})` is the image of `W_k^{2m-1}`.** -/
theorem range_extendMap (hm : m ≤ n) :
    range (extendMap hm k r) = fixedPoints (orthogonalStabilizer n m) (OrthBrieskorn n k r) := by
  ext w
  have hfix : w ∈ fixedPoints (orthogonalStabilizer n m) (OrthBrieskorn n k r) ↔
      ∀ A ∈ orthogonalStabilizer n m, orthSmul A w.1.2 = w.1.2 := by
    refine ⟨fun h A hA => (mem_stabilizer_iff_orthSmul (w := w)).1 (h ⟨A, hA⟩), fun h A => ?_⟩
    exact (mem_stabilizer_iff_orthSmul (w := w)).2 (h A A.2)
  rw [hfix, forall_orthSmul_eq_iff _ hm]
  constructor
  · rintro ⟨w', rfl⟩
    exact ⟨w'.1.2, rfl⟩
  · rintro ⟨z', hz'⟩
    refine ⟨⟨(w.1.1, z'), ?_, ?_⟩, Subtype.ext (Prod.ext rfl hz')⟩
    · change ‖w.1.1‖ ^ 2 + ‖z'‖ ^ 2 = r
      rw [← norm_complexExtend hm z', hz']
      exact w.2.1
    · change w.1.1 ^ k + ∑ j, z' j ^ 2 = 0
      rw [← sum_sq_complexExtend hm z', hz']
      exact w.2.2

/-- **`F(O(n-m), W_k^{2n-1}) ≅ W_k^{2m-1}`** (Bredon, *Introduction to Compact Transformation
Groups*, p. 275), for the subgroup `O(n-m)` of the matrices fixing the first `m` basis vectors. -/
def fixedOrthogonalHomeomorph (hm : m ≤ n) (k : ℕ) (r : ℝ) :
    OrthBrieskorn m k r ≃ₜ fixedPoints (orthogonalStabilizer n m) (OrthBrieskorn n k r) := by
  let f : OrthBrieskorn m k r → fixedPoints (orthogonalStabilizer n m) (OrthBrieskorn n k r) :=
    fun w => ⟨extendMap hm k r w, (range_extendMap hm).subset ⟨w, rfl⟩⟩
  have hf : Continuous f := (extendMap hm k r).continuous.subtype_mk _
  have hb : Bijective f := by
    refine ⟨fun w w' h => extendMap_injective hm (congrArg Subtype.val h), fun w => ?_⟩
    obtain ⟨z, hz⟩ := (range_extendMap hm).symm.subset w.2
    exact ⟨z, Subtype.ext hz⟩
  exact (Equiv.ofBijective f hb).toHomeomorphOfContinuousClosed hf hf.isClosedMap

theorem fixedOrthogonalHomeomorph_apply (hm : m ≤ n) (w : OrthBrieskorn m k r) :
    (fixedOrthogonalHomeomorph hm k r w : OrthBrieskorn n k r) = extendMap hm k r w :=
  rfl

end OrthBrieskorn

/-- **`H₁(F(O(n-2), W_k^{2n-1}); ℤ) ≅ ℤ_k`** for `k ≥ 1` (Bredon, *Introduction to Compact
Transformation Groups*, p. 275): the fixed point set is `W_k^3 ≅ L(k, 1)`. -/
theorem nonempty_addEquiv_singularH₁_fixedPoints_orthBrieskorn (hn : 2 ≤ n) (k : ℕ) [NeZero k] :
    Nonempty (SingularH₁ (fixedPoints (orthogonalStabilizer n 2) (OrthBrieskorn n k 1)) ≃+
      ZMod k) := by
  obtain ⟨e⟩ := nonempty_homeomorph_orthBrieskorn_lensSpace k
  obtain ⟨f⟩ := nonempty_addEquiv_singularH₁_lensSpace k le_rfl
    (![1, 1] : Fin 2 → (ZMod k)ˣ)
  exact ⟨(SingularH₁.addEquivOfHomeomorph
    ((OrthBrieskorn.fixedOrthogonalHomeomorph hn k 1).symm.trans e)).trans f⟩

/-- **The index of `W_k^{2n-1}`.** If the `O(n)`-spaces `Σ_j^{2n-1}`, `j ≥ 0`, and `W_k^{2n-1}`,
`k ≥ 1`, are equivalent, then `j = k` (Bredon, *Introduction to Compact Transformation Groups*,
Theorem V.9.2 (p. 275)). -/
theorem eq_of_equivariantHomeomorph_sigmaSpace_orthBrieskorn (hn : 2 ≤ n) {j k : ℕ} [NeZero k]
    (θ : EquivariantHomeomorph (orthogonalGroup (Fin n) ℝ) (SigmaSpace n j)
      (OrthBrieskorn n k 1)) : j = k := by
  obtain ⟨e⟩ := nonempty_addEquiv_singularH₁_fixedPoints θ (orthogonalStabilizer n 2)
  obtain ⟨fj⟩ := nonempty_addEquiv_singularH₁_fixedPoints_sigmaSpace hn j
  obtain ⟨fk⟩ := nonempty_addEquiv_singularH₁_fixedPoints_orthBrieskorn hn k
  exact eq_of_addEquiv_zmod ((fj.symm.trans e).trans fk)

/-- **The index of `W_k^{2n-1}` over `D²`.** If `Σ_j^{2n-1}`, `j ≥ 0`, and `W_k^{2n-1}`, `k ≥ 1`,
are equivalent `O(n)`-spaces over `D²`, then `j = k` (Bredon, *Introduction to Compact
Transformation Groups*, Theorem V.9.2 (p. 275)). -/
theorem eq_of_sigmaSpaceOver_equivalent_orthBrieskornSpaceOver (hn : 2 ≤ n) {j k : ℕ}
    (hk : 1 ≤ k)
    (h : (sigmaSpaceOver hn (j : ℤ)).Equivalent (orthBrieskornSpaceOver hn hk)) : j = k := by
  have : NeZero k := ⟨by omega⟩
  obtain ⟨θ, -⟩ := h
  exact eq_of_equivariantHomeomorph_sigmaSpace_orthBrieskorn hn θ

end TopComb
