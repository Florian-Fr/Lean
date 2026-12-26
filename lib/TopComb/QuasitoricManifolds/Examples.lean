module

public import PaperLib.AlgebraicTopology.SimplicialComplex.Shellability
public import TauCeti.AlgebraicTopology.UniversalCover.RealProjective.Basic
public import TauCeti.Topology.ComplexProjectiveSpace.Basic
public import TopComb.PolyhedralProducts.MomentAngle
public import TopComb.QuasitoricManifolds.Space

/-!
# Projective spaces, products, and the characteristic functions of the square

* `simplexCharacteristic S n`: the matrix over `S` with the columns `e_1, …, e_n, -(e_1 + ⋯ + e_n)`.
  It is characteristic for the boundary of the simplex with `n + 1` vertices.
  **The quasitoric manifold is the complex projective space** `ℂPⁿ`, and the small cover is the real
  projective space `ℝPⁿ`: `nonempty_quasitoricSpace_homeomorph_projective`,
  `nonempty_smallCover_homeomorph_projective`.
* `sumCharacteristic Λ M`: the direct sum of two matrices. It is characteristic for the join of the
  complexes, and **the space of the join is the product of the spaces**:
  `nonempty_toricSpace_join_homeomorph`.
* `squareCharacteristic a`: a characteristic function for the square, for every element `a` of `S`.
  For `S = ℤ` the space is the quotient of `S³ × S³` by the action
  `(u, v) • (z₁, z₂, w₁, w₂) = (u z₁, u z₂, v w₁, uᵃ v w₂)` of the torus, which is known as the
  Hirzebruch surface with the parameter `a`; the description as a bundle of projective lines is not
  proved here. For `S = ℤ/2` it is the quotient of `S¹ × S¹` by the same action of `{1, -1}²`. See
  `mem_characterKernel_squareCharacteristic`. In the second case the space is the torus for `a = 0`
  and the Klein bottle for `a = 1`; this is proved in
  `TopComb.QuasitoricManifolds.SquareSurfaces`.
* `colorCharacteristic S c`: a colouring `c` of the vertices with `d` colours that is injective on
  every face gives the characteristic function `i ↦ e_{c i}`.

## References

* M. W. Davis, T. Januszkiewicz, *Convex polytopes, Coxeter orbifolds and torus actions*, Duke
  Math. J. 62 (1991), 417–451.
* V. M. Buchstaber, T. E. Panov, *Toric topology*, arXiv:1210.2368.
-/

@[expose] public section

open Set Topology MulAction Metric TopComb.FaceRing TopComb.PolyhedralProducts
  PreAbstractSimplicialComplex

namespace TopComb.QuasitoricManifolds

/-! ### Recognition of the quotient -/

/-- A continuous surjection of `(D(E), S(E))^K` to a Hausdorff space whose fibres are the orbits of
the kernel identifies `M(K, Λ)` with this space. -/
theorem exists_toricSpace_homeomorph {S G E ι X : Type*} [CommRing S] [CommGroup G]
    [TopologicalSpace G] [NormedAddCommGroup E] [NormedSpace ℝ E] [MulAction G E]
    [SphereAction G E] [PowerGroup S G] [IsTopologicalGroup G] [ProperSpace E] [Fintype ι]
    {d : ℕ} {Λ : Matrix (Fin d) ι S}
    {K : PreAbstractSimplicialComplex ι} [TopologicalSpace X] [T2Space X]
    (f : C(momentSub G E K, X)) (hf : Function.Surjective f)
    (h : ∀ z w, f z = f w ↔ ∃ g ∈ characterKernel G Λ, g • w = z) :
    ∃ e : toricSpace G E K Λ ≃ₜ X, ∀ z, e (toToric Λ z) = f z := by
  let g : C(toricSpace G E K Λ, X) :=
    { toFun := Quotient.lift f fun z w hzw => (h z w).mpr (toToric_eq_iff.mp (Quotient.sound hzw))
      continuous_toFun := f.continuous.quotient_lift _ }
  have hg : Function.Bijective g := by
    constructor
    · intro x y
      refine Quotient.inductionOn₂ x y fun z w hzw => ?_
      exact toToric_eq_iff.mpr ((h z w).mp hzw)
    · intro x
      obtain ⟨z, rfl⟩ := hf x
      exact ⟨toToric Λ z, rfl⟩
  exact ⟨(isHomeomorph_iff_continuous_bijective.mpr ⟨g.continuous, hg⟩).homeomorph,
    fun z => rfl⟩

/-! ### The boundary of the simplex -/

section Simplex

variable (S : Type*) [CommRing S] (n : ℕ)

/-- The matrix with the columns `e_1, …, e_n, -(e_1 + ⋯ + e_n)`. -/
def simplexCharacteristic : Matrix (Fin n) (Fin (n + 1)) S :=
  Matrix.of fun j i => (if j.castSucc = i then 1 else 0) - if i = Fin.last n then 1 else 0

/-- The vectors `e_1, …, e_n, -(e_1 + ⋯ + e_n)` give a characteristic function for the boundary of
the simplex. -/
theorem isCharacteristic_simplexCharacteristic :
    IsCharacteristic (simplexBoundary Finset.univ) (simplexCharacteristic S n) := by
  intro σ hσ
  obtain ⟨-, hσ⟩ := mem_simplexBoundary.mp hσ
  obtain ⟨v, -, hv⟩ := Finset.exists_of_ssubset hσ
  have key (i c : Fin (n + 1)) : ∑ j : Fin n, (if i = j.castSucc then (1 : S) else 0) *
      simplexCharacteristic S n j c =
        (if i = c then 1 else 0) - if c = Fin.last n then 1 else 0 := by
    induction i using Fin.lastCases with
    | last =>
      rw [Finset.sum_eq_zero fun j _ => by
        rw [ite_eq_right (Fin.castSucc_ne_last j).symm, zero_mul]]
      by_cases hc : c = Fin.last n
      · subst hc; simp
      · simp [hc, Ne.symm hc]
    | cast i =>
      rw [Finset.sum_eq_single i (fun j _ hj => by
        rw [ite_eq_right fun h => hj (Fin.castSucc_injective n h).symm, zero_mul])
          (fun h => absurd (Finset.mem_univ _) h), ite_eq_left rfl, one_mul]
      rfl
  refine spansFace_iff.mpr ⟨Matrix.of fun i j => (if (i : Fin (n + 1)) = j.castSucc then 1 else 0) -
    if v = j.castSucc then 1 else 0, ?_⟩
  ext i c
  have hvc : v ≠ c := fun h => hv (h ▸ c.2)
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.submatrix_apply, id_eq, sub_mul,
    Finset.sum_sub_distrib, key, ite_eq_right hvc, Matrix.one_apply, Subtype.ext_iff]
  ring

variable {S n} {G : Type*} [CommGroup G] [TopologicalSpace G] [PowerGroup S G]
  [IsTopologicalGroup G]

/-- The kernel is the diagonal subgroup. -/
theorem mem_characterKernel_simplexCharacteristic {t : Fin (n + 1) → G} :
    t ∈ characterKernel G (simplexCharacteristic S n) ↔ ∃ g : G, ∀ i, t i = g := by
  have key (j : Fin n) : matrixHom G (simplexCharacteristic S n) t j =
      t j.castSucc * (t (Fin.last n))⁻¹ := by
    rw [matrixHom_apply, Fin.prod_univ_castSucc]
    congr 1
    · rw [Finset.prod_eq_single j]
      · simp [simplexCharacteristic, Fin.castSucc_ne_last]
      · intro i _ hi
        simp [simplexCharacteristic, Fin.castSucc_ne_last, Ne.symm hi]
      · exact fun h => absurd (Finset.mem_univ _) h
    · rw [eq_inv_iff_mul_eq_one]
      nth_rw 2 [← powHom_one (S := S) (t (Fin.last n))]
      rw [← powHom_add]
      simp [simplexCharacteristic, Fin.castSucc_ne_last]
  rw [mem_characterKernel, funext_iff]
  simp only [key, Pi.one_apply, mul_inv_eq_one]
  constructor
  · intro h
    refine ⟨t (Fin.last n), fun i => ?_⟩
    induction i using Fin.lastCases with
    | last => rfl
    | cast i => exact h i
  · rintro ⟨g, hg⟩ j
    rw [hg, hg]

end Simplex

/-! ### Projective spaces -/

section Projective

variable {𝕜 G : Type*} [RCLike 𝕜] [CommGroup G] [MulAction G 𝕜] [SphereAction G 𝕜] {n : ℕ}

theorem mem_momentSub_simplexBoundary {z : Fin (n + 1) → 𝕜} :
    z ∈ momentSub G 𝕜 (simplexBoundary Finset.univ) ↔ (∀ i, ‖z i‖ ≤ 1) ∧ ∃ i, ‖z i‖ = 1 := by
  rw [mem_momentSub]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨σ, rfl | hσ, h⟩
    · exact ⟨0, h 0 (Finset.notMem_empty _)⟩
    · obtain ⟨v, -, hv⟩ := Finset.exists_of_ssubset (mem_simplexBoundary.mp hσ).2
      exact ⟨v, h v hv⟩
  · rintro ⟨v, hv⟩
    refine ⟨Finset.univ.erase v, ?_, fun i hi => ?_⟩
    · rcases (Finset.univ.erase v).eq_empty_or_nonempty with h | h
      · exact .inl h
      · exact .inr (mem_simplexBoundary.mpr ⟨h, Finset.erase_ssubset (Finset.mem_univ v)⟩)
    · rw [Finset.mem_erase, not_and_or] at hi
      rcases hi with hi | hi
      · rwa [not_not.mp hi]
      · exact absurd (Finset.mem_univ i) hi

/-- The Euclidean norm of a point of `(D(𝕜), S(𝕜))^{∂Δ}`. -/
noncomputable def euclideanNorm (z : momentSub G 𝕜 (simplexBoundary (Finset.univ :
    Finset (Fin (n + 1))))) : ℝ := ‖(WithLp.toLp 2 z.1 : EuclideanSpace 𝕜 (Fin (n + 1)))‖

theorem euclideanNorm_pos (z : momentSub G 𝕜 (simplexBoundary (Finset.univ :
    Finset (Fin (n + 1))))) : 0 < euclideanNorm z := by
  refine norm_pos_iff.mpr fun h => ?_
  obtain ⟨i, hi⟩ := (mem_momentSub_simplexBoundary.mp z.2).2
  have h' : z.1 i = 0 := congrFun (congrArg WithLp.ofLp h) i
  rw [h', norm_zero] at hi
  exact zero_ne_one hi

/-- The radial projection of `(D(𝕜), S(𝕜))^{∂Δ}` to the unit sphere of the Euclidean norm. -/
noncomputable def radialProjection : C(momentSub G 𝕜 (simplexBoundary (Finset.univ :
    Finset (Fin (n + 1)))), sphere (0 : EuclideanSpace 𝕜 (Fin (n + 1))) 1) where
  toFun z := ⟨WithLp.toLp 2 ((euclideanNorm z)⁻¹ • z.1), by
    rw [mem_sphere_zero_iff_norm, WithLp.toLp_smul, norm_smul, norm_inv, Real.norm_of_nonneg
      (euclideanNorm_pos z).le]
    exact inv_mul_cancel₀ (euclideanNorm_pos z).ne'⟩
  continuous_toFun := by
    have h : Continuous fun z : momentSub G 𝕜 (simplexBoundary (Finset.univ :
        Finset (Fin (n + 1)))) => (WithLp.toLp 2 z.1 : EuclideanSpace 𝕜 (Fin (n + 1))) :=
      (PiLp.continuous_toLp 2 _).comp continuous_subtype_val
    refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp ?_) _
    exact (h.norm.inv₀ fun z => (euclideanNorm_pos z).ne').smul continuous_subtype_val

theorem radialProjection_apply (z : momentSub G 𝕜 (simplexBoundary (Finset.univ :
    Finset (Fin (n + 1))))) (i : Fin (n + 1)) :
    (radialProjection z).1 i = (euclideanNorm z)⁻¹ • z.1 i := rfl

theorem surjective_radialProjection : Function.Surjective
    (radialProjection : C(momentSub G 𝕜 (simplexBoundary (Finset.univ :
      Finset (Fin (n + 1)))), _)) := by
  intro y
  have hy : ‖y.1‖ = 1 := mem_sphere_zero_iff_norm.mp y.2
  let u : Fin (n + 1) → 𝕜 := WithLp.ofLp y.1
  have hu : 0 < ‖u‖ := by
    refine norm_pos_iff.mpr fun h => ?_
    have h' : y.1 = 0 := congrArg (WithLp.toLp 2) h
    rw [h', norm_zero] at hy
    exact zero_ne_one hy
  obtain ⟨i, hi⟩ := Finite.exists_max fun i => ‖u i‖
  have hi' : ‖u‖ = ‖u i‖ :=
    le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr hi) (norm_le_pi_norm u i)
  have hz : ‖u‖⁻¹ • u ∈ momentSub G 𝕜 (simplexBoundary (Finset.univ : Finset (Fin (n + 1)))) := by
    refine mem_momentSub_simplexBoundary.mpr ⟨fun j => ?_, i, ?_⟩
    · rw [Pi.smul_apply, norm_smul, norm_inv, norm_norm, inv_mul_le_one₀ hu]
      exact norm_le_pi_norm u j
    · rw [Pi.smul_apply, norm_smul, norm_inv, norm_norm, ← hi', inv_mul_cancel₀ hu.ne']
  refine ⟨⟨_, hz⟩, Subtype.ext (PiLp.ext fun j => ?_)⟩
  have hn : euclideanNorm ⟨_, hz⟩ = ‖u‖⁻¹ := by
    change ‖(WithLp.toLp 2 (‖u‖⁻¹ • u) : EuclideanSpace 𝕜 (Fin (n + 1)))‖ = _
    rw [WithLp.toLp_smul, norm_smul, norm_inv, norm_norm]
    change ‖u‖⁻¹ * ‖y.1‖ = _
    rw [hy, mul_one]
  rw [radialProjection_apply, hn, inv_inv]
  change ‖u‖ • ‖u‖⁻¹ • u j = u j
  rw [smul_smul, mul_inv_cancel₀ hu.ne', one_smul]

/-- Two points have projections that differ by `g ∈ G` if and only if they differ by `g`. -/
theorem radialProjection_eq_smul_iff {z w : momentSub G 𝕜 (simplexBoundary (Finset.univ :
    Finset (Fin (n + 1))))} {g : G} :
    (∀ i, (radialProjection z).1 i = g • (radialProjection w).1 i) ↔ ∀ i, z.1 i = g • w.1 i := by
  simp only [radialProjection_apply, SphereAction.smul_real]
  constructor
  · intro h
    have hz := euclideanNorm_pos z
    have hw := euclideanNorm_pos w
    have h₁ (i : Fin (n + 1)) : ‖z.1 i‖ * euclideanNorm w = ‖w.1 i‖ * euclideanNorm z := by
      have := congrArg norm (h i)
      rw [norm_smul, norm_smul, SphereAction.norm_smul, norm_inv, norm_inv,
        Real.norm_of_nonneg hz.le, Real.norm_of_nonneg hw.le, inv_mul_eq_div, inv_mul_eq_div,
        div_eq_div_iff hz.ne' hw.ne'] at this
      exact this
    obtain ⟨hz₁, i, hi⟩ := mem_momentSub_simplexBoundary.mp z.2
    obtain ⟨hw₁, j, hj⟩ := mem_momentSub_simplexBoundary.mp w.2
    have h₂ : euclideanNorm z = euclideanNorm w := by
      refine le_antisymm ?_ ?_
      · have := h₁ j
        rw [hj, one_mul] at this
        rw [← this]
        exact mul_le_of_le_one_left hw.le (hz₁ j)
      · have := h₁ i
        rw [hi, one_mul] at this
        rw [this]
        exact mul_le_of_le_one_left hz.le (hw₁ i)
    intro i
    have h₃ := h i
    rw [h₂] at h₃
    exact smul_right_injective 𝕜 (inv_ne_zero hw.ne') h₃
  · intro h
    have h₁ : euclideanNorm z = euclideanNorm w := by
      rw [euclideanNorm, euclideanNorm, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      change ‖z.1 i‖ ^ 2 = ‖w.1 i‖ ^ 2
      rw [h i, SphereAction.norm_smul]
    intro i
    rw [h₁, h i]

/-- **Example.** The quasitoric manifold of the boundary of the simplex with `n + 1` vertices is the
complex projective space of dimension `n`. -/
theorem nonempty_quasitoricSpace_homeomorph_projective (n : ℕ) :
    Nonempty (quasitoricSpace (simplexBoundary Finset.univ) (simplexCharacteristic ℤ n) ≃ₜ
      TauCeti.ComplexProjectiveSpace n) := by
  obtain ⟨e, -⟩ := exists_toricSpace_homeomorph (Λ := simplexCharacteristic ℤ n)
    (((ContinuousMap.mk _ (TauCeti.ComplexProjectiveSpace.continuous_mk n))).comp
      (radialProjection (G := Circle)))
    ((TauCeti.ComplexProjectiveSpace.mk_surjective n).comp surjective_radialProjection)
    fun z w => by
      change TauCeti.ComplexProjectiveSpace.mk n _ = TauCeti.ComplexProjectiveSpace.mk n _ ↔ _
      rw [TauCeti.ComplexProjectiveSpace.mk_eq_mk_iff]
      constructor
      · rintro ⟨c, hc⟩
        have h := radialProjection_eq_smul_iff (z := z) (w := w) (g := (c : Circle)).mp fun i => by
          rw [← hc]
          rfl
        exact ⟨fun _ => c, mem_characterKernel_simplexCharacteristic.mpr ⟨c, fun _ => rfl⟩,
          Subtype.ext (funext fun i => (h i).symm)⟩
      · rintro ⟨t, ht, rfl⟩
        obtain ⟨c, hc⟩ := mem_characterKernel_simplexCharacteristic.mp ht
        have h := radialProjection_eq_smul_iff (z := t • w) (w := w) (g := c).mpr fun i => by
          rw [smul_momentSub_apply, hc]
        exact ⟨c, Subtype.ext (PiLp.ext fun i => (h i).symm)⟩
  exact ⟨e⟩

/-- **Example.** The small cover of the boundary of the simplex with `n + 1` vertices is the real
projective space of dimension `n`. -/
theorem nonempty_smallCover_homeomorph_projective (n : ℕ) :
    Nonempty (smallCover (simplexBoundary Finset.univ) (simplexCharacteristic (ZMod 2) n) ≃ₜ
      TauCeti.RealProjectiveSpace n) := by
  obtain ⟨e, -⟩ := exists_toricSpace_homeomorph (Λ := simplexCharacteristic (ZMod 2) n)
    (((ContinuousMap.mk _ (TauCeti.RealProjectiveSpace.continuous_mk n))).comp
      (radialProjection (G := ℤˣ)))
    ((TauCeti.RealProjectiveSpace.mk_surjective n).comp surjective_radialProjection)
    fun z w => by
      change TauCeti.RealProjectiveSpace.mk n _ = TauCeti.RealProjectiveSpace.mk n _ ↔ _
      rw [TauCeti.RealProjectiveSpace.mk_eq_mk_iff]
      constructor
      · intro hc
        obtain ⟨c, hc⟩ : ∃ c : ℤˣ, ∀ i, (radialProjection z).1 i =
            c • (radialProjection w).1 i := by
          rcases hc with hc | hc
          · exact ⟨1, fun i => by rw [hc, one_smul]⟩
          · refine ⟨-1, fun i => ?_⟩
            rw [hc, Units.smul_def, Units.val_neg, Units.val_one, neg_smul, one_smul]
            rfl
        have h := radialProjection_eq_smul_iff.mp hc
        exact ⟨fun _ => c, mem_characterKernel_simplexCharacteristic.mpr ⟨c, fun _ => rfl⟩,
          Subtype.ext (funext fun i => (h i).symm)⟩
      · rintro ⟨t, ht, rfl⟩
        obtain ⟨c, hc⟩ := mem_characterKernel_simplexCharacteristic.mp ht
        have h := radialProjection_eq_smul_iff (z := t • w) (w := w) (g := c).mpr fun i => by
          rw [smul_momentSub_apply, hc]
        rcases Int.units_eq_one_or c with rfl | rfl
        · exact .inl (Subtype.ext (PiLp.ext fun i => (h i).trans (one_smul _ _)))
        · refine .inr (Subtype.ext (PiLp.ext fun i => (h i).trans ?_))
          rw [Units.smul_def, Units.val_neg, Units.val_one, neg_smul, one_smul]
          rfl
  exact ⟨e⟩

end Projective

/-! ### Products -/

section Products

variable {S : Type*} [CommRing S] {ι κ : Type*} {d₁ d₂ : ℕ}

/-- The direct sum of two matrices. -/
def sumCharacteristic (Λ : Matrix (Fin d₁) ι S) (M : Matrix (Fin d₂) κ S) :
    Matrix (Fin (d₁ + d₂)) (ι ⊕ κ) S :=
  (Matrix.fromBlocks Λ 0 0 M).submatrix finSumFinEquiv.symm id

variable {Λ : Matrix (Fin d₁) ι S} {M : Matrix (Fin d₂) κ S}
  {K : PreAbstractSimplicialComplex ι} {L : PreAbstractSimplicialComplex κ}

/-- The direct sum of characteristic functions is a characteristic function for the join. -/
theorem isCharacteristic_sumCharacteristic (hΛ : IsCharacteristic K Λ)
    (hM : IsCharacteristic L M) :
    IsCharacteristic (PreAbstractSimplicialComplex.join K L) (sumCharacteristic Λ M) := by
  classical
  intro σ hσ
  obtain ⟨-, h₁, h₂⟩ := mem_join_iff.mp hσ
  obtain ⟨N₁, hN₁⟩ := spansFace_iff.mp (hΛ.spansFace h₁)
  obtain ⟨N₂, hN₂⟩ := spansFace_iff.mp (hM.spansFace h₂)
  let N : σ → Fin (d₁ + d₂) → S
    | ⟨.inl a, h⟩, j => Sum.elim (N₁ ⟨a, Finset.mem_toLeft.mpr h⟩) 0 (finSumFinEquiv.symm j)
    | ⟨.inr b, h⟩, j => Sum.elim 0 (N₂ ⟨b, Finset.mem_toRight.mpr h⟩) (finSumFinEquiv.symm j)
  refine spansFace_iff.mpr ⟨Matrix.of N, ?_⟩
  ext x y
  rw [Matrix.mul_apply, ← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
  obtain ⟨a | a, ha⟩ := x <;> obtain ⟨b | b, hb⟩ := y
  · have h := congrFun (congrFun hN₁ ⟨a, Finset.mem_toLeft.mpr ha⟩) ⟨b, Finset.mem_toLeft.mpr hb⟩
    simpa [N, sumCharacteristic, Matrix.mul_apply, Matrix.one_apply] using h
  · simp [N, sumCharacteristic]
  · simp [N, sumCharacteristic]
  · have h := congrFun (congrFun hN₂ ⟨a, Finset.mem_toRight.mpr ha⟩)
      ⟨b, Finset.mem_toRight.mpr hb⟩
    simpa [N, sumCharacteristic, Matrix.mul_apply, Matrix.one_apply] using h

variable [Fintype ι] [Fintype κ] {G : Type*} [CommGroup G] [TopologicalSpace G] [PowerGroup S G]
  [IsTopologicalGroup G]

theorem mem_characterKernel_sumCharacteristic {t : ι ⊕ κ → G} :
    t ∈ characterKernel G (sumCharacteristic Λ M) ↔
      t ∘ Sum.inl ∈ characterKernel G Λ ∧ t ∘ Sum.inr ∈ characterKernel G M := by
  simp only [mem_characterKernel, funext_iff, Pi.one_apply, matrixHom_apply]
  rw [← finSumFinEquiv.forall_congr_right, Sum.forall]
  simp [sumCharacteristic, Fintype.prod_sum_type]

/-- **Products** (M. W. Davis and T. Januszkiewicz, 1991): the space of the join of two complexes
with the direct sum of the matrices is the product of the two spaces. -/
theorem nonempty_toricSpace_join_homeomorph {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MulAction G E] [SphereAction G E] [ContinuousSMul G E] [ProperSpace E] [CompactSpace G]
    [T2Space G] (Λ : Matrix (Fin d₁) ι S) (M : Matrix (Fin d₂) κ S)
    (K : PreAbstractSimplicialComplex ι) (L : PreAbstractSimplicialComplex κ) :
    Nonempty (toricSpace G E (PreAbstractSimplicialComplex.join K L) (sumCharacteristic Λ M) ≃ₜ
      toricSpace G E K Λ × toricSpace G E L M) := by
  let h : momentSub G E (PreAbstractSimplicialComplex.join K L) ≃ₜ
      momentSub G E K × momentSub G E L := diskSphereJoinHomeomorph K L fun _ => E
  let f : C(momentSub G E (PreAbstractSimplicialComplex.join K L),
      toricSpace G E K Λ × toricSpace G E L M) :=
    (ContinuousMap.prodMap ⟨toToric Λ, continuous_quotient_mk'⟩
      ⟨toToric M, continuous_quotient_mk'⟩).comp ⟨h, h.continuous⟩
  obtain ⟨e, -⟩ := exists_toricSpace_homeomorph (Λ := sumCharacteristic Λ M) f
    ((Function.Surjective.prodMap Quotient.mk_surjective Quotient.mk_surjective).comp
      h.surjective) fun z w => by
        change (toToric Λ (h z).1, toToric M (h z).2) = (toToric Λ (h w).1, toToric M (h w).2) ↔ _
        rw [Prod.mk.injEq, toToric_eq_iff, toToric_eq_iff]
        constructor
        · rintro ⟨⟨g₁, hg₁, h₁⟩, g₂, hg₂, h₂⟩
          refine ⟨Sum.elim g₁ g₂, mem_characterKernel_sumCharacteristic.mpr ⟨hg₁, hg₂⟩, ?_⟩
          refine Subtype.ext (funext fun i => ?_)
          cases i with
          | inl i => exact congrFun (congrArg Subtype.val h₁) i
          | inr i => exact congrFun (congrArg Subtype.val h₂) i
        · rintro ⟨g, hg, rfl⟩
          obtain ⟨hg₁, hg₂⟩ := mem_characterKernel_sumCharacteristic.mp hg
          exact ⟨⟨_, hg₁, rfl⟩, _, hg₂, rfl⟩
  exact ⟨e⟩

end Products

/-! ### The square -/

section Square

variable {S : Type*} [CommRing S]

/-- The characteristic function of the square with the values `e_1`, `-e_1 + a e_2` at one pair of
opposite vertices and `e_2`, `-e_2` at the other pair. -/
def squareCharacteristic (a : S) : Matrix (Fin 2) (Fin 2 ⊕ Fin 2) S :=
  Matrix.of ![Sum.elim ![1, -1] 0, Sum.elim ![0, a] ![1, -1]]

/-- The matrix `squareCharacteristic a` is characteristic for the square. -/
theorem isCharacteristic_squareCharacteristic (a : S) :
    IsCharacteristic square (squareCharacteristic a) := by
  refine isCharacteristic_of_facets (fun p : Fin 2 × Fin 2 => {.inl p.1, .inr p.2}) ?_ ?_
  · intro σ hσ
    have key : ∀ σ : Finset (Fin 2 ⊕ Fin 2), σ.Nonempty ∧ ¬ {.inl 0, .inl 1} ⊆ σ ∧
        ¬ {.inr 0, .inr 1} ⊆ σ → ∃ p : Fin 2 × Fin 2, σ ⊆ {.inl p.1, .inr p.2} := by decide
    exact key σ (mem_square.mp hσ)
  · rintro ⟨i, j⟩
    let N : Fin 2 ⊕ Fin 2 → Fin 2 → S :=
      Sum.elim (fun i => ![![1, -1] i, 0]) fun j => ![![1, -1] j * ![0, a] i, ![1, -1] j]
    refine spansFace_iff.mpr ⟨Matrix.of fun x => N x.1, ?_⟩
    ext ⟨x, hx⟩ ⟨y, hy⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> fin_cases i <;> fin_cases j <;>
      simp [N, squareCharacteristic]

/-- The kernel for the square: the space of `squareCharacteristic a` is the quotient of `S³ × S³`
(for `G = S¹`), or of `S¹ × S¹` (for `G = {1, -1}`), by the action
`(u, v) • (z₁, z₂, w₁, w₂) = (u z₁, u z₂, v w₁, uᵃ v w₂)` of `G × G`. For `G = S¹` this quotient is
known as the Hirzebruch surface with the parameter `a ∈ ℤ`. For `G = {1, -1}` it is the torus if
`a = 0`, and the Klein bottle if `a = 1`; see `nonempty_smallCover_square_zero_homeomorph` and
`nonempty_smallCover_square_one_homeomorph` in `TopComb.QuasitoricManifolds.SquareSurfaces`. -/
theorem mem_characterKernel_squareCharacteristic {G : Type*} [CommGroup G] [TopologicalSpace G]
    [PowerGroup S G] [IsTopologicalGroup G] (a : S) {t : Fin 2 ⊕ Fin 2 → G} :
    t ∈ characterKernel G (squareCharacteristic a) ↔
      ∃ u v : G, t (.inl 0) = u ∧ t (.inl 1) = u ∧ t (.inr 0) = v ∧
        t (.inr 1) = powHom G a u * v := by
  have hneg (g : G) : powHom G (-1 : S) g = g⁻¹ := by
    rw [eq_inv_iff_mul_eq_one]
    nth_rw 2 [← powHom_one (S := S) g]
    rw [← powHom_add, neg_add_cancel, powHom_zero]
  rw [mem_characterKernel, funext_iff, Fin.forall_fin_two]
  simp only [matrixHom_apply, Fintype.prod_sum_type, Fin.prod_univ_two, squareCharacteristic,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Sum.elim_inl, Sum.elim_inr,
    Pi.zero_apply, powHom_one, powHom_zero, hneg, one_mul, mul_one, Pi.one_apply]
  rw [mul_inv_eq_one, ← mul_assoc, mul_inv_eq_one]
  constructor
  · rintro ⟨h₁, h₂⟩
    exact ⟨_, _, rfl, h₁.symm, rfl, by rw [h₁, h₂]⟩
  · rintro ⟨u, v, h₁, h₂, h₃, h₄⟩
    rw [h₁, h₂, h₃, h₄]
    exact ⟨rfl, rfl⟩

/-- The edges of the square in the cyclic order. -/
def squareFacets : Fin 4 → Finset (Fin 2 ⊕ Fin 2) :=
  ![{.inl 0, .inr 0}, {.inl 1, .inr 0}, {.inl 1, .inr 1}, {.inl 0, .inr 1}]

theorem ofFacets_squareFacets : ofFacets squareFacets = square := by
  have key : ∀ σ : Finset (Fin 2 ⊕ Fin 2), (σ.Nonempty ∧ ∃ j, σ ⊆ squareFacets j) ↔
      σ.Nonempty ∧ ¬ {.inl 0, .inl 1} ⊆ σ ∧ ¬ {.inr 0, .inr 1} ⊆ σ := by decide
  exact SetLike.ext fun σ => mem_ofFacets_iff.trans ((key σ).trans mem_square.symm)

/-- The cyclic order of the edges of the square is a shelling. -/
theorem isShellingOrder_squareFacets : IsShellingOrder 1 squareFacets :=
  isShellingOrder_iff_finset.mpr (by decide)

theorem card_restrictionSet_squareFacets (j : Fin 4) :
    (restrictionSet squareFacets j).card = ![0, 1, 1, 2] j := by
  have h : restrictionSet squareFacets j = Finset.univ.filter fun x =>
      x ∈ squareFacets j ∧ ∃ i < j, (squareFacets j).erase x ⊆ squareFacets i :=
    Finset.ext fun x => by simp only [mem_restrictionSet_iff_erase_subset, Finset.mem_filter,
      Finset.mem_univ, true_and]
  rw [h]
  clear h
  revert j
  decide

/-- The `h`-numbers of the square are `1, 2, 1`. -/
theorem hNumber_square (i : ℕ) :
    square.hNumber 2 i = ((Finset.univ.filter fun j => ![0, 1, 1, 2] j = i).card : ℤ) := by
  rw [← ofFacets_squareFacets, isShellingOrder_squareFacets.hNumber_ofFacets (by decide)]
  simp only [card_restrictionSet_squareFacets]

end Square

/-! ### Colourings -/

section Colorings

variable (S : Type*) [CommRing S] {ι : Type*} {d : ℕ}

/-- The matrix with the columns `e_{c i}` for a colouring `c` of the vertices. -/
def colorCharacteristic (c : ι → Fin d) : Matrix (Fin d) ι S :=
  Matrix.of fun j i => if j = c i then 1 else 0

/-- A colouring that is injective on every face gives a characteristic function (M. W. Davis and
T. Januszkiewicz, 1991). For example the vertices of the order complex of a graded poset are
coloured by their rank. -/
theorem isCharacteristic_colorCharacteristic {K : PreAbstractSimplicialComplex ι}
    {c : ι → Fin d} (hc : ∀ σ ∈ K, InjOn c σ) :
    IsCharacteristic K (colorCharacteristic S c) := by
  classical
  intro σ hσ
  refine spansFace_iff.mpr ⟨Matrix.of fun i j => if c i = j then 1 else 0, ?_⟩
  ext i j
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.submatrix_apply, id_eq,
    colorCharacteristic, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    Matrix.one_apply, (hc σ hσ).eq_iff i.2 j.2, Subtype.ext_iff]

end Colorings

end TopComb.QuasitoricManifolds
