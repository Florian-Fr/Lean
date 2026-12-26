module

public import TopComb.TransformationGroups.FixedPointRepresentationsFamilies
public import TopComb.Homotopy.Sphere
public import TauCeti.Topology.Grassmannian.StiefelFibration.ForgetLast
public import TauCeti.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.Analysis.InnerProductSpace.Adjoint

@[expose] public section

/-!
# Families of injective linear maps over a sphere

* `TopComb.FramedSurgery.exists_linearIndependent_homotopy`: a family of `r` linearly independent
  vectors of `ℝᴺ` over `Sⁱ` with `i + r < N` is homotopic to a constant family;
* `TopComb.FramedSurgery.exists_isotopy_lift`: a homotopy of injective linear maps `U → W` over a
  compact space is given by a homotopy of automorphisms of `W`;
* `TopComb.FramedSurgery.exists_family_extension`: a family of injective linear maps `U → W` over
  `Sⁱ` with `i + dim U < dim W` is the restriction of a family of isomorphisms `U ⊕ B → W` that is
  homotopic to a constant family.
-/

noncomputable section

open Set Function Topology Metric Module TauCeti InnerProductSpace

open scoped unitInterval RealInnerProductSpace

namespace TopComb.FramedSurgery

section GramSchmidt

variable {r N : ℕ}

/-- **The segment from a frame to the orthonormal frame** of the Gram-Schmidt process consists of
frames. -/
theorem linearIndependent_gramSchmidt_segment {v : Fin r → EuclideanSpace ℝ (Fin N)}
    (hv : LinearIndependent ℝ v) {b : ℝ} (h₀ : 0 ≤ b) (h₁ : b ≤ 1) :
    LinearIndependent ℝ fun j ↦ (1 - b) • gramSchmidtNormed ℝ v j + b • v j := by
  have h2 : ∀ j k, j < k → ⟪gramSchmidtNormed ℝ v k, (1 - b) • gramSchmidtNormed ℝ v j +
      b • v j⟫ = 0 := by
    intro j k hjk
    have h3 : ⟪gramSchmidtNormed ℝ v k, gramSchmidtNormed ℝ v j⟫ = 0 :=
      (gramSchmidtNormed_orthonormal hv).2 hjk.ne'
    have h4 : ⟪gramSchmidtNormed ℝ v k, v j⟫ = 0 := by
      rw [gramSchmidtNormed, inner_smul_left, gramSchmidt_inv_triangular ℝ v hjk, mul_zero]
    rw [inner_add_right, inner_smul_right, inner_smul_right, h3, h4, mul_zero, mul_zero, add_zero]
  have h5 : ∀ k, 0 < ⟪gramSchmidtNormed ℝ v k, (1 - b) • gramSchmidtNormed ℝ v k + b • v k⟫ := by
    intro k
    have h6 : 0 < ‖gramSchmidt ℝ v k‖ := norm_pos_iff.2 (gramSchmidt_ne_zero k hv)
    have h7 : ⟪gramSchmidtNormed ℝ v k, v k⟫ = ‖gramSchmidt ℝ v k‖ :=
      inner_gramSchmidtNormed_eq_norm v k
    have h8 : ⟪gramSchmidtNormed ℝ v k, gramSchmidtNormed ℝ v k⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, (gramSchmidtNormed_orthonormal hv).1 k, one_pow]
    rw [inner_add_right, inner_smul_right, inner_smul_right, h7, h8, mul_one]
    rcases h₁.eq_or_lt with rfl | h
    · simpa using h6
    · have := mul_nonneg h₀ h6.le
      linarith
  rw [Fintype.linearIndependent_iff]
  intro g hg
  by_contra h
  push Not at h
  obtain ⟨k, hk, hmax⟩ := (Set.toFinite {j | g j ≠ 0}).exists_maximal h
  have h6 := congrArg (fun w ↦ ⟪gramSchmidtNormed ℝ v k, w⟫) hg
  simp only [inner_sum, inner_smul_right _ _ (g _), inner_zero_right] at h6
  rw [Finset.sum_eq_single k] at h6
  · exact (mul_ne_zero hk (h5 k).ne') h6
  · intro j _ hj
    rcases lt_or_gt_of_ne hj with hj | hj
    · rw [h2 j k hj, mul_zero]
    · have h7 : g j = 0 := by
        by_contra h7
        exact absurd (hmax h7 hj.le) (not_le.2 hj)
      rw [h7, zero_mul]
  · simp

/-- **Families of frames over a sphere.** A continuous family of `r` linearly independent vectors of
`ℝᴺ` over `Sⁱ`, `i ≥ 1`, `i + r < N`, is homotopic to a constant family. -/
theorem exists_linearIndependent_homotopy {i : ℕ} (hi : i ≠ 0) (hN : i + r < N)
    {v : sphere (0 : EuclideanSpace ℝ (Fin (i + 1))) 1 → Fin r → EuclideanSpace ℝ (Fin N)}
    (hv : Continuous v) (hl : ∀ x, LinearIndependent ℝ (v x)) :
    ∃ H : sphere (0 : EuclideanSpace ℝ (Fin (i + 1))) 1 × ℝ → Fin r → EuclideanSpace ℝ (Fin N),
      Continuous H ∧ (∀ p, LinearIndependent ℝ (H p)) ∧ (∀ x y, H (x, 0) = H (y, 0)) ∧
        ∀ x, H (x, 1) = v x := by
  have : NeZero i := ⟨hi⟩
  have hg : ∀ j, Continuous fun x ↦ gramSchmidtNormed ℝ (v x) j := fun j ↦
    continuous_iff_continuousAt.2 fun x ↦ (continuousWithinAt_univ _ _).1
      (ContinuousWithinAt.gramSchmidtNormed (v := fun j x ↦ v x j) j
        (fun k _ ↦ ((continuous_apply k).comp hv).continuousWithinAt)
        ((hl x).linearIndepOn _))
  let g : C(sphere (0 : EuclideanSpace ℝ (Fin (i + 1))) 1, finiteOrthonormalFrame ℝ r N) :=
    ⟨fun x ↦ ⟨fun j ↦ (gramSchmidtNormed ℝ (v x) j).ofLp, gramSchmidtNormed_orthonormal (hl x)⟩,
      Continuous.subtype_mk (continuous_pi fun j ↦ (PiLp.continuous_ofLp 2 _).comp (hg j)) _⟩
  obtain ⟨y, ⟨K⟩⟩ := nullhomotopic_of_subsingleton_homotopyGroup (n := i) (by simp) g fun y ↦
    finiteOrthonormalFrame.subsingleton_homotopyGroup (by simpa using hN) y
  let a : ℝ → I := fun t ↦ projIcc 0 1 zero_le_one (1 - 2 * t)
  let b : ℝ → I := fun t ↦ projIcc 0 1 zero_le_one (2 * t - 1)
  have ha : Continuous a := continuous_projIcc.comp (by fun_prop)
  have hb : Continuous b := continuous_projIcc.comp (by fun_prop)
  have hK : ∀ j, Continuous fun p : sphere (0 : EuclideanSpace ℝ (Fin (i + 1))) 1 × ℝ ↦
      (WithLp.toLp 2 ((K (a p.2, p.1)).1 j) : EuclideanSpace ℝ (Fin N)) := fun j ↦
    (PiLp.continuous_toLp 2 _).comp ((continuous_apply j).comp (continuous_subtype_val.comp
      (K.continuous.comp ((ha.comp continuous_snd).prodMk continuous_fst))))
  refine ⟨fun p j ↦ (1 - (b p.2 : ℝ)) • WithLp.toLp 2 ((K (a p.2, p.1)).1 j) +
    (b p.2 : ℝ) • v p.1 j, continuous_pi fun j ↦ ?_, fun p ↦ ?_, fun x y ↦ ?_, fun x ↦ ?_⟩
  · have h1 : Continuous fun p : sphere (0 : EuclideanSpace ℝ (Fin (i + 1))) 1 × ℝ ↦
        (b p.2 : ℝ) := continuous_subtype_val.comp (hb.comp continuous_snd)
    exact ((continuous_const.sub h1).smul (hK j)).add
      (h1.smul ((continuous_apply j).comp (hv.comp continuous_fst)))
  · rcases le_total p.2 (1 / 2) with h | h
    · have h1 : b p.2 = 0 := projIcc_of_le_left _ (by linarith)
      simp only [h1, Icc.coe_zero, sub_zero, one_smul, zero_smul, add_zero]
      exact (K (a p.2, p.1)).2.linearIndependent
    · have h1 : a p.2 = 0 := projIcc_of_le_left _ (by linarith)
      simp only [h1, K.apply_zero]
      exact linearIndependent_gramSchmidt_segment (hl p.1) (b p.2).2.1 (b p.2).2.2
  · have h1 : a 0 = 1 := projIcc_of_right_le _ (by norm_num)
    have h2 : b 0 = 0 := projIcc_of_le_left _ (by norm_num)
    funext j
    simp only [h1, h2, K.apply_one, Icc.coe_zero, zero_smul]
    rfl
  · have h2 : b 1 = 1 := projIcc_of_right_le _ (by norm_num)
    funext j
    simp only [h2, Icc.coe_one, sub_self, zero_smul, one_smul, zero_add]

end GramSchmidt

section Lift

variable {U W : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- **Left inverses of a family of injective maps** form a continuous family. -/
theorem exists_continuous_leftInverse {Z : Type} [TopologicalSpace Z] {A : Z → U →L[ℝ] W}
    (hA : Continuous A) (hi : ∀ z, Injective (A z)) :
    ∃ P : Z → W →L[ℝ] U, Continuous P ∧ ∀ z, P z ∘L A z = .id ℝ U := by
  have h1 : ∀ z, IsUnit ((A z).adjoint ∘L A z) := by
    intro z
    have h2 : Injective ((A z).adjoint ∘L A z) := by
      rw [injective_iff_map_eq_zero]
      intro u hu
      have h3 : ⟪(A z).adjoint (A z u), u⟫ = 0 := by
        rw [show (A z).adjoint (A z u) = 0 from hu, inner_zero_left]
      rw [ContinuousLinearMap.adjoint_inner_left, inner_self_eq_zero] at h3
      exact (injective_iff_map_eq_zero _).1 (hi z) u h3
    exact ContinuousLinearMap.isUnit_iff_bijective.2
      ⟨h2, LinearMap.surjective_of_injective (f := ((A z).adjoint ∘L A z).toLinearMap) h2⟩
  have h2 : Continuous fun z ↦ (A z).adjoint :=
    (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := U) (F := W)).continuous.comp hA
  refine ⟨fun z ↦ Ring.inverse ((A z).adjoint ∘L A z) ∘L (A z).adjoint, ?_, fun z ↦ ?_⟩
  · refine Continuous.clm_comp (continuous_iff_continuousAt.2 fun z ↦ ?_) h2
    obtain ⟨w, hw⟩ := h1 z
    have h3 := NormedRing.inverse_continuousAt w
    rw [hw] at h3
    exact ContinuousAt.comp (f := fun z ↦ (A z).adjoint ∘L A z) h3 (h2.clm_comp hA).continuousAt
  · exact Ring.inverse_mul_cancel _ (h1 z)

/-- **Lifting a homotopy of injective maps.** A homotopy `A(x, t) : U → W`, `0 ≤ t ≤ 1`, of
injective linear maps over a compact space is given by a homotopy of automorphisms of `W`:
`A(x, 1) = G(x, 1) ∘ A(x, 0)` and `G(x, 0) = 1`. -/
theorem exists_isotopy_lift {K : Type} [TopologicalSpace K] [CompactSpace K]
    {A : K × ℝ → U →L[ℝ] W} (hA : Continuous A) (hi : ∀ z, Injective (A z)) :
    ∃ G : K × ℝ → W ≃ₗ[ℝ] W, IsContinuousFamily G ∧ (∀ x, G (x, 0) = .refl ℝ W) ∧
      ∀ x u, G (x, 1) (A (x, 0) u) = A (x, 1) u := by
  obtain ⟨P, hP, hPA⟩ := exists_continuous_leftInverse hA hi
  let g : K × ℝ × ℝ → W →L[ℝ] W := fun q ↦
    1 + (A (q.1, q.2.2) - A (q.1, q.2.1)) ∘L P (q.1, q.2.1)
  have hg : Continuous g := by
    have h1 : Continuous fun q : K × ℝ × ℝ ↦ A (q.1, q.2.2) := hA.comp (by fun_prop)
    have h2 : Continuous fun q : K × ℝ × ℝ ↦ A (q.1, q.2.1) := hA.comp (by fun_prop)
    have h3 : Continuous fun q : K × ℝ × ℝ ↦ P (q.1, q.2.1) := hP.comp (by fun_prop)
    exact continuous_const.add ((h1.sub h2).clm_comp h3)
  have hgA : ∀ x s t u, g (x, s, t) (A (x, s) u) = A (x, t) u := by
    intro x s t u
    have h1 : P (x, s) (A (x, s) u) = u := DFunLike.congr_fun (hPA (x, s)) u
    change A (x, s) u + (A (x, t) - A (x, s)) (P (x, s) (A (x, s) u)) = _
    rw [h1, sub_apply, add_sub_cancel]
  have hgd : ∀ x s, g (x, s, s) = 1 := by
    intro x s
    change 1 + (A (x, s) - A (x, s)) ∘L P (x, s) = 1
    rw [sub_self, ContinuousLinearMap.zero_comp, add_zero]
  -- a step length that is small enough for all points
  obtain ⟨δ, hδ, hu⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ x, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      |t - s| < δ → IsUnit (g (x, s, t)) := by
    let C : Set (K × ℝ × ℝ) := (univ ×ˢ (Icc 0 1 ×ˢ Icc 0 1)) ∩ g ⁻¹' {w | IsUnit w}ᶜ
    have hC : IsCompact C := (isCompact_univ.prod (isCompact_Icc.prod isCompact_Icc)).inter_right
      (Units.isOpen.isClosed_compl.preimage hg)
    rcases C.eq_empty_or_nonempty with h | h
    · refine ⟨1, one_pos, fun x s hs t ht _ ↦ ?_⟩
      by_contra h1
      exact h.le ⟨⟨trivial, hs, ht⟩, h1⟩
    · obtain ⟨q, hq, hmin⟩ := hC.exists_isMinOn h
        (f := fun q : K × ℝ × ℝ ↦ |q.2.2 - q.2.1|) (by fun_prop)
      refine ⟨|q.2.2 - q.2.1|, abs_pos.2 fun h0 ↦ hq.2 ?_, fun x s hs t ht hst ↦ ?_⟩
      · obtain ⟨x, s, t⟩ := q
        obtain rfl : t = s := sub_eq_zero.1 h0
        change IsUnit (g (x, t, t))
        rw [hgd]
        exact isUnit_one
      · by_contra h1
        exact absurd (hmin (show (x, s, t) ∈ C from ⟨⟨trivial, hs, ht⟩, h1⟩)) (not_le.2 hst)
  obtain ⟨n, hn⟩ := exists_nat_gt δ⁻¹
  have hn0 : (0 : ℝ) < n := (inv_pos.2 hδ).trans hn
  have hn1 : 1 / (n : ℝ) < δ := by
    rw [one_div]
    exact inv_lt_of_inv_lt₀ hδ hn
  let c : ℕ → ℝ → ℝ := fun j t ↦ max (min t (j / n)) 0
  have hc : ∀ j, Continuous (c j) := fun j ↦ by fun_prop
  have hc1 : ∀ j ≤ n, ∀ t, c j t ∈ Icc (0 : ℝ) 1 := fun j hj t ↦
    ⟨le_max_right _ _, max_le ((min_le_right _ _).trans
      ((div_le_one hn0).2 (by exact_mod_cast hj))) zero_le_one⟩
  have hc2 : ∀ j t, |c (j + 1) t - c j t| < δ := by
    intro j t
    refine lt_of_le_of_lt ?_ hn1
    have h1 : (j : ℝ) / n + 1 / n = ((j + 1 : ℕ) : ℝ) / n := by
      push_cast
      ring
    have h2 : |c (j + 1) t - c j t| ≤ |min t (((j + 1 : ℕ) : ℝ) / n) - min t ((j : ℝ) / n)| :=
      abs_max_sub_max_le_abs _ _ _
    refine h2.trans ((abs_min_sub_min_le_max _ _ _ _).trans ?_)
    rw [sub_self, abs_zero, ← h1, add_sub_cancel_left, abs_of_pos (by positivity)]
    exact max_le (by positivity) le_rfl
  -- composition of the steps
  have key : ∀ j ≤ n, ∃ G : K × ℝ → W ≃ₗ[ℝ] W, IsContinuousFamily G ∧
      (∀ x, G (x, 0) = .refl ℝ W) ∧ ∀ x t u, G (x, t) (A (x, 0) u) = A (x, c j t) u := by
    intro j
    induction j with
    | zero =>
      refine fun _ ↦ ⟨fun _ ↦ .refl ℝ W, continuous_snd, fun _ ↦ rfl, fun x t u ↦ ?_⟩
      have h1 : c 0 t = 0 := by simp [c]
      rw [h1]
      rfl
    | succ j ih =>
      intro hj
      obtain ⟨G, hG, hG0, hGA⟩ := ih (by omega)
      have hbij : ∀ q : K × ℝ, Bijective (g (q.1, c j q.2, c (j + 1) q.2)).toLinearMap := fun q ↦
        ContinuousLinearMap.isUnit_iff_bijective.1 (hu _ _ (hc1 _ (by omega) _) _ (hc1 _ hj _)
          (hc2 _ _))
      have hstep : IsContinuousFamily fun q : K × ℝ ↦ LinearEquiv.ofBijective _ (hbij q) := by
        have h1 : Continuous fun q : K × ℝ ↦ g (q.1, c j q.2, c (j + 1) q.2) :=
          hg.comp (continuous_fst.prodMk (((hc _).comp continuous_snd).prodMk
            ((hc _).comp continuous_snd)))
        exact (h1.comp continuous_fst).clm_apply continuous_snd
      refine ⟨_, hG.trans hstep, fun x ↦ ?_, fun x t u ↦ ?_⟩
      · refine LinearEquiv.ext fun w ↦ ?_
        have h1 : ∀ j, c j 0 = 0 := fun j ↦
          max_eq_right (min_le_left _ _)
        change g (x, c j 0, c (j + 1) 0) (G (x, 0) w) = w
        rw [h1, h1, hgd, hG0]
        rfl
      · change g (x, c j t, c (j + 1) t) (G (x, t) (A (x, 0) u)) = _
        rw [hGA, hgA]
  obtain ⟨G, h1, h2, h3⟩ := key n le_rfl
  refine ⟨G, h1, h2, fun x u ↦ ?_⟩
  have h4 : c n 1 = 1 := by simp [c, div_self hn0.ne']
  rw [h3, h4]

end Lift

/-- A family of injective linear maps `U → W` over `Sⁱ`, `i ≥ 1`, `i + dim U < dim W`, is homotopic
to a constant family through injective maps. -/
theorem exists_injective_homotopy {i r N : ℕ} (hi : i ≠ 0) (hN : i + r < N)
    {A : sphere (0 : EuclideanSpace ℝ (Fin (i + 1))) 1 →
      EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin N)}
    (hA : Continuous A) (hinj : ∀ x, Injective (A x)) :
    ∃ D : sphere (0 : EuclideanSpace ℝ (Fin (i + 1))) 1 × ℝ →
      EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin N),
      Continuous D ∧ (∀ p, Injective (D p)) ∧ (∀ x y, D (x, 0) = D (y, 0)) ∧
        ∀ x, D (x, 1) = A x := by
  let b := (EuclideanSpace.basisFun (Fin r) ℝ).toBasis
  obtain ⟨H, hH, hl, h₀, h₁⟩ := exists_linearIndependent_homotopy hi hN
    (v := fun x j ↦ A x (b j)) (continuous_pi fun j ↦ hA.clm_apply continuous_const)
    fun x ↦ b.linearIndependent.map' (A x).toLinearMap (LinearMap.ker_eq_bot.2 (hinj x))
  refine ⟨fun p ↦ (b.constr ℝ (H p)).toContinuousLinearMap, continuous_clm_apply.2 fun u ↦ ?_,
    fun p ↦ ?_, fun x y ↦ ?_, fun x ↦ ?_⟩
  · have h2 : ∀ p, b.constr ℝ (H p) u = ∑ j, b.repr u j • H p j := fun p ↦
      b.constr_apply_fintype ℝ _ u
    change Continuous fun p ↦ b.constr ℝ (H p) u
    simp only [h2]
    refine continuous_finsetSum _ fun j _ ↦ ?_
    have h3 : Continuous fun p ↦ H p j := (continuous_apply j).comp hH
    exact h3.const_smul (b.repr u j)
  · refine (injective_iff_map_eq_zero (b.constr ℝ (H p))).2 fun u hu ↦ ?_
    rw [b.constr_apply_fintype ℝ] at hu
    exact b.equivFun.map_eq_zero_iff.1 (funext (Fintype.linearIndependent_iff.1 (hl p) _ hu))
  · exact congrArg (fun v ↦ (b.constr ℝ v).toContinuousLinearMap) (h₀ x y)
  · refine ContinuousLinearMap.coe_injective ?_
    change b.constr ℝ (H (x, 1)) = _
    rw [h₁]
    exact b.constr_self ℝ (A x).toLinearMap

/-- An injective linear map `U → W` is the restriction of an isomorphism `U ⊕ B → W`. -/
theorem exists_linearEquiv_extension {U B W : Type} [AddCommGroup U] [Module ℝ U]
    [AddCommGroup B] [Module ℝ B] [FiniteDimensional ℝ B]
    [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    (hB : finrank ℝ U + finrank ℝ B = finrank ℝ W) {j : U →ₗ[ℝ] W} (hj : Injective j) :
    ∃ L : (U × B) ≃ₗ[ℝ] W, ∀ u, L (u, 0) = j u := by
  obtain ⟨C, hC⟩ := (LinearMap.range j).exists_isCompl
  have h1 := Submodule.finrank_add_eq_of_isCompl hC
  rw [LinearMap.finrank_range_of_inj hj] at h1
  let β : B ≃ₗ[ℝ] C := .ofFinrankEq _ _ (by omega)
  refine ⟨((LinearEquiv.ofInjective j hj).prodCongr β).trans (Submodule.prodEquivOfIsCompl _ _ hC),
    fun u ↦ ?_⟩
  simp

/-- **Extension of a family of injective maps over a sphere.** A continuous family
`A(x) : U → W` of injective linear maps over `Sⁱ`, `i ≥ 1`, `i + dim U < dim W`, is the restriction
of a family of isomorphisms `U ⊕ B → W`, `dim B = dim W - dim U`, that is homotopic to a constant
family. -/
theorem exists_family_extension {U B W : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [FiniteDimensional ℝ U] [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] {i : ℕ} (hi : i ≠ 0)
    (hU : i + finrank ℝ U < finrank ℝ W) (hB : finrank ℝ U + finrank ℝ B = finrank ℝ W)
    {A : sphere (0 : EuclideanSpace ℝ (Fin (i + 1))) 1 → U →ₗ[ℝ] W}
    (hA : Continuous fun p : sphere (0 : EuclideanSpace ℝ (Fin (i + 1))) 1 × U ↦ A p.1 p.2)
    (hinj : ∀ x, Injective (A x)) :
    ∃ Λ : sphere (0 : EuclideanSpace ℝ (Fin (i + 1))) 1 × ℝ → (U × B) ≃ₗ[ℝ] W,
      IsContinuousFamily Λ ∧ (∀ x y, Λ (x, 0) = Λ (y, 0)) ∧ ∀ x u, Λ (x, 1) (u, 0) = A x u := by
  let e : W ≃L[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ W)) := .ofFinrankEq (by simp)
  let d : U ≃L[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ U)) := .ofFinrankEq (by simp)
  obtain ⟨D, hD, hDi, h₀, h₁⟩ := exists_injective_homotopy hi hU
    (A := fun x ↦ (e : W →L[ℝ] _) ∘L (A x).toContinuousLinearMap ∘L
      (d.symm : EuclideanSpace ℝ (Fin (finrank ℝ U)) →L[ℝ] U))
    (continuous_clm_apply.2 fun u ↦ e.continuous.comp
      (hA.comp (continuous_id.prodMk continuous_const)))
    fun x ↦ e.injective.comp ((hinj x).comp d.symm.injective)
  obtain ⟨G, hG, hG0, hG1⟩ := exists_isotopy_lift hD hDi
  let x₀ : sphere (0 : EuclideanSpace ℝ (Fin (i + 1))) 1 :=
    ⟨EuclideanSpace.single 0 1, by simp⟩
  obtain ⟨L, hL⟩ := exists_linearEquiv_extension (B := B) hB
    (j := e.symm.toLinearEquiv.toLinearMap ∘ₗ (D (x₀, 0)).toLinearMap ∘ₗ
      d.toLinearEquiv.toLinearMap)
    (e.symm.injective.comp ((hDi _).comp d.injective))
  refine ⟨fun p ↦ L.trans (e.toLinearEquiv.trans ((G p).trans e.symm.toLinearEquiv)), ?_,
    fun x y ↦ ?_, fun x u ↦ ?_⟩
  · have h1 : Continuous L := L.toLinearMap.continuous_of_finiteDimensional
    have h2 : Continuous fun q : (sphere (0 : EuclideanSpace ℝ (Fin (i + 1))) 1 × ℝ) ×
        EuclideanSpace ℝ (Fin (finrank ℝ W)) ↦ G q.1 q.2 := hG
    exact e.symm.continuous.comp (h2.comp (continuous_fst.prodMk
      (e.continuous.comp (h1.comp continuous_snd))))
  · simp only [hG0]
  · change e.symm (G (x, 1) (e (L (u, 0)))) = A x u
    rw [hL]
    change e.symm (G (x, 1) (e (e.symm (D (x₀, 0) (d u))))) = A x u
    rw [e.apply_symm_apply, h₀ x₀ x, hG1, h₁]
    change e.symm (e (A x (d.symm (d u)))) = A x u
    rw [e.symm_apply_apply, d.symm_apply_apply]

end TopComb.FramedSurgery
