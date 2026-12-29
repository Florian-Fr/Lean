module

public import SymRestr.RealSubspaces.Equations
public import SymRestr.Lib.SignedCount.Main

/-!
# From zeros on products of spheres to zero subspaces

Let `f₁, …, fₘ` be real forms of odd degrees on `ℝⁿ`, all of whose zero subspaces of dimension `2s`
are nondegenerate. We consider the system of the equations `fᵢ ∘ X = 0` in the coordinates
`z_j = (X e_j - i X (i e_j)) / √2`, together with equations `G = 0` which imply that `X` is an
isometry and which fix the images `X (ℂ e_j)` of the coordinate lines, for every zero subspace
`V = X (ℂˢ)`. Then every zero subspace `V` belongs to `2ˢ` orbits of zeros, one for every choice of
the orientations of the planes `X (ℂ e_j)`, and the signs of these zeros agree. So the count of the
zeros of the system gives the signed count of the zero subspaces.

* `SymRestr.PlaneEquations f G`: the assumptions on the equations `G`;
* `SymRestr.PlaneEquations.sum_subspaceSign`: the signed count as a coefficient.
-/

@[expose] public section

noncomputable section

open Set Topology Module ComplexConjugate

namespace SymRestr

local notation "𝔼" n => EuclideanSpace ℂ (Fin n)
local notation "ℝ^" n => EuclideanSpace ℝ (Fin n)

variable {s n t m : ℕ} {d : Fin m → ℕ}

/-! ### Isometries of `ℂˢ` that preserve the coordinate lines -/

theorem conjIsometry_coordVec (κ : Fin s → Bool) (j : Fin s) (c : ℂ) :
    conjIsometry κ (coordVec j c) = coordVec j (if κ j then conj c else c) := by
  refine PiLp.ext fun i => ?_
  rw [conjIsometry_apply]
  by_cases h : i = j
  · subst h
    simp
  · simp [h]

/-- An isometry of `ℂˢ` that maps every coordinate line to itself is a rotation of the coordinates
followed by the conjugation of some of them. -/
theorem exists_conj_rotation (a : CSpace s ≃ₗᵢ[ℝ] CSpace s)
    (h : ∀ j c, ∃ c', a (coordVec j c) = coordVec j c') :
    ∃ (κ : Fin s → Bool) (c : Fin s → Circle), ∀ u, a u = conjIsometry κ (torusRotation s c u) := by
  have h1 (j : Fin s) : ∃ (k : Bool) (c : Circle), ∀ x, a (coordVec j x) =
      coordVec j (if k then conj (c * x) else c * x) := by
    let L : ℂ →ₗᵢ[ℝ] ℂ :=
      { toFun := fun x => a (coordVec j x) j
        map_add' := fun x y => by
          rw [show (coordVec j (x + y) : CSpace s) = coordVec j x + coordVec j y from
            PiLp.single_add .., map_add]
          rfl
        map_smul' := fun r x => by
          have h2 : (coordVec j (r • x) : CSpace s) = r • coordVec j x := by
            refine PiLp.ext fun i => ?_
            by_cases h : i = j
            · subst h
              simp
            · simp [h]
          rw [h2, map_smul]
          rfl
        norm_map' := fun x => by
          obtain ⟨c', hc⟩ := h j x
          have h2 := a.norm_map (coordVec j x)
          rw [hc, norm_coordVec, norm_coordVec] at h2
          change ‖a (coordVec j x) j‖ = ‖x‖
          rw [hc, ← h2]
          simp }
    have hL (x : ℂ) : a (coordVec j x) = coordVec j (L x) := by
      obtain ⟨c', hc⟩ := h j x
      change _ = coordVec j (a (coordVec j x) j)
      rw [hc]
      simp
    obtain ⟨c, hc⟩ := linear_isometry_complex (L.toLinearIsometryEquiv rfl)
    have hL' (x : ℂ) : L x = L.toLinearIsometryEquiv rfl x := rfl
    rcases hc with hc | hc
    · exact ⟨false, c, fun x => by rw [hL, hL', hc]; simp⟩
    · refine ⟨true, c⁻¹, fun x => ?_⟩
      rw [hL, hL', hc]
      simp only [LinearIsometryEquiv.trans_apply, rotation_apply, Complex.conjLIE_apply, ite_true,
        map_mul, ← Circle.coe_inv_eq_conj, inv_inv]
  choose κ c hκ using h1
  refine ⟨κ, c, fun u => ?_⟩
  conv_lhs => rw [← sum_coordVec u]
  conv_rhs => rw [← sum_coordVec u]
  simp only [map_sum]
  exact Finset.sum_congr rfl fun j _ => by
    rw [hκ, torusRotation_coordVec, conjIsometry_coordVec]

/-- The conjugated coordinates are determined up to rotations. -/
theorem conjIsometry_injective {κ κ' : Fin s → Bool} {c : Fin s → Circle}
    (h : ∀ u, conjIsometry κ (torusRotation s c u) = conjIsometry κ' u) : κ = κ' := by
  funext j
  have h1 (x : ℂ) : (if κ j then conj (c j * x) else c j * x) = if κ' j then conj x else x := by
    have h2 := congrArg (fun v : CSpace s => v j) (h (coordVec j x))
    simpa [torusRotation_coordVec, conjIsometry_coordVec] using h2
  have h2 := h1 1
  have h3 := h1 Complex.I
  have h4 : Complex.I ≠ -Complex.I := by
    intro h
    have := congrArg Complex.im h
    norm_num at this
  cases hκ : κ j <;> cases hκ' : κ' j <;>
    simp only [hκ, hκ', Bool.false_eq_true, ite_true, ite_false,
    mul_one, map_one, map_mul, Complex.conj_I] at h2 h3 ⊢
  · rw [h2, one_mul] at h3
    exact absurd h3 h4
  · rw [h2, one_mul] at h3
    exact absurd h3.symm h4

/-! ### The count -/

variable {κ : Type*} [Fintype κ] {w : κ → Fin s → ℤ}

/-- **Equations for planes.** The map `G` is equivariant with the weights `w` and differentiable.
Its zeros in the product of the spheres come from isometries `X : ℂˢ → ℝⁿ`. For every zero subspace
`V` of the forms `fᵢ` there is an isometry `X₀` onto `V` such that `G` vanishes at an isometry `X`
onto `V` if and only if `X (ℂ e_j) = X₀ (ℂ e_j)` for all `j`. The derivative of `G` together with
the functionals `⟨z_j, ·⟩` has positive determinant in the directions of `(V ⊗ ℂ)ˢ`. -/
structure PlaneEquations (w : κ → Fin s → ℤ) (f : ∀ i, Form (ℝ^n) (d i))
    (G : (Fin s → EuclideanSpace ℂ (Fin n)) → κ → ℂ) : Prop where
  equivariant : IsTorusEquivariant w G
  differentiable : Differentiable ℝ G
  exists_isometry : ∀ z ∈ unitSpheres (Fin s) n, G z = 0 →
    ∃ X : CSpace s →ₗᵢ[ℝ] ℝ^n, frameVec X = z
  exists_lines : ∀ V ∈ realZeroSubspaces (2 * s) f, ∃ X₀ : CSpace s →ₗᵢ[ℝ] ℝ^n,
    LinearMap.range X₀.toLinearMap = V ∧
      ∀ X : CSpace s →ₗᵢ[ℝ] ℝ^n, LinearMap.range X.toLinearMap = V →
        (G (frameVec X) = 0 ↔ ∀ j c, ∃ c', X (coordVec j c) = X₀ (coordVec j c'))
  orientSign_eq : ∀ X : CSpace s →ₗᵢ[ℝ] ℝ^n,
    LinearMap.range X.toLinearMap ∈ realZeroSubspaces (2 * s) f → G (frameVec X) = 0 →
    ∀ Z : (ℝ^(2 * s)) →ₗᵢ[ℝ] ℝ^n,
      LinearMap.range Z.toLinearMap = LinearMap.range X.toLinearMap →
        orientSign (tangentMap (fderiv ℝ G (frameVec X)).toLinearMap (frameVec X) Z) = 1

namespace PlaneEquations

variable {f : ∀ i, Form (ℝ^n) (d i)} {G : (Fin s → EuclideanSpace ℂ (Fin n)) → κ → ℂ}

/-- The sign of a zero of the system. -/
theorem zeroSign_eq (H : PlaneEquations w f G) (hs : HasFrameSign d s t) (hn : n = t + 2 * s)
    (ht : Fintype.card (Σ i, WeightIndex s (d i)) = s * t)
    (hκ : Fintype.card κ + s = s * (2 * s))
    (Φ : (∀ i, Form (CSpace s) (d i)) ≃ₗ[ℝ] (CSpace s →L[ℝ] ℝ^t))
    {X : CSpace s →ₗᵢ[ℝ] ℝ^n} (hX : LinearMap.range X.toLinearMap ∈ realZeroSubspaces (2 * s) f)
    (hG : G (frameVec X) = 0) :
    zeroSign (system f G) (frameVec X) =
      referenceSign hs.1 Φ * subspaceSign Φ f (LinearMap.range X.toLinearMap) := by
  obtain ⟨Z, Y, hZ⟩ := exists_isAdaptedFrame (U := ℝ^(2 * s)) (W := ℝ^t)
    (V := LinearMap.range X.toLinearMap) (by simpa using hX.1) (by simp [hn, add_comm])
  have hX' := hX
  rw [← finrank_cspace s] at hX'
  rw [zeroSign_system hs.1 hn ht hκ Φ (comp_eq_zero_iff.2 hX')
    (H.differentiable (frameVec X)).hasFDerivAt hZ, H.orientSign_eq X hX hG Z hZ.1, mul_one,
    subspaceSign_eq (by simpa using hs) (finrank_cspace s) Φ f (X := X) (Y := Y) ⟨rfl, hZ.2⟩]

theorem isNondegenerateZero (H : PlaneEquations w f G) (hs : HasFrameSign d s t)
    (hn : n = t + 2 * s) (hn1 : 1 ≤ n) (ht : Fintype.card (Σ i, WeightIndex s (d i)) = s * t)
    (hκ : Fintype.card κ + s = s * (2 * s))
    (Φ : (∀ i, Form (CSpace s) (d i)) ≃ₗ[ℝ] (CSpace s →L[ℝ] ℝ^t))
    (hnd : ∀ V ∈ realZeroSubspaces (2 * s) f, IsNondegenerateOn (𝕜 := ℝ) (formMap f) V)
    (hcard : Fintype.card ((Σ i, WeightIndex s (d i)) ⊕ κ) = Fintype.card (Fin s) * (n - 1))
    {X : CSpace s →ₗᵢ[ℝ] ℝ^n} (h0 : system f G (frameVec X) = 0) :
    IsNondegenerateZero (system f G) (frameVec X) := by
  have hf : formEquation f (frameVec X) = 0 := funext fun l => congrFun h0 (.inl l)
  have hG : G (frameVec X) = 0 := funext fun l => congrFun h0 (.inr l)
  rw [formEquation_eq_zero_iff hs.1, frameMap_frameVec, comp_eq_zero_iff, finrank_cspace] at hf
  refine ⟨h0, (orientSign_ne_zero_iff (finrank_source hn1 hcard)).1 ?_⟩
  change zeroSign _ _ ≠ 0
  rw [H.zeroSign_eq hs hn ht hκ Φ hf hG]
  obtain ⟨X', Y, hY⟩ := exists_isAdaptedFrame (U := CSpace s) (W := ℝ^t)
    (V := LinearMap.range X.toLinearMap) (by rw [finrank_cspace]; exact hf.1)
      (by rw [finrank_cspace]; simp [hn, add_comm])
  rw [subspaceSign_eq (by simpa using hs) (finrank_cspace s) Φ f hY]
  have h1 := frameSign_eq_one_or_neg_one Φ
    ((isNondegenerateOn_iff_bijective Φ hf.2 hY).1 (hnd _ hf))
  rcases referenceSign_eq_one_or_neg_one hs.1 ht Φ with h | h <;> rcases h1 with h1 | h1 <;>
    rw [h, h1] <;> norm_num

/-- **The signed count of the zero subspaces.** If all zero subspaces of dimension `2s` are
nondegenerate, then `2ˢ` times their signed number is, up to a sign which depends only on `Φ`, the
coefficient of `∏_j x_j^{n-1}` in the product of the linear forms of all weights. -/
theorem sum_subspaceSign (H : PlaneEquations w f G) (hs : HasFrameSign d s t)
    (hn : n = t + 2 * s) (hn1 : 1 ≤ n) (ht : Fintype.card (Σ i, WeightIndex s (d i)) = s * t)
    (hκ : Fintype.card κ + s = s * (2 * s))
    (Φ : (∀ i, Form (CSpace s) (d i)) ≃ₗ[ℝ] (CSpace s →L[ℝ] ℝ^t))
    (hnd : ∀ V ∈ realZeroSubspaces (2 * s) f, IsNondegenerateOn (𝕜 := ℝ) (formMap f) V)
    (hfin : (realZeroSubspaces (2 * s) f).Finite) {μ : Fin s →₀ ℕ} (hμ : ∀ j, μ j = n - 1) :
    ((referenceSign hs.1 Φ * (2 ^ s * ∑ V ∈ hfin.toFinset, subspaceSign Φ f V) : ℤ) : ℚ) =
      ((∏ l : Σ i, WeightIndex s (d i), ∑ j, (weight l.2.1 j : ℚ) • MvPolynomial.X j) *
        ∏ q, ∑ j, (w q j : ℚ) • MvPolynomial.X j : MvPolynomial (Fin s) ℚ).coeff μ := by
  classical
  have hcard : Fintype.card ((Σ i, WeightIndex s (d i)) ⊕ κ) =
      Fintype.card (Fin s) * (n - 1) := by
    rw [Fintype.card_sum, ht, Fintype.card_fin]
    have h1 : n - 1 + 1 = t + 2 * s := by omega
    have h2 : s * (n - 1) + s = s * t + s * (2 * s) := by
      rw [← mul_add, ← h1]
      ring
    omega
  let W : (Σ i, WeightIndex s (d i)) ⊕ κ → Fin s → ℤ := Sum.elim (fun l => weight l.2.1) w
  have hF : IsTorusEquivariant W (system f G) := fun c z hz l => by
    rcases l with l | q
    · exact formEquation_smul f c z l
    · exact H.equivariant c z hz q
  have hdF : Differentiable ℝ (system f G) := fun z => differentiableAt_pi.2 fun l => by
    rcases l with l | q
    · exact differentiableAt_pi.1 (hasFDerivAt_formEquation hs.1 f z).differentiableAt l
    · exact differentiableAt_pi.1 (H.differentiable z) q
  have hzero {X : CSpace s →ₗᵢ[ℝ] ℝ^n} : system f G (frameVec X) = 0 ↔
      LinearMap.range X.toLinearMap ∈ realZeroSubspaces (2 * s) f ∧ G (frameVec X) = 0 := by
    have h1 : formEquation f (frameVec X) = 0 ↔
        LinearMap.range X.toLinearMap ∈ realZeroSubspaces (2 * s) f := by
      rw [formEquation_eq_zero_iff hs.1, frameMap_frameVec, comp_eq_zero_iff, finrank_cspace]
    rw [← h1]
    exact ⟨fun h => ⟨funext fun l => congrFun h (.inl l), funext fun l => congrFun h (.inr l)⟩,
      fun h => funext fun l => by rcases l with l | l; exacts [congrFun h.1 l, congrFun h.2 l]⟩
  have h0 : ∀ z ∈ unitSpheres (Fin s) n, system f G z = 0 → IsNondegenerateZero (system f G) z := by
    intro z hz h
    obtain ⟨X, rfl⟩ := H.exists_isometry z hz (funext fun l => congrFun h (.inr l))
    exact H.isNondegenerateZero hs hn hn1 ht hκ Φ hnd hcard h
  have : Nonempty (CSpace s →ₗᵢ[ℝ] ℝ^n) := by
    obtain ⟨b⟩ := exists_isometry_euclidean (n := 2 * s) (p := n) (by omega)
    exact ⟨b.comp (LinearIsometryEquiv.toLinearIsometry ((stdOrthonormalBasis ℝ (CSpace s)).equiv
      (stdOrthonormalBasis ℝ (ℝ^(2 * s))) (finCongr (by simp [finrank_cspace]))))⟩
  choose! X₀ hX₀ hlines using H.exists_lines
  -- the zeros for the subspace `V`
  let Xc (p : Submodule ℝ (ℝ^n) × (Fin s → Bool)) : CSpace s →ₗᵢ[ℝ] ℝ^n :=
    (X₀ p.1).comp (conjIsometry p.2).toLinearIsometry
  have hXr (p) (hp : p.1 ∈ realZeroSubspaces (2 * s) f) :
      LinearMap.range (Xc p).toLinearMap = p.1 := by
    rw [← hX₀ p.1 hp]
    exact LinearMap.range_comp_of_range_eq_top _
      (LinearMap.range_eq_top.2 (conjIsometry p.2).surjective)
  have hXG (p) (hp : p.1 ∈ realZeroSubspaces (2 * s) f) : G (frameVec (Xc p)) = 0 :=
    (hlines p.1 hp _ (hXr p hp)).2 fun j c => ⟨_, congrArg (X₀ p.1) (conjIsometry_coordVec _ _ _)⟩
  have key (p p') (hp : p.1 ∈ realZeroSubspaces (2 * s) f)
      (hp' : p'.1 ∈ realZeroSubspaces (2 * s) f) (c : Fin s → Circle)
      (h : c • frameVec (Xc p) = frameVec (Xc p')) : p = p' := by
    rw [← frameVec_comp_rotation] at h
    have h1 := frameVec_injective h
    have h2 : p.1 = p'.1 := by
      rw [← hXr p hp, ← hXr p' hp', ← h1]
      exact (LinearMap.range_comp_of_range_eq_top _
        (LinearMap.range_eq_top.2 (torusRotation s c).surjective)).symm
    obtain ⟨V, κ⟩ := p
    obtain ⟨V', κ'⟩ := p'
    obtain rfl : V = V' := h2
    rw [conjIsometry_injective (κ := κ) (κ' := κ') fun u =>
      (X₀ V).injective (DFunLike.congr_fun h1 u)]
  let P := hfin.toFinset ×ˢ (Finset.univ : Finset (Fin s → Bool))
  have hP {p} : p ∈ P ↔ p.1 ∈ realZeroSubspaces (2 * s) f := by simp [P]
  let R := P.image fun p => frameVec (Xc p)
  have hR : IsZeroTransversal (system f G) R := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro z hz
      obtain ⟨p, _, rfl⟩ := Finset.mem_image.1 hz
      exact frameVec_mem_unitSpheres _
    · intro z hz
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hz
      exact hzero.2 ⟨by rw [hXr p (hP.1 hp)]; exact hP.1 hp, hXG p (hP.1 hp)⟩
    · intro z hz h
      obtain ⟨X, rfl⟩ := H.exists_isometry z hz (funext fun l => congrFun h (.inr l))
      obtain ⟨hV, hG⟩ := hzero.1 h
      obtain ⟨a, ha⟩ := exists_isometryEquiv_of_range_eq (X := X₀ (LinearMap.range X.toLinearMap))
        (X' := X) (hX₀ _ hV).symm
      have h1 := (hlines _ hV X rfl).1 hG
      obtain ⟨κ, c, hc⟩ := exists_conj_rotation a fun j x => by
        obtain ⟨x', hx⟩ := h1 j x
        exact ⟨x', (X₀ _).injective ((DFunLike.congr_fun ha (coordVec j x)).symm.trans hx)⟩
      have h2 : X = (Xc (LinearMap.range X.toLinearMap, κ)).comp
          (torusRotation s c).toLinearIsometry := LinearIsometry.ext fun u =>
        (DFunLike.congr_fun ha u).trans (congrArg (X₀ _) (hc u))
      refine ⟨c⁻¹, Finset.mem_image.2 ⟨(LinearMap.range X.toLinearMap, κ), hP.2 hV, ?_⟩⟩
      have h3 := congrArg frameVec h2
      rw [frameVec_comp_rotation] at h3
      rw [h3, inv_smul_smul]
    · intro z hz c hc
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hz
      obtain ⟨p', hp', h⟩ := Finset.mem_image.1 hc
      rw [← h, key p p' (hP.1 hp) (hP.1 hp') c h.symm]
  have hsum : ∑ z ∈ R, zeroSign (system f G) z =
      referenceSign hs.1 Φ * (2 ^ s * ∑ V ∈ hfin.toFinset, subspaceSign Φ f V) := by
    rw [Finset.sum_image fun p hp p' hp' h => key p p' (hP.1 hp) (hP.1 hp') 1 (by
      rw [one_smul]; exact h), Finset.sum_product, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun V hV => ?_
    rw [Set.Finite.mem_toFinset] at hV
    have h1 (κ : Fin s → Bool) : zeroSign (system f G) (frameVec (Xc (V, κ))) =
        referenceSign hs.1 Φ * subspaceSign Φ f V := by
      have h2 := hXr (V, κ) hV
      rw [H.zeroSign_eq hs hn ht hκ Φ (h2.symm ▸ hV) (hXG _ hV), h2]
    rw [Finset.sum_congr rfl fun κ _ => h1 κ]
    simp
    ring
  rw [← hsum, sum_zeroSign_eq_coeff_cast ℚ hn1 hcard hF (fun z _ => hdF z) h0 hR hμ,
    Fintype.prod_sum_type]
  rfl

end PlaneEquations

end SymRestr
