module

public import TopComb.NormalFieldCuts.AdaptedExtensions
public import TopComb.NormalFieldCuts.FieldExtensions

/-!
# Transverse fields that join two normal fields in a collar

Let `W` be a compact manifold with the boundary `M` and a smooth involution, and let `ξ` and `ξ'` be
normal fields on the fixed set in `M` without zeros. There are transverse extensions `ζ` of `ξ` and
`ζ'` of `ξ'` to `W` that agree outside of a collar `M × [0, s)`, such that `ζ` has no zeros in
`M × [0, s]` (`TopComb.NormalFieldCuts.exists_joined_extensions`). The zeros of `ζ'` are the zeros
of `ζ` and zeros in the open collar.

The tool is a perturbation of a normal field on the set `{χ ≠ 0}` for a smooth function `χ`
(`TopComb.NormalFieldCuts.IsInterior.exists_transverse_perturbation`).
-/

@[expose] public section

noncomputable section

open Set Filter Topology Manifold Module TauCeti TopComb.OddFunctionTubes

open scoped ContDiff InnerProductSpace

namespace TopComb.NormalFieldCuts

section Local

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

variable (I) in
/-- **Transversality at a point** `y` of the fixed set: the derivative of `ξ` maps the tangent space
of the fixed set at `y` onto its normal space. -/
def IsTransverseAt [IsManifold I ∞ M] (T : M → M) (ξ : ∀ x : M, TangentSpace I x) (y : M) : Prop :=
  ∀ w : TangentSpace I y, (mfderiv I I T y w : E) = -(w : E) →
    ∃ v : TangentSpace I y, (mfderiv I I T y v : E) = v ∧ fieldDeriv I ξ y v = w

/-- Transversality at a point depends only on the field near the point. -/
theorem IsTransverseAt.congr [IsManifold I ∞ M] {T : M → M} {ξ ξ' : ∀ x : M, TangentSpace I x}
    {y : M} (h : IsTransverseAt I T ξ y) (he : ∀ᶠ x in 𝓝 y, ξ x = ξ' x) :
    IsTransverseAt I T ξ' y := by
  have h1 : fieldDeriv I ξ y = fieldDeriv I ξ' y := Filter.EventuallyEq.mvfderiv_eq (by
    filter_upwards [he] with x hx
    rw [hx])
  intro w hw
  obtain ⟨v, hv, hvw⟩ := h w hw
  exact ⟨v, hv, h1 ▸ hvw⟩

end Local

variable {m : ℕ} {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (m + 1)) W]
  [IsManifold (𝓡∂ (m + 1)) ∞ W] {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) X] {T : W → W} {S : X → X} {e : X → W}

/-- Transversality at a point of the interior. -/
theorem IsInterior.isTransverseAt [IsManifold (𝓡 (m + 1)) ∞ X] (hX : IsInterior m T S e)
    (hsm : ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ T)
    {ξ₁ : ∀ x : W, TangentSpace (𝓡∂ (m + 1)) x} {η : ∀ x : X, TangentSpace (𝓡 (m + 1)) x}
    (hξ : IsNormalField (𝓡∂ (m + 1)) T ξ₁) (hη : IsNormalField (𝓡 (m + 1)) S η)
    (hr : ∀ x, mfderiv (𝓡 (m + 1)) (𝓡∂ (m + 1)) e x (η x) = ξ₁ (e x)) {x : X}
    (hx : x ∈ zeroSet (𝓡 (m + 1)) S η) (ht : IsTransverseAt (𝓡 (m + 1)) S η x) :
    IsTransverseAt (𝓡∂ (m + 1)) T ξ₁ (e x) := by
  intro w hw
  obtain ⟨w, rfl⟩ := (hX.bijective_mfderiv x).2 w
  obtain ⟨v, hv, hvw⟩ := ht w ((hX.bijective_mfderiv x).1
    ((hX.mfderiv_invol hsm hx.1 w).trans (hw.trans
      (map_neg (mfderiv (𝓡 (m + 1)) (𝓡∂ (m + 1)) e x) w).symm)))
  refine ⟨mfderiv (𝓡 (m + 1)) (𝓡∂ (m + 1)) e x v, ?_, ?_⟩
  · refine (hX.mfderiv_invol hsm hx.1 v).symm.trans ?_
    exact congrArg (mfderiv (𝓡 (m + 1)) (𝓡∂ (m + 1)) e x) hv
  · refine (fieldDeriv_related (hX.contMDiff x) (hη.contMDiff x) (hξ.contMDiff _)
      (.of_forall hr) hx.2 v).symm.trans ?_
    exact congrArg (mfderiv (𝓡 (m + 1)) (𝓡∂ (m + 1)) e x) hvw

variable {n : ℕ} {θ : W → DoubleSpace n}

/-- **Transverse perturbations.** Let the normal field be the tangential part of an anti-invariant
map `h` to a Euclidean space, and `χ` a smooth function. There is an anti-invariant vector `a` such
that the tangential part of `h + χ a` is transverse at its zeros on the fixed set in the interior
at which `χ` is not zero. -/
theorem IsInterior.exists_transverse_perturbation [IsManifold (𝓡 (m + 1)) ∞ X] [T2Space X]
    [SecondCountableTopology X] (hX : IsInterior m T S e)
    (hsm : ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ T)
    (hθ : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, DoubleSpace n) ∞ θ)
    (hθi : ∀ x, Function.Injective (mvfderiv (𝓡∂ (m + 1)) θ x))
    (hθT : ∀ x, θ (T x) = exchange n (θ x)) {h : W → DoubleSpace n}
    (hh : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, DoubleSpace n) ∞ h) (hhσ : ∀ x, exchange n (h x) = -h x)
    {χ : W → ℝ} (hχ : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ χ) :
    ∃ a : DoubleSpace n, exchange n a = -a ∧
      ∀ y ∈ zeroSet (𝓡∂ (m + 1)) T (tangentPart (𝓡∂ (m + 1)) θ fun x => h x + χ x • a),
        y ∈ range e → χ y ≠ 0 →
        IsTransverseAt (𝓡∂ (m + 1)) T (tangentPart (𝓡∂ (m + 1)) θ fun x => h x + χ x • a) y := by
  let σ := exchange n
  have hσ : ∀ v, σ (σ v) = v := fun _ => rfl
  let A : Submodule ℝ (DoubleSpace n) := (σ + .id ℝ (DoubleSpace n)).ker
  have hA : ∀ v : DoubleSpace n, v ∈ A ↔ σ v = -v := fun v =>
    add_eq_zero_iff_eq_neg (a := σ v) (b := v)
  let : MeasurableSpace A := borel A
  have : BorelSpace A := ⟨rfl⟩
  let ν : MeasureTheory.Measure A := MeasureTheory.Measure.addHaar
  have hhb : ∀ a : A, ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, DoubleSpace n) ∞ fun x =>
      χ x • (a : DoubleSpace n) := fun a => hχ.smul contMDiff_const
  let k : A → W → DoubleSpace n := fun a x => h x + χ x • (a : DoubleSpace n)
  have hk : ∀ a, ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, DoubleSpace n) ∞ (k a) := fun a =>
    hh.add (hhb a)
  have hkσ : ∀ a x, σ (k a x) = -k a x := fun a x => by
    change σ (h x + χ x • (a : DoubleSpace n)) = -(h x + χ x • (a : DoubleSpace n))
    rw [map_add σ (h x), map_smul σ (χ x), hhσ, (hA _).1 a.2, smul_neg, neg_add]
  have hξa : ∀ a, IsNormalField (𝓡∂ (m + 1)) T (tangentPart (𝓡∂ (m + 1)) θ (k a)) := fun a =>
    isNormalField_tangentPart hsm hσ inner_exchange hθ hθi hθT (hk a) (hkσ a)
  let θ' := θ ∘ e
  have hθ' : ContMDiff (𝓡 (m + 1)) 𝓘(ℝ, DoubleSpace n) ∞ θ' := hθ.comp hX.contMDiff
  have hθi' : ∀ x, Function.Injective (mvfderiv (𝓡 (m + 1)) θ' x) := fun x v w hvw => by
    have h1 := hX.mvfderiv_comp hθ x
    exact (hX.bijective_mfderiv x).1 (hθi _ ((h1 v).symm.trans (hvw.trans (h1 w))))
  have hθT' : ∀ x, θ' (S x) = σ (θ' x) := fun x =>
    (congrArg θ (hX.apply_invol x)).trans (hθT _)
  have hηa : ∀ a, IsNormalField (𝓡 (m + 1)) S (tangentPart (𝓡 (m + 1)) θ' (k a ∘ e)) := fun a =>
    isNormalField_tangentPart hX.contMDiff_invol hσ inner_exchange hθ' hθi' hθT'
      ((hk a).comp hX.contMDiff) fun x => hkσ a (e x)
  let O : Set X := {x | χ (e x) ≠ 0}
  have hO : IsOpen O := isOpen_ne_fun (hχ.continuous.comp hX.contMDiff.continuous) continuous_const
  have hnull := exists_null_set_field ν hX.invol hX.contMDiff_invol hO
    (ξ := fun a => tangentPart (𝓡 (m + 1)) θ' (k a ∘ e))
    (ξ₀ := tangentPart (𝓡 (m + 1)) θ' (h ∘ e))
    (B := fun x a => tangentPart (𝓡 (m + 1)) θ' (fun z => χ (e z) • (a : DoubleSpace n)) x)
    hηa (contMDiff_tangentPart hθ' hθi' (hh.comp hX.contMDiff))
    (fun a => contMDiff_tangentPart hθ' hθi' ((hhb a).comp hX.contMDiff))
    (fun x => ⟨fun a b => ?_, fun t a => ?_⟩)
    (fun a x => solve_add (E := EuclideanSpace ℝ (Fin (m + 1))) _ _ _) fun x hx hSx w hw => ?_
  · obtain ⟨a, ha⟩ : ∃ a : A, a ∉ {a | ∃ y ∈ O, y ∈ zeroSet (𝓡 (m + 1)) S
        (tangentPart (𝓡 (m + 1)) θ' (k a ∘ e)) ∧
          ¬ IsTransverseAt (𝓡 (m + 1)) S (tangentPart (𝓡 (m + 1)) θ' (k a ∘ e)) y} := by
      refine not_forall.1 fun h1 => ?_
      exact isOpen_univ.measure_ne_zero ν univ_nonempty
        (MeasureTheory.measure_mono_null (fun a _ => h1 a) hnull)
    have hrel := fun x => hX.mfderiv_tangentPart (h := k a) hθ hθi x
    refine ⟨a, (hA _).1 a.2, ?_⟩
    rintro _ hy ⟨x, rfl⟩ hχy
    have hx : x ∈ zeroSet (𝓡 (m + 1)) S (tangentPart (𝓡 (m + 1)) θ' (k a ∘ e)) :=
      ⟨hX.invol_eq_iff.2 hy.1,
        (hX.bijective_mfderiv x).1 ((hrel x).trans (hy.2.trans (map_zero _).symm))⟩
    refine hX.isTransverseAt hsm (hξa a) (hηa a) hrel hx ?_
    by_contra h1
    exact ha ⟨x, hχy, hx, h1⟩
  · refine Eq.trans ?_ (solve_add (E := EuclideanSpace ℝ (Fin (m + 1))) _ _ _)
    exact congrArg (solve (E := EuclideanSpace ℝ (Fin (m + 1))) _) (smul_add _ _ _)
  · refine Eq.trans ?_ (solve_smul (E := EuclideanSpace ℝ (Fin (m + 1))) _ _ _)
    exact congrArg (solve (E := EuclideanSpace ℝ (Fin (m + 1))) _) (smul_comm _ _ _)
  · let v : DoubleSpace n := mvfderiv (𝓡 (m + 1)) θ' x w
    have hv : σ v = -v := by
      refine (mvfderiv_invol hX.contMDiff_invol hθ' hθT' hSx w).symm.trans ?_
      exact (congrArg (mvfderiv (𝓡 (m + 1)) θ' x) hw).trans
        (map_neg (mvfderiv (𝓡 (m + 1)) θ' x) w)
    refine ⟨⟨(χ (e x))⁻¹ • v, (hA _).2 (by rw [map_smul, hv, smul_neg])⟩, ?_⟩
    refine tangentPart_eq hθi' fun v' => ?_
    rw [smul_inv_smul₀ hx]

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
  [IsManifold (𝓡 m) ∞ M] {τ : M → M} {i : M → W} {c : ClosedCollar W M}
  {ξ : ∀ y : M, TangentSpace (𝓡 m) y}

omit [IsManifold (𝓡∂ (m + 1)) ∞ W] in
/-- **Extensions of a normal field by an anti-invariant map**: there is a smooth anti-invariant map
`h` whose tangential part extends `ξ` from the fixed set in the boundary, also if `h` is changed at
other points of `W`. -/
theorem IsSmoothCollar.exists_antiinvariant_extension
    (hc : IsSmoothCollar (𝓡∂ (m + 1)) (𝓡 m) T τ i c) (hτs : ContMDiff (𝓡 m) (𝓡 m) ∞ τ)
    (hi : ContMDiff (𝓡 m) (𝓡∂ (m + 1)) ∞ i) (hiT : ∀ y, i (τ y) = T (i y))
    (hθ : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, DoubleSpace n) ∞ θ)
    (hθi : ∀ x, Function.Injective (mvfderiv (𝓡∂ (m + 1)) θ x))
    (hθT : ∀ x, θ (T x) = exchange n (θ x)) (hξ : IsNormalField (𝓡 m) τ ξ) :
    ∃ h : W → DoubleSpace n, ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, DoubleSpace n) ∞ h ∧
      (∀ x, exchange n (h x) = -h x) ∧ ∀ k : W → DoubleSpace n, ∀ y, τ y = y → k (i y) = h (i y) →
        mfderiv (𝓡 m) (𝓡∂ (m + 1)) i y (ξ y) = tangentPart (𝓡∂ (m + 1)) θ k (i y) := by
  have hs := c.size_pos
  let σ := exchange n
  have hσ : ∀ v, σ (σ v) = v := fun _ => rfl
  let h' : M → DoubleSpace n := fun y => mvfderiv (𝓡 m) (θ ∘ i) y (ξ y)
  have hh' : ContMDiff (𝓡 m) 𝓘(ℝ, DoubleSpace n) ∞ h' := fun y =>
    ((hθ.comp hi) y).mvfderiv (hξ.contMDiff y) (by simp)
  have hθτ : ∀ y, (θ ∘ i) (τ y) = σ ((θ ∘ i) y) := fun y => (congrArg θ (hiT y)).trans (hθT _)
  have hh'σ : ∀ y, τ y = y → σ (h' y) = -h' y := fun y hy => by
    refine (mvfderiv_invol hτs (hθ.comp hi) hθτ hy (ξ y)).symm.trans ?_
    exact (congrArg (mvfderiv (𝓡 m) (θ ∘ i) y) (hξ.normal y hy)).trans
      (map_neg (mvfderiv (𝓡 m) (θ ∘ i) y) (ξ y))
  let u : M → DoubleSpace n := fun y => (1 / 2 : ℝ) • (h' y - σ (h' y))
  have hu : ContMDiff (𝓡 m) 𝓘(ℝ, DoubleSpace n) ∞ u :=
    ((contDiff_const_smul (1 / 2 : ℝ)).comp
      (contDiff_id.sub σ.contDiff) : ContDiff ℝ ∞ fun v : DoubleSpace n =>
        (1 / 2 : ℝ) • (v - σ v)).contMDiff.comp hh'
  have huσ : ∀ y, σ (u y) = -u y := fun y => by
    change σ ((1 / 2 : ℝ) • (h' y - σ (h' y))) = -((1 / 2 : ℝ) • (h' y - σ (h' y)))
    rw [map_smul, map_sub, hσ, ← smul_neg, neg_sub]
  have huh : ∀ y, τ y = y → u y = h' y := fun y hy => by
    change (1 / 2 : ℝ) • (h' y - σ (h' y)) = h' y
    rw [hh'σ y hy, sub_neg_eq_add, ← two_smul ℝ, smul_smul]
    norm_num
  let q : ℝ → ℝ := fun t => Real.smoothTransition (2 - 3 * t / c.size)
  have hq : ContDiff ℝ ∞ q := Real.smoothTransition.contDiff.comp (contDiff_const.sub
    ((contDiff_const.mul contDiff_id).div_const _))
  have hq0 : ∀ t, 2 * c.size / 3 ≤ t → q t = 0 := fun t ht =>
    Real.smoothTransition.zero_of_nonpos (by
      have : 2 ≤ 3 * t / c.size := (le_div_iff₀ hs).2 (by linarith)
      linarith)
  refine ⟨fun x => q (c.dist x) • u (c.proj x), fun x => ?_, fun x => ?_, fun k y hy hk => ?_⟩
  · rcases lt_or_ge (c.dist x) c.size with hx | hx
    · exact ((hq.contMDiff.comp hc.contMDiff_dist) x).smul
        ((hu _).comp x (hc.contMDiffAt_proj hx))
    · refine (contMDiffAt_const (c := (0 : DoubleSpace n))).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_const c.continuous_dist).mem_nhds
        (show 2 * c.size / 3 < c.dist x by linarith)] with z hz
      rw [hq0 _ (le_of_lt hz), zero_smul]
  · change σ (q (c.dist x) • u (c.proj x)) = -(q (c.dist x) • u (c.proj x))
    rw [map_smul, huσ, smul_neg]
  · refine (tangentPart_eq hθi fun v => ?_).symm
    have h1 : q (c.dist (i y)) = 1 := by
      rw [hc.dist_apply]
      exact Real.smoothTransition.one_of_one_le (by norm_num)
    have h2 : k (i y) = h' y := by
      rw [hk]
      change q (c.dist (i y)) • u (c.proj (i y)) = _
      rw [h1, one_smul, hc.proj_apply, huh y hy]
    rw [h2]
    have h3 : h' y = mvfderiv (𝓡∂ (m + 1)) θ (i y) (mfderiv (𝓡 m) (𝓡∂ (m + 1)) i y (ξ y)) :=
      mvfderiv_comp_apply y ((hθ _).mdifferentiableAt (n := ∞) (by simp))
        ((hi y).mdifferentiableAt (n := ∞) (by simp)) (ξ y)
    rw [h3]

omit [IsManifold (𝓡 m) ∞ M] in
/-- **There are no zeros near the boundary.** -/
theorem IsSmoothCollar.exists_lt_dist [CompactSpace W] [T2Space W]
    (hc : IsSmoothCollar (𝓡∂ (m + 1)) (𝓡 m) T τ i c) (hT : Function.Involutive T)
    (hsm : ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ T) (hi : ContMDiff (𝓡 m) (𝓡∂ (m + 1)) ∞ i)
    (h0 : ∀ y, τ y = y → ξ y ≠ 0) {ζ : ∀ x : W, TangentSpace (𝓡∂ (m + 1)) x}
    (hζ : IsNormalField (𝓡∂ (m + 1)) T ζ)
    (hrel : ∀ y, τ y = y → mfderiv (𝓡 m) (𝓡∂ (m + 1)) i y (ξ y) = ζ (i y)) {b : ℝ} (hb : 0 < b) :
    ∃ δ, 0 < δ ∧ δ < b ∧ ∀ x ∈ zeroSet (𝓡∂ (m + 1)) T ζ, δ < c.dist x := by
  obtain ⟨_, _, _, P⟩ := exists_isOddPair hT hsm hζ
  have hC := (P.isClosed_zeroSet hζ hsm.continuous).isCompact
  have hpos : ∀ x ∈ zeroSet (𝓡∂ (m + 1)) T ζ, 0 < c.dist x := fun x hx => by
    refine (c.dist_nonneg x).lt_of_ne' fun h4 => ?_
    have h5 := hc.apply_proj h4
    have h6 : τ (c.proj x) = c.proj x := by
      rw [← hc.proj_invol x (h4.trans_lt c.size_pos)]
      exact congrArg c.proj hx.1
    have h7 : ∀ z, z = x → ζ z = 0 := by
      rintro z rfl
      exact hx.2
    refine h0 _ h6 (hc.injective_mfderiv hi (c.proj x) ?_)
    exact (hrel _ h6).trans ((h7 _ h5).trans (map_zero _).symm)
  rcases (zeroSet (𝓡∂ (m + 1)) T ζ).eq_empty_or_nonempty with h1 | h1
  · exact ⟨b / 2, half_pos hb, half_lt_self hb, fun x hx => (h1.subset hx).elim⟩
  · obtain ⟨x₀, hx₀, h2⟩ := hC.exists_isMinOn h1 c.continuous_dist.continuousOn
    have h3 := lt_min hb (hpos x₀ hx₀)
    exact ⟨min b (c.dist x₀) / 2, half_pos h3, (half_lt_self h3).trans_le (min_le_left _ _),
      fun x hx => (half_lt_self h3).trans_le ((min_le_right _ _).trans (h2 hx))⟩

/-- **Transverse extensions of two normal fields that agree outside of a collar.** Let `ξ` and `ξ'`
be normal fields on the boundary `M` without zeros on the fixed set. For a number `s > 0` there are
transverse normal fields `ζ` and `ζ'` on `W` that extend `ξ` and `ξ'` and agree at the distance
`≥ s` from the boundary, and `ζ` has no zeros on the fixed set at the distance `≤ s`. -/
theorem exists_joined_extensions [CompactSpace W] [T2Space W] [T2Space M] [CompactSpace M]
    [Nonempty M] (hT : Function.Involutive T) (hsm : ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ T)
    (hτ : Function.Involutive τ) (hτs : ContMDiff (𝓡 m) (𝓡 m) ∞ τ)
    (hi : IsSmoothEmbedding (𝓡 m) (𝓡∂ (m + 1)) ∞ i)
    (hib : range i = (𝓡∂ (m + 1)).boundary W) (hiT : ∀ y, i (τ y) = T (i y))
    (hc : IsSmoothCollar (𝓡∂ (m + 1)) (𝓡 m) T τ i c) {ξ' : ∀ y : M, TangentSpace (𝓡 m) y}
    (hξ : IsNormalField (𝓡 m) τ ξ) (h0 : ∀ y, τ y = y → ξ y ≠ 0)
    (hξ' : IsNormalField (𝓡 m) τ ξ') (h0' : ∀ y, τ y = y → ξ' y ≠ 0) :
    ∃ s, 0 < s ∧ s < c.size ∧ ∃ ζ ζ' : ∀ x : W, TangentSpace (𝓡∂ (m + 1)) x,
      (IsNormalField (𝓡∂ (m + 1)) T ζ ∧ IsTransverseField (𝓡∂ (m + 1)) T ζ ∧
        ∀ y, τ y = y → mfderiv (𝓡 m) (𝓡∂ (m + 1)) i y (ξ y) = ζ (i y)) ∧
      (IsNormalField (𝓡∂ (m + 1)) T ζ' ∧ IsTransverseField (𝓡∂ (m + 1)) T ζ' ∧
        ∀ y, τ y = y → mfderiv (𝓡 m) (𝓡∂ (m + 1)) i y (ξ' y) = ζ' (i y)) ∧
      (∀ x, s ≤ c.dist x → ζ' x = ζ x) ∧
      ∀ x ∈ zeroSet (𝓡∂ (m + 1)) T ζ, s < c.dist x := by
  obtain ⟨X, _, _, S, e, _, _, _, _, hX⟩ := exists_isInterior hT hsm hτ hτs hi hib hiT
  have hr := hX.range_eq_dist hc hib
  obtain ⟨n, θ, hθ, hθi, hθT⟩ := exists_equivariant_immersion hsm hT
  have hiM : ContMDiff (𝓡 m) (𝓡∂ (m + 1)) ∞ i := hi.contMDiff
  let tp : (W → DoubleSpace n) → ∀ x : W, TangentSpace (𝓡∂ (m + 1)) x :=
    tangentPart (𝓡∂ (m + 1)) θ
  have htp {k k' : W → DoubleSpace n} {x : W} (h : k x = k' x) : tp k x = tp k' x :=
    congrArg (solve (E := EuclideanSpace ℝ (Fin (m + 1))) (mvfderiv (𝓡∂ (m + 1)) θ x)) h
  have hnf {k : W → DoubleSpace n} (hk : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, DoubleSpace n) ∞ k)
      (hkσ : ∀ x, exchange n (k x) = -k x) : IsNormalField (𝓡∂ (m + 1)) T (tp k) :=
    isNormalField_tangentPart hsm (fun _ => rfl) inner_exchange hθ hθi hθT hk hkσ
  have hadd {k : W → DoubleSpace n} (hk : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, DoubleSpace n) ∞ k)
      (hkσ : ∀ x, exchange n (k x) = -k x) {k' : W → DoubleSpace n}
      (hk' : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, DoubleSpace n) ∞ k')
      (hkσ' : ∀ x, exchange n (k' x) = -k' x) {χ : W → ℝ}
      (hχ : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ χ) :
      ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, DoubleSpace n) ∞ (fun x => k x + χ x • k' x) ∧
        ∀ x, exchange n (k x + χ x • k' x) = -(k x + χ x • k' x) :=
    ⟨hk.add (hχ.smul hk'), fun x => by rw [map_add, map_smul, hkσ, hkσ', smul_neg, neg_add]⟩
  have hst : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  -- the first field
  obtain ⟨h, hh, hhσ, hhi⟩ := hc.exists_antiinvariant_extension hτs hiM hiT hθ hθi hθT hξ
  obtain ⟨h', hh', hhσ', hhi'⟩ := hc.exists_antiinvariant_extension hτs hiM hiT hθ hθi hθT hξ'
  obtain ⟨δ, hδ, hδb, hδY⟩ := hc.exists_lt_dist hT hsm hiM h0 (hnf hh hhσ)
    (fun y hy => hhi h y hy rfl) c.size_pos
  let s := δ / 2
  have hs : 0 < s := half_pos hδ
  have hsδ : s < δ := half_lt_self hδ
  let χ : W → ℝ := fun x => Real.smoothTransition (c.dist x - s)
  have hχ : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ χ :=
    (hst.comp (contDiff_id.sub contDiff_const)).contMDiff.comp hc.contMDiff_dist
  have hχ0 : ∀ x, χ x = 0 ↔ c.dist x ≤ s := fun x =>
    Real.smoothTransition.zero_iff_nonpos.trans sub_nonpos
  obtain ⟨a, ha, hat⟩ := hX.exists_transverse_perturbation hsm hθ hθi hθT hh hhσ hχ
  let k : W → DoubleSpace n := fun x => h x + χ x • a
  obtain ⟨hk, hkσ⟩ := hadd hh hhσ (k' := fun _ => a) contMDiff_const (fun _ => ha) hχ
  have hkh : ∀ x, c.dist x ≤ s → k x = h x := fun x hx => by
    change h x + χ x • a = h x
    rw [(hχ0 x).2 hx, zero_smul, add_zero]
  have hkY : ∀ x ∈ zeroSet (𝓡∂ (m + 1)) T (tp k), s < c.dist x := fun x hx => by
    by_contra! h1
    have h2 := hδY x ⟨hx.1, (htp (hkh x h1)).symm.trans hx.2⟩
    linarith
  have hint : ∀ x, 0 < c.dist x → x ∈ range e := fun x hx => hr ▸ hx
  -- the second field before the perturbation
  let φ : W → ℝ := fun x => Real.smoothTransition (2 - 3 * c.dist x / s)
  have hφ : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ φ :=
    (hst.comp (contDiff_const.sub ((contDiff_const.mul contDiff_id).div_const s))).contMDiff.comp
      hc.contMDiff_dist
  obtain ⟨hd, hdσ⟩ := hadd hh' hhσ' hh hhσ (χ := fun _ => -1) contMDiff_const
  obtain ⟨hk₁, hkσ₁⟩ := hadd hk hkσ hd hdσ hφ
  let k₁ : W → DoubleSpace n := fun x => k x + φ x • (h' x + (-1 : ℝ) • h x)
  have hk₁0 : ∀ y, k₁ (i y) = h' (i y) := fun y => by
    have h1 : φ (i y) = 1 := Real.smoothTransition.one_of_one_le (by
      rw [hc.dist_apply]
      norm_num)
    change k (i y) + φ (i y) • (h' (i y) + (-1 : ℝ) • h (i y)) = _
    rw [h1, hkh _ (by rw [hc.dist_apply]; exact hs.le), one_smul, neg_one_smul]
    abel
  have hk₁s : ∀ x, s ≤ c.dist x → k₁ x = k x := fun x hx => by
    have h1 : φ x = 0 := Real.smoothTransition.zero_of_nonpos (by
      have : 3 ≤ 3 * c.dist x / s := (le_div_iff₀ hs).2 (by linarith)
      linarith)
    change k x + φ x • _ = _
    rw [h1, zero_smul, add_zero]
  obtain ⟨δ', hδ', hδb', hδY'⟩ := hc.exists_lt_dist hT hsm hiM h0' (hnf hk₁ hkσ₁)
    (fun y hy => hhi' k₁ y hy (hk₁0 y)) hs
  -- the perturbation in the collar
  let χ' : W → ℝ := fun x => Real.smoothTransition (c.dist x - δ' / 2) *
    Real.smoothTransition (s - c.dist x)
  have hχ' : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ χ' :=
    ((hst.comp (contDiff_id.sub contDiff_const)).mul
      (hst.comp (contDiff_const.sub contDiff_id))).contMDiff.comp hc.contMDiff_dist
  obtain ⟨a', ha', hat'⟩ := hX.exists_transverse_perturbation hsm hθ hθi hθT hk₁ hkσ₁ hχ'
  let k₂ : W → DoubleSpace n := fun x => k₁ x + χ' x • a'
  obtain ⟨hk₂, hkσ₂⟩ := hadd hk₁ hkσ₁ (k' := fun _ => a') contMDiff_const (fun _ => ha') hχ'
  have hk₂0 : ∀ x, c.dist x ≤ δ' / 2 → k₂ x = k₁ x := fun x hx => by
    change k₁ x + (Real.smoothTransition (c.dist x - δ' / 2) * _) • a' = _
    rw [Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 hx), zero_mul, zero_smul, add_zero]
  have hk₂s : ∀ x, s ≤ c.dist x → k₂ x = k x := fun x hx => by
    change k₁ x + (_ * Real.smoothTransition (s - c.dist x)) • a' = _
    rw [Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 hx), mul_zero, zero_smul, add_zero,
      hk₁s x hx]
  refine ⟨s, hs, (half_lt_self hδ).trans hδb, tp k, tp k₂, ⟨hnf hk hkσ, fun x hx => ?_,
    fun y hy => hhi k y hy (hkh _ (by rw [hc.dist_apply]; exact hs.le))⟩, ⟨hnf hk₂ hkσ₂,
    fun x hx => ?_, fun y hy => hhi' k₂ y hy ((hk₂0 _ (by
      rw [hc.dist_apply]
      exact (half_pos hδ').le)).trans (hk₁0 y))⟩, fun x hx => htp (hk₂s x hx), hkY⟩
  · have h1 := hkY x hx
    exact hat x hx (hint x (hs.trans h1)) fun h2 => not_le.2 h1 ((hχ0 x).1 h2)
  · have h1 : δ' / 2 < c.dist x := by
      by_contra! h1
      have h2 := hδY' x ⟨hx.1, (htp (hk₂0 x h1)).symm.trans hx.2⟩
      linarith
    rcases lt_or_ge (c.dist x) s with h2 | h2
    · refine hat' x hx (hint x ((half_pos hδ').trans h1)) (mul_pos ?_ ?_).ne'
      · exact Real.smoothTransition.pos_of_pos (sub_pos.2 h1)
      · exact Real.smoothTransition.pos_of_pos (sub_pos.2 h2)
    · have hxk : x ∈ zeroSet (𝓡∂ (m + 1)) T (tp k) := ⟨hx.1, (htp (hk₂s x h2)).symm.trans hx.2⟩
      have h3 := hkY x hxk
      refine IsTransverseAt.congr (hat x hxk (hint x (hs.trans h3))
        fun h4 => not_le.2 h3 ((hχ0 x).1 h4)) ?_
      filter_upwards [(isOpen_lt continuous_const c.continuous_dist).mem_nhds h3] with z hz
      exact (htp (hk₂s z hz.le)).symm

end TopComb.NormalFieldCuts
