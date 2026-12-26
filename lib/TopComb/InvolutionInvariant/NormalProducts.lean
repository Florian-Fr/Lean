module

public import TopComb.InvolutionInvariant.NormalOrientations

@[expose] public section

/-!
# Products with the class of a positive normal frame

Let `θ : X → V` be an embedding of an oriented manifold with a retraction `r` of a neighbourhood.
The orientation of `X` at `x` is given by that of `V` and by a positive frame of the normal space:
for a map `q` to `F` whose derivative is inverse to such a frame, the products `r^*β ⌣ q^*g` have
the values of the classes `β` of `(X, X ∖ x)`, up to a positive factor
(`TopComb.InvolutionInvariant.exists_pos_localValue_relCup`).
-/

noncomputable section

open Set Topology Filter Function TauCeti Module Manifold ContDiff
open TopComb.FramedManifolds TopComb.BaseBordism TopComb.InvolutionSignature

namespace TopComb.InvolutionInvariant

variable {E V F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup F]
  [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {n : ℕ} {X : Type}
  [TopologicalSpace X] [T2Space X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {θ : X → V} {M : V ≃L[ℝ] E × F} {O : Set V} {m k : ℕ}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] [FiniteDimensional ℝ F] in
/-- The determinant of `M⁻¹ ∘ A`, for the inverse `A` of `(d, l)`. -/
theorem sign_frameDet {d : E →L[ℝ] V} {l : F →L[ℝ] V} (A : V ≃L[ℝ] E × F)
    (hA : ∀ u f, A (d u + l f) = (u, f)) :
    (SignType.sign ((A.trans M.symm : V ≃L[ℝ] V) : V →L[ℝ] V).det : ℝ) =
      SignType.sign (frameDet M d l) := by
  let B : V ≃L[ℝ] V := A.trans M.symm
  have h₁ : frameDet M d l = LinearMap.det (B.symm.toLinearEquiv : V →ₗ[ℝ] V) := by
    rw [← LinearMap.det_conj (B.symm.toLinearEquiv : V →ₗ[ℝ] V) M.toLinearEquiv]
    refine congrArg LinearMap.det (LinearMap.ext fun z ↦ ?_)
    change M (d z.1 + l z.2) = M (A.symm (M (M.symm z)))
    rw [M.apply_symm_apply, A.symm_apply_eq.2 (hA z.1 z.2).symm]
  have h₂ : LinearMap.det (B.toLinearEquiv : V →ₗ[ℝ] V) *
      LinearMap.det (B.symm.toLinearEquiv : V →ₗ[ℝ] V) = 1 :=
    LinearEquiv.det_mul_det_symm B.toLinearEquiv
  have h₃ : (B : V →L[ℝ] V).det * frameDet M d l = 1 := by
    rw [h₁]
    exact h₂
  have h₄ := congrArg SignType.sign h₃
  rw [sign_mul, sign_one] at h₄
  congr 1
  revert h₄
  change SignType.sign (B : V →L[ℝ] V).det * _ = 1 → SignType.sign (B : V →L[ℝ] V).det = _
  generalize SignType.sign (B : V →L[ℝ] V).det = a
  generalize SignType.sign (frameDet M d l) = b
  decide +revert

omit [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- **The product with the class of a normal frame.** Let `r` be a retraction of a neighbourhood of
`θ(x)` to `X` and `q` a map to `F` with `q(θ(x)) = 0`, such that `(dr, dq)` is inverse to
`(dθ, l)` for a positive frame `l`. Then the value of `r^*β ⌣ q^*g` for `V` is a positive multiple
of the value of `β` for `X`. -/
theorem exists_pos_localValue_relCup {x : X} {μ : PairH ℝ X {x}ᶜ n →ₗ[ℝ] ℝ} (hn : finrank ℝ E = n)
    {μV : PairH ℝ V {θ x}ᶜ m →ₗ[ℝ] ℝ} {T : PairH ℝ E {0}ᶜ n} {g : PairH ℝ F {0}ᶜ k}
    (h : n + k = m) {l : F →L[ℝ] V}
    (hl : 0 < chartValue 𝓘(ℝ, V) μV (pairPull (M : C(V, E × F)) (mapsTo_equiv M) m
      (relCup ContinuousMap.fst ContinuousMap.snd isOpen_compl_singleton isOpen_compl_singleton
        (forall_mem_compl_zero 0) h T g)) * chartValue 𝓘(ℝ, E) μ T *
          frameDet M (mvfderiv 𝓘(ℝ, E) θ x) l)
    (hO : IsOpen O) (hxO : θ x ∈ O) {r : V → X} {r' : C(O, X)} (hr' : ∀ v : O, r' v = r v)
    {q : V → F} {q' : C(O, F)} (hq' : ∀ v : O, q' v = q v) (hrx : r (θ x) = x) (hqx : q (θ x) = 0)
    (hr : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, E) 1 r (θ x)) (hq : ContDiffAt ℝ 1 q (θ x))
    {A : V ≃L[ℝ] E × F} (hA₁ : ∀ v, (A v).1 = mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) r (θ x) v)
    (hA₂ : ∀ v, (A v).2 = fderiv ℝ q (θ x) v)
    (hA : ∀ u f, A (mvfderiv 𝓘(ℝ, E) θ x u + l f) = (u, f))
    (hZ : ∀ v ∈ trace O {θ x}ᶜ, r' v ∈ ({x}ᶜ : Set X) ∨ q' v ∈ ({0}ᶜ : Set F))
    (h₁ : ({θ x}ᶜ : Set V)ᶜ ⊆ O) :
    ∃ a : ℝ, 0 < a ∧ ∀ β : PairH ℝ X {x}ᶜ n,
      localValue μV subset_rfl isOpen_compl_singleton hO h₁
        (relCup r' q' isOpen_compl_singleton isOpen_compl_singleton hZ h β g) = a * μ β := by
  set t := chartValue 𝓘(ℝ, E) μ T with ht
  let P := relCup ContinuousMap.fst ContinuousMap.snd isOpen_compl_singleton isOpen_compl_singleton
    (forall_mem_compl_zero 0) h T g
  let Λ := pairPull (M : C(V, E × F)) (mapsTo_equiv M) m P
  set c := chartValue 𝓘(ℝ, V) μV Λ with hc
  have ht₀ : t ≠ 0 := fun h ↦ by rw [h] at hl; simp at hl
  -- the class of the chart
  let φ := centredChart 𝓘(ℝ, E) x
  obtain ⟨β₀, hβ₀⟩ := (bijective_toOpen (chartAt E x).open_source isOpen_compl_singleton
    (singleton_compl_subset x) n).2 (pointGerm (centredChart_eq_zero 𝓘(ℝ, E) x) T)
  have hμβ : μ β₀ = t := by
    rw [ht, chartValue, ← hβ₀, localValue_toOpen, res_self]
  have hβ₀₀ : β₀ ≠ 0 := fun h ↦ ht₀ (by rw [← hμβ, h, map_zero])
  -- the value on `β₀`
  have key : localValue μV subset_rfl isOpen_compl_singleton hO h₁
      (relCup r' q' isOpen_compl_singleton isOpen_compl_singleton hZ h β₀ g) =
        (SignType.sign (frameDet M (mvfderiv 𝓘(ℝ, E) θ x) l) : ℝ) * c := by
    let S : Set X := (chartAt E x).source
    have hS : IsOpen S := (chartAt E x).open_source
    let O₁ : Set V := Subtype.val '' (r' ⁻¹' S)
    have hO₁ : IsOpen O₁ := hO.isOpenMap_subtype_val _ (hS.preimage r'.continuous)
    have hOO : O₁ ⊆ O := by
      rintro _ ⟨z, -, rfl⟩
      exact z.2
    have hOS (z : O₁) : r' (inclusion hOO z) ∈ S := by
      obtain ⟨w, hw, hwz⟩ := z.2
      rwa [show w = inclusion hOO z from Subtype.ext hwz] at hw
    have hxO₁ : θ x ∈ O₁ := ⟨⟨θ x, hxO⟩, by
      change r' _ ∈ S
      rw [hr']
      exact hrx.symm ▸ mem_chart_source E x, rfl⟩
    have h₂ : ({θ x}ᶜ : Set V)ᶜ ⊆ O₁ := by rwa [compl_compl, singleton_subset_iff]
    let r₁ : C(O₁, S) := ⟨fun z ↦ ⟨r' (inclusion hOO z), hOS z⟩, by fun_prop⟩
    let q₁ : C(O₁, F) := q'.comp (inclOf hOO)
    let f₁ : C(O₁, E × F) := (φ.comp r₁).prodMk q₁
    have hf₁ (z : O₁) (hz : f₁ z = 0) : z.1 = θ x := by
      by_contra hne
      rcases hZ (inclusion hOO z) hne with h₃ | h₃
      · exact h₃ (centredChart_eq_zero 𝓘(ℝ, E) x _ (congrArg Prod.fst hz))
      · exact h₃ (congrArg Prod.snd hz)
    have h₃ : shrink hOO {θ x}ᶜ m
        (relCup r' q' isOpen_compl_singleton isOpen_compl_singleton hZ h β₀ g) =
          pointGerm hf₁ P := by
      refine (pairPull_relCup _ _ _ h β₀ (inclOf hOO) _ g).trans ?_
      have hZ' (z : O₁) (hz : z ∈ trace O₁ {θ x}ᶜ) :
          r₁ z ∈ trace S {x}ᶜ ∨ q₁ z ∈ ({0}ᶜ : Set F) := hZ (inclusion hOO z) hz
      refine (relCup_pairPull_left (isOpen_compl_singleton.preimage continuous_subtype_val)
        isOpen_compl_singleton isOpen_compl_singleton (inclMap S) (mapsTo_inclMap S {x}ᶜ) hZ' h β₀
        g).symm.trans ?_
      refine (congrArg (fun b ↦ relCup r₁ q₁ _ isOpen_compl_singleton hZ' h b g) hβ₀).trans ?_
      refine (relCup_pairPull_left _ isOpen_compl_singleton isOpen_compl_singleton φ _ hZ' h T
        g).trans ?_
      exact (pairPull_relCup (f₁ := (ContinuousMap.fst : C(E × F, E))) (f₂ := ContinuousMap.snd)
        isOpen_compl_singleton isOpen_compl_singleton (forall_mem_compl_zero 0) h T f₁
        (mapsTo_of_forall hf₁) g).symm
    rw [← localValue_shrink μV subset_rfl isOpen_compl_singleton hO₁ h₂ hO hOO, h₃]
    let κ : V → E × F := fun v ↦ (extChartAt 𝓘(ℝ, E) x (r v) - extChartAt 𝓘(ℝ, E) x x, q v)
    rw [localValue_eq_chartValue (I := 𝓘(ℝ, V)) (κ' := κ) BoundarylessManifold.isInteriorPoint μV
      hO₁ hxO₁ (fun z ↦ Prod.ext (congrArg (fun w ↦ extChartAt 𝓘(ℝ, E) x w - _) (hr' _)) (hq' _))
      hf₁ (Prod.ext (by simp [κ, hrx]) hqx) ?_ A ?_ h₂ P]
    · have h₄ : pairPull (A : C(V, E × F)) (mapsTo_equiv A) m P =
          pairPull ((A.trans M.symm : V ≃L[ℝ] V) : C(V, V)) (mapsTo_equiv _) m Λ := by
        refine Eq.trans ?_ (pairPull_pairPull _ _ _ _ m P).symm
        exact LinearMap.congr_fun (pairPull_congr (ContinuousMap.ext fun v ↦
          (M.apply_symm_apply (A v)).symm) _ _ m) P
      rw [h₄, chartValue_pairPull, sign_frameDet A hA]
    · have h₅ : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, E) 1 (fun v ↦ extChartAt 𝓘(ℝ, E) x (r v)) (θ x) :=
        (contMDiffAt_extChartAt (n := 1)).comp_of_eq hr hrx
      exact (h₅.sub contMDiffAt_const).prodMk_space hq.contMDiffAt
    · intro v
      have hφx := (contMDiffAt_extChartAt (I := 𝓘(ℝ, E)) (n := 1) (x := x)).mdifferentiableAt
        one_ne_zero
      have hrd := hr.mdifferentiableAt one_ne_zero
      have h₅ : DifferentiableAt ℝ (extChartAt 𝓘(ℝ, E) x ∘ r) (θ x) :=
        mdifferentiableAt_iff_differentiableAt.1 (hφx.comp_of_eq _ hrd hrx)
      have h₆ : fderiv ℝ (extChartAt 𝓘(ℝ, E) x ∘ r) (θ x) v =
          mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) r (θ x) v := by
        have h₇ := mfderiv_comp_apply_of_eq (θ x) hφx hrd hrx v
        rw [mfderiv_eq_fderiv, mfderiv_extChartAt_eq_id] at h₇
        exact h₇
      have h₇ : HasFDerivAt κ _ (θ x) :=
        (h₅.hasFDerivAt.sub_const (extChartAt 𝓘(ℝ, E) x x)).prodMk
          (hq.differentiableAt one_ne_zero).hasFDerivAt
      rw [mvfderiv_eq_fderiv, h₇.fderiv]
      exact Prod.ext (h₆.trans (hA₁ v).symm) (hA₂ v).symm
  refine ⟨(SignType.sign (frameDet M (mvfderiv 𝓘(ℝ, E) θ x) l) : ℝ) * c / t, ?_, fun β ↦ ?_⟩
  · have h₂ : (SignType.sign (frameDet M (mvfderiv 𝓘(ℝ, E) θ x) l) : ℝ) * c / t =
        c * t * frameDet M (mvfderiv 𝓘(ℝ, E) θ x) l /
          (|frameDet M (mvfderiv 𝓘(ℝ, E) θ x) l| * t ^ 2) := by
      have h₃ : |frameDet M (mvfderiv 𝓘(ℝ, E) θ x) l| ≠ 0 :=
        abs_ne_zero.2 (right_ne_zero_of_mul hl.ne')
      rw [div_eq_div_iff ht₀ (by positivity)]
      linear_combination (c * t ^ 2) * sign_mul_abs (frameDet M (mvfderiv 𝓘(ℝ, E) θ x) l)
    have h₃ : 0 < |frameDet M (mvfderiv 𝓘(ℝ, E) θ x) l| := abs_pos.2 (right_ne_zero_of_mul hl.ne')
    rw [h₂]
    positivity
  · obtain ⟨b, rfl⟩ := exists_eq_smul_of_ne_zero E hn hβ₀₀ β
    rw [map_smul, LinearMap.smul_apply, map_smul, map_smul, key, hμβ, smul_eq_mul, smul_eq_mul]
    field_simp

end TopComb.InvolutionInvariant
