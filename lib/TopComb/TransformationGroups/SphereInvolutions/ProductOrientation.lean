module

public import TopComb.TransformationGroups.SphereInvolutions.LocalMaps

/-!
# Orientations of fixed sets in products with the line

* `TopComb.consFrame`: a frame of `E × ℝ` from a vector and a frame of `E`;
* `TopComb.sameSide_consFrame_iff`: how the relation of being on the same side behaves;
* `TopComb.FixedOrientation.prodLine`: the orientation of the fixed set of `T × id` on `M × ℝ`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Module

open scoped Manifold ContDiff

namespace TopComb

section Linear

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {k : ℕ}

/-- The frame of `E × ℝ` with first vector `ν`, followed by the vectors `(cᵢ, 0)`. -/
def consFrame (ν : E × ℝ) (c : Fin k → E) : Fin (k + 1) → E × ℝ := Fin.cons ν fun i => (c i, 0)

omit [AddCommGroup E] [Module ℝ E] in
@[simp] theorem consFrame_zero (ν : E × ℝ) (c : Fin k → E) : consFrame ν c 0 = ν := rfl

omit [AddCommGroup E] [Module ℝ E] in
@[simp] theorem consFrame_succ (ν : E × ℝ) (c : Fin k → E) (i : Fin k) :
    consFrame ν c i.succ = (c i, 0) := rfl

theorem mem_span_consFrame {τ : ℝ} (hτ : τ ≠ 0) {w : E} {c : Fin k → E} {v : E × ℝ} :
    v ∈ Submodule.span ℝ (range (consFrame (w, τ) c)) ↔
      v.1 - (v.2 / τ) • w ∈ Submodule.span ℝ (range c) := by
  simp only [Submodule.mem_span_range_iff_exists_fun, Fin.sum_univ_succ, consFrame_zero,
    consFrame_succ]
  constructor
  · rintro ⟨a, rfl⟩
    refine ⟨fun i => a i.succ, ?_⟩
    simp [Prod.fst_sum, Prod.snd_sum, hτ]
  · rintro ⟨a, ha⟩
    refine ⟨Fin.cons (v.2 / τ) a, Prod.ext ?_ ?_⟩
    · simp [Prod.fst_sum, ha]
    · simp [Prod.snd_sum, hτ]

theorem linearIndependent_consFrame {τ : ℝ} (hτ : τ ≠ 0) {w : E} {c : Fin k → E}
    (hc : LinearIndependent ℝ c) : LinearIndependent ℝ (consFrame (w, τ) c) := by
  rw [Fintype.linearIndependent_iff] at hc ⊢
  intro a ha
  rw [Fin.sum_univ_succ] at ha
  simp only [consFrame_zero, consFrame_succ] at ha
  have h2 : a 0 = 0 := by simpa [Prod.snd_sum, hτ] using congrArg Prod.snd ha
  have h1 : ∑ i : Fin k, a i.succ • c i = 0 := by
    simpa [Prod.fst_sum, h2] using congrArg Prod.fst ha
  exact Fin.cases h2 (hc _ h1)

/-- **Frames of a product.** If the first vectors have positive second coordinates and agree up to a
positive multiple and vectors of the span, then two frames of `E × ℝ` are on the same side if and
only if the frames of `E` are so. -/
theorem sameSide_consFrame_iff {τ τ' : ℝ} (hτ : 0 < τ) (hτ' : 0 < τ') {w w' : E}
    {c c' : Fin k → E} (hw : w - (τ / τ') • w' ∈ Submodule.span ℝ (range c')) :
    SameSide (consFrame (w, τ) c) (consFrame (w', τ') c') ↔ SameSide c c' := by
  constructor
  · rintro ⟨A, hA, h⟩
    have h0 : ∀ i : Fin k, A i.succ 0 = 0 := fun i => by
      have h1 := congrArg Prod.snd (h i.succ)
      rw [Fin.sum_univ_succ] at h1
      simpa [Prod.snd_sum, hτ'.ne'] using h1.symm
    have h00 : 0 < A 0 0 := by
      have h1 := congrArg Prod.snd (h 0)
      rw [Fin.sum_univ_succ] at h1
      have h2 : τ = A 0 0 * τ' := by simpa [Prod.snd_sum] using h1
      exact pos_of_mul_pos_left (h2 ▸ hτ) hτ'.le
    rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ] at hA
    simp only [h0, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, Fin.val_zero, pow_zero,
      one_mul, Fin.succAbove_zero] at hA
    refine ⟨A.submatrix Fin.succ Fin.succ, pos_of_mul_pos_right hA h00.le, fun i => ?_⟩
    have h1 := congrArg Prod.fst (h i.succ)
    rw [Fin.sum_univ_succ] at h1
    simpa [h0, Prod.fst_sum] using h1
  · rintro ⟨A, hA, h⟩
    obtain ⟨a, ha⟩ := Submodule.mem_span_range_iff_exists_fun ℝ |>.1 hw
    refine ⟨Matrix.of (Fin.cons (Fin.cons (τ / τ') a) fun i => Fin.cons 0 (A i)), ?_, fun i => ?_⟩
    · rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
      simp only [Matrix.of_apply, Fin.cons_zero, Fin.cons_succ, mul_zero, zero_mul,
        Finset.sum_const_zero, add_zero, Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero]
      exact mul_pos (div_pos hτ hτ') hA
    · rw [Fin.sum_univ_succ]
      refine Fin.cases ?_ (fun i => ?_) i
      · refine Prod.ext ?_ ?_
        · simp [Prod.fst_sum, ha]
        · simp [Prod.snd_sum, hτ'.ne']
      · refine Prod.ext ?_ ?_
        · simp [Prod.fst_sum, h i]
        · simp [Prod.snd_sum]

theorem sameSide_consFrame {τ : ℝ} (hτ : 0 < τ) {w : E} {c c' : Fin k → E} (h : SameSide c c') :
    SameSide (consFrame (w, τ) c) (consFrame (w, τ) c') :=
  (sameSide_consFrame_iff hτ hτ (by simp [div_self hτ.ne'])).2 h

omit [Module ℝ E] in
theorem flipFrame_consFrame (w : E) (τ : ℝ) (c : Fin k → E) :
    flipFrame (consFrame (w, τ) c) = consFrame (-w, -τ) c := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [flipFrame]
  · simp [flipFrame, Fin.succ_ne_zero]

end Linear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] {T : M → M} {k : ℕ}

/-- The differential of `f × id`. -/
theorem mfderiv_prodMap_id {f : M → M'} {x : M} (hf : MDifferentiableAt I I' f x) (t : ℝ)
    (v : E × ℝ) : (mfderiv (I.prod 𝓘(ℝ, ℝ)) (I'.prod 𝓘(ℝ, ℝ)) (Prod.map f id) (x, t) v : E' × ℝ) =
      ((mfderiv I I' f x v.1 : E'), v.2) := by
  rw [mfderiv_prodMap hf mdifferentiableAt_id, mfderiv_id]
  rfl

/-- Vector fields of a product are continuous if the components are so. -/
theorem continuousAt_tangent_prod [IsManifold I 1 M] {Z : Type*} [TopologicalSpace Z] {z₀ : Z}
    {γ : Z → M} {b : ∀ z, TangentSpace I (γ z)} {s : Z → ℝ} {τ : Z → ℝ}
    (hb : ContinuousAt (fun z => (⟨γ z, b z⟩ : TangentBundle I M)) z₀) (hs : ContinuousAt s z₀)
    (hτ : ContinuousAt τ z₀) :
    ContinuousAt (fun z => (⟨(γ z, s z), ((b z : E), τ z)⟩ :
      TangentBundle (I.prod 𝓘(ℝ, ℝ)) (M × ℝ))) z₀ := by
  have h1 : ContinuousAt (fun z => (⟨s z, τ z⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)) z₀ :=
    (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).symm.continuous.continuousAt.comp
      (f := fun z => (s z, τ z)) (hs.prodMk hτ)
  exact (contMDiff_equivTangentBundleProd_symm (n := 0) (I := I) (M := M) (I' := 𝓘(ℝ, ℝ))
    (M' := ℝ)).continuous.continuousAt.comp (f := fun z =>
      ((⟨γ z, b z⟩, ⟨s z, τ z⟩) : TangentBundle I M × TangentBundle 𝓘(ℝ, ℝ) ℝ)) (hb.prodMk h1)

/-- **The orientation of the fixed set of `T × id`**, with the direction of the line first. -/
def FixedOrientation.prodLine [IsManifold I 1 M] (o : FixedOrientation I T k)
    (hT : MDifferentiable I I T) :
    FixedOrientation (I.prod 𝓘(ℝ, ℝ)) (Prod.map T id : M × ℝ → M × ℝ) (k + 1) where
  Positive z b := ∃ c, o.Positive z.1 c ∧ SameSide (E := E × ℝ) b (consFrame (0, 1) c)
  apply_eq_of_positive := fun ⟨_, hc, _⟩ => Prod.ext (o.apply_eq_of_positive hc) rfl
  orientsNear z hz := by
    obtain ⟨V, hV, h⟩ := o.orientsNear z.1 (congrArg Prod.fst hz)
    have hfst : Tendsto (Prod.fst : M × ℝ → M) (𝓝 z) (𝓝 z.1) := continuous_fst.continuousAt
    refine ⟨fun y => consFrame (0, 1) (V y.1), fun i => ?_, ?_⟩
    · refine Fin.cases ?_ (fun i => ?_) i
      · exact continuousAt_tangent_prod (γ := Prod.fst) (b := fun _ => 0)
          ((Bundle.contMDiff_zeroSection ℝ (TangentSpace I : M → Type _) (n := 0)
            (IB := I)).continuous.comp continuous_fst).continuousAt continuous_snd.continuousAt
          continuousAt_const
      · exact continuousAt_tangent_prod (γ := Prod.fst) (b := fun y => V y.1 i)
          (ContinuousAt.comp (f := Prod.fst) (hV i) continuous_fst.continuousAt)
          continuous_snd.continuousAt continuousAt_const
    · filter_upwards [hfst.eventually h] with y hy hTy
      obtain ⟨⟨h1, h2⟩, h3⟩ := hy (congrArg Prod.fst hTy)
      refine ⟨⟨linearIndependent_consFrame one_ne_zero h1, fun v => ?_⟩, fun b => ⟨?_, fun h => ?_⟩⟩
      · refine (mem_span_consFrame one_ne_zero).trans ?_
        rw [smul_zero, sub_zero]
        refine (h2 v.1).trans ⟨fun h => ?_, fun h => ?_⟩
        · exact (mfderiv_prodMap_id (hT y.1) y.2 v).trans (Prod.ext h rfl)
        · exact congrArg Prod.fst ((mfderiv_prodMap_id (hT y.1) y.2 v).symm.trans h)
      · rintro ⟨c, hc, hb⟩
        exact hb.trans (sameSide_consFrame one_pos ((h3 c).1 hc))
      · exact ⟨_, (h3 _).2 (.refl _), h⟩

theorem FixedOrientation.prodLine_positive_iff [IsManifold I 1 M] {o : FixedOrientation I T k}
    {hT : MDifferentiable I I T} {x : M} {t : ℝ} {c : Fin k → TangentSpace I x}
    (hc : o.Positive x c) (b : Fin (k + 1) → TangentSpace (I.prod 𝓘(ℝ, ℝ)) (x, t)) :
    (o.prodLine hT).Positive (x, t) b ↔ SameSide (E := E × ℝ) b (consFrame (0, 1) c) :=
  ⟨fun ⟨_, hc', h⟩ => h.trans (sameSide_consFrame one_pos ((hc.iff_sameSide _).1 hc')),
    fun h => ⟨c, hc, h⟩⟩

end TopComb
