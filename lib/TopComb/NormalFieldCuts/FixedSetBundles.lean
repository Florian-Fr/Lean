module

public import TopComb.NormalFieldCuts.ManifoldTube
public import TopComb.NormalFieldCuts.EmbeddedFields

/-!
# The fixed set of an involution by dimension, and its normal bundles

Let `T` be a smooth involution of a manifold `X`, which may have a boundary.

* `TopComb.NormalFieldCuts.normalSpace`: the normal space `ν_x = {w | dT(w) = -w}` of the fixed set;
* `TopComb.NormalFieldCuts.stratum`: the union of the components of the fixed set of codimension
  `q`; it is open and closed in the fixed set (`TopComb.NormalFieldCuts.isClopen_stratum`).

Let `θ : X → V` be an equivariant embedding of a manifold without boundary in a Euclidean space with
an involution `σ`, and `r` an orthogonal retraction. At a fixed point `x` the operator
`TopComb.OddFunctionTubes.normalProj σ (θ ∘ r) (θ x)` is the orthogonal projection of `V` onto
`dθ(ν_x)`, and `1 - d(θ ∘ r)` is the orthogonal projection onto the normal space `η_x` of `θ(X)`.

* `TopComb.NormalFieldCuts.normalBundle`: the projection onto `ν ⊕ ν ⊕ η` as a function on `V`;
* `TopComb.NormalFieldCuts.stratumProj`: these projections over a stratum of the fixed set;
  they are orthogonal projections (`normalBundle_idem`, `norm_normalBundle_le`) of rank
  `2 q + dim V - dim X` (`finrank_range_normalBundle`).
-/

@[expose] public section

noncomputable section

open Set Filter Topology Manifold Module TauCeti TopComb.OddFunctionTubes

open scoped ContDiff InnerProductSpace

namespace TopComb.NormalFieldCuts

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H₀ : Type*} [TopologicalSpace H₀]
  (I : ModelWithCorners ℝ E H₀) {X : Type*} [TopologicalSpace X] [ChartedSpace H₀ X]

/-! ### The fixed set by dimension -/

/-- **The normal space** `ν_x = {w | dT(w) = -w}` of the fixed set of `T` at the fixed point `x`. -/
def normalSpace (T : X → X) (x : X) : Submodule ℝ (TangentSpace I x) where
  carrier := {w | (mfderiv I I T x w : E) = -(w : E)}
  zero_mem' := (map_zero (mfderiv I I T x)).trans (neg_zero (G := E)).symm
  add_mem' {a b} ha hb := (map_add (mfderiv I I T x) a b).trans
    ((congrArg₂ (fun u v : E => u + v) ha hb).trans (neg_add (a : E) b).symm)
  smul_mem' c a ha := (map_smul (mfderiv I I T x) c a).trans
    ((congrArg (fun u : E => c • u) ha).trans (smul_neg c (a : E)))

/-- **The fixed set by dimension**: the fixed points of `T` at which the fixed set has codimension
`q`. It is a union of components of the fixed set. -/
def stratum (T : X → X) (q : ℕ) : Set X := {x | T x = x ∧ finrank ℝ (normalSpace I T x) = q}

variable {I}

theorem finrank_fixedVectors_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {P Q : F →L[ℝ] F} (hQ : ∀ a, Q (Q a) = Q a) (h : ‖P - Q‖ < 1) :
    finrank ℝ (OddFunctionTubes.fixedVectors P) ≤ finrank ℝ (OddFunctionTubes.fixedVectors Q) := by
  let l : OddFunctionTubes.fixedVectors P →ₗ[ℝ] OddFunctionTubes.fixedVectors Q :=
    (toFixedVectors Q hQ : F →ₗ[ℝ] OddFunctionTubes.fixedVectors Q) ∘ₗ
      (OddFunctionTubes.fixedVectors P).subtype
  refine LinearMap.finrank_le_finrank_of_injective (f := l) ?_
  refine (injective_iff_map_eq_zero l).2 fun a ha => ?_
  have h1 : Q a = 0 := congrArg Subtype.val ha
  have h2 : (P - Q) a = a := by
    rw [sub_apply, h1, sub_zero]
    exact a.2
  have h3 := (P - Q).le_opNorm a
  rw [h2] at h3
  by_contra h4
  have h5 : 0 < ‖(a : F)‖ := norm_pos_iff.2 fun h => h4 (Subtype.ext h)
  nlinarith

/-- The derivative of an involution at a fixed point is an involution. -/
theorem mfderiv_mfderiv_invol {T : X → X} (hT : Function.Involutive T) (hsm : ContMDiff I I ∞ T)
    {x : X} (hx : T x = x) (v : TangentSpace I x) :
    (mfderiv I I T x (mfderiv I I T x v : E) : E) = v := by
  have h1 := (hsm x).mdifferentiableAt (n := ∞) (by simp)
  have h2 := mfderiv_comp_apply_of_eq x h1 h1 hx v
  rw [hT.comp_self, mfderiv_id] at h2
  exact h2.symm

/-- **The dimension of the fixed set is locally constant.** -/
theorem eventually_finrank_normalSpace [FiniteDimensional ℝ E] [IsManifold I ∞ X] {T : X → X}
    (hT : Function.Involutive T) (hsm : ContMDiff I I ∞ T) {x₀ : X} (h₀ : T x₀ = x₀) :
    ∀ᶠ x in 𝓝 x₀, T x = x →
      finrank ℝ (normalSpace I T x) = finrank ℝ (normalSpace I T x₀) := by
  let B : X → E →L[ℝ] E := fun x => inTangentCoordinates I I id T (mfderiv I I T) x₀ x
  let A : X → E →L[ℝ] E := fun x => (1 / 2 : ℝ) • (.id ℝ E - B x)
  have hB : ContinuousAt B x₀ :=
    ((hsm x₀).mfderiv_const (m := 0) (by simp)).continuousAt
  have hA : ContinuousAt A x₀ :=
    ((continuousAt_const (y := ContinuousLinearMap.id ℝ E)).sub hB).const_smul (1 / 2 : ℝ)
  have hAf : ∀ x a, a ∈ OddFunctionTubes.fixedVectors (A x) ↔ B x a = -a := fun x a => by
    rw [OddFunctionTubes.mem_fixedVectors]
    change (1 / 2 : ℝ) • (a - B x a) = a ↔ _
    constructor
    · intro h
      have h1 : a - B x a = (2 : ℝ) • a := by
        rw [← h, smul_smul, h]
        norm_num
      rw [two_smul, sub_eq_iff_eq_add] at h1
      have h2 : a + (a + B x a) = a + 0 := by rw [← add_assoc, ← h1, add_zero]
      exact eq_neg_of_add_eq_zero_right (add_left_cancel h2)
    · intro h
      rw [h]
      module
  -- the coordinates of the tangent space at a fixed point
  have key : ∀ x ∈ (chartAt H₀ x₀).source, T x = x → (∀ a, A x (A x a) = A x a) ∧
      finrank ℝ (OddFunctionTubes.fixedVectors (A x)) = finrank ℝ (normalSpace I T x) := by
    intro x hx hTx
    have hx' : x ∈ (extChartAt I x₀).source := by rwa [extChartAt_source]
    let C : E →L[ℝ] E := mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) x
    let D : E →L[ℝ] E := mfderivWithin 𝓘(ℝ, E) I (extChartAt I x₀).symm (range I)
      (extChartAt I x₀ x)
    let J : E →L[ℝ] E := mfderiv I I T x
    have hCD : C.comp D = .id ℝ E := mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm' hx'
    have hDC : D.comp C = .id ℝ E := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' hx'
    have hJJ' : ∀ a, J (J a) = a := mfderiv_mfderiv_invol hT hsm hTx
    have hBx : B x = C.comp (J.comp D) := by
      have h1 := inTangentCoordinates_eq_mfderiv_comp_abuse (I := I) (I' := I) (f := id) (g := T)
        (ϕ := mfderiv I I T) (x₀ := x₀) (x := x) hx (by rwa [hTx, h₀])
      refine h1.trans ?_
      rw [hTx, h₀]
      rfl
    have hCD' : ∀ a, C (D a) = a := DFunLike.congr_fun hCD
    have hDC' : ∀ a, D (C a) = a := DFunLike.congr_fun hDC
    have hBB : ∀ a, B x (B x a) = a := fun a => by
      rw [hBx]
      change C (J (D (C (J (D a))))) = a
      rw [hDC', hJJ', hCD']
    refine ⟨fun a => ?_, ?_⟩
    · change (1 / 2 : ℝ) • ((1 / 2 : ℝ) • (a - B x a) - B x ((1 / 2 : ℝ) • (a - B x a))) =
        (1 / 2 : ℝ) • (a - B x a)
      rw [map_smul, map_sub, hBB]
      module
    · let e : E ≃ₗ[ℝ] E := .ofLinearMap (D : E →ₗ[ℝ] E) C (LinearMap.ext hDC') (LinearMap.ext hCD')
      have h1 : (OddFunctionTubes.fixedVectors (A x)).map (e : E →ₗ[ℝ] E) = normalSpace I T x := by
        ext w
        rw [Submodule.mem_map]
        constructor
        · rintro ⟨a, ha, rfl⟩
          have h2 := (hAf x a).1 ha
          rw [hBx] at h2
          change J (D a) = -D a
          rw [← map_neg, ← h2]
          exact (hDC' _).symm
        · intro hw
          refine ⟨C w, (hAf x _).2 ?_, hDC' w⟩
          rw [hBx]
          change C (J (D (C w))) = _
          rw [hDC']
          exact (congrArg C hw).trans (map_neg C w)
      rw [← h1]
      exact (LinearEquiv.submoduleMap e _).finrank_eq
  have h1 : ∀ᶠ x in 𝓝 x₀, ‖A x - A x₀‖ < 1 := by
    have h2 : ContinuousAt (fun x => ‖A x - A x₀‖) x₀ := (hA.sub continuousAt_const).norm
    refine h2.eventually_lt continuousAt_const ?_
    rw [sub_self, norm_zero]
    exact one_pos
  obtain ⟨h2, h3⟩ := key x₀ (mem_chart_source H₀ x₀) h₀
  filter_upwards [h1, (chartAt H₀ x₀).open_source.mem_nhds (mem_chart_source H₀ x₀)] with x h4 h5 h6
  obtain ⟨h7, h8⟩ := key x h5 h6
  rw [← h3, ← h8]
  exact le_antisymm (finrank_fixedVectors_le h2 h4)
    (finrank_fixedVectors_le h7 (by rwa [norm_sub_rev]))

/-- **The strata are open and closed in the fixed set.** -/
theorem isClopen_stratum [FiniteDimensional ℝ E] [IsManifold I ∞ X] {T : X → X}
    (hT : Function.Involutive T) (hsm : ContMDiff I I ∞ T) (q : ℕ) :
    IsClopen (Subtype.val ⁻¹' stratum I T q : Set {x | T x = x}) := by
  have h : IsLocallyConstant fun x : {x | T x = x} => finrank ℝ (normalSpace I T x.1) :=
    (IsLocallyConstant.iff_eventually_eq _).2 fun x =>
      (continuous_subtype_val.tendsto x).eventually (eventually_finrank_normalSpace hT hsm x.2)
        |>.mono fun y hy => hy y.2
  have h1 : (Subtype.val ⁻¹' stratum I T q : Set {x | T x = x}) =
      (fun x : {x | T x = x} => finrank ℝ (normalSpace I T x.1)) ⁻¹' {q} := by
    ext x
    exact ⟨fun h => h.2, fun h => ⟨x.2, h⟩⟩
  rw [h1]
  exact h.isClopen_fiber q

/-! ### The normal bundles in a Euclidean space -/

/-- The product of two operators is a smooth function of them. -/
theorem contDiff_prodMap (F G : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] :
    ContDiff ℝ ∞ fun p : (F →L[ℝ] F) × (G →L[ℝ] G) => p.1.prodMap p.2 :=
  (ContinuousLinearMap.prodMapL ℝ F F G G).contDiff

/-- The derivative of an equivariant map to a vector space with a linear involution `σ` at a fixed
point. -/
theorem mvfderiv_mfderiv_invol {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {T : X → X}
    {σ : V →L[ℝ] V} {θ : X → V} (hsm : ContMDiff I I ∞ T) (hθ : ContMDiff I 𝓘(ℝ, V) ∞ θ)
    (hθT : ∀ x, θ (T x) = σ (θ x)) {x : X} (hx : T x = x) (v : TangentSpace I x) :
    mvfderiv I θ x (mfderiv I I T x v : E) = σ (mvfderiv I θ x v) := by
  have h1 := mvfderiv_comp_apply_of_eq x ((hθ x).mdifferentiableAt (n := ∞) (by simp))
    ((hsm x).mdifferentiableAt (n := ∞) (by simp)) hx v
  have h2 := σ.mvfderiv_comp_apply ((hθ x).mdifferentiableAt (n := ∞) (by simp)) v
  have h3 : θ ∘ T = σ ∘ θ := funext hθT
  rw [h3] at h1
  exact h1.symm.trans h2

section Bundles

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- **The projection onto** `ν ⊕ ν ⊕ η`: the sum of two copies of the projection
`dR ∘ (1 - σ) / 2` onto the normal space of the fixed set and of the projection `1 - dR` onto the
normal space of the image of the retraction `R`. -/
def normalBundle (σ : V →L[ℝ] V) (R : V → V) (v : V) : V × V × V →L[ℝ] V × V × V :=
  (normalProj σ R v).prodMap ((normalProj σ R v).prodMap (.id ℝ V - fderiv ℝ R v))

theorem normalBundle_apply (σ : V →L[ℝ] V) (R : V → V) (v : V) (z : V × V × V) :
    normalBundle σ R v z =
      (normalProj σ R v z.1, normalProj σ R v z.2.1, z.2.2 - fderiv ℝ R v z.2.2) := rfl

theorem contDiffAt_normalBundle (σ : V →L[ℝ] V) {R : V → V} {v : V} (hR : ContDiffAt ℝ ∞ R v) :
    ContDiffAt ℝ ∞ (normalBundle σ R) v := by
  have h1 := contDiffAt_normalProj σ hR
  have h2 : ContDiffAt ℝ ∞ (fun v => .id ℝ V - fderiv ℝ R v) v :=
    contDiffAt_const.sub (hR.fderiv_right (by simp))
  exact (contDiff_prodMap V (V × V)).contDiffAt.comp v
    (h1.prodMk ((contDiff_prodMap V V).contDiffAt.comp v (h1.prodMk h2)))

theorem norm_le_one_of_symm {P : V →L[ℝ] V} (h1 : ∀ a, P (P a) = P a)
    (h2 : ∀ a b, ⟪P a, b⟫_ℝ = ⟪a, P b⟫_ℝ) : ‖P‖ ≤ 1 := by
  refine P.opNorm_le_bound zero_le_one fun a => ?_
  have h3 : ‖P a‖ ^ 2 ≤ ‖a‖ * ‖P a‖ := by
    rw [← real_inner_self_eq_norm_sq, h2, h1]
    exact real_inner_le_norm _ _
  rcases (norm_nonneg (P a)).eq_or_lt with h4 | h4
  · rw [← h4, one_mul]
    exact norm_nonneg a
  · rw [one_mul]
    nlinarith

theorem range_eq_fixedVectors {P : V →L[ℝ] V} (h : ∀ a, P (P a) = P a) :
    LinearMap.range (P : V →ₗ[ℝ] V) = OddFunctionTubes.fixedVectors P := by
  ext a
  exact ⟨by rintro ⟨b, rfl⟩; exact h b, fun ha => ⟨a, ha⟩⟩

variable {T : X → X} {σ : V →L[ℝ] V} {θ : X → V} {O : Set V} {r : V → X}

namespace IsOrthogonalRetraction

variable (hr : IsOrthogonalRetraction I T σ θ O r) (hθ : ContMDiff I 𝓘(ℝ, V) ∞ θ)
include hr hθ

theorem fderiv_retr_mvfderiv (x : X) (u : TangentSpace I x) :
    fderiv ℝ (θ ∘ r) (θ x) (mvfderiv I θ x u) = mvfderiv I θ x u :=
  hr.fderiv_comp_apply hθ hθ x u

/-- The vectors fixed by `d(θ ∘ r)` at `θ(x)` are those tangent to `θ(X)`. -/
theorem fderiv_retr_eq_iff (x : X) {a : V} :
    fderiv ℝ (θ ∘ r) (θ x) a = a ↔ ∃ u : TangentSpace I x, mvfderiv I θ x u = a := by
  constructor
  · intro h
    obtain ⟨u, hu⟩ := hr.exists_fderiv_eq hθ x a
    exact ⟨u, hu.symm.trans h⟩
  · rintro ⟨u, rfl⟩
    exact hr.fderiv_retr_mvfderiv hθ x u

theorem fderiv_retr_idem (x : X) (a : V) :
    fderiv ℝ (θ ∘ r) (θ x) (fderiv ℝ (θ ∘ r) (θ x) a) = fderiv ℝ (θ ∘ r) (θ x) a := by
  obtain ⟨u, hu⟩ := hr.exists_fderiv_eq hθ x a
  rw [hu, hr.fderiv_retr_mvfderiv hθ]

theorem contDiffAt_retr {v : V} (hv : v ∈ O) : ContDiffAt ℝ ∞ (θ ∘ r) v :=
  hr.contDiffAt_comp hθ hv

variable (hθT : ∀ x, θ (T x) = σ (θ x))
include hθT

theorem fderiv_retr_invol {x : X} (hx : T x = x) (a : V) :
    fderiv ℝ (θ ∘ r) (θ x) (σ a) = σ (fderiv ℝ (θ ∘ r) (θ x) a) := by
  have h4 := ((hr.contDiffAt_retr hθ (hr.apply_mem x)).differentiableAt (by simp)).hasFDerivAt
  have hσ : σ (θ x) = θ x := by rw [← hθT, hx]
  have h5 : HasFDerivAt (θ ∘ r) (fderiv ℝ (θ ∘ r) (θ x)) (σ (θ x)) := by rwa [hσ]
  have h6 : (θ ∘ r) ∘ σ =ᶠ[𝓝 (θ x)] σ ∘ (θ ∘ r) := by
    filter_upwards [hr.isOpen.mem_nhds (hr.apply_mem x)] with v hv
    exact (congrArg θ (hr.retr_invol v hv)).trans (hθT _)
  exact DFunLike.congr_fun ((h5.comp (θ x) σ.hasFDerivAt).unique
    ((σ.hasFDerivAt.comp (θ x) h4).congr_of_eventuallyEq h6)) a

variable (hσ : ∀ v, σ (σ v) = v)
include hσ

/-- The vectors fixed by `normalProj` at a fixed point. -/
theorem normalProj_eq_iff {x : X} (hx : T x = x) {a : V} : normalProj σ (θ ∘ r) (θ x) a = a ↔
    fderiv ℝ (θ ∘ r) (θ x) a = a ∧ σ a = -a := by
  have h1 := hr.fderiv_retr_idem hθ x
  have h2 := hr.fderiv_retr_invol hθ hθT hx
  rw [normalProj_apply, h2]
  constructor
  · intro h
    constructor
    · conv_lhs => rw [← h]
      rw [map_smul, map_sub, h1, h2, h1]
      exact h
    · conv_lhs => rw [← h]
      conv_rhs => rw [← h]
      rw [map_smul, map_sub, hσ, ← smul_neg, neg_sub]
  · rintro ⟨h3, h4⟩
    rw [h3, h4]
    module

theorem normalProj_idem {x : X} (hx : T x = x) (a : V) :
    normalProj σ (θ ∘ r) (θ x) (normalProj σ (θ ∘ r) (θ x) a) =
      normalProj σ (θ ∘ r) (θ x) a := by
  have h1 := hr.fderiv_retr_idem hθ x
  have h2 := hr.fderiv_retr_invol hθ hθT hx
  refine (hr.normalProj_eq_iff hθ hθT hσ hx).2 ⟨?_, ?_⟩
  · rw [normalProj_apply, h2, map_smul, map_sub, h1, h2, h1]
  · rw [normalProj_apply, h2, map_smul, map_sub, hσ, ← smul_neg, neg_sub]

/-- **The image of** `normalProj` at a fixed point is the image of the normal space `ν_x`. -/
theorem normalProj_eq_iff_exists (hsm : ContMDiff I I ∞ T)
    (hθi : ∀ x, Function.Injective (mvfderiv I θ x)) {x : X} (hx : T x = x) {a : V} :
    normalProj σ (θ ∘ r) (θ x) a = a ↔ ∃ u ∈ normalSpace I T x, mvfderiv I θ x u = a := by
  have h1 := fun u => mvfderiv_mfderiv_invol hsm hθ hθT hx u
  have h2 : ∀ u : TangentSpace I x, mvfderiv I θ x (-(u : E)) = -mvfderiv I θ x u :=
    fun u => map_neg (mvfderiv I θ x) u
  rw [hr.normalProj_eq_iff hθ hθT hσ hx, hr.fderiv_retr_eq_iff hθ]
  constructor
  · rintro ⟨⟨u, rfl⟩, h3⟩
    exact ⟨u, hθi x ((h1 u).trans (h3.trans (h2 u).symm)), rfl⟩
  · rintro ⟨u, hu, rfl⟩
    refine ⟨⟨u, rfl⟩, (h1 u).symm.trans ?_⟩
    exact (congrArg (mvfderiv I θ x) hu).trans (h2 u)

theorem finrank_fixedVectors_normalProj (hsm : ContMDiff I I ∞ T)
    (hθi : ∀ x, Function.Injective (mvfderiv I θ x)) {x : X} (hx : T x = x) :
    finrank ℝ (OddFunctionTubes.fixedVectors (normalProj σ (θ ∘ r) (θ x))) =
      finrank ℝ (normalSpace I T x) := by
  have h1 : (normalSpace I T x).map (mvfderiv I θ x : TangentSpace I x →ₗ[ℝ] V) =
      OddFunctionTubes.fixedVectors (normalProj σ (θ ∘ r) (θ x)) := by
    ext a
    rw [Submodule.mem_map, OddFunctionTubes.mem_fixedVectors,
      hr.normalProj_eq_iff_exists hθ hθT hσ hsm hθi hx]
    rfl
  rw [← h1]
  exact (Submodule.equivMapOfInjective _ (hθi x) _).finrank_eq.symm

omit hθT hσ in
theorem finrank_fixedVectors_retr (hθi : ∀ x, Function.Injective (mvfderiv I θ x)) (x : X) :
    finrank ℝ (OddFunctionTubes.fixedVectors (fderiv ℝ (θ ∘ r) (θ x))) = finrank ℝ E := by
  have h1 : LinearMap.range (mvfderiv I θ x : TangentSpace I x →ₗ[ℝ] V) =
      OddFunctionTubes.fixedVectors (fderiv ℝ (θ ∘ r) (θ x)) := by
    ext a
    rw [OddFunctionTubes.mem_fixedVectors, hr.fderiv_retr_eq_iff hθ]
    rfl
  rw [← h1]
  exact LinearMap.finrank_range_of_inj (hθi x)

theorem normalBundle_idem {x : X} (hx : T x = x) (z : V × V × V) :
    normalBundle σ (θ ∘ r) (θ x) (normalBundle σ (θ ∘ r) (θ x) z) =
      normalBundle σ (θ ∘ r) (θ x) z := by
  simp only [normalBundle_apply, hr.normalProj_idem hθ hθT hσ hx, map_sub,
    hr.fderiv_retr_idem hθ, sub_self, sub_zero]

theorem norm_normalBundle_le [FiniteDimensional ℝ E] (hσi : ∀ a b, ⟪σ a, σ b⟫_ℝ = ⟪a, b⟫_ℝ)
    {x : X} (hx : T x = x) : ‖normalBundle σ (θ ∘ r) (θ x)‖ ≤ 1 := by
  have h1 := hr.inner_fderiv hθ x
  have h2 := hr.fderiv_retr_invol hθ hθT hx
  have h3 : ∀ a b, ⟪σ a, b⟫_ℝ = ⟪a, σ b⟫_ℝ := fun a b => by rw [← hσi a (σ b), hσ]
  have h4 : ‖normalProj σ (θ ∘ r) (θ x)‖ ≤ 1 :=
    norm_le_one_of_symm (hr.normalProj_idem hθ hθT hσ hx) fun a b => by
      rw [normalProj_apply, normalProj_apply, real_inner_smul_left, real_inner_smul_right,
        inner_sub_left, inner_sub_right, h1, h1, h3, h2]
  have h5 : ‖.id ℝ V - fderiv ℝ (θ ∘ r) (θ x)‖ ≤ 1 := by
    refine norm_le_one_of_symm (fun a => ?_) fun a b => ?_
    · change a - fderiv ℝ (θ ∘ r) (θ x) a - fderiv ℝ (θ ∘ r) (θ x)
        (a - fderiv ℝ (θ ∘ r) (θ x) a) = a - fderiv ℝ (θ ∘ r) (θ x) a
      rw [map_sub, hr.fderiv_retr_idem hθ, sub_self, sub_zero]
    · change ⟪a - fderiv ℝ (θ ∘ r) (θ x) a, b⟫_ℝ = ⟪a, b - fderiv ℝ (θ ∘ r) (θ x) b⟫_ℝ
      rw [inner_sub_left, inner_sub_right, h1]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => ?_
  rw [one_mul, normalBundle_apply]
  have h6 : ∀ (P : V →L[ℝ] V), ‖P‖ ≤ 1 → ∀ a, ‖P a‖ ≤ ‖a‖ := fun P hP a =>
    (P.le_opNorm a).trans (mul_le_of_le_one_left (norm_nonneg a) hP)
  exact max_le_max (h6 _ h4 _) (max_le_max (h6 _ h4 _) (h6 _ h5 _))

/-- **The rank of** `ν ⊕ ν ⊕ η` at a fixed point is `2 dim ν_x + dim V - dim X`. -/
theorem finrank_range_normalBundle [FiniteDimensional ℝ V]
    (hsm : ContMDiff I I ∞ T)
    (hθi : ∀ x, Function.Injective (mvfderiv I θ x)) {x : X} (hx : T x = x) :
    finrank ℝ (LinearMap.range
      (normalBundle σ (θ ∘ r) (θ x) : V × V × V →ₗ[ℝ] V × V × V)) + finrank ℝ E =
        2 * finrank ℝ (normalSpace I T x) + finrank ℝ V := by
  let N : V →ₗ[ℝ] V := normalProj σ (θ ∘ r) (θ x)
  let D : V →ₗ[ℝ] V := fderiv ℝ (θ ∘ r) (θ x)
  have h1 : LinearMap.range (normalBundle σ (θ ∘ r) (θ x) : V × V × V →ₗ[ℝ] V × V × V) =
      (LinearMap.range N).prod ((LinearMap.range N).prod (LinearMap.range (.id - D))) := by
    rw [← LinearMap.range_prodMap, ← LinearMap.range_prodMap]
    rfl
  have hD : ∀ a, D (D a) = D a := hr.fderiv_retr_idem hθ x
  have h2 : LinearMap.range (.id - D) = LinearMap.ker D := by
    ext a
    constructor
    · rintro ⟨b, rfl⟩
      change D (b - D b) = 0
      rw [map_sub, hD, sub_self]
    · intro ha
      refine ⟨a, ?_⟩
      change a - D a = a
      rw [LinearMap.mem_ker.1 ha, sub_zero]
  have h3 : finrank ℝ (LinearMap.range N) = finrank ℝ (normalSpace I T x) := by
    rw [← hr.finrank_fixedVectors_normalProj hθ hθT hσ hsm hθi hx,
      ← range_eq_fixedVectors (hr.normalProj_idem hθ hθT hσ hx)]
  have h4 : finrank ℝ (LinearMap.range D) = finrank ℝ E := by
    rw [← hr.finrank_fixedVectors_retr hθ hθi x,
      ← range_eq_fixedVectors (hr.fderiv_retr_idem hθ x)]
  have h5 := LinearMap.finrank_range_add_finrank_ker D
  rw [h1, (Submodule.prodEquiv _ _).finrank_eq, finrank_prod,
    (Submodule.prodEquiv _ _).finrank_eq, finrank_prod, h2, h3]
  omega

end IsOrthogonalRetraction

/-- **The projections onto** `ν ⊕ ν ⊕ η` over the stratum of codimension `q` of the fixed set. -/
def stratumProj (hr : IsOrthogonalRetraction I T σ θ O r) (hθ : ContMDiff I 𝓘(ℝ, V) ∞ θ) (q : ℕ) :
    C(stratum I T q, V × V × V →L[ℝ] V × V × V) where
  toFun x := normalBundle σ (θ ∘ r) (θ x)
  continuous_toFun := continuous_iff_continuousAt.2 fun x =>
    (contDiffAt_normalBundle σ (hr.contDiffAt_retr hθ (hr.apply_mem x.1))).continuousAt.comp
      (f := fun x : stratum I T q => θ x) (hθ.continuous.comp continuous_subtype_val).continuousAt

end Bundles

end TopComb.NormalFieldCuts
