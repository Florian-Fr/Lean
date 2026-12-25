module

public import TopComb.StageTangent.RealRepresentations
public import TopComb.StageLocalization.FixedTubes
public import TopComb.TransformationGroups.CompactSmoothEmbedding

/-!
# The complexified tangent bundle as an equivariant bundle

Let the circle act smoothly on the manifold `M`. A tangent model of `M` is an equivariant complex
vector bundle `E` in `ℂⁿ` over `M` with a conjugation `J` of `ℂⁿ`, and an equivariant map
`L : TM → ℂⁿ`, linear and injective on the tangent spaces, with values in the fixed space of `J`,
such that `E_x = {L(a) + i L(b) | a, b ∈ T_x M}`. So `E` is isomorphic to `TM ⊗ ℂ`.

Every closed manifold with a smooth circle action has a tangent model. For an equivariant embedding
`θ` in an orthogonal representation the map `L` is the differential of `θ`, composed with a
diagonalization of the representation over `ℂ`.

* `TopComb.StageTangent.TangentModel`: tangent models;
* `TopComb.StageTangent.exists_tangentModel`: existence;
* `TopComb.StageTangent.TangentModel.hasRank`: the rank is the dimension of `M`.
-/

@[expose] public section

noncomputable section

open Set Function Manifold MulAction TauCeti Module Bundle Topology

open scoped ContDiff Manifold ComplexConjugate

namespace TopComb.StageTangent

open ComplexProjectionBundle StageLocalization

variable {n : ℕ} {EM : Type} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type}
  [TopologicalSpace HM] (IM : ModelWithCorners ℝ EM HM) {M : Type} [TopologicalSpace M]
  [ChartedSpace HM M] [MulAction Circle M]

/-- Two vectors `u`, `v` that are fixed by a conjugation are zero if `u + i v = 0`. -/
theorem eq_zero_of_add_I_smul {J : EuclideanSpace ℂ (Fin n) →ₗ⋆[ℂ] EuclideanSpace ℂ (Fin n)}
    {u v : EuclideanSpace ℂ (Fin n)} (hu : J u = u) (hv : J v = v) (h : u + Complex.I • v = 0) :
    u = 0 ∧ v = 0 := by
  have h₁ := congrArg J h
  rw [map_add, map_smulₛₗ, hu, hv, Complex.conj_I, neg_smul, map_zero] at h₁
  have h₂ : (2 : ℂ) • u = 0 := by linear_combination (norm := module) h + h₁
  have h₃ := (smul_eq_zero.1 h₂).resolve_left two_ne_zero
  rw [h₃, zero_add] at h
  exact ⟨h₃, (smul_eq_zero.1 h).resolve_left Complex.I_ne_zero⟩

/-- **A tangent model**: an equivariant complex vector bundle `E` in `ℂⁿ` with a conjugation and an
equivariant map `L : TM → ℂⁿ` to the fixed space of the conjugation, linear and injective on the
tangent spaces, such that `E_x = {L(a) + i L(b) | a, b ∈ T_x M}`. -/
structure TangentModel [IsManifold IM 1 M] (E : CircleBundle M n) extends RealStructure E where
  /-- The map `L`. -/
  map : C(TangentBundle IM M, EuclideanSpace ℂ (Fin n))
  isLinearMap : ∀ x, IsLinearMap ℝ fun v : TangentSpace IM x ↦ map ⟨x, v⟩
  eq_zero : ∀ x (v : TangentSpace IM x), map ⟨x, v⟩ = 0 → v = 0
  map_smul : ∀ (g : Circle) x (v : TangentSpace IM x),
    map ⟨g • x, mfderiv IM IM (g • · : M → M) x v⟩ = weightOp E.weight g (map ⟨x, v⟩)
  op_map : ∀ p, op (map p) = map p
  mem_fiber : ∀ x w, w ∈ E.bundle.fiber x ↔
    ∃ a b : TangentSpace IM x, map ⟨x, a⟩ + Complex.I • map ⟨x, b⟩ = w

namespace TangentModel

variable {IM} [IsManifold IM 1 M] {E : CircleBundle M n} (T : TangentModel IM E)

/-- The map `L` on a tangent space. -/
def fiberMap (x : M) : TangentSpace IM x →ₗ[ℝ] EuclideanSpace ℂ (Fin n) := (T.isLinearMap x).mk' _

@[simp] theorem fiberMap_apply (x : M) (v : TangentSpace IM x) :
    T.fiberMap x v = T.map ⟨x, v⟩ := rfl

/-- The image of the tangent space is contained in the fibre. -/
theorem map_mem (x : M) (v : TangentSpace IM x) : T.map ⟨x, v⟩ ∈ E.bundle.fiber x :=
  (T.mem_fiber x _).2 ⟨v, 0, by rw [(T.isLinearMap x).map_zero, smul_zero, add_zero]⟩

/-- The sum `E_x = L(T_x M) ⊕ i L(T_x M)` is direct. -/
theorem eq_zero_of_add {x : M} {a b : TangentSpace IM x}
    (h : T.map ⟨x, a⟩ + Complex.I • T.map ⟨x, b⟩ = 0) : a = 0 ∧ b = 0 :=
  (eq_zero_of_add_I_smul (T.op_map _) (T.op_map _) h).imp (T.eq_zero x a) (T.eq_zero x b)

/-- The fibre `E_x` is the complexification of the tangent space `T_x M`: the map
`(a, b) ↦ L(a) + i L(b)` is a real linear isomorphism. -/
def fiberEquiv (x : M) : (TangentSpace IM x × TangentSpace IM x) ≃ₗ[ℝ] E.bundle.fiber x :=
  LinearEquiv.ofBijective
    { toFun := fun p ↦ ⟨T.map ⟨x, p.1⟩ + Complex.I • T.map ⟨x, p.2⟩,
        (T.mem_fiber x _).2 ⟨p.1, p.2, rfl⟩⟩
      map_add' := fun p q ↦ Subtype.ext (by
        change T.fiberMap x (p.1 + q.1) + Complex.I • T.fiberMap x (p.2 + q.2) =
          (T.fiberMap x p.1 + Complex.I • T.fiberMap x p.2) +
            (T.fiberMap x q.1 + Complex.I • T.fiberMap x q.2)
        rw [map_add, map_add, smul_add]
        abel)
      map_smul' := fun c p ↦ Subtype.ext (by
        change T.fiberMap x (c • p.1) + Complex.I • T.fiberMap x (c • p.2) =
          c • (T.fiberMap x p.1 + Complex.I • T.fiberMap x p.2)
        rw [LinearMap.map_smul, LinearMap.map_smul, smul_add, smul_comm]) }
    ⟨(injective_iff_map_eq_zero _).2 fun p hp ↦
      Prod.ext_iff.2 (T.eq_zero_of_add (congrArg Subtype.val hp)), fun w ↦ by
        obtain ⟨a, b, h⟩ := (T.mem_fiber x _).1 w.2
        exact ⟨(a, b), Subtype.ext h⟩⟩

include T in
/-- **The rank of a tangent model** is the dimension of the manifold. -/
theorem hasRank [FiniteDimensional ℝ EM] : E.bundle.HasRank (finrank ℝ EM) := fun x ↦ by
  have h := (T.fiberEquiv x).finrank_eq
  rw [finrank_real_of_complex] at h
  change finrank ℝ (EM × EM) = _ at h
  rw [finrank_prod] at h
  omega

end TangentModel

/-! ### Existence -/

section Existence

variable {IM} [FiniteDimensional ℝ EM] [IM.Boundaryless] [IsManifold IM ∞ M]

omit [IM.Boundaryless] in
/-- An equivariant map from the tangent bundle to `ℂⁿ` that is linear and injective on the tangent
spaces, with values in the fixed space of a conjugation, gives a tangent model. -/
theorem exists_tangentModel_of_map (k : Fin n → ℤ)
    (J : EuclideanSpace ℂ (Fin n) →ₗ⋆[ℂ] EuclideanSpace ℂ (Fin n)) (hJ : ∀ v, J (J v) = v)
    (hJk : ∀ g v, J (weightOp k g v) = weightOp k g (J v))
    (L : C(TangentBundle IM M, EuclideanSpace ℂ (Fin n)))
    (hL : ∀ x, IsLinearMap ℝ fun v : TangentSpace IM x ↦ L ⟨x, v⟩)
    (hL₀ : ∀ x (v : TangentSpace IM x), L ⟨x, v⟩ = 0 → v = 0)
    (hLk : ∀ (g : Circle) x (v : TangentSpace IM x),
      L ⟨g • x, mfderiv IM IM (g • · : M → M) x v⟩ = weightOp k g (L ⟨x, v⟩))
    (hLJ : ∀ p, J (L p) = L p) :
    ∃ E : CircleBundle M n, Nonempty (TangentModel IM E) := by
  have hI (x : M) (a b : TangentSpace IM x) (h : L ⟨x, a⟩ + Complex.I • L ⟨x, b⟩ = 0) :
      a = 0 ∧ b = 0 :=
    (eq_zero_of_add_I_smul (hLJ _) (hLJ _) h).imp (hL₀ x a) (hL₀ x b)
  let l (x : M) : TangentSpace IM x →ₗ[ℝ] EuclideanSpace ℂ (Fin n) := (hL x).mk' _
  have hl (x : M) (v : TangentSpace IM x) : l x v = L ⟨x, v⟩ := rfl
  let U (x : M) : Submodule ℂ (EuclideanSpace ℂ (Fin n)) :=
    { carrier := {w | ∃ a b : TangentSpace IM x, l x a + Complex.I • l x b = w}
      zero_mem' := ⟨0, 0, by rw [map_zero, smul_zero, add_zero]⟩
      add_mem' := by
        rintro _ _ ⟨a, b, rfl⟩ ⟨a', b', rfl⟩
        refine ⟨a + a', b + b', ?_⟩
        rw [map_add, map_add, smul_add]
        abel
      smul_mem' := by
        rintro c _ ⟨a, b, rfl⟩
        refine ⟨c.re • a - c.im • b, c.re • b + c.im • a, ?_⟩
        rw [map_sub, map_add, LinearMap.map_smul, LinearMap.map_smul, LinearMap.map_smul,
          LinearMap.map_smul]
        ext i
        change ((c.re : ℝ) • l x a i - (c.im : ℝ) • l x b i) +
          Complex.I * ((c.re : ℝ) • l x b i + (c.im : ℝ) • l x a i) =
            c * (l x a i + Complex.I * l x b i)
        simp only [Complex.real_smul]
        nth_rewrite 5 [← Complex.re_add_im c]
        linear_combination (-(c.im : ℂ) * l x b i) * Complex.I_mul_I }
  obtain ⟨E, hE⟩ := exists_bundle_of_frames U fun x₀ ↦ by
    let e := trivializationAt EM (TangentSpace IM : M → Type) x₀
    have hx₀ : x₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
    let b := toEuclidean (E := EM × EM)
    let s (x : M) : EM →ₗ[ℝ] EuclideanSpace ℂ (Fin n) := (l x).comp (e.symmL ℝ x).toLinearMap
    let B (x : M) : EuclideanSpace ℝ (Fin (finrank ℝ (EM × EM))) →L[ℝ] EuclideanSpace ℂ (Fin n) :=
      LinearMap.toContinuousLinearMap
        { toFun := fun w ↦ s x (b.symm w).1 + Complex.I • s x (b.symm w).2
          map_add' := fun v w ↦ by
            rw [map_add, Prod.fst_add, Prod.snd_add, map_add, map_add, smul_add]
            abel
          map_smul' := fun c v ↦ by
            rw [map_smul, Prod.smul_fst, Prod.smul_snd, LinearMap.map_smul, LinearMap.map_smul,
              RingHom.id_apply, smul_add, smul_comm] }
    have hs (x : M) (hx : x ∈ e.baseSet) (w) : s x w = L ⟨x, e.symm x w⟩ :=
      congrArg (fun v ↦ L ⟨x, v⟩) (e.symmL_apply hx w)
    have hsc (w : EM) : ContinuousAt (fun x ↦ s x w) x₀ := by
      have h₁ : ContinuousAt (fun x ↦ L (e.toOpenPartialHomeomorph.symm (x, w))) x₀ :=
        L.continuous.continuousAt.comp (ContinuousAt.comp (f := fun x ↦ (x, w))
          (e.toOpenPartialHomeomorph.continuousAt_symm (e.mem_target.2 hx₀))
            (continuousAt_id.prodMk continuousAt_const))
      refine h₁.congr ?_
      filter_upwards [e.open_baseSet.mem_nhds hx₀] with x hx
      rw [hs x hx]
      exact congrArg L (e.mk_symm hx _).symm
    refine ⟨_, B, continuousAt_clm_apply.2 fun w ↦
      (hsc _).add ((hsc _).const_smul Complex.I), ?_⟩
    filter_upwards [e.open_baseSet.mem_nhds hx₀] with x hx
    have he (w : EM) : e.symm x w = (e.linearEquivAt ℝ x hx).symm w := rfl
    refine ⟨(injective_iff_map_eq_zero _).2 fun w hw ↦ ?_, fun z ↦ ⟨?_, ?_⟩⟩
    · change s x (b.symm w).1 + Complex.I • s x (b.symm w).2 = 0 at hw
      rw [hs x hx, hs x hx] at hw
      obtain ⟨h₂, h₃⟩ := hI x _ _ hw
      rw [he] at h₂ h₃
      exact b.symm.map_eq_zero_iff.1 (Prod.ext ((e.linearEquivAt ℝ x hx).symm.map_eq_zero_iff.1 h₂)
        ((e.linearEquivAt ℝ x hx).symm.map_eq_zero_iff.1 h₃))
    · rintro ⟨u, v, rfl⟩
      refine ⟨b (e.linearEquivAt ℝ x hx u, e.linearEquivAt ℝ x hx v), ?_⟩
      change s x (b.symm _).1 + Complex.I • s x (b.symm _).2 = _
      rw [b.symm_apply_apply, hs x hx, hs x hx, he, he, LinearEquiv.symm_apply_apply,
        LinearEquiv.symm_apply_apply]
      rfl
    · rintro ⟨w, rfl⟩
      exact ⟨_, _, rfl⟩
  have hE' (x : M) (w) : w ∈ E.fiber x ↔
      ∃ a b : TangentSpace IM x, L ⟨x, a⟩ + Complex.I • L ⟨x, b⟩ = w := by
    rw [hE]
    rfl
  refine ⟨⟨E, k, fun g x w hw ↦ ?_⟩, ⟨⟨⟨J, hJ, hJk, fun x w hw ↦ ?_⟩, L, hL, hL₀, hLk, hLJ, hE'⟩⟩⟩
  · obtain ⟨a, b, rfl⟩ := (hE' x w).1 hw
    exact (hE' _ _).2 ⟨mfderiv IM IM (g • · : M → M) x a, mfderiv IM IM (g • · : M → M) x b, by
      rw [hLk, hLk, map_add, _root_.map_smul]⟩
  · obtain ⟨a, b, rfl⟩ := (hE' x w).1 hw
    refine (hE' _ _).2 ⟨a, -b, ?_⟩
    rw [map_add, map_smulₛₗ, hLJ, hLJ, (hL x).map_neg, Complex.conj_I, smul_neg, neg_smul]

/-- **Every closed manifold with a smooth circle action has a tangent model.** -/
theorem exists_tangentModel [T2Space M] [CompactSpace M] [SecondCountableTopology M]
    [ContMDiffSMul (𝓡 1) IM ∞ Circle M] :
    ∃ (n : ℕ) (E : CircleBundle M n), Nonempty (TangentModel IM E) := by
  obtain ⟨n, ρ, θ, hρ, hθ, hθρ⟩ :=
    exists_equivariant_smoothEmbedding (G := Circle) (𝓡 1) IM (M := M)
  obtain ⟨k, S, J, hS, hSk, hJ, hJk, hJS⟩ := exists_diagonalization ρ hρ
  let V := EuclideanSpace ℝ (Fin n)
  have hd : MDifferentiable IM 𝓘(ℝ, V) θ := hθ.contMDiff.mdifferentiable (by simp)
  have hinj (x : M) : Injective (mfderiv IM 𝓘(ℝ, V) θ x) :=
    hθ.isImmersion.mfderiv_injective (by simp) x
  let D (p : TangentBundle IM M) : V := mfderiv IM 𝓘(ℝ, V) θ p.proj p.2
  have hD : Continuous D :=
    (contMDiff_snd_tangentBundle_modelSpace V 𝓘(ℝ, V) (n := 0)).continuous.comp
      (hθ.contMDiff.continuous_tangentMap (by simp))
  refine ⟨n, exists_tangentModel_of_map k J hJ hJk ⟨fun p ↦ S (D p), S.continuous.comp hD⟩
    (fun x ↦ ⟨fun v w ↦ ?_, fun c v ↦ ?_⟩) (fun x v h ↦ ?_) (fun g x v ↦ ?_) fun p ↦ hJS _⟩
  · exact (congrArg S (map_add (mfderiv IM 𝓘(ℝ, V) θ x) v w)).trans (map_add S _ _)
  · exact (congrArg S (_root_.map_smul (mfderiv IM 𝓘(ℝ, V) θ x) c v)).trans
      (_root_.map_smul S c _)
  · exact hinj x ((hS (h.trans (map_zero S).symm)).trans (map_zero _).symm)
  · refine Eq.trans (congrArg S ?_) (hSk g _)
    have hg : MDifferentiable IM IM (g • · : M → M) :=
      (ContMDiffSMul.contMDiff_const_smul (I := 𝓡 1) (n := ∞) g).mdifferentiable (by simp)
    have h₁ : θ ∘ (g • · : M → M) = orthogonalOp ρ g ∘ θ := funext fun y ↦ hθρ g y
    refine (mfderiv_comp_apply x (hd (g • x)) (hg x) v).symm.trans ?_
    refine (congrArg (fun f : M → V ↦ (mfderiv IM 𝓘(ℝ, V) f x : EM →L[ℝ] V) v) h₁).trans ?_
    refine (mfderiv_comp_apply x (orthogonalOp ρ g).mdifferentiableAt (hd x) v).trans ?_
    exact congrArg (fun A : V →L[ℝ] V ↦ A ((mfderiv IM 𝓘(ℝ, V) θ x : EM →L[ℝ] V) v))
      (orthogonalOp ρ g).mfderiv_eq

end Existence

end TopComb.StageTangent
