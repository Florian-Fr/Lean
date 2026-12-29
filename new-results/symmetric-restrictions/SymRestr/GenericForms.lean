module

public import SymRestr.Forms
public import SymRestr.Lib.Slices
public import TopComb.Dimension.DifferentiableImages
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Normed.Module.Multilinear.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-!
# Generic forms have no symmetric restrictions in small dimensions

Let `K` be a linear space of tuples `(Q₁, …, Qₘ)` of forms on a Euclidean space `U` of dimension
`k`, invariant under the exponentials of a linear space `𝔥` of skew operators. If the codimension of
`K` exceeds `kn - k(k+1)/2 - dim 𝔥`, then the tuples of forms `(P₁, …, Pₘ)` on an `n`-dimensional
Euclidean space `E` for which no linear isometry `X : U → E` has `(P₁ ∘ X, …, Pₘ ∘ X) ∈ K` form an
open dense set (`SymRestr.isOpen_dense_no_restriction`). For the space `K` of the invariant tuples
of a closed group `H` with the Lie algebra `𝔥` this is Lemma 2.1(ii) of the manuscript: the
codimension of `K` is the rank of the bundle, and the number is the dimension of its base.
-/

@[expose] public section

noncomputable section

open Set Topology Module NormedSpace

namespace SymRestr

variable {U V E Z : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] {d : ℕ}

namespace Form

/-- A form is a differentiable function. -/
theorem differentiable (Q : Form V d) : Differentiable ℝ fun y => Q y := by
  obtain ⟨M, hM⟩ := mem_formSpace_iff.1 Q.2
  have : (fun y => Q y) = fun y => M fun _ => y := funext hM
  rw [this]
  exact fun y => (M.hasFDerivAt _).differentiableAt.comp y
    (differentiableAt_pi.2 fun _ => differentiableAt_id)

/-- Every linear functional on the space of forms is a linear combination of evaluations. -/
theorem mem_span_eval [FiniteDimensional ℝ V] (ℓ : Dual ℝ (Form V d)) :
    ℓ ∈ Submodule.span ℝ (range fun (y : V) =>
      ({ toFun := fun Q => Q y, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } :
        Dual ℝ (Form V d))) := by
  set T := Submodule.span ℝ (range fun (y : V) =>
      ({ toFun := fun Q => Q y, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } :
        Dual ℝ (Form V d)))
  have h : T.dualCoannihilator = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun Q hQ => ext fun y => ?_
    exact (Submodule.mem_dualCoannihilator _).1 hQ _ (Submodule.subset_span ⟨y, rfl⟩)
  have h2 : T = ⊤ := by
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := T), h]
    exact Submodule.dualAnnihilator_bot
  exact h2 ▸ Submodule.mem_top

/-- If the values `f(z)(y)` are differentiable functions of `z`, then so is `ℓ(f(z))` for every
linear functional `ℓ` on the space of forms. -/
theorem differentiable_dual [FiniteDimensional ℝ V] {f : Z → Form V d}
    (h : ∀ y, Differentiable ℝ fun z => f z y) (ℓ : Dual ℝ (Form V d)) :
    Differentiable ℝ fun z => ℓ (f z) := by
  induction mem_span_eval ℓ using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨y, rfl⟩ := hx
    exact h y
  | zero => exact differentiable_const 0
  | add _ _ _ _ h1 h2 => exact h1.add h2
  | smul c _ _ h1 => exact h1.const_mul c

end Form

variable {m : ℕ} {d : Fin m → ℕ}

theorem isClosed_setOf_restriction_mem [FiniteDimensional ℝ U] [FiniteDimensional ℝ E]
    (K : Submodule ℝ (∀ i, Form U (d i))) :
    IsClosed {P : ∀ i, Form E (d i) | ∃ X : U →ₗᵢ[ℝ] E,
      (fun i => (P i).comp X.toContinuousLinearMap) ∈ K} := by
  have hc : Continuous fun p : (∀ i, Form E (d i)) × (U →ₗᵢ[ℝ] E) =>
      fun i => (p.1 i).comp p.2.toContinuousLinearMap :=
    continuous_pi fun i => Form.continuous_comp.comp
      (f := fun p : (∀ i, Form E (d i)) × (U →ₗᵢ[ℝ] E) => (p.1 i, p.2.toContinuousLinearMap))
      (((continuous_apply i).comp continuous_fst).prodMk
        (continuous_toContinuousLinearMap.comp continuous_snd))
  have h := isClosedMap_fst_of_compactSpace _
    ((Submodule.isClosed_of_finiteDimensional K).preimage hc)
  convert h using 1
  ext P
  simp

variable [FiniteDimensional ℝ U] [FiniteDimensional ℝ E]

local notation "𝔬(" V ")" => skewAdjoint.submodule ℝ (V →L[ℝ] V)

theorem exp_neg_apply_exp (C : E →L[ℝ] E) (y : E) : exp (-C) (exp C y) = y := by
  have : NormedAlgebra ℚ (E →L[ℝ] E) := .restrictScalars ℚ ℝ _
  have h : exp (-C) * exp C = 1 := by
    rw [← exp_add_of_commute (Commute.refl C).neg_left, neg_add_cancel, exp_zero]
  exact congrArg (fun B : E →L[ℝ] E => B y) h

theorem exp_apply_exp_neg (C : E →L[ℝ] E) (y : E) : exp C (exp (-C) y) = y := by
  simpa using exp_neg_apply_exp (-C) y

/-- The tuple `(Qᵢ ∘ exp(-C))ᵢ` is a differentiable function of `Q` and `C`. -/
theorem differentiable_comp_exp {N r : ℕ}
    (e : (∀ i, Form E (d i)) ≃L[ℝ] EuclideanSpace ℝ (Fin N))
    (B : EuclideanSpace ℝ (Fin r) →ₗ[ℝ] ∀ i, Form E (d i)) (L : Z →L[ℝ] E →L[ℝ] E) :
    Differentiable ℝ fun p : EuclideanSpace ℝ (Fin r) × Z =>
      e fun i => (B p.1 i).comp (exp (-(L p.2))) := by
  have hexp (y : E) : Differentiable ℝ
      fun p : EuclideanSpace ℝ (Fin r) × Z => exp (-(L p.2)) y := by
    have h1 : Differentiable ℝ (exp : (E →L[ℝ] E) → E →L[ℝ] E) :=
      fun C => (exp_analytic (𝕂 := ℝ) C).differentiableAt
    have h2 : Differentiable ℝ fun p : EuclideanSpace ℝ (Fin r) × Z => -(L p.2) := by
      have h3 : Differentiable ℝ fun p : EuclideanSpace ℝ (Fin r) × Z => L p.2 :=
        L.differentiable.comp differentiable_snd
      exact h3.fun_neg
    exact (h1.comp h2).clm_apply (differentiable_const y)
  refine differentiable_euclidean.2 fun j => ?_
  let ℓ (i : Fin m) : Dual ℝ (Form E (d i)) :=
    (EuclideanSpace.proj j).toLinearMap ∘ₗ e.toLinearMap ∘ₗ
      LinearMap.single ℝ (fun i => Form E (d i)) i
  have hℓ (P : ∀ i, Form E (d i)) : e P j = ∑ i, ℓ i (P i) := by
    conv_lhs => rw [← Finset.univ_sum_single P, map_sum]
    simp [ℓ]
  simp only [hℓ]
  refine Differentiable.fun_sum fun i _ => Form.differentiable_dual (fun y => ?_) (ℓ i)
  let v := EuclideanSpace.basisFun (Fin r) ℝ
  have hb (p : EuclideanSpace ℝ (Fin r) × Z) : ((B p.1 i).comp (exp (-(L p.2)))) y =
      ∑ l, p.1 l * (B (v l) i) (exp (-(L p.2)) y) := by
    have h1 : B p.1 = ∑ l, p.1 l • B (v l) := by
      conv_lhs => rw [← v.sum_repr p.1, map_sum]
      simp [v]
    let ev : (∀ i, Form E (d i)) →ₗ[ℝ] ℝ :=
      { toFun := fun Q => Q i (exp (-(L p.2)) y)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact (congrArg ev h1).trans (by rw [map_sum]; rfl)
  simp only [hb]
  refine Differentiable.fun_sum fun l _ => Differentiable.fun_mul ?_ ?_
  · have h : Differentiable ℝ fun x : EuclideanSpace ℝ (Fin r) => x l :=
      (EuclideanSpace.proj (𝕜 := ℝ) l).differentiable
    exact h.comp differentiable_fst
  · exact (Form.differentiable _).comp (hexp y)

/-- The tuples `P` for which `(Pᵢ ∘ exp C)ᵢ` lies in `K₀` for some `C ∈ S` form a differentiable
image of dimension `dim K₀ + dim S`. -/
theorem isDiffImage_exp_mem {N : ℕ} (e : (∀ i, Form E (d i)) ≃L[ℝ] EuclideanSpace ℝ (Fin N))
    (K₀ : Submodule ℝ (∀ i, Form E (d i))) (S : Submodule ℝ (E →L[ℝ] E)) :
    TopComb.IsDiffImage (finrank ℝ K₀ + finrank ℝ S)
      (e '' {P | ∃ C ∈ S, (fun i => (P i).comp (exp C)) ∈ K₀}) := by
  have : Module.Free ℝ K₀ := .of_divisionRing ℝ K₀
  let v := finBasis ℝ K₀
  let w := finBasis ℝ S
  let B : EuclideanSpace ℝ (Fin (finrank ℝ K₀)) →ₗ[ℝ] ∀ i, Form E (d i) :=
    K₀.subtype ∘ₗ v.equivFun.symm.toLinearMap ∘ₗ (WithLp.linearEquiv 2 ℝ _).toLinearMap
  let L : EuclideanSpace ℝ (Fin (finrank ℝ S)) →L[ℝ] E →L[ℝ] E := LinearMap.toContinuousLinearMap
    (S.subtype ∘ₗ w.equivFun.symm.toLinearMap ∘ₗ (WithLp.linearEquiv 2 ℝ _).toLinearMap)
  refine .of_countable (ι := Unit)
    (E := EuclideanSpace ℝ (Fin (finrank ℝ K₀)) × EuclideanSpace ℝ (Fin (finrank ℝ S)))
    (by simp) (fun _ => univ) (fun _ p => e fun i => (B p.1 i).comp (exp (-(L p.2))))
    (fun _ => (differentiable_comp_exp e B L).differentiableOn) ?_
  rintro _ ⟨P, ⟨C, hC, hP⟩, rfl⟩
  refine mem_iUnion.2 ⟨(), (WithLp.toLp 2 (v.equivFun ⟨_, hP⟩), WithLp.toLp 2 (w.equivFun ⟨C, hC⟩)),
    mem_univ _, ?_⟩
  have h1 : B (WithLp.toLp 2 (v.equivFun ⟨_, hP⟩)) = fun i => (P i).comp (exp C) :=
    congrArg Subtype.val (v.equivFun.symm_apply_apply ⟨_, hP⟩)
  have h2 : L (WithLp.toLp 2 (w.equivFun ⟨C, hC⟩)) = C :=
    congrArg Subtype.val (w.equivFun.symm_apply_apply ⟨C, hC⟩)
  refine congrArg e (funext fun i => Form.ext fun y => ?_)
  dsimp only
  rw [h1, h2]
  exact congrArg (P i) (exp_apply_exp_neg C y)

/-- The tuples `P` on `E` with `(Pᵢ ∘ X₀)ᵢ ∈ K` form a space of the same codimension as `K`. -/
theorem finrank_comap_restriction (K : Submodule ℝ (∀ i, Form U (d i))) (X₀ : U →ₗᵢ[ℝ] E) :
    ∃ K₀ : Submodule ℝ (∀ i, Form E (d i)),
      (∀ P, P ∈ K₀ ↔ (fun i => (P i).comp X₀.toContinuousLinearMap) ∈ K) ∧
      finrank ℝ K₀ + finrank ℝ (∀ i, Form U (d i)) =
        finrank ℝ K + finrank ℝ (∀ i, Form E (d i)) := by
  let ρ : (∀ i, Form E (d i)) →ₗ[ℝ] ∀ i, Form U (d i) :=
    LinearMap.pi fun i => Form.compₗ X₀.toContinuousLinearMap ∘ₗ LinearMap.proj i
  have hρ : Function.Surjective ρ := fun Q => by
    refine ⟨fun i => (Q i).comp X₀.toContinuousLinearMap.adjoint, funext fun i => ?_⟩
    refine Form.ext fun y => congrArg (Q i) ?_
    refine ext_inner_right ℝ fun z => ?_
    exact (ContinuousLinearMap.adjoint_inner_left _ _ _).trans (X₀.inner_map_map y z)
  let K₀ := K.comap ρ
  refine ⟨K₀, fun P => Iff.rfl, ?_⟩
  have h1 := K₀.finrank_quotient_add_finrank
  have h2 := K.finrank_quotient_add_finrank
  have h3 : finrank ℝ ((∀ i, Form E (d i)) ⧸ K₀) = finrank ℝ ((∀ i, Form U (d i)) ⧸ K) := by
    refine (LinearEquiv.ofBijective (K₀.mapQ K ρ le_rfl) ⟨?_, ?_⟩).finrank_eq
    · rw [← LinearMap.ker_eq_bot, Submodule.ker_mapQ]
      exact Submodule.mkQ_map_self _
    · intro z
      obtain ⟨Q, rfl⟩ := K.mkQ_surjective z
      obtain ⟨P, rfl⟩ := hρ Q
      exact ⟨K₀.mkQ P, rfl⟩
  omega

/-- **Generic forms have no restrictions of a given kind**, if these are rare enough. -/
theorem isOpen_dense_no_restriction (K : Submodule ℝ (∀ i, Form U (d i)))
    {𝔥 : Submodule ℝ (U →L[ℝ] U)} (h𝔥 : 𝔥 ≤ 𝔬(U))
    (hK : ∀ A ∈ 𝔥, ∀ Q ∈ K, (fun i => (Q i).comp (exp A)) ∈ K)
    (hdim : finrank ℝ K + finrank ℝ U * finrank ℝ E < finrank ℝ (∀ i, Form U (d i)) +
      finrank ℝ 𝔥 + finrank ℝ U * (finrank ℝ U + 1) / 2) :
    IsOpen {P : ∀ i, Form E (d i) | ¬∃ X : U →ₗᵢ[ℝ] E,
      (fun i => (P i).comp X.toContinuousLinearMap) ∈ K} ∧
    Dense {P : ∀ i, Form E (d i) | ¬∃ X : U →ₗᵢ[ℝ] E,
      (fun i => (P i).comp X.toContinuousLinearMap) ∈ K} := by
  refine ⟨(isClosed_setOf_restriction_mem K).isOpen_compl, ?_⟩
  rcases isEmpty_or_nonempty (U →ₗᵢ[ℝ] E) with hX | ⟨⟨X₁⟩⟩
  · refine dense_univ.mono fun P _ h => ?_
    obtain ⟨X, _⟩ := h
    exact hX.false X
  let N := finrank ℝ (∀ i, Form E (d i))
  let e : (∀ i, Form E (d i)) ≃L[ℝ] EuclideanSpace ℝ (Fin N) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [N])
  -- the tuples with a restriction near `X₀`
  have hloc (X₀ : U →ₗᵢ[ℝ] E) : ∃ O ∈ 𝓝 X₀, ∃ r < N, TopComb.IsDiffImage r
      (e '' {P : ∀ i, Form E (d i) | ∃ X ∈ O,
        (fun i => (P i).comp X.toContinuousLinearMap) ∈ K}) := by
    obtain ⟨S, hS, hSdim, hO⟩ := exists_slice X₀ h𝔥
    obtain ⟨K₀, hK₀, hK₀d⟩ := finrank_comap_restriction K X₀
    refine ⟨_, hO, finrank ℝ K₀ + finrank ℝ S, by omega, (isDiffImage_exp_mem e K₀ S).mono ?_⟩
    rintro _ ⟨P, ⟨X, ⟨C, hC, A, hA, hX⟩, hP⟩, rfl⟩
    refine ⟨P, ⟨C, hC, (hK₀ _).2 ?_⟩, rfl⟩
    convert hK (-A) (neg_mem hA) _ hP using 1
    funext i
    refine Form.ext fun y => ?_
    change P i (exp C (X₀ y)) = P i (X.toContinuousLinearMap (exp (-A) y))
    rw [hX]
    exact congrArg (fun z => P i (exp C (X₀ z))) (exp_apply_exp_neg A y).symm
  choose O hO r hr hdiff using hloc
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover O hO
  have hN (X : U →ₗᵢ[ℝ] E) : r X ≤ N - 1 := Nat.le_sub_one_of_lt (hr X)
  have hN0 : 0 < N := (Nat.zero_le _).trans_lt (hr X₁)
  have hbad := TopComb.isDiffImage_iUnion fun X : t => (hdiff X).mono_dim (hN X)
  have hd := hbad.dense_compl (by simp [hN0])
  refine (hd.preimage e.toHomeomorph.isOpenMap).mono fun P hP h => ?_
  refine absurd ?_ (show e P ∉ _ from hP)
  obtain ⟨X, hX⟩ := h
  obtain ⟨X₀, h0, hXX⟩ := mem_iUnion₂.1 (ht ▸ mem_univ X : X ∈ ⋃ x ∈ t, O x)
  exact mem_iUnion.2 ⟨⟨X₀, h0⟩, P, ⟨X, hXX, hX⟩, rfl⟩

end SymRestr
