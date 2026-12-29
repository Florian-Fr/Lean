module

public import SymRestr.ComplexSubspaces.Flags
public import SymRestr.ComplexSubspaces.Frames
public import SymRestr.Lib.SignedCount.Defs
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The equations of the adapted frames of the zeros

Let `f = (f₁, …, f_m)` be a tuple of complex forms on `ℂⁿ` and let `a₁, …, a_k ∈ ℂⁿ`. For
`z = (z₁, …, z_k)` in the product of the unit spheres we consider the equations

* the coefficients at `t^ℓ` of `f_i(∑_j t_j z_j)` are zero, with the weights `ℓ`, `|ℓ| = d_i`;
* `⟨z_i, z_j⟩ = 0` for `i < j`, with the weights `e_j - e_i`;
* `⟨a_j, z_i⟩ = 0` for `i < j`, with the weights `e_i`.

Their solutions are the frames `z` of the subspaces `V` with `f|_V = 0` which are adapted to the
flag of `V` defined by the `a_j` (`SymRestr.IsFlagFrame`).

* `SymRestr.isTorusEquivariant_frameMap`: the equations are equivariant;
* `SymRestr.flagFrameMap_eq_zero_iff`: their solutions;
* `SymRestr.bijective_and_orientSign_frameMap`: if `V` is nondegenerate for `f`, then the solution
  is nondegenerate and has the sign `1`.
-/

@[expose] public section

noncomputable section

open Module Topology Set
open scoped InnerProductSpace

namespace SymRestr

variable {n k m : ℕ} {d : Fin m → ℕ}

local notation "𝔼" n => EuclideanSpace ℂ (Fin n)

/-- The pairs `i < j` of indices. -/
abbrev Pairs (k : ℕ) : Type := {p : Fin k × Fin k // p.1 < p.2}

theorem card_pairs (k : ℕ) : 2 * Fintype.card (Pairs k) = k * (k - 1) := by
  let e : Pairs k ≃ Σ j : Fin k, Fin j :=
    { toFun := fun p ↦ ⟨p.1.2, ⟨p.1.1, p.2⟩⟩
      invFun := fun q ↦ ⟨(⟨q.2, q.2.2.trans q.1.2⟩, q.1), q.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ i) k, mul_comm, Finset.sum_range_id_mul_two]

/-- The index set of the equations. -/
abbrev FrameIndex (k : ℕ) (d : Fin m → ℕ) : Type :=
  (Σ i, Exponents k (d i)) ⊕ (Pairs k ⊕ Pairs k)

/-- The weights of the equations. -/
def frameWeight (k : ℕ) (d : Fin m → ℕ) : FrameIndex k d → Fin k → ℤ :=
  Sum.elim (fun q j ↦ (q.2.1 j : ℤ)) (Sum.elim
    (fun p ↦ Pi.single p.1.2 1 - Pi.single p.1.1 1) fun p ↦ Pi.single p.1.1 1)

/-- The map `z ↦ ((coefficients of f_i(∑_j t_j z_j)), (⟨z_i, z_j⟩)_{i<j}, (⟨a_j, z_i⟩)_{i<j})`. -/
def flagFrameMap (f : ∀ i, CForm n (d i)) (a z : Fin k → EuclideanSpace ℂ (Fin n)) :
    FrameIndex k d → ℂ :=
  Sum.elim (fun q ↦ restrTuple f z q.1 q.2) (Sum.elim
    (fun p ↦ ⟪z p.1.1, z p.1.2⟫_ℂ) fun p ↦ ⟪a p.1.2, z p.1.1⟫_ℂ)

theorem isTorusEquivariant_frameMap (f : ∀ i, CForm n (d i)) (a : Fin k → 𝔼 n) :
    IsTorusEquivariant (frameWeight k d) (flagFrameMap f a) := by
  classical
  have h1 (t : Fin k → Circle) (i : Fin k) :
      ∏ j, (t j : ℂ) ^ (Pi.single i (1 : ℤ) : Fin k → ℤ) j = t i := by
    rw [Finset.prod_eq_single i] <;> simp +contextual
  rintro t z - (⟨i, ℓ⟩ | ⟨⟨i, j⟩, hij⟩ | ⟨⟨i, j⟩, hij⟩)
  · refine (CForm.comp_smul (f i) (fun j ↦ (t j : ℂ)) (fun j ↦ z j) ℓ).trans ?_
    simp only [frameWeight, Sum.elim_inl, zpow_natCast]
    rfl
  · simp only [frameWeight, flagFrameMap, Sum.elim_inl, Sum.elim_inr, Pi.smul_apply', Pi.sub_apply,
      zpow_sub₀ (Circle.coe_ne_zero _), Finset.prod_div_distrib, h1, Circle.smul_def,
      inner_smul_left, inner_smul_right]
    rw [← Circle.coe_inv_eq_conj, Circle.coe_inv]
    ring
  · simp only [frameWeight, flagFrameMap, Sum.elim_inr, h1, Pi.smul_apply', Circle.smul_def,
      inner_smul_right]

/-- **The solutions of the equations** are the adapted frames of the zeros `V` of `f`. -/
theorem flagFrameMap_eq_zero_iff {f : ∀ i, CForm n (d i)} {a z : Fin k → 𝔼 n} :
    z ∈ unitSpheres (Fin k) n ∧ flagFrameMap f a z = 0 ↔
      Submodule.span ℂ (range z) ∈ zeroSubspaces f k ∧
        IsFlagFrame a (Submodule.span ℂ (range z)) z := by
  constructor
  · rintro ⟨h1, h2⟩
    have h3 : restrTuple f z = 0 := funext fun i ↦ funext fun ℓ ↦ congrFun h2 (.inl ⟨i, ℓ⟩)
    have h4 (i j : Fin k) (hij : i < j) : ⟪z i, z j⟫_ℂ = 0 :=
      congrFun h2 (.inr (.inl ⟨(i, j), hij⟩))
    have h5 : Orthonormal ℂ z := ⟨h1, fun i j hij ↦ by
      rcases hij.lt_or_gt with h | h
      · exact h4 i j h
      · exact inner_eq_zero_symm.1 (h4 j i h)⟩
    refine ⟨mem_zeroSubspaces.2 ⟨?_, restrTuple_eq_zero_iff.1 h3⟩, h5,
      fun i ↦ Submodule.subset_span ⟨i, rfl⟩, fun i j hij ↦
        congrFun h2 (.inr (.inr ⟨(i, j), hij⟩))⟩
    rw [finrank_span_eq_card h5.linearIndependent, Fintype.card_fin]
  · rintro ⟨h1, h2⟩
    refine ⟨h2.orthonormal.1, funext ?_⟩
    rintro (⟨i, ℓ⟩ | ⟨⟨i, j⟩, hij⟩ | ⟨⟨i, j⟩, hij⟩)
    · exact congrFun (congrFun (restrTuple_eq_zero_iff.2 (mem_zeroSubspaces.1 h1).2) i) ℓ
    · exact h2.orthonormal.2 hij.ne
    · exact h2.inner_eq_zero i j hij

/-! ### The derivative -/

/-- The complex linear part of the derivative which consists of the derivatives of the coefficients
and of `⟨a_j, z_i⟩` for `i < j`. -/
def frameDeriv₁ (f : ∀ i, CForm n (d i)) (a z : Fin k → 𝔼 n) :
    (Fin k → 𝔼 n) →ₗ[ℂ] ((Σ i, Exponents k (d i)) → ℂ) × (Pairs k → ℂ) :=
  (LinearMap.pi fun q ↦ LinearMap.proj q.2 ∘ₗ LinearMap.proj q.1 ∘ₗ
    (fderiv ℂ (restrTuple f) z).toLinearMap).prod
    (LinearMap.pi fun p ↦ innerₛₗ ℂ (a p.1.2) ∘ₗ LinearMap.proj p.1.1)

/-- The complex linear map `v ↦ ((⟨z_i, v_j⟩)_{i<j}, (⟨z_j, v_j⟩)_j)`. -/
def frameDeriv₂ (z : Fin k → 𝔼 n) : (Fin k → 𝔼 n) →ₗ[ℂ] (Pairs k → ℂ) × (Fin k → ℂ) :=
  (LinearMap.pi fun p ↦ innerₛₗ ℂ (z p.1.1) ∘ₗ LinearMap.proj p.1.2).prod (radialMap z)

/-- The conjugate linear map `v ↦ ((⟨v_i, z_j⟩)_{i<j}, 0)`. -/
def frameCorr (z : Fin k → 𝔼 n) : (Fin k → 𝔼 n) →ₗ[ℝ] (Pairs k → ℂ) × (Fin k → ℂ) where
  toFun v := (fun p ↦ ⟪v p.1.1, z p.1.2⟫_ℂ, 0)
  map_add' v w := by ext <;> simp [inner_add_left]
  map_smul' c v := by ext <;> simp [← Complex.coe_smul, inner_smul_left]

/-- The rearrangement of the components. -/
def flagFrameEquiv (k : ℕ) (d : Fin m → ℕ) :
    ((((Σ i, Exponents k (d i)) → ℂ) × (Pairs k → ℂ)) × ((Pairs k → ℂ) × (Fin k → ℂ))) ≃ₗ[ℂ]
      (FrameIndex k d → ℂ) × (Fin k → ℂ) where
  toFun x := (Sum.elim x.1.1 (Sum.elim x.2.1 x.1.2), x.2.2)
  map_add' x y := by ext (_ | _ | _) <;> rfl
  map_smul' c x := by ext (_ | _ | _) <;> rfl
  invFun y := ((fun q ↦ y.1 (.inl q), fun p ↦ y.1 (.inr (.inr p))),
    (fun p ↦ y.1 (.inr (.inl p)), y.2))
  left_inv x := rfl
  right_inv y := by ext (_ | _ | _) <;> rfl

theorem hasFDerivAt_frameMap (f : ∀ i, CForm n (d i)) (a z : Fin k → 𝔼 n) :
    ∃ A : (Fin k → 𝔼 n) →L[ℝ] (FrameIndex k d → ℂ), HasFDerivAt (flagFrameMap f a) A z ∧
      A.toLinearMap.prod ((radialMap z).restrictScalars ℝ) =
        ((flagFrameEquiv k d).toLinearMap.restrictScalars ℝ) ∘ₗ
          (((frameDeriv₁ f a z).restrictScalars ℝ).prod
            ((frameDeriv₂ z).restrictScalars ℝ + frameCorr z)) := by
  let T := ((flagFrameEquiv k d).toLinearMap.restrictScalars ℝ) ∘ₗ
          (((frameDeriv₁ f a z).restrictScalars ℝ).prod
            ((frameDeriv₂ z).restrictScalars ℝ + frameCorr z))
  let A : (Fin k → 𝔼 n) →ₗ[ℝ] (FrameIndex k d → ℂ) := LinearMap.fst ℝ _ _ ∘ₗ T
  refine ⟨A.toContinuousLinearMap, hasFDerivAt_pi'.2 ?_, ?_⟩
  · rintro (⟨i, ℓ⟩ | ⟨⟨i, j⟩, hij⟩ | ⟨⟨i, j⟩, hij⟩)
    · have h1 := (((contDiff_restrTuple f (r := 1)).differentiable one_ne_zero
        z).hasFDerivAt).restrictScalars ℝ
      have h2 := hasFDerivAt_pi'.1 (hasFDerivAt_pi'.1 h1 i) ℓ
      exact h2.congr_fderiv (ContinuousLinearMap.ext fun v ↦ rfl)
    · have h1 := (hasFDerivAt_apply (𝕜 := ℝ) i z).inner ℂ (hasFDerivAt_apply (𝕜 := ℝ) j z)
      exact h1.congr_fderiv (ContinuousLinearMap.ext fun v ↦ rfl)
    · have h1 := (hasFDerivAt_const (𝕜 := ℝ) (a j) z).inner ℂ (hasFDerivAt_apply (𝕜 := ℝ) i z)
      refine h1.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
      have h2 : ⟪a j, v i⟫_ℂ + ⟪(0 : 𝔼 n), z i⟫_ℂ = ⟪a j, v i⟫_ℂ := by simp
      exact h2
  · refine LinearMap.ext fun v ↦ Prod.ext rfl ?_
    change radialMap z v = radialMap z v + 0
    rw [add_zero]

/-- **The sign of a solution.** If the span `V` of the adapted frame `z` is nondegenerate for `f`
and `a₁, …, a_k` are linearly independent on `V`, then the derivative of the equations at `z` is
bijective on `{v : ⟨z_j, v_j⟩ = 0}`, and its sign is `1`. -/
theorem bijective_and_orientSign_frameMap {f : ∀ i, CForm n (d i)} {a z : Fin k → 𝔼 n}
    (hcard : finrank ℂ (Fin k → 𝔼 n) = finrank ℂ ((FrameIndex k d → ℂ) × (Fin k → ℂ)))
    (hz : IsFlagFrame a (Submodule.span ℂ (range z)) z)
    (ha : Separates a (Submodule.span ℂ (range z)))
    (hn : IsNondegenerateOn (𝕜 := ℂ) (evalTuple n d f) (Submodule.span ℂ (range z))) :
    Function.Bijective (zeroMap (flagFrameMap f a) z) ∧ zeroSign (flagFrameMap f a) z = 1 := by
  set V := Submodule.span ℂ (range z)
  have hV : finrank ℂ V = k := by
    rw [finrank_span_eq_card hz.orthonormal.linearIndependent, Fintype.card_fin]
  -- the kernel of the first part
  have h1 {v : Fin k → 𝔼 n} (hv : frameDeriv₁ f a z v = 0) (i : Fin k) :
      v i ∈ V ∧ ∀ j, i < j → ⟪a j, v i⟫_ℂ = 0 := by
    refine ⟨mem_span_of_fderiv_restrTuple_eq_zero hz.orthonormal.linearIndependent hn
      (funext fun i ↦ funext fun ℓ ↦ congrFun (congrArg Prod.fst hv) ⟨i, ℓ⟩) i, fun j hij ↦ ?_⟩
    exact congrFun (congrArg Prod.snd hv) ⟨(i, j), hij⟩
  let T := (frameDeriv₁ f a z).prod (frameDeriv₂ z)
  have hT : Function.Injective T := (injective_iff_map_eq_zero T).2 fun v hv ↦ by
    have h2 := congrArg Prod.snd hv
    refine funext fun i ↦ hz.eq_zero ha hV (h1 (congrArg Prod.fst hv) i).1
      (h1 (congrArg Prod.fst hv) i).2 fun l hl ↦ ?_
    rcases hl.lt_or_eq with hl | rfl
    · exact congrFun (congrArg Prod.fst h2) ⟨(l, i), hl⟩
    · exact congrFun (congrArg Prod.snd h2) l
  have hdim : finrank ℂ (Fin k → 𝔼 n) = finrank ℂ
      ((((Σ i, Exponents k (d i)) → ℂ) × (Pairs k → ℂ)) × ((Pairs k → ℂ) × (Fin k → ℂ))) :=
    hcard.trans (flagFrameEquiv k d).finrank_eq.symm
  let e := LinearEquiv.ofBijective T
    ⟨hT, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).1 hT⟩
  -- the conjugate linear part is a function of the first part
  let N : ((Σ i, Exponents k (d i)) → ℂ) × (Pairs k → ℂ) →ₗ[ℝ] (Pairs k → ℂ) × (Fin k → ℂ) :=
    frameCorr z ∘ₗ (e.symm.toLinearMap ∘ₗ LinearMap.inl ℂ _ _).restrictScalars ℝ
  have hN : frameCorr z = N ∘ₗ (frameDeriv₁ f a z).restrictScalars ℝ := LinearMap.ext fun v ↦ by
    let u := e.symm (frameDeriv₁ f a z v, 0)
    have h2 : frameDeriv₁ f a z u = frameDeriv₁ f a z v :=
      congrArg Prod.fst (e.apply_symm_apply (frameDeriv₁ f a z v, 0))
    have h3 : frameCorr z (v - u) = 0 := by
      have h4 := h1 (v := v - u) (by rw [map_sub, h2, sub_self])
      refine Prod.ext (funext fun p ↦ ?_) rfl
      exact inner_eq_zero_symm.1 (hz.inner_eq_zero_of_lt ha hV (h4 p.1.1).1 (h4 p.1.1).2 p.2)
    rw [map_sub, sub_eq_zero] at h3
    exact h3
  obtain ⟨A, hA, hA'⟩ := hasFDerivAt_frameMap f a z
  have hsign : zeroSign (flagFrameMap f a) z = 1 := by
    rw [zeroSign, zeroMap_eq hA, hA', hN]
    refine (orientSign_comp_left (flagFrameEquiv k d) _).trans ?_
    rw [orientSign_prod_add_comp]
    exact orientSign_restrictScalars e
  refine ⟨(orientSign_ne_zero_iff hcard).1 ?_, hsign⟩
  change zeroSign (flagFrameMap f a) z ≠ 0
  rw [hsign]
  exact one_ne_zero

end SymRestr
