module

public import SymRestr.RealSubspaces.FrameSign

/-!
# Generic real forms have nondegenerate zero subspaces

* `SymRestr.isFormSystem_formMap`: the tuples of forms of degrees `d₁, …, dₘ` on a Euclidean space
  are a form system in the sense of `SymRestr.IsFormSystem`;
* `SymRestr.isOpen_dense_nondegenerate`: if the tuples of forms on a space of dimension `k` have the
  dimension `k(n-k)`, then the tuples of forms on `ℝⁿ` for which all zero subspaces of dimension
  `k` are nondegenerate form an open dense set;
* `SymRestr.nonempty_coordinates`: this dimension for odd degrees and even `k`, in terms of the
  number of the weights;
* `SymRestr.subspaceSign_transport`: the local sign for another model of the space of dimension `k`.
-/

@[expose] public section

noncomputable section

open Set Topology Module

namespace SymRestr

variable {U W E : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ U] [FiniteDimensional ℝ W] [FiniteDimensional ℝ E]
  {m : ℕ} {d : Fin m → ℕ}

/-- The linear map from the tuples of forms to the functions `E → ℝᵐ`. -/
def formMapₗ (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (d : Fin m → ℕ) :
    (∀ i, Form E (d i)) →ₗ[ℝ] E → Fin m → ℝ where
  toFun := formMap
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [FiniteDimensional ℝ E] in
theorem isFormSystem_formMap : IsFormSystem (𝕜 := ℝ) (formMapₗ E d) where
  injective _ _ h := funext fun i => Form.ext fun y => congrFun (congrFun h y) i
  contDiff f := contDiff_pi.2 fun i => (f i).contDiff
  exists_comp f A := ⟨fun i => (f i).comp A, fun _ => rfl⟩

/-- **Generic forms.** If the tuples of forms of degrees `d₁, …, dₘ` on `U` have the dimension of
`Hom(U, W)`, where `dim E = dim U + dim W`, then the tuples of forms on `E` for which all zero
subspaces of the dimension of `U` are nondegenerate form an open dense set. -/
theorem isOpen_dense_nondegenerate (Φ : (∀ i, Form U (d i)) ≃ₗ[ℝ] (U →L[ℝ] W))
    (hE : finrank ℝ E = finrank ℝ U + finrank ℝ W) :
    IsOpen {f : ∀ i, Form E (d i) | ∀ V ∈ realZeroSubspaces (finrank ℝ U) f,
      IsNondegenerateOn (𝕜 := ℝ) (formMap f) V} ∧
    Dense {f : ∀ i, Form E (d i) | ∀ V ∈ realZeroSubspaces (finrank ℝ U) f,
      IsNondegenerateOn (𝕜 := ℝ) (formMap f) V} := by
  have h := isOpen_dense_forall_isNondegenerateOn (isFormSystem_formMap (E := E) (d := d))
    (k := finrank ℝ U) fun V hV => by
      obtain ⟨X, rfl⟩ := exists_isometry_range_eq (U := U) V hV
      obtain ⟨K₀, hK₀, h1⟩ := finrank_comap_restriction (⊥ : Submodule ℝ (∀ i, Form U (d i))) X
      have h2 : vanishing (formMapₗ E d) (LinearMap.range X.toLinearMap) = K₀ := by
        ext f
        rw [hK₀, Submodule.mem_bot, mem_vanishing, funext_iff]
        constructor
        · exact fun h i => Form.ext fun y => congrFun (h _ ⟨y, rfl⟩) i
        · rintro h _ ⟨y, rfl⟩
          exact funext fun i => congrArg (fun Q : Form U (d i) => Q y) (h i)
      have h3 : finrank ℝ (U →L[ℝ] W) = finrank ℝ U * finrank ℝ W :=
        (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := U) (F' := W)).finrank_eq.symm.trans
          (finrank_linearMap ℝ ℝ U W)
      rw [Φ.finrank_eq, finrank_bot, zero_add, h3] at h1
      rw [h2, hE, Nat.add_sub_cancel_left, h1]
  have h4 : {f : ∀ i, Form E (d i) | ∀ V ∈ realZeroSubspaces (finrank ℝ U) f,
      IsNondegenerateOn (𝕜 := ℝ) (formMap f) V} = {f : ∀ i, Form E (d i) |
        ∀ V : Submodule ℝ E, finrank ℝ V = finrank ℝ U → (∀ y ∈ V, formMapₗ E d f y = 0) →
          IsNondegenerateOn (𝕜 := ℝ) (formMapₗ E d f) V} := by
    ext f
    simp only [mem_ofPred_eq, mem_realZeroSubspaces_iff, and_imp]
    rfl
  rw [h4]
  exact h

/-- For odd degrees the space of the tuples of forms on a space `U` of dimension `2s` has the
dimension `2st` of `Hom(U, W)`, `dim W = t`, if the number of the weights is `st`. -/
theorem nonempty_coordinates {s : ℕ} (hd : ∀ i, Odd (d i)) (hU : finrank ℝ U = 2 * s)
    (ht : Fintype.card (Σ i, WeightIndex s (d i)) = s * finrank ℝ W) :
    Nonempty ((∀ i, Form U (d i)) ≃ₗ[ℝ] (U →L[ℝ] W)) := by
  refine ⟨LinearEquiv.ofFinrankEq _ _ ?_⟩
  let c : CSpace s ≃ₗᵢ[ℝ] U := (stdOrthonormalBasis ℝ (CSpace s)).equiv (stdOrthonormalBasis ℝ U)
    (finCongr ((finrank_cspace s).trans hU.symm))
  have h3 : finrank ℝ (U →L[ℝ] W) = finrank ℝ U * finrank ℝ W :=
    (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := U) (F' := W)).finrank_eq.symm.trans
      (finrank_linearMap ℝ ℝ U W)
  rw [(pullback d c).finrank_eq, (weightEquiv s hd).finrank_eq, h3, hU, mul_assoc, ← ht,
    finrank_pi_fintype]
  simp [Complex.finrank_real_complex, mul_comm]

/-- **Transport of the local sign.** For a space `U` of dimension `2s` and an isometry `c : ℂˢ → U`
the local signs for the coordinate space `U` are those for the coordinate space `ℂˢ`, with the
corresponding isomorphism `Φ`. -/
theorem subspaceSign_transport {s : ℕ}
    (hs : HasFrameSign d s (finrank ℝ W)) (hU : finrank ℝ U = 2 * s)
    (hE : finrank ℝ E = finrank ℝ U + finrank ℝ W)
    (Φ : (∀ i, Form U (d i)) ≃ₗ[ℝ] (U →L[ℝ] W)) (c : CSpace s ≃ₗᵢ[ℝ] U)
    (f : ∀ i, Form E (d i)) {V : Submodule ℝ E} (hV : finrank ℝ V = 2 * s) :
    subspaceSign Φ f V =
      subspaceSign ((pullback d c.symm).trans (Φ.trans (homConj c.symm (.refl ℝ W)))) f V := by
  obtain ⟨X, Y, h⟩ := exists_isAdaptedFrame (U := CSpace s) (W := W) (V := V)
    (hV.trans (finrank_cspace s).symm) (by rw [finrank_cspace, ← hU, hE])
  have h' : IsAdaptedFrame V (X.comp c.symm.toLinearIsometry) Y :=
    ⟨(LinearMap.range_comp_of_range_eq_top _
      (LinearMap.range_eq_top.2 c.symm.surjective)).trans h.1, h.2⟩
  rw [subspaceSign_eq hs hU Φ f h', subspaceSign_eq hs (finrank_cspace s) _ f h, ← frameSign_comp]
  rfl

/-- The absolute value of a sum of local signs is at most the number of the subspaces. -/
theorem abs_sum_subspaceSign_le {U W E : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Φ : (∀ i, Form U (d i)) ≃ₗ[ℝ] (U →L[ℝ] W)) (f : ∀ i, Form E (d i))
    (t : Finset (Submodule ℝ E)) : |∑ V ∈ t, subspaceSign Φ f V| ≤ t.card := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.card_eq_sum_ones, Nat.cast_sum]
  refine Finset.sum_le_sum fun V _ => ?_
  have h : ∀ x : SignType, |(x : ℤ)| ≤ 1 := by decide
  rw [subspaceSign]
  split_ifs
  · exact h _
  · simp

end SymRestr
