module

public import TopComb.NormalFieldCuts.NormalFields
public import TopComb.NormalFieldCuts.InteriorCut

/-!
# Normal fields from maps to a Euclidean space

Let `θ` be a smooth map with injective derivatives from a manifold `M`, possibly with boundary, to a
Euclidean space `V`.

* `TopComb.NormalFieldCuts.tangentPart`: for a map `h : M → V` the vector field whose value at `x`
  is the orthogonal projection of `h(x)` to the tangent space of `θ(M)`;
* `TopComb.NormalFieldCuts.contMDiff_tangentPart`: it is smooth if `h` is smooth;
* `TopComb.NormalFieldCuts.isNormalField_tangentPart`: if `θ` is equivariant for an involution of
  `M` and an isometric involution `σ` of `V`, and `σ h = -h`, it is a normal field on the fixed set.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Manifold Bundle Module TauCeti TopComb.OddFunctionTubes

open scoped ContDiff InnerProductSpace

namespace TopComb.NormalFieldCuts

section Linear

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The operator `Lᵗ L`. -/
def gram (L : E →L[ℝ] V) : E →L[ℝ] E :=
  (sharp E).comp (((ContinuousLinearMap.compL ℝ E V ℝ).flip L).comp ((innerSL ℝ).comp L))

theorem inner_gram (L : E →L[ℝ] V) (u v : E) : ⟪gram L u, v⟫_ℝ = ⟪L u, L v⟫_ℝ := inner_sharp _ _

/-- The solution `u` of the equations `⟨h - L u, L v⟩ = 0` for all `v`, if `L` is injective. -/
def solve (L : E →L[ℝ] V) (h : V) : E := (gram L).inverse (sharp E ((innerSL ℝ h).comp L))

theorem solve_add (L : E →L[ℝ] V) (h h' : V) : solve L (h + h') = solve L h + solve L h' := by
  unfold solve
  rw [map_add, ContinuousLinearMap.add_comp, map_add, map_add]

theorem solve_smul (L : E →L[ℝ] V) (t : ℝ) (h : V) : solve L (t • h) = t • solve L h := by
  unfold solve
  rw [map_smul, ContinuousLinearMap.smul_comp, map_smul, map_smul]

omit [FiniteDimensional ℝ E] in
theorem eq_of_inner_eq {L : E →L[ℝ] V} (hL : Function.Injective L) {u u' : E}
    (h : ∀ v, ⟪L u, L v⟫_ℝ = ⟪L u', L v⟫_ℝ) : u = u' := by
  refine hL (sub_eq_zero.1 (inner_self_eq_zero (𝕜 := ℝ).1 ?_))
  have h1 := h (u - u')
  rw [← sub_eq_zero, ← inner_sub_left, map_sub] at h1
  exact h1

theorem exists_equiv_gram {L : E →L[ℝ] V} (hL : Function.Injective L) :
    ∃ G : E ≃L[ℝ] E, (G : E →L[ℝ] E) = gram L := by
  have h1 : Function.Injective (gram L : E →ₗ[ℝ] E) := fun u u' h => by
    refine eq_of_inner_eq hL fun v => ?_
    rw [← inner_gram, ← inner_gram]
    exact congrArg (⟪·, v⟫_ℝ) h
  exact ⟨(LinearEquiv.ofInjectiveEndo _ h1).toContinuousLinearEquiv, by ext; rfl⟩

theorem inner_solve {L : E →L[ℝ] V} (hL : Function.Injective L) (h : V) (v : E) :
    ⟪L (solve L h), L v⟫_ℝ = ⟪h, L v⟫_ℝ := by
  obtain ⟨G, hG⟩ := exists_equiv_gram hL
  rw [← inner_gram, solve, ← hG, ContinuousLinearMap.inverse_equiv]
  change ⟪G (G.symm _), v⟫_ℝ = _
  rw [G.apply_symm_apply, inner_sharp]
  rfl

/-- The characterization of `solve`. -/
theorem solve_eq {L : E →L[ℝ] V} (hL : Function.Injective L) {h : V} {u : E}
    (hu : ∀ v, ⟪L u, L v⟫_ℝ = ⟪h, L v⟫_ℝ) : solve L h = u :=
  eq_of_inner_eq hL fun v => (inner_solve hL h v).trans (hu v).symm

/-- The solutions for vectors in the `(-1)`-eigenspace of an isometric involution `σ`. -/
theorem apply_solve_eq_neg {L : E →L[ℝ] V} (hL : Function.Injective L) {σ : V → V} {A : E → E}
    (hσ : ∀ v, σ (σ v) = v) (hσi : ∀ a b, ⟪σ a, σ b⟫_ℝ = ⟪a, b⟫_ℝ) (hA : ∀ v, L (A v) = σ (L v))
    {h : V} (hh : σ h = -h) : A (solve L h) = -solve L h := by
  have h1 : solve L h = -A (solve L h) := by
    refine solve_eq hL fun v => ?_
    have h3 : ⟪σ (L (solve L h)), L v⟫_ℝ = ⟪L (solve L h), L (A v)⟫_ℝ := by
      rw [hA, ← hσi (L (solve L h)), hσ]
    rw [map_neg, hA, inner_neg_left, h3, inner_solve hL, hA, ← hσi h, hσ, hh, inner_neg_left,
      neg_neg]
  exact neg_eq_iff_eq_neg.1 h1.symm

theorem contDiffAt_solve {L : E →L[ℝ] V} (hL : Function.Injective L) (h : V) :
    ContDiffAt ℝ ∞ (fun p : (E →L[ℝ] V) × V => solve p.1 p.2) (L, h) := by
  have h1 : ContDiff ℝ ∞ (gram : (E →L[ℝ] V) → E →L[ℝ] E) := by
    unfold gram
    exact contDiff_const.clm_comp ((ContinuousLinearMap.contDiff _).clm_comp
      (contDiff_const.clm_comp contDiff_id))
  have h2 : ContDiff ℝ ∞ fun p : (E →L[ℝ] V) × V => sharp E ((innerSL ℝ p.2).comp p.1) :=
    (sharp E).contDiff.comp (((innerSL ℝ).contDiff.comp contDiff_snd).clm_comp contDiff_fst)
  obtain ⟨G, hG⟩ := exists_equiv_gram hL
  have h3 : ContDiffAt ℝ ∞ (ContinuousLinearMap.inverse : (E →L[ℝ] E) → E →L[ℝ] E) (gram L) := by
    have := FiniteDimensional.completeSpace ℝ E
    exact hG ▸ contDiffAt_map_inverse G
  exact (ContDiffAt.comp (L, h) (f := fun p : (E →L[ℝ] V) × V => gram p.1) h3
    (h1.comp contDiff_fst).contDiffAt).clm_apply h2.contDiffAt

end Linear

section Coordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **The derivative in the trivialization of the tangent bundle** at `y`. -/
theorem exists_coordinates {k : M → V} {y : M} (hk : ContMDiffAt I 𝓘(ℝ, V) ∞ k y) :
    ∃ D : M → E →L[ℝ] V, ContMDiffAt I 𝓘(ℝ, E →L[ℝ] V) ∞ D y ∧ ∀ᶠ x in 𝓝 y,
      (∀ v : TangentSpace I x,
        D x (trivializationAt E (TangentSpace I) y ⟨x, v⟩).2 = mvfderiv I k x v) ∧
      ∀ w : E, ∃ v : TangentSpace I x, (trivializationAt E (TangentSpace I) y ⟨x, v⟩).2 = w := by
  refine ⟨inTangentCoordinates I 𝓘(ℝ, V) id k (mfderiv I 𝓘(ℝ, V) k) y,
    hk.mfderiv_const (m := ∞) (by simp), ?_⟩
  filter_upwards [chart_source_mem_nhds H y, hk.continuousAt.preimage_mem_nhds
    (chart_source_mem_nhds V (k y))] with x hx hx'
  have h2 := inTangentCoordinates_eq (I := I) (I' := 𝓘(ℝ, V)) id k (mfderiv I 𝓘(ℝ, V) k) hx hx'
  have h3 : ∀ v : TangentSpace I x,
      (tangentBundleCore I M).coordChange (achart H y) (achart H x) x
        (trivializationAt E (TangentSpace I) y ⟨x, v⟩).2 = v := fun v =>
    ((tangentBundleCore I M).coordChange_comp (achart H x) (achart H y) (achart H x) x
      ⟨⟨mem_chart_source H x, hx⟩, mem_chart_source H x⟩ v).trans
        ((tangentBundleCore I M).coordChange_self (achart H x) x (mem_chart_source H x) v)
  refine ⟨fun v => ?_, fun w =>
    ⟨(tangentBundleCore I M).coordChange (achart H y) (achart H x) x w, ?_⟩⟩
  · rw [h2]
    change (tangentBundleCore 𝓘(ℝ, V) V).coordChange _ _ (k x)
      (mfderiv I 𝓘(ℝ, V) k x ((tangentBundleCore I M).coordChange (achart H y) (achart H x) x
        (trivializationAt E (TangentSpace I) y ⟨x, v⟩).2)) = _
    rw [h3, tangentBundleCore_coordChange_model_space]
    rfl
  · exact ((tangentBundleCore I M).coordChange_comp (achart H y) (achart H x) (achart H y) x
      ⟨⟨hx, mem_chart_source H x⟩, hx⟩ w).trans
        ((tangentBundleCore I M).coordChange_self (achart H y) x hx w)

end Coordinates

section Fields

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- **The tangential part** of a map `h : M → V` along `θ : M → V`: the vector field `ζ` for which
`dθ(ζ(x))` is the orthogonal projection of `h(x)` to the image of `dθ_x`. -/
def tangentPart (θ h : M → V) (x : M) : TangentSpace I x :=
  solve (E := E) (mvfderiv I θ x) (h x)

variable {I} {θ h : M → V}

theorem inner_tangentPart (hθi : ∀ x, Function.Injective (mvfderiv I θ x)) (x : M)
    (v : TangentSpace I x) :
    ⟪mvfderiv I θ x (tangentPart I θ h x), mvfderiv I θ x v⟫_ℝ = ⟪h x, mvfderiv I θ x v⟫_ℝ :=
  inner_solve (E := E) (L := mvfderiv I θ x) (hθi x) (h x) v

theorem tangentPart_eq (hθi : ∀ x, Function.Injective (mvfderiv I θ x)) {x : M}
    {u : TangentSpace I x}
    (hu : ∀ v, ⟪mvfderiv I θ x u, mvfderiv I θ x v⟫_ℝ = ⟪h x, mvfderiv I θ x v⟫_ℝ) :
    tangentPart I θ h x = u :=
  solve_eq (E := E) (L := mvfderiv I θ x) (hθi x) hu

/-- **The tangential part of a smooth map is a smooth vector field.** -/
theorem contMDiff_tangentPart [IsManifold I ∞ M] (hθ : ContMDiff I 𝓘(ℝ, V) ∞ θ)
    (hθi : ∀ x, Function.Injective (mvfderiv I θ x)) (hh : ContMDiff I 𝓘(ℝ, V) ∞ h) :
    ContMDiff I I.tangent ∞ fun x => (⟨x, tangentPart I θ h x⟩ : TangentBundle I M) := fun y => by
  refine (contMDiffAt_section_iff y).2 ?_
  obtain ⟨D, hD, hDy⟩ := exists_coordinates (hθ y)
  have hinj : ∀ᶠ x in 𝓝 y, Function.Injective (D x) := by
    filter_upwards [hDy] with x hx
    refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
    obtain ⟨v, rfl⟩ := hx.2 w
    obtain ⟨v₀, hv₀⟩ := hx.2 0
    rw [hx.1] at hw
    have h1 : mvfderiv I θ x v₀ = 0 := by rw [← hx.1, hv₀, map_zero]
    rw [hθi x (hw.trans h1.symm)]
    exact hv₀
  have h1 : (fun x => (trivializationAt E (TangentSpace I) y ⟨x, tangentPart I θ h x⟩).2)
      =ᶠ[𝓝 y] fun x => solve (D x) (h x) := by
    filter_upwards [hDy, hinj] with x hx hi
    refine (solve_eq hi fun w => ?_).symm
    obtain ⟨v, rfl⟩ := hx.2 w
    rw [hx.1, hx.1]
    exact inner_tangentPart hθi x v
  refine ContMDiffAt.congr_of_eventuallyEq ?_ h1
  exact (contDiffAt_solve hinj.self_of_nhds (h y)).contMDiffAt.comp y (hD.prodMk_space (hh y))

omit [FiniteDimensional ℝ E] in
/-- The derivative of an equivariant map at a fixed point. -/
theorem mvfderiv_invol {T : M → M} {σ : V →L[ℝ] V} (hsm : ContMDiff I I ∞ T)
    (hθ : ContMDiff I 𝓘(ℝ, V) ∞ θ) (hθT : ∀ x, θ (T x) = σ (θ x)) {x : M} (hx : T x = x) (v : E) :
    mvfderiv I θ x (mfderiv I I T x v : E) = σ (mvfderiv I θ x v) := by
  have h5 := mvfderiv_comp_apply_of_eq x ((hθ x).mdifferentiableAt (n := ∞) (by simp))
    ((hsm x).mdifferentiableAt (n := ∞) (by simp)) hx v
  have h6 := σ.mvfderiv_comp_apply ((hθ x).mdifferentiableAt (n := ∞) (by simp)) v
  have h7 : θ ∘ T = σ ∘ θ := funext hθT
  rw [h7] at h5
  exact h5.symm.trans h6

/-- **Normal fields from maps to the `(-1)`-eigenspace** of the isometric involution `σ`. -/
theorem isNormalField_tangentPart [IsManifold I ∞ M] {T : M → M} {σ : V →L[ℝ] V}
    (hsm : ContMDiff I I ∞ T) (hσ : ∀ v, σ (σ v) = v) (hσi : ∀ a b, ⟪σ a, σ b⟫_ℝ = ⟪a, b⟫_ℝ)
    (hθ : ContMDiff I 𝓘(ℝ, V) ∞ θ) (hθi : ∀ x, Function.Injective (mvfderiv I θ x))
    (hθT : ∀ x, θ (T x) = σ (θ x)) (hh : ContMDiff I 𝓘(ℝ, V) ∞ h) (hhσ : ∀ x, σ (h x) = -h x) :
    IsNormalField I T (tangentPart I θ h) := by
  refine ⟨contMDiff_tangentPart hθ hθi hh, fun x hx => ?_⟩
  exact apply_solve_eq_neg (E := E) (L := mvfderiv I θ x) (hθi x) hσ hσi
    (fun v => mvfderiv_invol hsm hθ hθT hx v) (hhσ x)

end Fields

end TopComb.NormalFieldCuts
