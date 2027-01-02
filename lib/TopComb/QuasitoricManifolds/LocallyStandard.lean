module

public import TopComb.Polytopes.VertexCoordinates
public import TopComb.QuasitoricManifolds.Charts
public import TopComb.QuasitoricManifolds.FacetCoordinates

/-!
# Locally standard actions

An action of the group `Gⁿ` on a space `M` is locally standard if `M` is covered by invariant open
sets that are, up to an automorphism of `Gⁿ` given by an invertible matrix, equivariantly
homeomorphic to open subsets of `Vⁿ` with the coordinatewise action. Here `V` is `ℝ` with the action
of `G = {1, -1}` or `ℂ` with the action of `G = S¹`.

The action of `Gⁿ` on the space `M(K, Λ)` of a characteristic function is locally standard if `K` is
the complex of the facets of a simple polytope `Q` of dimension `n`. For a vertex `v` of `Q` the
open set consists of the classes of the points `z` with `z F ≠ 0` for all facets `F` that do not
contain `v`. The coordinate `F` of the image, for a facet `F` through `v`, has the direction of
`z F`, and its norm is the value of an affine function that is zero on `F`.

## Main results

* `TopComb.QuasitoricManifolds.IsLocallyStandard`: locally standard actions.
* `TopComb.QuasitoricManifolds.isLocallyStandard_residualAction`: the theorem above.

## References

* M. W. Davis, T. Januszkiewicz, *Convex polytopes, Coxeter orbifolds and torus actions*, Duke
  Math. J. 62 (1991), 417–451.
-/

@[expose] public section

open Set Topology Convex Module MulAction TopComb.Polytopes TopComb.FaceRing

namespace TopComb.QuasitoricManifolds

/-- **Locally standard actions.** Every point of `M` has an invariant open neighbourhood with an
open embedding `c` into `Vⁿ` such that `c (w • y) = α(w) • c y`, where `α` is the automorphism of
`Gⁿ` given by an invertible matrix `A`, and `Gⁿ` acts on `Vⁿ` coordinate by coordinate. -/
def IsLocallyStandard (R G V : Type*) [CommRing R] [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [PowerGroup R G] [TopologicalSpace V] [SMul G V] {n : ℕ}
    (M : Type*) [TopologicalSpace M]
    [MulAction (Fin n → G) M] : Prop :=
  ∀ x : M, ∃ (c : OpenPartialHomeomorph M (Fin n → V)) (A : Matrix (Fin n) (Fin n) R), IsUnit A ∧
    x ∈ c.source ∧ ∀ (w : Fin n → G), ∀ y ∈ c.source,
      w • y ∈ c.source ∧ ∀ i, c (w • y) i = matrixHom G A w i • c y i

section Rescale

variable {X V : Type*} [TopologicalSpace X] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The vector of norm `r` in the direction of `y`. -/
noncomputable def rescale (r : ℝ) (y : V) : V := (r * ‖y‖⁻¹) • y

theorem norm_rescale {r : ℝ} {y : V} (hr : 0 ≤ r) (h : y = 0 → r = 0) : ‖rescale r y‖ = r := by
  rw [rescale, norm_smul, norm_mul, norm_inv, norm_norm, Real.norm_of_nonneg hr]
  by_cases hy : y = 0
  · rw [hy, norm_zero, mul_zero, h hy]
  · rw [mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.2 hy), mul_one]

theorem rescale_rescale {r : ℝ} {y : V} (h : y ≠ 0 → r ≠ 0) (hr : 0 ≤ r) :
    rescale ‖y‖ (rescale r y) = y := by
  by_cases hy : y = 0
  · rw [hy, rescale, rescale, smul_zero, smul_zero]
  · have h1 := norm_ne_zero_iff.2 hy
    have h2 := h hy
    rw [rescale, norm_rescale hr fun h => absurd h hy, rescale, smul_smul]
    rw [show ‖y‖ * r⁻¹ * (r * ‖y‖⁻¹) = 1 by field_simp, one_smul]

/-- The vector of norm `ρ x` in the direction of `h x` is continuous, if `ρ` is zero at the zeros of
`h`. -/
theorem continuous_rescale {h : X → V} {ρ : X → ℝ} (hh : Continuous h) (hρ : Continuous ρ)
    (h0 : ∀ x, h x = 0 → ρ x = 0) : Continuous fun x => rescale (ρ x) (h x) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases hx : h x = 0
  · have h1 : rescale (ρ x) (h x) = 0 := by rw [hx, rescale, smul_zero]
    rw [ContinuousAt, h1]
    refine squeeze_zero_norm (a := fun y => |ρ y|) (fun y => ?_) ?_
    · rw [rescale, norm_smul, norm_mul, norm_inv, norm_norm, Real.norm_eq_abs, mul_assoc]
      exact mul_le_of_le_one_right (abs_nonneg _) (inv_mul_le_one (a := ‖h y‖))
    · have h2 := (continuous_abs.comp hρ).tendsto x
      rwa [Function.comp_apply, h0 x hx, abs_zero] at h2
  · exact (hρ.continuousAt.mul (hh.norm.continuousAt.inv₀ (norm_ne_zero_iff.2 hx))).smul
      hh.continuousAt

end Rescale

variable {E R G V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Set E} [CommRing R] [CommGroup G] [TopologicalSpace G] [NormedAddCommGroup V]
  [NormedSpace ℝ V] [MulAction G V] [SphereAction G V] [PowerGroup R G] [IsTopologicalGroup G]
  [CompactSpace G] [ContinuousSMul G V]

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [ContinuousSMul G V] in
theorem smul_rescale (g : G) (r : ℝ) (y : V) : g • rescale r y = rescale r (g • y) := by
  rw [rescale, rescale, SphereAction.smul_real, SphereAction.norm_smul]

variable [Fintype {F // IsFacet Q F}] {n : ℕ} {Λ : Matrix (Fin n) {F // IsFacet Q F} R}

/-- **The chart at a vertex.** -/
theorem exists_vertex_chart [DecidableEq {F // IsFacet Q F}] (hQ : IsPolytope Q)
    (hs : IsSimple Q) {v : E} (hv : v ∈ Q.extremePoints ℝ)
    {σ : Finset {F // IsFacet Q F}} (hσ : ∀ F, F ∈ σ ↔ v ∈ F.1) (h : SpansFace Λ σ)
    (hcard : σ.card = n) :
    ∃ (O : Set (σ → V)) (γ : O → toricSpace G V (facetComplex Q) Λ), IsOpen O ∧
      IsOpenEmbedding γ ∧
      (∀ z : momentSub G V (facetComplex Q), (∀ F ∉ σ, z.1 F ≠ 0) → toToric Λ z ∈ range γ) ∧
      ∀ (u : {F // IsFacet Q F} → G), (∀ F ∉ σ, u F = 1) → ∀ y : O, ∃ y' : O,
        (∀ F, y'.1 F = u F • y.1 F) ∧ u • γ y = γ y' := by
  obtain ⟨ψ, hψ⟩ := exists_homeomorph_orbitCube hQ hs ⟨v, hv.1⟩
  obtain ⟨m, B, hm, hB, hmQ, hBm, hmB⟩ := hs.exists_vertex_coordinates hQ hv hσ
  let O : Set (σ → V) := {y | ∀ F ∉ σ, 0 < m F (B fun F => ‖y F‖)}
  have hBc : Continuous fun y : σ → V => B fun F => ‖y F‖ := by fun_prop
  have hO : IsOpen O := by
    simp only [O, ofPred_forall]
    exact isOpen_iInter_of_finite fun F => isOpen_iInter_of_finite fun _ =>
      isOpen_lt continuous_const ((hm F).comp hBc)
  -- the point of the polytope for a point of `O`, and its coordinates
  let p (y : O) : Q := ⟨B fun F => ‖y.1 F‖, (hmB _ (fun F => norm_nonneg _) y.2).1⟩
  have hp : Continuous p := (hBc.comp continuous_subtype_val).subtype_mk _
  have hmp (y : O) (F : σ) : m F (p y) = ‖y.1 F‖ :=
    (hmB _ (fun F => norm_nonneg _) y.2).2 F
  have hψ0 (y : O) (F : σ) : y.1 F = 0 → (ψ (p y)).1 F = 0 := fun h0 =>
    (hψ _ _).2 (((hmQ F _ (p y).2).2).1 ((hmp y F).trans (norm_eq_zero.2 h0)))
  have hψ0' (y : O) (F) (hF : F ∉ σ) : (ψ (p y)).1 F ≠ 0 := fun h0 =>
    (y.2 F hF).ne' (((hmQ F _ (p y).2).2).2 ((hψ _ _).1 h0))
  let Z (y : O) (F : {F // IsFacet Q F}) : V :=
    if hF : F ∈ σ then rescale ((ψ (p y)).1 F) (y.1 ⟨F, hF⟩) else
      (ψ (p y)).1 F • SphereAction.base G
  have hZ (y : O) (F) : ‖Z y F‖ = (ψ (p y)).1 F := by
    have h0 : 0 ≤ (ψ (p y)).1 F := ((ψ (p y)).2.1 F).1
    by_cases hF : F ∈ σ
    · simp only [Z, hF, dite_true]
      exact norm_rescale h0 (hψ0 y ⟨F, hF⟩)
    · simp only [Z, hF, dite_false]
      rw [norm_smul, SphereAction.norm_base, mul_one, Real.norm_of_nonneg h0]
  have hZc : Continuous Z := continuous_pi fun F => by
    have h1 : Continuous fun y : O => (ψ (p y)).1 F :=
      (continuous_apply F).comp (continuous_subtype_val.comp (ψ.continuous.comp hp))
    by_cases hF : F ∈ σ
    · simp only [Z, hF, dite_true]
      exact continuous_rescale ((continuous_apply _).comp continuous_subtype_val) h1
        fun y => hψ0 y ⟨F, hF⟩
    · simp only [Z, hF, dite_false]
      exact h1.smul continuous_const
  let j (y : O) : Slice G V (facetComplex Q) σ := ⟨⟨Z y, mem_momentSub.2
    ⟨fun F => (hZ y F).trans_le ((ψ (p y)).2.1 F).2,
      (ψ (p y)).2.2.imp fun τ hτ => ⟨hτ.1, fun F hF => (hZ y F).trans (hτ.2 F hF)⟩⟩⟩, fun F hF => by
    change Z y F ≠ 0 ∧ Z y F = ‖Z y F‖ • SphereAction.base G
    rw [← norm_ne_zero_iff, hZ]
    exact ⟨hψ0' y F hF, dite_eq_right hF⟩⟩
  have hj : Continuous j := (hZc.subtype_mk _).subtype_mk _
  -- the inverse map
  let q (z : Slice G V (facetComplex Q) σ) : Q := ψ.symm (radius Λ (toToric Λ z.1))
  have hq : Continuous q := ψ.symm.continuous.comp (continuous_radius.comp continuous_sliceMap)
  have hψq (z : Slice G V (facetComplex Q) σ) (F) : (ψ (q z)).1 F = ‖z.1.1 F‖ := by
    rw [ψ.apply_symm_apply]
    rfl
  have hqF (z : Slice G V (facetComplex Q) σ) (F) : z.1.1 F = 0 ↔ m F (q z) = 0 := by
    rw [(hmQ F _ (q z).2).2, ← hψ, hψq, norm_eq_zero]
  let Y (z : Slice G V (facetComplex Q) σ) (F : σ) : V := rescale (m F (q z)) (z.1.1 F)
  have hY (z : Slice G V (facetComplex Q) σ) (F : σ) : ‖Y z F‖ = m F (q z) :=
    norm_rescale (hmQ F _ (q z).2).1 (hqF z F).1
  have hBY (z : Slice G V (facetComplex Q) σ) : B (fun F => ‖Y z F‖) = q z := by
    simp only [hY]
    exact hBm _ (q z).2
  have hYc : Continuous Y := continuous_pi fun F => continuous_rescale
    ((continuous_apply _).comp (continuous_subtype_val.comp continuous_subtype_val))
    ((hm F).comp (continuous_subtype_val.comp hq)) fun z => (hqF z F).1
  let j' (z : Slice G V (facetComplex Q) σ) : O := ⟨Y z, fun F hF => by
    rw [hBY]
    exact lt_of_le_of_ne (hmQ F _ (q z).2).1 fun h0 => (z.2 F hF).1 ((hqF z F).2 h0.symm)⟩
  have hjj' (z) : j (j' z) = z := by
    have h1 : p (j' z) = q z := Subtype.ext (hBY z)
    refine Subtype.ext (Subtype.ext (funext fun F => ?_))
    change Z (j' z) F = z.1.1 F
    by_cases hF : F ∈ σ
    · simp only [Z, hF, dite_true]
      rw [h1, hψq]
      exact rescale_rescale (fun h0 h2 => h0 ((hqF z F).2 h2)) (hmQ F _ (q z).2).1
    · simp only [Z, hF, dite_false]
      rw [h1, hψq]
      exact (z.2 F hF).2.symm
  have hj'j (y) : j' (j y) = y := by
    have h1 : q (j y) = p y := by
      refine ψ.symm_apply_eq.2 (Subtype.ext (funext fun F => hZ y F))
    refine Subtype.ext (funext fun F => ?_)
    change rescale (m F (q (j y))) (Z y F) = y.1 F
    simp only [Z, F.2, dite_true]
    rw [h1, hmp]
    refine rescale_rescale (fun h0 h2 => h0 ?_) ((ψ (p y)).2.1 F).1
    rw [← norm_eq_zero, ← hmp, (hmQ F _ (p y).2).2, ← hψ, h2]
  let e : O ≃ₜ Slice G V (facetComplex Q) σ :=
    { toFun := j
      invFun := j'
      left_inv := hj'j
      right_inv := hjj'
      continuous_toFun := hj
      continuous_invFun := hYc.subtype_mk _ }
  refine ⟨O, sliceMap Λ ∘ e, hO, (isOpenEmbedding_sliceMap h hcard).comp e.isOpenEmbedding,
    fun z hz => ?_, fun u hu y => ?_⟩
  · obtain ⟨w, hw, -⟩ := toToric_mem_range_sliceMap h hcard hz
    exact ⟨e.symm w, by rw [Function.comp_apply, e.apply_symm_apply, hw]⟩
  · have h1 : (fun F : σ => ‖u F • y.1 F‖) = fun F => ‖y.1 F‖ :=
      funext fun F => SphereAction.norm_smul _ _
    let y' : O := ⟨fun F => u F • y.1 F, fun F hF => by
      rw [h1]
      exact y.2 F hF⟩
    have h2 : p y' = p y := Subtype.ext (congrArg B h1)
    refine ⟨y', fun F => rfl, congrArg (toToric Λ) (Subtype.ext (funext fun F => ?_))⟩
    change u F • Z y F = Z y' F
    by_cases hF : F ∈ σ
    · simp only [Z, hF, dite_true, h2, y']
      exact smul_rescale _ _ _
    · simp only [Z, hF, dite_false, h2, hu F hF, one_smul]

/-- **The action of `Gⁿ` on `M(K, Λ)` is locally standard**, where `K` is the complex of the facets
of a simple polytope of dimension `n` and `Λ` is a characteristic function. -/
theorem isLocallyStandard_residualAction (hQ : IsPolytope Q) (hs : IsSimple Q) (hne : Q.Nonempty)
    (hd : affineDim Q = n) (hΛ : IsCharacteristic (facetComplex Q) Λ)
    (h : Function.Surjective (matrixHom G Λ)) :
    letI := residualAction (E := V) (K := facetComplex Q) h
    IsLocallyStandard R G V (n := n) (toricSpace G V (facetComplex Q) Λ) := by
  classical
  let := residualAction (E := V) (K := facetComplex Q) h
  intro x
  obtain ⟨z, rfl⟩ := Quotient.exists_rep x
  -- a vertex of `Q` that lies on all facets with `z F = 0`
  obtain ⟨ψ, hψ⟩ := exists_homeomorph_orbitCube hQ hs hne
  let p : Q := ψ.symm (radius Λ (toToric Λ z))
  have hp (F) : z.1 F = 0 ↔ p.1 ∈ F.1 := by
    rw [← hψ, ψ.apply_symm_apply]
    exact norm_eq_zero.symm
  obtain ⟨v, hv, hvp⟩ := exists_extremePoint_mem hQ
    (isFace_sInter hQ (S := {F | IsFacet Q F ∧ p.1 ∈ F}) fun F hF => hF.1.1)
    ⟨p.1, p.2, fun F hF => hF.2⟩
  let σ : Finset {F // IsFacet Q F} := {F | v ∈ F.1}
  have hσ : ∀ F, F ∈ σ ↔ v ∈ F.1 := fun F => by simp [σ]
  have hcard : σ.card = n := (hs.card_facets_eq hQ hv hσ).trans hd
  have hspan : SpansFace Λ σ := hΛ.spansFace (by
    rcases σ.eq_empty_or_nonempty with h0 | h0
    · exact .inl h0
    · exact .inr ⟨h0, v, fun F hF => (hσ F).1 hF⟩)
  obtain ⟨O, γ, hO, hγ, hmem, hequi⟩ := exists_vertex_chart (G := G) (V := V)
    hQ hs hv hσ hspan hcard
  have hx : toToric Λ z ∈ range γ :=
    hmem z fun F hF h0 => hF ((hσ F).2 (hvp.2 _ ⟨F.2, (hp F).1 h0⟩))
  have hOne : Nonempty O := ⟨hx.choose⟩
  -- the matrix
  obtain ⟨N, hN⟩ := spansFace_iff.1 hspan
  let a : Fin n ≃ σ := (σ.equivFinOfCardEq hcard).symm
  have hN' : Λ.submatrix id ((↑) : σ → _) * N = 1 :=
    (Matrix.mul_eq_one_comm_of_equiv (σ.equivFinOfCardEq hcard)).1 hN
  let A : Matrix (Fin n) (Fin n) R := N.submatrix a id
  have hA : IsUnit A := by
    refine IsUnit.of_mul_eq_one (Λ.submatrix id fun i => (a i : {F // IsFacet Q F})) ?_
    have h1 := congrArg (fun M : Matrix σ σ R => M.submatrix a a) hN
    rw [← Matrix.submatrix_mul_equiv N _ a (Equiv.refl _) a] at h1
    change N.submatrix a id * Λ.submatrix id (Subtype.val ∘ a) = 1
    simpa [Matrix.submatrix_one_equiv] using h1
  -- the action of an element of `Gⁿ`
  have hact (w : Fin n → G) (y : O) : ∃ y' : O, (∀ i, y'.1 (a i) = matrixHom G A w i • y.1 (a i)) ∧
      w • γ y = γ y' := by
    let t (F : {F // IsFacet Q F}) : G := if hF : F ∈ σ then matrixHom G N w ⟨F, hF⟩ else 1
    have ht : ∀ F ∉ σ, t F = 1 := fun F hF => dite_eq_right hF
    have hw : matrixHom G Λ t = w := by
      rw [matrixHom_eq_submatrix Λ σ ht]
      have h1 : (fun F : σ => t F) = matrixHom G N w := funext fun F => dite_eq_left F.2
      rw [h1, ← matrixHom_mul, hN', matrixHom_one]
    obtain ⟨y', hy', hγy⟩ := hequi t ht y
    refine ⟨y', fun i => ?_, ?_⟩
    · rw [hy', show t (a i) = matrixHom G N w (a i) from dite_eq_left (a i).2]
      rfl
    · rw [← hγy]
      conv_lhs => rw [← hw]
      exact residualAction_smul h t (γ y)
  let c : OpenPartialHomeomorph (toricSpace G V (facetComplex Q) Λ) (Fin n → V) :=
    (hγ.toOpenPartialHomeomorph γ).symm.trans
      ((hO.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _).transHomeomorph
        (Homeomorph.piCongrLeft (Y := fun _ => V) a).symm)
  have hsource : c.source = range γ := by simp [c]
  have hcγ (y : O) (i : Fin n) : c (γ y) i = y.1 (a i) := by
    have h1 : (hγ.toOpenPartialHomeomorph γ).symm (γ y) = y :=
      (hγ.toOpenPartialHomeomorph γ).left_inv (mem_univ y)
    simp [c, h1]
  refine ⟨c, A, hA, hsource ▸ hx, fun w y hy => ?_⟩
  rw [hsource] at hy ⊢
  obtain ⟨y, rfl⟩ := hy
  obtain ⟨y', hy', hγy⟩ := hact w y
  refine ⟨⟨y', hγy.symm⟩, fun i => ?_⟩
  rw [hγy, hcγ, hcγ, hy']

end TopComb.QuasitoricManifolds
