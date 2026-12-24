module

public import TopComb.TransformationGroups.KnotSpaceGram
public import TopComb.TransformationGroups.CoveringHomotopy

/-!
# The `O(n)`-space of a family of Gram matrices

G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972), Section V.10.
Let `n ≥ 2` and let `C = {(r, w) ∈ ℝ × ℂ | |w| ≤ r}` be the cone of Gram matrices of pairs of
vectors of `ℝⁿ`. A map `S : X → C` defines the `O(n)`-space

  `W(S) = {(x, M) | M ∈ ℝⁿ × ℝⁿ, γ(M) = S(x)}`

over `X`, the pull-back of `ℝⁿ × ℝⁿ` along `X → C ≅ (ℝⁿ × ℝⁿ)/O(n)` (`TopComb.GramSpace`,
`TopComb.gramSpaceOver`).

* `TopComb.equivalent_gramSpaceOver`: an `O(n)`-space `W` over `X` with an equivariant map
  `μ : W → ℝⁿ × ℝⁿ` whose Gram matrix at `w` is `S(p(w))` is equivalent over `X` to `W(S)`.
* `TopComb.gramSpaceOver_equivalent_of_homotopy`: homotopies of `S` with constant orbit types give
  equivalent spaces.
* `TopComb.gramSpaceOver_equivalent_of_angle`: `W(S) ≅ W(S')` over `X` when `w(x)` and `w'(x)` have
  the same direction at the points with `|w| = r`.
* `TopComb.gramSpaceOver_equivalent_of_rotation`: `W(r, w) ≅ W(r, u² w)` over `X` for a function
  `u` with `|u| = 1`, continuous off the zeros of `r`.
* `TopComb.gramSpaceOver_equivalent_conj`: `W(r, w) ≅ W(r, w̄)` over `X`.
-/

@[expose] public section

noncomputable section

open Set Metric Function MulAction Topology Complex ComplexConjugate Matrix

namespace TopComb

attribute [local instance] continuousSMul_orthogonalGroup_euclideanSpace

variable {n : ℕ} (hn : 2 ≤ n) {X : Type} [TopologicalSpace X]

/-- The map `X → (ℝⁿ × ℝⁿ)/O(n)` of a family of Gram matrices. -/
def gramOrbitMap (S : C(X, gramCone)) :
    C(X, orbitRel.Quotient (orthogonalGroup (Fin n) ℝ) (FramePair n)) :=
  ⟨fun x => (gramHomeomorph hn).symm (S x), (gramHomeomorph hn).symm.continuous.comp S.continuous⟩

/-- **The `O(n)`-space `W(S)`** of a family `S : X → C` of Gram matrices: the pairs `(x, M)` with
`γ(M) = S(x)`. -/
abbrev GramSpace (S : C(X, gramCone)) : Type :=
  Pullback (gramOrbitMap hn S)

namespace GramSpace

variable {hn} {S : C(X, gramCone)}

theorem pairGram_snd (p : GramSpace hn S) :
    pairGram (Pullback.snd _ p) = S (Pullback.fst _ p) := by
  have h := congrArg (fun q => (gramHomeomorph hn q : ℝ × ℂ)) (Pullback.apply_fst p)
  simp only [gramOrbitMap, ContinuousMap.coe_mk, Homeomorph.apply_symm_apply] at h
  exact h.symm

/-- The point `(x, M)` of `W(S)`. -/
def mk (x : X) (M : FramePair n) (h : pairGram M = S x) : GramSpace hn S :=
  Pullback.mk x M (by
    apply (gramHomeomorph hn).injective
    refine Subtype.ext ?_
    simp only [gramOrbitMap, ContinuousMap.coe_mk, Homeomorph.apply_symm_apply]
    exact h.symm)

theorem continuous_mk {Z : Type*} [TopologicalSpace Z] {f : Z → X} {M : Z → FramePair n}
    (hf : Continuous f) (hM : Continuous M) (h : ∀ z, pairGram (M z) = S (f z)) :
    Continuous fun z => (mk (f z) (M z) (h z) : GramSpace hn S) :=
  (hf.prodMk hM).subtype_mk _

end GramSpace

variable {σ : X → OrbitType (orthogonalGroup (Fin n) ℝ)}

/-- **`W(S)` as an `O(n)`-space over `X`**, with the orbit types of the Gram matrices `S(x)`. -/
def gramSpaceOver (S : C(X, gramCone)) (hσ : ∀ x, σ x = coneStructure n (S x)) :
    SpaceOver σ (GramSpace hn S) where
  homeo := Pullback.orbitHomeomorph _
  orbitStructure_homeo q := by
    rw [Pullback.orbitStructure_eq, orbitStructure_eq_coneStructure hn, hσ]
    exact congrArg (fun p : gramCone => coneStructure n p)
      ((gramHomeomorph hn).apply_symm_apply _).symm

theorem gramSpaceOver_proj {S : C(X, gramCone)} (hσ : ∀ x, σ x = coneStructure n (S x))
    (p : GramSpace hn S) : (gramSpaceOver hn S hσ).proj p = Pullback.fst _ p :=
  rfl

/-- **Recognition of `W(S)`**: an `O(n)`-space `W` over `X` with an equivariant map
`μ : W → ℝⁿ × ℝⁿ` such that `μ(w)` has the Gram matrix `S(p(w))` is equivalent over `X` to
`W(S)`. -/
theorem equivalent_gramSpaceOver [T2Space X] {W : Type*} [TopologicalSpace W] [T1Space W]
    [MulAction (orthogonalGroup (Fin n) ℝ) W] [ContinuousSMul (orthogonalGroup (Fin n) ℝ) W]
    (s : SpaceOver σ W) (S : C(X, gramCone)) (hσ : ∀ x, σ x = coneStructure n (S x))
    {μ : W → FramePair n} (hμ : Continuous μ)
    (hμs : ∀ (g : orthogonalGroup (Fin n) ℝ) w, μ (g • w) = g • μ w)
    (h : ∀ w, pairGram (μ w) = S (s.proj w)) : s.Equivalent (gramSpaceOver hn S hσ) :=
  SpaceOver.equivalent_of_map s _ ⟨⟨fun w => GramSpace.mk (s.proj w) (μ w) (h w),
    GramSpace.continuous_mk s.continuous_proj hμ h⟩, fun g w =>
      Pullback.ext (s.proj_smul g w) (hμs g w)⟩ fun _ => rfl

/-- **Homotopy invariance of `W(S)`**: a homotopy of families of Gram matrices with constant orbit
types gives an equivalence over `X`. -/
theorem gramSpaceOver_equivalent_of_homotopy [T2Space X] (hX : HereditarilyParacompact X)
    {S S' : C(X, gramCone)} (hσ : ∀ x, σ x = coneStructure n (S x))
    (hσ' : ∀ x, σ x = coneStructure n (S' x)) (H : ContinuousMap.Homotopy S S')
    (hH : ∀ t x, coneStructure n (H (t, x)) = σ x) :
    (gramSpaceOver hn S hσ).Equivalent (gramSpaceOver hn S' hσ') := by
  let K : ContinuousMap.Homotopy (gramOrbitMap hn S) (gramOrbitMap hn S') :=
    { toFun := fun p => (gramHomeomorph hn).symm (H p)
      continuous_toFun := (gramHomeomorph hn).symm.continuous.comp H.continuous
      map_zero_left := fun x => by rw [H.apply_zero]; rfl
      map_one_left := fun x => by rw [H.apply_one]; rfl }
  exact exists_equivariantHomeomorph_pullback_of_homotopy
    (isFiniteDimRealLieGroup_orthogonalGroup n) hX σ K fun t x => by
      rw [orbitStructure_eq_coneStructure hn]
      change coneStructure n (gramHomeomorph hn ((gramHomeomorph hn).symm (H (t, x)))) = _
      rw [Homeomorph.apply_symm_apply, hH]

/-- **Equal directions on the boundary give equivalent spaces**: `W(S) ≅ W(S')` over `X` when, at
every point, both Gram matrices vanish, or both are nonsingular, or both are nonzero and singular
with the same direction `w/r`. -/
theorem gramSpaceOver_equivalent_of_angle [T2Space X] (hX : HereditarilyParacompact X)
    {S S' : C(X, gramCone)} (hσ : ∀ x, σ x = coneStructure n (S x))
    (hσ' : ∀ x, σ x = coneStructure n (S' x))
    (h : ∀ x, ((S x).1.1 = 0 ∧ (S' x).1.1 = 0) ∨
      (‖(S x).1.2‖ < (S x).1.1 ∧ ‖(S' x).1.2‖ < (S' x).1.1) ∨
        (0 < (S x).1.1 ∧ 0 < (S' x).1.1 ∧ ∃ z : ℂ, ‖z‖ = 1 ∧ (S x).1.2 = (S x).1.1 * z ∧
          (S' x).1.2 = (S' x).1.1 * z)) :
    (gramSpaceOver hn S hσ).Equivalent (gramSpaceOver hn S' hσ') := by
  have hmem : ∀ (t : unitInterval) (p q : gramCone),
      (1 - (t : ℝ)) • p.1 + (t : ℝ) • q.1 ∈ gramCone := fun t p q => by
    change ‖(1 - (t : ℝ)) • p.1.2 + (t : ℝ) • q.1.2‖ ≤ (1 - (t : ℝ)) • p.1.1 + (t : ℝ) • q.1.1
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg t.2.1,
      Real.norm_of_nonneg (sub_nonneg.2 t.2.2)]
    exact add_le_add (mul_le_mul_of_nonneg_left p.2 (sub_nonneg.2 t.2.2))
      (mul_le_mul_of_nonneg_left q.2 t.2.1)
  let H : ContinuousMap.Homotopy S S' :=
    { toFun := fun p => ⟨(1 - (p.1 : ℝ)) • (S p.2).1 + (p.1 : ℝ) • (S' p.2).1, hmem _ _ _⟩
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        have h₁ : Continuous fun p : unitInterval × X => (S p.2).1 :=
          continuous_subtype_val.comp (S.continuous.comp continuous_snd)
        have h₂ : Continuous fun p : unitInterval × X => (S' p.2).1 :=
          continuous_subtype_val.comp (S'.continuous.comp continuous_snd)
        have h₃ : Continuous fun p : unitInterval × X => (p.1 : ℝ) :=
          continuous_subtype_val.comp continuous_fst
        exact ((continuous_const.sub h₃).smul h₁).add (h₃.smul h₂)
      map_zero_left := fun x => Subtype.ext (by simp)
      map_one_left := fun x => Subtype.ext (by simp) }
  refine gramSpaceOver_equivalent_of_homotopy hn hX hσ hσ' H fun t x => ?_
  have h₀ : (0 : ℝ) ≤ 1 - t := sub_nonneg.2 t.2.2
  have h₁ : (0 : ℝ) ≤ t := t.2.1
  have hv : (H (t, x)).1 = ((1 - (t : ℝ)) * (S x).1.1 + (t : ℝ) * (S' x).1.1,
      (1 - (t : ℝ)) • (S x).1.2 + (t : ℝ) • (S' x).1.2) := rfl
  have hpos : ∀ a b : ℝ, 0 < a → 0 < b → 0 < (1 - (t : ℝ)) * a + t * b := fun a b ha hb => by
    rcases h₁.eq_or_lt with h | h
    · rw [← h]
      simpa using ha
    · exact add_pos_of_nonneg_of_pos (mul_nonneg h₀ ha.le) (mul_pos h hb)
  rcases h x with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h', z, hz, e, e'⟩
  · rw [hσ, coneStructure_zero h, coneStructure_zero]
    rw [hv, h, h', mul_zero, mul_zero, add_zero]
  · rw [hσ, coneStructure_interior h, coneStructure_interior]
    rw [hv]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg h₀, Real.norm_of_nonneg h₁]
    linarith [hpos _ _ (sub_pos.2 h) (sub_pos.2 h')]
  · have hn₀ : ‖(S x).1.2‖ = (S x).1.1 := by
      rw [e, norm_mul, hz, mul_one, Complex.norm_real, Real.norm_of_nonneg h.le]
    rw [hσ, coneStructure_boundary h hn₀, coneStructure_boundary]
    · rw [hv]
      exact hpos _ _ h h'
    · have : (H (t, x)).1.2 = ((H (t, x)).1.1 : ℂ) * z := by
        rw [hv, e, e']
        simp only [Complex.real_smul]
        push_cast
        ring
      rw [this, norm_mul, hz, mul_one, Complex.norm_real, Real.norm_of_nonneg]
      rw [hv]
      exact (hpos _ _ h h').le

/-- **Rotations of the plane give equivalent spaces**: `W(r, w) ≅ W(r, ū² w)` over `X` for a
function `u : X → S¹` that is continuous off the zeros of `r`. -/
theorem gramSpaceOver_equivalent_of_rotation [T2Space X]
    {S S' : C(X, gramCone)} (hσ : ∀ x, σ x = coneStructure n (S x))
    (hσ' : ∀ x, σ x = coneStructure n (S' x)) {u : X → ℂ}
    (hu : ContinuousOn u {x | (S x).1.1 ≠ 0}) (hu₁ : ∀ x, normSq (u x) = 1)
    (h₁ : ∀ x, (S' x).1.1 = (S x).1.1) (h₂ : ∀ x, (S' x).1.2 = (S x).1.2 * conj (u x) ^ 2) :
    (gramSpaceOver hn S hσ).Equivalent (gramSpaceOver hn S' hσ') := by
  let μ : GramSpace hn S → FramePair n := fun p =>
    frameRight (u (Pullback.fst _ p)) 0 (Pullback.snd _ p)
  have hμ : ∀ p, pairGram (μ p) = S' (Pullback.fst _ p) := fun p => by
    rw [pairGram_frameRight, GramSpace.pairGram_snd, hu₁]
    refine Prod.ext ?_ ?_
    · simp [h₁]
    · simp [h₂]
  refine equivalent_gramSpaceOver hn _ S' hσ' (μ := μ) ?_
    (fun g p => frameRight_smul _ _ _ _) hμ
  have hopen : IsOpen {x | (S x).1.1 ≠ 0} :=
    isOpen_ne_fun (continuous_fst.comp (continuous_subtype_val.comp S.continuous))
      continuous_const
  refine continuous_iff_continuousAt.2 fun p => ?_
  by_cases hp : (S (Pullback.fst _ p)).1.1 = 0
  · -- over the zeros of `r` the norm of `μ` tends to `0`
    have h0 : μ p = 0 := by
      have h := congrArg Prod.fst (hμ p)
      rw [h₁, hp] at h
      have h3 : ‖(μ p).1‖ ^ 2 + ‖(μ p).2‖ ^ 2 = 0 := h
      refine Prod.ext (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ?_))
        (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ?_)) <;>
      nlinarith [sq_nonneg ‖(μ p).1‖, sq_nonneg ‖(μ p).2‖]
    have hc : Continuous fun q : GramSpace hn S => (S (Pullback.fst _ q)).1.1 :=
      continuous_fst.comp (continuous_subtype_val.comp (S.continuous.comp
        (Pullback.fst _).continuous))
    have hr : ∀ q : GramSpace hn S, ‖(μ q).1‖ ^ 2 + ‖(μ q).2‖ ^ 2 =
        (S (Pullback.fst _ q)).1.1 := fun q => (congrArg Prod.fst (hμ q)).trans (h₁ _)
    have hs : Filter.Tendsto (fun q : GramSpace hn S => Real.sqrt (S (Pullback.fst _ q)).1.1)
        (𝓝 p) (𝓝 0) := by
      have h := (Real.continuous_sqrt.comp hc).tendsto p
      have h0 : (Real.sqrt ∘ fun q : GramSpace hn S => (S (Pullback.fst _ q)).1.1) p = 0 :=
        (congrArg Real.sqrt hp).trans Real.sqrt_zero
      rwa [h0] at h
    rw [ContinuousAt, h0]
    refine tendsto_zero_iff_norm_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _)
      (fun q => ?_) hs)
    rw [Prod.norm_def, ← hr]
    exact max_le (Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖(μ q).2‖]))
      (Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖(μ q).1‖]))
  · have h₃ : ContinuousAt (fun q : GramSpace hn S => u (Pullback.fst _ q)) p :=
      ContinuousAt.comp (f := fun q : GramSpace hn S => Pullback.fst _ q)
        (hu.continuousAt (hopen.mem_nhds hp)) (Pullback.fst _).continuous.continuousAt
    exact continuous_frameRight.continuousAt.comp
      ((h₃.prodMk continuousAt_const).prodMk (Pullback.snd _).continuous.continuousAt)

/-- **Reflections of the plane give equivalent spaces**: `W(r, w) ≅ W(r, w̄)` over `X`. -/
theorem gramSpaceOver_equivalent_conj [T2Space X]
    {S S' : C(X, gramCone)} (hσ : ∀ x, σ x = coneStructure n (S x))
    (hσ' : ∀ x, σ x = coneStructure n (S' x))
    (h₁ : ∀ x, (S' x).1.1 = (S x).1.1) (h₂ : ∀ x, (S' x).1.2 = conj (S x).1.2) :
    (gramSpaceOver hn S hσ).Equivalent (gramSpaceOver hn S' hσ') := by
  refine equivalent_gramSpaceOver hn _ S' hσ'
    (μ := fun p => frameRight 0 1 (Pullback.snd _ p)) ?_ (fun g p => frameRight_smul _ _ _ _)
    fun p => ?_
  · have h : Continuous fun p : GramSpace hn S => (((0 : ℂ), (1 : ℂ)), Pullback.snd _ p) :=
      continuous_const.prodMk (Pullback.snd _).continuous
    exact continuous_frameRight.comp h
  · rw [pairGram_frameRight, GramSpace.pairGram_snd]
    refine Prod.ext ?_ ?_
    · rw [gramSpaceOver_proj, h₁]
      simp
    · rw [gramSpaceOver_proj, h₂]
      simp

end TopComb
