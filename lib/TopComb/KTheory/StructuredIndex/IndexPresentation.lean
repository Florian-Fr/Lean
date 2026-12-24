module

public import TopComb.KTheory.EquivariantThom.IndexMap
public import TopComb.KTheory.StructuredIndex.IdempotentBundles

/-!
# Index bundles as images of idempotent operators

Let `E` be a bundle over `X × S`, where `S` is a quantized space. For large `n` the index bundle
`Fₙ` is the image of the idempotent operators `polyIdem P E n x` on the functions of degree `n`
with coefficients in the ambient representation of `E`
(`TopComb.EquivariantThom.exists_isIndex_polyBundle`). Hence the character of `Fₙ` at a fixed point
`x` is the trace of `g` on the image of `polyIdem P E n x`
(`TopComb.EquivariantThom.fixedCharacter_polyBundle`).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits TauCeti Topology MeasureTheory
open scoped Classical MonoidalCategory

namespace TopComb.EquivariantThom

open BurnsideRing ContinuousBundle Quantization

universe u v

variable {G : Type u} [Group G] {X : Type v} [TopologicalSpace X] [MulAction G X]
  {P S : Type} [TopologicalSpace P] [MeasureSpace P] [TopologicalSpace S] [Quantization P S]
  [CompactProbabilitySpace P] [MulAction G P] [MulAction G S] [Invariant G P] [CompactSpace X]
  {E : ContinuousBundle G (X × S)} {n : ℕ} {δ : ℝ}

section Small

variable (hδ : ∀ x, ‖idemCommutator P E n x‖ ≤ δ) (hs : 100 * idemBound P E ^ 11 * δ ≤ 1)

/-- The bundle over `X` which is the image of the idempotent operators `polyIdem P E n x` on the
functions of degree `n`. -/
def polyBundle : ContinuousBundle G X :=
  idemBundle (V := polyRep P E.ambient n) (fun x ↦ ofOp (polyIdem P E n x))
    (fun g x ↦ congrArg ofOp (polyIdem_naturality hδ hs g x))
    (matrixContinuous_ofOp (continuous_polyIdem hδ hs))
    fun x ↦ congrArg ofOp (polyIdem_comp_self hδ hs x)

theorem idemFun_polyBundle (x : X) :
    idemFun (polyBundle hδ hs) x = ofOp (polyIdem P E n x) :=
  idemFun_idemBundle (V := polyRep P E.ambient n) (fun x ↦ ofOp (polyIdem P E n x)) _ _ _ x

/-- **The character of the index bundle at a fixed point.** -/
theorem fixedCharacter_polyBundle (g : G) (x : X) (hx : g • x = x) :
    fixedCharacter g x hx (SplitK0.of (polyBundle hδ hs)) =
      LinearMap.trace ℂ _ ((polyAction P E.ambient n g).toLinearMap ∘ₗ
        (polyIdem P E n x).toLinearMap) := by
  rw [fixedCharacter_of]
  exact congrArg (fun m : FGModuleCat.of ℂ (Idx P n → CoordSpace E.ambient.V) ⟶ FGModuleCat.of ℂ _ ↦
    homTrace (m ≫ ofOp (polyAction P E.ambient n g))) (idemFun_polyBundle hδ hs x)

/-- The index presentation of `E` by the bundle `polyBundle`, for a small commutator. -/
theorem exists_indexDatum_polyBundle : ∃ D : IndexDatum P E (polyBundle hδ hs),
    ∀ x s t, homOp _ _ (D.kernelFun x s t) = idemOp P E (x, s) ∘L evalAt P _ n s ∘L
      polyInv P E n x ∘L coeffAt P _ n t ∘L idemOp P E (x, t) := by
  let W : FGModuleCat ℂ := FGModuleCat.of ℂ (Idx P n → CoordSpace E.ambient.V)
  let ι (x : X) : (polyBundle hδ hs).ambient.V ⟶ W := ofOp (polyIdem P E n x)
  let π (x : X) : W ⟶ (polyBundle hδ hs).ambient.V := ofOp (polyIdem P E n x)
  have hii (x : X) : ofOp (polyIdem P E n x) ≫ ofOp (polyIdem P E n x) = ofOp (polyIdem P E n x) :=
    congrArg ofOp (polyIdem_comp_self hδ hs x)
  have hιc : MatrixContinuous ι := matrixContinuous_ofOp (continuous_polyIdem hδ hs)
  have hπc : MatrixContinuous π := matrixContinuous_ofOp (continuous_polyIdem hδ hs)
  have hιg (g : G) (x : X) : actionHom (polyBundle hδ hs).ambient g ≫ ι (g • x) =
      ι x ≫ ofOp (polyAction P E.ambient n g) := congrArg ofOp (polyIdem_naturality hδ hs g x)
  have hπg (g : G) (x : X) : ofOp (polyAction P E.ambient n g) ≫ π (g • x) =
      π x ≫ actionHom (polyBundle hδ hs).ambient g := congrArg ofOp (polyIdem_naturality hδ hs g x)
  have hF := idemFun_polyBundle hδ hs
  have hι (x : X) : idemFun (polyBundle hδ hs) x ≫ ι x = ι x :=
    (congrArg (· ≫ _) (hF x)).trans (hii x)
  have hπ (x : X) : π x ≫ idemFun (polyBundle hδ hs) x = π x :=
    (congrArg (_ ≫ ·) (hF x)).trans (hii x)
  have hιπ (x : X) : ι x ≫ π x = idemFun (polyBundle hδ hs) x := (hii x).trans (hF x).symm
  have hπι (x : X) : π x ≫ ι x = ofOp (polyIdem P E n x) := hii x
  have hcE : MatrixContinuous fun p : X × P ↦ idemFun E (basePt p.1 p.2) :=
    (matrixContinuous_idemFun E).pull continuous_basePt
  have hE (g : G) (x : X) (s : P) : actionHom E.ambient g ≫ idemFun E (basePt (g • x) (g • s)) =
      idemFun E (basePt x s) ≫ actionHom E.ambient g := by
    rw [← smul_basePt]
    exact ambientFun_naturality (𝟙 E) g (basePt x s)
  let D : IndexDatum P E (polyBundle hδ hs) :=
    { incl := fun x s ↦ ι x ≫ ofOp (evalAt P _ n s) ≫ coordInv E.ambient.V ≫
        idemFun E (basePt x s)
      retr := fun x s ↦ idemFun E (basePt x s) ≫ coordHom E.ambient.V ≫
        ofOp (coeffAt P _ n s) ≫ ofOp (polyInv P E n x) ≫ π x
      continuous_incl := (hιc.pull continuous_fst).comp
        (((matrixContinuous_ofOp (continuous_evalAt n)).pull continuous_snd).comp
          ((MatrixContinuous.const (coordInv E.ambient.V)).comp hcE))
      continuous_retr := hcE.comp ((MatrixContinuous.const (coordHom E.ambient.V)).comp
        (((matrixContinuous_ofOp (continuous_coeffAt n)).pull continuous_snd).comp
          (((matrixContinuous_ofOp (continuous_polyInv hδ hs)).pull continuous_fst).comp
            (hπc.pull continuous_fst))))
      smul_incl := fun g x s ↦ by
        have h1 := comp_squares (hιg g x) (ofOp_evalAt_naturality E.ambient n g s)
          (ofOp_comp_coordInv E.ambient g) (hE g x s)
          ((Category.comp_id _).trans (Category.id_comp _).symm)
        simp only [Category.comp_id] at h1
        exact h1
      smul_retr := fun g x s ↦ comp_squares (hE g x s)
        (actionHom_comp_coordHom E.ambient g) (ofOp_coeffAt_naturality E.ambient n g s)
        (ofOp_polyInv_naturality hδ hs g x) (hπg g x)
      idem_incl := fun x s ↦ by rw [← Category.assoc, hι]
      incl_idem := fun x s ↦ by simp only [Category.assoc, idemFun_idem]
      idem_retr := fun x s ↦ by rw [← Category.assoc, idemFun_idem]
      retr_idem := fun x s ↦ by simp only [Category.assoc, hπ]
      integral_eq := fun x ↦ by
        have hιp : ι x ≫ ofOp (polyIdem P E n x) = ι x := by
          rw [← hπι, ← Category.assoc, hιπ, hι]
        have hpπ : ofOp (polyIdem P E n x) ≫ π x = π x := by
          rw [← hπι, Category.assoc, hιπ, hπ]
        rw [integral_evalAt_coeffAt, ← hιπ x]
        exact ofOp_compression (polyInv_comp_compression hδ hs x) hιp hpπ }
  refine ⟨D, fun x s t ↦ ?_⟩
  refine (homOp_kernel E x s t (polyInv P E n x) (polyIdem P E n x) (ι x) (π x) (hπι x)).trans ?_
  rw [polyIdem_comp_polyInv hδ hs]

end Small

variable (P E) in
/-- **The index sequence of the images of idempotent operators.** Each bundle over `X × S` has an
index sequence whose members are the bundles `polyBundle` for large `n`. -/
theorem exists_isIndex_polyBundle : ∃ F : ℕ → ContinuousBundle G X, IsIndex P E F ∧
    ∀ᶠ n in Filter.atTop, ∃ (δ : ℝ) (hδ : ∀ x, ‖idemCommutator P E n x‖ ≤ δ)
      (hs : 100 * idemBound P E ^ 11 * δ ≤ 1), F n = polyBundle hδ hs := by
  have key (n : ℕ) : ∃ (F : ContinuousBundle G X) (D : IndexDatum P E F),
      (∀ δ : ℝ, (∀ x, ‖idemCommutator P E n x‖ ≤ δ) → 100 * idemBound P E ^ 11 * δ ≤ 1 →
        ∀ x s t, homOp _ _ (D.kernelFun x s t) = idemOp P E (x, s) ∘L evalAt P _ n s ∘L
          polyInv P E n x ∘L coeffAt P _ n t ∘L idemOp P E (x, t)) ∧
      ((∃ δ : ℝ, (∀ x, ‖idemCommutator P E n x‖ ≤ δ) ∧ 100 * idemBound P E ^ 11 * δ ≤ 1) →
        ∃ (δ : ℝ) (hδ : ∀ x, ‖idemCommutator P E n x‖ ≤ δ)
          (hs : 100 * idemBound P E ^ 11 * δ ≤ 1), F = polyBundle hδ hs) := by
    by_cases h : ∃ δ : ℝ, (∀ x, ‖idemCommutator P E n x‖ ≤ δ) ∧
        100 * idemBound P E ^ 11 * δ ≤ 1
    · obtain ⟨δ, h1, h2⟩ := h
      obtain ⟨D, hD⟩ := exists_indexDatum_polyBundle h1 h2
      exact ⟨_, D, fun _ _ _ ↦ hD, fun _ ↦ ⟨δ, h1, h2, rfl⟩⟩
    · obtain ⟨F, hF⟩ := (inferInstance : HasZeroObject (ContinuousBundle G X)).zero
      exact ⟨F, zeroDatum E hF, fun δ h1 h2 ↦ (h ⟨δ, h1, h2⟩).elim, fun h' ↦ (h h').elim⟩
  choose F D hD hF using key
  have hinv (x : X) (s t : P) (h : proj s = proj t) :
      idemOp P E (x, s) = idemOp P E (x, t) := by
    rw [idemOp_apply, idemOp_apply, basePt_eq h x]
  have hC : 0 < idemBound P E := one_pos.trans_le (one_le_idemBound P E)
  refine ⟨F, ⟨D, continuous_indexDefect D, fun l ε hε ↦ ?_⟩, ?_⟩
  swap
  · have hδ0 : 0 < 1 / (100 * idemBound P E ^ 11) := by positivity
    filter_upwards [eventually_norm_commutator_le (idemOp P E) hinv hδ0] with n hn
    refine hF n ⟨_, hn, ?_⟩
    rw [mul_one_div_cancel (by positivity)]
  obtain ⟨c, hc, hl⟩ := exists_bound_linearForm l
  let d := (Module.finrank ℂ E.ambient.V : ℝ)
  have hd : 0 ≤ d := Nat.cast_nonneg _
  -- a bound for the commutators for which the defect is at most `ε`
  let δ := min (1 / (100 * idemBound P E ^ 11)) (ε / (300 * idemBound P E ^ 16 * (c * (d * d) + 1)))
  have hδ0 : 0 < δ := lt_min (by positivity) (by positivity)
  have h1 : 100 * idemBound P E ^ 11 * δ ≤ 1 := by
    have h2 : δ ≤ 1 / (100 * idemBound P E ^ 11) := min_le_left _ _
    rwa [le_div_iff₀ (by positivity), mul_comm] at h2
  have h2 : c * (d * (d * (300 * idemBound P E ^ 16 * δ))) ≤ ε := by
    have h3 : δ ≤ ε / (300 * idemBound P E ^ 16 * (c * (d * d) + 1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h3
    have h4 : 0 ≤ 300 * idemBound P E ^ 16 * δ := by positivity
    nlinarith
  filter_upwards [eventually_norm_commutator_le (idemOp P E) hinv hδ0] with n hn x s
  exact (integral_norm_linearForm_le (continuous_indexDefect D n x s) hc (by positivity) hl
    fun φ ↦ norm_integral_defect_le hn h1 x s φ
      (hD n δ hn h1 x s)).trans h2

end TopComb.EquivariantThom
