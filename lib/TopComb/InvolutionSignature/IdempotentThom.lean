module

public import TopComb.InvolutionSignature.LocalThom

@[expose] public section

/-!
# The Thom isomorphism for the images of a family of idempotents

Let `Q : Y → End(V)` be a continuous family of idempotents of rank `r ≥ 2` on a finite-dimensional
vector space `V`, over any space `Y`. The space `{(y, v) | Q_y v = v}`
(`TopComb.InvolutionSignature.imageBundle`) has local product charts, and for a class `Θ` in the
cohomology of degree `r` of the pair of this space and the set of the pairs with `v ≠ 0` that is not
zero on any fibre, `x ↦ q^*x ⌣ Θ` is an isomorphism
(`TopComb.InvolutionSignature.bijective_cupPull_imageBundle`).
-/

noncomputable section

open Set Topology TauCeti Module Function
open TopComb.FramedManifolds

namespace TopComb.InvolutionSignature

section Intertwiner

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **The intertwiner** `P Q + (1 - P) (1 - Q)` of two idempotents. -/
def intertwiner (P Q : V →L[ℝ] V) : V →L[ℝ] V := P * Q + (1 - P) * (1 - Q)

theorem intertwiner_self {P : V →L[ℝ] V} (hP : IsIdempotentElem P) : intertwiner P P = 1 := by
  rw [intertwiner, hP.eq, hP.one_sub.eq, add_sub_cancel]

theorem mul_intertwiner {P Q : V →L[ℝ] V} (hP : IsIdempotentElem P) (hQ : IsIdempotentElem Q) :
    P * intertwiner P Q = intertwiner P Q * Q := by
  have h₁ : P * (1 - P) = 0 := by rw [mul_sub, mul_one, hP.eq, sub_self]
  have h₂ : (1 - Q) * Q = 0 := by rw [sub_mul, one_mul, hQ.eq, sub_self]
  rw [intertwiner, mul_add, add_mul, ← mul_assoc, ← mul_assoc, hP.eq, h₁, zero_mul, add_zero,
    mul_assoc P Q Q, hQ.eq, mul_assoc (1 - P), h₂, mul_zero, add_zero]

end Intertwiner

variable {Y V : Type} [TopologicalSpace Y] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {Q : C(Y, V →L[ℝ] V)} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {r : ℕ}

/-- The space of the pairs `(y, v)` with `Q_y v = v`. -/
def imageBundle (Q : C(Y, V →L[ℝ] V)) : Set (Y × V) := {z | Q z.1 z.2 = z.2}

/-- The pairs `(y, v)` with `v ≠ 0`. -/
def imageBundleCompl (Q : C(Y, V →L[ℝ] V)) : Set (imageBundle Q) := {z | z.1.2 ≠ 0}

/-- The projection to the base. -/
def imageBundleProj (Q : C(Y, V →L[ℝ] V)) : C(imageBundle Q, Y) := ⟨fun z ↦ z.1.1, by fun_prop⟩

/-- A frame `ι` of the fibre over `y`. -/
def imageBundleFrame (y : Y) (ι : F →L[ℝ] V) (h : ∀ v, Q y (ι v) = ι v) : C(F, imageBundle Q) :=
  ⟨fun v ↦ ⟨(y, ι v), h v⟩, by fun_prop⟩

theorem mapsTo_imageBundleFrame {y : Y} {ι : F →L[ℝ] V} (h : ∀ v, Q y (ι v) = ι v)
    (hι : Injective ι) : MapsTo (imageBundleFrame y ι h) {0}ᶜ (imageBundleCompl Q) :=
  fun _ hv h₀ ↦ hv (hι (h₀.trans (map_zero ι).symm))

variable (F) in
/-- **Classes that are nonzero on each fibre**. -/
def IsNonzeroOnFibres (Θ : PairH ℝ (imageBundle Q) (imageBundleCompl Q) r) : Prop :=
  ∀ (y : Y) (ι : F →L[ℝ] V) (h : ∀ v, Q y (ι v) = ι v) (hι : Injective ι),
    pairPull (imageBundleFrame y ι h) (mapsTo_imageBundleFrame h hι) r Θ ≠ 0

theorem span_eq_top_of_ne_zero [FiniteDimensional ℝ F] {u : PairH ℝ F {0}ᶜ (finrank ℝ F)}
    (hu : u ≠ 0) : Submodule.span ℝ {u} = ⊤ := by
  let Φ : PairH ℝ F {0}ᶜ (finrank ℝ F) ≃ₗ[ℝ] ℝ :=
    singularCohomologyComplSingletonFinrankEquivSelf (k := ℝ) (ModuleCat.of ℝ ℝ)
      (OpenPartialHomeomorph.refl F) (mem_univ 0)
  have h : Φ u ≠ 0 := fun h ↦ hu (Φ.injective (h.trans (map_zero Φ).symm))
  refine Submodule.eq_top_iff'.2 fun v ↦ Submodule.mem_span_singleton.2 ⟨Φ v / Φ u, Φ.injective ?_⟩
  rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ h]

variable [CompleteSpace V]

/-- **Local product charts** for the images of a family of idempotents. -/
theorem exists_isLocalProduct_imageBundle (hQ : ∀ y, IsIdempotentElem (Q y)) (y₀ : Y)
    (φ : F ≃L[ℝ] (Q y₀ : V →ₗ[ℝ] V).range) :
    ∃ (W : Set Y) (_ : IsOpen W) (_ : y₀ ∈ W) (a : C(W × F, imageBundle Q))
      (b : C(imageBundleProj Q ⁻¹' W, F)) (_ : IsLocalProduct (imageBundleProj Q)
        (imageBundleCompl Q) W a b), ∀ y : W, ∃ ι : F →L[ℝ] V, Injective ι ∧
          ∀ v, (a (y, v)).1 = ((y : Y), ι v) := by
  let A : Y → V →L[ℝ] V := fun y ↦ intertwiner (Q y₀) (Q y)
  have hA : Continuous A := by unfold A intertwiner; fun_prop
  let W : Set Y := {y | IsUnit (A y)}
  have hW : IsOpen W := Units.isOpen.preimage hA
  have h₀ : y₀ ∈ W := by
    change IsUnit (intertwiner (Q y₀) (Q y₀))
    rw [intertwiner_self (hQ y₀)]
    exact isUnit_one
  let B : Y → V →L[ℝ] V := fun y ↦ Ring.inverse (A y)
  have hB : ContinuousOn B W := fun y hy ↦ by
    obtain ⟨u, hu⟩ : IsUnit (A y) := hy
    have := NormedRing.inverse_continuousAt u
    rw [hu] at this
    exact (this.comp hA.continuousAt).continuousWithinAt
  have hB' : Continuous fun y : W ↦ B y := continuousOn_iff_continuous_domRestrict.1 hB
  have hAB (y : Y) (hy : y ∈ W) (v : V) : A y (B y v) = v :=
    congrArg (fun f : V →L[ℝ] V ↦ f v) (Ring.mul_inverse_cancel (A y) hy)
  have hBA (y : Y) (hy : y ∈ W) (v : V) : B y (A y v) = v :=
    congrArg (fun f : V →L[ℝ] V ↦ f v) (Ring.inverse_mul_cancel (A y) hy)
  have hQA (y : Y) (v : V) : Q y₀ (A y v) = A y (Q y v) :=
    congrArg (fun f : V →L[ℝ] V ↦ f v) (mul_intertwiner (hQ y₀) (hQ y))
  have hfix (v : F) : Q y₀ (φ v) = φ v := by
    obtain ⟨w, hw⟩ := (φ v).2
    rw [← hw]
    exact congrArg (fun f : V →L[ℝ] V ↦ f w) (hQ y₀).eq
  have hQB (y : Y) (hy : y ∈ W) (v : F) : Q y (B y (φ v)) = B y (φ v) := by
    rw [← hBA y hy (Q y (B y (φ v))), ← hQA, hAB y hy, hfix]
  have hmem (t : imageBundle Q) : A t.1.1 t.1.2 ∈ (Q y₀ : V →ₗ[ℝ] V).range :=
    ⟨A t.1.1 t.1.2, (hQA _ _).trans (congrArg _ t.2)⟩
  let a : C(W × F, imageBundle Q) := ⟨fun p ↦ ⟨(p.1, B p.1 (φ p.2)), hQB p.1 p.1.2 p.2⟩, by
    refine Continuous.subtype_mk (Continuous.prodMk (by fun_prop) ?_) _
    exact (hB'.comp continuous_fst).clm_apply (by fun_prop)⟩
  let b : C(imageBundleProj Q ⁻¹' W, F) := ⟨fun t ↦ φ.symm ⟨A t.1.1.1 t.1.1.2, hmem t.1⟩, by
    refine φ.symm.continuous.comp (Continuous.subtype_mk ?_ _)
    exact (hA.comp (by fun_prop)).clm_apply (by fun_prop)⟩
  let ψ : F →L[ℝ] V := (Q y₀ : V →ₗ[ℝ] V).range.subtypeL ∘L φ.toContinuousLinearMap
  refine ⟨W, hW, h₀, a, b, ⟨fun _ ↦ rfl, fun p h ↦ ?_, fun t ↦ ?_, fun p ↦ ?_⟩, fun y ↦
    ⟨B y ∘L ψ, fun v w h ↦ ?_, fun v ↦ rfl⟩⟩
  · exact (φ.symm_apply_eq).2 (Subtype.ext (hAB p.1 p.1.2 _))
  · refine Subtype.ext (Prod.ext rfl ?_)
    change B _ (φ (φ.symm ⟨_, hmem t.1⟩)) = _
    rw [φ.apply_symm_apply]
    exact hBA _ t.2 _
  · refine not_congr ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have h₁ := (hAB p.1 p.1.2 (φ p.2)).symm.trans ((congrArg (A p.1) h).trans (map_zero _))
      exact (map_eq_zero_iff φ φ.injective).1 (Subtype.ext h₁)
    · change B _ (φ p.2) = 0
      rw [h, map_zero, ZeroMemClass.coe_zero, map_zero]
  · have h₁ := (hAB y y.2 (φ v)).symm.trans ((congrArg (A y) h).trans (hAB y y.2 (φ w)))
    exact φ.injective (Subtype.ext h₁)

/-- **The Thom isomorphism for the images of a family of idempotents** of rank `r ≥ 2`. -/
theorem bijective_cupPull_imageBundle [FiniteDimensional ℝ V] (hQ : ∀ y, IsIdempotentElem (Q y))
    (hF : 2 ≤ finrank ℝ F) (hr : ∀ y, finrank ℝ (Q y : V →ₗ[ℝ] V).range = finrank ℝ F)
    {Θ : PairH ℝ (imageBundle Q) (imageBundleCompl Q) (finrank ℝ F)} (hΘ : IsNonzeroOnFibres F Θ)
    {p m : ℕ} (h : p + finrank ℝ F = m) :
    Bijective (cupPull (imageBundleCompl Q) (imageBundleProj Q) h Θ) := by
  have : FiniteDimensional ℝ F := Module.finite_of_finrank_pos (by omega)
  refine bijective_cupPull_of_isThomOver hF Θ (fun y₀ ↦ ?_) h
  obtain ⟨W, hW, h₀, a, b, hab, hι⟩ := exists_isLocalProduct_imageBundle hQ y₀
    (ContinuousLinearEquiv.ofFinrankEq (hr y₀).symm)
  refine ⟨W, hW, h₀, F, _, _, rfl, a, b, hab, fun y ↦ span_eq_top_of_ne_zero ?_⟩
  obtain ⟨ι, hinj, ha⟩ := hι y
  have hfix (v : F) : Q y (ι v) = ι v := by
    have := (a (y, v)).2
    rw [ha v] at this
    exact this
  have he : hab.fiberMap y = imageBundleFrame (y : Y) ι hfix :=
    ContinuousMap.ext fun v ↦ Subtype.ext (ha v)
  intro h₁
  refine hΘ y ι hfix hinj (Eq.trans ?_ h₁)
  exact LinearMap.congr_fun (pairPull_congr he.symm _ _ _) Θ

end TopComb.InvolutionSignature
