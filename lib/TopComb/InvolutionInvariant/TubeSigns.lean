module

public import TopComb.InvolutionInvariant.ChartValues
public import TopComb.InvolutionInvariant.TubeCoordinates

@[expose] public section

/-!
# The signs of the functional of a tube

Let `Ω` be a class of the tube `N` of `ν ⊕ ν` over `Z` that is locally of the form `Θ_u ⌣ Θ_w`.
In the normal coordinates `(j u, j w)` of the tube the functional `z ↦ ⟨π^*z ⌣ Ω, [N]⟩` has the
values of the products `ρ^*α ⌣ κ^*(Θ₀ × Θ₀)`
(`TopComb.InvolutionInvariant.exists_localValue_tube`). So it has the signs of the induced
orientation.
-/

noncomputable section

open Set Topology Filter Function TauCeti Module Manifold ContDiff
open CategoryTheory MonoidalCategory
open TopComb.FramedManifolds TopComb.BaseBordism
open TopComb.InvolutionSignature hiding relCup res pairPull_relCup

namespace TopComb.InvolutionInvariant

section Products

variable {X N M : Type} [TopologicalSpace X] [TopologicalSpace N] [TopologicalSpace M]

/-- The product of two pull-backs as a product with values in the cohomology of `(X, A ∪ B)`. -/
theorem relCup_eq_unionCup {f₁ : C(X, N)} {f₂ : C(X, M)} {A₁ : Set N} {A₂ : Set M}
    (h₁ : IsOpen A₁) (h₂ : IsOpen A₂) {A B : Set X} (hA : IsOpen A) (hB : IsOpen B)
    (hf₁ : MapsTo f₁ A A₁) (hf₂ : MapsTo f₂ B A₂) {p q n : ℕ} (h : p + q = n)
    (hZ : ∀ x ∈ A ∪ B, f₁ x ∈ A₁ ∨ f₂ x ∈ A₂) (a : PairH ℝ N A₁ p) (b : PairH ℝ M A₂ q) :
    relCup f₁ f₂ h₁ h₂ hZ h a b = unionCup hA hB h (pairPull f₁ hf₁ p a) (pairPull f₂ hf₂ q b) := by
  have hA' := h₁.preimage f₁.continuous
  have hB' := h₂.preimage f₂.continuous
  have h₃ := pairPull_unionCup hA hB hA' hB' h (ContinuousMap.id X) hf₁ hf₂
    (pairPull f₁ (mapsTo_preimage' f₁ A₁) p a) (pairPull f₂ (mapsTo_preimage' f₂ A₂) q b)
  refine Eq.trans ?_ (h₃.trans (congrArg₂ (fun x y ↦ unionCup hA hB h x y)
    (pairPull_pairPull _ _ _ _ p a) (pairPull_pairPull _ _ _ _ q b)))
  refine (TopCat.singularRelativeCupPullback_apply ℝ (λ_ (𝟙_ (ModuleCat.{0} ℝ))).inv
    (ρ_ (𝟙_ (ModuleCat.{0} ℝ))).hom (TopCat.ofHom f₁) (TopCat.ofHom f₂) h₁ h₂ hZ p q n h a
      b).trans ?_
  exact congrArg _ (singularRelativeCup_eq_excisiveCup ℝ _ _ _ _ _ _
    (isExcisiveFamily_union (k := ℝ) hA' hB') p q n h _ _)

/-- An automorphism with a positive determinant preserves the classes of `(F, F ∖ 0)`. -/
theorem pairPull_eq_self_of_det_pos {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {L : F →L[ℝ] F} (hL : 0 < L.det) (h : MapsTo L {0}ᶜ {0}ᶜ) {n : ℕ}
    (Λ : PairH ℝ F {0}ᶜ n) : pairPull (L : C(F, F)) h n Λ = Λ := by
  obtain ⟨γ, hγ, hγ₀, hγ₁, hγ₂⟩ := L.exists_contDiff_det_pos hL
  have hγc : Continuous γ := hγ.continuous
  let H : (ContinuousMap.id F).Homotopy (L : C(F, F)) :=
    { toFun := fun p ↦ γ p.1 p.2
      continuous_toFun := (hγc.comp (by fun_prop)).clm_apply (by fun_prop)
      map_zero_left := fun x ↦ by simp [hγ₀]
      map_one_left := fun x ↦ by simp [hγ₁] }
  have hH (s) (v : F) (hv : v ∈ ({0}ᶜ : Set F)) : H (s, v) ∈ ({0}ᶜ : Set F) := fun h₀ ↦
    hv (((γ s).toContinuousLinearEquivOfDetNeZero (hγ₂ s).ne').map_eq_zero_iff.1 h₀)
  refine (LinearMap.congr_fun (pairPull_eq_of_homotopy (fun _ hx ↦ hx) h H hH n) Λ).symm.trans ?_
  exact pairPull_id _ n Λ

end Products

section Bundles

variable {G V F : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup V]
  [NormedSpace ℝ V] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The map `(x, v) ↦ j(v)` on a bundle of images. -/
def fibreCoord (P : C(G, V →L[ℝ] V)) (j : V →L[ℝ] F) : C(imageBundle P, F) :=
  ⟨fun z ↦ j z.1.2, by fun_prop⟩

/-- **A bundle over a vector space**: a class of the bundle of the images of `P` is the pull-back of
its restriction to the fibre over `0`, if `‖P x - P 0‖ < 1/2` for all `x`. -/
theorem pairPull_fibreCoord (P : C(G, V →L[ℝ] V)) (hP : ∀ x v, P x (P x v) = P x v)
    (hP₀ : ∀ x, ‖P x - P 0‖ < 1 / 2) {j : V →L[ℝ] F} {κ : F →L[ℝ] V} (hκj : ∀ v, κ (j v) = P 0 v)
    (hκ : Injective κ) (hPκ : ∀ x, P 0 (κ x) = κ x) {r : ℕ}
    (hj : MapsTo (fibreCoord P j) (imageBundleCompl P) {0}ᶜ)
    (Θ : PairH ℝ (imageBundle P) (imageBundleCompl P) r) :
    pairPull (fibreCoord P j) hj r
      (pairPull (imageBundleFrame 0 κ hPκ) (mapsTo_imageBundleFrame hPκ hκ) r Θ) = Θ := by
  let H : (ContinuousMap.id (imageBundle P)).Homotopy
      ((imageBundleFrame 0 κ hPκ).comp (fibreCoord P j)) :=
    { toFun := fun p ↦ ⟨((1 - (p.1 : ℝ)) • p.2.1.1, P ((1 - (p.1 : ℝ)) • p.2.1.1) p.2.1.2), hP _ _⟩
      continuous_toFun := by fun_prop
      map_zero_left := fun z ↦ Subtype.ext (by
        refine Prod.ext ?_ ?_
        · simp
        · change P ((1 - (0 : ℝ)) • z.1.1) z.1.2 = z.1.2
          rw [sub_zero, one_smul]
          exact z.2)
      map_one_left := fun z ↦ Subtype.ext (by
        refine Prod.ext ?_ ?_
        · change (1 - (1 : ℝ)) • z.1.1 = 0
          rw [sub_self, zero_smul]
        · change P ((1 - (1 : ℝ)) • z.1.1) z.1.2 = κ (j z.1.2)
          rw [sub_self, zero_smul, hκj]) }
  have hH (s) (z : imageBundle P) (hz : z ∈ imageBundleCompl P) :
      H (s, z) ∈ imageBundleCompl P := by
    intro h₁
    replace h₁ : P ((1 - (s : ℝ)) • z.1.1) z.1.2 = 0 := h₁
    have h₂ : (P z.1.1 - P ((1 - (s : ℝ)) • z.1.1)) z.1.2 = z.1.2 := by
      rw [sub_apply, h₁, sub_zero]
      exact z.2
    have h₃ : ‖P z.1.1 - P ((1 - (s : ℝ)) • z.1.1)‖ < 1 := by
      rw [← sub_sub_sub_cancel_right _ _ (P 0)]
      exact (norm_sub_le _ _).trans_lt (by linarith [hP₀ z.1.1, hP₀ ((1 - (s : ℝ)) • z.1.1)])
    have h₄ := (P z.1.1 - P ((1 - (s : ℝ)) • z.1.1)).le_opNorm z.1.2
    rw [h₂] at h₄
    exact hz (norm_eq_zero.1 (le_antisymm (by nlinarith [norm_nonneg z.1.2]) (norm_nonneg _)))
  rw [pairPull_pairPull]
  exact (LinearMap.congr_fun (pairPull_eq_of_homotopy (fun _ hx ↦ hx) _ H hH r) Θ).symm.trans
    (pairPull_id _ r Θ)

/-- The map `(x, u, w) ↦ (j u, j w)` on a tube. -/
def tubeCoords (P : C(G, V →L[ℝ] V)) (ρ : ℝ) (j : V →L[ℝ] F) : C(doubleTube P ρ, F × F) :=
  ⟨fun z ↦ (j z.1.2.1, j z.1.2.2), by fun_prop⟩

/-- **The class** `Θ_u ⌣ Θ_w` of a tube over a vector space is the pull-back of `Θ₀ × Θ₀`. -/
theorem tubeClass_eq (P : C(G, V →L[ℝ] V)) (hP : ∀ x v, P x (P x v) = P x v)
    (hP₀ : ∀ x, ‖P x - P 0‖ < 1 / 2) {q : ℕ} {j : V →L[ℝ] EuclideanSpace ℝ (Fin q)}
    {κ : EuclideanSpace ℝ (Fin q) →L[ℝ] V} (hκj : ∀ v, κ (j v) = P 0 v) (hκ : Injective κ)
    (hPκ : ∀ x, P 0 (κ x) = κ x) (hj : MapsTo (fibreCoord P j) (imageBundleCompl P) {0}ᶜ) (ρ : ℝ)
    (hm : MapsTo (tubeCoords P ρ j) (tubeCompl P ρ) {0}ᶜ)
    (Θ : PairH ℝ (imageBundle P) (imageBundleCompl P) q) :
    tubeClass ρ Θ = pairPull (tubeCoords P ρ j) hm (q + q) (squareClass
      (pairPull (imageBundleFrame 0 κ hPκ) (mapsTo_imageBundleFrame hPκ hκ) q Θ)) := by
  have hA := (isOpen_imageBundleCompl (Q := P)).preimage (tubeFst P ρ).continuous
  have hB := (isOpen_imageBundleCompl (Q := P)).preimage (tubeSnd P ρ).continuous
  have h₁ : MapsTo ((fibreCoord P j).comp (tubeFst P ρ)) (tubeFst P ρ ⁻¹' imageBundleCompl P)
    {0}ᶜ := fun z hz ↦ hj hz
  have h₂ : MapsTo ((fibreCoord P j).comp (tubeSnd P ρ)) (tubeSnd P ρ ⁻¹' imageBundleCompl P)
    {0}ᶜ := fun z hz ↦ hj hz
  let Θ₀ := pairPull (imageBundleFrame 0 κ hPκ) (mapsTo_imageBundleFrame hPκ hκ) q Θ
  have hΘ := pairPull_fibreCoord P hP hP₀ hκj hκ hPκ hj Θ
  refine Eq.symm ((pairPull_relCup (f₁ := (ContinuousMap.fst : C(_ × _, _)))
    (f₂ := ContinuousMap.snd) isOpen_compl_singleton isOpen_compl_singleton
    (forall_mem_compl_zero 0) rfl Θ₀ (tubeCoords P ρ j) hm Θ₀).trans ?_)
  refine (relCup_eq_unionCup isOpen_compl_singleton isOpen_compl_singleton hA hB h₁ h₂ rfl _ Θ₀
    Θ₀).trans ?_
  unfold tubeClass
  rw [← pairPull_pairPull (tubeFst P ρ) (mapsTo_preimage' _ _) (fibreCoord P j) hj,
    ← pairPull_pairPull (tubeSnd P ρ) (mapsTo_preimage' _ _) (fibreCoord P j) hj, hΘ]

end Bundles

section Values

variable {E X V G₁ : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] [T2Space X] [ChartedSpace E X] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup G₁] [NormedSpace ℝ G₁] {n d t : ℕ} {Y : Set X} {Z : Set V} [CompactSpace Z]
  {P : C(Z, V →L[ℝ] V)} {ρ : ℝ} [ChartedSpace E (doubleTube P ρ)] {ι : C(doubleTube P ρ, X)}

/-- **The functional of a tube at the classes of a point**: for `α ∈ Hᵈ(Y, Y ∖ y; ℝ)` there is a
class `β` of `(X, X ∖ y)` that is `π^*α ⌣ Ω` on the tube, and `⟨π^*α ⌣ Ω, [N]⟩` is the value of the
orientation at `y` on `β`. -/
theorem exists_pointFunctional_eq (e₀ : Z ≃ₜ Y) (hι : IsOpenEmbedding ι) (hρ : 0 < ρ) (y : Y)
    (hz₀ : (e₀.symm y, 0, 0) ∈ doubleTube P ρ) (hy : ι ⟨_, hz₀⟩ = y)
    (o : HomologicalOrientation X E (n + 1)) (hn : finrank ℝ E = n + 1)
    (Ω : PairH ℝ (doubleTube P ρ) (tubeCompl P ρ) t) (h : d + t = n + 1)
    (α : PairH ℝ Y {y}ᶜ d) : ∃ (β : PairH ℝ X {y.1}ᶜ (n + 1)) (hι' : MapsTo ι {⟨_, hz₀⟩}ᶜ {y.1}ᶜ)
      (hZ : ∀ z ∈ ({⟨_, hz₀⟩}ᶜ : Set (doubleTube P ρ)),
        ((e₀ : C(Z, Y)).comp (tubeProj P ρ)) z ∈ ({y}ᶜ : Set Y) ∨
          ContinuousMap.id _ z ∈ tubeCompl P ρ),
      pairPull ι hι' (n + 1) β = relCup ((e₀ : C(Z, Y)).comp (tubeProj P ρ)) (ContinuousMap.id _)
        isOpen_compl_singleton isOpen_tubeCompl hZ h α Ω ∧
      orientedFunctional (o.comap hι) hn hρ Ω h (absPull (e₀ : C(Z, Y)) d (toAbs _ d α)) =
        pointFunctional o hn y β := by
  let pt : doubleTube P ρ := ⟨_, hz₀⟩
  have hι' : MapsTo ι {pt}ᶜ {y.1}ᶜ := fun z hz h ↦ hz (hι.injective (h.trans hy.symm))
  have hZ : ∀ z ∈ ({pt}ᶜ : Set (doubleTube P ρ)),
      ((e₀ : C(Z, Y)).comp (tubeProj P ρ)) z ∈ ({y}ᶜ : Set Y) ∨
        ContinuousMap.id _ z ∈ tubeCompl P ρ := by
    intro z hz
    by_contra! h₁
    have h₂ : e₀ z.1.1 = y := not_not.1 h₁.1
    have h₃ : z.1.2.1 = 0 := not_not.1 fun h ↦ h₁.2 (.inl h)
    have h₄ : z.1.2.2 = 0 := not_not.1 fun h ↦ h₁.2 (.inr h)
    exact hz (Subtype.ext (Prod.ext (e₀.eq_symm_apply.2 h₂) (Prod.ext h₃ h₄)))
  let γ := relCup ((e₀ : C(Z, Y)).comp (tubeProj P ρ)) (ContinuousMap.id _)
    isOpen_compl_singleton isOpen_tubeCompl hZ h α Ω
  have hyι : ({y.1} : Set X) ⊆ range ι := by
    rintro _ rfl
    exact ⟨_, hy⟩
  obtain ⟨β, hβ⟩ := (bijective_pairPull_of_isOpenEmbedding (k := ℝ) hι isClosed_singleton hyι hι'
    (fun z hz h₁ ↦ hz ((congrArg ι h₁).trans hy)) (n + 1)).2 γ
  refine ⟨β, hι', hZ, hβ, ?_⟩
  have hF : IsCompact ({pt}ᶜ : Set (doubleTube P ρ))ᶜ := by
    rw [compl_compl]; exact isCompact_singleton
  have hF' : IsCompact ({y.1}ᶜ : Set X)ᶜ := by rw [compl_compl]; exact isCompact_singleton
  have hsub : tubeCompl P ρ ⊆ {pt}ᶜ := by
    rintro z hz rfl
    exact hz.elim (fun h ↦ h rfl) fun h ↦ h rfl
  have h₁ : cupPull (tubeCompl P ρ) (tubeProj P ρ) h Ω (absPull (e₀ : C(Z, Y)) d (toAbs _ d α)) =
      InvolutionSignature.res hsub (n + 1) γ := by
    refine (cupPull_comp _ _ h Ω _).symm.trans ((relCup_eq_cupPull isOpen_compl_singleton h α
      isOpen_tubeCompl Ω).symm.trans ?_)
    exact (pairPull_relCup isOpen_compl_singleton isOpen_tubeCompl hZ h α (ContinuousMap.id _)
      hsub Ω).symm
  have hF₁ : IsCompact (ι ⁻¹' {y.1}ᶜ)ᶜ := by
    refine hF.of_isClosed_subset ((isOpen_compl_singleton.preimage ι.continuous).isClosed_compl) ?_
    rw [compl_subset_compl]
    exact fun z hz ↦ hι' hz
  refine (congrArg (endFunctional (o.comap hι) hn (isCompact_compl_tubeCompl hρ)) h₁).trans ?_
  rw [endFunctional_res_of_subset (o.comap hι) hn _ hF hsub, ← hβ]
  have hs : ({pt}ᶜ : Set (doubleTube P ρ)) ⊆ ι ⁻¹' {y.1}ᶜ := fun z hz ↦ hι' hz
  have h₂ := endFunctional_res_of_subset (o.comap hι) hn hF hF₁ hs
    (pairPull ι (mapsTo_preimage' ι {y.1}ᶜ) (n + 1) β)
  rw [res_pairPull] at h₂
  exact h₂.trans (endFunctional_comap o hn hι hF' (by rw [compl_compl]; exact hyι) hF₁ β)

end Values

section Charts

variable {V G₁ : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup G₁]
  [NormedSpace ℝ G₁] {Z : Set V} [ChartedSpace G₁ Z] {P : C(Z, V →L[ℝ] V)} {ρ : ℝ} {q : ℕ}

/-- The pull-back to the tube over `g₂` in two steps. -/
theorem pairPull_tubeMap_comp {A B C : Type} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] {P : C(C, V →L[ℝ] V)} (g₁ : C(B, C)) (g₂ : C(A, B)) (k : ℕ)
    (Ω : PairH ℝ (doubleTube P ρ) (tubeCompl P ρ) k) :
    pairPull (tubeMap P ρ (g₁.comp g₂)) (mapsTo_tubeMap _) k Ω =
      pairPull (tubeMap (P.comp g₁) ρ g₂) (mapsTo_tubeMap g₂) k
        (pairPull (tubeMap P ρ g₁) (mapsTo_tubeMap g₁) k Ω) :=
  (pairPull_pairPull (tubeMap (P.comp g₁) ρ g₂) (mapsTo_tubeMap g₂) (tubeMap P ρ g₁)
    (mapsTo_tubeMap g₁) k Ω).symm

omit [ChartedSpace G₁ Z] in
/-- The class of a tube over a coordinate ball `i`. -/
theorem pairPull_tubeMap_eq (hP : ∀ z v, P z (P z v) = P z v)
    {j : V →L[ℝ] EuclideanSpace ℝ (Fin q)} {κ : EuclideanSpace ℝ (Fin q) →L[ℝ] V} {U₁ : Set Z}
    (i₁ : C(G₁, U₁)) (hκj : ∀ v, κ (j v) = P (i₁ 0) v) (hκ : Injective κ)
    (hPκ : ∀ x, (P.comp (inclMap U₁)) (i₁ 0) (κ x) = κ x)
    (hn : ∀ x, ‖P (i₁ x) - P (i₁ 0)‖ < 1 / 2)
    (hj₀ : ∀ x v, P (i₁ x) v = v → j v = 0 → v = 0)
    (Ω : PairH ℝ (doubleTube P ρ) (tubeCompl P ρ) (q + q))
    {Θ : PairH ℝ (imageBundle (P.comp (inclMap U₁))) (imageBundleCompl (P.comp (inclMap U₁))) q}
    (hΩ : pairPull (tubeMap P ρ (inclMap U₁)) (mapsTo_tubeMap _) _ Ω = tubeClass ρ Θ)
    (hm : MapsTo (tubeCoords (P.comp ((inclMap U₁).comp i₁)) ρ j)
      (tubeCompl (P.comp ((inclMap U₁).comp i₁)) ρ) {0}ᶜ) :
    pairPull (tubeMap P ρ ((inclMap U₁).comp i₁)) (mapsTo_tubeMap _) (q + q) Ω =
      pairPull (tubeCoords (P.comp ((inclMap U₁).comp i₁)) ρ j) hm (q + q) (squareClass
        (pairPull (imageBundleFrame (Q := P.comp (inclMap U₁)) (i₁ 0) κ hPκ)
          (mapsTo_imageBundleFrame hPκ hκ) q Θ)) := by
  let Q : C(G₁, V →L[ℝ] V) := (P.comp (inclMap U₁)).comp i₁
  let Θ' : PairH ℝ (imageBundle Q) (imageBundleCompl Q) q :=
    pairPull (InvolutionSignature.bundleMap (P.comp (inclMap U₁)) i₁)
      (InvolutionSignature.mapsTo_bundleMap i₁) q Θ
  have hj : MapsTo (fibreCoord Q j) (imageBundleCompl Q) {0}ᶜ := fun z hz h₁ ↦
    hz (hj₀ _ _ z.2 h₁)
  have h₂ : pairPull (tubeMap P ρ ((inclMap U₁).comp i₁)) (mapsTo_tubeMap _) (q + q) Ω =
      tubeClass (Q := Q) ρ Θ' := by
    refine (pairPull_tubeMap_comp (inclMap U₁) i₁ _ Ω).trans ?_
    rw [hΩ]
    exact pairPull_tubeClass i₁ Θ
  have h₁ := tubeClass_eq Q (fun x v ↦ hP _ v) hn hκj hκ hPκ hj ρ hm Θ'
  refine h₂.trans (h₁.trans ?_)
  refine congrArg (fun c ↦ pairPull (tubeCoords Q ρ j) hm (q + q) (squareClass c)) ?_
  exact pairPull_pairPull _ _ _ _ _ Θ

variable (G₁) in
include G₁ in
/-- **The class of a tube in a chart**: near a point `z₀`, a class of the form `Θ_u ⌣ Θ_w` is the
pull-back of `Θ₀ × Θ₀` by `(z, u, w) ↦ (j u, j w)`, for a class `Θ₀ ≠ 0` of `(ℝ^q, ℝ^q ∖ 0)`. -/
theorem exists_pairPull_tubeMap_eq (hP : ∀ z v, P z (P z v) = P z v) {z₀ : Z} {U : Set Z}
    {j : V →L[ℝ] EuclideanSpace ℝ (Fin q)} {κ : EuclideanSpace ℝ (Fin q) →L[ℝ] V}
    (hκj : ∀ v, κ (j v) = P z₀ v) (hκ : Injective κ) (hPκ : ∀ x, P z₀ (κ x) = κ x)
    (hU : IsOpen U) (hyU : z₀ ∈ U)
    (hUj : ∀ z ∈ U, ‖P z - P z₀‖ < 1 / 2 ∧ ∀ v, P z v = v → j v = 0 → v = 0)
    (Ω : PairH ℝ (doubleTube P ρ) (tubeCompl P ρ) (q + q)) {U₁ : Set Z} (hU₁ : IsOpen U₁)
    (hyU₁ : z₀ ∈ U₁)
    {Θ : PairH ℝ (imageBundle (P.comp (inclMap U₁))) (imageBundleCompl (P.comp (inclMap U₁))) q}
    (hΘ : IsNonzeroOnFibres (EuclideanSpace ℝ (Fin q)) Θ)
    (hΩ : pairPull (tubeMap P ρ (inclMap U₁)) (mapsTo_tubeMap _) _ Ω = tubeClass ρ Θ) :
    ∃ (i : C(G₁, Z)) (Θ₀ : PairH ℝ (EuclideanSpace ℝ (Fin q)) {0}ᶜ q)
      (hm : MapsTo (tubeCoords (P.comp i) ρ j) (tubeCompl (P.comp i) ρ) {0}ᶜ),
      IsOpenEmbedding i ∧ i 0 = z₀ ∧ (∀ x, i x ∈ U) ∧ Θ₀ ≠ 0 ∧
      pairPull (tubeMap P ρ i) (mapsTo_tubeMap i) (q + q) Ω =
        pairPull (tubeCoords (P.comp i) ρ j) hm (q + q) (squareClass Θ₀) := by
  let O : TopologicalSpace.Opens Z := ⟨U ∩ U₁, hU.inter hU₁⟩
  obtain ⟨i', hi', hi₀⟩ := exists_isOpenEmbedding_model (G := G₁) (⟨z₀, hyU, hyU₁⟩ : O)
  let i₁ : C(G₁, U₁) := ⟨fun x ↦ ⟨i' x, (i' x).2.2⟩, by fun_prop⟩
  have hi : IsOpenEmbedding ((inclMap U₁).comp i₁) :=
    O.isOpen.isOpenEmbedding_subtypeVal.comp hi'
  have hi₀' : (i₁ 0 : Z) = z₀ := congrArg Subtype.val hi₀
  have hiU (x) : (i₁ x : Z) ∈ U := (i' x).2.1
  have hj₀ (x v) (h₁ : P (i₁ x) v = v) (h₂ : j v = 0) : v = 0 := (hUj _ (hiU x)).2 v h₁ h₂
  have hm : MapsTo (tubeCoords (P.comp ((inclMap U₁).comp i₁)) ρ j)
      (tubeCompl (P.comp ((inclMap U₁).comp i₁)) ρ) {0}ᶜ := fun z hz h₁ ↦
    hz.elim (fun h₂ ↦ h₂ (hj₀ _ _ z.2.1 (congrArg Prod.fst h₁)))
      fun h₂ ↦ h₂ (hj₀ _ _ z.2.2.1 (congrArg Prod.snd h₁))
  subst hi₀'
  exact ⟨(inclMap U₁).comp i₁, _, hm, hi, rfl, hiU, hΘ (i₁ 0) κ hPκ hκ,
    pairPull_tubeMap_eq hP i₁ hκj hκ hPκ (fun x ↦ (hUj _ (hiU x)).1) hj₀ Ω hΩ hm⟩

end Charts

section Germs

variable {E X V G₁ : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] [T2Space X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup G₁] [NormedSpace ℝ G₁] {n d : ℕ}
  {Y : Set X} {Z : Set V} [CompactSpace Z] [ChartedSpace G₁ Z] {P : C(Z, V →L[ℝ] V)} {ρ : ℝ}
  [ChartedSpace E (doubleTube P ρ)] {ι : C(doubleTube P ρ, X)} {S : X → X}
  {η : ∀ x : X, TangentSpace 𝓘(ℝ, E) x} {q : ℕ} {y : Y}

omit [FiniteDimensional ℝ E] [T2Space X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  [ChartedSpace G₁ Z] [CompactSpace Z] [ChartedSpace E (doubleTube P ρ)] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedSpace ℝ G₁] in
/-- The product `π^*α ⌣ Ω` on the tube over a chart. -/
theorem pairPull_tubeMap_relCup {i : C(G₁, Z)} {f : C(Z, Y)} {Ω : PairH ℝ (doubleTube P ρ)
      (tubeCompl P ρ) (q + q)} {j : V →L[ℝ] EuclideanSpace ℝ (Fin q)}
    {Λ : PairH ℝ (EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin q)) {0}ᶜ (q + q)}
    (hm : MapsTo (tubeCoords (P.comp i) ρ j) (tubeCompl (P.comp i) ρ) {0}ᶜ)
    (hΩ : pairPull (tubeMap P ρ i) (mapsTo_tubeMap i) (q + q) Ω =
      pairPull (tubeCoords (P.comp i) ρ j) hm (q + q) Λ) {A : Set (doubleTube P ρ)}
    {A' : Set (doubleTube (P.comp i) ρ)} (hA : MapsTo (tubeMap P ρ i) A' A) [T1Space Y]
    (hZ : ∀ z ∈ A, (f.comp (tubeProj P ρ)) z ∈ ({y}ᶜ : Set Y) ∨
      ContinuousMap.id _ z ∈ tubeCompl P ρ)
    (hZ' : ∀ z ∈ A', f (i z.1.1) ∈ ({y}ᶜ : Set Y) ∨ z ∈ tubeCompl (P.comp i) ρ)
    (h : d + (q + q) = n) (α : PairH ℝ Y {y}ᶜ d) :
    pairPull (tubeMap P ρ i) hA n (relCup (f.comp (tubeProj P ρ)) (ContinuousMap.id _)
        isOpen_compl_singleton isOpen_tubeCompl hZ h α Ω) =
      relCup ((f.comp (tubeProj P ρ)).comp (tubeMap P ρ i)) (tubeCoords (P.comp i) ρ j)
        isOpen_compl_singleton isOpen_compl_singleton
        (fun z hz ↦ (hZ' z hz).imp_right fun h ↦ hm h) h α Λ := by
  refine (pairPull_relCup isOpen_compl_singleton isOpen_tubeCompl hZ h α _ hA Ω).trans ?_
  refine (relCup_pairPull isOpen_compl_singleton isOpen_tubeCompl h α
    (f₂ := ContinuousMap.id _) isOpen_tubeCompl (tubeMap P ρ i) (mapsTo_tubeMap i) hZ' Ω).symm.trans
    ?_
  rw [hΩ]
  exact relCup_pairPull isOpen_compl_singleton isOpen_compl_singleton h α
    (f₂ := ContinuousMap.id _) isOpen_tubeCompl _ hm hZ' Λ

/-- An open embedding is injective on the cohomology of the pairs `(N, N ∖ p)`. -/
theorem injective_pairPull_of_point {N M : Type} [TopologicalSpace N] [TopologicalSpace M]
    [T1Space M] {b : C(N, M)} (hb : IsOpenEmbedding b) {A : Set M} {m : M} (hA : A = {m}ᶜ) {p : N}
    (hp : b p = m) (h : MapsTo b {p}ᶜ A) (n : ℕ) : Injective (pairPull (k := ℝ) b h n) := by
  subst hA hp
  exact (bijective_pairPull_of_isOpenEmbedding hb isClosed_singleton
    (singleton_subset_iff.2 ⟨p, rfl⟩) h (fun z hz h₁ ↦ hz (congrArg b h₁)) n).1

omit [FiniteDimensional ℝ E] in
/-- The pull-back of the germ of normal coordinates by a map `b` that is `(F, L ∘ c)` in the
coordinates, for an automorphism `L` with a positive determinant. -/
theorem pairPull_germ (D : NormalCoordinates 𝓘(ℝ, E) S η q y)
    {L : EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin q) →L[ℝ]
      EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin q)} (hL : 0 < L.det)
    {N : Type} [TopologicalSpace N] {A : Set N} (b : C(N, D.dom))
    (hb : MapsTo b A (trace D.dom {y.1}ᶜ)) {F : C(N, Y)}
    {c : C(N, EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin q))} (hF : D.retr.comp b = F)
    (hc : D.coordMap.comp b = (L : C(_, _)).comp c)
    (hZ : ∀ z ∈ A, F z ∈ ({y}ᶜ : Set Y) ∨ c z ∈ ({0}ᶜ : Set _)) {t : ℕ} (h : d + t = n)
    (α : PairH ℝ Y {y}ᶜ d)
    (Λ : PairH ℝ (EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin q)) {0}ᶜ t) :
    pairPull b hb n (D.germ h α Λ) =
      relCup F c isOpen_compl_singleton isOpen_compl_singleton hZ h α Λ := by
  have hLi : MapsTo L {0}ᶜ {0}ᶜ := fun v hv h₁ ↦
    hv ((L.toContinuousLinearEquivOfDetNeZero hL.ne').map_eq_zero_iff.1 h₁)
  refine (pairPull_relCup isOpen_compl_singleton isOpen_compl_singleton
    (mem_or_of_retraction D.retr_apply D.mem_of_coordMap) h α b hb Λ).trans ?_
  refine (relCup_congr isOpen_compl_singleton isOpen_compl_singleton hF hc _
    (fun z hz ↦ (hZ z hz).imp_right fun h ↦ hLi h) h α Λ).trans ?_
  refine (relCup_pairPull isOpen_compl_singleton isOpen_compl_singleton h α
    isOpen_compl_singleton (L : C(_, _)) hLi hZ Λ).symm.trans ?_
  rw [pairPull_eq_self_of_det_pos hL]

omit [FiniteDimensional ℝ E] [CompactSpace Z] [NormedSpace ℝ G₁] [ChartedSpace G₁ Z]
  [ChartedSpace E (doubleTube P ρ)] in
/-- **The product on the tube and the germ of normal coordinates.** Let the coordinates `D` be, on
the tube over a neighbourhood of `y`, the projection of the tube and the map `(j u, j w)` followed
by an automorphism `L` with a positive determinant. A class `β` that is `π^*α ⌣ Ω` on the tube has
the germ `ρ^*α ⌣ κ^*Λ` at `y`, if `Ω` is the pull-back of `Λ` by `(j u, j w)` near `y`. -/
theorem toOpen_eq_germ (e₀ : Z ≃ₜ Y) (hι : IsOpenEmbedding ι) (hρ : 0 < ρ)
    (hz₀ : (e₀.symm y, 0, 0) ∈ doubleTube P ρ) (hy : ι ⟨_, hz₀⟩ = y)
    (D : NormalCoordinates 𝓘(ℝ, E) S η q y) {U : Set Z}
    {L : EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin q) →L[ℝ]
      EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin q)}
    {j : V →L[ℝ] EuclideanSpace ℝ (Fin q)} (hL : 0 < L.det)
    (hdom : D.dom = ι '' {z | z.1.1 ∈ U}) (hD : ∀ z (h : ι z ∈ D.dom), D.retr ⟨ι z, h⟩ = e₀ z.1.1)
    (hDc : ∀ z, D.coord (ι z) = L (j z.1.2.1, j z.1.2.2)) {i : C(G₁, Z)} (hi : IsOpenEmbedding i)
    (hi₀ : i 0 = e₀.symm y) (hiU : ∀ x, i x ∈ U) {Ω : PairH ℝ (doubleTube P ρ)
      (tubeCompl P ρ) (q + q)}
    {Λ : PairH ℝ (EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin q)) {0}ᶜ (q + q)}
    (hm : MapsTo (tubeCoords (P.comp i) ρ j) (tubeCompl (P.comp i) ρ) {0}ᶜ)
    (hΩ : pairPull (tubeMap P ρ i) (mapsTo_tubeMap i) (q + q) Ω =
      pairPull (tubeCoords (P.comp i) ρ j) hm (q + q) Λ) (h : d + (q + q) = n)
    (α : PairH ℝ Y {y}ᶜ d) {β : PairH ℝ X {y.1}ᶜ n} (hι' : MapsTo ι {⟨_, hz₀⟩}ᶜ {y.1}ᶜ)
    (hZ : ∀ z ∈ ({⟨_, hz₀⟩}ᶜ : Set (doubleTube P ρ)),
      ((e₀ : C(Z, Y)).comp (tubeProj P ρ)) z ∈ ({y}ᶜ : Set Y) ∨
        ContinuousMap.id _ z ∈ tubeCompl P ρ)
    (hβ : pairPull ι hι' n β = relCup ((e₀ : C(Z, Y)).comp (tubeProj P ρ)) (ContinuousMap.id _)
      isOpen_compl_singleton isOpen_tubeCompl hZ h α Ω) :
    toOpen D.dom {y.1}ᶜ n β = D.germ h α Λ := by
  have hb (z : doubleTube (P.comp i) ρ) : ι (tubeMap P ρ i z) ∈ D.dom := by
    rw [hdom]
    exact ⟨_, hiU z.1.1, rfl⟩
  let b : C(doubleTube (P.comp i) ρ, D.dom) := ⟨fun z ↦ ⟨ι (tubeMap P ρ i z), hb z⟩, by fun_prop⟩
  let pt : doubleTube (P.comp i) ρ :=
    ⟨(0, 0, 0), map_zero _, map_zero _, by simpa using pow_pos hρ 2⟩
  have hpt : tubeMap P ρ i pt = ⟨_, hz₀⟩ := Subtype.ext (Prod.ext hi₀ rfl)
  have ht := isOpenEmbedding_tubeMap (Q := P) (ρ := ρ) hi
  have hbo : IsOpenEmbedding b := .of_comp b
    D.isOpen_dom.isOpenEmbedding_subtypeVal (hι.comp ht)
  have hbp : b pt = ⟨y.1, D.mem_dom⟩ := Subtype.ext ((congrArg ι hpt).trans hy)
  have hb' : MapsTo b {pt}ᶜ (trace D.dom {y.1}ᶜ) := fun z hz h₁ ↦
    hz (hbo.injective ((Subtype.ext h₁ : b z = ⟨y.1, D.mem_dom⟩).trans hbp.symm))
  have htp : MapsTo (tubeMap P ρ i) {pt}ᶜ {⟨_, hz₀⟩}ᶜ := fun z hz h₁ ↦
    hz (ht.injective (Eq.trans h₁ hpt.symm))
  have hinj : Injective (pairPull (k := ℝ) b hb' n) :=
    injective_pairPull_of_point hbo (by
      ext z
      exact not_congr (Subtype.ext_iff (a2 := ⟨y.1, D.mem_dom⟩)).symm) hbp hb' n
  have hZ' (z : doubleTube (P.comp i) ρ) (hz : z ∈ ({pt}ᶜ : Set _)) :
      e₀ (i z.1.1) ∈ ({y}ᶜ : Set Y) ∨ z ∈ tubeCompl (P.comp i) ρ := hZ _ (htp hz)
  refine hinj ?_
  -- the pull-back of the product on the tube
  have h₁ : pairPull b hb' n (toOpen D.dom {y.1}ᶜ n β) =
      pairPull (tubeMap P ρ i) htp n (pairPull ι hι' n β) :=
    (pairPull_pairPull b hb' (inclMap D.dom) (mapsTo_inclMap _ _) n β).trans
      (pairPull_pairPull (tubeMap P ρ i) htp ι hι' n β).symm
  rw [hβ, pairPull_tubeMap_relCup hm hΩ htp hZ hZ' h α] at h₁
  refine h₁.trans (Eq.symm ?_)
  exact pairPull_germ D hL b hb' (F := ((e₀ : C(Z, Y)).comp (tubeProj P ρ)).comp (tubeMap P ρ i))
    (c := tubeCoords (P.comp i) ρ j) (ContinuousMap.ext fun z ↦ hD _ (hb z))
    (ContinuousMap.ext fun z ↦ hDc _) (fun z hz ↦ (hZ' z hz).imp_right fun h ↦ hm h) h α Λ

variable (G₁) in
include G₁ in
/-- **The functional of a tube in normal coordinates**: if `Ω` is of the form `Θ_u ⌣ Θ_w` over a
neighbourhood of `y`, then `⟨π^*α ⌣ Ω, [N]⟩` is the value of `ρ^*α ⌣ κ^*(Θ₀ × Θ₀)` at `y`, for a
class `Θ₀ ≠ 0` of `(ℝ^q, ℝ^q ∖ 0)`. -/
theorem exists_localValue_tube (e₀ : Z ≃ₜ Y) (hι : IsOpenEmbedding ι) (hρ : 0 < ρ)
    (hz₀ : (e₀.symm y, 0, 0) ∈ doubleTube P ρ) (hy : ι ⟨_, hz₀⟩ = y)
    (hP : ∀ z v, P z (P z v) = P z v) (D : NormalCoordinates 𝓘(ℝ, E) S η q y) {U : Set Z}
    {L : EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin q) →L[ℝ]
      EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin q)}
    {j : V →L[ℝ] EuclideanSpace ℝ (Fin q)} {κ : EuclideanSpace ℝ (Fin q) →L[ℝ] V}
    (hκj : ∀ v, κ (j v) = P (e₀.symm y) v) (hκ : Injective κ)
    (hPκ : ∀ x, P (e₀.symm y) (κ x) = κ x) (hL : 0 < L.det) (hU : IsOpen U) (hyU : e₀.symm y ∈ U)
    (hUj : ∀ z ∈ U, ‖P z - P (e₀.symm y)‖ < 1 / 2 ∧ ∀ v, P z v = v → j v = 0 → v = 0)
    (hdom : D.dom = ι '' {z | z.1.1 ∈ U}) (hD : ∀ z (h : ι z ∈ D.dom), D.retr ⟨ι z, h⟩ = e₀ z.1.1)
    (hDc : ∀ z, D.coord (ι z) = L (j z.1.2.1, j z.1.2.2))
    (o : HomologicalOrientation X E (n + 1)) (hn : finrank ℝ E = n + 1)
    (Ω : PairH ℝ (doubleTube P ρ) (tubeCompl P ρ) (q + q)) (h : d + (q + q) = n + 1)
    {U₁ : Set Z} (hU₁ : IsOpen U₁) (hyU₁ : e₀.symm y ∈ U₁)
    {Θ : PairH ℝ (imageBundle (P.comp (inclMap U₁))) (imageBundleCompl (P.comp (inclMap U₁))) q}
    (hΘ : IsNonzeroOnFibres (EuclideanSpace ℝ (Fin q)) Θ)
    (hΩ : pairPull (tubeMap P ρ (inclMap U₁)) (mapsTo_tubeMap _) _ Ω = tubeClass ρ Θ) :
    ∃ Θ₀ : PairH ℝ (EuclideanSpace ℝ (Fin q)) {0}ᶜ q, Θ₀ ≠ 0 ∧ ∀ α : PairH ℝ Y {y}ᶜ d,
      localValue (pointFunctional o hn y) subset_rfl isOpen_compl_singleton D.isOpen_dom
          D.singleton_subset (D.germ h α (squareClass Θ₀)) =
        orientedFunctional (o.comap hι) hn hρ Ω h (absPull (e₀ : C(Z, Y)) d (toAbs _ d α)) := by
  obtain ⟨i, Θ₀, hm, hi, hi₀, hiU, hΘ₀, hΩ'⟩ := exists_pairPull_tubeMap_eq G₁ hP hκj hκ hPκ hU hyU
    hUj Ω hU₁ hyU₁ hΘ hΩ
  refine ⟨Θ₀, hΘ₀, fun α ↦ ?_⟩
  obtain ⟨β, hι', hZ, hβ, hval⟩ := exists_pointFunctional_eq e₀ hι hρ y hz₀ hy o hn Ω h α
  rw [hval, ← toOpen_eq_germ e₀ hι hρ hz₀ hy D hL hdom hD hDc hi hi₀ hiU hm hΩ' h α hι' hZ hβ,
    localValue_toOpen, res_self]

end Germs

end TopComb.InvolutionInvariant
