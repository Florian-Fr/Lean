module

public import TopComb.InvolutionInvariant.StratumIndex
public import TopComb.InvolutionInvariant.TubeSigns

@[expose] public section

/-!
# The signs on the interior of a manifold with boundary

Let `e : X → W` be the interior of `W` with the involution `S`, let `ξ₁` be a normal field on `W`
and `η` its restriction to `X`. The zeros of `η` on the fixed set are the zeros of `ξ₁`
(`TopComb.InvolutionInvariant.zeroSet_interior`), with the same transversality. Normal coordinates
of `X` give normal coordinates of `W`. So a functional with the signs of the induced orientation in
`X` has the signs of the induced orientation in `W`
(`TopComb.InvolutionInvariant.HasFamilySigns.hasInducedSigns`).
-/

noncomputable section

open Set Topology Filter Function TauCeti Module Manifold ContDiff
open TopComb.FramedManifolds TopComb.BaseBordism TopComb.NormalFieldCuts
open TopComb.InvolutionSignature hiding relCup res pairPull_relCup

namespace TopComb.InvolutionInvariant

variable {m : ℕ} {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (m + 1)) W]
  [IsManifold (𝓡∂ (m + 1)) ∞ W] {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) X] [IsManifold (𝓡 (m + 1)) ∞ X] {T : W → W}
  {S : X → X} {e : X → W} {ξ₁ : ∀ x : W, TangentSpace (𝓡∂ (m + 1)) x}
  {η : ∀ x : X, TangentSpace (𝓡 (m + 1)) x} {q : ℕ}

section Fields

variable (hX : IsInterior m T S e)
  (hr : ∀ x, mfderiv (𝓡 (m + 1)) (𝓡∂ (m + 1)) e x (η x) = ξ₁ (e x))

include hX

omit [IsManifold (𝓡∂ (m + 1)) ∞ W] [IsManifold (𝓡 (m + 1)) ∞ X] in
include hr in
/-- The zeros of the restriction of a normal field. -/
theorem zeroSet_interior : zeroSet (𝓡 (m + 1)) S η = e ⁻¹' zeroSet (𝓡∂ (m + 1)) T ξ₁ := by
  ext x
  refine and_congr hX.invol_eq_iff ⟨fun h ↦ ?_, fun h ↦ (hX.bijective_mfderiv x).1 ?_⟩
  · exact (hr x).symm.trans ((congrArg _ h).trans (map_zero _))
  · exact (hr x).trans (h.trans (map_zero _).symm)

omit [IsManifold (𝓡∂ (m + 1)) ∞ W] [IsManifold (𝓡 (m + 1)) ∞ X] in
/-- The parts of the fixed set of the interior. -/
theorem stratum_interior (hsm : ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ T) :
    stratum (𝓡 (m + 1)) S q = e ⁻¹' stratum (𝓡∂ (m + 1)) T q := by
  ext x
  constructor
  · rintro ⟨h, h'⟩
    exact ⟨hX.invol_eq_iff.1 h, (hX.finrank_normalSpace hsm h).symm.trans h'⟩
  · rintro ⟨h, h'⟩
    exact ⟨hX.invol_eq_iff.2 h, (hX.finrank_normalSpace hsm (hX.invol_eq_iff.2 h)).trans h'⟩

variable (hsm : ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ T)
  (hξ : IsNormalField (𝓡∂ (m + 1)) T ξ₁) (hη : IsNormalField (𝓡 (m + 1)) S η)

include hr hsm hξ hη

/-- **The restriction of a transverse field to the interior is transverse.** -/
theorem isTransverseField_interior (ht : IsTransverseField (𝓡∂ (m + 1)) T ξ₁) :
    IsTransverseField (𝓡 (m + 1)) S η := by
  intro x hx w hw
  have hx' : e x ∈ zeroSet (𝓡∂ (m + 1)) T ξ₁ := (zeroSet_interior hX hr).subset hx
  obtain ⟨v, hv, hvw⟩ := ht (e x) hx' (mfderiv (𝓡 (m + 1)) (𝓡∂ (m + 1)) e x w)
    ((hX.mfderiv_invol hsm hx.1 w).symm.trans ((congrArg _ hw).trans
      (map_neg (mfderiv (𝓡 (m + 1)) (𝓡∂ (m + 1)) e x) w)))
  obtain ⟨v, rfl⟩ := (hX.bijective_mfderiv x).2 v
  exact ⟨v, (hX.bijective_mfderiv x).1 ((hX.mfderiv_invol hsm hx.1 v).trans hv),
    (hX.bijective_mfderiv x).1 ((fieldDeriv_related (hX.contMDiff x) (hη.contMDiff x)
      (hξ.contMDiff _) (.of_forall hr) hx.2 v).trans hvw)⟩

/-- The conditions of `IsRegularZeroSet` for the zeros on the interior. -/
theorem isRegularZeroSet_interior (ht : IsTransverseField (𝓡∂ (m + 1)) T ξ₁) {Y : Set X}
    (hY : Y ⊆ zeroSet (𝓡 (m + 1)) S η) : IsRegularZeroSet (𝓡 (m + 1)) S η Y where
  isTransverse := isTransverseField_interior hX hr hsm hξ hη ht
  subset := hY
  isInteriorPoint _ _ := BoundarylessManifold.isInteriorPoint
  mfderiv_mfderiv _ hy := mfderiv_mfderiv_invol hX.invol hX.contMDiff_invol (hY hy).1
  mfderiv_fieldDeriv _ hy _ hv :=
    TopComb.NormalFieldCuts.mfderiv_fieldDeriv hX.invol hX.contMDiff_invol hη (hY hy) hv

end Fields

/-- **Product germs under a map** `b : O → O'` that is `eY : Y → Y'` on the zero sets. -/
theorem pairPull_germClass {X₁ X₂ F : Type} [TopologicalSpace X₁] [TopologicalSpace X₂]
    [T2Space X₁] [T2Space X₂] [NormedAddCommGroup F] {Y₁ O₁ : Set X₁} {Y₂ O₂ : Set X₂} {y₁ : Y₁}
    {y₂ : Y₂} {ρ₁ : C(O₁, Y₁)} {κ₁ : C(O₁, F)} {ρ₂ : C(O₂, Y₂)} {κ₂ : C(O₂, F)}
    (hρ₁ : ∀ (x : O₁) (h : x.1 ∈ Y₁), ρ₁ x = ⟨x, h⟩) (hκ₁ : ∀ x, κ₁ x = 0 → x.1 ∈ Y₁)
    (hρ₂ : ∀ (x : O₂) (h : x.1 ∈ Y₂), ρ₂ x = ⟨x, h⟩) (hκ₂ : ∀ x, κ₂ x = 0 → x.1 ∈ Y₂)
    (b : C(O₁, O₂)) (hb : MapsTo b (trace O₁ {y₁.1}ᶜ) (trace O₂ {y₂.1}ᶜ)) (g : C(Y₁, Y₂))
    (hg : MapsTo g {y₁}ᶜ {y₂}ᶜ) (hbg : ρ₂.comp b = g.comp ρ₁) (hbκ : κ₂.comp b = κ₁) {d t n : ℕ}
    (h : d + t = n) (α : PairH ℝ Y₂ {y₂}ᶜ d) (Λ : PairH ℝ F {0}ᶜ t) :
    pairPull b hb n (germClass hρ₂ hκ₂ h α Λ) = germClass hρ₁ hκ₁ h (pairPull g hg d α) Λ := by
  have hZ := mem_or_of_retraction (y := y₁) hρ₁ hκ₁
  refine (pairPull_relCup isOpen_compl_singleton isOpen_compl_singleton
    (mem_or_of_retraction hρ₂ hκ₂) h α b hb _).trans ?_
  refine (relCup_congr isOpen_compl_singleton isOpen_compl_singleton hbg hbκ _
    (fun x hx ↦ (hZ x hx).imp_left fun h ↦ hg h) h α _).trans ?_
  exact (relCup_pairPull_left isOpen_compl_singleton isOpen_compl_singleton
    isOpen_compl_singleton _ hg hZ h α _).symm

/-- **Local values under a map** `f : X₁ → X₂` with `μ₁(f^*β) = μ₂(β)`. -/
theorem localValue_pairPull {X₁ X₂ : Type} [TopologicalSpace X₁] [TopologicalSpace X₂]
    [T1Space X₁] [T1Space X₂] {f : C(X₁, X₂)} {x₁ : X₁} {x₂ : X₂} (hf : MapsTo f {x₁}ᶜ {x₂}ᶜ)
    {O₁ : Set X₁} {O₂ : Set X₂} (hO₂ : IsOpen O₂) (h₂ : ({x₂}ᶜ : Set X₂)ᶜ ⊆ O₂) (hO₁ : IsOpen O₁)
    (h₁ : ({x₁}ᶜ : Set X₁)ᶜ ⊆ O₁) (b : C(O₁, O₂)) (hbf : ∀ x, (b x : X₂) = f x)
    (hb : MapsTo b (trace O₁ {x₁}ᶜ) (trace O₂ {x₂}ᶜ)) {B : Set X₂} (hB : B ⊆ {x₂}ᶜ) {n : ℕ}
    {μ₁ : PairH ℝ X₁ {x₁}ᶜ n →ₗ[ℝ] ℝ} {μ₂ : PairH ℝ X₂ B n →ₗ[ℝ] ℝ}
    (hμ : ∀ β : PairH ℝ X₂ {x₂}ᶜ n, μ₁ (pairPull f hf n β) = μ₂ (InvolutionSignature.res hB n β))
    (c : PairH ℝ O₂ (trace O₂ {x₂}ᶜ) n) :
    localValue μ₂ hB isOpen_compl_singleton hO₂ h₂ c =
      localValue μ₁ subset_rfl isOpen_compl_singleton hO₁ h₁ (pairPull b hb n c) := by
  obtain ⟨β, rfl⟩ := (bijective_toOpen (k := ℝ) hO₂ isOpen_compl_singleton h₂ n).2 c
  have h₃ : pairPull b hb n (toOpen O₂ {x₂}ᶜ n β) = toOpen O₁ {x₁}ᶜ n (pairPull f hf n β) :=
    (pairPull_pairPull _ _ _ _ _ β).trans (Eq.trans
      (LinearMap.congr_fun (pairPull_congr (ContinuousMap.ext hbf) _ _ n) β)
      (pairPull_pairPull _ _ _ _ _ β).symm)
  rw [h₃, localValue_toOpen, localValue_toOpen, res_self, hμ]

/-- The functionals of the orientation of the interior that is given by the class `w`. -/
theorem pointFunctional_pairPull {X₁ X₂ : Type} [TopologicalSpace X₁] [TopologicalSpace X₂]
    [T2Space X₁] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E X₁] {f : X₁ → X₂} (hf : IsOpenEmbedding f) {A : Set X₂}
    {hA : ∀ x, f x ∉ A} {n : ℕ} {w : PairHomology X₂ A (n + 1)}
    {o : HomologicalOrientation X₁ E (n + 1)} (ho : IsRestrictedOrientation hf hA w o)
    {hn : finrank ℝ E = n + 1} (x : X₁) (β : PairH ℝ X₂ {f x}ᶜ (n + 1)) :
    pointFunctional o hn x
        (pairPull ⟨f, hf.continuous⟩ (mapsTo_compl_singleton hf.injective x) (n + 1) β) =
      pairEval w (InvolutionSignature.res (mapsTo_id_compl (hA x)) (n + 1) β) := by
  rw [pointFunctional_eq, pairEval_pairPull]
  refine (congrArg (fun z ↦ pairEval (k := ℝ) z β) (ho x)).trans ?_
  exact (pairEval_pairPull _ (mapsTo_id_compl (hA x)) w β).symm

section Push

variable [T2Space X] [T2Space W] {Y : Set W} {d : ℕ}

/-- The homeomorphism of the part of `Y` in the interior with `Y`. -/
def interiorHomeomorph (he : IsOpenEmbedding e) (hY : Y ⊆ range e) : (e ⁻¹' Y : Set X) ≃ₜ Y :=
  ((he.isEmbedding.restrictPreimage Y).toHomeomorphOfSurjective fun y ↦ by
    obtain ⟨x, hx⟩ := hY y.2
    exact ⟨⟨x, show e x ∈ Y from hx ▸ y.2⟩, Subtype.ext hx⟩)

omit [T2Space X] [T2Space W] in
theorem interiorHomeomorph_apply (he : IsOpenEmbedding e) (hY : Y ⊆ range e)
    (x : (e ⁻¹' Y : Set X)) : (interiorHomeomorph he hY x : W) = e x := rfl

variable (hX : IsInterior m T S e)
  (hr : ∀ x, mfderiv (𝓡 (m + 1)) (𝓡∂ (m + 1)) e x (η x) = ξ₁ (e x))
  (hsm : ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ T)
  (hξ : IsNormalField (𝓡∂ (m + 1)) T ξ₁) (hη : IsNormalField (𝓡 (m + 1)) S η)
  (hYe : Y ⊆ range e) (hYz : Y ⊆ zeroSet (𝓡∂ (m + 1)) T ξ₁)

omit [T2Space X] [T2Space W] in
include hr hsm hξ hη hYz in
/-- **Normal coordinates of the interior give normal coordinates of the manifold.** -/
theorem exists_normalCoordinates_push {y : (e ⁻¹' Y : Set X)}
    (D : NormalCoordinates (𝓡 (m + 1)) S η q y) :
    ∃ D' : NormalCoordinates (𝓡∂ (m + 1)) T ξ₁ q (interiorHomeomorph hX.isOpenEmbedding hYe y),
      ∃ h : ∀ x : D.dom, e x ∈ D'.dom,
        (∀ x : D.dom, D'.retr ⟨e x, h x⟩ = interiorHomeomorph hX.isOpenEmbedding hYe (D.retr x)) ∧
        ∀ x : D.dom, D'.coord (e x) = D.coord x := by
  have he := hX.isOpenEmbedding
  have : Nonempty X := ⟨y⟩
  let G : W → X := invFun e
  have hG (x) : G (e x) = x := leftInverse_invFun he.injective x
  have hGs (x) : ContMDiffAt (𝓡∂ (m + 1)) (𝓡 (m + 1)) ∞ G (e x) := by
    have h₀ := hX.isLocalDiffeomorph x
    refine h₀.contMDiffAt_localInverse.congr_of_eventuallyEq ?_
    filter_upwards [h₀.localInverse_eventuallyEq_right] with z hz
    exact (congrArg G hz).symm.trans (hG _)
  let eY := interiorHomeomorph he hYe
  have hy₀ : (y : X) ∈ zeroSet (𝓡 (m + 1)) S η := (zeroSet_interior hX hr).symm.subset (hYz y.2)
  let L : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
    mfderiv (𝓡 (m + 1)) (𝓡∂ (m + 1)) e (y : X)
  have hLb : Bijective L := hX.bijective_mfderiv _
  let L' := (ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.2 hLb.1)
    (LinearMap.range_eq_top.2 hLb.2)).symm
  have hL' (v) : L' (L v) = v :=
    (ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.2 hLb.1)
      (LinearMap.range_eq_top.2 hLb.2)).symm_apply_apply v
  let dS : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
    mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) S (y : X)
  let dT : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
    mfderiv (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) T (e y)
  have hdT (v) : dT (L v) = L (dS v) := (hX.mfderiv_invol hsm hy₀.1 v).symm
  have hcs : ContMDiffAt (𝓡∂ (m + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin q)) 1
      (D.coord ∘ G) (e y) :=
    ContMDiffAt.comp (e y) (by rw [hG]; exact D.contMDiffAt) ((hGs y).of_le (by simp))
  let dc : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] _ := mvfderiv (𝓡 (m + 1)) D.coord (y : X)
  let dc' : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] _ := mvfderiv (𝓡∂ (m + 1)) (D.coord ∘ G) (e y)
  have hcd (v) : dc' (L v) = dc v := by
    have h₁ : mvfderiv (𝓡 (m + 1)) ((D.coord ∘ G) ∘ e) (y : X) v = dc' (L v) :=
      mvfderiv_comp_apply (y : X) (hcs.mdifferentiableAt one_ne_zero) (hX.mdifferentiableAt y) v
    refine h₁.symm.trans ?_
    exact congrArg (fun f ↦ mvfderiv (𝓡 (m + 1)) f (y : X) v) (funext fun x ↦ by simp [hG])
  let F : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
    fieldDeriv (𝓡 (m + 1)) η (y : X)
  let F' : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
    fieldDeriv (𝓡∂ (m + 1)) ξ₁ (e y)
  have hF (v) : F' (L v) = L (F v) := (fieldDeriv_related (hX.contMDiff _) (hη.contMDiff _)
    (hξ.contMDiff _) (.of_forall hr) hy₀.2 v).symm
  let fr : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin q) :=
    D.frame ∘L (L' : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)))
  have hb : BijOn fr {v | dT v = -v} univ := by
    refine BijOn.comp (f := L') (g := D.frame) (t := {v | dS v = -v}) D.frame_bijOn ⟨fun v hv ↦ ?_,
      L'.injective.injOn, fun v hv ↦ ⟨L v, ?_, hL' v⟩⟩
    · obtain ⟨v, rfl⟩ := hLb.2 v
      change dS (L' (L v)) = -(L' (L v))
      rw [hL']
      exact hLb.1 ((hdT v).symm.trans (Eq.trans hv (map_neg L v).symm))
    · exact (hdT v).trans ((congrArg L hv).trans (map_neg L v))
  have h₁ (v) (hv : dT v = v) : dc' v = (fr (F' v), 0) := by
    obtain ⟨v, rfl⟩ := hLb.2 v
    rw [hcd, hF, show fr (L (F v)) = D.frame (F v) from congrArg D.frame (hL' _)]
    exact D.deriv_fixed v (hLb.1 ((hdT v).symm.trans hv))
  have h₂ (v) (hv : dT v = -v) : dc' v = (0, fr v) := by
    obtain ⟨v, rfl⟩ := hLb.2 v
    rw [hcd, show fr (L v) = D.frame v from congrArg D.frame (hL' _)]
    exact D.deriv_normal v (hLb.1 ((hdT v).symm.trans (hv.trans (map_neg L v).symm)))
  have hmem (x) (hx : x ∈ e '' D.dom) : G x ∈ D.dom := by
    obtain ⟨z, hz, rfl⟩ := hx
    rwa [hG]
  have hc : ContinuousOn G (e '' D.dom) := by
    rintro _ ⟨z, -, rfl⟩
    exact (hGs z).continuousAt.continuousWithinAt
  refine ⟨
    { dom := e '' D.dom
      isOpen_dom := he.isOpenMap _ D.isOpen_dom
      mem_dom := ⟨y, D.mem_dom, rfl⟩
      retr := ⟨fun x ↦ eY (D.retr ⟨G x, hmem x x.2⟩), by
        have := hc.domRestrict
        exact eY.continuous.comp (D.retr.continuous.comp (this.subtype_mk _))⟩
      retr_apply := by
        rintro ⟨_, z, hz, rfl⟩ h
        refine Subtype.ext ?_
        have h₃ : D.retr ⟨G (e z), hmem _ ⟨z, hz, rfl⟩⟩ = ⟨z, h⟩ :=
          (congrArg D.retr (Subtype.ext (hG z))).trans (D.retr_apply ⟨z, hz⟩ h)
        exact congrArg (fun x : (e ⁻¹' Y : Set X) ↦ e x) h₃
      coord := D.coord ∘ G
      continuousOn := D.continuousOn.comp hc hmem
      contMDiffAt := hcs
      coord_eq_zero := by
        rintro _ ⟨z, hz, rfl⟩
        rw [comp_apply, hG]
        exact D.coord_eq_zero z hz
      frame := fr
      frame_bijOn := hb
      deriv_fixed := h₁
      deriv_normal := h₂ }, fun x ↦ ⟨x, x.2, rfl⟩, fun x ↦ ?_, fun x ↦ congrArg D.coord (hG x)⟩
  exact congrArg (fun z ↦ eY (D.retr z)) (Subtype.ext (hG x))

include hr hsm hξ hη hYz in
/-- **The signs of the induced orientation on the interior and on the manifold.** Let `φ` have the
signs of the orientation induced in `X`, for the orientation of `X` given by `w`. Then `φ` has the
signs of the orientation induced by `w` in `W`. -/
theorem HasFamilySigns.hasInducedSigns {w : PairHomology W ((𝓡∂ (m + 1)).boundary W) (m + 1)}
    {o : HomologicalOrientation X (EuclideanSpace ℝ (Fin (m + 1))) (m + 1)}
    {hA : ∀ x, e x ∉ (𝓡∂ (m + 1)).boundary W}
    (ho : IsRestrictedOrientation hX.isOpenEmbedding hA w o)
    {h : d + (q + q) = m + 1} {φ : AbsH ℝ (e ⁻¹' Y : Set X) d →ₗ[ℝ] ℝ}
    (hφ : HasFamilySigns S η (pointFunctional o finrank_euclideanSpace_fin) h φ) :
    HasInducedSigns T ξ₁ w h
      (φ ∘ₗ absPull (interiorHomeomorph hX.isOpenEmbedding hYe : C((e ⁻¹' Y : Set X), Y)) d) := by
  intro y'
  let eY := interiorHomeomorph hX.isOpenEmbedding hYe
  obtain ⟨y, rfl⟩ := eY.surjective y'
  obtain ⟨D, Θ, c, hΘ, hc, H⟩ := hφ y
  obtain ⟨D', hD, hDr, hDc⟩ :=
    exists_normalCoordinates_push hX hr hsm hξ hη hYe hYz D
  have hyb : (𝓡∂ (m + 1)).boundary W ⊆ {(eY y).1}ᶜ := fun z hz h₁ ↦
    hA y (by rw [← show z = e y from h₁]; exact hz)
  refine ⟨D', hyb, Θ, c, hΘ, hc, fun α ↦ ?_⟩
  have heY : MapsTo (eY : C((e ⁻¹' Y : Set X), Y)) {y}ᶜ {eY y}ᶜ := fun z hz h₁ ↦
    hz (eY.injective h₁)
  let α' := pairPull (eY : C((e ⁻¹' Y : Set X), Y)) heY d α
  have hα : toAbs _ d α' = absPull (eY : C((e ⁻¹' Y : Set X), Y)) d (toAbs _ d α) :=
    toAbs_pairPull _ _ d α
  refine Eq.trans ?_ ((H α').trans (congrArg (fun x ↦ c * φ x) hα))
  let ec : C(X, W) := ⟨e, hX.isOpenEmbedding.continuous⟩
  let b : C(D.dom, D'.dom) := ⟨fun x ↦ ⟨e x, hD x⟩, by
    have := hX.isOpenEmbedding.continuous
    fun_prop⟩
  have hec : MapsTo ec {(y : X)}ᶜ {(eY y).1}ᶜ :=
    mapsTo_compl_singleton hX.isOpenEmbedding.injective _
  have hb : MapsTo b (trace D.dom {(y : X)}ᶜ) (trace D'.dom {(eY y).1}ᶜ) := fun x hx ↦ hec hx
  have h₁ : pairPull b hb (m + 1) (D'.germ h α (squareClass Θ)) = D.germ h α' (squareClass Θ) :=
    pairPull_germClass D.retr_apply D.mem_of_coordMap D'.retr_apply D'.mem_of_coordMap b hb
      _ heY (ContinuousMap.ext hDr) (ContinuousMap.ext hDc) h α _
  rw [← h₁]
  exact localValue_pairPull hec D'.isOpen_dom D'.singleton_subset D.isOpen_dom D.singleton_subset b
    (fun _ ↦ rfl) hb hyb (pointFunctional_pairPull hX.isOpenEmbedding ho y) _

end Push

end TopComb.InvolutionInvariant
