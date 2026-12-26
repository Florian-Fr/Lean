module

public import TopComb.InvolutionInvariant.SectionCoordinates
public import TopComb.InvolutionInvariant.TripleGerms

@[expose] public section

/-!
# The values of the section of a normal field at a zero

At a zero `y` of a normal field on `X` the class of the section of `ν ⊕ ν ⊕ η` near `θ(y)` is
`(c ∘ r, q)^*(Θ × Θ × g)` for normal coordinates `c` at `y`. So the values on the classes
`x ↦ x_!` of the Gysin homomorphism of `θ(Y)` are, up to a positive factor and a sign that does not
depend on `y`, those of the products of normal coordinates in `X`
(`TopComb.InvolutionInvariant.exists_gysinFunctional_eq`).
-/

noncomputable section

open Set Topology Filter Function TauCeti Module Manifold ContDiff
open TopComb.FramedManifolds TopComb.BaseBordism
open TopComb.InvolutionSignature hiding relCup res pairPull_relCup
open TopComb.NormalFieldCuts TopComb.OddFunctionTubes

namespace TopComb.InvolutionInvariant

section Restriction

variable {V S G : Type} [TopologicalSpace V] [T1Space V] [TopologicalSpace S] [NormedAddCommGroup G]
  {A : Set V} {a : V} {N B : Set V} {d t m : ℕ}

/-- **The value on a product** `f₁^*α ⌣ U` for a class `U` that is a pull-back `Ψ^*w` on a smaller
neighbourhood `B` of the point `a`. -/
theorem localValue_relCup_eq (hA : IsClosed A) (hN : IsOpen N) (hB : IsOpen B) (hBN : B ⊆ N)
    (haB : ({a}ᶜ : Set V)ᶜ ⊆ B) {S₁ : Set S} (hS₁ : IsOpen S₁) (f₁ : C(N, S)) (h : d + t = m)
    (hZ : ∀ z ∈ trace N {a}ᶜ, f₁ z ∈ S₁ ∨ ContinuousMap.id N z ∈ {z : N | z.1 ∉ A})
    (U : PairH ℝ V Aᶜ t) {Ψ : C(B, G)} (hΨ : MapsTo Ψ {v : B | v.1 ∉ A} {0}ᶜ) {w : PairH ℝ G {0}ᶜ t}
    (hU : BaseBordism.res B t U = pairPull Ψ hΨ t w)
    (hZ' : ∀ z ∈ trace B {a}ᶜ, (f₁.comp (inclOf hBN)) z ∈ S₁ ∨ Ψ z ∈ ({0}ᶜ : Set G))
    (μ : PairH ℝ V {a}ᶜ m →ₗ[ℝ] ℝ) (α : PairH ℝ S S₁ d) :
    localValue μ subset_rfl isOpen_compl_singleton hN (haB.trans hBN)
        (relCup f₁ (ContinuousMap.id N) hS₁ (hA.isOpen_compl.preimage continuous_subtype_val) hZ h α
          (BaseBordism.res N t U)) =
      localValue μ subset_rfl isOpen_compl_singleton hB haB
        (relCup (f₁.comp (inclOf hBN)) Ψ hS₁ isOpen_compl_singleton hZ' h α w) := by
  rw [← localValue_shrink μ subset_rfl isOpen_compl_singleton hB haB hN hBN]
  congr 1
  have h₁ : IsOpen {v : B | v.1 ∉ A} := hA.isOpen_compl.preimage continuous_subtype_val
  have h₂ : ∀ z ∈ trace B {a}ᶜ, (f₁.comp (inclOf hBN)) z ∈ S₁ ∨
      ContinuousMap.id B z ∈ {v : B | v.1 ∉ A} := fun z hz ↦ hZ (inclOf hBN z) hz
  refine (pairPull_relCup _ _ _ h α (inclOf hBN) _ _).trans ?_
  refine (relCup_pairPull (f₂ := ContinuousMap.id B) hS₁ _ h α h₁ (inclOf hBN)
    (fun _ hz ↦ hz) h₂ (BaseBordism.res N t U)).symm.trans ?_
  have h₃ : pairPull (inclOf hBN) (fun _ hz ↦ hz) t (BaseBordism.res N t U) =
      pairPull Ψ hΨ t w := (pairPull_pairPull _ _ _ _ t U).trans hU
  rw [h₃]
  exact relCup_pairPull (f₂ := ContinuousMap.id B) hS₁ isOpen_compl_singleton h α h₁ Ψ hΨ h₂ w

/-- **The functional of a closed set at the classes of a point**, as the value of a product of
germs. The set `A` is closed in a normed group, `ρ` is a retraction of a neighbourhood to `A`, and
`U` is near `a₀` the pull-back `Ψ^*w`. Then `Ψ` may be replaced by a map `Φ` if no map of the
segment between them has zeros outside of `A`. -/
theorem gysinFunctional_eq_localValue {V S G G₁ : Type} [NormedAddCommGroup V]
    [TopologicalSpace S] [T1Space S] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [FiniteDimensional ℝ G] [NormedAddCommGroup G₁] [NormedSpace ℝ G₁] [ChartedSpace G₁ S]
    {A N B₁ B₂ B₀ : Set V} {d u m : ℕ} (hA : IsClosed A) (hN : IsOpen N) (hAN : A ⊆ N) (ρ : C(N, A))
    (hρ : ∀ z, ρ (inclusionMap hAN z) = z) (e : A ≃ₜ S) {a₀ : A} {y : S} (hea : e a₀ = y)
    (hB₁ : IsOpen B₁) (hBN : B₁ ⊆ N) (h₁ : ({(a₀ : V)}ᶜ : Set V)ᶜ ⊆ B₁) {Ψ : C(B₁, G)}
    (hΨ : ∀ x, Ψ x = 0 → x.1 ∈ A) {U : PairH ℝ V Aᶜ u} {w : PairH ℝ G {0}ᶜ u}
    (hU : ∀ h, BaseBordism.res B₁ u U = pairPull Ψ h u w)
    (hB₂ : IsOpen B₂) (h₂ : ({(a₀ : V)}ᶜ : Set V)ᶜ ⊆ B₂) {ρ₂ : C(B₂, A)}
    (hρ₂ : ∀ (x : B₂) (h : x.1 ∈ A), ρ₂ x = ⟨x, h⟩) {Φ : C(B₂, G)} (hΦ : ∀ x, Φ x = 0 → x.1 ∈ A)
    (hs : ∀ x (hx : x ∈ B₁) (hx' : x ∈ B₂), ∀ t ∈ Icc (0 : ℝ) 1,
      (1 - t) • Ψ ⟨x, hx⟩ + t • Φ ⟨x, hx'⟩ = 0 → x ∈ A)
    (hm : d + u = m) (hAB : A ⊆ B₀) (ξ : PairH ℝ V B₀ᶜ m →ₗ[ℝ] ℝ)
    {μ : PairH ℝ V {(a₀ : V)}ᶜ m →ₗ[ℝ] ℝ}
    (hξ : ∀ (h : B₀ᶜ ⊆ {(a₀ : V)}ᶜ) a, ξ (InvolutionSignature.res h m a) = μ a)
    {f₂ : C(B₂, S)} (hf₂ : ∀ x, e (ρ₂ x) = f₂ x)
    (hZ₂ : ∀ z ∈ trace B₂ {(a₀ : V)}ᶜ, f₂ z ∈ ({y}ᶜ : Set S) ∨ Φ z ∈ ({0}ᶜ : Set G))
    (α : PairH ℝ S {y}ᶜ d) :
    gysinFunctional hA hN hAN ρ hAB hm U ξ (absPull (e : C(A, S)) d (toAbs _ d α)) =
      localValue μ subset_rfl isOpen_compl_singleton hB₂ h₂
        (relCup f₂ Φ isOpen_compl_singleton isOpen_compl_singleton hZ₂ hm α w) := by
  have he₀ : MapsTo (e : C(A, S)) {a₀}ᶜ {y}ᶜ := fun z hz h ↦ hz (e.injective (h.trans hea.symm))
  have ha₁ : (a₀ : V) ∈ B₁ := by rwa [compl_compl, singleton_subset_iff] at h₁
  have ha₂ : (a₀ : V) ∈ B₂ := by rwa [compl_compl, singleton_subset_iff] at h₂
  have hYa : MapsTo (ContinuousMap.id V) Aᶜ {(a₀ : V)}ᶜ := fun z hz h ↦
    hz ((show z = a₀ from h).symm ▸ a₀.2)
  obtain ⟨β, hβ, hβN⟩ := exists_gysin_eq hA hN hAN ρ hρ (f := (e : C(A, S))) (a := a₀)
    (A₁ := {y}ᶜ) (fun z hz ↦ e.injective ((not_not.1 hz).trans hea.symm)) isOpen_compl_singleton hm
    U α hYa
  have h₃ : gysinFunctional hA hN hAN ρ hAB hm U ξ (absPull (e : C(A, S)) d
      (toAbs _ d α)) = μ β := by
    rw [← hξ (compl_subset_compl.2 (singleton_subset_iff.2 (hAB a₀.2))) β]
    refine congrArg ξ ((congrArg _ hβ).trans ?_)
    exact pairPull_pairPull _ _ _ _ m β
  rw [h₃, ← res_self subset_rfl m β, ← localValue_toOpen μ subset_rfl
    isOpen_compl_singleton hN (h₁.trans hBN) β]
  refine (congrArg (localValue μ subset_rfl isOpen_compl_singleton hN (h₁.trans hBN)) hβN).trans ?_
  let ρ₁ : C(B₁, A) := ρ.comp (inclOf hBN)
  have hρ₁ (x : B₁) (h : x.1 ∈ A) : ρ₁ x = ⟨x, h⟩ := hρ ⟨x, h⟩
  have hΨ' : MapsTo Ψ {v : B₁ | v.1 ∉ A} {0}ᶜ := fun v hv h ↦ hv (hΨ v h)
  have hZ₁ : ∀ z ∈ trace B₁ {(a₀ : V)}ᶜ, ρ₁ z ∈ ({a₀}ᶜ : Set A) ∨ Ψ z ∈ ({0}ᶜ : Set G) :=
    fun z hz ↦ mem_or_of_retraction (y := a₀) hρ₁ hΨ z hz
  refine (localValue_relCup_eq hA hN hB₁ hBN h₁ isOpen_compl_singleton ((e : C(A, S)).comp ρ) hm _ U
    hΨ' (hU _) (fun z hz ↦ (hZ₁ z hz).imp_left fun h ↦ he₀ h) μ α).trans ?_
  refine (congrArg (localValue μ subset_rfl isOpen_compl_singleton hB₁ h₁)
    (relCup_pairPull_left (f₁ := ρ₁) isOpen_compl_singleton isOpen_compl_singleton
      isOpen_compl_singleton (e : C(A, S)) he₀ hZ₁ hm α w).symm).trans ?_
  let _ : ChartedSpace S A :=
    have : Nonempty A := ⟨a₀⟩
    e.isOpenEmbedding.singletonChartedSpace
  let _ : ChartedSpace G₁ A := ChartedSpace.comp G₁ S A
  refine (localValue_germClass_eq (G := G₁) (y := a₀) hB₁ hB₂ ha₁ ha₂ hρ₁ hΨ hρ₂ hΦ (A := .id ℝ _)
    (by
      change 0 < LinearMap.det LinearMap.id
      rw [LinearMap.det_id]
      exact one_pos) isOpen_univ (mem_univ _) (fun x hx hx' _ t ht h ↦ hs x hx hx' t ht h) μ
    subset_rfl hm h₁ h₂ _ _).trans ?_
  refine congrArg (localValue μ subset_rfl isOpen_compl_singleton hB₂ h₂) ?_
  refine (relCup_pairPull_left (f₁ := ρ₂) isOpen_compl_singleton isOpen_compl_singleton
    isOpen_compl_singleton (e : C(A, S)) he₀ (mem_or_of_retraction (y := a₀) hρ₂ hΦ) hm α
      w).trans ?_
  exact relCup_congr _ _ (ContinuousMap.ext hf₂) rfl _ _ hm α _

end Restriction

variable {E X V F G₁ : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] [T2Space X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup F]
  [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [NormedAddCommGroup G₁] [NormedSpace ℝ G₁]
  {T : X → X} {σ : V →L[ℝ] V} {θ : X → V} {O : Set V} {r : V → X}
  {η : ∀ x : X, TangentSpace 𝓘(ℝ, E) x} {Y : Set X} [ChartedSpace G₁ Y] {q : ℕ} {y : Y}
  {M : V ≃L[ℝ] E × F} {d f u m n : ℕ}

omit [FiniteDimensional ℝ V] in
/-- **The coordinates** given by a frame `(d, l)`. -/
theorem exists_coord_of_frameDet {e : E →L[ℝ] V} {l : F →L[ℝ] V} (h : frameDet M e l ≠ 0) :
    ∃ A : V ≃L[ℝ] E × F, ∀ u f, A (e u + l f) = (u, f) := by
  let A := (LinearEquiv.ofBijective (e.coprod l : E × F →ₗ[ℝ] V)
    (bijective_of_frameDet h)).toContinuousLinearEquiv
  exact ⟨A.symm, fun u f ↦ A.symm_apply_apply (u, f)⟩

omit [FiniteDimensional ℝ V] in
theorem injective_left_of_frameDet {e : E →L[ℝ] V} {l : F →L[ℝ] V} (h : frameDet M e l ≠ 0) :
    Injective e := fun a b hab ↦ by
  have h₁ := (bijective_of_frameDet h).1 (a₁ := (a, 0)) (a₂ := (b, 0)) (by simp [hab])
  exact congrArg Prod.fst h₁

/-- **The value of the product of normal coordinates and the normal coordinate of the embedding.**
-/
theorem exists_pos_localValue_tubeCoord (hr : IsOrthogonalRetraction 𝓘(ℝ, E) T σ θ O r)
    (hθ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ θ) (hn : finrank ℝ E = n)
    (hu : q + q + f = u) (hv : d + (q + q) = n) (hm : d + u = m) (hm' : n + f = m)
    {b : PairH ℝ (EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin q)) {0}ᶜ (q + q)}
    {g : PairH ℝ F {0}ᶜ f} {ε : ℝ} (hε : IsGermFactor X V Y hu hv hm hm' b g ε)
    (D : NormalCoordinates 𝓘(ℝ, E) T η q y) {μV : PairH ℝ V {θ y}ᶜ m →ₗ[ℝ] ℝ}
    {μ : PairH ℝ X {y.1}ᶜ n →ₗ[ℝ] ℝ} {t : PairH ℝ E {0}ᶜ n} {l : F →L[ℝ] V}
    (hl : 0 < chartValue 𝓘(ℝ, V) μV (pairPull (M : C(V, E × F)) (mapsTo_equiv M) m
      (timesClass hm' t g)) * chartValue 𝓘(ℝ, E) μ t * frameDet M (mvfderiv 𝓘(ℝ, E) θ y) l)
    (hl₀ : ∀ f, fderiv ℝ (θ ∘ r) (θ y) (l f) = 0) {s : V →L[ℝ] F}
    (hs : ∀ v, l (s v) = v - fderiv ℝ (θ ∘ r) (θ y) v) {B : Set V} (hB : IsOpen B)
    (hyB : ({θ y}ᶜ : Set V)ᶜ ⊆ B) {r' : C(B, D.dom)} (hr' : ∀ v, (r' v : X) = r v) {w : C(B, F)}
    (hw : ∀ v : B, w v = s (v - θ (r v)))
    (hZ : ∀ z ∈ trace B {θ y}ᶜ, (D.retr.comp r') z ∈ ({y}ᶜ : Set Y) ∨
      ((D.coordMap.comp r').prodMk w) z ∈ ({0}ᶜ : Set (_ × F))) :
    ∃ a : ℝ, 0 < a ∧ ∀ α : PairH ℝ Y {y}ᶜ d,
      localValue μV subset_rfl isOpen_compl_singleton hB hyB
          (relCup (D.retr.comp r') ((D.coordMap.comp r').prodMk w) isOpen_compl_singleton
            isOpen_compl_singleton hZ hm α (timesClass hu b g)) =
        ε * (a * localValue μ subset_rfl isOpen_compl_singleton D.isOpen_dom D.singleton_subset
          (D.germ hv α b)) := by
  have hrx := hr.retr_apply y.1
  have hl₁ := right_ne_zero_of_mul hl.ne'
  obtain ⟨A, hA⟩ := exists_coord_of_frameDet hl₁
  have hZ' : ∀ z ∈ trace B {θ y}ᶜ, ((inclMap D.dom).comp r') z ∈ ({y.1}ᶜ : Set X) ∨
      w z ∈ ({0}ᶜ : Set F) := fun z hz ↦ by
    by_contra! h
    have h₁ : (r' z : X) = y := not_not.1 h.1
    have h₂ : (r' z : X) ∈ Y := h₁ ▸ y.2
    rcases hZ z hz with h₃ | h₃
    · exact h₃ ((D.retr_apply _ h₂).trans (Subtype.ext h₁))
    · exact h₃ (Prod.ext ((D.coord_eq_zero _ (r' z).2).2 h₂) (not_not.1 h.2))
  have hdec (v : V) : v = mvfderiv 𝓘(ℝ, E) θ y (A v).1 + l (A v).2 := A.injective (hA _ _).symm
  have hDd (v : V) : fderiv ℝ (θ ∘ r) (θ y) v = mvfderiv 𝓘(ℝ, E) θ y (A v).1 := by
    conv_lhs => rw [hdec v]
    rw [map_add, hl₀, add_zero]
    exact hr.fderiv_retr_mvfderiv hθ y _
  have hr₁ : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, E) 1 r (θ y) :=
    (hr.contMDiffAt (hr.apply_mem _)).of_le (by simp)
  have hθr := (hr.contDiffAt_retr hθ (hr.apply_mem y.1)).of_le (m := 1) (by simp)
  have hq : HasFDerivAt (fun v ↦ s (v - θ (r v))) (s ∘L (.id ℝ V - fderiv ℝ (θ ∘ r) (θ y))) (θ y) :=
    s.hasFDerivAt.comp (θ y) ((hasFDerivAt_id (θ y)).sub
      (hθr.differentiableAt one_ne_zero).hasFDerivAt)
  obtain ⟨a, ha, key⟩ := exists_pos_localValue_relCup hn hm' hl hB
    (by rwa [compl_compl, singleton_subset_iff] at hyB) (r := r) (r' := (inclMap D.dom).comp r')
    hr' (q := fun v ↦ s (v - θ (r v))) hw hrx (by simp [hrx]) hr₁
    (s.contDiff.contDiffAt.comp _ (contDiffAt_id.sub hθr)) (A := A) (fun v ↦ by
      refine injective_left_of_frameDet hl₁ ?_
      exact (hDd v).symm.trans (mvfderiv_mfderiv_retr hr hθ _ v).symm) (fun v ↦ by
      rw [hq.fderiv]
      refine injective_right_of_frameDet hl₁ ?_
      change _ = l (s (v - fderiv ℝ (θ ∘ r) (θ y) v))
      rw [hs, map_sub, hr.fderiv_retr_idem hθ, sub_self, sub_zero, hDd]
      exact eq_sub_of_add_eq' (hdec v).symm) hA hZ' hyB
  refine ⟨a, ha, fun α ↦ ?_⟩
  obtain ⟨β, hβ⟩ := (bijective_toOpen D.isOpen_dom isOpen_compl_singleton D.singleton_subset n).2
    (D.germ hv α b)
  rw [← hβ, localValue_toOpen, res_self, ← key β]
  exact hε y D.retr_apply D.mem_of_coordMap hB hyB r'
    (fun z hz ↦ by rw [hr', hz, hrx]) w hZ hZ' α β hβ μV

variable {K G₀ : Type} [TopologicalSpace K] [NormedAddCommGroup G₀] [InnerProductSpace ℝ G₀]
  {P : C(K, V × V × V →L[ℝ] V × V × V)} {U₀ : Set V} {g₀ : C(U₀, K)}
  {Q : V → V × V × V →L[ℝ] V × V × V}

omit [T2Space X] in
/-- **The class of the section near a zero** in a positive frame `(k, k, l)`: it is the pull-back of
`w` by the section in this frame, and near `θ(y)` no map of the segment from the section to the
normal coordinates has further zeros. -/
theorem exists_frameSection_eq (hr : IsOrthogonalRetraction 𝓘(ℝ, E) T σ θ O r)
    (hθ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ θ) (hθi : ∀ x, Injective (mvfderiv 𝓘(ℝ, E) θ x))
    (hθT : ∀ x, θ (T x) = σ (θ x)) (hσ : ∀ v, σ (σ v) = v) (hsm : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ T)
    (hη : IsNormalField 𝓘(ℝ, E) T η) (hY : IsRegularZeroSet 𝓘(ℝ, E) T η Y)
    (H : IsTransverseZeroSet P U₀ g₀ Q (normalSection 𝓘(ℝ, E) σ θ r η) (θ '' Y))
    (hP : ∀ x, IsIdempotentElem (P x)) (hyU : θ y ∈ U₀)
    (hPy : P (g₀ ⟨θ y, hyU⟩) = normalBundle σ (θ ∘ r) (θ y)) (D : NormalCoordinates 𝓘(ℝ, E) T η q y)
    (hF : 0 < finrank ℝ F)
    (J : G₀ ≃L[ℝ] (EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin q)) × F) {a : X → ℝ}
    (ha : a y ≠ 0) {Θ : PairH ℝ (Tot P) {z | z.vec ≠ 0} u} {w : PairH ℝ (_ × F) {0}ᶜ u}
    (hΘ : ∀ κ ∈ normalFrames 𝓘(ℝ, E) σ θ r (J.trans (.prodAssoc ℝ _ _ _)) M a y,
      ∀ (hκ : ∀ v, P (g₀ ⟨θ y, hyU⟩) (κ v) = κ v) (hi : Injective κ),
        pairPull (fibreMap _ κ hκ) (mapsTo_fibreMap hκ hi) u Θ =
          pairPull (J : C(G₀, _ × F)) (mapsTo_equiv J) u w)
    {U : PairH ℝ V (θ '' Y)ᶜ u}
    (hU : BaseBordism.res U₀ u U = pairPull H.toTot H.mapsTo_toTot u Θ) :
    ∃ (l : F →L[ℝ] V) (s : V →L[ℝ] F), 0 < a y * frameDet M (mvfderiv 𝓘(ℝ, E) θ y) l ∧
      (∀ f, fderiv ℝ (θ ∘ r) (θ y) (l f) = 0) ∧
      (∀ v, l (s v) = v - fderiv ℝ (θ ∘ r) (θ y) v) ∧
      ∃ (B : Set V) (Ψ : C(B, (EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin q)) × F))
        (hΨ : MapsTo Ψ {v : B | v.1 ∉ θ '' Y} {0}ᶜ), IsOpen B ∧ θ y ∈ B ∧
        BaseBordism.res B u U = pairPull Ψ hΨ u w ∧
        ∀ v : B, ∀ t ∈ Icc (0 : ℝ) 1,
          (1 - t) • Ψ v + t • tubeCoord θ r D s v = 0 → v.1 ∈ θ '' Y := by
  have hx : T y = y := (hY.subset y.2).1
  obtain ⟨k, p, hk, hkN, hkj, hp⟩ := exists_normalFrame hr hθ hθi hθT hσ hsm hx D.frame_bijOn
  obtain ⟨l, hl₀, hl⟩ := exists_frameDet_pos (M := M) (F := F) ha (hθi y)
    (D := fderiv ℝ (θ ∘ r) (θ y)) (fun v ↦ (hr.exists_fderiv_eq hθ y v).imp fun _ h ↦ h.symm)
    (hr.fderiv_retr_mvfderiv hθ y) hF
  have hl₁ := right_ne_zero_of_mul hl.ne'
  have hli := injective_right_of_frameDet hl₁
  obtain ⟨s, hs⟩ := exists_factor (N := .id ℝ V - fderiv ℝ (θ ∘ r) (θ y)) hli fun v ↦
    exists_eq_of_frameDet hl₁ (hr.fderiv_retr_mvfderiv hθ y) hl₀ (by
      change fderiv ℝ (θ ∘ r) (θ y) (v - fderiv ℝ (θ ∘ r) (θ y) v) = 0
      rw [map_sub, hr.fderiv_retr_idem hθ, sub_self])
  refine ⟨l, s, hl, hl₀, hs, ?_⟩
  -- the frame of the fibre and its left inverse
  let κ := tripleFrame (J.trans (.prodAssoc ℝ _ _ _)) k l
  have hκ : κ ∈ normalFrames 𝓘(ℝ, E) σ θ r (J.trans (.prodAssoc ℝ _ _ _)) M a y :=
    ⟨k, l, rfl, hk, hkN, hl₀, hl⟩
  have hκi : Injective κ := injective_tripleFrame _ hk hli
  have hκP (v : G₀) : P (g₀ ⟨θ y, hyU⟩) (κ v) = κ v := by
    rw [hPy, normalBundle_apply]
    refine Prod.ext (hkN _) (Prod.ext (hkN _) ?_)
    change l _ - fderiv ℝ (θ ∘ r) (θ y) (l _) = l _
    rw [hl₀, sub_zero]
  let L : V × V × V →L[ℝ] (EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin q)) × F :=
    ((p ∘L .fst ℝ V (V × V)).prod (p ∘L .fst ℝ V V ∘L .snd ℝ V (V × V))).prod
      (s ∘L .snd ℝ V V ∘L .snd ℝ V (V × V))
  let π : V × V × V →L[ℝ] G₀ := (J.symm : _ →L[ℝ] G₀) ∘L L
  have hJπ (z) : J (π z) = L z := J.apply_symm_apply _
  have hπ (z) : κ (π z) = P (g₀ ⟨θ y, hyU⟩) z := by
    rw [hPy, normalBundle_apply]
    change (k (J (π z)).1.1, k (J (π z)).1.2, l (J (π z)).2) = _
    rw [hJπ]
    exact Prod.ext (hp _) (Prod.ext (hp _) (hs _))
  have hyA : θ y ∈ θ '' Y := ⟨y, y.2, rfl⟩
  obtain ⟨B, hB, f, hBo, hyB, hf, hfA, key⟩ := exists_section_germ H hP hyA hκP hκi hπ
  have hfs (v : B) : J (f v) = frameSection σ θ r η p s v := by
    rw [hf, hJπ]
    rfl
  -- the comparison with the normal coordinates
  have hS : ContDiffAt ℝ 1 (normalSection 𝓘(ℝ, E) σ θ r η) (θ y) :=
    (H.contDiffOn.contDiffAt (H.isOpen.mem_nhds hyU)).of_le (by simp)
  have hz : ∀ᶠ v in 𝓝 (θ y), frameSection σ θ r η p s v = 0 ↔ v ∈ θ '' Y := by
    filter_upwards [hBo.mem_nhds hyB] with v hv
    rw [← hfs ⟨v, hv⟩, J.map_eq_zero_iff]
    refine ⟨fun h ↦ by_contra fun h' ↦ hfA (x := ⟨v, hv⟩) h' h, fun h ↦ ?_⟩
    rw [hf, ((H.mem_iff v).1 h).2, map_zero]
  obtain ⟨W, hW, hWo, hyW⟩ := eventually_nhds_iff.1 (eventually_segment_section hr hθ hθi hθT hσ
    hsm hη hY D hS hk hp hkj hli hl₀ hs hz)
  let i : C((B ∩ W : Set V), B) := inclusionMap inter_subset_left
  let J' : C(G₀, (EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin q)) × F) := J
  have hΨ : MapsTo (J'.comp (f.comp i)) {v : (B ∩ W : Set V) | v.1 ∉ θ '' Y}
      {0}ᶜ := fun v hv h ↦ by
    have h' : J (f (i v)) = 0 := h
    exact hfA (x := i v) hv (J.map_eq_zero_iff.1 h')
  refine ⟨B ∩ W, J'.comp (f.comp i), hΨ, hBo.inter hWo, ⟨hyB, hyW⟩, ?_,
    fun v t ht h ↦ ?_⟩
  · have h₁ := key u Θ
    rw [hΘ κ hκ hκP hκi, ← hU, pairPull_inclusionMap_res] at h₁
    rw [← pairPull_inclusionMap_res (inter_subset_left : B ∩ W ⊆ B), h₁, pairPull_pairPull,
      pairPull_pairPull]
  · refine hW v v.2.2 t ht ?_
    rw [← hfs ⟨v, v.2.1⟩]
    exact h

variable (G₁) in
include G₁ in
/-- **The functional of the zero set at the classes of a point.** The functional `x ↦ ξ(x_!)` of
`θ(Y)` has on the image of `α ∈ Hᵈ(Y, Y ∖ y; ℝ)` a positive multiple of `ε` times the value of the
product of `α` and `b` in normal coordinates at `y`. -/
theorem exists_gysinFunctional_eq (hr : IsOrthogonalRetraction 𝓘(ℝ, E) T σ θ O r)
    (hθ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ θ) (hθi : ∀ x, Injective (mvfderiv 𝓘(ℝ, E) θ x))
    (hθT : ∀ x, θ (T x) = σ (θ x)) (hσ : ∀ v, σ (σ v) = v) (hsm : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ T)
    (hη : IsNormalField 𝓘(ℝ, E) T η) (hY : IsRegularZeroSet 𝓘(ℝ, E) T η Y)
    (H : IsTransverseZeroSet P U₀ g₀ Q (normalSection 𝓘(ℝ, E) σ θ r η) (θ '' Y))
    (hP : ∀ x, IsIdempotentElem (P x)) (hyU : θ y ∈ U₀)
    (hPy : P (g₀ ⟨θ y, hyU⟩) = normalBundle σ (θ ∘ r) (θ y)) (D : NormalCoordinates 𝓘(ℝ, E) T η q y)
    (hF : 0 < finrank ℝ F) (hn : finrank ℝ E = n)
    (hu : q + q + f = u) (hv : d + (q + q) = n) (hm : d + u = m) (hm' : n + f = m)
    {b : PairH ℝ (EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin q)) {0}ᶜ (q + q)}
    {g : PairH ℝ F {0}ᶜ f} {ε : ℝ} (hε : IsGermFactor X V Y hu hv hm hm' b g ε)
    {μ : ∀ x : X, PairH ℝ X {x}ᶜ n →ₗ[ℝ] ℝ} {t : PairH ℝ E {0}ᶜ n} {c : ℝ}
    (J : G₀ ≃L[ℝ] (EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin q)) × F)
    (hc : c * chartValue 𝓘(ℝ, E) (μ y) t ≠ 0) {Θ : PairH ℝ (Tot P) {z | z.vec ≠ 0} u}
    (hΘ : ∀ κ ∈ normalFrames 𝓘(ℝ, E) σ θ r (J.trans (.prodAssoc ℝ _ _ _)) M
        (fun x ↦ c * chartValue 𝓘(ℝ, E) (μ x) t) y,
      ∀ (hκ : ∀ v, P (g₀ ⟨θ y, hyU⟩) (κ v) = κ v) (hi : Injective κ),
        pairPull (fibreMap _ κ hκ) (mapsTo_fibreMap hκ hi) u Θ =
          pairPull (J : C(G₀, _ × F)) (mapsTo_equiv J) u (timesClass hu b g))
    {U : PairH ℝ V (θ '' Y)ᶜ u}
    (hU : BaseBordism.res U₀ u U = pairPull H.toTot H.mapsTo_toTot u Θ)
    {N : Set V} (hN : IsOpen N) (hAN : θ '' Y ⊆ N) (ρ : C(N, (θ '' Y : Set V)))
    (hρ : ∀ z, ρ (inclusionMap hAN z) = z) {B₀ : Set V} (hAB : θ '' Y ⊆ B₀)
    (ξ : PairH ℝ V B₀ᶜ m →ₗ[ℝ] ℝ) {μV : PairH ℝ V {θ y}ᶜ m →ₗ[ℝ] ℝ}
    (hξ : ∀ (h : B₀ᶜ ⊆ {θ y}ᶜ) a, ξ (InvolutionSignature.res h m a) = μV a)
    (hμV : chartValue 𝓘(ℝ, V) μV (pairPull (M : C(V, E × F)) (mapsTo_equiv M) m
      (timesClass hm' t g)) = c)
    (e : (θ '' Y : Set V) ≃ₜ Y) (he : ∀ z, θ (e z) = z) :
    ∃ a : ℝ, 0 < a ∧ ∀ α : PairH ℝ Y {y}ᶜ d,
      gysinFunctional H.isClosed hN hAN ρ hAB hm U ξ (absPull (e : C(_, Y)) d (toAbs _ d α)) =
        ε * (a * localValue (μ y) subset_rfl isOpen_compl_singleton D.isOpen_dom D.singleton_subset
          (D.germ hv α b)) := by
  obtain ⟨l, s, hl, hl₀, hs, B, Ψ, hΨ, hB, hyB, hUB, hseg⟩ := exists_frameSection_eq hr hθ hθi hθT
    hσ hsm hη hY H hP hyU hPy D hF J hc hΘ hU
  have hrx := hr.retr_apply y.1
  have hyA : θ y ∈ θ '' Y := ⟨y, y.2, rfl⟩
  let a₀ : (θ '' Y : Set V) := ⟨θ y, hyA⟩
  have hea : e a₀ = y := by
    have h : r (θ (e a₀)) = r (θ y) := congrArg r (he a₀)
    rw [hr.retr_apply, hr.retr_apply] at h
    exact Subtype.ext h
  have heθ (x : Y) (z : (θ '' Y : Set V)) (h : z.1 = θ x) : e z = x := by
    have h₁ : r (θ (e z)) = r (θ x) := congrArg r ((he z).trans h)
    rw [hr.retr_apply, hr.retr_apply] at h₁
    exact Subtype.ext h₁
  -- the neighbourhoods
  have hNB : ({θ y}ᶜ : Set V)ᶜ ⊆ B ∩ N := by
    rw [compl_compl, singleton_subset_iff]
    exact ⟨hyB, hAN hyA⟩
  let R : Set V := O ∩ r ⁻¹' D.dom
  have hR : IsOpen R := hr.contMDiffOn.continuousOn.isOpen_inter_preimage hr.isOpen D.isOpen_dom
  have hRB : ({θ y}ᶜ : Set V)ᶜ ⊆ B ∩ R := by
    rw [compl_compl, singleton_subset_iff]
    exact ⟨hyB, hr.apply_mem _, by rw [mem_preimage, hrx]; exact D.mem_dom⟩
  let r' : C((B ∩ R : Set V), D.dom) := ⟨fun v ↦ ⟨r v, v.2.2.2⟩,
    ((hr.contMDiffOn.continuousOn.mono fun v (hv : v ∈ B ∩ R) ↦ hv.2.1).domRestrict).subtype_mk _⟩
  have hθr : Continuous fun v : (B ∩ R : Set V) ↦ θ (r v) :=
    hθ.continuous.comp (continuous_subtype_val.comp r'.continuous)
  let w : C((B ∩ R : Set V), F) := ⟨fun v ↦ s (v - θ (r v)),
    s.continuous.comp (continuous_subtype_val.sub hθr)⟩
  let Φ : C((B ∩ R : Set V), (EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin q)) × F) :=
    (D.coordMap.comp r').prodMk w
  let Ψ₁ : C((B ∩ N : Set V), (EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin q)) × F) :=
    Ψ.comp (inclusionMap inter_subset_left)
  let ρ₂ : C((B ∩ R : Set V), (θ '' Y : Set V)) :=
    ⟨fun v ↦ ⟨θ (D.retr (r' v)), D.retr (r' v), (D.retr (r' v)).2, rfl⟩, by
      have := hθ.continuous
      fun_prop⟩
  -- the two germs in `V`
  have hΨ₁ (x : (B ∩ N : Set V)) (h : Ψ₁ x = 0) : x.1 ∈ θ '' Y :=
    by_contra fun h' ↦ hΨ (x := ⟨x, x.2.1⟩) h' h
  have hρ₂ (x : (B ∩ R : Set V)) (h : x.1 ∈ θ '' Y) : ρ₂ x = ⟨x, h⟩ := Subtype.ext (by
    obtain ⟨x', hx', hxx⟩ := h
    have h₁ : (r' x : X) = x' := (congrArg r hxx.symm).trans (hr.retr_apply x')
    change θ (D.retr (r' x)) = x
    rw [D.retr_apply _ (by rw [h₁]; exact hx')]
    exact (congrArg θ h₁).trans hxx)
  have hΦ₂ (x : (B ∩ R : Set V)) (h : Φ x = 0) : x.1 ∈ θ '' Y := by
    refine hseg ⟨x, x.2.1⟩ 1 (right_mem_Icc.2 zero_le_one) ?_
    rw [sub_self, zero_smul, zero_add, one_smul]
    exact h
  have hZ₂ : ∀ z ∈ trace (B ∩ R) {θ y}ᶜ, (D.retr.comp r') z ∈ ({y}ᶜ : Set Y) ∨
      Φ z ∈ ({0}ᶜ : Set (_ × F)) := fun z hz ↦
    (mem_or_of_retraction (y := a₀) hρ₂ hΦ₂ z hz).imp_left fun h h' ↦ h (Subtype.ext
      (congrArg (fun x : Y ↦ θ x) h'))
  obtain ⟨a, ha, key⟩ := exists_pos_localValue_tubeCoord hr hθ hn hu hv hm hm' hε D (μV := μV)
    (μ := μ y) (M := M) (t := t) (l := l) (by rw [hμV]; exact hl) hl₀ hs (hB.inter hR) hRB
    (r' := r') (fun _ ↦ rfl) (w := w) (fun _ ↦ rfl) hZ₂
  refine ⟨a, ha, fun α ↦ ?_⟩
  rw [← key α]
  have hΨ₂ (h) : BaseBordism.res (B ∩ N) u U = pairPull Ψ₁ h u (timesClass hu b g) := by
    rw [← pairPull_inclusionMap_res (inter_subset_left : B ∩ N ⊆ B), hUB, pairPull_pairPull]
  exact gysinFunctional_eq_localValue (G₁ := G₁) H.isClosed hN hAN ρ hρ e hea (hB.inter hN)
    inter_subset_right hNB hΨ₁ hΨ₂ (hB.inter hR) hRB hρ₂ hΦ₂
    (fun x hx hx' t ht h ↦ hseg ⟨x, hx.1⟩ t ht h) hm hAB ξ hξ (fun v ↦ heθ _ _ rfl) hZ₂ α

end TopComb.InvolutionInvariant
