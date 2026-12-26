module

public import TopComb.InvolutionInvariant.SectionValues

@[expose] public section

/-!
# The index of the zeros over a stratum without middle cohomology

Let `Y` be a closed manifold of dimension `d = 2m`, `m` even and positive, of zeros of a transverse
normal field on the stratum of codimension `q > 0` of the fixed set of an involution of an oriented
manifold `X`. If a compact neighbourhood `K` of `Y` in the stratum has `Hᵈ(K; ℝ) = 0`, then the form
`(a, b) ↦ φ(a ⌣ b)` on `Hᵐ(Y; ℝ)` has index zero, for a functional `φ` with the signs of the
orientation of `Y` (`TopComb.InvolutionInvariant.cupIndex_eq_zero_of_stratum`). The normal bundle of
the fixed set need not be orientable.
-/

noncomputable section

open Set Topology Filter Function TauCeti Module Manifold ContDiff
open TopComb.FramedManifolds TopComb.BaseBordism
open TopComb.InvolutionSignature hiding relCup res pairPull_relCup
open TopComb.NormalFieldCuts TopComb.OddFunctionTubes
open scoped InnerProductSpace

namespace TopComb.InvolutionInvariant

/-- A vector space has an orientation, as a family of functionals. -/
theorem exists_isOrientationFamily (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (hV : 0 < finrank ℝ V) :
    ∃ μ : ∀ v : V, PairH ℝ V {v}ᶜ (finrank ℝ V) →ₗ[ℝ] ℝ, IsOrientationFamily μ := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hV.ne'
  obtain ⟨o⟩ := HomologicalOrientation.nonempty_of_simplyConnectedSpace (M := V) hn
  rw [hn]
  exact ⟨pointFunctional o hn, isOrientationFamily_pointFunctional o hn⟩

/-- **The index is zero if the values of `φ` are those of a zero set** up to a common factor: `μ` is
a functional on the cohomology of `A` with the form of index zero, and `e : A ≃ Y`. -/
theorem cupIndex_eq_zero_of_factor {A Y G : Type} [TopologicalSpace A] [TopologicalSpace Y]
    [T2Space Y] [CompactSpace Y] [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    [ChartedSpace G Y] {m d : ℕ} (hG : finrank ℝ G = d) (h : m + m = d) (e : A ≃ₜ Y)
    {μ : AbsH ℝ A d →ₗ[ℝ] ℝ} (hμ : cupIndex h μ = 0) {φ : AbsH ℝ Y d →ₗ[ℝ] ℝ} {ε : ℝ} (hε : ε ≠ 0)
    (H : ∀ y : Y, ∃ a : ℝ, 0 < a ∧ ∀ α : PairH ℝ Y ({y}ᶜ : Set Y) d,
      μ (absPull (e : C(A, Y)) d (toAbs _ d α)) = ε * (a * φ (toAbs _ d α))) :
    cupIndex h φ = 0 := by
  let μ' : AbsH ℝ Y d →ₗ[ℝ] ℝ := μ ∘ₗ absPull (e : C(A, Y)) d
  have h₁ : cupIndex h μ' = 0 :=
    (cupIndex_comp_absPull h (e : C(A, Y)) (bijective_absPull_homeomorph e m) μ).trans hμ
  rcases lt_or_gt_of_ne hε with h₂ | h₂
  · have h₃ := cupIndex_eq_of_localSigns G hG h (φ := -φ) (φ' := μ') fun y ↦ by
      obtain ⟨a, ha, h₄⟩ := H y
      refine ⟨-ε * a, mul_pos (neg_pos.2 h₂) ha, fun s ↦ (h₄ s).trans ?_⟩
      rw [LinearMap.neg_apply]
      ring
    rw [cupIndex_neg, h₁] at h₃
    omega
  · rw [← h₁]
    refine (cupIndex_eq_of_localSigns G hG h fun y ↦ ?_).symm
    obtain ⟨a, ha, h₄⟩ := H y
    exact ⟨ε * a, mul_pos h₂ ha, fun s ↦ (h₄ s).trans (mul_assoc _ _ _).symm⟩

section Signs

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X] [T2Space X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {q n d : ℕ}

/-- **The signs of the induced orientation for a family of functionals**: for each `y ∈ Y` the
functional `φ` is a positive multiple of `α ↦ μ_y(ρ^*α ⌣ κ^*(Θ × Θ))`, for normal coordinates
`(ρ, κ)` at `y`. -/
def HasFamilySigns (T : X → X) (η : ∀ x : X, TangentSpace 𝓘(ℝ, E) x) {Y : Set X}
    (μ : ∀ x : X, PairH ℝ X {x}ᶜ n →ₗ[ℝ] ℝ) (h : d + (q + q) = n) (φ : AbsH ℝ Y d →ₗ[ℝ] ℝ) : Prop :=
  ∀ y : Y, ∃ (D : NormalCoordinates 𝓘(ℝ, E) T η q y)
    (Θ : PairH ℝ (EuclideanSpace ℝ (Fin q)) {0}ᶜ q) (c : ℝ), Θ ≠ 0 ∧ 0 < c ∧
      ∀ α : PairH ℝ Y ({y}ᶜ : Set Y) d,
        localValue (μ y) subset_rfl isOpen_compl_singleton D.isOpen_dom D.singleton_subset
          (D.germ h α (squareClass Θ)) = c * φ (toAbs _ d α)

end Signs

variable {E X V G₁ : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] [T2Space X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup G₁] [NormedSpace ℝ G₁] [FiniteDimensional ℝ G₁]
  {T : X → X} {σ : V →L[ℝ] V} {θ : X → V} {O : Set V} {r : V → X}
  {η : ∀ x : X, TangentSpace 𝓘(ℝ, E) x} {Y : Set X} [ChartedSpace G₁ Y] {q n d m : ℕ}

omit [FiniteDimensional ℝ E] [T2Space X] [FiniteDimensional ℝ V] [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- The image `θ(Y)` is homeomorphic to `Y`. -/
theorem exists_homeomorph_image (hr : IsOrthogonalRetraction 𝓘(ℝ, E) T σ θ O r)
    (hθ : Continuous θ) (Y : Set X) : ∃ e : (θ '' Y : Set V) ≃ₜ Y, ∀ z, θ (e z) = z := by
  have hO : θ '' Y ⊆ O := by
    rintro _ ⟨y, -, rfl⟩
    exact hr.apply_mem y
  have hrY (z : (θ '' Y : Set V)) : r z ∈ Y := by
    obtain ⟨_, y, hy, rfl⟩ := z
    change r (θ y) ∈ Y
    rwa [hr.retr_apply]
  have hz (z : (θ '' Y : Set V)) : θ (r z) = z := by
    obtain ⟨_, y, hy, rfl⟩ := z
    exact congrArg θ (hr.retr_apply y)
  exact ⟨{  toFun z := ⟨r z, hrY z⟩
            invFun y := ⟨θ y, y, y.2, rfl⟩
            left_inv z := Subtype.ext (hz z)
            right_inv y := Subtype.ext (hr.retr_apply y)
            continuous_toFun :=
              ((hr.contMDiffOn.continuousOn.mono hO).domRestrict).subtype_mk _
            continuous_invFun := (hθ.comp continuous_subtype_val).subtype_mk _ }, hz⟩

/-- A linear isomorphism maps nonzero classes to nonzero classes. -/
theorem pairPull_equiv_ne_zero {G G' : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup G'] [NormedSpace ℝ G'] (L : G ≃L[ℝ] G') {w : PairH ℝ G' {0}ᶜ n}
    (hw : w ≠ 0) : pairPull (L : C(G, G')) (mapsTo_equiv L) n w ≠ 0 := fun h ↦ hw (by
  have h₁ := congrArg (pairPull (L.symm : C(G', G)) (mapsTo_equiv L.symm) n) h
  rw [map_zero] at h₁
  exact (pairPull_symm_pairPull_self L.toHomeomorph (mapsTo_equiv L) (mapsTo_equiv L.symm) n
    w).symm.trans h₁)

omit [T2Space X] [FiniteDimensional ℝ V] in
/-- The zeros of a transverse normal field on a stratum as a zero set over a neighbourhood `K` of
these zeros in the stratum. -/
theorem exists_isTransverseZeroSet_subset (hr : IsOrthogonalRetraction 𝓘(ℝ, E) T σ θ O r)
    (hθ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ θ) (hθi : ∀ x, Injective (mvfderiv 𝓘(ℝ, E) θ x))
    (hθT : ∀ x, θ (T x) = σ (θ x)) (hσ : ∀ v, σ (σ v) = v) (hT : Involutive T)
    (hsm : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ T) (hη : IsNormalField 𝓘(ℝ, E) T η)
    (hY : IsRegularZeroSet 𝓘(ℝ, E) T η Y) (hYc : IsCompact Y) (hYq : Y ⊆ stratum 𝓘(ℝ, E) T q)
    {N₁ K : Set X} (hN₁ : IsOpen N₁) (hYN : Y ⊆ N₁)
    (hN₁Y : ∀ y ∈ zeroSet 𝓘(ℝ, E) T η ∩ stratum 𝓘(ℝ, E) T q, y ∈ N₁ → y ∈ Y)
    (hNK : N₁ ∩ stratum 𝓘(ℝ, E) T q ⊆ K) (s : C(K, stratum 𝓘(ℝ, E) T q))
    (hs : ∀ x, (s x : X) = x) :
    ∃ (U₁ : Set V) (g₀ : C(U₁, K)) (Q : V → V × V × V →L[ℝ] V × V × V),
      IsTransverseZeroSet ((stratumProj hr hθ q).comp s) U₁ g₀ Q (normalSection 𝓘(ℝ, E) σ θ r η)
        (θ '' Y) ∧ ∀ (y : Y) (h : θ y ∈ U₁), (g₀ ⟨θ y, h⟩ : X) = y := by
  let U₀ : Set V := (O ∩ average σ ⁻¹' O) ∩ (fun v ↦ r (average σ v)) ⁻¹' N₁
  have hU₀ : IsOpen U₀ := ContinuousOn.isOpen_inter_preimage (hr.contMDiffOn.continuousOn.comp
    (average σ).continuous.continuousOn fun v hv ↦ hv.2)
    (hr.isOpen.inter (hr.isOpen.preimage (average σ).continuous)) hN₁
  have hθσ (x) (hx : T x = x) : average σ (θ x) = θ x := average_of_eq (by rw [← hθT, hx])
  have hbase (x) (hx : T x = x) : r (average σ (θ x)) = x := by rw [hθσ x hx, hr.retr_apply]
  have hYU : θ '' Y ⊆ U₀ := by
    rintro _ ⟨y, hy, rfl⟩
    have h := (hYq hy).1
    refine ⟨⟨hr.apply_mem y, ?_⟩, ?_⟩
    · rw [mem_preimage, hθσ y h]
      exact hr.apply_mem y
    · rw [mem_preimage, hbase y h]
      exact hYN hy
  obtain ⟨U₁, hU₁, g₁, hg₁, H₁⟩ := exists_isTransverseZeroSet hr hθ hθi hθT hσ hT hsm hη
    hY.isTransverse q hYc (fun y hy ↦ ⟨hY.subset hy, hYq hy⟩) hU₀ hYU fun y hy hyU ↦
      hN₁Y y hy (by
        have h := hyU.2
        rwa [mem_preimage, hbase y hy.2.1] at h)
  let g₀ : C(U₁, K) := ⟨fun v ↦ ⟨g₁ v, hNK ⟨by rw [hg₁]; exact (hU₁ v.2).2, (g₁ v).2⟩⟩, by fun_prop⟩
  refine ⟨U₁, g₀, _, { H₁ with proj_eq := fun p ↦ (H₁.proj_eq p).trans ?_ }, fun y h ↦
    (hg₁ ⟨θ y, h⟩).trans (hbase y (hYq y.2).1)⟩
  exact congrArg (stratumProj hr hθ q) (Subtype.ext (hs (g₀ p)).symm)

/-- **The class of the bundle** `ν ⊕ ν ⊕ η` over a subset of a stratum, for the orientation by
positive frames `(k, k, l)`. -/
theorem exists_bundleClass {F G₀ : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [NormedAddCommGroup G₀] [InnerProductSpace ℝ G₀]
    [FiniteDimensional ℝ G₀] {K : Type} [TopologicalSpace K]
    (hr : IsOrthogonalRetraction 𝓘(ℝ, E) T σ θ O r)
    (hθ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ θ) (hθi : ∀ x, Injective (mvfderiv 𝓘(ℝ, E) θ x))
    (hθT : ∀ x, θ (T x) = σ (θ x)) (hσ : ∀ v, σ (σ v) = v)
    (hsm : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ T) (s : C(K, stratum 𝓘(ℝ, E) T q))
    (hF : 0 < finrank ℝ F) (hEF : finrank ℝ E + finrank ℝ F = finrank ℝ V)
    (J : G₀ ≃L[ℝ] EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin q) × F) (M : V ≃L[ℝ] E × F)
    {μ : ∀ x : X, PairH ℝ X {x}ᶜ n →ₗ[ℝ] ℝ} (hμ : IsOrientationFamily μ) {c : ℝ} (hc : c ≠ 0)
    {t : PairH ℝ E {0}ᶜ n} (ht : t ≠ 0) {w : PairH ℝ G₀ {0}ᶜ (finrank ℝ G₀)} (hw : w ≠ 0) :
    let P := (stratumProj hr hθ q).comp s
    (∀ x, IsIdempotentElem (P x)) ∧
    (∀ x, finrank ℝ (P x : V × V × V →ₗ[ℝ] V × V × V).range = finrank ℝ G₀) ∧
    ∃ Θ : PairH ℝ (Tot P) {z | z.vec ≠ 0} (finrank ℝ G₀), IsFibrewiseNonzero G₀ Θ ∧
      ∀ x, ∀ κ ∈ normalFrames 𝓘(ℝ, E) σ θ r J M (fun x ↦ c * chartValue 𝓘(ℝ, E) (μ x) t) (s x),
        ∀ (hκ : ∀ v, P x (κ v) = κ v) (hi : Injective κ),
          pairPull (fibreMap _ κ hκ) (mapsTo_fibreMap hκ hi) _ Θ = w := by
  intro P
  have hR : finrank ℝ (EuclideanSpace ℝ (Fin q)) = q := finrank_euclideanSpace_fin
  have hPos := isFrameOrientation_normalFrames hr hθ hθi hθT hσ hsm hR hF J M hμ hc ht s
  have hP (x) : IsIdempotentElem (P x) := ContinuousLinearMap.ext fun z ↦
    hr.normalBundle_idem hθ hθT hσ (s x).2.1 z
  have hG₀ : finrank ℝ G₀ = q + (q + finrank ℝ F) := by
    rw [J.toLinearEquiv.finrank_eq, finrank_prod, finrank_prod, hR]
  have hPr (x) : finrank ℝ (P x : V × V × V →ₗ[ℝ] V × V × V).range = finrank ℝ G₀ := by
    have h := hr.finrank_range_normalBundle hθ hθT hσ hsm hθi (s x).2.1
    have h' := (s x).2.2
    change finrank ℝ (normalBundle σ (θ ∘ r) (θ (s x)) : V × V × V →ₗ[ℝ] V × V × V).range = _
    omega
  obtain ⟨Θ, hΘ⟩ := hPos.exists_class hP hPr w
  exact ⟨hP, hPr, Θ, hPos.isFibrewiseNonzero hPr hw hΘ, fun x κ hκ _ _ ↦ hΘ x κ hκ⟩

/-- A Euclidean space has a nonzero class in its dimension. -/
theorem exists_class_ne_zero (G : Type) [NormedAddCommGroup G] [NormedSpace ℝ G]
    [FiniteDimensional ℝ G] {n : ℕ} (hn : finrank ℝ G = n) : ∃ t : PairH ℝ G {0}ᶜ n, t ≠ 0 := by
  subst hn
  exact (exists_generator G).imp fun _ h ↦ h.1

/-- **The index of the zeros over a stratum without middle cohomology**, for an embedding `θ` of `X`
with an orthogonal retraction. -/
theorem cupIndex_eq_zero_of_retraction (hr : IsOrthogonalRetraction 𝓘(ℝ, E) T σ θ O r)
    (hθ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ θ) (hθi : ∀ x, Injective (mvfderiv 𝓘(ℝ, E) θ x))
    (hθT : ∀ x, θ (T x) = σ (θ x)) (hσ : ∀ v, σ (σ v) = v)
    (hσi : ∀ a b, ⟪σ a, σ b⟫_ℝ = ⟪a, b⟫_ℝ) (hT : Involutive T)
    (hsm : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ T) (hη : IsNormalField 𝓘(ℝ, E) T η)
    (hY : IsRegularZeroSet 𝓘(ℝ, E) T η Y) (hYc : IsCompact Y) (hYq : Y ⊆ stratum 𝓘(ℝ, E) T q)
    {N₁ K : Set X} (hN₁ : IsOpen N₁) (hYN : Y ⊆ N₁)
    (hN₁Y : ∀ y ∈ zeroSet 𝓘(ℝ, E) T η ∩ stratum 𝓘(ℝ, E) T q, y ∈ N₁ → y ∈ Y)
    (hK : K ⊆ stratum 𝓘(ℝ, E) T q) (hNK : N₁ ∩ stratum 𝓘(ℝ, E) T q ⊆ K)
    (hKd : Subsingleton (AbsH ℝ K d)) (hE : finrank ℝ E = n) (hV : n + 2 ≤ finrank ℝ V)
    (hG : finrank ℝ G₁ = d) (hq : 2 ≤ q) (hv : d + (q + q) = n) (hm : Even m) (hm₀ : 0 < m)
    (hmd : m + m = d) {μ : ∀ x : X, PairH ℝ X {x}ᶜ n →ₗ[ℝ] ℝ} (hμ : IsOrientationFamily μ)
    {φ : AbsH ℝ Y d →ₗ[ℝ] ℝ} (hφ : HasFamilySigns T η μ hv φ) : cupIndex hmd φ = 0 := by
  let s : C(K, stratum 𝓘(ℝ, E) T q) := ⟨fun x ↦ ⟨x, hK x.2⟩, by fun_prop⟩
  obtain ⟨U₁, g₀, Q, H, hg₀⟩ := exists_isTransverseZeroSet_subset hr hθ hθi hθT hσ hT hsm hη hY hYc
    hYq hN₁ hYN hN₁Y hNK s fun _ ↦ rfl
  -- the classes of the Euclidean spaces
  let f := finrank ℝ V - n
  let F := EuclideanSpace ℝ (Fin f)
  let R := EuclideanSpace ℝ (Fin q)
  let G₀ := EuclideanSpace ℝ (Fin (q + q + f))
  have hF : finrank ℝ F = f := finrank_euclideanSpace_fin
  have hR : finrank ℝ R = q := finrank_euclideanSpace_fin
  have hG₀ : finrank ℝ G₀ = q + q + f := finrank_euclideanSpace_fin
  have hRR : finrank ℝ (R × R) = q + q := by rw [finrank_prod, hR]
  have hf : 2 ≤ f := by omega
  have hd : 2 ≤ d := by omega
  obtain ⟨J⟩ : Nonempty (G₀ ≃L[ℝ] (R × R) × F) :=
    ⟨ContinuousLinearEquiv.ofFinrankEq (by rw [finrank_prod, hRR, hG₀, hF])⟩
  obtain ⟨M⟩ : Nonempty (V ≃L[ℝ] E × F) :=
    ⟨ContinuousLinearEquiv.ofFinrankEq (by rw [finrank_prod, hE, hF]; omega)⟩
  obtain ⟨Θ₀, hΘ₀⟩ := exists_class_ne_zero R hR
  obtain ⟨g, hg⟩ := exists_class_ne_zero F hF
  obtain ⟨t, ht⟩ := exists_class_ne_zero E hE
  have hu : q + q + f = finrank ℝ G₀ := hG₀.symm
  have hm' : n + f = finrank ℝ V := by omega
  have hmu : d + finrank ℝ G₀ = finrank ℝ V := by omega
  have hb : squareClass Θ₀ ≠ 0 := timesClass_ne_zero hR hR hq hq rfl hΘ₀ hΘ₀
  obtain ⟨ε, hε₀, hε⟩ := exists_germ_assoc (X := X) (V := V) (Y := Y) hG hRR hF hd
    (by omega) hf hu hv hmu hm' hb hg
  -- the orientations
  obtain ⟨μV, hμV⟩ := exists_isOrientationFamily V (by omega)
  let Λ := pairPull (M : C(V, E × F)) (mapsTo_equiv M) _ (timesClass hm' t g)
  let c := chartValue 𝓘(ℝ, V) (μV 0) Λ
  have hc : c ≠ 0 := chartValue_ne_zero BoundarylessManifold.isInteriorPoint (hμV.ne_zero 0)
    (pairPull_equiv_ne_zero M (timesClass_ne_zero hE hF (by omega) hf hm' ht hg))
  obtain ⟨hP, hPr, Θ, hΘF, hΘ⟩ := exists_bundleClass (F := F) (G₀ := G₀) hr hθ hθi hθT hσ hsm s
    (by omega) (by omega) (J.trans (.prodAssoc ℝ R R F)) M hμ hc ht
    (pairPull_equiv_ne_zero J (timesClass_ne_zero hRR hF (by omega) hf hu hb hg))
  obtain ⟨U, hU, -⟩ := H.exists_class Θ
  -- the functional of the zero set
  have hYc' : IsCompact (θ '' Y) := hYc.image hθ.continuous
  obtain ⟨B, hB, hYB⟩ : ∃ B : ℝ, 0 < B ∧ θ '' Y ⊆ Metric.closedBall 0 B :=
    (hYc'.isBounded.subset_closedBall_lt 0 0).imp fun _ h ↦ h
  obtain ⟨ξ, hξ⟩ := hμV.exists_isCompact _ (isCompact_closedBall (0 : V) B)
  obtain ⟨e, he⟩ := exists_homeomorph_image hr hθ.continuous Y
  have : CompactSpace Y := isCompact_iff_compactSpace.1 hYc
  rcases Y.eq_empty_or_nonempty with rfl | ⟨y₀, hy₀⟩
  · exact (cupIndex_eq_of_localSigns G₁ hG hmd fun y ↦ y.2.elim).trans (cupIndex_zero hmd)
  let _ : ChartedSpace Y (θ '' Y : Set V) :=
    have : Nonempty (θ '' Y : Set V) := ⟨⟨θ y₀, y₀, hy₀, rfl⟩⟩
    e.isOpenEmbedding.singletonChartedSpace
  let _ : ChartedSpace G₁ (θ '' Y : Set V) := ChartedSpace.comp G₁ Y (θ '' Y : Set V)
  obtain ⟨N, hN, hYN', ρ, -, hρ⟩ := exists_retraction (G := G₁) H.isClosed isOpen_univ
    (subset_univ _)
  have h₀ := cupIndex_eq_zero_of_subsingleton_cohomology H hP
    (fun x ↦ hr.norm_normalBundle_le hθ hθT hσ hσi (s x).2.1) hPr (by omega) hΘF hU hm hm₀ hmd hKd
    hmu hN hYN' ρ hρ hYB (convex_closedBall 0 B) Metric.isBounded_closedBall ξ
  refine cupIndex_eq_zero_of_factor hG hmd e h₀ hε₀ fun y ↦ ?_
  have hyU : θ y ∈ U₁ := H.subset ⟨y, y.2, rfl⟩
  have hsy : (s (g₀ ⟨θ y, hyU⟩) : X) = y := hg₀ y hyU
  obtain ⟨D, Θ₁, c₁, hΘ₁, hc₁, hD⟩ := hφ y
  obtain ⟨c₂, hc₂, h₂⟩ := exists_squareClass_eq hΘ₁ hΘ₀
  obtain ⟨a, ha, key⟩ := exists_gysinFunctional_eq G₁ hr hθ hθi hθT hσ hsm hη hY H hP hyU
    (congrArg (fun x ↦ normalBundle σ (θ ∘ r) (θ x)) hsy) D (by omega) hE hu hv hmu hm' hε J
    (mul_ne_zero hc (chartValue_ne_zero BoundarylessManifold.isInteriorPoint (hμ.ne_zero y) ht))
    (fun κ hκ ↦ hΘ _ κ (hsy.symm ▸ hκ)) hU hN hYN' ρ hρ hYB ξ
    (fun h a ↦ hξ (θ y) (hYB ⟨y, y.2, rfl⟩) a) (chartValue_eq_chartValue hμV _ _ Λ) e he
  refine ⟨a * (c₂ * c₁), by positivity, fun α ↦ (key α).trans ?_⟩
  have h₃ : D.germ hv α (squareClass Θ₀) = c₂ • D.germ hv α (squareClass Θ₁) := by
    rw [h₂]
    exact map_smul _ _ _
  rw [h₃, map_smul, hD, smul_eq_mul]
  ring

end TopComb.InvolutionInvariant
