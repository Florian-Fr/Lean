module

public import TopComb.FiniteOrder.SumIndex
public import TopComb.CircleBoundaryIndex.CollapseCohomology
public import TopComb.CircleBoundaryIndex.DoubleIndex

@[expose] public section

/-!
# The two orientations of a summand

Let `M # N` be formed with balls `e₁ : E → M` and `e₂ : E → N`, where `N` is closed, connected and
oriented. If the ball `e₂` is replaced by its composition with a reflection, then the orientation of
the summand `N` changes: a functional `ν` on the top cohomology of `(M # N, A)` which restricts to a
given functional of `(M, A)` induces a multiple of `±[N]` on the cohomology of `N`, and the two
signs belong to the two balls. The multiple is not zero if the functional of `(M, A)` detects the
local classes at the centre of the ball `e₁`.

* `TopComb.FiniteOrder.IsGoodPoint`: points at which a functional detects the local classes;
* `TopComb.FiniteOrder.pairPull_reflection`: a reflection acts by `-1` on `Hᵐ(E, E ∖ 0)`;
* `TopComb.FiniteOrder.exists_ball_index`: both signs of the index of `N` are realized.
-/

noncomputable section

open Set Function Topology TauCeti Module TopologicalSpace Metric OnePoint
open TopComb.FramedManifolds TauCeti.ConnectedSum TopComb.Cech TopComb.SimplexCochains

open scoped Manifold ContDiff

namespace TopComb.FiniteOrder

section Reflection

/-- A class of `Hⁿ⁺¹(X, A; k)` whose image in `Hⁿ⁺¹(X; k)` vanishes is represented by the coboundary
of a cochain of `X`. -/
theorem exists_relRepresents_coboundary {k : Type} [Field k] {X : Type} [TopologicalSpace X]
    {A : Set X} {n : ℕ} (a : PairH k X A (n + 1)) (ha : toAbs A (n + 1) a = 0) :
    ∃ γ : Sing (TopCat.of X) n → k,
      RelRepresents (k := k) (M := ModuleCat.of k k) (coboundary γ) a := by
  obtain ⟨γ, hγ, -⟩ := exists_primitive (U := univ) a (0 : PairH k X univ (n + 1))
    (by rw [ha, map_zero, add_zero])
  refine ⟨fun σ ↦ γ (push (TopCat.ofHom (.id X)) σ), ?_⟩
  have h1 := hγ X A (.id X) (fun x hx ↦ hx) fun x ↦ mem_univ _
  have h2 : pairPull (k := k) (.id X) (A := A) (B := A) (fun x hx ↦ hx) (n + 1) a = a :=
    pairPull_id _ _ a
  exact h2 ▸ h1

variable {q : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin (q + 2))

/-- **A reflection acts by** `-1` on the cohomology of `(E, E ∖ 0)`. -/
theorem pairPull_reflection {k : Type} [Field k] {v : 𝔼} (hv : v ≠ 0) (ρ : C(𝔼, 𝔼))
    (hρ : ∀ x, ρ x = (ℝ ∙ v)ᗮ.reflection x) (hm : MapsTo ρ {0}ᶜ {0}ᶜ)
    (a : PairH k 𝔼 {0}ᶜ (q + 2)) : pairPull ρ hm (q + 2) a = -a := by
  let S : Set 𝔼 := sphere 0 1
  let eS : ContinuousMap.HomotopyEquiv S (univ \ {0} : Set 𝔼) :=
    (starConvex_univ (0 : 𝔼)).sphereHomotopyEquiv one_pos (subset_univ _)
  let hS : (univ \ {0} : Set 𝔼) ≃ₜ ({0}ᶜ : Set 𝔼) := .setCongr (compl_eq_univ_sdiff {0}).symm
  let i : C(S, ({0}ᶜ : Set 𝔼)) := (eS.trans hS.toHomotopyEquiv).toFun
  let r : C(({0}ᶜ : Set 𝔼), S) := (eS.trans hS.toHomotopyEquiv).invFun
  have hiv : ∀ x : S, (i x : 𝔼) = x :=
    (starConvex_univ (0 : 𝔼)).coe_sphereHomotopyEquiv_apply one_pos (subset_univ _)
  have hr : r.comp i = .id S := ContinuousMap.ext fun x ↦ Subtype.ext <| by
    refine ((starConvex_univ (0 : 𝔼)).coe_sphereHomotopyEquiv_symm_apply one_pos (subset_univ _)
      (eS x)).trans ?_
    have hx : ‖(x : 𝔼)‖ = 1 := mem_sphere_zero_iff_norm.1 x.2
    have hx' : (eS x : 𝔼) = x := hiv x
    simp [hx, hx']
  have hi : Injective (absPull (k := k) i (q + 1)) :=
    (bijective_absPull_of_homotopyEquiv (eS.trans hS.toHomotopyEquiv) (q + 1)).1
  let θ : C(S, S) := ⟨fun x ↦ ⟨ρ x, by
    rw [hρ]
    exact mem_sphere_zero_iff_norm.2 (((ℝ ∙ v)ᗮ.reflection.norm_map _).trans
      (mem_sphere_zero_iff_norm.1 x.2))⟩, by fun_prop⟩
  -- the class is the coboundary of a cochain
  have hE : ContractibleSpace 𝔼 := inferInstance
  have h0 : Subsingleton (AbsH k 𝔼 (q + 2)) :=
    subsingleton_cohomologyGroup_of_contractible k (TopCat.of 𝔼) (by omega)
  obtain ⟨γ', hγ'⟩ := exists_relRepresents_coboundary a (Subsingleton.elim _ _)
  refine eq_neg_of_add_eq_zero_right ?_
  refine (Module.forall_dual_apply_eq_zero_iff k _).1 fun ν ↦ ?_
  obtain ⟨w, hw, hw'⟩ := exists_boundaryValue ν i r hr hi θ (absPull_reflection hv θ fun y ↦ hρ y)
  have h1 := hw γ' a hγ'
  have h2 := (hw.comp_pairPull ρ hm) γ' a hγ'
  have h3 : ρ.comp ((⟨Subtype.val, continuous_subtype_val⟩ : C(({0}ᶜ : Set 𝔼), 𝔼)).comp i) =
      ((⟨Subtype.val, continuous_subtype_val⟩ : C(({0}ᶜ : Set 𝔼), 𝔼)).comp i).comp θ :=
    ContinuousMap.ext fun x ↦ (congrArg ρ (hiv x)).trans (hiv (θ x)).symm
  rw [h3] at h2
  rw [map_add]
  refine (congrArg₂ (· + ·) h1 h2).trans (hw' _ ?_)
  exact isCocycle_push_of_mem hγ' _ fun s ↦ (i s).2

end Reflection

section Sphere

variable {k : Type} [Field k] {E : Type} [NormedAddCommGroup E]

theorem mapsTo_openCollapse {M : Type} {e : E → M} (h : Injective e) :
    MapsTo (openCollapse e) {e 0}ᶜ {((0 : E) : OnePoint E)}ᶜ := fun _ hy hy' ↦
  hy ((openCollapse_eq_zero_iff h).1 hy')

omit [NormedAddCommGroup E] in
theorem mapsTo_openCollapse_range {M : Type} {e : E → M} (h : Injective e) :
    MapsTo (openCollapse e) (range e) {(∞ : OnePoint E)}ᶜ := by
  rintro _ ⟨v, rfl⟩ h'
  rw [openCollapse_apply h] at h'
  exact OnePoint.coe_ne_infty _ h'

/-- The collapse onto a ball around `x` induces isomorphisms of the local cohomology groups. -/
theorem bijective_pairPull_openCollapse {M : Type} [TopologicalSpace M] [T2Space M] {e : E → M}
    (h : IsOpenEmbedding e) (n : ℕ) :
    Bijective (pairPull (k := k) (⟨openCollapse e, continuous_openCollapse h⟩ : C(M, OnePoint E))
      (mapsTo_openCollapse h.injective) n) := by
  let f : C(E, M) := ⟨e, h.continuous⟩
  let g : C(M, OnePoint E) := ⟨openCollapse e, continuous_openCollapse h⟩
  have hf : ∀ v, f v ∈ ({e 0}ᶜ : Set M) ↔ v ∈ ({0}ᶜ : Set E) := fun v ↦
    not_congr (h.injective.eq_iff (a := v) (b := 0))
  have hc : g.comp f = ⟨(↑), OnePoint.continuous_coe⟩ :=
    ContinuousMap.ext fun v ↦ openCollapse_apply h.injective v
  have hcm : ∀ v : E, (v : OnePoint E) ∈ ({((0 : E) : OnePoint E)}ᶜ : Set (OnePoint E)) ↔
      v ∈ ({0}ᶜ : Set E) := fun v ↦ not_congr OnePoint.coe_eq_coe
  refine bijective_pairPull_of_comp_left (f := f) (A := {0}ᶜ) (fun v hv ↦ (hf v).2 hv)
    (mapsTo_openCollapse h.injective) n ?_ ?_
  · refine bijective_pairPull_of_union h isOpen_compl_singleton (fun z ↦ ?_) hf n
    exact (em (z = e 0)).imp (fun hz ↦ ⟨0, hz.symm⟩) id
  · rw [pairPull_congr hc _ fun v hv ↦ (hcm v).2 hv]
    refine bijective_pairPull_of_union OnePoint.isOpenEmbedding_coe isOpen_compl_singleton
      (fun z ↦ ?_) hcm n
    exact (em (z = ((0 : E) : OnePoint E))).imp (fun hz ↦ ⟨0, hz.symm⟩) id

theorem mapsTo_sphereInversion [InnerProductSpace ℝ E] [ProperSpace E] :
    MapsTo (sphereInversion E) {((0 : E) : OnePoint E)}ᶜ {(∞ : OnePoint E)}ᶜ := fun z hz h ↦ by
  refine hz ((sphereInversion E).injective (Eq.trans h ?_))
  exact inversionFun_zero.symm

variable {q : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin (q + 2))

theorem bijective_pairPull_sphereInversion (n : ℕ) :
    Bijective (pairPull (k := k) (sphereInversion 𝔼 : C(OnePoint 𝔼, OnePoint 𝔼))
      mapsTo_sphereInversion n) := by
  refine bijective_pairPull_of_union (e := (sphereInversion 𝔼 : C(OnePoint 𝔼, OnePoint 𝔼)))
    (sphereInversion 𝔼).isOpenEmbedding isOpen_compl_singleton
    (fun z ↦ .inl ((sphereInversion 𝔼).surjective z)) (fun z ↦ not_congr ?_) n
  refine Iff.trans ?_ ((sphereInversion 𝔼).injective.eq_iff (b := ((0 : 𝔼) : OnePoint 𝔼)))
  exact (congrArg (sphereInversion 𝔼 z = ·) inversionFun_zero.symm).to_iff

/-- The classes of the sphere `E ∪ {∞}` come from classes that vanish near `0`. -/
theorem bijective_toAbs_compl_infty :
    Bijective (toAbs (k := k) ({(∞ : OnePoint 𝔼)}ᶜ) (q + 2)) := by
  have h : ∀ {i : ℕ}, 0 < i → Subsingleton (AbsH k ({(∞ : OnePoint 𝔼)}ᶜ : Set (OnePoint 𝔼)) i) :=
    fun hi ↦ subsingleton_absH_of_range OnePoint.isOpenEmbedding_coe.isEmbedding
      (OnePoint.compl_infty).symm (subsingleton_absH_ball hi)
  exact bijective_toAbs (i := q + 1) rfl (h (by omega)) (h (by omega))

theorem bijective_toAbs_compl_zero :
    Bijective (toAbs (k := k) ({((0 : 𝔼) : OnePoint 𝔼)}ᶜ) (q + 2)) := by
  have hr : range (sphereInversion 𝔼 ∘ ((↑) : 𝔼 → OnePoint 𝔼)) =
      {((0 : 𝔼) : OnePoint 𝔼)}ᶜ := by
    rw [range_comp, ← OnePoint.compl_infty, image_compl_eq (sphereInversion 𝔼).bijective,
      image_singleton]
    exact congrArg (fun z ↦ ({z}ᶜ : Set (OnePoint 𝔼))) inversionFun_infty
  have h : ∀ {i : ℕ}, 0 < i →
      Subsingleton (AbsH k ({((0 : 𝔼) : OnePoint 𝔼)}ᶜ : Set (OnePoint 𝔼)) i) := fun hi ↦
    subsingleton_absH_of_range ((sphereInversion 𝔼).isEmbedding.comp
      OnePoint.isOpenEmbedding_coe.isEmbedding) hr (subsingleton_absH_ball hi)
  exact bijective_toAbs (i := q + 1) rfl (h (by omega)) (h (by omega))

/-- **A reflection acts by** `-1` on the top cohomology of the sphere `E ∪ {∞}`. -/
theorem absPull_onePoint_reflection {v : 𝔼} (hv : v ≠ 0) (a : AbsH k (OnePoint 𝔼) (q + 2)) :
    absPull ((ℝ ∙ v)ᗮ.reflection.toHomeomorph.onePointCongr : C(OnePoint 𝔼, OnePoint 𝔼))
      (q + 2) a = -a := by
  let r : 𝔼 ≃ₜ 𝔼 := (ℝ ∙ v)ᗮ.reflection.toHomeomorph
  let R : C(OnePoint 𝔼, OnePoint 𝔼) := r.onePointCongr
  let ι : C(𝔼, OnePoint 𝔼) := ⟨(↑), OnePoint.continuous_coe⟩
  have hr0 : r 0 = 0 := (ℝ ∙ v)ᗮ.reflection.map_zero
  obtain ⟨η, rfl⟩ := bijective_toAbs_compl_zero.2 a
  have hι : ∀ v : 𝔼, ι v ∈ ({((0 : 𝔼) : OnePoint 𝔼)}ᶜ : Set (OnePoint 𝔼)) ↔ v ∈ ({0}ᶜ : Set 𝔼) :=
    fun v ↦ not_congr OnePoint.coe_eq_coe
  have hιm : MapsTo ι {0}ᶜ {((0 : 𝔼) : OnePoint 𝔼)}ᶜ := fun v hv ↦ (hι v).2 hv
  have hb : Bijective (pairPull (k := k) ι hιm (q + 2)) :=
    bijective_pairPull_of_union OnePoint.isOpenEmbedding_coe isOpen_compl_singleton
      (fun z ↦ (em (z = ((0 : 𝔼) : OnePoint 𝔼))).imp (fun hz ↦ ⟨0, hz.symm⟩) id) hι _
  have hrm : MapsTo (r : C(𝔼, 𝔼)) {0}ᶜ {0}ᶜ := fun x hx h ↦ hx (r.injective (h.trans hr0.symm))
  have hR0 : R ((0 : 𝔼) : OnePoint 𝔼) = ((0 : 𝔼) : OnePoint 𝔼) :=
    congrArg ((↑) : 𝔼 → OnePoint 𝔼) hr0
  have hRm : MapsTo R {((0 : 𝔼) : OnePoint 𝔼)}ᶜ {((0 : 𝔼) : OnePoint 𝔼)}ᶜ := fun x hx h ↦
    hx (r.onePointCongr.injective (h.trans hR0.symm))
  have h1 : pairPull R hRm (q + 2) η = -η := by
    refine hb.1 ?_
    have h2 : R.comp ι = ι.comp (r : C(𝔼, 𝔼)) := ContinuousMap.ext fun x ↦ rfl
    have h3 := pairPull_pairPull ι hιm R hRm (q + 2) η
    have h4 := pairPull_pairPull (r : C(𝔼, 𝔼)) hrm ι hιm (q + 2) η
    rw [map_neg, h3, pairPull_congr h2 _ (hιm.comp hrm), ← h4]
    exact pairPull_reflection hv _ (fun x ↦ rfl) hrm _
  have h5 := toAbs_pairPull R hRm (q + 2) η
  rw [h1, map_neg] at h5
  exact h5.symm

end Sphere

section Good

variable {X : Type} [TopologicalSpace X] {n : ℕ}

/-- **Good points** of a functional `ν` on `Hⁿ(X, A; ℝ)`: points `x` outside of `A` such that `ν` is
not zero on the images of the nonzero elements of `Hⁿ(X, X ∖ x; ℝ)`. -/
def IsGoodPoint (A : Set X) (ν : PairH ℝ X A n →ₗ[ℝ] ℝ) (x : X) : Prop :=
  ∃ h : A ⊆ {x}ᶜ, ∀ α : PairH ℝ X {x}ᶜ n, α ≠ 0 → ν (restrictPair h n α) ≠ 0

end Good

section Values

variable {E M N : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
  [TopologicalSpace M] [T2Space M] [TopologicalSpace N] [T2Space N] {e₁ : E → M} {e₂ : E → N}
  {k : Type} [CommRing k] {n : ℕ}

/-- The collapse onto a ball, as a continuous map. -/
def ballCollapse (h : IsOpenEmbedding e₁) : C(M, OnePoint E) :=
  ⟨openCollapse e₁, continuous_openCollapse h⟩

omit [InnerProductSpace ℝ E] [ProperSpace E] in
theorem mapsTo_ballCollapse (h : IsOpenEmbedding e₁) :
    MapsTo (ballCollapse h) {e₁ 0}ᶜ {((0 : E) : OnePoint E)}ᶜ := mapsTo_openCollapse h.injective

omit [InnerProductSpace ℝ E] [ProperSpace E] in
theorem mapsTo_ballCollapse_range (h : IsOpenEmbedding e₂) :
    MapsTo (ballCollapse h) (range e₂) {(∞ : OnePoint E)}ᶜ := mapsTo_openCollapse_range h.injective

/-- The classes of `N`, relative to the ball `e₂(E)`, which come from the sphere `E ∪ {∞}`. -/
def rightClass (h₂ : IsOpenEmbedding e₂) (n : ℕ) :
    PairH k (OnePoint E) {(∞ : OnePoint E)}ᶜ n →ₗ[k] PairH k N (range e₂) n :=
  pairPull (ballCollapse h₂) (mapsTo_ballCollapse_range h₂) n

/-- The local classes of `M` at the centre of the ball `e₁(E)` which come from the sphere `E ∪ {∞}`,
by way of the inversion. -/
def leftClass (h₁ : IsOpenEmbedding e₁) (n : ℕ) :
    PairH k (OnePoint E) {(∞ : OnePoint E)}ᶜ n →ₗ[k] PairH k M {e₁ 0}ᶜ n :=
  pairPull (ballCollapse h₁) (mapsTo_ballCollapse h₁) n ∘ₗ
    pairPull (sphereInversion E : C(OnePoint E, OnePoint E)) mapsTo_sphereInversion n

/-- The classes that come from the sphere `E ∪ {∞}`, computed on both summands of `M # N`. -/
theorem pairPull_rightClass (h₁ : IsOpenEmbedding e₁) (h₂ : IsOpenEmbedding e₂) {A : Set M}
    (hd : MapsTo (collapseRight h₁ h₂) (collapseLeft h₁ h₂ ⁻¹' A) (range e₂))
    (hA : A ⊆ {e₁ 0}ᶜ) (η : PairH k (OnePoint E) {(∞ : OnePoint E)}ᶜ n) :
    pairPull (collapseRight h₁ h₂) hd n (rightClass h₂ n η) =
      pairPull (collapseLeft h₁ h₂) (mapsTo_preimage _ A) n
        (restrictPair hA n (leftClass h₁ n η)) := by
  have h3 : (ballCollapse h₂).comp (collapseRight h₁ h₂) =
      (sphereInversion E : C(OnePoint E, OnePoint E)).comp
        ((ballCollapse h₁).comp (collapseLeft h₁ h₂)) :=
    ContinuousMap.ext fun z ↦ openCollapse_collapseRight h₁ h₂ z
  have m₁ : MapsTo ((ballCollapse h₁).comp (collapseLeft h₁ h₂)) (collapseLeft h₁ h₂ ⁻¹' A)
      {((0 : E) : OnePoint E)}ᶜ := fun z hz ↦ mapsTo_ballCollapse h₁ (hA hz)
  have h4 := pairPull_pairPull (collapseRight h₁ h₂) hd (ballCollapse h₂)
    (mapsTo_ballCollapse_range h₂) n η
  have h5 := pairPull_restrictPair hA (mapsTo_preimage (collapseLeft h₁ h₂) A) n
    (leftClass h₁ n η)
  have h6 := pairPull_pairPull (collapseLeft h₁ h₂)
    ((mapsTo_preimage (collapseLeft h₁ h₂) A).mono_right hA) (ballCollapse h₁)
    (mapsTo_ballCollapse h₁) n
    (pairPull (k := k) (sphereInversion E : C(OnePoint E, OnePoint E)) mapsTo_sphereInversion n η)
  have h7 := pairPull_pairPull _ m₁ (sphereInversion E : C(OnePoint E, OnePoint E))
    mapsTo_sphereInversion n η
  refine h4.trans (Eq.trans ?_ (h7.symm.trans (h6.symm.trans h5.symm)))
  exact LinearMap.congr_fun (pairPull_congr h3 _ _ _) η

end Values

section Sign

variable {q : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin (q + 2))

variable {M N : Type} [TopologicalSpace M] [T2Space M] [TopologicalSpace N] [T2Space N]
  {e₁ : EuclideanSpace ℝ (Fin (q + 2)) → M} {e₂ : EuclideanSpace ℝ (Fin (q + 2)) → N} {A : Set M}

variable [CompactSpace N] [ConnectedSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin (q + 2))) N]

/-- **Both signs are realized.** Let `ν₀` be a functional on `Hᵈ(M, A; ℝ)`, `d = dim M`, for which
the centre of the ball `e₁` is a good point, and let `σ = ±1`. After the ball `e₂` in the closed
oriented manifold `N` has been composed with a linear isometry, each functional `ν` on the
cohomology of `(M # N, A)` that restricts to `ν₀` induces a functional on the cohomology of `N` with
the index `σ τ(N)`. -/
theorem exists_ball_index (h₁ : IsOpenEmbedding e₁) (h₂ : IsOpenEmbedding e₂)
    (hd : Disjoint A (range e₁)) {ν₀ : PairH ℝ M A (q + 2) →ₗ[ℝ] ℝ}
    (hg : IsGoodPoint A ν₀ (e₁ 0)) (O : HomologicalOrientation N 𝔼 (q + 2))
    (hn : finrank ℝ 𝔼 = q + 2) {k : ℕ} (hk : k + k = q + 2) (hk₁ : 1 < k) {σ : ℤ}
    (hσ : σ = 1 ∨ σ = -1) :
    ∃ r : 𝔼 ≃ₗᵢ[ℝ] 𝔼, ∀ (h₂' : IsOpenEmbedding (e₂ ∘ r))
      (ν : PairH ℝ (ConnectedSum e₁ (e₂ ∘ r)) (collapseLeft h₁ h₂' ⁻¹' A) (q + 2) →ₗ[ℝ] ℝ),
      ν ∘ₗ pairPull (collapseLeft h₁ h₂') (mapsTo_preimage _ A) (q + 2) = ν₀ →
      pairIndex (range (e₂ ∘ r)) hk (ν ∘ₗ pairPull (collapseRight h₁ h₂')
        (mapsTo_collapseRight h₁ h₂' hd) (q + 2)) = σ * cupIndex hk (topEval O hn) := by
  obtain ⟨hA, hg⟩ := hg
  -- a nonzero class of the sphere
  obtain ⟨a, ha⟩ : ∃ a : AbsH ℝ (OnePoint 𝔼) (q + 2), a ≠ 0 := by
    have h := finrank_absH_onePoint (k := ℝ) hn
    have := Module.nontrivial_of_finrank_pos (h ▸ one_pos)
    exact exists_ne 0
  obtain ⟨η, rfl⟩ := bijective_toAbs_compl_infty.2 a
  have hη : η ≠ 0 := fun h ↦ ha (by rw [h, map_zero])
  let r₀ : ℝ := ν₀ (restrictPair hA (q + 2)
    (leftClass h₁ (q + 2) η))
  have hr₀ : r₀ ≠ 0 := by
    refine hg _ fun h ↦ hη ?_
    refine (bijective_pairPull_sphereInversion (q + 2)).1 ?_
    rw [map_zero]
    exact (bijective_pairPull_openCollapse h₁ (q + 2)).1 (h.trans (map_zero _).symm)
  let t : ∀ e : 𝔼 → N, IsOpenEmbedding e → ℝ := fun e he ↦ topEval O hn
    (absPull (ballCollapse he) (q + 2)
      (toAbs _ (q + 2) η))
  have ht : t e₂ h₂ ≠ 0 := by
    have hN : ¬Subsingleton (AbsH ℝ N (q + 2)) := fun h ↦ by
      obtain ⟨x, hx⟩ := (bijective_topEval (k := ℝ) O hn).2 1
      rw [Subsingleton.elim x 0, map_zero] at hx
      exact zero_ne_one hx
    intro h
    refine ha (injective_absPull_collapse (k := ℝ) 𝓘(ℝ, 𝔼) hn (by omega) h₂ hN ?_)
    exact ((bijective_topEval (k := ℝ) O hn).1 (h.trans (map_zero _).symm)).trans (map_zero _).symm
  -- the index for a ball with the sign of `r₀ t` equal to `σ`
  have key : ∀ (e : 𝔼 → N) (he : IsOpenEmbedding e), 0 < (σ : ℝ) * (r₀ * t e he) →
      ∀ ν : PairH ℝ (ConnectedSum e₁ e) (collapseLeft h₁ he ⁻¹' A) (q + 2) →ₗ[ℝ] ℝ,
      ν ∘ₗ pairPull (collapseLeft h₁ he) (mapsTo_preimage _ A) (q + 2) = ν₀ →
      pairIndex (range e) hk (ν ∘ₗ pairPull (collapseRight h₁ he)
        (mapsTo_collapseRight h₁ he hd) (q + 2)) = σ * cupIndex hk (topEval O hn) := by
    intro e he hpos ν hν
    have vb : ∀ {i : ℕ}, 0 < i → Subsingleton (AbsH ℝ (range e) i) := fun hi ↦
      subsingleton_absH_of_range he.isEmbedding rfl (subsingleton_absH_ball hi)
    have b₁ : Bijective (toAbs (k := ℝ) (range e) (q + 2)) :=
      bijective_toAbs (i := q + 1) rfl (vb (by omega)) (vb (by omega))
    have b₂ : Bijective (toAbs (k := ℝ) (range e) k) :=
      bijective_toAbs (i := k - 1) (by omega) (vb (by omega)) (vb (by omega))
    let φ := ν ∘ₗ pairPull (collapseRight h₁ he) (mapsTo_collapseRight h₁ he hd) (q + 2)
    let T := LinearEquiv.ofBijective _ b₁
    have hT : topEval (k := ℝ) O hn ≠ 0 := fun h ↦ ht (by
      change topEval O hn _ = 0
      rw [h]
      rfl)
    obtain ⟨c, hc⟩ := exists_eq_smul O hn hT (φ ∘ₗ T.symm.toLinearMap)
    have hφ : φ = (c • topEval O hn) ∘ₗ toAbs (range e) (q + 2) := by
      rw [← hc]
      refine LinearMap.ext fun x ↦ congrArg φ ?_
      exact (T.symm_apply_apply x).symm
    have hcr : c * t e he = r₀ := by
      have h1 := congrArg ν (pairPull_rightClass h₁ he (mapsTo_collapseRight h₁ he hd) hA η)
      have h2 : φ (rightClass he (q + 2) η) = c * t e he := by
        rw [hφ]
        change c * topEval O hn _ = _
        exact congrArg (c * topEval O hn ·) (toAbs_pairPull _ _ _ η)
      refine h2.symm.trans (h1.trans ?_)
      exact LinearMap.congr_fun hν _
    change pairIndex (range e) hk φ = _
    rw [hφ, pairIndex_comp_toAbs hk b₂]
    rw [← hcr] at hpos
    have hpos' : 0 < (σ * c) * (t e he * t e he) := by linarith
    have hc' : 0 < (σ : ℝ) * c := not_le.1 fun h ↦
      absurd hpos' (not_lt.2 (mul_nonpos_of_nonpos_of_nonneg h (mul_self_nonneg _)))
    rcases hσ with rfl | rfl
    · rw [cupIndex_smul_of_pos hk _ (by simpa using hc'), one_mul]
    · have h3 : c • topEval (k := ℝ) O hn = -((-c) • topEval O hn) :=
        LinearMap.ext fun x ↦ by simp
      rw [h3, cupIndex_neg, cupIndex_smul_of_pos hk _ (by simpa using hc'), neg_one_mul]
  have hσ' : (σ : ℝ) ≠ 0 := by rcases hσ with rfl | rfl <;> simp
  have hne : (σ : ℝ) * (r₀ * t e₂ h₂) ≠ 0 := mul_ne_zero hσ' (mul_ne_zero hr₀ ht)
  rcases hne.lt_or_gt with hlt | hgt
  · obtain ⟨v, hv⟩ : ∃ v : 𝔼, v ≠ 0 := exists_ne 0
    refine ⟨(ℝ ∙ v)ᗮ.reflection, fun h₂' ↦ key _ h₂' ?_⟩
    have h1 : t _ h₂' = -t e₂ h₂ := by
      have h2 : ballCollapse h₂' =
          ((ℝ ∙ v)ᗮ.reflection.toHomeomorph.onePointCongr : C(OnePoint 𝔼, OnePoint 𝔼)).comp
            (ballCollapse h₂) :=
        ContinuousMap.ext fun y ↦ openCollapse_comp_eq h₂.injective h₂'.injective injective_id
          (ℝ ∙ v)ᗮ.reflection.toHomeomorph
          (fun x ↦ congrArg e₂ ((ℝ ∙ v)ᗮ.reflection_reflection x)) y
      change topEval O hn (absPull _ _ _) = -topEval O hn (absPull (ballCollapse h₂) _ _)
      rw [h2, ← absPull_absPull, absPull_onePoint_reflection hv, map_neg, map_neg]
    rw [h1]
    linarith
  · exact ⟨.refl ℝ 𝔼, fun h₂' ↦ key _ h₂' hgt⟩

end Sign

end TopComb.FiniteOrder
