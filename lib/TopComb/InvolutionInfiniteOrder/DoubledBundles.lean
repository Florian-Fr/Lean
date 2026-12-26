module

public import TopComb.BaseBordism.IndexVanishing
public import TopComb.InvolutionSignature.PieceForm
public import TopComb.InvolutionSignature.TubeSpaces

@[expose] public section

/-!
# The functional of the tube of a zero set, for the sum of two copies of a bundle

Let `P` be a continuous family of projections of `V` over a space `K`, of rank `r`, and let `Y ⊆ X`
be the compact set of zeros of a transverse section of the pull back of `P ⊕ P` over an open subset
`O` of a Euclidean space `X`, such that `O` is the image of the tube
`N = {(y, u, w) | |u|² + |w|² < ρ²}` over `Y`, with the section `(u, w)`.

* `TopComb.dblClass`: the class `Θ_u ⌣ Θ_w` of the total space of `P ⊕ P`, for a class `Θ` of the
  total space of `P`; `TopComb.isFibrewiseNonzero_dblClass`.
* `TopComb.exists_functional_tubeFunctional`: the functional `x ↦ ⟨π^*x ⌣ Θ_u ⌣ Θ_w, [N]⟩` on
  `Hᵈ(Y; ℝ)` is given by the Gysin homomorphism.
* `TopComb.cupIndex_tubeFunctional_eq_zero`: if `Hᵈ(K; ℝ) = 0`, `d = dim Y = 2p`, `p > 0` even, then
  the form `(x, x') ↦ ⟨π^*(x ⌣ x') ⌣ Θ_u ⌣ Θ_w, [N]⟩` on `Hᵖ(Y; ℝ)` has index zero.

These are the facts on normal bundles for the proof of Bredon, *Introduction to Compact
Transformation Groups*, Theorem VI.8.6 (p. 346).
-/

noncomputable section

open CategoryTheory MonoidalCategory Limits Set Function Topology TauCeti Module Bornology
open TopComb.FramedManifolds TopComb.BaseBordism TopComb.InvolutionSignature

attribute [local instance] MonoidalPreadditive.monoidalLinearInt

namespace TopComb

section Union

variable {k : Type} [CommRing k] {X N M : Type} [TopologicalSpace X] [TopologicalSpace N]
  [TopologicalSpace M] {p q n : ℕ}

/-- **Two descriptions of the product of relative classes** that are pulled back along two maps. -/
theorem relCup_eq_pairPull_unionCup {f₁ : C(X, N)} {f₂ : C(X, M)} {A₁ : Set N} {A₂ : Set M}
    (h₁ : IsOpen A₁) (h₂ : IsOpen A₂) {Z : Set X} (hZ : ∀ x ∈ Z, f₁ x ∈ A₁ ∨ f₂ x ∈ A₂)
    (h : p + q = n) (a : PairH k N A₁ p) (b : PairH k M A₂ q) :
    BaseBordism.relCup f₁ f₂ h₁ h₂ hZ h a b =
      pairPull (ContinuousMap.id X) (B := f₁ ⁻¹' A₁ ∪ f₂ ⁻¹' A₂) hZ n
        (unionCup (h₁.preimage f₁.continuous) (h₂.preimage f₂.continuous) h
          (pairPull f₁ (mapsTo_preimage f₁ A₁) p a) (pairPull f₂ (mapsTo_preimage f₂ A₂) q b)) := by
  refine (TopCat.singularRelativeCupPullback_apply k (λ_ (𝟙_ (ModuleCat.{0} k))).inv
    (ρ_ (𝟙_ (ModuleCat.{0} k))).hom (TopCat.ofHom f₁) (TopCat.ofHom f₂) h₁ h₂ hZ p q n h a b).trans
    ?_
  exact congrArg (pairPull (ContinuousMap.id X) (B := f₁ ⁻¹' A₁ ∪ f₂ ⁻¹' A₂) hZ n)
    (singularRelativeCup_eq_excisiveCup k _ _ (X := TopCat.of X) (f₁ ⁻¹' A₁) (f₂ ⁻¹' A₂) _ _
      (BaseBordism.isExcisiveFamily_union (h₁.preimage f₁.continuous) (h₂.preimage f₂.continuous))
      p q n h _ _)

end Union

section Doubled

variable {K V : Type} [TopologicalSpace K] [NormedAddCommGroup V] [NormedSpace ℝ V]
  (P : C(K, V →L[ℝ] V))

/-- **The sum of two copies of a family of projections**: the operators `P(x) ⊕ P(x)`. -/
def dblProj : C(K, V × V →L[ℝ] V × V) := ⟨fun x => (P x).prodMap (P x),
  (ContinuousLinearMap.prodMapL ℝ V V V V).continuous.comp (P.continuous.prodMk P.continuous)⟩

theorem dblProj_apply (x : K) (z : V × V) : dblProj P x z = (P x z.1, P x z.2) := rfl

theorem isIdempotentElem_dblProj (hP : ∀ x, IsIdempotentElem (P x)) (x : K) :
    IsIdempotentElem (dblProj P x) :=
  ContinuousLinearMap.ext fun z => Prod.ext (congrArg (fun f : V →L[ℝ] V => f z.1) (hP x))
    (congrArg (fun f : V →L[ℝ] V => f z.2) (hP x))

theorem norm_dblProj_le {C : ℝ} (hC : ∀ x, ‖P x‖ ≤ C) (x : K) : ‖dblProj P x‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans (hC x)) fun z => ?_
  rw [dblProj_apply, Prod.norm_def, max_le_iff]
  have h₀ : 0 ≤ C := (norm_nonneg _).trans (hC x)
  exact ⟨((P x).le_opNorm z.1).trans (mul_le_mul (hC x) (norm_fst_le z) (norm_nonneg _) h₀),
    ((P x).le_opNorm z.2).trans (mul_le_mul (hC x) (norm_snd_le z) (norm_nonneg _) h₀)⟩

theorem finrank_range_dblProj [FiniteDimensional ℝ V] (x : K) :
    finrank ℝ (LinearMap.range (dblProj P x : V × V →ₗ[ℝ] V × V)) =
      finrank ℝ (LinearMap.range (P x : V →ₗ[ℝ] V)) +
        finrank ℝ (LinearMap.range (P x : V →ₗ[ℝ] V)) := by
  have h : LinearMap.range (dblProj P x : V × V →ₗ[ℝ] V × V) =
      (LinearMap.range (P x : V →ₗ[ℝ] V)).prod (LinearMap.range (P x : V →ₗ[ℝ] V)) := by
    ext z
    constructor
    · rintro ⟨w, rfl⟩
      exact ⟨⟨w.1, rfl⟩, ⟨w.2, rfl⟩⟩
    · rintro ⟨⟨w, hw⟩, ⟨w', hw'⟩⟩
      exact ⟨(w, w'), Prod.ext hw hw'⟩
  rw [h, (Submodule.prodEquiv _ _).finrank_eq, finrank_prod]

variable {P}

/-- The point `(x, u)` of a point `(x, u, w)` of the sum. -/
def dblFst : C(Tot (dblProj P), Tot P) :=
  ⟨fun z => .of z.pt z.vec.1 (congrArg Prod.fst z.apply_vec), Tot.continuous_iff.2
    ⟨Tot.continuous_pt, by
      change Continuous fun z : Tot (dblProj P) => z.vec.1
      fun_prop⟩⟩

/-- The point `(x, w)` of a point `(x, u, w)` of the sum. -/
def dblSnd : C(Tot (dblProj P), Tot P) :=
  ⟨fun z => .of z.pt z.vec.2 (congrArg Prod.snd z.apply_vec), Tot.continuous_iff.2
    ⟨Tot.continuous_pt, by
      change Continuous fun z : Tot (dblProj P) => z.vec.2
      fun_prop⟩⟩

theorem dblFst_or_dblSnd (z : Tot (dblProj P)) (hz : z ∈ {z : Tot (dblProj P) | z.vec ≠ 0}) :
    dblFst z ∈ {z : Tot P | z.vec ≠ 0} ∨ dblSnd z ∈ {z : Tot P | z.vec ≠ 0} := by
  by_contra h
  rw [not_or] at h
  have h₁ : ¬¬z.vec.1 = 0 := h.1
  have h₂ : ¬¬z.vec.2 = 0 := h.2
  exact hz (Prod.ext (not_not.1 h₁) (not_not.1 h₂))

/-- **The product class** `Θ_u ⌣ Θ_w` of the total space of the sum of two copies of a bundle. -/
def dblClass {r n : ℕ} (h : r + r = n) (Θ : PairH ℝ (Tot P) {z | z.vec ≠ 0} r) :
    PairH ℝ (Tot (dblProj P)) {z | z.vec ≠ 0} n :=
  BaseBordism.relCup dblFst dblSnd isOpen_vec_ne_zero isOpen_vec_ne_zero dblFst_or_dblSnd h Θ Θ

/-- **The product class is nonzero on each fibre.** -/
theorem isFibrewiseNonzero_dblClass [FiniteDimensional ℝ V] {F F' : Type} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] [NormedAddCommGroup F'] [NormedSpace ℝ F']
    [FiniteDimensional ℝ F']
    (hr : ∀ x, finrank ℝ (LinearMap.range (P x : V →ₗ[ℝ] V)) = finrank ℝ F)
    (hP : ∀ x, IsIdempotentElem (P x)) (hF : 2 ≤ finrank ℝ F)
    (h : finrank ℝ F + finrank ℝ F = finrank ℝ F')
    {Θ : PairH ℝ (Tot P) {z | z.vec ≠ 0} (finrank ℝ F)} (hΘ : IsFibrewiseNonzero F Θ) :
    IsFibrewiseNonzero F' (dblClass h Θ) := by
  intro x ι hι hι' h₀
  let R := LinearMap.range (P x : V →ₗ[ℝ] V)
  let e₁ : F ≃L[ℝ] R := ContinuousLinearEquiv.ofFinrankEq (hr x).symm
  let ι₁ : F →L[ℝ] V := R.subtypeL.comp (e₁ : F →L[ℝ] R)
  have hι₁ (y) : P x (ι₁ y) = ι₁ y := by
    obtain ⟨z, hz⟩ := (e₁ y).2
    change P x (e₁ y : V) = (e₁ y : V)
    rw [← hz]
    exact congrArg (fun f : V →L[ℝ] V => f z) (hP x)
  have hι₁' : Injective ι₁ := Subtype.val_injective.comp e₁.injective
  let a : F' →ₗ[ℝ] R := (LinearMap.fst ℝ V V ∘ₗ (ι : F' →ₗ[ℝ] V × V)).codRestrict R
    fun y => ⟨(ι y).1, congrArg Prod.fst (hι y)⟩
  let b : F' →ₗ[ℝ] R := (LinearMap.snd ℝ V V ∘ₗ (ι : F' →ₗ[ℝ] V × V)).codRestrict R
    fun y => ⟨(ι y).2, congrArg Prod.snd (hι y)⟩
  let j₀ : F' →ₗ[ℝ] F × F := ((e₁.symm : R →ₗ[ℝ] F) ∘ₗ a).prod ((e₁.symm : R →ₗ[ℝ] F) ∘ₗ b)
  have hinj : Injective j₀ := fun y y' hy => hι' (Prod.ext
    (congrArg Subtype.val (e₁.symm.injective (congrArg Prod.fst hy : e₁.symm (a y) =
      e₁.symm (a y'))))
    (congrArg Subtype.val (e₁.symm.injective (congrArg Prod.snd hy : e₁.symm (b y) =
      e₁.symm (b y')))))
  have hdim : finrank ℝ F' = finrank ℝ (F × F) := by rw [finrank_prod, h]
  let j : F' ≃L[ℝ] F × F :=
    (LinearEquiv.ofInjectiveOfFinrankEq j₀ hinj hdim).toContinuousLinearEquiv
  have hj (y) : ι (j.symm y) = (ι₁ y.1, ι₁ y.2) := by
    obtain ⟨y, rfl⟩ := j.surjective y
    rw [j.symm_apply_apply]
    exact Prod.ext (congrArg Subtype.val (e₁.apply_symm_apply (a y))).symm
      (congrArg Subtype.val (e₁.apply_symm_apply (b y))).symm
  let J : C(F × F, F') := ⟨j.symm, j.symm.continuous⟩
  have hJ : MapsTo J {(0, 0)}ᶜ {0}ᶜ := fun y hy hy' => hy (by
    have : j.symm y = 0 := hy'
    exact (map_eq_zero_iff j.symm j.symm.injective).1 this)
  refine relCup_fst_snd_ne_zero (G := F) hF hF (hΘ x ι₁ hι₁ hι₁') (hΘ x ι₁ hι₁ hι₁') h ?_
  have h₁ := (congrArg (pairPull J hJ (finrank ℝ F')) h₀).trans (map_zero _)
  rw [pairPull_pairPull, dblClass, BaseBordism.pairPull_relCup] at h₁
  refine (BaseBordism.relCup_pairPull_left (f₁ := (ContinuousMap.fst : C(F × F, F)))
    (f₂ := ContinuousMap.snd) isOpen_compl_singleton isOpen_vec_ne_zero isOpen_compl_singleton
    (fibreMap x ι₁ hι₁) (mapsTo_fibreMap hι₁ hι₁') (forall_mem_compl_zero 0) h Θ _).trans ?_
  refine (BaseBordism.relCup_pairPull isOpen_vec_ne_zero isOpen_vec_ne_zero h Θ
    isOpen_compl_singleton (fibreMap x ι₁ hι₁) (mapsTo_fibreMap hι₁ hι₁') _ Θ).trans ?_
  refine (BaseBordism.relCup_congr _ _ (ContinuousMap.ext fun y => ?_)
    (ContinuousMap.ext fun y => ?_) _ _ h Θ Θ).trans h₁
  · exact Tot.ext rfl (congrArg Prod.fst (hj y)).symm
  · exact Tot.ext rfl (congrArg Prod.snd (hj y)).symm

end Doubled

section Tubes

variable {K V X : Type} [TopologicalSpace K] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {P : C(K, V →L[ℝ] V)}

section Pullback

variable {Y : Type} [TopologicalSpace Y] {Q : C(Y, V →L[ℝ] V)} {j : C(Y, K)} {ρ : ℝ}

/-- The map of the bundles of a map `j : Y → K` of the bases with `Q = P ∘ j`. -/
def bundleMap (j : C(Y, K)) (hj : ∀ y, P (j y) = Q y) : C(imageBundle Q, Tot P) :=
  ⟨fun z => .of (j z.1.1) z.1.2 (by rw [hj]; exact z.2), Tot.continuous_iff.2 ⟨by
    change Continuous fun z : imageBundle Q => j z.1.1
    fun_prop, by
    change Continuous fun z : imageBundle Q => z.1.2
    fun_prop⟩⟩

theorem mapsTo_bundleMap (hj : ∀ y, P (j y) = Q y) :
    MapsTo (bundleMap j hj) (imageBundleCompl Q) {z : Tot P | z.vec ≠ 0} := fun _ hz => hz

/-- The restriction of a class to the bundle over `Y`. -/
def bundlePull (j : C(Y, K)) (hj : ∀ y, P (j y) = Q y) {r : ℕ}
    (Θ : PairH ℝ (Tot P) {z | z.vec ≠ 0} r) : PairH ℝ (imageBundle Q) (imageBundleCompl Q) r :=
  pairPull (bundleMap j hj) (mapsTo_bundleMap hj) r Θ

/-- The restriction to `Y` of a class that is nonzero on each fibre. -/
theorem isNonzeroOnFibres_bundlePull {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hj : ∀ y, P (j y) = Q y) {r : ℕ} {Θ : PairH ℝ (Tot P) {z | z.vec ≠ 0} r}
    (hΘ : IsFibrewiseNonzero F Θ) : IsNonzeroOnFibres F (bundlePull j hj Θ) := by
  intro y ι h hι
  rw [bundlePull, pairPull_pairPull]
  exact hΘ (j y) ι (fun v => by rw [hj, h]) hι

/-- The map `(y, u, w) ↦ (j(y), u, w)` of the tube. -/
def tubeToTot (j : C(Y, K)) (hj : ∀ y, P (j y) = Q y) (ρ : ℝ) :
    C(doubleTube Q ρ, Tot (dblProj P)) :=
  ⟨fun z => .of (j z.1.1) z.1.2 (by
    rw [dblProj_apply, hj]
    exact Prod.ext z.2.1 z.2.2.1), Tot.continuous_iff.2 ⟨by
    change Continuous fun z : doubleTube Q ρ => j z.1.1
    fun_prop, by
    change Continuous fun z : doubleTube Q ρ => z.1.2
    fun_prop⟩⟩

theorem mapsTo_tubeToTot (hj : ∀ y, P (j y) = Q y) :
    MapsTo (tubeToTot j hj ρ) (tubeCompl Q ρ) {z : Tot (dblProj P) | z.vec ≠ 0} := by
  rintro z (hz | hz) h
  exacts [hz (congrArg Prod.fst h), hz (congrArg Prod.snd h)]

/-- **The class of the tube** is the pull back of the product class. -/
theorem pairPull_dblClass (hj : ∀ y, P (j y) = Q y) {r : ℕ}
    (Θ : PairH ℝ (Tot P) {z | z.vec ≠ 0} r) :
    pairPull (tubeToTot j hj ρ) (mapsTo_tubeToTot hj) (r + r) (dblClass rfl Θ) =
      tubeClass ρ (bundlePull j hj Θ) := by
  have h₁ : pairPull (tubeToTot j hj ρ) (mapsTo_tubeToTot hj) (r + r) (dblClass rfl Θ) =
      BaseBordism.relCup ((bundleMap j hj).comp (tubeFst Q ρ)) ((bundleMap j hj).comp (tubeSnd Q ρ))
        isOpen_vec_ne_zero isOpen_vec_ne_zero (Z := tubeCompl Q ρ) (fun _ hz => hz) rfl Θ Θ :=
    BaseBordism.pairPull_relCup isOpen_vec_ne_zero isOpen_vec_ne_zero dblFst_or_dblSnd rfl Θ
      (tubeToTot j hj ρ) (mapsTo_tubeToTot hj) Θ
  refine h₁.trans ((relCup_eq_pairPull_unionCup isOpen_vec_ne_zero isOpen_vec_ne_zero _ rfl Θ
    Θ).trans ((pairPull_id _ _ _).trans ?_))
  rw [tubeClass, bundlePull, pairPull_pairPull, pairPull_pairPull]
  rfl

end Pullback

variable [NormedAddCommGroup X] [NormedSpace ℝ X] {Y : Set X} {Q : C(Y, V →L[ℝ] V)} {j : C(Y, K)}
  {ρ : ℝ} {ι : C(doubleTube Q ρ, X)} {g : C(range ι, K)} {Q' : X → V × V →L[ℝ] V × V}
  {S : X → V × V}

omit [NormedSpace ℝ X] in
theorem mem_tubeCompl_iff (hY : ∀ p, p ∈ Y ↔ p ∈ range ι ∧ S p = 0) (hS : ∀ z, S (ι z) = z.1.2)
    (z : doubleTube Q ρ) : z ∈ tubeCompl Q ρ ↔ ι z ∈ Yᶜ := by
  rw [mem_compl_iff, hY, hS]
  constructor
  · rintro (hz | hz) h
    exacts [hz (congrArg Prod.fst h.2), hz (congrArg Prod.snd h.2)]
  · intro hz
    by_contra h
    rw [tubeCompl, mem_union, not_or] at h
    exact hz ⟨mem_range_self z, Prod.ext (not_not.1 h.1) (not_not.1 h.2)⟩

/-- **The classes of the Gysin homomorphism on the tube**: if `y = x_!` for the class `U`, then the
pull back of `y` to the tube is `π^*x ⌣ Θ_u ⌣ Θ_w`. -/
theorem pairPull_eq_cupPull_of_isGysin {n p r : ℕ} (hρ : 0 < ρ) (hj : ∀ y, P (j y) = Q y)
    (H : IsTransverseZeroSet (dblProj P) (range ι) g Q' S Y) (hι : IsOpenEmbedding ι)
    (hι₀ : ∀ (y : Y) (h : (y, (0 : V), (0 : V)) ∈ doubleTube Q ρ), ι ⟨_, h⟩ = y)
    (hg : ∀ z, g ⟨ι z, mem_range_self z⟩ = j z.1.1) (hS : ∀ z, S (ι z) = z.1.2)
    (Θ : PairH ℝ (Tot P) {z | z.vec ≠ 0} r) (h : p + (r + r) = n) {U : PairH ℝ X Yᶜ (r + r)}
    (hU : res (range ι) (r + r) U = pairPull H.toTot H.mapsTo_toTot (r + r) (dblClass rfl Θ))
    {x : AbsH ℝ Y p} {y : PairH ℝ X Yᶜ n} (hxy : IsGysin h U x y)
    (hι₃ : MapsTo ι (tubeCompl Q ρ) Yᶜ) :
    pairPull ι hι₃ n y = cupPull (tubeCompl Q ρ) (tubeProj Q ρ) h
      (tubeClass ρ (bundlePull j hj Θ)) x := by
  have h₀ (y : Y) : (y, (0 : V), (0 : V)) ∈ doubleTube Q ρ :=
    ⟨map_zero _, map_zero _, by simpa using pow_pos hρ 2⟩
  have hYι : Y ⊆ range ι := fun y hy => ⟨⟨_, h₀ ⟨y, hy⟩⟩, hι₀ ⟨y, hy⟩ _⟩
  let e : doubleTube Q ρ ≃ₜ range ι := hι.toIsEmbedding.toHomeomorph
  let ret : C(range ι, Y) := (tubeProj Q ρ).comp (e.symm : C(range ι, doubleTube Q ρ))
  have hret (z) : ret (inclusionMap hYι z) = z := by
    have h₁ : e.symm (inclusionMap hYι z) = ⟨_, h₀ z⟩ :=
      e.injective ((e.apply_symm_apply _).trans (Subtype.ext (hι₀ z _).symm))
    exact congrArg (fun z : doubleTube Q ρ => z.1.1) h₁
  let ι₀ : C(doubleTube Q ρ, range ι) := (e : C(doubleTube Q ρ, range ι))
  have hι₁ : ret.comp ι₀ = tubeProj Q ρ :=
    ContinuousMap.ext fun z => congrArg (tubeProj Q ρ) (e.symm_apply_apply z)
  have hι₂ : MapsTo ι₀ (tubeCompl Q ρ) {z : range ι | z.1 ∉ Y} := hι₃
  rw [← pairPull_dblClass hj Θ]
  have h₄ := hxy.eq_gysin H.isClosed hι.isOpen_range hYι ret hret
  have h₅ := res_gysin H.isClosed hι.isOpen_range hYι ret h U x
  rw [← h₄, hU] at h₅
  have h₆ := congrArg (pairPull ι₀ hι₂ n) h₅
  rw [pairPull_cupRel, pairPull_pairPull, absPull_absPull, hι₁] at h₆
  refine (pairPull_pairPull ι₀ hι₂ _ (mapsTo_res Y (range ι)) _ y).symm.trans (h₆.trans ?_)
  refine (cupPull_comp (ContinuousMap.id _) (tubeProj Q ρ) h _ x).symm.trans ?_
  refine congrArg (fun u => cupPull (tubeCompl Q ρ) (tubeProj Q ρ) h u x) ?_
  refine DFunLike.congr_fun (pairPull_congr (ContinuousMap.ext fun z => ?_) _ _ _) _
  exact Tot.ext (hg z) (hS z)

/-- The evaluation on the fundamental class of an open set, for equal subsets. -/
theorem endFunctional_comap_of_eq [FiniteDimensional ℝ X] {N : Type} [TopologicalSpace N]
    [T2Space N] [ChartedSpace X N] {n : ℕ} (o : HomologicalOrientation X X (n + 1))
    (hn : finrank ℝ X = n + 1) {ι : C(N, X)} (hι : IsOpenEmbedding ι) {F : Set X}
    (hF : IsCompact Fᶜ) (hFι : Fᶜ ⊆ range ι) {F₁ : Set N} (hF₁ : F₁ = ι ⁻¹' F) (hc : IsCompact F₁ᶜ)
    (hm : MapsTo ι F₁ F) (y : PairH ℝ X F (n + 1)) :
    endFunctional (o.comap hι) hn hc (pairPull ι hm _ y) = endFunctional o hn hF y := by
  subst hF₁
  exact endFunctional_comap o hn hι hF hFι hc y

/-- **The functional of the tube** `N` around `Y` is the functional `x ↦ ξ(x_!)` of the Gysin
homomorphism of the class `U ∈ H²ʳ(X, X ∖ Y; ℝ)`, for the evaluation `ξ` on the fundamental class
along a compact set `B` that contains `Y`. -/
theorem exists_functional_tubeFunctional [FiniteDimensional ℝ X]
    [ChartedSpace X (doubleTube Q ρ)] {n p r q N : ℕ} (o : HomologicalOrientation X X (n + 1))
    (hn : finrank ℝ X = n + 1) [CompactSpace Y] (hρ : 0 < ρ) (hj : ∀ y, P (j y) = Q y)
    (H : IsTransverseZeroSet (dblProj P) (range ι) g Q' S Y) (hι : IsOpenEmbedding ι)
    (hι₀ : ∀ (y : Y) (h : (y, (0 : V), (0 : V)) ∈ doubleTube Q ρ), ι ⟨_, h⟩ = y)
    (hg : ∀ z, g ⟨ι z, mem_range_self z⟩ = j z.1.1) (hS : ∀ z, S (ι z) = z.1.2)
    (Θ : PairH ℝ (Tot P) {z | z.vec ≠ 0} r) (h₂ : (p + p) + (r + r) = n + 1)
    (hq : r + r = q) (hN : n + 1 = N) (h : (p + p) + q = N) {U : PairH ℝ X Yᶜ q}
    (hU : res (range ι) q U = pairPull H.toTot H.mapsTo_toTot q (dblClass hq Θ)) {B : Set X}
    (hB : IsCompact B) (hYB : Y ⊆ B) :
    ∃ ξ : PairH ℝ X Bᶜ N →ₗ[ℝ] ℝ, ∀ x y, IsGysin h U x y →
      tubeFunctional (o.comap hι) hn hρ (bundlePull j hj Θ) h₂ x =
        ξ (pairPull (ContinuousMap.id X) (mapsTo_id_compl hYB) _ y) := by
  subst hq hN
  have hBc : IsCompact Bᶜᶜ := by rwa [compl_compl]
  have hYc : IsCompact Yᶜᶜ := by
    rw [compl_compl]
    exact isCompact_iff_compactSpace.2 inferInstance
  refine ⟨endFunctional o hn hBc, fun x y hxy => ?_⟩
  have hmem := mem_tubeCompl_iff H.mem_iff hS
  have hι₃ : MapsTo ι (tubeCompl Q ρ) Yᶜ := fun z hz => (hmem z).1 hz
  have h₃ := pairPull_eq_cupPull_of_isGysin hρ hj H hι hι₀ hg hS Θ h hU hxy hι₃
  have h₄ : Yᶜᶜ ⊆ range ι := by
    rw [compl_compl]
    exact fun y hy => ((H.mem_iff y).1 hy).1
  have h₅ : tubeFunctional (o.comap hι) hn hρ (bundlePull j hj Θ) h x =
      endFunctional (o.comap hι) hn (isCompact_compl_tubeCompl hρ) (cupPull (tubeCompl Q ρ)
        (tubeProj Q ρ) h (tubeClass ρ (bundlePull j hj Θ)) x) := rfl
  have h₆ := endFunctional_comap_of_eq o hn hι hYc h₄ (Set.ext hmem)
    (isCompact_compl_tubeCompl hρ) hι₃ y
  have h₇ := endFunctional_res_of_subset o hn hBc hYc (compl_subset_compl.2 hYB) y
  rw [h₅, ← h₃, h₆, ← h₇]
  rfl

/-- **The index of the functional of the tube** is zero if `Hᵈ(K; ℝ) = 0`, `d = 2p`, `p > 0` even.
-/
theorem cupIndex_tubeFunctional_eq_zero [FiniteDimensional ℝ X] [FiniteDimensional ℝ V]
    [ChartedSpace X (doubleTube Q ρ)] {n p : ℕ} (o : HomologicalOrientation X X (n + 1))
    (hn : finrank ℝ X = n + 1) [CompactSpace Y] (hρ : 0 < ρ) (hj : ∀ y, P (j y) = Q y)
    (H : IsTransverseZeroSet (dblProj P) (range ι) g Q' S Y) (hι : IsOpenEmbedding ι)
    (hι₀ : ∀ (y : Y) (h : (y, (0 : V), (0 : V)) ∈ doubleTube Q ρ), ι ⟨_, h⟩ = y)
    (hg : ∀ z, g ⟨ι z, mem_range_self z⟩ = j z.1.1) (hS : ∀ z, S (ι z) = z.1.2)
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (hP : ∀ x, IsIdempotentElem (P x)) {C : ℝ} (hC : ∀ x, ‖P x‖ ≤ C)
    (hr : ∀ x, finrank ℝ (LinearMap.range (P x : V →ₗ[ℝ] V)) = finrank ℝ F) (hF : 2 ≤ finrank ℝ F)
    {Θ : PairH ℝ (Tot P) {z | z.vec ≠ 0} (finrank ℝ F)} (hΘ : IsFibrewiseNonzero F Θ)
    (hp : Even p) (hp₀ : 0 < p) (hK : Subsingleton (AbsH ℝ K (p + p)))
    (h₂ : (p + p) + (finrank ℝ F + finrank ℝ F) = n + 1) :
    cupIndex rfl (tubeFunctional (o.comap hι) hn hρ (bundlePull j hj Θ) h₂) = 0 := by
  let F' := EuclideanSpace ℝ (Fin (finrank ℝ F + finrank ℝ F))
  have hF' : finrank ℝ F + finrank ℝ F = finrank ℝ F' := finrank_euclideanSpace_fin.symm
  have h : (p + p) + finrank ℝ F' = finrank ℝ X := by omega
  obtain ⟨U, hU, -⟩ := H.exists_class (dblClass hF' Θ)
  obtain ⟨R, hR⟩ := H.isCompact.isBounded.subset_closedBall 0
  obtain ⟨ξ, hξ⟩ := exists_functional_tubeFunctional o hn hρ hj H hι hι₀ hg hS Θ h₂ hF' hn.symm h hU
    (isCompact_closedBall 0 R) hR
  exact cupIndex_eq_zero_of_isGysin (F := F') H (isIdempotentElem_dblProj P hP)
    (norm_dblProj_le P hC)
    (fun x => (finrank_range_dblProj P x).trans ((congrArg₂ (· + ·) (hr x) (hr x)).trans hF'))
    (by omega) (isFibrewiseNonzero_dblClass hr hP hF hF' hΘ) hU hp hp₀ rfl hK h hR
    (convex_closedBall 0 R) Metric.isBounded_closedBall ξ _ hξ

end Tubes

section ZeroSets

variable {X K E F : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [TopologicalSpace K] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {P : C(K, E →L[ℝ] E)} {O : Set X} {g : C(O, K)} {Q : X → E →L[ℝ] E} {S : X → E} {A : Set X}

omit [FiniteDimensional ℝ E] in
/-- **The cohomology of a transverse zero set** is finite-dimensional: the zero set is a closed
manifold. -/
theorem finiteDimensional_absH_of_isTransverseZeroSet (H : IsTransverseZeroSet P O g Q S A)
    (hP : ∀ x, IsIdempotentElem (P x))
    (hr : ∀ x, finrank ℝ (LinearMap.range (P x : E →ₗ[ℝ] E)) = finrank ℝ F) (hF : 0 < finrank ℝ F)
    {Θ : PairH ℝ (Tot P) {z | z.vec ≠ 0} (finrank ℝ F)} (hΘ : IsFibrewiseNonzero F Θ) {d : ℕ}
    (hd : d + finrank ℝ F = finrank ℝ X) (q : ℕ) : FiniteDimensional ℝ (AbsH ℝ A q) := by
  have hG : finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  have T : IsTransverseSection P (finrank ℝ F) O g Q S :=
    { isOpen := H.isOpen
      idem_base := hP
      idem := fun p hp => (H.proj_eq ⟨p, hp⟩).symm ▸ hP _
      contDiffAt_proj := fun p hp => H.contDiffOn_proj.contDiffAt (H.isOpen.mem_nhds hp)
      contDiffAt := fun p hp => H.contDiffOn.contDiffAt (H.isOpen.mem_nhds hp)
      apply_eq := H.apply_eq
      dist_lt := fun p => by
        rw [H.proj_eq p, dist_self]
        exact one_half_pos
      transverse := H.transverse
      finrank_range := fun p hp => (H.proj_eq ⟨p, hp⟩).symm ▸ hr _ }
  have hT : T.toTot = H.toTot := ContinuousMap.ext fun p => Tot.ext rfl (H.apply_section p)
  have hT' : MapsTo T.toTot {p : O | p.1 ∉ A} {z : Tot P | z.vec ≠ 0} := hT ▸ H.mapsTo_toTot
  obtain ⟨U, hU, -⟩ := H.exists_class Θ
  obtain ⟨_, -⟩ := T.exists_orientation_zeros (G := EuclideanSpace ℝ (Fin d)) hΘ H.mem_iff
    (hT := hT')
    (hU.trans (DFunLike.congr_fun (pairPull_congr hT.symm _ hT' _) Θ)) rfl hF (by omega)
  have : CompactSpace A := isCompact_iff_compactSpace.1 H.isCompact
  exact finiteDimensional_absH ℝ A (EuclideanSpace ℝ (Fin d)) q

end ZeroSets

end TopComb
