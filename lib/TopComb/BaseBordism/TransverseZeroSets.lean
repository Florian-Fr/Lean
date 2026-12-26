module

public import TopComb.BaseBordism.Copies
public import TopComb.BaseBordism.LinearProducts

@[expose] public section

/-!
# Zero sets of transverse sections, and the sum with a trivial bundle

Let `P` be a continuous family of projections over a space `K`, `O` an open subset of a normed
space `X`, `g : O → K` a map such that `P ∘ g` is smooth, and let `S` be a smooth section of the
bundle of the ranges of `P ∘ g` that is transverse to zero, with a compact set `A` of zeros
(`TopComb.BaseBordism.IsTransverseZeroSet`).

For a normed space `V` the set `A × 0 ⊆ X × V` is the zero set of the section `(S, v)` of the sum
of the bundle and the trivial bundle with the fibre `V`. If `Θ` is a class of the total space of `P`
and the nonzero vectors that is nonzero on each fibre, and `w ∈ Hˢ(V, V ∖ 0)` is a generator, then
`Θ × w` is such a class for the sum (`TopComb.BaseBordism.isFibrewiseNonzero_stabClass`), and the
functionals `x ↦ ξ(x_!)` of the two zero sets are the same
(`TopComb.BaseBordism.exists_functional_stabilize`).
-/

noncomputable section

open Set Function Topology TauCeti Module Filter
open TopComb.FramedManifolds
open scoped ContDiff

namespace TopComb.BaseBordism

/-- **Transverse zero sets**: `A` is the compact set of the zeros of a smooth section `S` over the
open set `O` of the bundle of the ranges of the projections `Q(p) = P(g(p))`, and `S` is transverse
to zero. -/
structure IsTransverseZeroSet {X K E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [TopologicalSpace K] [NormedAddCommGroup E] [NormedSpace ℝ E] (P : C(K, E →L[ℝ] E)) (O : Set X)
    (g : C(O, K)) (Q : X → E →L[ℝ] E) (S : X → E) (A : Set X) : Prop where
  isOpen : IsOpen O
  contDiffOn_proj : ContDiffOn ℝ ∞ Q O
  proj_eq : ∀ p : O, Q p = P (g p)
  contDiffOn : ContDiffOn ℝ ∞ S O
  apply_eq : ∀ p ∈ O, Q p (S p) = S p
  transverse : ∀ p ∈ O, S p = 0 → ∀ z, ∃ ξ, Q p (fderiv ℝ S p ξ) = Q p z
  mem_iff : ∀ p, p ∈ A ↔ p ∈ O ∧ S p = 0
  isCompact : IsCompact A

namespace IsTransverseZeroSet

variable {X K E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [TopologicalSpace K] [NormedAddCommGroup E] [NormedSpace ℝ E] {P : C(K, E →L[ℝ] E)} {O : Set X}
  {g : C(O, K)} {Q : X → E →L[ℝ] E} {S : X → E} {A : Set X} (H : IsTransverseZeroSet P O g Q S A)
include H

theorem subset : A ⊆ O := fun p hp => ((H.mem_iff p).1 hp).1

theorem isClosed : IsClosed A := H.isCompact.isClosed

theorem continuous_section : Continuous fun p : O => S p :=
  continuousOn_iff_continuous_domRestrict.1 H.contDiffOn.continuousOn

theorem apply_section (p : O) : P (g p) (S p) = S p := by
  rw [← H.proj_eq]
  exact H.apply_eq p p.2

/-- The map `p ↦ (g(p), S(p))` to the total space. -/
def toTot : C(O, Tot P) :=
  ⟨fun p => .of (g p) (S p) (H.apply_section p), Tot.continuous_iff.2
    ⟨g.continuous, H.continuous_section⟩⟩

theorem mapsTo_toTot : MapsTo H.toTot {p : O | p.1 ∉ A} {z : Tot P | z.vec ≠ 0} :=
  fun p hp h₀ => hp ((H.mem_iff p).2 ⟨p.2, h₀⟩)

end IsTransverseZeroSet

theorem isOpen_vec_ne_zero {K E : Type} [TopologicalSpace K] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {P : C(K, E →L[ℝ] E)} : IsOpen {z : Tot P | z.vec ≠ 0} :=
  isOpen_ne_fun Tot.continuous_vec continuous_const

section Stabilize

variable {K E V : Type} [TopologicalSpace K] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] (P : C(K, E →L[ℝ] E))

/-- The sum of an operator with the identity of `V`, as a function of the operator. -/
def sumId (E V : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V]
    [NormedSpace ℝ V] (f : E →L[ℝ] E) : E × V →L[ℝ] E × V := f.prodMap (.id ℝ V)

@[simp] theorem sumId_apply (f : E →L[ℝ] E) (z : E × V) : sumId E V f z = (f z.1, z.2) := rfl

theorem contDiff_sumId : ContDiff ℝ ∞ (sumId E V) :=
  (ContinuousLinearMap.prodMapL ℝ E E V V).contDiff.comp
    ((contDiff_id (E := E →L[ℝ] E)).prodMk (contDiff_const (c := ContinuousLinearMap.id ℝ V)))

variable (V) in
/-- **The sum with a trivial bundle**: the projections `P(x) ⊕ 1` of `E × V`. -/
def stabProj : C(K, E × V →L[ℝ] E × V) := ⟨fun x => sumId E V (P x),
  (contDiff_sumId (E := E) (V := V)).continuous.comp P.continuous⟩

theorem stabProj_apply (x : K) (z : E × V) : stabProj V P x z = (P x z.1, z.2) := rfl

theorem isIdempotentElem_stabProj (hP : ∀ x, IsIdempotentElem (P x)) (x : K) :
    IsIdempotentElem (stabProj V P x) :=
  ContinuousLinearMap.ext fun z =>
    Prod.ext (congrArg (fun f : E →L[ℝ] E => f z.1) (hP x)) rfl

theorem norm_stabProj_le {C : ℝ} (hC : ∀ x, ‖P x‖ ≤ C) (x : K) : ‖stabProj V P x‖ ≤ max C 1 :=
  ContinuousLinearMap.opNorm_le_bound _ (le_max_of_le_right zero_le_one) fun z => by
    rw [stabProj_apply, Prod.norm_def, max_le_iff]
    constructor
    · exact ((P x).le_opNorm z.1).trans (mul_le_mul ((hC x).trans (le_max_left _ _))
        (norm_fst_le z) (norm_nonneg _) (le_max_of_le_right zero_le_one))
    · exact (norm_snd_le z).trans (le_mul_of_one_le_left (norm_nonneg _) (le_max_right _ _))

theorem finrank_range_stabProj [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] (x : K) :
    finrank ℝ (LinearMap.range (stabProj V P x : E × V →ₗ[ℝ] E × V)) =
      finrank ℝ (LinearMap.range (P x : E →ₗ[ℝ] E)) + finrank ℝ V := by
  have h : LinearMap.range (stabProj V P x : E × V →ₗ[ℝ] E × V) =
      (LinearMap.range (P x : E →ₗ[ℝ] E)).prod ⊤ := by
    ext z
    constructor
    · rintro ⟨w, rfl⟩
      exact ⟨⟨w.1, rfl⟩, trivial⟩
    · rintro ⟨⟨w, hw⟩, -⟩
      exact ⟨(w, z.2), Prod.ext hw rfl⟩
  rw [h, (Submodule.prodEquiv (LinearMap.range (P x : E →ₗ[ℝ] E)) (⊤ : Submodule ℝ V)).finrank_eq,
    finrank_prod, finrank_top]

variable {P}

/-- The projection of the total space of the sum to the total space of the first summand. -/
def totFst : C(Tot (stabProj V P), Tot P) :=
  ⟨fun z => .of z.pt z.vec.1 (congrArg Prod.fst z.apply_vec), Tot.continuous_iff.2
    ⟨Tot.continuous_pt, continuous_fst.comp Tot.continuous_vec⟩⟩

/-- The second component of the vectors of the sum. -/
def totSnd : C(Tot (stabProj V P), V) := ⟨fun z => z.vec.2, continuous_snd.comp Tot.continuous_vec⟩

theorem totFst_or_totSnd (z : Tot (stabProj V P)) (hz : z ∈ {z : Tot (stabProj V P) | z.vec ≠ 0}) :
    totFst z ∈ {z : Tot P | z.vec ≠ 0} ∨ totSnd z ∈ ({0}ᶜ : Set V) := by
  by_contra h
  push Not at h
  exact hz (Prod.ext (not_not.1 h.1) (not_not.1 h.2))

/-- **The product class** `Θ × w` of the total space of the sum. -/
def stabClass {r s n : ℕ} (h : r + s = n) (Θ : PairH ℝ (Tot P) {z | z.vec ≠ 0} r)
    (w : PairH ℝ V {0}ᶜ s) : PairH ℝ (Tot (stabProj V P)) {z | z.vec ≠ 0} n :=
  relCup totFst totSnd isOpen_vec_ne_zero isOpen_compl_singleton totFst_or_totSnd h Θ w

/-- **The product class is nonzero on each fibre.** -/
theorem isFibrewiseNonzero_stabClass [FiniteDimensional ℝ E] [FiniteDimensional ℝ V]
    {F F' : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
    (hr : ∀ x, finrank ℝ (LinearMap.range (P x : E →ₗ[ℝ] E)) = finrank ℝ F)
    (hP : ∀ x, IsIdempotentElem (P x)) (hF : 2 ≤ finrank ℝ F) (hV : 2 ≤ finrank ℝ V)
    (h : finrank ℝ F + finrank ℝ V = finrank ℝ F')
    {Θ : PairH ℝ (Tot P) {z | z.vec ≠ 0} (finrank ℝ F)} (hΘ : IsFibrewiseNonzero F Θ)
    {w : PairH ℝ V {0}ᶜ (finrank ℝ V)} (hw : w ≠ 0) : IsFibrewiseNonzero F' (stabClass h Θ w) := by
  intro x ι hι hι' h₀
  -- a frame of the first summand
  let R := LinearMap.range (P x : E →ₗ[ℝ] E)
  let e₁ : F ≃L[ℝ] R := ContinuousLinearEquiv.ofFinrankEq (hr x).symm
  let ι₁ : F →L[ℝ] E := R.subtypeL.comp (e₁ : F →L[ℝ] R)
  have hι₁ (y) : P x (ι₁ y) = ι₁ y := by
    obtain ⟨z, hz⟩ := (e₁ y).2
    change P x (e₁ y : E) = (e₁ y : E)
    rw [← hz]
    exact congrArg (fun f : E →L[ℝ] E => f z) (hP x)
  have hι₁' : Injective ι₁ := Subtype.val_injective.comp e₁.injective
  -- the frame of the sum in the coordinates of the two summands
  let a : F' →ₗ[ℝ] R := (LinearMap.fst ℝ E V ∘ₗ (ι : F' →ₗ[ℝ] E × V)).codRestrict R
    fun y => ⟨(ι y).1, congrArg Prod.fst (hι y)⟩
  let j₀ : F' →ₗ[ℝ] F × V := ((e₁.symm : R →ₗ[ℝ] F) ∘ₗ a).prod
    (LinearMap.snd ℝ E V ∘ₗ (ι : F' →ₗ[ℝ] E × V))
  have hinj : Injective j₀ := fun y y' hy => hι' (Prod.ext
    (congrArg Subtype.val (e₁.symm.injective (congrArg Prod.fst hy : e₁.symm (a y) =
      e₁.symm (a y'))))
    (congrArg (fun z : F × V => z.2) hy))
  have hdim : finrank ℝ F' = finrank ℝ (F × V) := by rw [finrank_prod, h]
  let j : F' ≃L[ℝ] F × V :=
    (LinearEquiv.ofInjectiveOfFinrankEq j₀ hinj hdim).toContinuousLinearEquiv
  have hj (y) : ι (j.symm y) = (ι₁ y.1, y.2) := by
    obtain ⟨y, rfl⟩ := j.surjective y
    rw [j.symm_apply_apply]
    refine Prod.ext ?_ rfl
    exact (congrArg Subtype.val (e₁.apply_symm_apply (a y))).symm
  let J : C(F × V, F') := ⟨j.symm, j.symm.continuous⟩
  have hJ : MapsTo J {(0, 0)}ᶜ {0}ᶜ := fun y hy hy' => hy (by
    have : j.symm y = 0 := hy'
    exact (map_eq_zero_iff j.symm j.symm.injective).1 this)
  refine relCup_fst_snd_ne_zero (G := F) hF hV (hΘ x ι₁ hι₁ hι₁') hw h ?_
  have h₁ := (congrArg (pairPull J hJ (finrank ℝ F')) h₀).trans (map_zero _)
  rw [pairPull_pairPull, stabClass, pairPull_relCup] at h₁
  refine (relCup_pairPull_left (f₁ := (ContinuousMap.fst : C(F × V, F))) (f₂ := ContinuousMap.snd)
    isOpen_compl_singleton isOpen_vec_ne_zero isOpen_compl_singleton (fibreMap x ι₁ hι₁)
    (mapsTo_fibreMap hι₁ hι₁') (forall_mem_compl_zero 0) h Θ w).trans ?_
  refine (relCup_congr _ _ (ContinuousMap.ext fun y => ?_) (ContinuousMap.ext fun y => ?_)
    _ _ h Θ w).trans h₁
  · exact Tot.ext rfl (congrArg Prod.fst (hj y)).symm
  · exact (congrArg Prod.snd (hj y)).symm

end Stabilize

section ZeroSets

variable {X K E V : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [TopologicalSpace K] [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V]
  [NormedSpace ℝ V] {P : C(K, E →L[ℝ] E)} {O : Set X}
  {g : C(O, K)} {Q : X → E →L[ℝ] E} {S : X → E} {A : Set X}

variable (V) in
/-- The projection of the part of `X × V` over a subset of `X`. -/
def overFst (O : Set X) : C((Prod.fst ⁻¹' O : Set (X × V)), O) :=
  ⟨fun z => ⟨z.1.1, z.2⟩, by fun_prop⟩

/-- **The zero set `A × 0`** of the section `(S, v)` of the sum with a trivial bundle. -/
theorem IsTransverseZeroSet.stabilize (H : IsTransverseZeroSet P O g Q S A) :
    IsTransverseZeroSet (stabProj V P) (Prod.fst ⁻¹' O) (g.comp (overFst V O))
      (fun z => sumId E V (Q z.1)) (fun z => (S z.1, z.2)) (A ×ˢ {0}) where
  isOpen := H.isOpen.preimage continuous_fst
  contDiffOn_proj := (contDiff_sumId (E := E) (V := V)).comp_contDiffOn
    (H.contDiffOn_proj.comp contDiffOn_fst fun _ h => h)
  proj_eq p := congrArg (sumId E V) (H.proj_eq ⟨p.1.1, p.2⟩)
  contDiffOn := (H.contDiffOn.comp contDiffOn_fst fun _ h => h).prodMk contDiffOn_snd
  apply_eq p hp := Prod.ext (H.apply_eq p.1 hp) rfl
  transverse p hp h z := by
    obtain ⟨ξ, hξ⟩ := H.transverse p.1 hp (congrArg Prod.fst h) z.1
    refine ⟨(ξ, z.2), ?_⟩
    have h₁ : HasFDerivAt S (fderiv ℝ S p.1) p.1 :=
      ((H.contDiffOn.contDiffAt (H.isOpen.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
    have h₂ := (h₁.comp p hasFDerivAt_fst).prodMk (hasFDerivAt_snd (𝕜 := ℝ) (p := p))
    have h₃ : fderiv ℝ (fun z : X × V => (S z.1, z.2)) p (ξ, z.2) = (fderiv ℝ S p.1 ξ, z.2) :=
      congrArg (fun f : X × V →L[ℝ] E × V => f (ξ, z.2)) h₂.fderiv
    rw [h₃]
    exact Prod.ext hξ rfl
  mem_iff p := by
    refine (and_congr_left' (H.mem_iff p.1)).trans ⟨fun h => ⟨h.1.1, Prod.ext h.1.2 h.2⟩, fun h =>
      ⟨⟨h.1, congrArg Prod.fst h.2⟩, congrArg Prod.snd h.2⟩⟩
  isCompact := H.isCompact.prod isCompact_singleton

variable {r s n d q : ℕ}

theorem mem_or_mem_of_notMem_prod {X V : Type} [Zero V] (A : Set X) (z : X × V)
    (hz : z ∈ (A ×ˢ {(0 : V)})ᶜ) :
    z.1 ∈ Aᶜ ∨ z.2 ∈ ({0}ᶜ : Set V) := by
  by_contra h
  push Not at h
  exact hz ⟨not_not.1 h.1, not_not.1 h.2⟩

/-- **The product** `z × w ∈ Hⁿ(X × V, X × V ∖ A × 0)` of `z ∈ Hʳ(X, X ∖ A)` and
`w ∈ Hˢ(V, V ∖ 0)`. -/
def timesFibre (hA : IsClosed A) (h : r + s = n) (w : PairH ℝ V {0}ᶜ s) :
    PairH ℝ X Aᶜ r →ₗ[ℝ] PairH ℝ (X × V) (A ×ˢ {0})ᶜ n :=
  (relCup ContinuousMap.fst ContinuousMap.snd hA.isOpen_compl isOpen_compl_singleton
    (mem_or_mem_of_notMem_prod A) h).flip w

omit [NormedSpace ℝ X] [NormedSpace ℝ V] in
theorem overFst_or (A E : Set X) (z : (Prod.fst ⁻¹' E : Set (X × V)))
    (hz : z ∈ {z : (Prod.fst ⁻¹' E : Set (X × V)) | z.1 ∉ A ×ˢ {(0 : V)}}) :
    overFst V E z ∈ {x : E | x.1 ∉ A} ∨ (ContinuousMap.snd.comp (inclMap (Prod.fst ⁻¹' E))) z ∈
      ({0}ᶜ : Set V) := mem_or_mem_of_notMem_prod A z.1 hz

omit [NormedSpace ℝ X] in
theorem isOpen_notMem (hA : IsClosed A) (E : Set X) : IsOpen {x : E | x.1 ∉ A} :=
  hA.isOpen_compl.preimage continuous_subtype_val

omit [NormedSpace ℝ X] [NormedSpace ℝ V] in
/-- The restriction of a product to the part over a subset of `X`. -/
theorem res_timesFibre (hA : IsClosed A) (h : r + s = n) (w : PairH ℝ V {0}ᶜ s) (E : Set X)
    (z : PairH ℝ X Aᶜ r) : res (Prod.fst ⁻¹' E) n (timesFibre hA h w z) =
      relCup (overFst V E) (ContinuousMap.snd.comp (inclMap (Prod.fst ⁻¹' E))) (isOpen_notMem hA E)
        isOpen_compl_singleton (overFst_or A E) h (res E r z) w := by
  refine (pairPull_relCup hA.isOpen_compl isOpen_compl_singleton (mem_or_mem_of_notMem_prod A) h z
    (inclMap (Prod.fst ⁻¹' E)) (mapsTo_res _ _) w).trans ?_
  exact (relCup_pairPull_left (isOpen_notMem hA E) hA.isOpen_compl isOpen_compl_singleton
    (inclMap E) (mapsTo_res A E) (overFst_or A E) h z w).symm

omit [NormedSpace ℝ X] [NormedSpace ℝ V] in
/-- The product with `w` is linear over the cohomology near `A`, so it is compatible with the Gysin
homomorphism. -/
theorem isGysin_timesFibre (hA : IsClosed A) {U : PairH ℝ X Aᶜ r} {x : AbsH ℝ A d}
    {y : PairH ℝ X Aᶜ q} {hdr : d + r = q} (H : IsGysin hdr U x y) (h : r + s = n) {m : ℕ}
    (hq : q + s = m) (hm : d + n = m) (w : PairH ℝ V {0}ᶜ s) (π : C((A ×ˢ {0} : Set (X × V)), A))
    (hπ : ∀ z, (π z : X) = z.1.1) :
    IsGysin hm (timesFibre hA h w U) (absPull π d x) (timesFibre hA hq w y) := by
  obtain ⟨E, hE, hAE, c, hc, hy⟩ := H
  refine ⟨Prod.fst ⁻¹' E, hE.preimage continuous_fst, fun z hz => hAE hz.1,
    absPull (overFst V E) d c, ?_, ?_⟩
  · rw [← hc, absPull_absPull, absPull_absPull]
    exact congrArg (fun f => absPull (k := ℝ) f d c)
      (ContinuousMap.ext fun z => Subtype.ext (hπ z).symm)
  · rw [res_timesFibre, res_timesFibre, hy]
    exact relCup_cupRel_left _ _ _ hdr hq h hm c _ w

/-- The class `U × w` is the pull back of the class `Θ × w`. -/
theorem res_timesFibre_eq (H : IsTransverseZeroSet P O g Q S A)
    {Θ : PairH ℝ (Tot P) {z | z.vec ≠ 0} r} {U : PairH ℝ X Aᶜ r}
    (hU : res O r U = pairPull H.toTot H.mapsTo_toTot r Θ) (h : r + s = n)
    (w : PairH ℝ V {0}ᶜ s) :
    res (Prod.fst ⁻¹' O) n (timesFibre H.isClosed h w U) =
      pairPull (H.stabilize (V := V)).toTot H.stabilize.mapsTo_toTot n (stabClass h Θ w) := by
  rw [res_timesFibre, hU, stabClass, pairPull_relCup]
  exact relCup_pairPull_left (isOpen_notMem H.isClosed O) isOpen_vec_ne_zero isOpen_compl_singleton
    H.toTot H.mapsTo_toTot (overFst_or A O) h Θ w

/-- Functionals on `Hⁿ(X, X ∖ Q)` come from functionals on `Hᵐ(X × V, X × V ∖ Q × 0)` along the
product with a generator `w` of `Hˢ(V, V ∖ 0)`. -/
theorem exists_functional_timesFibre [FiniteDimensional ℝ X] [FiniteDimensional ℝ V]
    (hX : 2 ≤ finrank ℝ X) (hV : 2 ≤ finrank ℝ V) (hA : IsClosed A) {a : X} (ha : a ∈ A) {B : Set X}
    (hAB : A ⊆ B) (hBc : IsClosed B) (hB : Convex ℝ B) (hBb : Bornology.IsBounded B)
    {w : PairH ℝ V {0}ᶜ (finrank ℝ V)} (hw : w ≠ 0) {m : ℕ} (h : finrank ℝ X + finrank ℝ V = m)
    (ξ : PairH ℝ X Bᶜ (finrank ℝ X) →ₗ[ℝ] ℝ) :
    ∃ ξ' : PairH ℝ (X × V) (B ×ˢ {0})ᶜ m →ₗ[ℝ] ℝ, ∀ z : PairH ℝ X Aᶜ (finrank ℝ X),
      ξ' (pairPull (ContinuousMap.id (X × V)) (mapsTo_id_compl (prod_mono_left hAB)) m
        (timesFibre hA h w z)) =
          ξ (pairPull (ContinuousMap.id X) (mapsTo_id_compl hAB) (finrank ℝ X) z) := by
  have ha' : ({a} : Set X) ⊆ B := singleton_subset_iff.2 (hAB ha)
  have hb := bijective_pairPull_starConvex (k := ℝ) (hB.starConvex (hAB ha)) (hAB ha) hBb
    (mapsTo_id_compl ha') (finrank ℝ X)
  have hB' : Convex ℝ (B ×ˢ {(0 : V)}) := hB.prod (convex_singleton 0)
  have hBb' : Bornology.IsBounded (B ×ˢ {(0 : V)}) := hBb.prod Bornology.isBounded_singleton
  have ha₀ : (a, (0 : V)) ∈ B ×ˢ {(0 : V)} := ⟨hAB ha, rfl⟩
  have ha₁ : ({(a, (0 : V))} : Set (X × V)) ⊆ B ×ˢ {(0 : V)} := singleton_subset_iff.2 ha₀
  have hb' := bijective_pairPull_starConvex (k := ℝ) (hB'.starConvex ha₀) ha₀ hBb'
    (mapsTo_id_compl ha₁) m
  -- the product is natural for the inclusions
  have hnat {A₁ : Set X} (h₁ : IsClosed A₁) (h₂ : A₁ ⊆ B)
      (z : PairH ℝ X A₁ᶜ (finrank ℝ X)) {A₂ : Set (X × V)} (hA₂ : A₂ ⊆ B ×ˢ {0})
      (hA₂' : ∀ z ∈ A₂ᶜ, z.1 ∈ A₁ᶜ ∨ z.2 ∈ ({0}ᶜ : Set V)) :
      timesFibre hBc h w (pairPull (ContinuousMap.id X) (mapsTo_id_compl h₂) _ z) =
        pairPull (ContinuousMap.id (X × V)) (mapsTo_id_compl hA₂) m
          (relCup ContinuousMap.fst ContinuousMap.snd h₁.isOpen_compl isOpen_compl_singleton hA₂' h
            z w) :=
    (relCup_pairPull_left hBc.isOpen_compl h₁.isOpen_compl isOpen_compl_singleton
      (ContinuousMap.id X) (mapsTo_id_compl h₂) (mem_or_mem_of_notMem_prod B) h z w).trans
        (pairPull_relCup (f₁ := (ContinuousMap.fst : C(X × V, X))) (f₂ := ContinuousMap.snd)
          h₁.isOpen_compl isOpen_compl_singleton hA₂' h z
          (ContinuousMap.id (X × V)) (mapsTo_id_compl hA₂) w).symm
  have hinj : Injective (timesFibre hBc h w) := by
    refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
    obtain ⟨z, rfl⟩ := hb.2 z
    rw [hnat isClosed_singleton ha' z ha₁ (forall_mem_compl_zero a)] at hz
    have h₁ := hb'.1 (hz.trans (map_zero _).symm)
    by_contra h₂
    exact relCup_fst_snd_ne_zero hX hV (fun h₃ => h₂ (by rw [h₃, map_zero])) hw h h₁
  obtain ⟨l, hl⟩ := LinearMap.exists_leftInverse_of_injective _ (LinearMap.ker_eq_bot.2 hinj)
  refine ⟨ξ ∘ₗ l, fun z => congrArg ξ ?_⟩
  rw [← LinearMap.id_apply (R := ℝ) (pairPull (ContinuousMap.id X) (mapsTo_id_compl hAB) _ z), ← hl]
  exact congrArg l (hnat hA hAB z (prod_mono_left hAB) (mem_or_mem_of_notMem_prod A)).symm

/-- **The functional of a zero set**: `x ↦ ξ(x_!)` on `Hᵈ(A; ℝ)`, for the Gysin homomorphism of a
class `U ∈ Hʳ(X, X ∖ A; ℝ)` and a functional `ξ` on `H^q(X, X ∖ B; ℝ)`, `A ⊆ B`. -/
def gysinFunctional {X : Type} [TopologicalSpace X] {A : Set X} (hA : IsClosed A) {N : Set X}
    (hN : IsOpen N) (hAN : A ⊆ N) (ρ : C(N, A)) {B : Set X} (hAB : A ⊆ B) (hq : d + r = q)
    (U : PairH ℝ X Aᶜ r) (ξ : PairH ℝ X Bᶜ q →ₗ[ℝ] ℝ) : AbsH ℝ A d →ₗ[ℝ] ℝ :=
  ξ ∘ₗ pairPull (ContinuousMap.id X) (mapsTo_id_compl hAB) q ∘ₗ gysin hA hN hAN ρ hq U

/-- **The index does not change** under the sum with a trivial bundle: the forms of `A` and of
`A × 0` have the same index, for suitable functionals. -/
theorem exists_cupIndex_stabilize [FiniteDimensional ℝ X] [FiniteDimensional ℝ V]
    (hX : 2 ≤ finrank ℝ X) (hV : 2 ≤ finrank ℝ V) (hA : IsClosed A) {a : X} (ha : a ∈ A) {B : Set X}
    (hAB : A ⊆ B) (hBc : IsClosed B) (hB : Convex ℝ B) (hBb : Bornology.IsBounded B)
    {w : PairH ℝ V {0}ᶜ (finrank ℝ V)} (hw : w ≠ 0) {m : ℕ} (hm : finrank ℝ X + finrank ℝ V = m)
    {N : Set X} (hN : IsOpen N) (hAN : A ⊆ N) (ρ : C(N, A))
    (hρ : ∀ z, ρ (inclusionMap hAN z) = z) (hq : d + r = finrank ℝ X)
    (hr : r + finrank ℝ V = n) (hd : d + n = m) (U : PairH ℝ X Aᶜ r)
    (ξ : PairH ℝ X Bᶜ (finrank ℝ X) →ₗ[ℝ] ℝ) {j : ℕ} (hj : j + j = d) {N' : Set (X × V)}
    (hN' : IsOpen N') (hAN' : A ×ˢ {0} ⊆ N') (ρ' : C(N', (A ×ˢ {0} : Set (X × V))))
    (hρ' : ∀ z, ρ' (inclusionMap hAN' z) = z) :
    ∃ ξ' : PairH ℝ (X × V) (B ×ˢ {0})ᶜ m →ₗ[ℝ] ℝ,
      cupIndex hj (gysinFunctional hA hN hAN ρ hAB hq U ξ) =
        cupIndex hj (gysinFunctional (hA.prod isClosed_singleton) hN' hAN' ρ'
          (prod_mono_left hAB) hd (timesFibre hA hr w U) ξ') := by
  obtain ⟨ξ', hξ'⟩ := exists_functional_timesFibre hX hV hA ha hAB hBc hB hBb hw hm ξ
  refine ⟨ξ', ?_⟩
  let π : (A ×ˢ {0} : Set (X × V)) ≃ₜ A :=
    { toFun := fun z => ⟨z.1.1, z.2.1⟩
      invFun := fun x => ⟨(x, 0), x.2, rfl⟩
      left_inv := fun z => Subtype.ext (Prod.ext rfl z.2.2.symm)
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  rw [← cupIndex_comp_absPull hj (π : C((A ×ˢ {0} : Set (X × V)), A))
    (bijective_absPull_homeomorph π j)]
  congr 1
  refine LinearMap.ext fun x => ?_
  have h₁ := (isGysin_timesFibre hA (isGysin_gysin hA hN hAN ρ hρ hq U x) hr hm hd w
    (π : C((A ×ˢ {0} : Set (X × V)), A)) fun _ => rfl).eq_gysin (hA.prod isClosed_singleton)
      hN' hAN' ρ' hρ'
  refine (hξ' (gysin hA hN hAN ρ hq U x)).symm.trans ?_
  exact congrArg (fun z => ξ' (pairPull (ContinuousMap.id (X × V))
    (mapsTo_id_compl (prod_mono_left hAB)) m z)) h₁

end ZeroSets

end TopComb.BaseBordism
