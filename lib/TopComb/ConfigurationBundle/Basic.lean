module

public import TopComb.Cohomology.ConfigurationQuotients
public import TopComb.ConfigurationBundle.MonomialMap
public import TopComb.StiefelWhitney.FamilyMaps

/-!
# The vector bundle over the space of unordered configurations

Let `F(ℝ^d, n)` be the space of `n` distinct points of `ℝ^d` with the action of the symmetric group
`𝔖_n`. The vector bundle `ξ_{ℝ^d,n} = F(ℝ^d, n) ×_{𝔖_n} ℝ^n` over the space `F(ℝ^d, n)/𝔖_n` of
unordered configurations has the fibre `ℝ^{p₁, …, p_n}` over the set `{p₁, …, p_n}`.

Every continuous map `φ : ℝ^d → W'` gives the linear maps `v ↦ ∑ vᵢ φ(pᵢ)` on the fibres. For an
`n`-regular map `g : ℝ^d → W` they are injective, so `ξ_{ℝ^d,n}` is a subbundle of the trivial
bundle with fibre `W`: the fibre over `{p₁, …, p_n}` is the span of `g(p₁), …, g(p_n)`. In this form
it is a `ProjectionBundle`.

* `Configuration.regularBundle hg`: this subbundle, for an `n`-regular map `g`;
* `Configuration.evalMap hg φ`: for a continuous family of maps `φ_s : ℝ^d → W'` the family of the
  linear maps `W → W'` with `∑ vᵢ g(pᵢ) ↦ ∑ vᵢ φ_s(pᵢ)`;
* `Configuration.regularMap`: the bundles of two regular maps are isomorphic;
* `configurationBundle d n`: **the bundle `ξ_{ℝ^d,n}`**, realized with the `n`-regular map given by
  monomials; `hasRank_configurationBundle`: it has rank `n`.

In `ConfigurationBundle/AssociatedBundle` the total space is compared with the quotient of
`F(ℝ^d, n) × ℝ^n` by `𝔖_n`. The bundle is studied in Section 5 of P. V. M. Blagojević, F. R. Cohen,
M. C. Crabb, W. Lück and G. M. Ziegler, *Equivariant cohomology of configuration spaces mod 2*
(2021), arXiv:2004.12350.
-/

@[expose] public section

noncomputable section

open Module Topology
open scoped RealInnerProductSpace
open TopComb.RegularMaps
open TopComb.Geometry (Vec Conf UnorderedEuclidean)

namespace TopComb.Configuration

/-! ### The space of unordered configurations -/

/-- The projection `F(ℝ^d, n) → F(ℝ^d, n)/𝔖_n`. -/
def proj (d n : ℕ) : C(Conf d n, UnorderedEuclidean d n) :=
  ⟨Quotient.mk _, continuous_quotient_mk'⟩

theorem isOpenQuotientMap_proj (d n : ℕ) : IsOpenQuotientMap (proj d n) :=
  let h := Geometry.configuration_cover d n
  ⟨h.toIsQuotientMap.surjective, h.toIsQuotientMap.continuous, h.isCoveringMap.isOpenMap⟩

/-- Two configurations have the same image if and only if they differ by a permutation. -/
theorem proj_eq_iff {d n : ℕ} {p q : Conf d n} :
    proj d n p = proj d n q ↔ ∃ σ : Equiv.Perm (Fin n), ∀ i, p.1 i = q.1 (σ i) := by
  have h : proj d n p = proj d n q ↔ ∃ σ : Equiv.Perm (Fin n), σ • q = p :=
    Quotient.eq (r := MulAction.orbitRel (Equiv.Perm (Fin n)) (Conf d n))
  rw [h]
  constructor
  · rintro ⟨σ, rfl⟩
    exact ⟨σ.symm, fun i ↦ rfl⟩
  · rintro ⟨σ, hσ⟩
    exact ⟨σ.symm, Subtype.ext (funext fun i ↦ (hσ i).symm)⟩

/-! ### Linear combinations of the values of a map -/

section Combination

variable {d n : ℕ} {S W W' : Type} [TopologicalSpace S] [NormedAddCommGroup W]
  [InnerProductSpace ℝ W] [NormedAddCommGroup W'] [InnerProductSpace ℝ W']

/-- A map without parameters, as a family over a point. -/
def constantFamily (φ : C(Vec d, W')) : C(Unit × Vec d, W') := φ.comp ContinuousMap.snd

/-- The homeomorphism of a space with its product with a point. -/
def unitPair (X : Type) [TopologicalSpace X] : C(X, Unit × X) := ⟨fun x ↦ ((), x), by fun_prop⟩

/-- The linear maps `ℝ^n → W'`, `v ↦ ∑ vᵢ φ_s(pᵢ)`, for a continuous family of maps
`φ_s : ℝ^d → W'`, `s ∈ S`, and points `p₁, …, p_n`. -/
def combination (φ : C(S × Vec d, W')) :
    C(S × Conf d n, EuclideanSpace ℝ (Fin n) →L[ℝ] W') where
  toFun z := ∑ i, (EuclideanSpace.proj i).smulRight (φ (z.1, z.2.1 i))
  continuous_toFun := by
    refine continuous_clm_apply.2 fun v ↦ ?_
    simp only [_root_.sum_apply, ContinuousLinearMap.smulRight_apply]
    refine continuous_finsetSum _ fun i _ ↦ continuous_const.smul (φ.continuous.comp ?_)
    exact continuous_fst.prodMk
      ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd))

theorem combination_apply (φ : C(S × Vec d, W')) (s : S) (p : Conf d n)
    (v : EuclideanSpace ℝ (Fin n)) : combination φ (s, p) v = ∑ i, v i • φ (s, p.1 i) := by
  change (∑ i, (EuclideanSpace.proj i).smulRight (φ (s, p.1 i))) v = _
  rw [_root_.sum_apply]
  rfl

/-- A permutation of the points and of the coefficients does not change the linear combination. -/
theorem combination_perm (φ : C(S × Vec d, W')) (s : S) {p q : Conf d n}
    {σ : Equiv.Perm (Fin n)} (h : ∀ i, p.1 i = q.1 (σ i)) (v : EuclideanSpace ℝ (Fin n)) :
    combination φ (s, p) (WithLp.toLp 2 fun i ↦ v (σ i)) = combination φ (s, q) v := by
  rw [combination_apply, combination_apply]
  refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans (Equiv.sum_comp σ fun i ↦ v i • φ (s, q.1 i))
  rw [h]

variable {g : Vec d → W} (hg : IsRegular n g)

/-- The linear maps `ℝ^n → W`, `v ↦ ∑ vᵢ g(pᵢ)`, for an `n`-regular map `g`. -/
def regularOp : C(Conf d n, EuclideanSpace ℝ (Fin n) →L[ℝ] W) :=
  (combination (constantFamily ⟨g, hg.1⟩)).comp (unitPair _)

theorem regularOp_apply (p : Conf d n) (v : EuclideanSpace ℝ (Fin n)) :
    regularOp hg p v = ∑ i, v i • g (p.1 i) := combination_apply _ _ _ _

theorem regularOp_perm {p q : Conf d n} {σ : Equiv.Perm (Fin n)} (h : ∀ i, p.1 i = q.1 (σ i))
    (v : EuclideanSpace ℝ (Fin n)) :
    regularOp hg p (WithLp.toLp 2 fun i ↦ v (σ i)) = regularOp hg q v :=
  combination_perm _ _ h v

theorem regularOp_injective (p : Conf d n) : Function.Injective (regularOp hg p) :=
  (injective_iff_map_eq_zero (regularOp hg p)).2 fun v hv ↦ PiLp.ext fun i ↦
    Fintype.linearIndependent_iff.1 (hg.2 p.1 p.2) v ((regularOp_apply hg p v).symm.trans hv) i

variable [FiniteDimensional ℝ W]

/-- The operator `T* T` on `ℝ^n`, for `T v = ∑ vᵢ g(pᵢ)`. -/
def gramOp : C(Conf d n, EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) where
  toFun p := (ContinuousLinearMap.adjoint (regularOp hg p)).comp (regularOp hg p)
  continuous_toFun := (ContinuousLinearMap.adjoint.continuous.comp
    (regularOp hg).continuous).clm_comp (regularOp hg).continuous

theorem inner_gramOp (p : Conf d n) (v u : EuclideanSpace ℝ (Fin n)) :
    ⟪gramOp hg p v, u⟫ = ⟪regularOp hg p v, regularOp hg p u⟫ :=
  ContinuousLinearMap.adjoint_inner_left _ _ _

theorem isUnit_gramOp (p : Conf d n) : IsUnit (gramOp hg p) := by
  have h1 : Function.Injective (gramOp hg p) := (injective_iff_map_eq_zero _).2 fun v hv ↦ by
    have h2 := inner_gramOp hg p v v
    rw [hv, inner_zero_left] at h2
    exact (injective_iff_map_eq_zero _).1 (regularOp_injective hg p) v
      (inner_self_eq_zero.1 h2.symm)
  exact ContinuousLinearMap.isUnit_iff_bijective.2
    ⟨h1, (LinearMap.injective_iff_surjective (f := (gramOp hg p).toLinearMap)).1 h1⟩

/-- The coefficients `v` of the orthogonal projection `∑ vᵢ g(pᵢ)` of a vector to the span of the
vectors `g(pᵢ)`: the left inverse `(T* T)⁻¹ T*` of `T v = ∑ vᵢ g(pᵢ)`. -/
def coefficients : C(Conf d n, W →L[ℝ] EuclideanSpace ℝ (Fin n)) where
  toFun p := (Ring.inverse (gramOp hg p)).comp (ContinuousLinearMap.adjoint (regularOp hg p))
  continuous_toFun := by
    refine .clm_comp (continuous_iff_continuousAt.2 fun p ↦ ?_)
      (ContinuousLinearMap.adjoint.continuous.comp (regularOp hg).continuous)
    obtain ⟨u, hu⟩ := isUnit_gramOp hg p
    have h := NormedRing.inverse_continuousAt u
    rw [hu] at h
    exact h.comp (gramOp hg).continuous.continuousAt

theorem inner_regularOp_coefficients (p : Conf d n) (w : W) (u : EuclideanSpace ℝ (Fin n)) :
    ⟪regularOp hg p (coefficients hg p w), regularOp hg p u⟫ = ⟪w, regularOp hg p u⟫ := by
  have h : gramOp hg p (coefficients hg p w) = ContinuousLinearMap.adjoint (regularOp hg p) w :=
    congrArg (fun A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) ↦
      A (ContinuousLinearMap.adjoint (regularOp hg p) w))
        (Ring.mul_inverse_cancel _ (isUnit_gramOp hg p))
  rw [← inner_gramOp, h, ContinuousLinearMap.adjoint_inner_left]

theorem coefficients_eq {p : Conf d n} {w : W} {v : EuclideanSpace ℝ (Fin n)}
    (h : ∀ u, ⟪regularOp hg p v, regularOp hg p u⟫ = ⟪w, regularOp hg p u⟫) :
    coefficients hg p w = v := by
  have h1 (u) : ⟪regularOp hg p (coefficients hg p w - v), regularOp hg p u⟫ = 0 := by
    rw [map_sub, inner_sub_left, inner_regularOp_coefficients, h, sub_self]
  exact sub_eq_zero.1 ((injective_iff_map_eq_zero _).1 (regularOp_injective hg p) _
    (inner_self_eq_zero.1 (h1 _)))

@[simp] theorem coefficients_regularOp (p : Conf d n) (v : EuclideanSpace ℝ (Fin n)) :
    coefficients hg p (regularOp hg p v) = v := coefficients_eq hg fun _ ↦ rfl

theorem coefficients_perm {p q : Conf d n} {σ : Equiv.Perm (Fin n)} (h : ∀ i, p.1 i = q.1 (σ i))
    (w : W) : coefficients hg p w = WithLp.toLp 2 fun i ↦ coefficients hg q w (σ i) :=
  coefficients_eq hg fun u ↦ by
    have h1 : u = WithLp.toLp 2 fun i ↦ (WithLp.toLp 2 fun i ↦ u (σ.symm i) :
        EuclideanSpace ℝ (Fin n)) (σ i) := PiLp.ext fun i ↦ by simp
    rw [h1, regularOp_perm hg h, regularOp_perm hg h, inner_regularOp_coefficients]

/-! ### Linear maps on the fibres -/

variable (S d n) in
/-- The projection `S × F(ℝ^d, n) → S × F(ℝ^d, n)/𝔖_n`. -/
def paramProj : C(S × Conf d n, S × UnorderedEuclidean d n) :=
  (ContinuousMap.id S).prodMap (proj d n)

theorem isOpenQuotientMap_paramProj : IsOpenQuotientMap (paramProj d n S) :=
  IsOpenQuotientMap.id.prodMap (isOpenQuotientMap_proj d n)

/-- The linear maps of `evalMap`, for ordered configurations. -/
def orderedEvalMap (φ : C(S × Vec d, W')) : C(S × Conf d n, W →L[ℝ] W') where
  toFun z := (combination φ z).comp (coefficients hg z.2)
  continuous_toFun :=
    (combination φ).continuous.clm_comp ((coefficients hg).continuous.comp continuous_snd)

theorem factorsThrough_orderedEvalMap (φ : C(S × Vec d, W')) :
    Function.FactorsThrough (orderedEvalMap hg φ) (paramProj d n S) := fun ⟨s, p⟩ ⟨s', q⟩ h ↦ by
  obtain rfl : s = s' := congrArg Prod.fst h
  obtain ⟨σ, hσ⟩ := proj_eq_iff.1 (congrArg Prod.snd h)
  refine ContinuousLinearMap.ext fun w ↦ ?_
  change combination φ (s, p) (coefficients hg p w) = combination φ (s, q) (coefficients hg q w)
  rw [coefficients_perm hg hσ, combination_perm φ s hσ]

/-- **The linear maps given by the values of a function.** Let `g : ℝ^d → W` be `n`-regular. For a
continuous family of maps `φ_s : ℝ^d → W'` this is the continuous family of linear maps
`W → W'`, for `s ∈ S` and `{p₁, …, p_n} ∈ F(ℝ^d, n)/𝔖_n`, with `∑ vᵢ g(pᵢ) ↦ ∑ vᵢ φ_s(pᵢ)`, and
equal to zero on the orthogonal complement of the span of the vectors `g(pᵢ)`. -/
def evalMap (φ : C(S × Vec d, W')) : C(S × UnorderedEuclidean d n, W →L[ℝ] W') :=
  isOpenQuotientMap_paramProj.isQuotientMap.lift (orderedEvalMap hg φ)
    (factorsThrough_orderedEvalMap hg φ)

theorem evalMap_proj (φ : C(S × Vec d, W')) (s : S) (p : Conf d n) (w : W) :
    evalMap hg φ (s, proj d n p) w = combination φ (s, p) (coefficients hg p w) :=
  DFunLike.congr_fun (DFunLike.congr_fun (isOpenQuotientMap_paramProj.isQuotientMap.lift_comp
    (orderedEvalMap hg φ) (factorsThrough_orderedEvalMap hg φ)) (s, p)) w

/-- The linear map `evalMap hg φ` at `s` depends only on the map `φ_s`. -/
theorem evalMap_congr {S' : Type} [TopologicalSpace S'] {φ : C(S × Vec d, W')}
    {ψ : C(S' × Vec d, W')} {s : S} {s' : S'} (h : ∀ x, φ (s, x) = ψ (s', x))
    (x : UnorderedEuclidean d n) : evalMap hg φ (s, x) = evalMap hg ψ (s', x) := by
  obtain ⟨p, rfl⟩ := (isOpenQuotientMap_proj d n).surjective x
  refine ContinuousLinearMap.ext fun w ↦ ?_
  rw [evalMap_proj, evalMap_proj, combination_apply, combination_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [h]

/-- The value of `evalMap hg φ` on a point `∑ vᵢ g(pᵢ)` of the fibre. -/
theorem evalMap_regularOp (φ : C(S × Vec d, W')) (s : S) (p : Conf d n)
    (v : EuclideanSpace ℝ (Fin n)) :
    evalMap hg φ (s, proj d n p) (regularOp hg p v) = ∑ i, v i • φ (s, p.1 i) := by
  rw [evalMap_proj, coefficients_regularOp, combination_apply]

/-! ### The bundle -/

/-- The projection to the span of the vectors `g(pᵢ)`. -/
def regularProj : C(UnorderedEuclidean d n, W →L[ℝ] W) :=
  (evalMap hg (constantFamily ⟨g, hg.1⟩)).comp (unitPair _)

theorem regularProj_proj (p : Conf d n) (w : W) :
    regularProj hg (proj d n p) w = regularOp hg p (coefficients hg p w) :=
  evalMap_proj hg _ () p w

/-- The bundle over `F(ℝ^d, n)/𝔖_n` whose fibre over `{p₁, …, p_n}` is the span of the linearly
independent vectors `g(p₁), …, g(p_n)`, for an `n`-regular map `g`. -/
def regularBundle : ProjectionBundle (UnorderedEuclidean d n) W where
  pr := regularProj hg
  idem x w := by
    obtain ⟨p, rfl⟩ := (isOpenQuotientMap_proj d n).surjective x
    rw [regularProj_proj, regularProj_proj, coefficients_regularOp]
  symm x v w := by
    obtain ⟨p, rfl⟩ := (isOpenQuotientMap_proj d n).surjective x
    rw [regularProj_proj, regularProj_proj, ← inner_regularOp_coefficients hg p v, real_inner_comm,
      ← inner_regularOp_coefficients hg p w, real_inner_comm]

theorem regularBundle_pr (p : Conf d n) (w : W) :
    (regularBundle hg).pr (proj d n p) w = regularOp hg p (coefficients hg p w) :=
  regularProj_proj hg p w

theorem fiber_regularBundle (p : Conf d n) :
    (regularBundle hg).fiber (proj d n p) = (regularOp hg p).range := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨w, rfl⟩
    exact ⟨_, (regularBundle_pr hg p w).symm⟩
  · rintro _ ⟨v, rfl⟩
    refine (ProjectionBundle.mem_fiber _).2 ?_
    exact (regularBundle_pr hg p _).trans (congrArg _ (coefficients_regularOp hg p v))

/-- The fibre over `{p₁, …, p_n}` consists of the vectors `∑ vᵢ g(pᵢ)`. -/
theorem mem_fiber_regularBundle {p : Conf d n} {w : W} :
    w ∈ (regularBundle hg).fiber (proj d n p) ↔
      ∃ v : EuclideanSpace ℝ (Fin n), ∑ i, v i • g (p.1 i) = w := by
  rw [fiber_regularBundle]
  exact exists_congr fun v ↦ by rw [← regularOp_apply hg p v]; rfl

theorem hasRank_regularBundle : (regularBundle hg).HasRank n := fun x ↦ by
  obtain ⟨p, rfl⟩ := (isOpenQuotientMap_proj d n).surjective x
  rw [fiber_regularBundle]
  exact (LinearMap.finrank_range_of_inj (regularOp_injective hg p)).trans finrank_euclideanSpace_fin

/-- The bundles of two `n`-regular maps are isomorphic, by `∑ vᵢ g(pᵢ) ↦ ∑ vᵢ g'(pᵢ)`. -/
def regularMap [FiniteDimensional ℝ W'] {g' : Vec d → W'} (hg' : IsRegular n g') :
    ProjectionBundle.FiberMap (.id _) (regularBundle hg) (regularBundle hg') where
  op := (evalMap hg (constantFamily ⟨g', hg'.1⟩)).comp (unitPair _)
  mem x w hw := by
    obtain ⟨p, rfl⟩ := (isOpenQuotientMap_proj d n).surjective x
    exact (mem_fiber_regularBundle hg').2 ⟨coefficients hg p w,
      ((evalMap_proj hg (constantFamily ⟨g', hg'.1⟩) () p w).trans
        (combination_apply _ () p _)).symm⟩
  inj x w hw h0 := by
    obtain ⟨p, rfl⟩ := (isOpenQuotientMap_proj d n).surjective x
    rw [fiber_regularBundle] at hw
    obtain ⟨v, rfl⟩ := hw
    have h1 : regularOp hg' p v = 0 := by
      rw [regularOp_apply]
      exact (evalMap_regularOp hg (constantFamily ⟨g', hg'.1⟩) () p v).symm.trans h0
    exact (congrArg (regularOp hg p)
      ((injective_iff_map_eq_zero _).1 (regularOp_injective hg' p) v h1)).trans (map_zero _)

end Combination

end Configuration

open Configuration

/-- The space that contains the fibres of `configurationBundle d n`. -/
abbrev ConfigurationAmbient (d n : ℕ) : Type := EuclideanSpace ℝ (Fin d → Fin n)

/-- **The vector bundle `ξ_{ℝ^d,n} = F(ℝ^d, n) ×_{𝔖_n} ℝ^n`** over the space `F(ℝ^d, n)/𝔖_n` of
unordered configurations of `n` points of `ℝ^d`. Its fibre over `{p₁, …, p_n}` is realized as the
span of the linearly independent vectors `g(p₁), …, g(p_n)`, where `g` is the `n`-regular map given
by the monomials of degree less than `n` in each variable. Any other `n`-regular map gives an
isomorphic bundle (`Configuration.regularMap`). -/
def configurationBundle (d n : ℕ) :
    ProjectionBundle (UnorderedEuclidean d n) (ConfigurationAmbient d n) :=
  regularBundle (isRegular_monomialMap d n)

/-- The bundle `ξ_{ℝ^d,n}` has rank `n`. -/
theorem hasRank_configurationBundle (d n : ℕ) : (configurationBundle d n).HasRank n :=
  hasRank_regularBundle _

end TopComb
