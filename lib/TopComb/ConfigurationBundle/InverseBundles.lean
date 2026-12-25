module

public import TauCeti.Topology.VectorBundle.IdempotentRange
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.Topology.Maps.OpenQuotient

/-!
# Inverse bundles and equivariant families of injective linear maps

Let a group `G` act on a space `P` and linearly, by `ρ`, on a finite dimensional vector space `U`
over `𝕜 = ℝ` or `𝕜 = ℂ`. The quotient `P ×_G U` of `P × U` projects to the orbit space `P/G`, and
for the bundles considered here it is the total space of a vector bundle with fibre `U`.

* `InverseBundle.AssociatedSpaceOver P ρ`: the space `P ×_G U`, with the projection
  `InverseBundle.base` to `P/G`.
* `InverseBundle.EquivariantFrame P F ρ`: a continuous family of injective linear maps
  `T_p : U → F` with `T_{gp} ∘ ρ_g = T_p`.
* `InverseBundle.HasInverse P F ρ r`: there are a vector bundle `E` over `P/G` with fibre `𝕜^r` and
  a homeomorphism of the total space of `(P ×_G U) ⊕ E` with `P/G × F` over `P/G` that is linear on
  the fibres.
* `InverseBundle.nonempty_equivariantFrame_iff`: an equivariant family of injective linear maps
  `U → F` exists if and only if `P ×_G U` has an inverse of rank `dim F - dim U` in the trivial
  bundle with fibre `F`.

This is the general form of the argument in the proof of Lemma 5.3 of P. V. M. Blagojević,
F. R. Cohen, M. C. Crabb, W. Lück and G. M. Ziegler, *Equivariant cohomology of configuration spaces
mod 2* (2021), arXiv:2004.12350. No condition on the space `P` is needed, since `E` is the bundle
of the orthogonal complements of the images of the maps `T_p`.
-/

@[expose] public section

noncomputable section

open Bundle Topology MulAction Module

namespace TopComb.InverseBundle

variable {𝕜 : Type} [RCLike 𝕜] {G P : Type*} [Group G] [TopologicalSpace P] [MulAction G P]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace 𝕜 U]
  {F : Type} [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

/-! ### The space `P ×_G U` -/

/-- Two elements of `P × U` are equivalent if they differ by the action of an element of `G`. -/
def associatedSetoidOver (P : Type*) [MulAction G P] (ρ : Representation 𝕜 G U) :
    Setoid (P × U) where
  r a b := ∃ g : G, g • a.1 = b.1 ∧ ρ g a.2 = b.2
  iseqv :=
    { refl := fun a ↦ ⟨1, one_smul G a.1, by rw [map_one]; rfl⟩
      symm := fun {a b} ⟨g, h, h'⟩ ↦ ⟨g⁻¹, by rw [← h, inv_smul_smul], by
        rw [← h', ← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one]; rfl⟩
      trans := fun {a b c} ⟨g, h, h'⟩ ⟨k, l, l'⟩ ↦ ⟨k * g, by rw [mul_smul, h, l], by
        rw [map_mul, mul_apply_eq_comp, h', l']⟩ }

/-- **The space `P ×_G U`**: the quotient of `P × U` by the action of `G`. -/
def AssociatedSpaceOver (P : Type*) [MulAction G P] (ρ : Representation 𝕜 G U) : Type _ :=
  Quotient (associatedSetoidOver P ρ)

variable (ρ : Representation 𝕜 G U)

instance : TopologicalSpace (AssociatedSpaceOver P ρ) :=
  inferInstanceAs (TopologicalSpace (Quotient (associatedSetoidOver P ρ)))

/-- The class `[p, u]` in `P ×_G U`. -/
def assocMk (z : P × U) : AssociatedSpaceOver P ρ := Quotient.mk (associatedSetoidOver P ρ) z

theorem continuous_assocMk : Continuous (assocMk (P := P) ρ) := continuous_quotient_mk'

omit [TopologicalSpace P] in
theorem assocMk_surjective : Function.Surjective (assocMk (P := P) ρ) := Quotient.mk_surjective

omit [TopologicalSpace P] in
theorem assocMk_smul (g : G) (p : P) (u : U) : assocMk ρ (g • p, ρ g u) = assocMk ρ (p, u) :=
  (Quotient.sound (s := associatedSetoidOver P ρ) ⟨g, rfl, rfl⟩).symm

/-- The orbit of a point. -/
def orbitMk (G : Type*) [Group G] [MulAction G P] (p : P) : orbitRel.Quotient G P :=
  Quotient.mk (orbitRel G P) p

omit [TopologicalSpace P] in
theorem orbitMk_smul (g : G) (p : P) : orbitMk G (g • p) = orbitMk G p :=
  Quotient.sound (s := orbitRel G P) ⟨g, rfl⟩

/-- The projection `P ×_G U → P/G`. -/
def base : AssociatedSpaceOver P ρ → orbitRel.Quotient G P :=
  Quotient.lift (fun z ↦ orbitMk G z.1) fun _ _ ⟨g, h, _⟩ ↦ h ▸ (orbitMk_smul g _).symm

omit [TopologicalSpace P] in
@[simp] theorem base_assocMk (z : P × U) : base ρ (assocMk ρ z) = orbitMk G z.1 := rfl

/-! ### Equivariant families of injective linear maps -/

variable (P F) in
/-- **An equivariant family of injective linear maps** `T_p : U → F`, `T_{gp} ∘ ρ_g = T_p`. -/
structure EquivariantFrame where
  /-- The linear maps `T_p`. -/
  op : C(P, U →L[𝕜] F)
  injective : ∀ p, Function.Injective (op p)
  op_smul : ∀ (g : G) p u, op (g • p) (ρ g u) = op p u

variable (P F) in
/-- **Inverses of the bundle `P ×_G U`.** There are a vector bundle `E` over `P/G` with fibre `𝕜^r`
and a homeomorphism of the total space of the sum `(P ×_G U) ⊕ E` with `P/G × F`, over the
projections to `P/G` and linear on the fibres. -/
def HasInverse (r : ℕ) : Prop :=
  ∃ (E : orbitRel.Quotient G P → Type) (_ : ∀ b, AddCommGroup (E b)) (_ : ∀ b, Module 𝕜 (E b))
    (_ : ∀ b, TopologicalSpace (E b))
    (_ : TopologicalSpace (TotalSpace (EuclideanSpace 𝕜 (Fin r)) E))
    (_ : FiberBundle (EuclideanSpace 𝕜 (Fin r)) E)
    (_ : VectorBundle 𝕜 (EuclideanSpace 𝕜 (Fin r)) E)
    (Φ : {z : AssociatedSpaceOver P ρ × TotalSpace (EuclideanSpace 𝕜 (Fin r)) E //
      base ρ z.1 = z.2.proj} ≃ₜ orbitRel.Quotient G P × F),
    ∀ p : P, ∃ L : (U × E (orbitMk G p)) ≃ₗ[𝕜] F,
      ∀ u e, Φ ⟨(assocMk ρ (p, u), ⟨orbitMk G p, e⟩), rfl⟩ = (orbitMk G p, L (u, e))

variable {ρ}

/-- An inverse of the bundle `P ×_G U` gives an equivariant family of injective linear maps. -/
theorem HasInverse.nonempty_equivariantFrame [FiniteDimensional 𝕜 U] {r : ℕ}
    (h : HasInverse P F ρ r) : Nonempty (EquivariantFrame P F ρ) := by
  obtain ⟨E, _, _, _, _, _, _, Φ, hΦ⟩ := h
  choose L hL using hΦ
  let op (p : P) : U →L[𝕜] F :=
    LinearMap.toContinuousLinearMap ((L p).toLinearMap ∘ₗ LinearMap.inl 𝕜 U (E (orbitMk G p)))
  have h1 (p : P) (u : U) : op p u = (Φ ⟨(assocMk ρ (p, u), ⟨orbitMk G p, 0⟩), rfl⟩).2 :=
    (congrArg Prod.snd (hL p u 0)).symm
  have hq : Continuous (orbitMk (P := P) G) := continuous_quotient_mk'
  have h0 : Continuous (zeroSection (EuclideanSpace 𝕜 (Fin r)) E) :=
    Bundle.Trivialization.continuous_zeroSection 𝕜
  refine ⟨⟨op, continuous_clm_apply.2 fun u ↦ ?_⟩, fun p u v huv ↦ ?_, fun g p u ↦ ?_⟩
  · simp only [h1]
    exact continuous_snd.comp (Φ.continuous.comp (Continuous.subtype_mk
      (((continuous_assocMk ρ).comp (continuous_id.prodMk continuous_const)).prodMk
      (h0.comp hq)) _))
  · exact congrArg Prod.fst ((L p).injective huv)
  · change op _ _ = op _ _
    rw [h1, h1]
    have h2 : (⟨orbitMk G (g • p), 0⟩ : TotalSpace (EuclideanSpace 𝕜 (Fin r)) E) =
        ⟨orbitMk G p, 0⟩ :=
      congrArg (zeroSection (EuclideanSpace 𝕜 (Fin r)) E) (orbitMk_smul g p)
    exact congrArg (fun z ↦ (Φ z).2) (Subtype.ext (Prod.ext (assocMk_smul ρ g p u) h2))

namespace EquivariantFrame

variable [FiniteDimensional 𝕜 U] [FiniteDimensional 𝕜 F] (T : EquivariantFrame P F ρ)

/-- The operators `T_p^* T_p`. -/
def gram (p : P) : U →L[𝕜] U :=
  letI := FiniteDimensional.completeSpace 𝕜 U
  letI := FiniteDimensional.completeSpace 𝕜 F
  (ContinuousLinearMap.adjoint (T.op p)).comp (T.op p)

theorem isUnit_gram (p : P) : IsUnit (T.gram p) := by
  let := FiniteDimensional.completeSpace 𝕜 U
  let := FiniteDimensional.completeSpace 𝕜 F
  have h : Function.Injective (T.gram p) := (injective_iff_map_eq_zero _).2 fun u hu ↦ by
    refine T.injective p ?_
    rw [map_zero, ← inner_self_eq_zero (𝕜 := 𝕜), ← ContinuousLinearMap.adjoint_inner_right]
    exact (congrArg (inner 𝕜 u) hu).trans (inner_zero_right u)
  exact ContinuousLinearMap.isUnit_iff_bijective.2
    ⟨h, LinearMap.surjective_of_injective (f := (T.gram p).toLinearMap) h⟩

/-- Left inverses `(T_p^* T_p)⁻¹ T_p^*` of the linear maps `T_p`. -/
def coeff (p : P) : F →L[𝕜] U :=
  letI := FiniteDimensional.completeSpace 𝕜 U
  letI := FiniteDimensional.completeSpace 𝕜 F
  (Ring.inverse (T.gram p)).comp (ContinuousLinearMap.adjoint (T.op p))

theorem continuous_coeff : Continuous T.coeff := by
  let := FiniteDimensional.completeSpace 𝕜 U
  let := FiniteDimensional.completeSpace 𝕜 F
  have h1 : Continuous fun p ↦ ContinuousLinearMap.adjoint (T.op p) :=
    (ContinuousLinearMap.adjoint (𝕜 := 𝕜) (E := U) (F := F)).continuous.comp T.op.continuous
  have h2 : Continuous T.gram := h1.clm_comp T.op.continuous
  have h3 : Continuous fun p ↦ Ring.inverse (T.gram p) := continuous_iff_continuousAt.2 fun p ↦ by
    obtain ⟨u, hu⟩ := T.isUnit_gram p
    exact ContinuousAt.comp (f := T.gram) (hu ▸ NormedRing.inverse_continuousAt u) h2.continuousAt
  exact h3.clm_comp h1

@[simp] theorem coeff_op (p : P) (u : U) : T.coeff p (T.op p u) = u :=
  congr($(Ring.inverse_mul_cancel _ (T.isUnit_gram p)) u)

theorem adjoint_op_coeff (p : P) (v : F) (u : U) :
    inner 𝕜 (T.op p u) (T.op p (T.coeff p v)) = inner 𝕜 (T.op p u) v := by
  let := FiniteDimensional.completeSpace 𝕜 U
  let := FiniteDimensional.completeSpace 𝕜 F
  rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.adjoint_inner_right]
  exact congrArg (inner 𝕜 u)
    congr($(Ring.mul_inverse_cancel _ (T.isUnit_gram p)) (ContinuousLinearMap.adjoint (T.op p) v))

/-- The orthogonal projection onto the image of `T_p`. -/
def pr (p : P) : F →L[𝕜] F := (T.op p).comp (T.coeff p)

theorem pr_apply (p : P) (v : F) : T.pr p v = T.op p (T.coeff p v) := rfl

theorem pr_eq (p : P) : T.pr p = (LinearMap.range (T.op p).toLinearMap).starProjection := by
  ext v
  symm
  refine Submodule.eq_starProjection_of_mem_orthogonal ⟨_, rfl⟩ ?_
  rw [Submodule.mem_orthogonal]
  rintro _ ⟨u, rfl⟩
  exact (inner_sub_right _ _ _).trans (sub_eq_zero.2 (T.adjoint_op_coeff p v u).symm)

theorem pr_smul (g : G) (p : P) : T.pr (g • p) = T.pr p := by
  rw [pr_eq, pr_eq]
  congr 1
  ext v
  constructor
  · rintro ⟨u, rfl⟩
    refine ⟨ρ g⁻¹ u, ?_⟩
    have h := T.op_smul g p (ρ g⁻¹ u)
    rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one] at h
    exact h.symm
  · rintro ⟨u, rfl⟩
    exact ⟨ρ g u, T.op_smul g p u⟩

theorem isIdempotentElem_pr (p : P) : IsIdempotentElem (T.pr p) :=
  ContinuousLinearMap.ext fun v ↦ congrArg (T.op p) (T.coeff_op p (T.coeff p v))

/-- The projections onto the images as a family over the orbit space. -/
def orbitPr : orbitRel.Quotient G P → F →L[𝕜] F :=
  Quotient.lift T.pr fun _ _ ⟨g, h⟩ ↦ h ▸ T.pr_smul g _

theorem orbitPr_mk (p : P) : T.orbitPr (orbitMk G p) = T.pr p := rfl

theorem continuous_orbitPr : Continuous T.orbitPr :=
  (T.op.continuous.clm_comp T.continuous_coeff).quotient_lift _

theorem isIdempotentElem_orbitPr (b : orbitRel.Quotient G P) : IsIdempotentElem (T.orbitPr b) :=
  Quotient.inductionOn b T.isIdempotentElem_pr

/-- The projections onto the orthogonal complements of the images. -/
def orbitCompl (b : orbitRel.Quotient G P) : F →L[𝕜] F := 1 - T.orbitPr b

theorem continuous_orbitCompl : Continuous T.orbitCompl :=
  continuous_const.sub T.continuous_orbitPr

theorem isIdempotentElem_orbitCompl (b : orbitRel.Quotient G P) :
    IsIdempotentElem (T.orbitCompl b) := (T.isIdempotentElem_orbitPr b).one_sub

theorem orbitCompl_apply (p : P) (v : F) :
    T.orbitCompl (orbitMk G p) v = v - T.op p (T.coeff p v) := rfl

theorem coeff_orbitCompl (p : P) (v : F) : T.coeff p (T.orbitCompl (orbitMk G p) v) = 0 := by
  rw [orbitCompl_apply, map_sub, coeff_op, sub_self]

theorem coeff_of_mem {p : P} {v : F} (h : v ∈ (T.orbitCompl (orbitMk G p)).range) :
    T.coeff p v = 0 := by
  obtain ⟨w, rfl⟩ := h
  exact T.coeff_orbitCompl p w

/-- The fibre `F` is the sum of `U` and of the orthogonal complement of the image of `T_p`. -/
def fiberEquiv (p : P) : (U × (T.orbitCompl (orbitMk G p)).range) ≃ₗ[𝕜] F where
  toFun z := T.op p z.1 + z.2
  map_add' a b := by simp only [Prod.fst_add, Prod.snd_add, map_add, Submodule.coe_add]; abel
  map_smul' c a := by simp
  invFun v := (T.coeff p v, ⟨T.orbitCompl (orbitMk G p) v, v, rfl⟩)
  left_inv := fun ⟨u, w, hw⟩ ↦ by
    have h : T.coeff p (T.op p u + w) = u := by rw [map_add, coeff_op, T.coeff_of_mem hw, add_zero]
    exact Prod.ext h (Subtype.ext (by
      change T.orbitCompl (orbitMk G p) (T.op p u + w) = w
      rw [orbitCompl_apply, h, add_sub_cancel_left]))
  right_inv v := by
    change T.op p (T.coeff p v) + T.orbitCompl (orbitMk G p) v = v
    rw [orbitCompl_apply, add_sub_cancel]

theorem finrank_range_orbitCompl (b : orbitRel.Quotient G P) :
    finrank 𝕜 (T.orbitCompl b).range = finrank 𝕜 F - finrank 𝕜 U := by
  obtain ⟨p, rfl⟩ := Quotient.exists_rep b
  have h := (T.fiberEquiv p).finrank_eq
  rw [finrank_prod] at h
  exact (Nat.sub_eq_of_eq_add (by rw [← h, add_comm]; rfl)).symm

/-- The map `[p, u] ↦ T_p u`. -/
def value : AssociatedSpaceOver P ρ → F :=
  Quotient.lift (fun z ↦ T.op z.1 z.2) fun a b ⟨g, h, h'⟩ ↦ by
    rw [← h, ← h', T.op_smul]

omit [FiniteDimensional 𝕜 U] [FiniteDimensional 𝕜 F] in
theorem value_mk (p : P) (u : U) : T.value (assocMk ρ (p, u)) = T.op p u := rfl

omit [FiniteDimensional 𝕜 U] [FiniteDimensional 𝕜 F] in
theorem continuous_value : Continuous T.value :=
  ((T.op.continuous.comp continuous_fst).clm_apply continuous_snd).quotient_lift _

/-- The map `(b, v) ↦ [p, u]` for the orbit `b` of `p` and the component `T_p u` of `v`. -/
def component : orbitRel.Quotient G P × F → AssociatedSpaceOver P ρ := fun z ↦
  Quotient.lift (fun p ↦ assocMk ρ (p, T.coeff p z.2)) (fun a b (hab : a ∈ orbit G b) ↦ by
    obtain ⟨g, h⟩ := hab
    rw [← h, ← assocMk_smul ρ g b]
    refine congrArg (fun u ↦ assocMk ρ (g • b, u)) (T.injective (g • b) ?_)
    rw [T.op_smul]
    exact congr($(T.pr_smul g b) z.2)) z.1

theorem component_mk (p : P) (v : F) :
    T.component (orbitMk G p, v) = assocMk ρ (p, T.coeff p v) := rfl

theorem continuous_component [ContinuousConstSMul G P] : Continuous T.component := by
  have hq : IsOpenQuotientMap (orbitMk (P := P) G) := MulAction.isOpenQuotientMap_quotientMk
  have h := hq.prodMap (IsOpenQuotientMap.id (X := F))
  rw [h.isQuotientMap.continuous_iff]
  exact (continuous_assocMk ρ).comp (continuous_fst.prodMk
    ((T.continuous_coeff.comp continuous_fst).clm_apply continuous_snd))

theorem base_component (z : orbitRel.Quotient G P × F) : base ρ (T.component z) = z.1 := by
  obtain ⟨b, v⟩ := z
  obtain ⟨p, rfl⟩ := Quotient.exists_rep b
  rfl

/-- The total space of the sum of `P ×_G U` and of the bundle of the orthogonal complements is
`P/G × F`. -/
def sumHomeomorph [ContinuousConstSMul G P] (F' : Type) :
    {z : AssociatedSpaceOver P ρ × TotalSpace F' (fun b ↦ (T.orbitCompl b).range) //
      base ρ z.1 = z.2.proj} ≃ₜ orbitRel.Quotient G P × F where
  toFun z := (z.1.2.proj, T.value z.1.1 + z.1.2.2)
  invFun z := ⟨(T.component z, ⟨z.1, ⟨T.orbitCompl z.1 z.2, z.2, rfl⟩⟩), T.base_component z⟩
  left_inv := by
    rintro ⟨⟨a, b, w⟩, h⟩
    obtain ⟨⟨p, u⟩, rfl⟩ := assocMk_surjective ρ a
    obtain rfl : orbitMk G p = b := h
    have h1 := (T.fiberEquiv p).left_inv (u, w)
    refine Subtype.ext (Prod.ext ?_ ?_)
    · exact congrArg (fun u ↦ assocMk ρ (p, u)) (congrArg Prod.fst h1)
    · exact congrArg (TotalSpace.mk (orbitMk G p)) (congrArg Prod.snd h1)
  right_inv := by
    rintro ⟨b, v⟩
    obtain ⟨p, rfl⟩ := Quotient.exists_rep b
    exact Prod.ext rfl ((T.fiberEquiv p).right_inv v)
  continuous_toFun := by
    have h : Continuous fun z : {z : AssociatedSpaceOver P ρ ×
        TotalSpace F' (fun b ↦ (T.orbitCompl b).range) // base ρ z.1 = z.2.proj} ↦
          (z.1.2.proj, (z.1.2.2 : F)) :=
      (TauCeti.isEmbedding_totalSpace_range F' T.orbitCompl).continuous.comp
        (continuous_snd.comp continuous_subtype_val)
    exact (continuous_fst.comp h).prodMk
      ((T.continuous_value.comp (continuous_fst.comp continuous_subtype_val)).add
        (continuous_snd.comp h))
  continuous_invFun := by
    have h : Continuous fun z : orbitRel.Quotient G P × F ↦
        (⟨z.1, ⟨T.orbitCompl z.1 z.2, z.2, rfl⟩⟩ :
          TotalSpace F' (fun b ↦ (T.orbitCompl b).range)) :=
      (TauCeti.isEmbedding_totalSpace_range F' T.orbitCompl).continuous_iff.2
        (continuous_fst.prodMk
          ((T.continuous_orbitCompl.comp continuous_fst).clm_apply continuous_snd))
    exact (T.continuous_component.prodMk h).subtype_mk _

include T in
/-- **The orthogonal complements** of the images of the maps `T_p` form an inverse of `P ×_G U`. -/
theorem hasInverse [ContinuousConstSMul G P] :
    HasInverse P F ρ (finrank 𝕜 F - finrank 𝕜 U) := by
  let := FiniteDimensional.completeSpace 𝕜 F
  let F' := EuclideanSpace 𝕜 (Fin (finrank 𝕜 F - finrank 𝕜 U))
  have h (b) : Nonempty (F' ≃L[𝕜] (T.orbitCompl b).range) :=
    ⟨ContinuousLinearEquiv.ofFinrankEq
      (finrank_euclideanSpace_fin.trans (T.finrank_range_orbitCompl b).symm)⟩
  let i1 := TauCeti.rangeFiberBundle T.continuous_orbitCompl T.isIdempotentElem_orbitCompl h
  have i2 := TauCeti.rangeVectorBundle T.continuous_orbitCompl T.isIdempotentElem_orbitCompl h
  exact ⟨fun b ↦ (T.orbitCompl b).range, inferInstance, inferInstance, inferInstance, inferInstance,
    i1, i2, T.sumHomeomorph F', fun p ↦ ⟨T.fiberEquiv p, fun _ _ ↦ rfl⟩⟩

end EquivariantFrame

/-- **Equivariant families of injective linear maps and inverse bundles.** There is a continuous
family of injective linear maps `T_p : U → F` with `T_{gp} ∘ ρ_g = T_p` if and only if the bundle
`P ×_G U` over `P/G` has an inverse of rank `dim F - dim U` in the trivial bundle with fibre `F`. -/
theorem nonempty_equivariantFrame_iff [FiniteDimensional 𝕜 U] [FiniteDimensional 𝕜 F]
    [ContinuousConstSMul G P] :
    Nonempty (EquivariantFrame P F ρ) ↔ HasInverse P F ρ (finrank 𝕜 F - finrank 𝕜 U) :=
  ⟨fun ⟨T⟩ ↦ T.hasInverse, HasInverse.nonempty_equivariantFrame⟩

end TopComb.InverseBundle
