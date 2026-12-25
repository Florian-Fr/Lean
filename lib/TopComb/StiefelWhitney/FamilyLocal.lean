module

public import TopComb.StiefelWhitney.FamilyMaps
public import TopComb.Cohomology.Grassmann.BundleInjective

/-!
# Local triviality of the projective bundle

Let `E` be a vector bundle over `X`, given as a family of projections of `V`.

* `ProjectionBundle.HasRank.exists_frame`: near a point a bundle of rank `r` is isomorphic to the
  trivial bundle with fibre `ℝ^r`, by continuous families of linear maps. The isomorphism is
  given by the operator `p x p x₀ + (1 - p x) (1 - p x₀)`, which is invertible near `x₀` and
  carries the fibre over `x₀` to the fibre over `x`;
* `ProjectionBundle.HasRank.exists_chart`: near a point the projective bundle of a bundle of rank
  `d + 1` is a product with `ℝP^d`, and the class `x` restricts to the antipodal class;
* `ProjectionBundle.HasRank.bijective_lh`: the Leray–Hirsch isomorphism, in the form of
  `Geometry.Bundle.lh`.
-/

public section

noncomputable section

open Topology Module
open scoped Ring
open TopComb.Height TopComb.Height.DoubleCover TopComb.Examples TopComb.Geometry
open TopComb.Postnikov (pull)

namespace TopComb

/-- A homeomorphism of the total spaces of two quotient maps that preserves the fibres induces a
homeomorphism of the quotients. -/
theorem exists_homeomorph_of_isQuotientMap_of_homeomorph {A B A' B' : Type*} [TopologicalSpace A]
    [TopologicalSpace B] [TopologicalSpace A'] [TopologicalSpace B'] {q : A → B} {q' : A' → B'}
    (hq : IsQuotientMap q) (hq' : IsQuotientMap q') (h : A ≃ₜ A')
    (hh : ∀ a b, q a = q b ↔ q' (h a) = q' (h b)) : ∃ e : B ≃ₜ B', ∀ a, e (q a) = q' (h a) := by
  let f : C(A, B') := ⟨q' ∘ h, hq'.continuous.comp h.continuous⟩
  let k : C(A', B) := ⟨q ∘ h.symm, hq.continuous.comp h.symm.continuous⟩
  let q₁ : C(A, B) := ⟨q, hq.continuous⟩
  let q₂ : C(A', B') := ⟨q', hq'.continuous⟩
  have hf : Function.FactorsThrough f q₁ := fun a b hab => (hh a b).1 hab
  have hk : Function.FactorsThrough k q₂ := fun a b hab => (hh _ _).2 (by
    rw [h.apply_symm_apply, h.apply_symm_apply]; exact hab)
  have h1 : ∀ a, IsQuotientMap.lift (f := q₁) hq f hf (q a) = q' (h a) :=
    DFunLike.congr_fun (IsQuotientMap.lift_comp (f := q₁) hq f hf)
  have h2 : ∀ a, IsQuotientMap.lift (f := q₂) hq' k hk (q' a) = q (h.symm a) :=
    DFunLike.congr_fun (IsQuotientMap.lift_comp (f := q₂) hq' k hk)
  refine ⟨
    { toFun := IsQuotientMap.lift (f := q₁) hq f hf
      invFun := IsQuotientMap.lift (f := q₂) hq' k hk
      left_inv := hq.surjective.forall.2 fun a => by rw [h1, h2, h.symm_apply_apply]
      right_inv := hq'.surjective.forall.2 fun a => by rw [h2, h1, h.apply_symm_apply]
      continuous_toFun := ContinuousMap.continuous _
      continuous_invFun := ContinuousMap.continuous _ }, h1⟩

namespace ProjectionBundle

section Frame

variable {X V : Type*} [TopologicalSpace X] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {E : ProjectionBundle X V} {r : ℕ}

/-- **Local triviality.** Near a point a bundle of rank `r` is isomorphic to the trivial bundle with
fibre `ℝ^r`. -/
theorem HasRank.exists_frame (hr : E.HasRank r) (x₀ : X) :
    ∃ U : Set X, IsOpen U ∧ x₀ ∈ U ∧
      ∃ (A : C(U, EuclideanSpace ℝ (Fin r) →L[ℝ] V)) (B : C(U, V →L[ℝ] EuclideanSpace ℝ (Fin r))),
        (∀ (x : U) v, A x v ∈ E.fiber x) ∧ (∀ x v, B x (A x v) = v) ∧
          ∀ x : U, ∀ w ∈ E.fiber x, A x (B x w) = w := by
  have : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  let T : X → V →L[ℝ] V := fun x => E.pr x * E.pr x₀ + (1 - E.pr x) * (1 - E.pr x₀)
  let φ : E.fiber x₀ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin r) :=
    ((stdOrthonormalBasis ℝ (E.fiber x₀)).reindex (finCongr (hr x₀))).repr
  let i : EuclideanSpace ℝ (Fin r) →L[ℝ] V :=
    (E.fiber x₀).subtypeL.comp φ.symm.toContinuousLinearEquiv.toContinuousLinearMap
  let j : V →L[ℝ] EuclideanSpace ℝ (Fin r) :=
    φ.toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((E.pr x₀).codRestrict (E.fiber x₀) (E.pr_mem x₀))
  have hi : ∀ v, E.pr x₀ (i v) = i v := fun v => E.mem_fiber.1 (φ.symm v).2
  have hji : ∀ v, j (i v) = v := fun v => by
    have h : (E.pr x₀).codRestrict (E.fiber x₀) (E.pr_mem x₀) (i v) = φ.symm v :=
      Subtype.ext (hi v)
    exact (congrArg φ h).trans (φ.apply_symm_apply v)
  have hij : ∀ w, i (j w) = E.pr x₀ w := fun w =>
    congrArg Subtype.val (φ.symm_apply_apply (((E.pr x₀).codRestrict (E.fiber x₀) (E.pr_mem x₀)) w))
  have hT : ∀ x v, T x v = E.pr x (E.pr x₀ v) + ((v - E.pr x₀ v) - E.pr x (v - E.pr x₀ v)) :=
    fun _ _ => rfl
  have hT₀ : ∀ x v, T x (E.pr x₀ v) = E.pr x (E.pr x₀ v) := fun x v => by
    rw [hT, E.idem, sub_self, map_zero, sub_zero, add_zero]
  have hpT : ∀ x v, E.pr x (T x v) = E.pr x (E.pr x₀ v) := fun x v => by
    rw [hT, map_add, E.idem, map_sub _ (v - E.pr x₀ v), E.idem, sub_self, add_zero]
  let U : Set X := {x | IsUnit (T x)}
  refine ⟨U, TauCeti.isOpen_setOf_isUnit_intertwiner E.pr.continuous x₀,
    ContinuousLinearMap.IsIdempotentElem.isUnit_mul_self_add_one_sub_mul_one_sub
      (E.isIdempotentElem x₀),
    ⟨fun x => (T x).comp i, ((TauCeti.continuous_intertwiner E.pr.continuous x₀).comp
      continuous_subtype_val).clm_comp continuous_const⟩,
    ⟨fun x => j.comp (T x)⁻¹ʳ, continuous_const.clm_comp
      (TauCeti.continuousOn_inverse_intertwiner E.pr.continuous x₀).domRestrict⟩, ?_, ?_, ?_⟩
  · intro x v
    change T x (i v) ∈ _
    rw [← hi, hT₀]
    exact E.pr_mem _ _
  · intro x v
    change j ((T x)⁻¹ʳ (T x (i v))) = v
    have h : (T x)⁻¹ʳ (T x (i v)) = i v :=
      DFunLike.congr_fun (Ring.inverse_mul_cancel (T x) x.2) (i v)
    rw [h, hji]
  · intro x w hw
    change T x (i (j ((T x)⁻¹ʳ w))) = w
    have h : T x ((T x)⁻¹ʳ w) = w := DFunLike.congr_fun (Ring.mul_inverse_cancel (T x) x.2) w
    rw [hij, hT₀, ← hpT, h, E.mem_fiber.1 hw]

end Frame

section Chart

variable {X V : Type} [TopologicalSpace X] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {E : ProjectionBundle X V} {d : ℕ}

private theorem normalize_smul {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {c : ℝ}
    (hc : 0 < c) {v : W} (hv : ‖v‖ = 1) : ‖c • v‖⁻¹ • c • v = v := by
  rw [norm_smul, hv, mul_one, Real.norm_of_nonneg hc.le, smul_smul, inv_mul_cancel₀ hc.ne',
    one_smul]

/-- Near a point the unit sphere bundle is a product with a sphere, equivariantly. -/
private theorem exists_sphere_chart (hr : E.HasRank (d + 1)) (x₀ : X) :
    ∃ U : Set X, IsOpen U ∧ x₀ ∈ U ∧ ∃ h : (↥U × Sphere d) ≃ₜ ↥(E.line ⁻¹' (E.toBase ⁻¹' U)),
      (∀ z, (h z).val.pt = z.1.val) ∧
        ∀ x v, (h (x, (-1 : ℤˣ) • v)).val = (-1 : ℤˣ) • (h (x, v)).val := by
  obtain ⟨U, hU, hx, A, B, hA, hBA, hAB⟩ := hr.exists_frame x₀
  have hA0 : ∀ (x : U) (v : Sphere d), A x v ≠ 0 := fun x v h => by
    have h1 := hBA x v
    rw [h, map_zero] at h1
    have h2 := mem_sphere_zero_iff_norm.1 v.2
    rw [← h1, norm_zero] at h2
    exact zero_ne_one h2
  have hU' : ∀ z : ↥(E.line ⁻¹' (E.toBase ⁻¹' U)), z.val.pt ∈ U := fun z => by
    have h := z.2
    rwa [Set.mem_preimage, Set.mem_preimage, toBase_line] at h
  have hB0 : ∀ z : ↥(E.line ⁻¹' (E.toBase ⁻¹' U)), B ⟨z.val.pt, hU' z⟩ z.val.vec ≠ 0 :=
    fun z h => by
      have h1 := hAB ⟨z.val.pt, hU' z⟩ _ z.val.vec_mem
      rw [h, map_zero] at h1
      exact z.val.vec_ne_zero h1.symm
  have hcA : Continuous fun z : ↥U × Sphere d => A z.1 z.2.val :=
    (A.continuous.comp continuous_fst).clm_apply (continuous_subtype_val.comp continuous_snd)
  have hcpt : Continuous fun z : ↥(E.line ⁻¹' (E.toBase ⁻¹' U)) => (⟨z.val.pt, hU' z⟩ : U) :=
    (Sph.continuous_pt.comp continuous_subtype_val).subtype_mk _
  have hcB : Continuous fun z : ↥(E.line ⁻¹' (E.toBase ⁻¹' U)) =>
      B ⟨z.val.pt, hU' z⟩ z.val.vec :=
    (B.continuous.comp hcpt).clm_apply (Sph.continuous_vec.comp continuous_subtype_val)
  let f : ↥U × Sphere d → E.Sph := fun z => .of z.1 (‖A z.1 z.2.val‖⁻¹ • A z.1 z.2.val)
    ((E.fiber _).smul_mem _ (hA _ _)) (norm_smul_inv_norm (hA0 _ _))
  have hf : ∀ z, f z ∈ E.line ⁻¹' (E.toBase ⁻¹' U) := fun z => by
    rw [Set.mem_preimage, Set.mem_preimage, toBase_line]
    exact z.1.2
  refine ⟨U, hU, hx,
    { toFun := fun z => ⟨f z, hf z⟩
      invFun := fun z => (⟨z.val.pt, hU' z⟩,
        ⟨‖B ⟨z.val.pt, hU' z⟩ z.val.vec‖⁻¹ • B ⟨z.val.pt, hU' z⟩ z.val.vec,
          mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (hB0 z))⟩)
      left_inv := fun z => ?_
      right_inv := fun z => ?_
      continuous_toFun := (Sph.continuous_iff.2 ⟨continuous_subtype_val.comp continuous_fst,
        (hcA.norm.inv₀ fun z => norm_ne_zero_iff.2 (hA0 _ _)).smul hcA⟩).subtype_mk _
      continuous_invFun := hcpt.prodMk
        (((hcB.norm.inv₀ fun z => norm_ne_zero_iff.2 (hB0 z)).smul hcB).subtype_mk _) },
    fun z => rfl, fun x v => ?_⟩
  · refine Prod.ext rfl (Subtype.ext ?_)
    change ‖B z.1 (‖A z.1 z.2.val‖⁻¹ • A z.1 z.2.val)‖⁻¹ •
      B z.1 (‖A z.1 z.2.val‖⁻¹ • A z.1 z.2.val) = z.2.val
    rw [map_smul, hBA]
    exact normalize_smul (inv_pos.2 (norm_pos_iff.2 (hA0 _ _))) (mem_sphere_zero_iff_norm.1 z.2.2)
  · refine Subtype.ext (Sph.ext rfl ?_)
    change ‖A ⟨z.val.pt, hU' z⟩ (‖B ⟨z.val.pt, hU' z⟩ z.val.vec‖⁻¹ •
        B ⟨z.val.pt, hU' z⟩ z.val.vec)‖⁻¹ • A ⟨z.val.pt, hU' z⟩
      (‖B ⟨z.val.pt, hU' z⟩ z.val.vec‖⁻¹ • B ⟨z.val.pt, hU' z⟩ z.val.vec) = z.val.vec
    rw [map_smul, hAB _ _ z.val.vec_mem]
    exact normalize_smul (inv_pos.2 (norm_pos_iff.2 (hB0 z))) z.val.norm_vec
  · refine Sph.ext rfl ?_
    rw [Sph.vec_neg_one_smul, TauCeti.Sphere.neg_one_smul]
    change ‖A x (-v.val)‖⁻¹ • A x (-v.val) = -(‖A x v.val‖⁻¹ • A x v.val)
    rw [map_neg, norm_neg, smul_neg]

/-- **Local triviality of the projective bundle.** Near a point the projective bundle of a bundle
of rank `d + 1` is a product with `ℝP^d`, and the class `x` restricts to the antipodal class on
the fibres. -/
theorem HasRank.exists_chart (hr : E.HasRank (d + 1)) (x₀ : X) :
    ∃ U : Set X, IsOpen U ∧ x₀ ∈ U ∧ ∃ e : (↥U × RP d) ≃ₜ ↥(E.toBase ⁻¹' U),
      (∀ z, E.toBase (e z).val = z.1.val) ∧ ∀ x : U,
        pull (⟨fun y : RP d => (e (x, y)).val, by fun_prop⟩ : C(RP d, E.Projective)) R 1 E.taut =
          antipodalClass d := by
  obtain ⟨U, hU, hx, h, hpt, hneg⟩ := exists_sphere_chart hr x₀
  have hq : IsQuotientMap (Prod.map (id : U → U) (projection d)) :=
    (IsOpenQuotientMap.id.prodMap (antipodal_principal d).isOpenQuotientMap).isQuotientMap
  have hq' : IsQuotientMap ((E.toBase ⁻¹' U).restrictPreimage E.line) :=
    E.isCover.toIsQuotientMap.restrictPreimage_isOpen (hU.preimage E.toBase.continuous)
  have hinj : ∀ x v w, h (x, v) = h (x, w) → v = w := fun x v w hvw =>
    congrArg Prod.snd (h.injective hvw)
  obtain ⟨e, he⟩ := exists_homeomorph_of_isQuotientMap_of_homeomorph hq hq' h fun a b => by
    obtain ⟨x, v⟩ := a
    obtain ⟨y, w⟩ := b
    constructor
    · intro hab
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hab
      obtain rfl : x = y := h1
      refine Subtype.ext ((apply_eq_iff E.isCover).2 ?_)
      rcases (apply_eq_iff (antipodal_principal d)).1 h2 with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (hneg x w)
    · intro hab
      have h1 : E.line (h (x, v)).val = E.line (h (y, w)).val := congrArg Subtype.val hab
      obtain rfl : x = y := Subtype.ext (by
        rw [← hpt (x, v), ← hpt (y, w)]
        exact (E.line_eq_line_iff.1 h1).1)
      refine Prod.ext rfl ((apply_eq_iff (antipodal_principal d)).2 ?_)
      rcases (apply_eq_iff E.isCover).1 h1 with h2 | h2
      · exact Or.inl (hinj x _ _ (Subtype.ext h2))
      · exact Or.inr (hinj x _ _ (Subtype.ext (h2.trans (hneg x w).symm)))
  have he' : ∀ x v, (e (x, projection d v)).val = E.line (h (x, v)).val := fun x v =>
    congrArg Subtype.val (he (x, v))
  refine ⟨U, hU, hx, e, ?_, fun x => ?_⟩
  · rintro ⟨x, y⟩
    obtain ⟨v, rfl⟩ := (antipodal_principal d).surjective y
    rw [he', toBase_line, hpt]
  · exact w₁_natural (antipodal_principal d) E.isCover
      ⟨fun v => (h (x, v)).val, by fun_prop⟩ ⟨fun y : RP d => (e (x, y)).val, by fun_prop⟩
      (fun v => (he' x v).symm) (hneg x)

/-- **The Leray–Hirsch theorem for the projective bundle** of a bundle of rank `d + 1`: the classes
`1, x, …, x^d` give an isomorphism `⨁_{p ≤ d} H^{n-p}(X; 𝔽₂) → Hⁿ(P(E); 𝔽₂)`. -/
theorem HasRank.bijective_lh (hr : E.HasRank (d + 1)) (n : ℕ) :
    Function.Bijective (Bundle.lh E.toBase d E.taut n) :=
  Bundle.bijective_lh E.toBase d E.taut hr.exists_chart n

end Chart

end ProjectionBundle

end TopComb
