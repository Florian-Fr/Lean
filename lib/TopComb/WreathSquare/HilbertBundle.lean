module

public import TopComb.StiefelWhitney.Classes

/-!
# Stiefel–Whitney classes of a bundle in a Hilbert space

A vector bundle over a space `X` that is not compact, for example over `ℝP^∞`, is in general not
contained in a trivial bundle of finite rank. In this file `E` is a bundle over `X` with fibres of
dimension `r` in a trivial bundle with fibre a Hilbert space `V`, given as a norm continuous family
of orthogonal projections of `V`.

* `ProjectionBundle.HasFiniteRank`: all fibres have the finite dimension `r`;
* `ProjectionBundle.HasFiniteRank.exists_projective_chart`: the projective bundle of `E` is locally
  trivial;
* `ProjectionBundle.HasFiniteRank.bijective_lhSum`: the Leray–Hirsch theorem. The classes
  `1, x, …, x^{r-1}` are a basis of `H*(P(E); 𝔽₂)` over `H*(X; 𝔽₂)`;
* `ProjectionBundle.IsClassFamily`: the relation `x^r + w₁ x^{r-1} + ⋯ + w_r = 0` for a family of
  classes `w_i ∈ Hⁱ(X; 𝔽₂)`; there is exactly one such family
  (`ProjectionBundle.HasFiniteRank.exists_isClassFamily`,
  `ProjectionBundle.HasFiniteRank.eq_of_isClassFamily`);
* `ProjectionBundle.HasFiniteRank.sw`, `ProjectionBundle.HasFiniteRank.totalSW`: the classes of `E`
  and their sum. They are natural (`ProjectionBundle.HasFiniteRank.pull_sw`), and for a space `V` of
  finite dimension they are the classes of `ProjectionBundle.HasRank.sw`
  (`ProjectionBundle.HasFiniteRank.sw_eq`).

This is Grothendieck's definition; see A. Hatcher, *Vector Bundles and K-Theory*, Section 3.1.
-/

@[expose] public section

noncomputable section

open Topology Module
open scoped Ring
open TopComb.Height TopComb.Height.DoubleCover TopComb.Examples TopComb.Geometry
open TopComb.Postnikov (pull pull_comp pull_id)

namespace TopComb.ProjectionBundle

/-! ### Bundles with fibres of finite dimension -/

section Rank

variable {X Y V W : Type*} [TopologicalSpace X] [TopologicalSpace Y] [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {E : ProjectionBundle X V} {r : ℕ}

/-- All fibres of `E` have the finite dimension `r`. -/
def HasFiniteRank (E : ProjectionBundle X V) (r : ℕ) : Prop :=
  ∀ x, Module.Finite ℝ (E.fiber x) ∧ finrank ℝ (E.fiber x) = r

theorem HasRank.hasFiniteRank [FiniteDimensional ℝ V] (h : E.HasRank r) : E.HasFiniteRank r :=
  fun x ↦ ⟨inferInstance, h x⟩

theorem HasFiniteRank.hasRank (h : E.HasFiniteRank r) : E.HasRank r := fun x ↦ (h x).2

theorem HasFiniteRank.pullback (h : E.HasFiniteRank r) (g : C(Y, X)) :
    (E.pullback g).HasFiniteRank r := fun y ↦ h (g y)

theorem HasFiniteRank.isomImage [CompleteSpace V] [CompleteSpace W] (h : E.HasFiniteRank r)
    (T : C(X, V →L[ℝ] W)) (hT : ∀ x, ∀ v ∈ E.fiber x, ‖T x v‖ = ‖v‖) :
    (E.isomImage T hT).HasFiniteRank r := fun x ↦ by
  refine ⟨?_, h.hasRank.isomImage T hT x⟩
  have := (h x).1
  rw [fiber_isomImage]
  infer_instance

theorem HasFiniteRank.descend (h : E.HasFiniteRank r) {q : C(X, Y)} (hq : IsQuotientMap q)
    (he : ∀ x x', q x = q x' → E.fiber x = E.fiber x') : (E.descend hq he).HasFiniteRank r :=
  hq.surjective.forall.2 fun x ↦ by rw [fiber_descend]; exact h x

/-! ### Local triviality -/

/-- **Local triviality.** Near a point a bundle with fibres of dimension `r` is isomorphic to the
trivial bundle with fibre `ℝ^r`. -/
theorem HasFiniteRank.exists_frame [CompleteSpace V] (hr : E.HasFiniteRank r) (x₀ : X) :
    ∃ U : Set X, IsOpen U ∧ x₀ ∈ U ∧
      ∃ (A : C(U, EuclideanSpace ℝ (Fin r) →L[ℝ] V)) (B : C(U, V →L[ℝ] EuclideanSpace ℝ (Fin r))),
        (∀ (x : U) v, A x v ∈ E.fiber x) ∧ (∀ x v, B x (A x v) = v) ∧
          ∀ x : U, ∀ w ∈ E.fiber x, A x (B x w) = w := by
  have := (hr x₀).1
  let T : X → V →L[ℝ] V := fun x ↦ E.pr x * E.pr x₀ + (1 - E.pr x) * (1 - E.pr x₀)
  let φ : E.fiber x₀ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin r) :=
    ((stdOrthonormalBasis ℝ (E.fiber x₀)).reindex (finCongr (hr x₀).2)).repr
  let i : EuclideanSpace ℝ (Fin r) →L[ℝ] V :=
    (E.fiber x₀).subtypeL.comp φ.symm.toContinuousLinearEquiv.toContinuousLinearMap
  let p : V →L[ℝ] E.fiber x₀ := (E.pr x₀).codRestrict (E.fiber x₀) (E.pr_mem x₀)
  let j : V →L[ℝ] EuclideanSpace ℝ (Fin r) :=
    φ.toContinuousLinearEquiv.toContinuousLinearMap.comp p
  have hi (v) : E.pr x₀ (i v) = i v := E.mem_fiber.1 (φ.symm v).2
  have hji (v) : j (i v) = v := by
    have h : p (i v) = φ.symm v := Subtype.ext (hi v)
    exact (congrArg φ h).trans (φ.apply_symm_apply v)
  have hij (w) : i (j w) = E.pr x₀ w := congrArg Subtype.val (φ.symm_apply_apply (p w))
  have hT (x v) : T x v = E.pr x (E.pr x₀ v) + ((v - E.pr x₀ v) - E.pr x (v - E.pr x₀ v)) := rfl
  have hT₀ (x v) : T x (E.pr x₀ v) = E.pr x (E.pr x₀ v) := by
    rw [hT, E.idem, sub_self, map_zero, sub_zero, add_zero]
  have hpT (x v) : E.pr x (T x v) = E.pr x (E.pr x₀ v) := by
    rw [hT, map_add, E.idem, map_sub _ (v - E.pr x₀ v), E.idem, sub_self, add_zero]
  let U : Set X := {x | IsUnit (T x)}
  refine ⟨U, TauCeti.isOpen_setOf_isUnit_intertwiner E.pr.continuous x₀,
    ContinuousLinearMap.IsIdempotentElem.isUnit_mul_self_add_one_sub_mul_one_sub
      (E.isIdempotentElem x₀),
    ⟨fun x ↦ (T x).comp i, ((TauCeti.continuous_intertwiner E.pr.continuous x₀).comp
      continuous_subtype_val).clm_comp continuous_const⟩,
    ⟨fun x ↦ j.comp (T x)⁻¹ʳ, continuous_const.clm_comp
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

end Rank

section Chart

variable {X V : Type} [TopologicalSpace X] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [CompleteSpace V] {E : ProjectionBundle X V} {d : ℕ}

theorem norm_inv_smul_smul {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {c : ℝ}
    (hc : 0 < c) {v : W} (hv : ‖v‖ = 1) : ‖c • v‖⁻¹ • c • v = v := by
  rw [norm_smul, hv, mul_one, Real.norm_of_nonneg hc.le, smul_smul, inv_mul_cancel₀ hc.ne',
    one_smul]

/-- Near a point the unit sphere bundle is a product with a sphere, equivariantly. -/
theorem HasFiniteRank.exists_sphere_chart (hr : E.HasFiniteRank (d + 1)) (x₀ : X) :
    ∃ U : Set X, IsOpen U ∧ x₀ ∈ U ∧ ∃ h : (↥U × Sphere d) ≃ₜ ↥(E.line ⁻¹' (E.toBase ⁻¹' U)),
      (∀ z, (h z).val.pt = z.1.val) ∧
        ∀ x v, (h (x, (-1 : ℤˣ) • v)).val = (-1 : ℤˣ) • (h (x, v)).val := by
  obtain ⟨U, hU, hx, A, B, hA, hBA, hAB⟩ := hr.exists_frame x₀
  have hA0 (x : U) (v : Sphere d) : A x v ≠ 0 := fun h ↦ by
    have h1 := hBA x v
    rw [h, map_zero] at h1
    have h2 := mem_sphere_zero_iff_norm.1 v.2
    rw [← h1, _root_.norm_zero] at h2
    exact zero_ne_one h2
  have hU' (z : ↥(E.line ⁻¹' (E.toBase ⁻¹' U))) : z.val.pt ∈ U := by
    have h := z.2
    rwa [Set.mem_preimage, Set.mem_preimage, toBase_line] at h
  have hB0 (z : ↥(E.line ⁻¹' (E.toBase ⁻¹' U))) : B ⟨z.val.pt, hU' z⟩ z.val.vec ≠ 0 := fun h ↦ by
    have h1 := hAB ⟨z.val.pt, hU' z⟩ _ z.val.vec_mem
    rw [h, map_zero] at h1
    exact z.val.vec_ne_zero h1.symm
  have hcA : Continuous fun z : ↥U × Sphere d ↦ A z.1 z.2.val :=
    (A.continuous.comp continuous_fst).clm_apply (continuous_subtype_val.comp continuous_snd)
  have hcpt : Continuous fun z : ↥(E.line ⁻¹' (E.toBase ⁻¹' U)) ↦ (⟨z.val.pt, hU' z⟩ : U) :=
    (Sph.continuous_pt.comp continuous_subtype_val).subtype_mk _
  have hcB : Continuous fun z : ↥(E.line ⁻¹' (E.toBase ⁻¹' U)) ↦
      B ⟨z.val.pt, hU' z⟩ z.val.vec :=
    (B.continuous.comp hcpt).clm_apply (Sph.continuous_vec.comp continuous_subtype_val)
  let f : ↥U × Sphere d → E.Sph := fun z ↦ .of z.1 (‖A z.1 z.2.val‖⁻¹ • A z.1 z.2.val)
    ((E.fiber _).smul_mem _ (hA _ _)) (norm_smul_inv_norm (hA0 _ _))
  have hf (z) : f z ∈ E.line ⁻¹' (E.toBase ⁻¹' U) := by
    rw [Set.mem_preimage, Set.mem_preimage, toBase_line]
    exact z.1.2
  refine ⟨U, hU, hx,
    { toFun := fun z ↦ ⟨f z, hf z⟩
      invFun := fun z ↦ (⟨z.val.pt, hU' z⟩,
        ⟨‖B ⟨z.val.pt, hU' z⟩ z.val.vec‖⁻¹ • B ⟨z.val.pt, hU' z⟩ z.val.vec,
          mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (hB0 z))⟩)
      left_inv := fun z ↦ ?_
      right_inv := fun z ↦ ?_
      continuous_toFun := (Sph.continuous_iff.2 ⟨continuous_subtype_val.comp continuous_fst,
        (hcA.norm.inv₀ fun z ↦ norm_ne_zero_iff.2 (hA0 _ _)).smul hcA⟩).subtype_mk _
      continuous_invFun := hcpt.prodMk
        (((hcB.norm.inv₀ fun z ↦ norm_ne_zero_iff.2 (hB0 z)).smul hcB).subtype_mk _) },
    fun z ↦ rfl, fun x v ↦ ?_⟩
  · refine Prod.ext rfl (Subtype.ext ?_)
    change ‖B z.1 (‖A z.1 z.2.val‖⁻¹ • A z.1 z.2.val)‖⁻¹ •
      B z.1 (‖A z.1 z.2.val‖⁻¹ • A z.1 z.2.val) = z.2.val
    rw [map_smul, hBA]
    exact norm_inv_smul_smul (inv_pos.2 (norm_pos_iff.2 (hA0 _ _)))
      (mem_sphere_zero_iff_norm.1 z.2.2)
  · refine Subtype.ext (Sph.ext rfl ?_)
    change ‖A ⟨z.val.pt, hU' z⟩ (‖B ⟨z.val.pt, hU' z⟩ z.val.vec‖⁻¹ •
        B ⟨z.val.pt, hU' z⟩ z.val.vec)‖⁻¹ • A ⟨z.val.pt, hU' z⟩
      (‖B ⟨z.val.pt, hU' z⟩ z.val.vec‖⁻¹ • B ⟨z.val.pt, hU' z⟩ z.val.vec) = z.val.vec
    rw [map_smul, hAB _ _ z.val.vec_mem]
    exact norm_inv_smul_smul (inv_pos.2 (norm_pos_iff.2 (hB0 z))) z.val.norm_vec
  · refine Sph.ext rfl ?_
    rw [Sph.vec_neg_one_smul, TauCeti.Sphere.neg_one_smul]
    change ‖A x (-v.val)‖⁻¹ • A x (-v.val) = -(‖A x v.val‖⁻¹ • A x v.val)
    rw [map_neg, norm_neg, smul_neg]

/-- **Local triviality of the projective bundle.** Near a point the projective bundle of a bundle
with fibres of dimension `d + 1` is a product with `ℝP^d`, and the class `x` restricts to the
antipodal class on the fibres. -/
theorem HasFiniteRank.exists_projective_chart (hr : E.HasFiniteRank (d + 1)) (x₀ : X) :
    ∃ U : Set X, IsOpen U ∧ x₀ ∈ U ∧ ∃ e : (↥U × RP d) ≃ₜ ↥(E.toBase ⁻¹' U),
      (∀ z, E.toBase (e z).val = z.1.val) ∧ ∀ x : U,
        pull (⟨fun y : RP d ↦ (e (x, y)).val, by fun_prop⟩ : C(RP d, E.Projective)) R 1 E.taut =
          antipodalClass d := by
  obtain ⟨U, hU, hx, h, hpt, hneg⟩ := hr.exists_sphere_chart x₀
  have hq : IsQuotientMap (Prod.map (id : U → U) (projection d)) :=
    (IsOpenQuotientMap.id.prodMap (antipodal_principal d).isOpenQuotientMap).isQuotientMap
  have hq' : IsQuotientMap ((E.toBase ⁻¹' U).restrictPreimage E.line) :=
    E.isCover.toIsQuotientMap.restrictPreimage_isOpen (hU.preimage E.toBase.continuous)
  have hinj (x v w) (hvw : h (x, v) = h (x, w)) : v = w := congrArg Prod.snd (h.injective hvw)
  obtain ⟨e, he⟩ := exists_homeomorph_of_isQuotientMap_of_homeomorph hq hq' h fun a b ↦ by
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
  have he' (x v) : (e (x, projection d v)).val = E.line (h (x, v)).val :=
    congrArg Subtype.val (he (x, v))
  refine ⟨U, hU, hx, e, ?_, fun x ↦ ?_⟩
  · rintro ⟨x, y⟩
    obtain ⟨v, rfl⟩ := (antipodal_principal d).surjective y
    rw [he', toBase_line, hpt]
  · exact w₁_natural (antipodal_principal d) E.isCover
      ⟨fun v ↦ (h (x, v)).val, by fun_prop⟩ ⟨fun y : RP d ↦ (e (x, y)).val, by fun_prop⟩
      (fun v ↦ (he' x v).symm) (hneg x)

/-! ### The Leray–Hirsch theorem -/

omit [CompleteSpace V] in
/-- A bundle with zero fibres has an empty projective bundle. -/
theorem HasFiniteRank.isEmpty_projective (h : E.HasFiniteRank 0) : IsEmpty E.Projective := by
  refine ⟨fun y ↦ ?_⟩
  obtain ⟨z, rfl⟩ := E.line_surjective y
  have := (h z.pt).1
  have h0 : E.fiber z.pt = ⊥ := Submodule.finrank_eq_zero.1 (h z.pt).2
  exact z.vec_ne_zero ((Submodule.mem_bot ℝ).1 (h0 ▸ z.vec_mem))

/-- **The Leray–Hirsch theorem** for the projective bundle of a bundle in a Hilbert space, as a
bijection: `(aᵢ) ↦ ∑ π*(aᵢ) xⁱ`. -/
theorem HasFiniteRank.bijective_lhSum {r : ℕ} (hr : E.HasFiniteRank r) (n : ℕ) :
    Function.Bijective (E.lhSum r n) := by
  cases r with
  | zero =>
    have := hr.isEmpty_projective
    have : Subsingleton (H E.Projective n) := ModuleCat.subsingleton_of_isZero
      (TauCeti.isZero_singularCohomology_of_isEmpty R F R (TopCat.of E.Projective) n)
    exact ⟨fun a b _ ↦ funext fun i ↦ i.1.elim0, fun y ↦ ⟨0, Subsingleton.elim _ _⟩⟩
  | succ d =>
    have hb := Bundle.bijective_lh E.toBase d E.taut hr.exists_projective_chart n
    constructor
    · refine (injective_iff_map_eq_zero _).2 fun a ha ↦ funext fun i ↦ ?_
      let j (i : {i : Fin (d + 1) // (i : ℕ) ≤ n}) : Bundle.Index d i.1 :=
        ⟨(), Nat.le_of_lt_succ i.1.2⟩
      let s : Bundle.Source X d n := ∑ i : {i : Fin (d + 1) // (i : ℕ) ≤ n},
        Bundle.single (Nat.add_sub_cancel' i.2) (j i) (a i)
      have hs : Bundle.lh E.toBase d E.taut n s = 0 := by
        rw [← ha, lhSum_apply, map_sum]
        exact Finset.sum_congr rfl fun i _ ↦ Bundle.lh_single _ _ _ _ _
      have h0 : s = 0 := hb.1 (hs.trans (map_zero _).symm)
      have h1 : s ⟨⟨(i.1, n - i.1), Nat.add_sub_cancel' i.2⟩, j i⟩ = a i := by
        rw [DFinsupp.finsetSum_apply, Finset.sum_eq_single i]
        · exact Bundle.single_self _ _ _
        · intro k _ hk
          refine DirectSum.of_eq_of_ne _ _ _ fun h ↦ hk ?_
          have h2 : (i.1 : ℕ) = k.1 := congrArg (fun z : Bundle.J d n ↦ z.1.1.1) h
          exact Subtype.ext (Fin.ext h2.symm)
        · exact fun h ↦ (h (Finset.mem_univ i)).elim
      rw [← h1, h0]
      rfl
    · intro y
      obtain ⟨s, rfl⟩ := hb.2 y
      induction s using Bundle.source_induction with
      | zero => exact ⟨0, by rw [map_zero, map_zero]⟩
      | add s t hs ht =>
        obtain ⟨a, ha⟩ := hs
        obtain ⟨b, hb⟩ := ht
        exact ⟨a + b, by rw [map_add, ha, hb, map_add]⟩
      | of_single p q h i a =>
        obtain rfl : q = n - p := by omega
        refine ⟨Pi.single ⟨⟨p, Nat.lt_succ_of_le i.2⟩, by simp only; omega⟩ a, ?_⟩
        rw [lhSum_single, Bundle.lh_single]

/-- The coefficients of a sum `∑_{i < r} π*(cᵢ) xⁱ` are determined by its value. -/
theorem HasFiniteRank.ring_coeff_unique {r : ℕ} (hr : E.HasFiniteRank r) {c c' : Fin r → HRing X}
    (h : ∑ i : Fin r, pullRing E.toBase (c i) * E.tautRing ^ (i : ℕ) =
      ∑ i : Fin r, pullRing E.toBase (c' i) * E.tautRing ^ (i : ℕ)) : c = c' := by
  refine funext fun i ↦ DFinsupp.ext fun q ↦ ?_
  have h1 := congrArg (fun z : HRing E.Projective ↦ z (q + i)) h
  simp only [ring_sum_apply] at h1
  have h2 := congrFun ((hr.bijective_lhSum (q + i)).1 h1) ⟨i, Nat.le_add_left _ _⟩
  have h3 : ∀ m, m = q → c i m = c' i m → c i q = c' i q := by
    rintro _ rfl h
    exact h
  exact h3 _ (Nat.add_sub_cancel q i) h2

end Chart

/-! ### The classes -/

section Classes

variable {X Y V W : Type} [TopologicalSpace X] [TopologicalSpace Y] [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {E : ProjectionBundle X V} {E' : ProjectionBundle Y W} {r : ℕ}

/-- **The defining relation of the Stiefel–Whitney classes.** The family of classes
`w_i ∈ Hⁱ(X; 𝔽₂)` satisfies `w₀ = 1`, `w_i = 0` for `i > r`, and
`x^r + π*(w₁) x^{r-1} + ⋯ + π*(w_r) = 0` in the cohomology of the projective bundle
`π : P(E) → X`. -/
structure IsClassFamily (E : ProjectionBundle X V) (r : ℕ) (w : ∀ i, H X i) : Prop where
  /-- The class of degree zero is one. -/
  zero : w 0 = one X
  /-- The classes above the rank are zero. -/
  eq_zero : ∀ i, r < i → w i = 0
  /-- The relation. -/
  relation : ∑ i ∈ Finset.range (r + 1),
    pullRing E.toBase (cls i (w i)) * E.tautRing ^ (r - i) = 0

theorem sum_range_relation (E : ProjectionBundle X V) (r : ℕ) {w : ∀ i, H X i} (h : w 0 = one X) :
    ∑ i ∈ Finset.range (r + 1), pullRing E.toBase (cls i (w i)) * E.tautRing ^ (r - i) =
      ∑ j : Fin r, pullRing E.toBase (cls (r - j) (w (r - j))) * E.tautRing ^ (j : ℕ) +
        E.tautRing ^ r := by
  rw [Finset.sum_range_succ', h, cls_one, map_one, one_mul, Nat.sub_zero, Finset.sum_range,
    ← Equiv.sum_comp Fin.revPerm]
  refine congrArg (· + _) (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [Fin.revPerm_apply, Fin.val_rev, show r - (j + 1) + 1 = r - j by omega,
    show r - (r - j) = j by omega]

/-- The relation as a formula for `x^r`. -/
theorem relation_iff (E : ProjectionBundle X V) (r : ℕ) {w : ∀ i, H X i} (h : w 0 = one X) :
    ∑ i ∈ Finset.range (r + 1), pullRing E.toBase (cls i (w i)) * E.tautRing ^ (r - i) = 0 ↔
      ∑ j : Fin r, pullRing E.toBase (cls (r - j) (w (r - j))) * E.tautRing ^ (j : ℕ) =
        E.tautRing ^ r := by
  rw [E.sum_range_relation r h]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, hRing_add_self]⟩
  exact add_right_cancel (h.trans (hRing_add_self _).symm)

/-- **Naturality of the relation** for a fibrewise injective map of bundles of the same rank. -/
theorem IsClassFamily.pull {g : C(X, Y)} (φ : FiberMap g E E') {w : ∀ i, H Y i}
    (h : IsClassFamily E' r w) : IsClassFamily E r fun i ↦ pull g R i (w i) where
  zero := by rw [h.zero, pull_one]
  eq_zero i hi := by rw [h.eq_zero i hi, map_zero]
  relation := by
    have h1 := congrArg (pullRing φ.projMap) h.relation
    rw [map_zero, map_sum] at h1
    refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_) h1
    rw [map_mul, map_pow, tautRing, tautRing, pullRing_cls φ.projMap, φ.pull_projMap,
      ← pullRing_comp, φ.toBase_projMap, pullRing_comp, pullRing_cls g]

/-- The Stiefel–Whitney classes of a bundle in a space of finite dimension satisfy the relation. -/
theorem HasRank.isClassFamily [FiniteDimensional ℝ V] (hr : E.HasRank r) :
    IsClassFamily E r hr.sw where
  zero := hr.sw_zero
  eq_zero _ hi := hr.sw_eq_zero hi
  relation := by
    have h := hr.eval₂_swPoly
    rw [swPoly, Polynomial.eval₂_finsetSum] at h
    refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_) h
    rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow]

variable [CompleteSpace V] [CompleteSpace W]

/-- **Uniqueness** of the classes with the defining relation. -/
theorem HasFiniteRank.eq_of_isClassFamily (hr : E.HasFiniteRank r) {w w' : ∀ i, H X i}
    (h : IsClassFamily E r w) (h' : IsClassFamily E r w') : w = w' := by
  have h1 := hr.ring_coeff_unique (((E.relation_iff r h.zero).1 h.relation).trans
    ((E.relation_iff r h'.zero).1 h'.relation).symm)
  funext i
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rw [h.zero, h'.zero]
  rcases lt_or_ge r i with hr | hir
  · rw [h.eq_zero i hr, h'.eq_zero i hr]
  · have h2 := congrFun h1 ⟨r - i, by omega⟩
    have h3 : ∀ m, m = i → cls m (w m) = cls m (w' m) → cls i (w i) = cls i (w' i) := by
      rintro _ rfl h
      exact h
    exact cls_injective i (h3 _ (Nat.sub_sub_self hir) h2)

/-- **Existence** of the classes with the defining relation. -/
theorem HasFiniteRank.exists_isClassFamily (hr : E.HasFiniteRank r) :
    ∃ w : ∀ i, H X i, IsClassFamily E r w := by
  obtain ⟨a, ha⟩ := (hr.bijective_lhSum r).2 (mono E.taut r)
  let c : ℕ → HRing X := fun j ↦ if h : j < r then cls (r - j) (a ⟨⟨j, h⟩, h.le⟩) else 0
  let w : ∀ i, H X i
    | 0 => one X
    | i + 1 => if i + 1 ≤ r then c (r - (i + 1)) (i + 1) else 0
  have hc (j : Fin r) : cls (r - j) (w (r - j)) = c j := by
    obtain ⟨i, hi⟩ : ∃ i, r - j = i + 1 := ⟨r - j - 1, by omega⟩
    have h1 : c j = cls (r - j) (a ⟨j, j.2.le⟩) := dite_eq_left j.2
    have h2 : w (i + 1) = c j (i + 1) := by
      refine (ite_eq_left (by omega)).trans ?_
      rw [show r - (i + 1) = j by omega]
    have h3 : ∀ m (y : H X m), m = i + 1 → cls (i + 1) ((cls m y : HRing X) (i + 1)) = cls m y := by
      rintro _ y rfl
      rw [cls_apply_same]
    rw [hi, h2, h1, h3 _ _ hi]
  refine ⟨w, rfl, fun i hi ↦ ?_, (E.relation_iff r rfl).2 ?_⟩
  · obtain ⟨i, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    exact ite_eq_right (by omega)
  · rw [tautRing, ← cls_mono, ← ha, lhSum_apply, map_sum]
    refine (Fintype.sum_equiv (Equiv.subtypeUnivEquiv fun i : Fin r ↦ i.2.le) _ _ fun i ↦ ?_).symm
    rw [Equiv.subtypeUnivEquiv_apply, hc, show c i.1 = cls (r - i.1) (a i) from dite_eq_left i.1.2,
      pullRing_cls, ← cls_mono]
    exact (cls_mul (Nat.sub_add_cancel i.2) _ _).symm

/-- **The Stiefel–Whitney classes** `w_i(E) ∈ Hⁱ(X; 𝔽₂)` of a bundle `E` with fibres of dimension
`r` in a Hilbert space: the classes with the relation
`x^r + π*(w₁(E)) x^{r-1} + ⋯ + π*(w_r(E)) = 0` in the cohomology of the projective bundle. -/
def HasFiniteRank.sw (hr : E.HasFiniteRank r) : ∀ i, H X i := hr.exists_isClassFamily.choose

theorem HasFiniteRank.isClassFamily_sw (hr : E.HasFiniteRank r) : IsClassFamily E r hr.sw :=
  hr.exists_isClassFamily.choose_spec

@[simp] theorem HasFiniteRank.sw_zero (hr : E.HasFiniteRank r) : hr.sw 0 = one X :=
  hr.isClassFamily_sw.zero

theorem HasFiniteRank.sw_eq_zero (hr : E.HasFiniteRank r) {i : ℕ} (hi : r < i) : hr.sw i = 0 :=
  hr.isClassFamily_sw.eq_zero i hi

/-- For a bundle in a space of finite dimension this is the definition of
`ProjectionBundle.HasRank.sw`. -/
theorem HasFiniteRank.sw_eq [FiniteDimensional ℝ V] (hr : E.HasFiniteRank r) (hr' : E.HasRank r) :
    hr.sw = hr'.sw :=
  hr.eq_of_isClassFamily hr.isClassFamily_sw hr'.isClassFamily

/-- **Naturality of the Stiefel–Whitney classes.** For bundles `E` over `X` and `E'` over `Y` with
fibres of the same dimension and a fibrewise isomorphism `E → E'` over `g : X → Y`,
`g*(w_i(E')) = w_i(E)`. -/
theorem HasFiniteRank.pull_sw (hr : E.HasFiniteRank r) (hr' : E'.HasFiniteRank r) {g : C(X, Y)}
    (φ : FiberMap g E E') (i : ℕ) : pull g R i (hr'.sw i) = hr.sw i :=
  congrFun (hr.eq_of_isClassFamily (hr'.isClassFamily_sw.pull φ) hr.isClassFamily_sw) i

/-- The total Stiefel–Whitney class `w(E) = 1 + w₁(E) + ⋯ + w_r(E)`. -/
def HasFiniteRank.totalSW (hr : E.HasFiniteRank r) : HRing X :=
  ∑ i ∈ Finset.range (r + 1), cls i (hr.sw i)

/-- The components of the total class. -/
@[simp] theorem HasFiniteRank.totalSW_apply (hr : E.HasFiniteRank r) (n : ℕ) :
    hr.totalSW n = hr.sw n := by
  rw [totalSW, DFinsupp.finsetSum_apply]
  by_cases hn : n ≤ r
  · rw [Finset.sum_eq_single n fun j _ hj ↦ cls_apply_ne hj.symm _, cls_apply_same]
    exact fun h ↦ absurd (Finset.mem_range.2 (by omega)) h
  · rw [hr.sw_eq_zero (not_le.1 hn)]
    exact Finset.sum_eq_zero fun j hj ↦ cls_apply_ne (by have := Finset.mem_range.1 hj; omega) _

/-- Naturality of the total class. -/
theorem HasFiniteRank.pullRing_totalSW (hr : E.HasFiniteRank r) (hr' : E'.HasFiniteRank r)
    {g : C(X, Y)} (φ : FiberMap g E E') : pullRing g hr'.totalSW = hr.totalSW :=
  DFinsupp.ext fun n ↦ by rw [pullRing_apply, totalSW_apply, totalSW_apply, hr.pull_sw hr' φ]

theorem HasFiniteRank.totalSW_eq [FiniteDimensional ℝ V] (hr : E.HasFiniteRank r)
    (hr' : E.HasRank r) : hr.totalSW = hr'.totalSW :=
  DFinsupp.ext fun n ↦ by rw [totalSW_apply, HasRank.totalSW_apply, hr.sw_eq hr']

end Classes

end TopComb.ProjectionBundle
