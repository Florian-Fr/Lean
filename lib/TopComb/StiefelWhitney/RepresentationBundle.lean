module

public import TopComb.StiefelWhitney.ProjectiveFibration
public import TopComb.Covering.Pullback
public import TauCeti.Topology.Covering.BalancedProduct.Basic

/-!
# Stiefel–Whitney classes of a representation

Let a group `G` act on a space `P` by a covering space action with orbit space `X`, and let `ρ` be
an orthogonal representation of `G` on a real vector space `U` of dimension `r ≥ 1`. The bundle
`P ×_G U → X` has the Stiefel–Whitney classes `w_i(P, ρ) ∈ Hⁱ(X; 𝔽₂)`. They are defined here without
hypotheses on the base `X`, in particular for a contractible space `P` and the classifying space
`X = P/G`, by the relation in the cohomology of the projective bundle `P ×_G P(U)`.

* `RepresentationBundle.SphereBundle P ρ`: the space `P ×_G S(U)`, for the unit sphere `S(U)`;
  `RepresentationBundle.ProjectiveBundle P ρ`: its quotient `P ×_G P(U)` by the antipodal action;
* `RepresentationBundle.exists_chart`: the projective bundle is locally trivial;
* `RepresentationBundle.fibration`: the Leray–Hirsch theorem for this bundle, and
  `RepresentationBundle.sw`: the classes;
* `RepresentationBundle.pull_sw`: naturality, for a map `P' → P` that is equivariant along a
  homomorphism `φ : K → G`, and a representation of `K` isomorphic to `ρ ∘ φ`;
* `RepresentationBundle.sw_eq_of_frame`: if a vector bundle `B` over `X`, given as a family of
  projections, is isomorphic to `P ×_G U`, then the classes agree with those of `B`;
* `RepresentationBundle.sw_eq_zero_of_fixed`: if the invariant vectors of `U` contain a subspace of
  dimension `k + 1`, then `w_i = 0` for `i ≥ r - k`.
-/

@[expose] public section

noncomputable section

open Module Metric Topology MulAction
open scoped RealInnerProductSpace
open TopComb.Height TopComb.Height.DoubleCover TopComb.Examples _root_.TopComb.Geometry
open TopComb.Postnikov (pull pull_comp pull_id)

namespace TopComb.RepresentationBundle

variable {G K P P' X X' U U' : Type} [Group G] [Group K] [MulAction G P] [MulAction K P']
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [NormedAddCommGroup U'] [InnerProductSpace ℝ U']

/-! ### The sphere bundle -/

/-- The map of the unit spheres that is given by a linear isometry. -/
def unitMap (A : U →ₗᵢ[ℝ] U') : C(sphere (0 : U) 1, sphere (0 : U') 1) :=
  ⟨fun u ↦ ⟨A u, by simp⟩, by fun_prop⟩

@[simp] theorem coe_unitMap (A : U →ₗᵢ[ℝ] U') (u : sphere (0 : U) 1) :
    (unitMap A u : U') = A u := rfl

theorem unitMap_neg (A : U →ₗᵢ[ℝ] U') (u : sphere (0 : U) 1) : unitMap A (-u) = -unitMap A u :=
  Subtype.ext (map_neg A u.1)

/-- The product `P × S(U)`. -/
def Cover (P : Type) (_ρ : G →* (U ≃ₗᵢ[ℝ] U)) : Type := P × sphere (0 : U) 1

variable (ρ : G →* (U ≃ₗᵢ[ℝ] U)) (ρ' : K →* (U' ≃ₗᵢ[ℝ] U'))

instance [TopologicalSpace P] : TopologicalSpace (Cover P ρ) :=
  inferInstanceAs (TopologicalSpace (P × sphere (0 : U) 1))

/-- The diagonal action of `G` on `P × S(U)`. -/
instance : MulAction G (Cover P ρ) where
  smul g z := (g • z.1, unitMap (ρ g).toLinearIsometry z.2)
  one_smul z := Prod.ext (one_smul G z.1) (Subtype.ext (by
    change ρ 1 z.2.1 = z.2.1
    rw [map_one]
    rfl))
  mul_smul g h z := Prod.ext (mul_smul g h z.1) (Subtype.ext (by
    change ρ (g * h) z.2.1 = ρ g (ρ h z.2.1)
    rw [map_mul]
    rfl))

theorem smul_def (g : G) (z : Cover P ρ) :
    g • z = (g • z.1, unitMap (ρ g).toLinearIsometry z.2) := rfl

instance [TopologicalSpace P] [ContinuousConstSMul G P] : ContinuousConstSMul G (Cover P ρ) :=
  ⟨fun g ↦ ((continuous_const_smul g).comp continuous_fst).prodMk
    ((unitMap (ρ g).toLinearIsometry).continuous.comp continuous_snd)⟩

/-- **The sphere bundle** `P ×_G S(U)`. -/
def SphereBundle (P : Type) [MulAction G P] (ρ : G →* (U ≃ₗᵢ[ℝ] U)) : Type :=
  orbitRel.Quotient G (Cover P ρ)

/-- The antipodal action on `P ×_G S(U)`. -/
instance : MulAction ℤˣ (SphereBundle P ρ) where
  smul e := Quotient.map (fun z : Cover P ρ ↦ ((z.1, e • z.2) : Cover P ρ)) fun a b ⟨g, hg⟩ ↦ by
    refine ⟨g, ?_⟩
    rw [← hg]
    refine Prod.ext rfl ?_
    change unitMap (ρ g).toLinearIsometry (e • b.2) = e • unitMap (ρ g).toLinearIsometry b.2
    rcases Int.units_eq_one_or e with rfl | rfl
    · rw [one_smul, one_smul]
    · rw [TauCeti.Sphere.neg_one_smul, TauCeti.Sphere.neg_one_smul, unitMap_neg]
  one_smul z := by
    obtain ⟨z, rfl⟩ := Quotient.mk_surjective z
    exact congrArg (fun u ↦ Quotient.mk (orbitRel G (Cover P ρ)) (z.1, u)) (one_smul ℤˣ z.2)
  mul_smul e e' z := by
    obtain ⟨z, rfl⟩ := Quotient.mk_surjective z
    exact congrArg (fun u ↦ Quotient.mk (orbitRel G (Cover P ρ)) (z.1, u)) (mul_smul e e' z.2)

variable [TopologicalSpace P] [TopologicalSpace P'] [TopologicalSpace X] [TopologicalSpace X']

instance : TopologicalSpace (SphereBundle P ρ) :=
  inferInstanceAs (TopologicalSpace (orbitRel.Quotient G (Cover P ρ)))

/-- The point `[p, u]` of `P ×_G S(U)`. -/
def mk : C(P × sphere (0 : U) 1, SphereBundle P ρ) :=
  ⟨Quotient.mk (orbitRel G (Cover P ρ)), continuous_quot_mk⟩

theorem isOpenQuotientMap_mk [ContinuousConstSMul G P] : IsOpenQuotientMap (mk (P := P) ρ) :=
  MulAction.isOpenQuotientMap_quotientMk (Γ := G) (T := Cover P ρ)

theorem mk_surjective : Function.Surjective (mk (P := P) ρ) := Quotient.mk_surjective

theorem mk_eq_mk_iff {z z' : P × sphere (0 : U) 1} : mk ρ z = mk ρ z' ↔
    ∃ g : G, g • z'.1 = z.1 ∧ unitMap (ρ g).toLinearIsometry z'.2 = z.2 :=
  Quotient.eq''.trans ((orbitRel_apply (G := G) (α := Cover P ρ)).trans
    (exists_congr fun _ ↦ Prod.ext_iff))

theorem mk_smul (g : G) (p : P) (u : sphere (0 : U) 1) :
    mk ρ (g • p, unitMap (ρ g).toLinearIsometry u) = mk ρ (p, u) :=
  (mk_eq_mk_iff ρ).2 ⟨g, rfl, rfl⟩

theorem neg_one_smul_mk (p : P) (u : sphere (0 : U) 1) :
    (-1 : ℤˣ) • mk ρ (p, u) = mk ρ (p, -u) :=
  congrArg (fun u ↦ mk ρ (p, u)) (TauCeti.Sphere.neg_one_smul u)

instance : ContinuousConstSMul ℤˣ (SphereBundle P ρ) := ⟨fun e ↦ by
  have h : Continuous fun z : P × sphere (0 : U) 1 ↦ mk ρ (z.1, e • z.2) :=
    (mk ρ).continuous.comp (continuous_fst.prodMk (continuous_snd.const_smul e))
  exact h.quotient_lift _⟩

/-! ### The projective bundle -/

/-- **The projective bundle** `P ×_G P(U)`, the quotient of `P ×_G S(U)` by the antipodal action. -/
def ProjectiveBundle (P : Type) [MulAction G P] (ρ : G →* (U ≃ₗᵢ[ℝ] U)) : Type :=
  orbitRel.Quotient ℤˣ (SphereBundle P ρ)

instance : TopologicalSpace (ProjectiveBundle P ρ) :=
  inferInstanceAs (TopologicalSpace (orbitRel.Quotient ℤˣ (SphereBundle P ρ)))

/-- The projection `P ×_G S(U) → P ×_G P(U)`. -/
def line : C(SphereBundle P ρ, ProjectiveBundle P ρ) :=
  ⟨Quotient.mk (orbitRel ℤˣ (SphereBundle P ρ)), continuous_quot_mk⟩

variable {q : C(P, X)} (hq : IsQuotientCoveringMap q G) {q' : C(P', X')}
  (hq' : IsQuotientCoveringMap q' K)

include hq in
/-- The projection `P ×_G S(U) → P ×_G P(U)` is a principal double cover. -/
theorem isCover : IsQuotientCoveringMap (line (P := P) ρ) ℤˣ := by
  have := hq.toContinuousConstSMul
  refine TauCeti.isQuotientCoveringMap_quotientMk_of_smul_disjoint fun z ↦ ?_
  obtain ⟨⟨p, u⟩, rfl⟩ := mk_surjective ρ z
  obtain ⟨V, hV, hdisj⟩ := hq.disjoint p
  let W : Set (sphere (0 : U) 1) := {w | 0 < ⟪(u : U), w⟫}
  have hW : W ∈ 𝓝 u := (isOpen_lt continuous_const
    (continuous_const.inner continuous_subtype_val)).mem_nhds (by
      change 0 < ⟪(u : U), u⟫
      rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere]
      norm_num)
  refine ⟨mk ρ '' (V ×ˢ W), (isOpenQuotientMap_mk ρ).isOpenMap.image_mem_nhds
    (prod_mem_nhds hV hW), fun e he ↦ ?_⟩
  rcases Int.units_eq_one_or e with rfl | rfl
  · rfl
  obtain ⟨_, ⟨_, ⟨⟨v, w⟩, ⟨hv, hw⟩, rfl⟩, rfl⟩, ⟨⟨v', w'⟩, ⟨hv', hw'⟩, h⟩⟩ := he
  obtain ⟨g, hg, hg'⟩ := (mk_eq_mk_iff ρ).1 (h.trans (neg_one_smul_mk ρ v w))
  have hg1 : g = 1 := hdisj g ⟨v', ⟨v, hv, hg⟩, hv'⟩
  subst hg1
  have h2 : (w' : U) = -w := by
    have h3 := congrArg Subtype.val hg'
    simp only [map_one] at h3
    exact h3.symm
  have h4 : 0 < ⟪(u : U), w'⟫ := hw'
  rw [h2, inner_neg_right] at h4
  exact absurd (show 0 < ⟪(u : U), w⟫ from hw) (by linarith)

/-- The projection `P ×_G S(U) → X`. -/
def sphereToBase : C(SphereBundle P ρ, X) :=
  ⟨Quotient.lift (fun z : Cover P ρ ↦ q z.1) fun _ b ⟨g, hg⟩ ↦ hg ▸ hq.map_smul g (e := b.1),
    (q.continuous.comp continuous_fst).quotient_lift _⟩

@[simp] theorem sphereToBase_mk (z : P × sphere (0 : U) 1) :
    sphereToBase ρ hq (mk ρ z) = q z.1 := rfl

theorem sphereToBase_neg_one_smul (z : SphereBundle P ρ) :
    sphereToBase ρ hq ((-1 : ℤˣ) • z) = sphereToBase ρ hq z := by
  obtain ⟨⟨p, u⟩, rfl⟩ := mk_surjective ρ z
  rw [neg_one_smul_mk]
  rfl

theorem sphereToBase_factors :
    Function.FactorsThrough (sphereToBase ρ hq) (line (P := P) ρ) := fun a b h ↦ by
  rcases (apply_eq_iff (isCover ρ hq)).1 h with rfl | rfl
  · rfl
  · exact sphereToBase_neg_one_smul ρ hq b

/-- The projection `P ×_G P(U) → X`. -/
def toBase : C(ProjectiveBundle P ρ, X) :=
  (isCover ρ hq).toIsQuotientMap.lift (sphereToBase ρ hq) (sphereToBase_factors ρ hq)

@[simp] theorem toBase_line (z : SphereBundle P ρ) :
    toBase ρ hq (line ρ z) = sphereToBase ρ hq z :=
  DFunLike.congr_fun ((isCover ρ hq).toIsQuotientMap.lift_comp _ (sphereToBase_factors ρ hq)) z

/-- **Local triviality.** Near a point of `X` the bundle `P ×_G P(U)` is a product with `ℝP^d`, for
`dim U = d + 1`, and the class of the double cover restricts to the antipodal class on the
fibres. -/
theorem exists_chart {d : ℕ} (φ : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] U) (x₀ : X) :
    ∃ W : Set X, IsOpen W ∧ x₀ ∈ W ∧ ∃ e : (↥W × RP d) ≃ₜ ↥(toBase ρ hq ⁻¹' W),
      (∀ z, toBase ρ hq (e z).val = z.1.val) ∧ ∀ x : W,
        pull (⟨fun y : RP d ↦ (e (x, y)).val, by fun_prop⟩ : C(RP d, ProjectiveBundle P ρ)) R 1
          (w₁ (isCover ρ hq)) = antipodalClass d := by
  have := hq.toContinuousConstSMul
  obtain ⟨p₀, rfl⟩ := hq.surjective x₀
  obtain ⟨V₀, hV₀, hdisj₀⟩ := hq.disjoint p₀
  let V := interior V₀
  have hV : IsOpen V := isOpen_interior
  have hdisj (g : G) (v v' : V) (h : g • (v : P) = v') : g = 1 :=
    hdisj₀ g ⟨v', ⟨v, interior_subset v.2, h⟩, interior_subset v'.2⟩
  let W : Set X := q '' V
  have hW : IsOpen W := hq.isOpenQuotientMap.isOpenMap V hV
  -- the homeomorphism `V ≃ W`
  let a : V → W := fun v ↦ ⟨q v, v, v.2, rfl⟩
  have ha : IsOpenEmbedding a := by
    refine .of_continuous_injective_isOpenMap
      ((q.continuous.comp continuous_subtype_val).subtype_mk _) (fun v v' h ↦ ?_) fun A hA ↦ ?_
    · obtain ⟨g, hg⟩ := hq.apply_eq_iff_mem_orbit.1 (congrArg Subtype.val h)
      have := hdisj g v' v hg
      subst this
      exact Subtype.ext (hg.symm.trans (one_smul G (v' : P)))
    · have h : a '' A = Subtype.val ⁻¹' (q '' (Subtype.val '' A)) := by
        ext ⟨x, hx⟩
        constructor
        · rintro ⟨v, hv, h⟩
          exact ⟨v, ⟨v, hv, rfl⟩, congrArg Subtype.val h⟩
        · rintro ⟨_, ⟨v, hv, rfl⟩, h⟩
          exact ⟨v, hv, Subtype.ext h⟩
      rw [h]
      exact (hq.isOpenQuotientMap.isOpenMap _ (hV.isOpenMap_subtype_val A hA)).preimage
        continuous_subtype_val
  let α : V ≃ₜ W := (Equiv.ofBijective a ⟨ha.injective, fun ⟨x, v, hv, h⟩ ↦
    ⟨⟨v, hv⟩, Subtype.ext h⟩⟩).toHomeomorphOfContinuousOpen ha.continuous ha.isOpenMap
  -- the chart of the sphere bundle
  let ψ : V × Sphere d → SphereBundle P ρ := fun z ↦ mk ρ (z.1, unitMap φ.toLinearIsometry z.2)
  have hψ : Continuous ψ := (mk ρ).continuous.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk
      ((unitMap φ.toLinearIsometry).continuous.comp continuous_snd))
  have hψinj : Function.Injective ψ := fun ⟨v, s⟩ ⟨v', s'⟩ h ↦ by
    obtain ⟨g, hg, hg'⟩ := (mk_eq_mk_iff ρ).1 h
    have h1 := hdisj g v' v hg
    subst h1
    have h2 := congrArg Subtype.val hg'
    simp only [map_one] at h2
    exact Prod.ext (Subtype.ext (hg.symm.trans (one_smul G (v' : P))))
      (Subtype.ext (φ.injective h2.symm))
  let β : sphere (0 : U) 1 ≃ₜ Sphere d :=
    { toFun := unitMap φ.symm.toLinearIsometry
      invFun := unitMap φ.toLinearIsometry
      left_inv := fun u ↦ Subtype.ext (φ.apply_symm_apply u.1)
      right_inv := fun u ↦ Subtype.ext (φ.symm_apply_apply u.1)
      continuous_toFun := ContinuousMap.continuous _
      continuous_invFun := ContinuousMap.continuous _ }
  have hψopen : IsOpenMap ψ := (isOpenQuotientMap_mk ρ).isOpenMap.comp
    (hV.isOpenMap_subtype_val.prodMap β.symm.isOpenMap)
  have hrange : Set.range ψ = line ρ ⁻¹' (toBase ρ hq ⁻¹' W) := by
    ext z
    rw [Set.mem_preimage, Set.mem_preimage, toBase_line]
    constructor
    · rintro ⟨⟨v, s⟩, rfl⟩
      exact ⟨v, v.2, rfl⟩
    · obtain ⟨⟨p, u⟩, rfl⟩ := mk_surjective ρ z
      rintro ⟨v, hv, h⟩
      obtain ⟨g, rfl⟩ := hq.apply_eq_iff_mem_orbit.1 h
      refine ⟨(⟨g • p, hv⟩, β (unitMap (ρ g).toLinearIsometry u)), ?_⟩
      refine Eq.trans ?_ (mk_smul ρ g p u)
      exact congrArg (fun w ↦ mk ρ (g • p, w)) (β.symm_apply_apply _)
  let h : (V × Sphere d) ≃ₜ ↥(line ρ ⁻¹' (toBase ρ hq ⁻¹' W)) :=
    (IsOpenEmbedding.of_continuous_injective_isOpenMap hψ hψinj
      hψopen).isEmbedding.toHomeomorph.trans (.setCongr hrange)
  have hneg (v : V) (s : Sphere d) :
      (h (v, (-1 : ℤˣ) • s)).val = (-1 : ℤˣ) • (h (v, s)).val := by
    change mk ρ ((v : P), unitMap φ.toLinearIsometry _) =
      (-1 : ℤˣ) • mk ρ ((v : P), unitMap φ.toLinearIsometry s)
    rw [neg_one_smul_mk, TauCeti.Sphere.neg_one_smul, unitMap_neg]
  -- the chart of the projective bundle
  have hq₁ : IsQuotientMap (Prod.map (id : V → V) (projection d)) :=
    (IsOpenQuotientMap.id.prodMap (antipodal_principal d).isOpenQuotientMap).isQuotientMap
  have hq₂ : IsQuotientMap ((toBase ρ hq ⁻¹' W).restrictPreimage (line ρ)) :=
    (isCover ρ hq).toIsQuotientMap.restrictPreimage_isOpen (hW.preimage (toBase ρ hq).continuous)
  have hbase (z : V × Sphere d) : toBase ρ hq (line ρ (h z).val) = q z.1 := toBase_line ρ hq _
  obtain ⟨e, he⟩ := exists_homeomorph_of_isQuotientMap_of_homeomorph hq₁ hq₂ h fun a b ↦ by
    obtain ⟨v, s⟩ := a
    obtain ⟨v', s'⟩ := b
    constructor
    · intro hab
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hab
      obtain rfl : v = v' := h1
      refine Subtype.ext ((apply_eq_iff (isCover ρ hq)).2 ?_)
      rcases (apply_eq_iff (antipodal_principal d)).1 h2 with rfl | rfl
      · exact .inl rfl
      · exact .inr (hneg v s')
    · intro hab
      have h1 : line ρ (h (v, s)).val = line ρ (h (v', s')).val := congrArg Subtype.val hab
      obtain rfl : v = v' := ha.injective (Subtype.ext (by
        change q v = q v'
        rw [← hbase (v, s), ← hbase (v', s'), h1]))
      refine Prod.ext rfl ((apply_eq_iff (antipodal_principal d)).2 ?_)
      have hinj (w w' : Sphere d) (hw : (h (v, w)).val = (h (v, w')).val) : w = w' :=
        congrArg Prod.snd (h.injective (Subtype.ext hw))
      rcases (apply_eq_iff (isCover ρ hq)).1 h1 with h2 | h2
      · exact .inl (hinj _ _ h2)
      · exact .inr (hinj _ _ (h2.trans (hneg v s').symm))
  have he' (v : V) (s : Sphere d) : (e (v, projection d s)).val = line ρ (h (v, s)).val :=
    congrArg Subtype.val (he (v, s))
  refine ⟨W, hW, ⟨p₀, mem_interior_iff_mem_nhds.2 hV₀, rfl⟩,
    (α.symm.prodCongr (.refl _)).trans e, ?_, fun x ↦ ?_⟩
  · rintro ⟨x, y⟩
    obtain ⟨s, rfl⟩ := (antipodal_principal d).surjective y
    refine (congrArg (toBase ρ hq) (he' (α.symm x) s)).trans ((hbase _).trans ?_)
    exact congrArg Subtype.val (α.apply_symm_apply x)
  · exact w₁_natural (antipodal_principal d) (isCover ρ hq)
      ⟨fun s ↦ (h (α.symm x, s)).val, by fun_prop⟩
      ⟨fun y : RP d ↦ (((α.symm.prodCongr (.refl _)).trans e) (x, y)).val, by fun_prop⟩
      (fun s ↦ (he' (α.symm x) s).symm) (hneg (α.symm x))

/-! ### The classes -/

section Classes

variable [FiniteDimensional ℝ U] [Nontrivial U] [FiniteDimensional ℝ U'] [Nontrivial U']

/-- **The Leray–Hirsch theorem for `P ×_G P(U)`**: the powers `1, t, …, t^{r-1}` of the class `t` of
the double cover `P ×_G S(U) → P ×_G P(U)`, `r = dim U`, are a basis over the cohomology of `X`. -/
def fibration : ProjectiveFibration (ProjectiveBundle P ρ) X (finrank ℝ U) where
  proj := toBase ρ hq
  taut := w₁ (isCover ρ hq)
  bijective_sum := by
    obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (finrank_pos (R := ℝ) (M := U)).ne'
    have φ := (stdOrthonormalBasis ℝ U).repr.symm
    rw [hd] at φ ⊢
    exact (ProjectiveFibration.ofLerayHirsch _ _
      (Bundle.bijective_lh _ _ _ (exists_chart ρ hq φ))).bijective_sum

/-- **The Stiefel–Whitney classes** `w_i(P, ρ) ∈ Hⁱ(X; 𝔽₂)` of the bundle `P ×_G U` over `X`. -/
def sw (i : ℕ) : H X i := (fibration ρ hq).sw i

@[simp] theorem sw_zero : sw ρ hq 0 = one X := rfl

/-- The classes vanish above the dimension of the representation. -/
theorem sw_eq_zero {i : ℕ} (hi : finrank ℝ U < i) : sw ρ hq i = 0 :=
  ProjectiveFibration.sw_eq_zero _ hi

/-- The map `[p, u] ↦ [f p, A u]` of the sphere bundles that is given by an equivariant map
`f : P' → P` and an equivariant isometry `A : U' → U`. -/
def sphereMap (φ : K →* G) (f : C(P', P)) (hf : ∀ k p, f (k • p) = φ k • f p) (A : U' →ₗᵢ[ℝ] U)
    (hA : ∀ k u, A (ρ' k u) = ρ (φ k) (A u)) : C(SphereBundle P' ρ', SphereBundle P ρ) :=
  ⟨Quotient.lift (fun z : Cover P' ρ' ↦ mk ρ (f z.1, unitMap A z.2)) (by
    rintro _ b ⟨k, rfl⟩
    refine (mk_eq_mk_iff ρ).2 ⟨φ k, (hf k b.1).symm, Subtype.ext (hA k b.2.1).symm⟩),
    ((mk ρ).continuous.comp ((f.continuous.comp continuous_fst).prodMk
      ((unitMap A).continuous.comp continuous_snd))).quotient_lift _⟩

/-- **Naturality.** Let `f : P' → P` be equivariant along `φ : K → G`, let `g : X' → X` be the map
of the orbit spaces, and let `A : U' → U` be an isometry of representations. Then
`g*(w_i(P, ρ)) = w_i(P', ρ')`. -/
theorem pull_sw (φ : K →* G) (f : C(P', P)) (hf : ∀ k p, f (k • p) = φ k • f p)
    (A : U' ≃ₗᵢ[ℝ] U) (hA : ∀ k u, A (ρ' k u) = ρ (φ k) (A u)) (g : C(X', X))
    (hg : ∀ p, g (q' p) = q (f p)) (i : ℕ) : pull g R i (sw ρ hq i) = sw ρ' hq' i := by
  let m := sphereMap ρ ρ' φ f hf A.toLinearIsometry hA
  have hm (z : SphereBundle P' ρ') : m ((-1 : ℤˣ) • z) = (-1 : ℤˣ) • m z := by
    obtain ⟨⟨p, u⟩, rfl⟩ := mk_surjective ρ' z
    rw [neg_one_smul_mk]
    refine Eq.trans ?_ (neg_one_smul_mk ρ (f p) (unitMap A.toLinearIsometry u)).symm
    exact congrArg (fun w ↦ mk ρ (f p, w)) (unitMap_neg _ _)
  refine (fibration ρ' hq').pull_sw (fibration ρ hq) A.toLinearEquiv.finrank_eq g
    (coverMap (isCover ρ' hq') (isCover ρ hq) m hm) ?_ (pull_coverMap _ _ _ hm) i
  ext y
  obtain ⟨z, rfl⟩ := (isCover ρ' hq').surjective y
  obtain ⟨⟨p, u⟩, rfl⟩ := mk_surjective ρ' z
  rw [ContinuousMap.comp_apply, coverMap_apply, ContinuousMap.comp_apply]
  change toBase ρ hq (line ρ (m (mk ρ' (p, u)))) = g (toBase ρ' hq' (line ρ' (mk ρ' (p, u))))
  rw [toBase_line, toBase_line]
  exact (hg p).symm

/-- **Comparison with bundles in a trivial bundle.** Let `B` be a vector bundle over `X`, given as a
family of projections, with an isomorphism `P ×_G U ≅ B`, given by injective linear maps `T_p` from
`U` onto the fibre of `B` over the image of `p`, with `T_{gp} ρ_g = T_p`. Then the classes of
`P ×_G U` are the Stiefel–Whitney classes of `B`. -/
theorem sw_eq_of_frame {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {B : ProjectionBundle X V} {r : ℕ} (hr : B.HasRank r)
    (hU : finrank ℝ U = r) (T : C(P, U →L[ℝ] V)) (hT : ∀ p, Function.Injective (T p))
    (hB : ∀ p u, T p u ∈ B.fiber (q p)) (hG : ∀ (g : G) p u, T (g • p) (ρ g u) = T p u) (i : ℕ) :
    sw ρ hq i = hr.sw i := by
  have hne (p : P) (u : sphere (0 : U) 1) : T p u ≠ 0 :=
    (map_ne_zero_iff _ (hT p)).2 (ne_zero_of_mem_unit_sphere u)
  let m : C(SphereBundle P ρ, B.Sph) :=
    ⟨Quotient.lift (fun z : Cover P ρ ↦ ProjectionBundle.Sph.of (q z.1)
        (‖T z.1 z.2‖⁻¹ • T z.1 z.2)
        ((B.fiber _).smul_mem _ (hB z.1 z.2))
        (norm_smul_inv_norm (hne z.1 z.2))) (by
      rintro _ b ⟨g, rfl⟩
      have h : T (g • b.1) (ρ g b.2.1) = T b.1 b.2 := hG g b.1 b.2
      refine ProjectionBundle.Sph.ext (hq.map_smul g) ?_
      change ‖T (g • b.1) (ρ g b.2.1)‖⁻¹ • T (g • b.1) (ρ g b.2.1) = _
      rw [h]
      rfl), by
      have h : Continuous fun z : P × sphere (0 : U) 1 ↦ T z.1 z.2 :=
        (T.continuous.comp continuous_fst).clm_apply
          (continuous_subtype_val.comp continuous_snd)
      exact Continuous.quotient_lift (ProjectionBundle.Sph.continuous_iff.2
        ⟨q.continuous.comp continuous_fst,
          (h.norm.inv₀ fun z ↦ norm_ne_zero_iff.2 (hne z.1 z.2)).smul h⟩) _⟩
  have hm (z : SphereBundle P ρ) : m ((-1 : ℤˣ) • z) = (-1 : ℤˣ) • m z := by
    obtain ⟨⟨p, u⟩, rfl⟩ := mk_surjective ρ z
    rw [neg_one_smul_mk]
    refine ProjectionBundle.Sph.ext rfl ?_
    rw [ProjectionBundle.Sph.vec_neg_one_smul]
    change ‖T p (-u.1)‖⁻¹ • T p (-u.1) = -(‖T p u‖⁻¹ • T p u)
    rw [map_neg, norm_neg, smul_neg]
  rw [← ProjectiveFibration.sw_ofHasRank hr]
  refine ((fibration ρ hq).pull_sw (.ofHasRank hr) hU (.id X)
    (coverMap (isCover ρ hq) B.isCover m hm) ?_ (pull_coverMap _ _ _ hm) i).symm.trans
      (pull_id _)
  ext y
  obtain ⟨z, rfl⟩ := (isCover ρ hq).surjective y
  obtain ⟨⟨p, u⟩, rfl⟩ := mk_surjective ρ z
  rw [ContinuousMap.comp_apply, coverMap_apply]
  exact (ProjectionBundle.toBase_line _ _).trans (toBase_line ρ hq (mk ρ (p, u))).symm

/-- **Invariant vectors.** If `ρ` fixes the vectors of a subspace of dimension `k + 1`, then the
classes `w_i` vanish for `i ≥ dim U - k`. -/
theorem sw_eq_zero_of_fixed {k : ℕ} (L : EuclideanSpace ℝ (Fin (k + 1)) →ₗᵢ[ℝ] U)
    (hL : ∀ g v, ρ g (L v) = L v) {i : ℕ} (hi : finrank ℝ U ≤ i + k) : sw ρ hq i = 0 := by
  have hc : IsQuotientMap (q.prodMap (.id (Sphere k))) :=
    (hq.isOpenQuotientMap.prodMap .id).isQuotientMap
  have hf : Function.FactorsThrough ((mk ρ).comp ((ContinuousMap.id P).prodMap (unitMap L)))
      (q.prodMap (.id (Sphere k))) := fun ⟨p, s⟩ ⟨p', s'⟩ h ↦ by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    obtain rfl : s = s' := h2
    obtain ⟨g, hg⟩ := hq.apply_eq_iff_mem_orbit.1 h1
    exact (mk_eq_mk_iff ρ).2 ⟨g, hg, Subtype.ext (hL g s.1)⟩
  let a : C(X × Sphere k, SphereBundle P ρ) := hc.lift _ hf
  have ha (p : P) (s : Sphere k) : a (q p, s) = mk ρ (p, unitMap L s) :=
    DFunLike.congr_fun (hc.lift_comp _ hf) (p, s)
  have hneg (x : X) (s : Sphere k) : a (x, -s) = (-1 : ℤˣ) • a (x, s) := by
    obtain ⟨p, rfl⟩ := hq.surjective x
    rw [ha, ha, neg_one_smul_mk, unitMap_neg]
  let hP := ConnectedCover.Pull.quotient (antipodal_principal k)
    (.snd : C(X × RP k, RP k))
  let b : C(ConnectedCover.Pull (antipodal_principal k) (.snd : C(X × RP k, RP k)),
      SphereBundle P ρ) :=
    a.comp ((ContinuousMap.fst.comp (ConnectedCover.Pull.fst _ _)).prodMk
      (ConnectedCover.Pull.snd _ _))
  have hb (z) : b ((-1 : ℤˣ) • z) = (-1 : ℤˣ) • b z := by
    refine Eq.trans ?_ (hneg z.1.1.1 z.1.2)
    exact congrArg (fun s ↦ a (z.1.1.1, s)) (TauCeti.Sphere.neg_one_smul z.1.2)
  refine (fibration ρ hq).sw_eq_zero_of_section (coverMap hP (isCover ρ hq) b hb) ?_ ?_ hi
  · ext y
    obtain ⟨z, rfl⟩ := hP.surjective y
    rw [ContinuousMap.comp_apply, coverMap_apply]
    refine (toBase_line ρ hq _).trans ?_
    obtain ⟨p, hp⟩ := hq.surjective z.1.1.1
    change sphereToBase ρ hq (a (z.1.1.1, z.1.2)) = z.1.1.1
    rw [← hp, ha]
    rfl
  · refine (pull_coverMap hP (isCover ρ hq) b hb).trans ?_
    exact (w₁_natural hP (antipodal_principal k) (ConnectedCover.Pull.snd _ _) .snd
      (fun z ↦ z.2.symm) fun _ ↦ rfl).symm

end Classes

end TopComb.RepresentationBundle
