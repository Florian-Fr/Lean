module

public import TopComb.BurnsideRingLie.Functoriality
public import TopComb.BurnsideRing.MultiplicativeInduction
public import TopComb.TransformationGroups.Coinduction
public import TopComb.TransformationGroups.Mostow

/-!
# Multiplicative induction for the Burnside ring of a compact Lie group

T. tom Dieck, *Transformation Groups* (de Gruyter, 1987), (2.16) (p. 244). Let `G` be a compact Lie
group and `K` a closed subgroup of finite index. For a `K`-space `X` let `m_K^G X = Hom_K(G, X)` be
the `G`-space of the `K`-maps `G → X` (`Coinduced K X`, tom Dieck I (4.10)).

* `IsGENR.coinduced`: if `X` is a `K`-ENR, then `m_K^G X` is a `G`-ENR;
* `Coinduced.exists_homeomorph_fixedPoints`: `(m_K^G X)^H = ∏ X^{K(i)}`, the product over the
  `K`-orbits `K/K(i)` of `G/H`;
* `IsENR.eulerChar_pi`: the Euler characteristic of a finite product;
* `LieBurnsideRing.mulInd K`: the map `m_K^G : A(K) → A(G)`, `[X] ↦ [m_K^G X]`, with
  `mulInd_mul`, `mulInd_one`, and `mark_mulInd`: `φ_H(m_K^G x) = ∏ φ_{K(i)}(x)`.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction

universe u

namespace TopComb

open Cech

/-! ### Coordinates of `Hom_K(G, X)` -/

namespace Coinduced

section Coordinates

variable {G : Type*} [Group G] (K : Subgroup G)

/-- The set `K\G` of right cosets. -/
abbrev RightCosets : Type _ := Quotient (QuotientGroup.rightRel K)

/-- The representative of the right coset `K a`. -/
def cosetRep (a : G) : G := (Quotient.mk (QuotientGroup.rightRel K) a).out

/-- The element `k(a) ∈ K` with `a = k(a) t`, `t` the representative of `K a`. -/
def cosetFactor (a : G) : K := ⟨a * (cosetRep K a)⁻¹, by
  have h : (QuotientGroup.rightRel K) (cosetRep K a) a := Quotient.exact (Quotient.out_eq _)
  exact QuotientGroup.rightRel_apply.1 h⟩

variable {K}

/-- `k(a) t = a` for the representative `t` of `K a`. -/
theorem cosetFactor_mul_cosetRep (a : G) : (cosetFactor K a : G) * cosetRep K a = a :=
  inv_mul_cancel_right _ _

/-- `K (k a) = K a` for `k ∈ K`. -/
theorem mk_mul_eq (k : K) (a : G) : (Quotient.mk (QuotientGroup.rightRel K) (k * a) :
    RightCosets K) = Quotient.mk _ a :=
  Quotient.sound (QuotientGroup.rightRel_apply.2 (by simp))

/-- The representatives of `K (k a)` and of `K a` agree for `k ∈ K`. -/
theorem cosetRep_mul (k : K) (a : G) : cosetRep K (k * a) = cosetRep K a :=
  congrArg Quotient.out (mk_mul_eq k a)

/-- `k(h a) = h k(a)` for `h ∈ K`. -/
theorem cosetFactor_mul (k : K) (a : G) : cosetFactor K (k * a) = k * cosetFactor K a :=
  Subtype.ext (by
    change (k : G) * a * (cosetRep K (k * a))⁻¹ = k * (a * (cosetRep K a)⁻¹)
    rw [cosetRep_mul, mul_assoc])

/-- The right coset of the representative of `q` is `q`. -/
theorem mk_out (q : RightCosets K) :
    (Quotient.mk (QuotientGroup.rightRel K) q.out : RightCosets K) = q := Quotient.out_eq q

/-- `k(t) = 1` for the representative `t` of a right coset. -/
theorem cosetFactor_out (q : RightCosets K) : cosetFactor K q.out = 1 :=
  Subtype.ext (by
    change q.out * (cosetRep K q.out)⁻¹ = 1
    rw [cosetRep, mk_out, mul_inv_cancel])

/-- `K a g = K t g` for the representative `t` of `K a`. -/
theorem mk_cosetRep_mul (a g : G) : (Quotient.mk (QuotientGroup.rightRel K) (cosetRep K a * g) :
    RightCosets K) = Quotient.mk _ (a * g) := by
  rw [← mk_mul_eq (cosetFactor K a) (cosetRep K a * g), ← mul_assoc, cosetFactor_mul_cosetRep]

/-- `k(a) k(t g) = k(a g)` for the representative `t` of `K a`. -/
theorem cosetFactor_mul_cosetFactor (a g : G) :
    cosetFactor K a * cosetFactor K (cosetRep K a * g) = cosetFactor K (a * g) := by
  rw [← cosetFactor_mul, ← mul_assoc, cosetFactor_mul_cosetRep]

variable {X : Type*} [MulAction K X]

/-- The `K`-map `G → X` with prescribed values at the representatives of the right cosets. -/
def ofCoords (v : RightCosets K → X) : Coinduced K X :=
  ⟨fun a => cosetFactor K a • v (Quotient.mk _ a), fun k a => by
    rw [cosetFactor_mul, mk_mul_eq, mul_smul]⟩

/-- The values of a `K`-map `G → X` at the representatives of the right cosets. -/
def coords (f : Coinduced K X) : RightCosets K → X := fun q => f q.out

/-- The value at `a` of the `K`-map with the values `v(q)` at the representatives is `k(a) v(K a)`.
-/
theorem ofCoords_apply (v : RightCosets K → X) (a : G) :
    ofCoords v a = cosetFactor K a • v (Quotient.mk _ a) := rfl

/-- `f(a) = k(a) f(t)` for a `K`-map `f` and the representative `t` of `K a`. -/
theorem apply_eq (f : Coinduced K X) (a : G) : f a = cosetFactor K a • f (cosetRep K a) := by
  rw [← f.map_mul, cosetFactor_mul_cosetRep]

/-- The action of `G` in coordinates: `(g f)(t) = k(t g) f(t')` for the representative `t'` of `K t
g`. -/
theorem coords_smul (g : G) (f : Coinduced K X) (q : RightCosets K) :
    coords (g • f) q = cosetFactor K (q.out * g) • coords f (Quotient.mk _ (q.out * g)) :=
  f.apply_eq (q.out * g)

/-- A `K`-map `G → X` is determined by its values at the representatives. -/
def equivCoords : Coinduced K X ≃ (RightCosets K → X) where
  toFun := coords
  invFun := ofCoords
  left_inv f := ext fun a => (f.apply_eq a).symm
  right_inv v := funext fun q => by
    change cosetFactor K q.out • v (Quotient.mk _ q.out) = v q
    rw [cosetFactor_out, one_smul, mk_out]

variable [TopologicalSpace X]

/-- The values of a `K`-map at the representatives depend continuously on the map. -/
theorem continuous_coords : Continuous (coords : Coinduced K X → RightCosets K → X) :=
  continuous_pi fun q => continuous_apply q.out

/-- A `K`-map depends continuously on its values at the representatives. -/
theorem continuous_ofCoords [ContinuousConstSMul K X] :
    Continuous (ofCoords : (RightCosets K → X) → Coinduced K X) :=
  continuous_iff.2 fun _ => (_root_.continuous_apply _).const_smul _

/-- `Hom_K(G, X)` is homeomorphic to the product of copies of `X` indexed by `K\G`. -/
def homeomorphCoords [ContinuousConstSMul K X] : Coinduced K X ≃ₜ (RightCosets K → X) where
  toEquiv := equivCoords
  continuous_toFun := continuous_coords
  continuous_invFun := continuous_ofCoords

variable [TopologicalSpace G] [IsTopologicalGroup G]

/-- The map `a ↦ K a` is locally constant for an open subgroup `K`. -/
theorem isLocallyConstant_mk (hK : IsOpen (K : Set G)) :
    IsLocallyConstant (Quotient.mk (QuotientGroup.rightRel K) : G → RightCosets K) := by
  refine IsLocallyConstant.iff_exists_open _ |>.2 fun a => ⟨(fun b => b * a⁻¹) ⁻¹' K,
    hK.preimage (continuous_mul_const _), by simp, fun b hb => ?_⟩
  exact (mk_mul_eq ⟨b * a⁻¹, hb⟩ a).symm.trans (by simp) |>.symm

/-- The map `a ↦ k(a)` is continuous for an open subgroup `K`. -/
theorem continuous_cosetFactor (hK : IsOpen (K : Set G)) : Continuous (cosetFactor K) :=
  (continuous_id.mul (((isLocallyConstant_mk hK).comp Quotient.out).continuous.inv)).subtype_mk _

end Coordinates

/-! ### `Hom_K(G, X)` as a `G`-ENR -/

section Retract

variable {G : Type*} [Group G] {K : Subgroup G}

/-- A subgroup of finite index has finitely many right cosets. -/
instance finite_rightCosets [K.FiniteIndex] : Finite (RightCosets K) :=
  Finite.of_equiv _ (QuotientGroup.quotientRightRelEquivQuotientLeftRel K).symm

variable [K.FiniteIndex] {m : ℕ}

attribute [local instance] Fintype.ofFinite

/-- **The induced representation** `Hom_K(G, V) = V^{K\G}` of an orthogonal representation `V` of
`K`: `(g v)(q) = k(t g) v(K t g)` for the representative `t` of `q`. -/
def coindRep (ρ : K →* Matrix.orthogonalGroup (Fin m) ℝ) :
    ContRepresentation ℝ G (RightCosets K → EuclideanSpace ℝ (Fin m)) :=
  .ofMonoidHom
    { toFun := fun g => ContinuousLinearMap.pi fun q =>
        (orthogonalOp ρ (cosetFactor K (q.out * g))).comp
          (ContinuousLinearMap.proj (Quotient.mk _ (q.out * g)))
      map_one' := ContinuousLinearMap.ext fun v => funext fun q => by
        change orthogonalOp ρ (cosetFactor K (q.out * 1)) (v (Quotient.mk _ (q.out * 1))) = v q
        rw [mul_one, cosetFactor_out, mk_out, orthogonalOp_one]
        rfl
      map_mul' := fun g h => ContinuousLinearMap.ext fun v => funext fun q => by
        change orthogonalOp ρ (cosetFactor K (q.out * (g * h)))
            (v (Quotient.mk _ (q.out * (g * h)))) =
          orthogonalOp ρ (cosetFactor K (q.out * g)) (orthogonalOp ρ
            (cosetFactor K (cosetRep K (q.out * g) * h))
              (v (Quotient.mk _ (cosetRep K (q.out * g) * h))))
        rw [mk_cosetRep_mul, ← mul_assoc, ← cosetFactor_mul_cosetFactor, orthogonalOp_mul]
        rfl }

omit [K.FiniteIndex] in
/-- The formula for the induced representation in coordinates. -/
theorem coindRep_apply (ρ : K →* Matrix.orthogonalGroup (Fin m) ℝ) (g : G)
    (v : RightCosets K → EuclideanSpace ℝ (Fin m)) (q : RightCosets K) :
    coindRep ρ g v q =
      orthogonalOp ρ (cosetFactor K (q.out * g)) (v (Quotient.mk _ (q.out * g))) := rfl

variable [TopologicalSpace G] [IsTopologicalGroup G]

/-- The induced representation is continuous for an open subgroup `K`. -/
theorem continuous_coindRep (hK : IsOpen (K : Set G))
    {ρ : K →* Matrix.orthogonalGroup (Fin m) ℝ} (hρ : Continuous ρ) :
    Continuous (coindRep ρ : ContRepresentation ℝ G _) := by
  refine continuous_clm_apply.2 fun v => continuous_pi fun q => ?_
  have hm : Continuous fun g : G => q.out * g := continuous_const.mul continuous_id
  exact ((continuous_orthogonalOp ρ hρ).comp ((continuous_cosetFactor hK).comp hm)).clm_apply
    (((isLocallyConstant_mk hK).comp v).continuous.comp hm)

end Retract

end Coinduced

/-- **Coinduction of `K`-ENRs** (tom Dieck, *Transformation Groups*, proof of (2.16) (p. 244)): for
an open subgroup `K` of finite index in a compact group `G` and a `K`-ENR `X`, the space
`m_K^G X = Hom_K(G, X)` is a `G`-ENR. -/
theorem IsGENR.coinduced {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] {K : Subgroup G} [K.FiniteIndex] (hK : IsOpen (K : Set G)) {X : Type*}
    [TopologicalSpace X] [MulAction K X] (h : IsGENR K X) : IsGENR G (Coinduced K X) := by
  classical
  let _ := Fintype.ofFinite (Coinduced.RightCosets K)
  have := h.continuousSMul
  rcases h with h | ⟨m, ρ, e, N, r, hρ, he, heG, hN, heN, hNG, hr, hre, hrG⟩
  · exact Or.inl ⟨fun f => h.false (f 1)⟩
  obtain ⟨M, τ, E, hτ, hE⟩ := exists_orthogonalOp_of_contRepresentation (Coinduced.coindRep ρ)
    (Coinduced.continuous_coindRep hK hρ)
  let W := Coinduced.RightCosets K → EuclideanSpace ℝ (Fin m)
  let j : Coinduced K X → W := fun f q => e (Coinduced.coords f q)
  let O : Set W := Set.pi univ fun _ => N
  let s : W → Coinduced K X := fun v => Coinduced.ofCoords fun q => r (v q)
  have hO : IsOpen O := isOpen_set_pi finite_univ fun _ _ => hN
  have hjO : ∀ f, j f ∈ O := fun f q _ => heN (mem_range_self _)
  have hsj : ∀ f, s (j f) = f := fun f => by
    refine Eq.trans (congrArg Coinduced.ofCoords (funext fun q => hre _)) ?_
    exact Coinduced.equivCoords.left_inv f
  have hs : ContinuousOn s O := by
    refine Coinduced.continuous_ofCoords.comp_continuousOn (continuousOn_pi.2 fun q => ?_)
    exact hr.comp (_root_.continuous_apply q).continuousOn fun v hv => hv q (mem_univ q)
  have hj : Continuous j := continuous_pi fun q => he.continuous.comp
    ((_root_.continuous_apply q).comp Coinduced.continuous_coords)
  have hje : IsEmbedding j := by
    have : IsEmbedding fun f => (⟨j f, hjO f⟩ : O) :=
      .of_leftInverse (f := fun v : O => s v) hsj hs.domRestrict (hj.subtype_mk _)
    exact IsEmbedding.subtypeVal.comp this
  have hjG : ∀ (g : G) f, j (g • f) = Coinduced.coindRep ρ g (j f) := fun g f => funext fun q => by
    rw [Coinduced.coindRep_apply, ← heG, ← Coinduced.coords_smul]
  have hOG : ∀ g : G, ∀ v ∈ O, Coinduced.coindRep ρ g v ∈ O := fun g v hv q _ => by
    rw [Coinduced.coindRep_apply]
    exact hNG _ _ (hv _ (mem_univ _))
  have hsG : ∀ g : G, ∀ v ∈ O, s (Coinduced.coindRep ρ g v) = g • s v := fun g v hv =>
    Coinduced.ext fun a => by
      change Coinduced.cosetFactor K a • r (Coinduced.coindRep ρ g v (Quotient.mk _ a)) =
        Coinduced.cosetFactor K (a * g) • r (v (Quotient.mk _ (a * g)))
      rw [Coinduced.coindRep_apply, hrG _ _ (hv _ (mem_univ _)), ← mul_smul]
      change (Coinduced.cosetFactor K a * Coinduced.cosetFactor K (Coinduced.cosetRep K a * g)) •
        r (v (Quotient.mk _ (Coinduced.cosetRep K a * g))) = _
      rw [Coinduced.cosetFactor_mul_cosetFactor, Coinduced.mk_cosetRep_mul]
  refine Or.inr ⟨M, τ, E ∘ j, E.symm ⁻¹' O, s ∘ E.symm, hτ, E.toHomeomorph.isEmbedding.comp hje,
    fun g f => ?_, hO.preimage E.symm.continuous, ?_, fun g v hv => ?_,
    hs.comp E.symm.continuous.continuousOn fun v hv => hv, fun f => ?_, fun g v hv => ?_⟩
  · rw [Function.comp_apply, hjG, hE]
    rfl
  · rintro _ ⟨f, rfl⟩
    rw [mem_preimage, Function.comp_apply, E.symm_apply_apply]
    exact hjO f
  · have : E.symm (orthogonalOp τ g v) = Coinduced.coindRep ρ g (E.symm v) :=
      E.injective (by rw [E.apply_symm_apply, hE, E.apply_symm_apply])
    rw [mem_preimage, this]
    exact hOG g _ hv
  · rw [Function.comp_apply, Function.comp_apply, E.symm_apply_apply, hsj]
  · have : E.symm (orthogonalOp τ g v) = Coinduced.coindRep ρ g (E.symm v) :=
      E.injective (by rw [E.apply_symm_apply, hE, E.apply_symm_apply])
    rw [Function.comp_apply, this, hsG g _ hv]
    rfl

/-! ### Fixed point sets of `Hom_K(G, X)` -/

/-- **The fixed point sets of `Hom_K(G, X)`** (tom Dieck, *Transformation Groups*, proof of (2.16)
(p. 244)): `Hom_K(G, X)^H ≅ ∏ X^{K(i)}`, the product over the `K`-orbits `K/K(i)` of `G/H`, with
`K(i)` the stabilizer in `K` of the chosen point of the orbit. The map evaluates at representatives
of these points. -/
theorem Coinduced.exists_homeomorph_fixedPoints {G : Type*} [Group G] (K : Subgroup G)
    (H : Subgroup G) {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [MulAction K X] [ContinuousConstSMul K X] :
    ∃ e : fixedSubMulAction H (Coinduced K X) ≃ₜ
        ∀ ω : orbitRel.Quotient K (G ⧸ H), fixedSubMulAction (stabilizer K ω.out) X,
      ∀ f ω, (e f ω : X) = (f : Coinduced K X) ω.out.out := by
  have hsplit : ∀ a : G, ∃ (k : K) (h : H), a = k *
      (Quotient.mk (orbitRel K (G ⧸ H)) (a : G ⧸ H)).out.out * h := fun a => by
    obtain ⟨k, hk⟩ : ∃ k : K, k • (Quotient.mk (orbitRel K (G ⧸ H)) (a : G ⧸ H)).out =
        (a : G ⧸ H) := mem_orbit_iff.1 (mem_orbit_symm.1 (orbitRel_apply.1 (Quotient.mk_out _)))
    set q := (Quotient.mk (orbitRel K (G ⧸ H)) (a : G ⧸ H)).out
    have hq : ((k * q.out : G) : G ⧸ H) = (a : G ⧸ H) := by
      refine Eq.trans ?_ hk
      conv_rhs => rw [← QuotientGroup.out_eq' q]
      rfl
    exact ⟨k, ⟨_, QuotientGroup.eq.1 hq⟩, (mul_inv_cancel_left _ _).symm⟩
  have hfix : ∀ (f : fixedSubMulAction H (Coinduced K X)) (a : G) (h : H),
      (f : Coinduced K X) (a * h) = (f : Coinduced K X) a := fun f a h =>
    congrArg (fun f : Coinduced K X => f a) (f.2 h h.2)
  have hstab : ∀ (ω : orbitRel.Quotient K (G ⧸ H)) (k : K) (h : H),
      (k : G) * ω.out.out * h = ω.out.out → k ∈ stabilizer K ω.out := fun ω k h hk => by
    rw [mem_stabilizer_iff]
    conv_rhs => rw [← QuotientGroup.out_eq' ω.out]
    conv_lhs => rw [← QuotientGroup.out_eq' ω.out]
    refine (QuotientGroup.eq.2 ?_ : ((k * ω.out.out : G) : G ⧸ H) = _)
    rw [← eq_inv_mul_of_mul_eq hk]
    exact h.2
  let F : fixedSubMulAction H (Coinduced K X) →
      ∀ ω : orbitRel.Quotient K (G ⧸ H), fixedSubMulAction (stabilizer K ω.out) X := fun f ω =>
    ⟨(f : Coinduced K X) ω.out.out, fun k hk => by
      have h : ((k * ω.out.out : G) : G ⧸ H) = (ω.out.out : G ⧸ H) := by
        have h' : k • ω.out = ω.out := hk
        conv_rhs at h' => rw [← QuotientGroup.out_eq' ω.out]
        conv_lhs at h' => rw [← QuotientGroup.out_eq' ω.out]
        exact h'
      rw [← (f : Coinduced K X).map_mul]
      have := hfix f (k * ω.out.out) ⟨_, QuotientGroup.eq.1 h⟩
      rw [← this, mul_inv_cancel_left]⟩
  have hF : Continuous F := continuous_pi fun ω => Continuous.subtype_mk
    ((Coinduced.continuous_apply _).comp continuous_subtype_val) _
  have hFi : Function.Injective F := fun f f' hff => Subtype.ext (Coinduced.ext fun a => by
    obtain ⟨k, h, ha⟩ := hsplit a
    have := congrArg Subtype.val (congrFun hff (Quotient.mk _ (a : G ⧸ H)))
    change (f : Coinduced K X) _ = (f' : Coinduced K X) _ at this
    rw [ha, hfix, hfix, Coinduced.map_mul, Coinduced.map_mul]
    exact congrArg (k • ·) this)
  have hFs : Function.Surjective F := fun x => by
    have key : ∀ (ω : orbitRel.Quotient K (G ⧸ H)) (k k' : K) (h h' : H),
        (k : G) * ω.out.out * h = k' * ω.out.out * h' → k • (x ω : X) = k' • (x ω : X) := by
      intro ω k k' h h' hk
      rw [← inv_smul_eq_iff, ← mul_smul]
      refine (x ω).2 _ (hstab ω (k'⁻¹ * k) (h * h'⁻¹) ?_)
      calc ((k'⁻¹ * k : K) : G) * ω.out.out * ((h * h'⁻¹ : H) : G)
          = (k' : G)⁻¹ * (k * ω.out.out * h) * (h' : G)⁻¹ := by simp [mul_assoc]
        _ = ω.out.out := by rw [hk]; simp [mul_assoc]
    choose k h hkh using hsplit
    have key2 : ∀ (a b : G) (c : K) (d : H), b = c * a * d →
        k b • (x (Quotient.mk _ (b : G ⧸ H)) : X) =
          c • k a • (x (Quotient.mk _ (a : G ⧸ H)) : X) := by
      intro a b c d hb
      have hab : (Quotient.mk (orbitRel K (G ⧸ H)) (b : G ⧸ H)) = Quotient.mk _ (a : G ⧸ H) := by
        refine Quotient.sound (orbitRel_apply.2 ⟨c, ?_⟩)
        exact QuotientGroup.eq.2 (by simp [hb, mul_assoc])
      have h1 := hkh b
      rw [hab] at h1 ⊢
      rw [← mul_smul]
      refine key _ _ _ (h b) (h a * d) ?_
      rw [← h1, hb]
      conv_lhs => rw [hkh a]
      simp [mul_assoc]
    refine ⟨⟨⟨fun a => k a • (x (Quotient.mk _ (a : G ⧸ H)) : X), fun c a => ?_⟩, fun d hd => ?_⟩,
      ?_⟩
    · exact key2 a _ c 1 (by simp)
    · exact Coinduced.ext fun a => (key2 a _ 1 ⟨d, hd⟩ (by simp)).trans (one_smul _ _)
    · refine funext fun ω => Subtype.ext ?_
      change k ω.out.out • (x (Quotient.mk _ (ω.out.out : G ⧸ H)) : X) = x ω
      have hω : (Quotient.mk (orbitRel K (G ⧸ H)) (ω.out.out : G ⧸ H)) = ω := by
        rw [QuotientGroup.out_eq', Quotient.out_eq]
      have h1 := hkh ω.out.out
      rw [hω] at h1 ⊢
      exact (key ω _ 1 (h ω.out.out) 1 (by rw [← h1]; simp)).trans (one_smul _ _)
  have : CompactSpace (Coinduced K X) := Coinduced.homeomorphCoords.symm.compactSpace
  have : T2Space (Coinduced K X) := Coinduced.homeomorphCoords.symm.t2Space
  have hcl : IsClosed (fixedSubMulAction H (Coinduced K X) : Set (Coinduced K X)) := by
    have : (fixedSubMulAction H (Coinduced K X) : Set (Coinduced K X)) =
        ⋂ (h : H) (a : G), {f | f (a * h) = f a} := by
      ext f
      simp only [mem_iInter]
      exact ⟨fun hf h a => congrArg (fun f : Coinduced K X => f a) (hf h h.2),
        fun hf h hh => Coinduced.ext fun a => hf ⟨h, hh⟩ a⟩
    rw [this]
    exact isClosed_iInter fun h => isClosed_iInter fun a =>
      isClosed_eq (Coinduced.continuous_apply _) (Coinduced.continuous_apply _)
  have : CompactSpace (fixedSubMulAction H (Coinduced K X)) :=
    isCompact_iff_compactSpace.1 hcl.isCompact
  exact ⟨(Equiv.ofBijective F ⟨hFi, hFs⟩).toHomeomorphOfIsInducing
    (hF.isClosedEmbedding hFi).isInducing, fun _ _ => rfl⟩

/-! ### Euler characteristics of finite products -/

/-- **The Euler characteristic of a finite product** of compact Euclidean neighbourhood retracts is
the product of the Euler characteristics. -/
theorem IsENR.eulerChar_pi {ι : Type} [Fintype ι] (Y : ι → Type) [∀ i, TopologicalSpace (Y i)]
    [∀ i, CompactSpace (Y i)] (h : ∀ i, IsENR (Y i)) :
    IsENR (∀ i, Y i) ∧ eulerChar (∀ i, Y i) ∅ = ∏ i, eulerChar (Y i) ∅ := by
  classical
  have key : ∀ s : Finset ι, IsENR (∀ i : s, Y i) ∧
      eulerChar (∀ i : s, Y i) ∅ = ∏ i ∈ s, eulerChar (Y i) ∅ := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have : Unique (∀ i : (∅ : Finset ι), Y i) :=
        { default := fun i => (Finset.notMem_empty _ i.2).elim
          uniq := fun f => funext fun i => (Finset.notMem_empty _ i.2).elim }
      refine ⟨?_, ?_⟩
      · exact isENR_of_retraction (F := ℝ) (g := fun _ => 0) continuous_const isOpen_univ
          (fun _ => mem_univ _) (r := fun _ => default) continuousOn_const
          fun _ => Subsingleton.elim _ _
      · rw [(eulerChar_of_finite _).2, Nat.card_unique, Finset.prod_empty, Nat.cast_one]
    | insert a s ha ih =>
      let e : (∀ i : (insert a s : Finset ι), Y i) ≃ₜ Y a × ∀ i : s, Y i :=
        { toFun := fun f => (f ⟨a, Finset.mem_insert_self a s⟩,
            fun i => f ⟨i, Finset.mem_insert_of_mem i.2⟩)
          invFun := fun p i => if hi : a = (i : ι) then cast (congrArg Y hi) p.1 else
            p.2 ⟨i, (Finset.mem_insert.1 i.2).resolve_left (Ne.symm hi)⟩
          left_inv := fun f => funext fun ⟨i, hi⟩ => by
            by_cases h : a = i
            · subst h
              simp
            · simp [h]
          right_inv := fun p => Prod.ext (by simp) (funext fun ⟨i, hi⟩ => by
            have : a ≠ i := fun h => ha (h ▸ hi)
            simp [this])
          continuous_toFun := by fun_prop
          continuous_invFun := continuous_pi fun ⟨i, hi⟩ => by
            by_cases h : a = i
            · subst h
              simpa using continuous_fst
            · simp only [h, dite_false]
              exact (_root_.continuous_apply _).comp continuous_snd }
      refine ⟨((h a).prod ih.1).of_homeomorph e.symm, ?_⟩
      rw [eulerChar_eq_of_homeomorph e (B := ∅) preimage_empty, IsENR.eulerChar_prod (h a) ih.1,
        ih.2, Finset.prod_insert ha]
  let e : (∀ i : (Finset.univ : Finset ι), Y i) ≃ₜ ∀ i, Y i :=
    { toFun := fun f i => f ⟨i, Finset.mem_univ i⟩
      invFun := fun f i => f i
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact ⟨(key _).1.of_homeomorph e,
    (eulerChar_eq_of_homeomorph e preimage_empty).symm.trans (key Finset.univ).2⟩

/-! ### Multiplicative induction -/

namespace LieBurnsideRing

attribute [local instance] finiteFixedOrbits_of_fact

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [hG : Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)]
  (K : SubgroupSpace G) [K.toSubgroup.FiniteIndex]

omit [CompactSpace G] [T2Space G] hG in
/-- A closed subgroup of finite index is open. -/
theorem isOpen_of_finiteIndex : IsOpen (K.toSubgroup : Set G) :=
  Subgroup.isOpen_of_isClosed_of_finiteIndex _ K.isClosed_toSubgroup

omit [T2Space G] hG in
/-- **The `G`-space `m_K^G X = Hom_K(G, X)`** for a closed subgroup `K` of finite index and a
compact `K`-ENR `X`. -/
def _root_.TopComb.CompactGENR.mulInd (X : CompactGENR K.toSubgroup) : CompactGENR G where
  carrier := Coinduced K.toSubgroup X
  compact :=
    have := X.isGENR.continuousSMul
    Coinduced.homeomorphCoords.symm.compactSpace
  isGENR := X.isGENR.coinduced (isOpen_of_finiteIndex K)

/-- The isotropy groups of the `K`-space `G/H`, for closed subgroups `K` and `H` of `G`: the
isotropy group of `gH` is `K ∩ gHg⁻¹`. -/
def orbitStabilizer (K H : SubgroupSpace G) (q : G ⧸ H.toSubgroup) : SubgroupSpace K.toSubgroup :=
  have : IsClosed (H.toSubgroup : Set G) := H.isClosed_toSubgroup
  .mk (stabilizer K.toSubgroup q) (isClosed_stabilizer_of_continuousSMul q)

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] hG [TopologicalSpace G] in
/-- `G/H` has only finitely many `K`-orbits if `K` has finite index. -/
theorem _root_.TopComb.finite_orbitRel_quotient_of_finiteIndex (K H : Subgroup G)
    [K.FiniteIndex] : Finite (orbitRel.Quotient K (G ⧸ H)) :=
  Finite.of_surjective (α := Coinduced.RightCosets K)
    (Quotient.lift (fun a : G => Quotient.mk (orbitRel K (G ⧸ H)) (a : G ⧸ H)) fun a b hab =>
      (Quotient.sound (orbitRel_apply.2 ⟨⟨_, QuotientGroup.rightRel_apply.1 hab⟩, by
        change ((b * a⁻¹ * a : G) : G ⧸ H) = b
        rw [inv_mul_cancel_right]⟩)).symm) fun ω => by
    induction ω using Quotient.inductionOn with | h q => ?_
    induction q using QuotientGroup.induction_on with | H a => ?_
    exact ⟨Quotient.mk _ a, rfl⟩

omit [T2Space G] hG in
/-- **The Euler characteristics of `Hom_K(G, X)^H`** (tom Dieck, *Transformation Groups*, proof of
(2.16) (p. 244)): `χ(Hom_K(G, X)^H) = ∏ χ(X^{K(i)})`, the product over the `K`-orbits `K/K(i)` of
`G/H`. -/
theorem _root_.TopComb.CompactGENR.fixedEulerChar_mulInd (X : CompactGENR K.toSubgroup)
    (H : SubgroupSpace G) : fixedEulerChar H.toSubgroup (X.mulInd K) =
      ∏ᶠ ω : orbitRel.Quotient K.toSubgroup (G ⧸ H.toSubgroup),
        fixedEulerChar (orbitStabilizer K H ω.out).toSubgroup X := by
  have := X.isGENR.continuousSMul
  have := X.isGENR.isENR.metrizableSpace
  have := finite_orbitRel_quotient_of_finiteIndex K.toSubgroup H.toSubgroup
  let _ := Fintype.ofFinite (orbitRel.Quotient K.toSubgroup (G ⧸ H.toSubgroup))
  have : ∀ L : Subgroup K.toSubgroup, CompactSpace (fixedSubMulAction L X) := fun L =>
    isCompact_iff_compactSpace.1 (isClosed_fixedSubMulAction (H := L) (X := X)).isCompact
  obtain ⟨e, -⟩ := Coinduced.exists_homeomorph_fixedPoints K.toSubgroup H.toSubgroup (X := X)
  rw [finprod_eq_prod_of_fintype]
  exact (eulerChar_eq_of_homeomorph e preimage_empty).trans
    (IsENR.eulerChar_pi _ fun ω => (X.isGENR.fixedPoints _).isENR).2

/-- **Multiplicative induction** (tom Dieck, *Transformation Groups*, (2.16) (p. 244)): for a closed
subgroup `K` of finite index in a compact Lie group `G`, the map `m_K^G : A(K) → A(G)`,
`[X] ↦ [Hom_K(G, X)]`. -/
def mulInd (x : LieBurnsideRing K.toSubgroup) : LieBurnsideRing G :=
  ofGENR ((Function.surjInv ofGENR_surjective x).mulInd K)

/-- `φ_H(m_K^G x) = ∏ φ_{K(i)}(x)`, the product over the `K`-orbits `K/K(i)` of `G/H`. -/
theorem mark_mulInd (H : SubgroupSpace G) (x : LieBurnsideRing K.toSubgroup) :
    mark H (mulInd K x) = ∏ᶠ ω : orbitRel.Quotient K.toSubgroup (G ⧸ H.toSubgroup),
      mark (orbitStabilizer K H ω.out) x := by
  rw [mulInd, mark_ofGENR, CompactGENR.fixedEulerChar_mulInd]
  refine finprod_congr fun ω => ?_
  rw [← mark_ofGENR, Function.surjInv_eq ofGENR_surjective]

/-- `m_K^G[X] = [Hom_K(G, X)]`. -/
theorem mulInd_ofGENR (X : CompactGENR K.toSubgroup) :
    mulInd K (ofGENR X) = ofGENR (X.mulInd K) :=
  ext_mark fun H => by
    rw [mark_mulInd, mark_ofGENR, CompactGENR.fixedEulerChar_mulInd]
    rfl

/-- **Multiplicative induction preserves products** (tom Dieck, *Transformation Groups*, (2.16)
(p. 244)): `m_K^G(x y) = m_K^G(x) m_K^G(y)`. -/
theorem mulInd_mul (x y : LieBurnsideRing K.toSubgroup) :
    mulInd K (x * y) = mulInd K x * mulInd K y :=
  ext_mark fun H => by
    have := finite_orbitRel_quotient_of_finiteIndex K.toSubgroup H.toSubgroup
    rw [map_mul, mark_mulInd, mark_mulInd, mark_mulInd,
      ← finprod_mul_distrib (toFinite _) (toFinite _)]
    exact finprod_congr fun ω => map_mul _ x y

/-- `m_K^G(1) = 1`. -/
theorem mulInd_one : mulInd K 1 = 1 :=
  ext_mark fun H => by
    rw [mark_mulInd, map_one, finprod_congr fun ω => map_one _, finprod_one]

end LieBurnsideRing

end TopComb
