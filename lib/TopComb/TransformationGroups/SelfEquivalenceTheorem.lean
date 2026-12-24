module

public import TopComb.TransformationGroups.SelfEquivalenceTransport

/-!
# Self-equivalences of `Y(ρ, (Q, f))`: Theorem V.7.1

G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972), Theorem V.7.1
(p. 262). For the `G`-space `Y = Y(ρ, (Q, f))` over `X` given by a principal `N(H)/H`-bundle
`P → X₁` and an `S`-reduction `f : Q → P|B₁`, `S = [N(H) ∩ N(K)]/H`, the natural map

  `π₀Γ(Map^G(ρ, ρ); S-Map^G(ξ, ξ)) → π₀Homeo_X^G(Y)`

is bijective. Surjectivity: a self-equivalence `θ` is, on the tube `M_π ×_S Q`, a
`Homeo_I^G(M_π)`-equivalence; Theorem V.3.3(b) and the Straightening Lemma V.4.1 deform it to an
`S`-equivalence, the deformation extends across the collar, and an equivariant self-map of `Y`
over `X` which is an `S`-equivalence on the tube comes from an automorphism of `P` carrying `f(Q)`
into itself. Injectivity: a homotopy of self-equivalences between induced ones is deformed, by the
relative form of the same argument over `B × I`, into a chain of three homotopies through induced
self-equivalences.

* `TopComb.proj_secondClassTubeHomeomorph_mk`: `[m, q]` lies over `c(p_Q(q), 1 - height(m))`.
* `TopComb.tubeRestrict`: the restriction of a self-map of `Y` over `X` to the tube.
* `TopComb.exists_secondClassSelfEquiv_rel`: surjectivity.
* `TopComb.secondClassAut_rel_of_selfEquiv_rel`: injectivity.
* `TopComb.secondClassSelfEquivClasses`, `TopComb.bijective_secondClassSelfEquivClasses`: the map
  on classes and Theorem V.7.1.
-/

@[expose] public section

noncomputable section

open Set Topology Function MulAction TauCeti TauCeti.MappingCylinder
open scoped unitInterval TopComb.CompactOpenHomeomorph TopComb.SecondClassification

namespace TopComb

open MappingCylinder

namespace SpaceOver

variable {G : Type*} [Group G] {X : Type*} [TopologicalSpace X] {τ : X → OrbitType G}
  {W : Type*} [TopologicalSpace W] [MulAction G W]

/-- Self-equivalences are bijective. -/
theorem IsSelfEquivalence.bijective {s : SpaceOver τ W} {f : C(W, W)}
    (h : s.IsSelfEquivalence f) : Bijective f := by
  obtain ⟨⟨e, he⟩, -⟩ := h
  rw [← he]
  exact EquivLike.bijective e

end SpaceOver

section Second

attribute [local instance] balancedProductSMulLeft

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {H K : Subgroup G} (hHK : H ≤ K)
  {B X : Type*} [TopologicalSpace B] [TopologicalSpace X] (c : BoundaryCollar B X)
  {τ : X → OrbitType G}
  {P : Type*} [TopologicalSpace P] [MulAction (NormalizerQuotient H) P] {pP : P → c.regular}
  (hP : HasEquivariantCharts (NormalizerQuotient H) pP)
  {Q : Type*} [TopologicalSpace Q] [MulAction (normalizerInfQuotient hHK) Q] {pQ : Q → B}
  {f : Q → regularTop c hP}
  (hf : IsReduction (normalizerInfQuotient hHK) pQ (regularTopProj c hP) f)
  (hτH : ∀ x, (∀ b, x ≠ c.onI (b, 0)) → τ x = OrbitType.mk H)
  (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
  (hH : IsClosed (H : Set G)) (hK : IsClosed (K : Set G))
  (hτK : ∀ b, τ (c.onI (b, 0)) = OrbitType.mk K)

set_option quotPrecheck false in
local notation "π₀" => (cosetProjection hHK).toContinuousMap
set_option quotPrecheck false in
local notation "Mπ" => TauCeti.MappingCylinder (cosetProjection hHK).toContinuousMap
set_option quotPrecheck false in
local notation "S" => normalizerInfQuotient hHK
set_option quotPrecheck false in
local notation "Yc" => secondClassSpace hHK c hP hf hτH
set_option quotPrecheck false in
local notation "sY" => secondClassSpaceOver hHK c hP hf hG hH hK hτK hτH
set_option quotPrecheck false in
local notation "tH" => secondClassTubeHomeomorph hHK c hP hf hτH hG hH hK hτK
set_option quotPrecheck false in
local notation "Θ" => secondClassSelfEquiv hHK c hP hf hτH hG hH hK hτK

/-- **The tube lies over the collar** (Bredon, *Introduction to Compact Transformation Groups*,
p. 255): `[m, q] ∈ M_π ×_S Q` lies over `c(p_Q(q), 1 - height(m))`. -/
theorem proj_secondClassTubeHomeomorph_mk (m : Mπ) (q : Q) :
    (sY).proj (tH (BalancedProduct.mk _ m q)) = c.onI (pQ q, σ (height π₀ m)) := by
  induction m using ind with
  | cyl p =>
    obtain ⟨t, a⟩ := p
    rw [coe_secondClassTubeHomeomorph_mkCyl, secondClassSpaceOver_proj, glueProj_cylMap_mkCyl,
      secondClassPsi_secondClassTopHomeomorph, balancedProductMapLeft_mk,
      singularSpaceOver_proj, TopComb.MappingCylinder.height_mkCyl]
  | base y =>
    rw [coe_secondClassTubeHomeomorph_mkBase, secondClassSpaceOver_proj, glueProj_cylMap_mkBase,
      singularSpaceOver_proj, TopComb.MappingCylinder.height_mkBase, unitInterval.symm_one]

theorem proj_secondClassTubeHomeomorph_mk_eq_iff {m m' : Mπ} {q q' : Q} :
    (sY).proj (tH (BalancedProduct.mk _ m q)) = (sY).proj (tH (BalancedProduct.mk _ m' q')) ↔
      height π₀ m = height π₀ m' ∧ pQ q = pQ q' := by
  rw [proj_secondClassTubeHomeomorph_mk, proj_secondClassTubeHomeomorph_mk,
    c.isClosedEmbedding_onI.injective.eq_iff, Prod.mk.injEq, unitInterval.symm_inj, and_comm]

/-- A map of the tube which on each fibre is `[m, q] ↦ [t m, q']` with `t ∈ Homeo_I^G(M_π)` lies
over `X`. -/
theorem proj_secondClassTubeHomeomorph_of_fibrewise
    (Φ : BalancedProduct S Mπ Q → BalancedProduct S Mπ Q)
    (hΦ : ∀ q, ∃ t : straighteningGroup hHK, ∃ q', pQ q' = pQ q ∧
      ∀ m, Φ (BalancedProduct.mk _ m q) = BalancedProduct.mk _ (t • m) q')
    (a : BalancedProduct S Mπ Q) : (sY).proj (tH (Φ a)) = (sY).proj (tH a) := by
  induction a using Quotient.inductionOn with
  | h a =>
  obtain ⟨m, q⟩ := a
  obtain ⟨t, q', hq', ht⟩ := hΦ q
  change (sY).proj (tH (Φ (BalancedProduct.mk _ m q))) = (sY).proj (tH (BalancedProduct.mk _ m q))
  rw [ht, proj_secondClassTubeHomeomorph_mk_eq_iff]
  exact ⟨(mem_equivariantHomeomorphOver.1 t.2).2 m, hq'⟩

section Restrict

variable {Z : Type*} [TopologicalSpace Z]

theorem mem_tube_of_proj (θ : C(Yc × Z, Yc))
    (hθp : ∀ w z, (sY).proj (θ (w, z)) = (sY).proj w) (a : BalancedProduct S Mπ Q) (z : Z) :
    θ (tH a, z) ∈ (sY).proj ⁻¹' range c.onI := by
  rw [Set.mem_preimage, hθp]
  exact (tH a).2

/-- **The restriction of a family `θ_z` of self-maps of `Y` over `X` to the tube**
`M_π ×_S Q ≅ Y|c(B × [0, 1])`. -/
def tubeRestrict (θ : C(Yc × Z, Yc)) (hθp : ∀ w z, (sY).proj (θ (w, z)) = (sY).proj w) :
    C(BalancedProduct S Mπ Q × Z, BalancedProduct S Mπ Q) :=
  ⟨fun p => (tH).symm ⟨θ (tH p.1, p.2),
      mem_tube_of_proj hHK c hP hf hτH hG hH hK hτK θ hθp p.1 p.2⟩,
    (tH).symm.continuous.comp ((θ.continuous.comp ((continuous_subtype_val.comp
      ((tH).continuous.comp continuous_fst)).prodMk continuous_snd)).subtype_mk _)⟩

theorem coe_tubeRestrict (θ : C(Yc × Z, Yc)) (hθp : ∀ w z, (sY).proj (θ (w, z)) = (sY).proj w)
    (a : BalancedProduct S Mπ Q) (z : Z) :
    (tH (tubeRestrict hHK c hP hf hτH hG hH hK hτK θ hθp (a, z)) : Yc) = θ (tH a, z) := by
  change (tH ((tH).symm ⟨θ (tH a, z), _⟩) : Yc) = _
  rw [Homeomorph.apply_symm_apply]

theorem injective_coe_secondClassTubeHomeomorph :
    Injective fun a : BalancedProduct S Mπ Q => (tH a : Yc) :=
  Subtype.val_injective.comp (tH).injective

theorem tubeRestrict_mk_eq
    (θ : C(Yc × Z, Yc)) (hθp : ∀ w z, (sY).proj (θ (w, z)) = (sY).proj w)
    {m m' : Mπ} {q q' : Q} {z : Z}
    (h : tubeRestrict hHK c hP hf hτH hG hH hK hτK θ hθp (BalancedProduct.mk _ m q, z) =
      BalancedProduct.mk _ m' q') :
    height π₀ m' = height π₀ m ∧ pQ q' = pQ q := by
  have h1 := congrArg (sY).proj (coe_tubeRestrict hHK c hP hf hτH hG hH hK hτK θ hθp
    (BalancedProduct.mk _ m q) z)
  rw [hθp, h] at h1
  exact (proj_secondClassTubeHomeomorph_mk_eq_iff hHK c hP hf hτH hG hH hK hτK).1 h1

theorem balancedProj_tubeRestrict
    (θ : C(Yc × Z, Yc)) (hθp : ∀ w z, (sY).proj (θ (w, z)) = (sY).proj w)
    (a : BalancedProduct S Mπ Q) (z : Z) :
    balancedProj _ Mπ pQ (tubeRestrict hHK c hP hf hτH hG hH hK hτK θ hθp (a, z)) =
      balancedProj _ Mπ pQ a := by
  induction a using Quotient.inductionOn with
  | h a =>
  obtain ⟨m, q⟩ := a
  obtain ⟨⟨m', q'⟩, h⟩ := Quotient.exists_rep
    (tubeRestrict hHK c hP hf hτH hG hH hK hτK θ hθp (BalancedProduct.mk _ m q, z))
  have h' := (tubeRestrict_mk_eq hHK c hP hf hτH hG hH hK hτK θ hθp h.symm).2
  change balancedProj _ Mπ pQ (tubeRestrict hHK c hP hf hτH hG hH hK hτK θ hθp
    (BalancedProduct.mk _ m q, z)) = balancedProj _ Mπ pQ (BalancedProduct.mk _ m q)
  rw [← h]
  change balancedProj _ Mπ pQ (BalancedProduct.mk _ m' q') = _
  rw [hf.hasEquivariantCharts.proj_balancedProj_mk, hf.hasEquivariantCharts.proj_balancedProj_mk,
    h']

theorem tubeRestrict_smul
    (θ : C(Yc × Z, Yc)) (hθp : ∀ w z, (sY).proj (θ (w, z)) = (sY).proj w)
    (hθG : ∀ (g : G) w z, θ (g • w, z) = g • θ (w, z)) (g : G)
    (a : BalancedProduct S Mπ Q) (z : Z) :
    tubeRestrict hHK c hP hf hτH hG hH hK hτK θ hθp (g • a, z) =
      g • tubeRestrict hHK c hP hf hτH hG hH hK hτK θ hθp (a, z) := by
  refine injective_coe_secondClassTubeHomeomorph hHK c hP hf hτH hG hH hK hτK ?_
  change (tH (tubeRestrict hHK c hP hf hτH hG hH hK hτK θ hθp (g • a, z)) : Yc) =
    (tH (g • tubeRestrict hHK c hP hf hτH hG hH hK hτK θ hθp (a, z)) : Yc)
  rw [coe_secondClassTubeHomeomorph_smul, coe_tubeRestrict, coe_tubeRestrict,
    coe_secondClassTubeHomeomorph_smul, hθG]

theorem bijective_tubeRestrict
    (θ : C(Yc × Z, Yc)) (hθp : ∀ w z, (sY).proj (θ (w, z)) = (sY).proj w)
    (hθb : ∀ z, Bijective fun w => θ (w, z)) (z : Z) :
    Bijective fun a => tubeRestrict hHK c hP hf hτH hG hH hK hτK θ hθp (a, z) := by
  refine ⟨fun a a' h => injective_coe_secondClassTubeHomeomorph hHK c hP hf hτH hG hH hK hτK
    ((hθb z).1 ?_), fun b => ?_⟩
  · change θ (tH a, z) = θ (tH a', z)
    rw [← coe_tubeRestrict hHK c hP hf hτH hG hH hK hτK θ hθp,
      ← coe_tubeRestrict hHK c hP hf hτH hG hH hK hτK θ hθp]
    exact congrArg (fun a => (tH a : Yc)) h
  · obtain ⟨w, hw⟩ := (hθb z).2 (tH b)
    have hmem : w ∈ (sY).proj ⁻¹' range c.onI := by
      have hw' : θ (w, z) = tH b := hw
      rw [Set.mem_preimage, ← hθp w z, hw']
      exact (tH b).2
    refine ⟨(tH).symm ⟨w, hmem⟩, injective_coe_secondClassTubeHomeomorph hHK c hP hf hτH hG hH hK
      hτK ?_⟩
    change (tH (tubeRestrict hHK c hP hf hτH hG hH hK hτK θ hθp ((tH).symm ⟨w, hmem⟩, z)) : Yc) =
      (tH b : Yc)
    rw [coe_tubeRestrict, Homeomorph.apply_symm_apply]
    exact hw

end Restrict

variable [T2Space P] [T2Space Q]

/-- **Every self-equivalence of `Y(ρ, (Q, f))` is homotopic to an induced one** (Bredon,
*Introduction to Compact Transformation Groups*, Theorem V.7.1 (p. 262), surjectivity). For `B`
hereditarily paracompact and Hausdorff, every self-equivalence `θ` of `Y = Y(ρ, (Q, f))` over `X`
is homotopic through self-equivalences over `X` to the self-equivalence induced by an automorphism
of `P` carrying `f(Q)` into itself. -/
theorem exists_secondClassSelfEquiv_rel (hB : HereditarilyParacompact B) [T2Space B]
    (θ : SpaceOver.SelfEquivalence (sY)) :
    ∃ φ : SecondClassAut c hP f, (SpaceOver.selfEquivalenceSetoid (sY)).r θ (Θ φ) := by
  have := t2Space_secondClassSpace_of_t2Space hHK c hP hf hτH hG hH hK
  have := continuousSMul_secondClassSpace_of_t2Space hHK c hP hf hτH hG hH hK
  have := hB.paracompactSpace
  obtain ⟨hθG, hθp⟩ := (SpaceOver.isSelfEquivalence_iff _ _).1 θ.2
  let θ' : C(Yc × Unit, Yc) := θ.1.comp ContinuousMap.fst
  have hθ'p : ∀ w z, (sY).proj (θ' (w, z)) = (sY).proj w := fun w _ => hθp w
  have hθ'G : ∀ (g : G) w z, θ' (g • w, z) = g • θ' (w, z) := fun g w _ => hθG g w
  have hθ'b : ∀ z : Unit, Bijective fun w => θ' (w, z) := fun _ => θ.2.bijective
  have h := exists_tubeDeformation hHK hG hH hK hf.hasEquivariantCharts
    (tubeRestrict hHK c hP hf hτH hG hH hK hτK θ' hθ'p)
    (fun a z => balancedProj_tubeRestrict hHK c hP hf hτH hG hH hK hτK θ' hθ'p a z)
    (bijective_tubeRestrict hHK c hP hf hτH hG hH hK hτK θ' hθ'p hθ'b)
    (fun g a z => tubeRestrict_smul hHK c hP hf hτH hG hH hK hτK θ' hθ'p hθ'G g a z)
    (fun m q m' q' z h => (tubeRestrict_mk_eq hHK c hP hf hτH hG hH hK hτK θ' hθ'p h).1)
  obtain ⟨Ψ, hΨ0, hΨt, hΨ1⟩ := h
  let Φ : C(BalancedProduct S Mπ Q × (Unit × I), BalancedProduct S Mπ Q) :=
    Ψ.comp (ContinuousMap.fst.prodMk (ContinuousMap.snd.comp ContinuousMap.snd))
  have hΦt : ∀ (p : Unit × I) q, ∃ t : straighteningGroup hHK, ∃ q', pQ q' = pQ q ∧
      ∀ m, Φ (BalancedProduct.mk _ m q, p) = BalancedProduct.mk _ (t • m) q' :=
    fun p q => hΨt p.2 q
  have hΦ0 : ∀ a z, (tH (Φ (a, (z, 0))) : Yc) = θ' (tH a, z) := fun a z => by
    change (tH (Ψ (a, 0)) : Yc) = _
    rw [hΨ0, coe_tubeRestrict]
  obtain ⟨F, hF0, hFt, hFG, hFp⟩ := exists_secondClassCollarHomotopy hHK c hP hf hτH hG hH hK
    hτK hB θ' hθ'G hθ'p Φ
    (fun g a p => (smul_and_height_of_fibrewise hHK (fun a => Φ (a, p)) (hΦt p)).1 g a)
    (fun a p => proj_secondClassTubeHomeomorph_of_fibrewise hHK c hP hf hτH hG hH hK hτK
      (fun a => Φ (a, p)) (hΦt p) a) hΦ0
  let F₁ : C(Yc × I, Yc) :=
    F.comp (ContinuousMap.fst.prodMk (ContinuousMap.const _ ((), (1 : I))))
  have hFS : ∀ (t : I) q, ∃ q', ∀ m : Mπ,
      F₁ (tH (BalancedProduct.mk _ m q), t) = tH (BalancedProduct.mk _ m q') := fun t q => by
    have h1 := hΨ1 q
    obtain ⟨q', hq'⟩ := h1
    refine ⟨q', fun m => ?_⟩
    change F (tH (BalancedProduct.mk _ m q), ((), 1)) = _
    rw [hFt]
    exact congrArg (fun a => (tH a : Yc)) (hq' m)
  obtain ⟨φ, -, hφ, -, -⟩ := exists_secondClassAut_of_homotopy hHK c hP hf hτH hG hH hK hτK F₁
    (fun g w _ => hFG g w _) (fun w _ => hFp w _) hFS
  refine ⟨φ, ⟨⟨⟨⟨fun p => F (p.2, ((), p.1)), F.continuous.comp (continuous_snd.prodMk
    (continuous_const.prodMk continuous_fst))⟩, fun w => ?_, fun w => ?_⟩, fun t => ?_⟩⟩⟩
  · exact hF0 w ()
  · exact (hφ w).symm
  · exact (SpaceOver.isSelfEquivalence_iff _ _).2 ⟨fun g w => hFG g w _, fun w => hFp w _⟩

omit [T2Space P] [T2Space Q] in
/-- **An edge of a homotopy over `X` which is an `S`-equivalence on the tube** gives a homotopy of
automorphisms: for a map `F` on `Y × (I × I)` and a path `e` in `I × I` along which `F` is an
`S`-equivalence on the tube, the ends of `t ↦ F(·, e(t))` are induced by homotopic automorphisms
of `P` carrying `f(Q)` into itself. -/
theorem exists_secondClassAut_of_edge (F : C(Yc × (I × I), Yc))
    (hFG : ∀ (g : G) w p, F (g • w, p) = g • F (w, p))
    (hFp : ∀ w p, (sY).proj (F (w, p)) = (sY).proj w) (e : C(I, I × I))
    (hFS : ∀ t q, ∃ q', ∀ m : Mπ,
      F (tH (BalancedProduct.mk _ m q), e t) = tH (BalancedProduct.mk _ m q')) :
    ∃ φ₀ φ₁ : SecondClassAut c hP f,
      (∀ w, secondClassAutMap hHK c hP hf hτH φ₀ w = F (w, e 0)) ∧
      (∀ w, secondClassAutMap hHK c hP hf hτH φ₁ w = F (w, e 1)) ∧
      (reductionAutSetoid pP fun q => (f q : P)).r φ₀ φ₁ :=
  exists_secondClassAut_of_homotopy hHK c hP hf hτH hG hH hK hτK
    (F.comp (ContinuousMap.fst.prodMk (e.comp ContinuousMap.snd)))
    (fun g w t => hFG g w (e t)) (fun w t => hFp w (e t)) hFS

/-- **Induced self-equivalences homotopic through self-equivalences come from homotopic
automorphisms** (Bredon, *Introduction to Compact Transformation Groups*, Theorem V.7.1 (p. 262),
injectivity). For `B` hereditarily paracompact and Hausdorff, if the self-equivalences of
`Y(ρ, (Q, f))` induced by `φ₀` and `φ₁` are homotopic through self-equivalences over `X`, then `φ₀`
and `φ₁` are homotopic through automorphisms of `P` carrying `f(Q)` into itself. -/
theorem secondClassAut_rel_of_selfEquiv_rel (hB : HereditarilyParacompact B) [T2Space B]
    {φ₀ φ₁ : SecondClassAut c hP f}
    (h : (SpaceOver.selfEquivalenceSetoid (sY)).r (Θ φ₀) (Θ φ₁)) :
    (reductionAutSetoid pP fun q => (f q : P)).r φ₀ φ₁ := by
  have := t2Space_secondClassSpace_of_t2Space hHK c hP hf hτH hG hH hK
  have := continuousSMul_secondClassSpace_of_t2Space hHK c hP hf hτH hG hH hK
  have := hB.paracompactSpace
  obtain ⟨Hm⟩ := h
  let θ' : C(Yc × I, Yc) :=
    ⟨fun p => Hm (p.2, p.1), Hm.continuous.comp (continuous_snd.prodMk continuous_fst)⟩
  have hθ' : ∀ t, (sY).IsSelfEquivalence (Hm.toHomotopy.curry t) := Hm.prop
  have hθ'G : ∀ (g : G) w t, θ' (g • w, t) = g • θ' (w, t) := fun g w t =>
    ((SpaceOver.isSelfEquivalence_iff _ _).1 (hθ' t)).1 g w
  have hθ'p : ∀ w t, (sY).proj (θ' (w, t)) = (sY).proj w := fun w t =>
    ((SpaceOver.isSelfEquivalence_iff _ _).1 (hθ' t)).2 w
  have hθ'b : ∀ t, Bijective fun w => θ' (w, t) := fun t => (hθ' t).bijective
  have hend : ∀ (φ : SecondClassAut c hP f) (t : I),
      (∀ w, θ' (w, t) = secondClassAutMap hHK c hP hf hτH φ w) → ∀ q, ∃ q', ∀ m,
        tubeRestrict hHK c hP hf hτH hG hH hK hτK θ' hθ'p (BalancedProduct.mk _ m q, t) =
          BalancedProduct.mk _ m q' := fun φ t hφ q =>
    ⟨secondClassAutQ hHK c hP hf φ q, fun m =>
      injective_coe_secondClassTubeHomeomorph hHK c hP hf hτH hG hH hK hτK (by
        change (tH (tubeRestrict hHK c hP hf hτH hG hH hK hτK θ' hθ'p
          (BalancedProduct.mk _ m q, t)) : Yc) = _
        rw [coe_tubeRestrict, hφ, secondClassAutMap_tube])⟩
  have h := exists_tubeDeformation_rel hHK hG hH hK hf.hasEquivariantCharts
    (tubeRestrict hHK c hP hf hτH hG hH hK hτK θ' hθ'p)
    (fun a z => balancedProj_tubeRestrict hHK c hP hf hτH hG hH hK hτK θ' hθ'p a z)
    (bijective_tubeRestrict hHK c hP hf hτH hG hH hK hτK θ' hθ'p hθ'b)
    (fun g a z => tubeRestrict_smul hHK c hP hf hτH hG hH hK hτK θ' hθ'p hθ'G g a z)
    (fun m q m' q' z h => (tubeRestrict_mk_eq hHK c hP hf hτH hG hH hK hτK θ' hθ'p h).1)
    (hend φ₀ 0 fun w => Hm.apply_zero w) (hend φ₁ 1 fun w => Hm.apply_one w)
  obtain ⟨Ψ, hΨ0, hΨt, hΨ1, hΨl, hΨr⟩ := h
  have hΦ0 : ∀ a t, (tH (Ψ (a, (t, 0))) : Yc) = θ' (tH a, t) := fun a t => by
    rw [hΨ0, coe_tubeRestrict]
  obtain ⟨F, hF0, hFt, hFG, hFp⟩ := exists_secondClassCollarHomotopy hHK c hP hf hτH hG hH hK
    hτK hB θ' hθ'G hθ'p Ψ
    (fun g a p => (smul_and_height_of_fibrewise hHK (fun a => Ψ (a, p)) (hΨt p)).1 g a)
    (fun a p => proj_secondClassTubeHomeomorph_of_fibrewise hHK c hP hf hτH hG hH hK hτK
      (fun a => Ψ (a, p)) (hΨt p) a) hΦ0
  have hedge : ∀ e : C(I, I × I), (∀ t q, ∃ q', ∀ m, Ψ (BalancedProduct.mk _ m q, e t) =
      BalancedProduct.mk _ m q') → ∀ t q, ∃ q', ∀ m : Mπ,
        F (tH (BalancedProduct.mk _ m q), e t) = tH (BalancedProduct.mk _ m q') :=
    fun e he t q => by
      have h1 := he t q
      obtain ⟨q', hq'⟩ := h1
      refine ⟨q', fun m => ?_⟩
      rw [hFt]
      exact congrArg (fun a => (tH a : Yc)) (hq' m)
  let eL : C(I, I × I) := (ContinuousMap.const I (0 : I)).prodMk (ContinuousMap.id I)
  let eT : C(I, I × I) := (ContinuousMap.id I).prodMk (ContinuousMap.const I (1 : I))
  let eR : C(I, I × I) := (ContinuousMap.const I (1 : I)).prodMk (ContinuousMap.id I)
  obtain ⟨α₀, α₁, hα₀, hα₁, hα⟩ := exists_secondClassAut_of_edge hHK c hP hf hτH hG hH hK hτK F
    hFG hFp eL (hedge eL hΨl)
  obtain ⟨β₀, β₁, hβ₀, hβ₁, hβ⟩ := exists_secondClassAut_of_edge hHK c hP hf hτH hG hH hK hτK F
    hFG hFp eT (hedge eT hΨ1)
  obtain ⟨γ₀, γ₁, hγ₀, hγ₁, hγ⟩ := exists_secondClassAut_of_edge hHK c hP hf hτH hG hH hK hτK F
    hFG hFp eR (hedge eR hΨr)
  have e1 : α₀ = φ₀ := secondClassAutMap_injective hHK c hP hf hτH fun w => by
    rw [hα₀]
    exact (hF0 w 0).trans (Hm.apply_zero w)
  have e2 : β₀ = α₁ := secondClassAutMap_injective hHK c hP hf hτH fun w => by
    rw [hβ₀, hα₁]
    rfl
  have e3 : γ₁ = β₁ := secondClassAutMap_injective hHK c hP hf hτH fun w => by
    rw [hγ₁, hβ₁]
    rfl
  have e4 : γ₀ = φ₁ := secondClassAutMap_injective hHK c hP hf hτH fun w => by
    rw [hγ₀]
    exact (hF0 w 1).trans (Hm.apply_one w)
  subst e1 e2 e3 e4
  have hs := (reductionAutSetoid (T := NormalizerQuotient H) pP fun q => (f q : P)).iseqv
  exact hs.trans hα (hs.trans hβ (hs.symm hγ))

/-- **The natural map of Theorem V.7.1** (Bredon, *Introduction to Compact Transformation Groups*,
p. 262): `π₀Γ(Map^G(ρ, ρ); S-Map^G(ξ, ξ)) → π₀Homeo_X^G(Y)`, `[φ] ↦ [Θ(φ)]`. -/
def secondClassSelfEquivClasses :
    ReductionAutClasses (T := NormalizerQuotient H) pP (fun q => (f q : P)) →
      SpaceOver.SelfEquivalenceClasses (sY) :=
  Quotient.map (Θ) fun _ _ h => secondClassSelfEquiv_rel_of_rel hHK c hP hf hτH hG hH hK hτK h

theorem secondClassSelfEquivClasses_mk (φ : SecondClassAut c hP f) :
    secondClassSelfEquivClasses hHK c hP hf hτH hG hH hK hτK (Quotient.mk _ φ) =
      Quotient.mk _ (Θ φ) :=
  rfl

/-- **Theorem V.7.1** (Bredon, *Introduction to Compact Transformation Groups*, p. 262). Let `G` be
a compact Lie group, `H ⊆ K` closed subgroups, `X` a hereditarily paracompact Hausdorff space with
a collar `c` of its boundary `B`, `P → X₁` a principal `N(H)/H`-bundle and `f : Q → P|B₁` a
reduction to `S = [N(H) ∩ N(K)]/H`, with `P` and `Q` Hausdorff. Then the natural map
`π₀Γ(Map^G(ρ, ρ); S-Map^G(ξ, ξ)) → π₀Homeo_X^G(Y(ρ, (Q, f)))` is bijective. -/
theorem bijective_secondClassSelfEquivClasses [T2Space X] (hX : HereditarilyParacompact X) :
    Bijective (secondClassSelfEquivClasses hHK c hP hf hτH hG hH hK hτK) := by
  have : T2Space B := c.isClosedEmbedding_bottom.isEmbedding.t2Space
  have hB := hX.of_isClosedEmbedding c.isClosedEmbedding_bottom
  refine ⟨fun x y hxy => ?_, fun y => ?_⟩
  · induction x using Quotient.inductionOn with
    | h φ₀ =>
    induction y using Quotient.inductionOn with
    | h φ₁ =>
    exact Quotient.sound (secondClassAut_rel_of_selfEquiv_rel hHK c hP hf hτH hG hH hK hτK hB
      (Quotient.exact hxy))
  · induction y using Quotient.inductionOn with
    | h θ =>
    obtain ⟨φ, hφ⟩ := exists_secondClassSelfEquiv_rel hHK c hP hf hτH hG hH hK hτK hB θ
    exact ⟨Quotient.mk _ φ, Quotient.sound ((SpaceOver.selfEquivalenceSetoid _).iseqv.symm hφ)⟩

end Second

end TopComb
