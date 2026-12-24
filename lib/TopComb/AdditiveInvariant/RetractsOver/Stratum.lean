module

public import TopComb.AdditiveInvariant.RetractsOver.PointClass
public import TopComb.EulerCharacteristicBundles.BundleFormula

@[expose] public section

/-!
# The contribution of one type to the Euler characteristics `χ(Z(f, α)/Aut(α))`

Let `f : Z → X` be a `G`-map from a compact `G`-ENR, for a compact Lie group `G`, and let
`α : G/K → X`, `β : G/H → X` be objects of the component category `π₀(G, X)`.

* `componentEulerChar β f` is the Euler characteristic with compact support of `Z(β)/G`, where
  `Z(β)` is the set of the points of type `[β]`: the Euler characteristic of the pair consisting of
  `Z(f, β)/Aut(β)` and the subspace of the orbits of larger type.
* `cosetFiber α hx` is the finite set `G/H_β^K ∩ β⁻¹(X^K_α)/Aut(α)`, on which `N_β H` acts by right
  translations.
* `cosetFiberMap`: the map `(Z(f, β) × cosetFiber)/N_β H → Z(f, α)/Aut(α)`, `(z, [gH]) ↦ [g z]`.
* `IsGENR.eulerChar_stratum`: the domain of this map, relative to the points of larger type, has
  Euler characteristic `|cosetFiber| χ_c(Z(β)/G)` (cf. T. tom Dieck, *Transformation Groups*, the
  display on p. 234).
-/

noncomputable section

open Set Topology CategoryTheory MulAction
open scoped Pointwise

universe u

namespace TopComb

open Cech

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {X : GSpaceCat.{u} G}
  {Z : GSpaceCat.{u} G}

/-- **The Euler characteristic with compact support of `Z(β)/G`**, where `Z(β)` is the set of the
points of type `[β]` of a space `f : Z → X` over `X` (tom Dieck, p. 233): the Euler characteristic
of `Z(f, β)/Aut(β)` relative to the orbits of larger type. -/
def componentEulerChar (β : OrbitComponent G X) (f : Z ⟶ X) : ℤ :=
  Cech.eulerChar (FiberOrbit β f) (Quotient.mk _ '' (strictFiber β f : Set (β.fiber f)))

/-- The `G`-space `G/H`. -/
abbrev cosetSpace (H : Subgroup G) : GSpaceCat.{u} G := ⟨G ⧸ H⟩

/-- The `G`-map `G/H → X`, `gH ↦ g x`, for a point `x ∈ X^H`. -/
def cosetHom {H : Subgroup G} {x : X} (hx : x ∈ fixedSet H X) : cosetSpace H ⟶ X where
  toFun := (OrbitComponent.pointMap H hx).toContinuousMap
  map_smul g q := (OrbitComponent.pointMap H hx).map_smul g q

/-- **The finite set `G/H_β^K ∩ β⁻¹(X^K_α)/Aut(α)`** (tom Dieck, p. 234) for objects `α : G/K → X`
and `β : G/H → X`; the map `β` is `gH ↦ g x` for a point `x` of `X^H_β`. -/
abbrev cosetFiber (α : OrbitComponent G X) {β : OrbitComponent G X} {x : X}
    (hx : x ∈ β.component) : Type u :=
  FiberOrbit α (cosetHom (β.component_subset hx))

variable {α β : OrbitComponent G X} {x : X} (hx : x ∈ β.component)

/-- For `g H ∈ G/H_β^K ∩ β⁻¹(X^K_α)` and `y ∈ X^H_β` the point `g y` lies in `X^K_α`. -/
theorem smul_mem_component_of_mem_fiber {g : G}
    (hg : (g : G ⧸ β.sub) ∈ α.fiber (cosetHom (β.component_subset hx))) {y : X}
    (hy : y ∈ β.component) : (∀ k ∈ α.sub, g⁻¹ * k * g ∈ β.sub) ∧ g • y ∈ α.component := by
  have h₁ : ∀ k ∈ α.sub, g⁻¹ * k * g ∈ β.sub := fun k hk => by
    have h : ((k * g : G) : G ⧸ β.sub) = (g : G ⧸ β.sub) := hg.1 k hk
    simpa [mul_assoc] using QuotientGroup.eq.1 h.symm
  have h₂ : g • x ∈ α.component := hg.2
  exact ⟨h₁, (OrbitComponent.mem_component_iff_joinedIn h₂).2
    (((OrbitComponent.mem_component_iff_joinedIn hx).1 hy).smul_fixedSet h₁)⟩

/-- The homomorphism `N_β H → NH/H`, for an object `β : G/H → X`. -/
def stabilizerToQuotient (β : OrbitComponent G X) : β.stabilizer →* NormalizerQuotient β.sub :=
  (QuotientGroup.mk' _).comp (Subgroup.inclusion fun _ hn => hn.1)

/-- The homomorphism `N_β H → NH/H` is continuous. -/
theorem continuous_stabilizerToQuotient (β : OrbitComponent G X) :
    Continuous (stabilizerToQuotient β) :=
  QuotientGroup.continuous_mk.comp (continuous_subtype_val.subtype_mk _)

/-- The kernel of `N_β H → NH/H` contains `H`. -/
theorem stabilizerToQuotient_eq_one {β : OrbitComponent G X} {n : β.stabilizer}
    (hn : (n : G) ∈ β.sub) : stabilizerToQuotient β n = 1 :=
  (QuotientGroup.eq_one_iff _).2 hn

/-- The right translation of `G/H_β^K ∩ β⁻¹(X^K_α)` by an element of `N_β H`. -/
def cosetFiberTranslate (α : OrbitComponent G X) (n : β.stabilizer)
    (q : α.fiber (cosetHom (β.component_subset hx))) :
    α.fiber (cosetHom (β.component_subset hx)) :=
  ⟨stabilizerToQuotient β n •
    (q.1 : G ⧸ β.sub), by
    obtain ⟨q, hq⟩ := q
    induction q using QuotientGroup.induction_on with | H g => ?_
    refine ⟨fun k hk => ?_, ?_⟩
    · have := hq.1 k hk
      change k • (_ • (g : G ⧸ β.sub)) = _ • (g : G ⧸ β.sub)
      rw [smul_comm]
      exact congrArg _ this
    · change (g * (n : G)⁻¹) • x ∈ α.component
      rw [mul_smul]
      exact (smul_mem_component_of_mem_fiber hx hq ((inv_mem n.2).2 x hx)).2⟩

/-- **`N_β H` acts on `G/H_β^K ∩ β⁻¹(X^K_α)/Aut(α)`** by right translations,
`n · [gH] = [g n⁻¹ H]`. -/
@[implicit_reducible]
def cosetFiberAction (α : OrbitComponent G X) : MulAction β.stabilizer (cosetFiber α hx) where
  smul n := Quotient.map (cosetFiberTranslate hx α n) (by
    rintro _ q ⟨m, rfl⟩
    exact ⟨m, Subtype.ext (smul_comm (m : G) (stabilizerToQuotient β n) (q.1 : G ⧸ β.sub))⟩)
  one_smul e := by
    induction e using Quotient.inductionOn with | h q => ?_
    exact congrArg (Quotient.mk _) (Subtype.ext (by
      change stabilizerToQuotient β 1 • (q.1 : G ⧸ β.sub) = q.1
      rw [map_one, one_smul]))
  mul_smul n m e := by
    induction e using Quotient.inductionOn with | h q => ?_
    exact congrArg (Quotient.mk _) (Subtype.ext (by
      change stabilizerToQuotient β (n * m) • (q.1 : G ⧸ β.sub) =
        stabilizerToQuotient β n • stabilizerToQuotient β m • (q.1 : G ⧸ β.sub)
      rw [map_mul, mul_smul]))

/-- `H` acts trivially on `G/H_β^K ∩ β⁻¹(X^K_α)/Aut(α)`. -/
theorem cosetFiber_smul_eq_self {n : β.stabilizer} (hn : (n : G) ∈ β.sub) (e : cosetFiber α hx) :
    letI := cosetFiberAction hx α
    n • e = e := by
  induction e using Quotient.inductionOn with | h q => ?_
  refine congrArg (Quotient.mk _) (Subtype.ext ?_)
  change stabilizerToQuotient β n •
    (q.1 : G ⧸ β.sub) = q.1
  rw [stabilizerToQuotient_eq_one hn, one_smul]

/-- The set `G/H_β^K ∩ β⁻¹(X^K_α)/Aut(α)` is finite and Hausdorff, and `N_β H` acts continuously. -/
theorem finite_t2Space_cosetFiber [CompactSpace G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (α : OrbitComponent G X) :
    letI := cosetFiberAction hx α
    Finite (cosetFiber α hx) ∧ T2Space (cosetFiber α hx) ∧
      ContinuousSMul β.stabilizer (cosetFiber α hx) := by
  have := hG.t2Space
  have : IsClosed (β.sub : Set G) := β.isClosed_sub
  obtain ⟨hf, ht⟩ := finite_t2Space_fixedOrbitSpace_quotient hG β.isClosed_sub α.isClosed_sub
  let j : cosetFiber α hx → FixedOrbitSpace α.sub (G ⧸ β.sub) :=
    Quotient.map (fun q => ⟨q.1, q.2.1⟩) (by
      rintro _ q ⟨m, rfl⟩
      exact ⟨⟨m, m.2.1⟩, rfl⟩)
  have hj : Function.Injective j := by
    intro a b hab
    induction a using Quotient.inductionOn with | h a => ?_
    induction b using Quotient.inductionOn with | h b => ?_
    obtain ⟨m, hm⟩ := Quotient.exact hab
    exact FiberOrbit.mk_eq_mk_iff.2 ⟨m, m.2, congrArg Subtype.val hm⟩
  have hjc : Continuous j :=
    (continuous_quotient_mk'.comp (continuous_subtype_val.subtype_mk _)).quotient_lift _
  have hF : Finite (cosetFiber α hx) := Finite.of_injective j hj
  have hT : T2Space (cosetFiber α hx) := .of_injective_continuous hj hjc
  refine ⟨hF, hT, ?_⟩
  let _ := cosetFiberAction hx α
  refine ⟨continuous_prod_of_discrete_right.2 fun e => ?_⟩
  induction e using Quotient.inductionOn with | h q => ?_
  refine continuous_quotient_mk'.comp (Continuous.subtype_mk ?_ _)
  exact (continuous_stabilizerToQuotient β).smul (continuous_const (y := (q.1 : G ⧸ β.sub)))

/-! ### The bundle over the stratum -/

/-- **The map `Z(f, β) × (G/H_β^K ∩ β⁻¹(X^K_α)/Aut(α)) → Z(f, α)/Aut(α)`**, `(z, [gH]) ↦ [g z]`. -/
def cosetFiberMap (α : OrbitComponent G X) (f : Z ⟶ X) :
    β.fiber f × cosetFiber α hx → FiberOrbit α f := fun p =>
  Quotient.liftOn p.2 (fun q => FiberOrbit.mk (⟨cosetSMul (q.1 : G ⧸ β.sub)
    (⟨p.1, p.1.2.1⟩ : fixedSubMulAction β.sub Z), by
      obtain ⟨q, hq⟩ := q
      induction q using QuotientGroup.induction_on with | H g => ?_
      obtain ⟨h₁, h₂⟩ := smul_mem_component_of_mem_fiber hx hq p.1.2.2
      refine ⟨smul_mem_fixedSet h₁ p.1.2.1, ?_⟩
      change f.toFun (g • (p.1 : Z)) ∈ _
      rw [f.map_smul]
      exact h₂⟩ : α.fiber f)) (by
      rintro _ q ⟨m, rfl⟩
      exact FiberOrbit.mk_eq_mk_iff.2 ⟨m, m.2.1, (cosetSMul_smul (m : G) (q.1 : G ⧸ β.sub) _).symm⟩)

/-- The value of `cosetFiberMap` on a representative. -/
theorem cosetFiberMap_mk (f : Z ⟶ X) (z : β.fiber f) {g : G}
    (hg : (g : G ⧸ β.sub) ∈ α.fiber (cosetHom (β.component_subset hx))) :
    ∃ h : g • (z : Z) ∈ α.fiber f,
      cosetFiberMap hx α f (z, FiberOrbit.mk ⟨(g : G ⧸ β.sub), hg⟩) = FiberOrbit.mk ⟨_, h⟩ :=
  ⟨_, rfl⟩

/-- The map `(z, [gH]) ↦ [g z]` is constant on the orbits of `N_β H`. -/
theorem cosetFiberMap_smul (f : Z ⟶ X) (n : β.stabilizer) (p : β.fiber f × cosetFiber α hx) :
    letI := cosetFiberAction hx α
    cosetFiberMap hx α f (n • p) = cosetFiberMap hx α f p := by
  obtain ⟨z, e⟩ := p
  induction e using Quotient.inductionOn with | h q => ?_
  exact congrArg FiberOrbit.mk (Subtype.ext (cosetSMul_smul_smul (stabilizerToQuotient β n)
    (q.1 : G ⧸ β.sub) (⟨z, z.2.1⟩ : fixedSubMulAction β.sub Z)))

/-- The map `(z, [gH]) ↦ [g z]` is continuous. -/
theorem continuous_cosetFiberMap (f : Z ⟶ X) : Continuous (cosetFiberMap hx α f) := by
  have hq : IsOpenQuotientMap (Prod.map (id : β.fiber f → β.fiber f)
      (FiberOrbit.mk (α := α) (f := cosetHom (β.component_subset hx)))) :=
    IsOpenQuotientMap.id.prodMap FiberOrbit.isOpenQuotientMap_mk
  refine hq.isQuotientMap.continuous_iff.2 (FiberOrbit.continuous_mk.comp
    (Continuous.subtype_mk ?_ _))
  have h₁ : Continuous fun p : β.fiber f × α.fiber (cosetHom (β.component_subset hx)) =>
      (p.2.1 : G ⧸ β.sub) := continuous_subtype_val.comp continuous_snd
  have h₂ : Continuous fun p : β.fiber f × α.fiber (cosetHom (β.component_subset hx)) =>
      (⟨p.1, p.1.2.1⟩ : fixedSubMulAction β.sub Z) :=
    (continuous_subtype_val.comp continuous_fst).subtype_mk _
  exact continuous_cosetSMul.comp (h₁.prodMk h₂)

variable [CompactSpace G] [T2Space Z]

omit [CompactSpace G] in
/-- **The points of type `β` are covered**: every point of `Z(f, α)` of type `[β]` has the form
`g z` with `z ∈ Z(f, β)` of isotropy group `H` and `gH ∈ G/H_β^K ∩ β⁻¹(X^K_α)`. -/
theorem exists_cosetFiberMap_eq (f : Z ⟶ X) (y : α.fiber f)
    (hy : pointComponentClass f (y : Z) = .mk β) :
    ∃ p, cosetFiberMap hx α f p = FiberOrbit.mk y := by
  obtain ⟨g, hg, hst⟩ := exists_smul_mem_fiber hy
  have h₁ : ∀ k ∈ α.sub, g⁻¹⁻¹ * k * g⁻¹ ∈ β.sub := fun k hk => by
    rw [← hst, mem_stabilizer_iff, inv_inv, mul_smul, mul_smul, inv_smul_smul, y.2.1 k hk]
  have hq : ((g⁻¹ : G) : G ⧸ β.sub) ∈ α.fiber (cosetHom (β.component_subset hx)) := by
    refine ⟨fun k hk => ?_, ?_⟩
    · change ((k * g⁻¹ : G) : G ⧸ β.sub) = ((g⁻¹ : G) : G ⧸ β.sub)
      refine (QuotientGroup.eq.2 ?_).symm
      simpa [mul_assoc] using h₁ k hk
    · change g⁻¹ • x ∈ α.component
      have h₂ : g⁻¹ • f.toFun (g • (y : Z)) ∈ α.component := by
        rw [f.map_smul, inv_smul_smul]
        exact y.2.2
      exact (OrbitComponent.mem_component_iff_joinedIn h₂).2
        (((OrbitComponent.mem_component_iff_joinedIn hg.2).1 hx).smul_fixedSet h₁)
  exact ⟨(⟨_, hg⟩, FiberOrbit.mk ⟨_, hq⟩),
    congrArg FiberOrbit.mk (Subtype.ext (inv_smul_smul g (y : Z)))⟩

omit [T2Space Z] in
/-- **Injectivity over the points of type `β`**: if `[g z] = [g' z']` for `z, z' ∈ Z(f, β)` and the
isotropy group of `z'` is `H`, then `(z, [gH])` and `(z', [g'H])` lie in one orbit of `N_β H`. -/
theorem cosetFiberMap_injective (f : Z ⟶ X) {p p' : β.fiber f × cosetFiber α hx}
    (h : cosetFiberMap hx α f p = cosetFiberMap hx α f p') (hp' : p'.1 ∉ strictFiber β f) :
    letI := cosetFiberAction hx α
    ∃ n : β.stabilizer, n • p' = p := by
  obtain ⟨z, e⟩ := p
  obtain ⟨z', e'⟩ := p'
  induction e using Quotient.inductionOn with | h q => ?_
  induction e' using Quotient.inductionOn with | h q' => ?_
  obtain ⟨q, hq⟩ := q
  obtain ⟨q', hq'⟩ := q'
  induction q using QuotientGroup.induction_on with | H g => ?_
  induction q' using QuotientGroup.induction_on with | H g' => ?_
  have hst : stabilizer G (z' : Z) = β.sub := not_not.1 hp'
  obtain ⟨m, hm, hmz⟩ := FiberOrbit.mk_eq_mk_iff.1 h
  have hmz : m • g' • (z' : Z) = g • (z : Z) := hmz
  have hgz : (g⁻¹ * m * g') • (z' : Z) = z := by
    rw [mul_smul, mul_smul, hmz, inv_smul_smul]
  have hN : g⁻¹ * m * g' ∈ Subgroup.normalizer (β.sub : Set G) := by
    refine inv_mem_iff.1 ((mem_normalizer_iff_forall_conj_mem β.isClosed_sub).2 fun k hk => ?_)
    rw [← hst, mem_stabilizer_iff, inv_inv, mul_smul, mul_smul, hgz, z.2.1 k hk, inv_smul_eq_iff,
      hgz]
  have hS : g⁻¹ * m * g' ∈ β.stabilizer := OrbitComponent.mem_stabilizer_of_mem hN z'.2.2 (by
    rw [← f.map_smul, hgz]
    exact z.2.2)
  refine ⟨⟨_, hS⟩, Prod.ext (Subtype.ext hgz) (FiberOrbit.mk_eq_mk_iff.2
    ⟨m⁻¹, inv_mem hm, ?_⟩)⟩
  change ((m⁻¹ * g : G) : G ⧸ β.sub) = ((g' * (g⁻¹ * m * g')⁻¹ : G) : G ⧸ β.sub)
  congr 1
  group

/-! ### The Euler characteristic -/

/-- **The Euler characteristic of the bundle over the stratum of type `β`**: for a compact `G`-ENR
`Z` over `X` the pair consisting of `(Z(f, β) × (G/H_β^K ∩ β⁻¹(X^K_α)/Aut(α)))/N_β H` and the part
over the points of larger type is of finite type, and its Euler characteristic is
`|G/H_β^K ∩ β⁻¹(X^K_α)/Aut(α)| · χ_c(Z(β)/G)`. -/
theorem IsGENR.eulerChar_stratum [CompactSpace Z]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hZ : IsGENR G Z) (α : OrbitComponent G X)
    (f : Z ⟶ X) :
    letI := cosetFiberAction hx α
    CohomologyFG (orbitRel.Quotient β.stabilizer (β.fiber f × cosetFiber α hx))
      (Quotient.mk _ '' (Prod.fst ⁻¹' (strictFiber β f : Set (β.fiber f)))) intCoeff.{u} ∧
    Cech.eulerChar (orbitRel.Quotient β.stabilizer (β.fiber f × cosetFiber α hx))
        (Quotient.mk _ '' (Prod.fst ⁻¹' (strictFiber β f : Set (β.fiber f)))) =
      Nat.card (cosetFiber α hx) * componentEulerChar β f := by
  let _ := cosetFiberAction hx α
  rcases isEmpty_or_nonempty (β.fiber f) with hV | hne
  · have h₁ : IsEmpty (orbitRel.Quotient β.stabilizer (β.fiber f × cosetFiber α hx)) :=
      ⟨fun q => hV.false (Quotient.exists_rep q).choose.1⟩
    have h₂ : IsEmpty (FiberOrbit β f) :=
      ⟨fun q => hV.false (FiberOrbit.mk_surjective q).choose⟩
    exact ⟨cohomologyFG_of_isEmpty _ _, by
      rw [componentEulerChar, eulerChar_of_isEmpty, eulerChar_of_isEmpty, mul_zero]⟩
  obtain ⟨hEf, hEt, hEc⟩ := finite_t2Space_cosetFiber hx hG α
  have hNc := isClosed_stabilizer_of_nonempty_fiber hZ f hne
  have hN := isFiniteDimRealLieGroup_subgroup_of_isClosed hG _ hNc
  have : CompactSpace β.stabilizer := isCompact_iff_compactSpace.1 hNc.isCompact
  have : CompactSpace (β.fiber f) := compactSpace_fiber hZ f β
  have hV := hZ.isGENR_fiber hG f β
  obtain ⟨hV₀c, hV₀⟩ := hZ.isClosed_and_isGENR_strictFiber hG β f
  have hE : IsGENR β.stabilizer (cosetFiber α hx) := isGENR_of_finite_t2Space hN _
  have hinv : ∀ n : β.stabilizer, n • (strictFiber β f : Set (β.fiber f)) ⊆ strictFiber β f := by
    rintro n _ ⟨v, hv, rfl⟩
    exact (strictFiber β f).smul_mem n hv
  -- the kernel of the action on the finite set
  let j := MulAction.toPermHom β.stabilizer (cosetFiber α hx)
  have hker : ∀ n, n ∈ j.ker ↔ ∀ e : cosetFiber α hx, n • e = e := fun n =>
    ⟨fun hn e => Equiv.congr_fun hn e, fun hn => Equiv.ext hn⟩
  have : Finite (β.stabilizer ⧸ j.ker) := Finite.of_injective _ (QuotientGroup.kerLift_injective j)
  have hkc : IsClosed (j.ker : Set β.stabilizer) := by
    have : (j.ker : Set β.stabilizer) = ⋂ e : cosetFiber α hx, {n | n • e = e} := by
      ext n
      simp only [mem_iInter, mem_ofPred_eq]
      exact hker n
    rw [this]
    exact isClosed_iInter fun e => isClosed_eq (continuous_id.smul continuous_const)
      continuous_const
  have : CompactSpace j.ker := isCompact_iff_compactSpace.1 hkc.isCompact
  obtain ⟨hk₁, hk₂⟩ := hV.isENR_orbitSpace_subgroup hN (strictFiber β f) hV₀ hkc
  have := hk₁.metrizableSpace
  have h₁ := hk₁.cohomologyFG_pair (isClosed_image_mk hV₀c fun n : j.ker => hinv n) hk₂
  have h₂ := hV.cohomologyFG_orbit_pair hN (strictFiber β f) hV₀c hV₀
  have h₃ := (hV.prod hN hE).cohomologyFG_orbit_pair hN (prodSubMulAction (strictFiber β f) _)
    (hV₀c.preimage continuous_fst) (hV₀.isGENR_prodSubMulAction hN hE)
  refine ⟨h₃, eulerChar_orbit_prod_finite j.ker (fun n hn => (hker n).1 hn) hV₀c hinv
    (fun v hv n hn => (hker n).2 fun e => cosetFiber_smul_eq_self hx ?_ e) h₁ h₂ h₃⟩
  exact (not_not.1 hv : stabilizer G (v : Z) = β.sub).le
    (mem_stabilizer_iff.2 (congrArg Subtype.val hn))

end TopComb
