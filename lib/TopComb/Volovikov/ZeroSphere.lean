module

public import TopComb.Volovikov.FinitisticSphere
import Mathlib.Topology.Instances.ZMod
import TauCeti.AlgebraicTopology.Singular.BettiNumber
import TauCeti.Topology.PathComponent

public section

/-!
# The Volovikov index of a cohomological zero-sphere

The two path components must be exchanged by some group element. The graph of
their label map has a continuous nonvanishing sign character. Projecting the
graph to the original space induces an isomorphism of the singular simplicial
sets of their Borel constructions, by lifting simplices through the Borel
covering maps.
-/

noncomputable section

open AlgebraicTopology CategoryTheory Module Multiplicative TauCeti

namespace TopComb.Volovikov

variable {p : ℕ} [Fact p.Prime] {G Y : Type} [Group G] [TopologicalSpace Y]
  [MulAction G Y] [ContinuousConstSMul G Y]

private theorem card_pathComponents_of_cohomologyZeroSphere
    (hY : IsCohomologySphere (ZMod p) Y 0) : Nat.card (ZerothHomotopy Y) = 2 := by
  have hb : finrank (ZMod p)
      (((singularHomologyFunctor (ModuleCat.{0} (ZMod p)) 0).obj
        (ModuleCat.of (ZMod p) (ZMod p))).obj (TopCat.of Y)) =
      Nat.card (ZerothHomotopy Y) := by
    simpa only [bettiNumber_def, TopCat.of_carrier] using bettiNumber_zero (ZMod p) (TopCat.of Y)
  have h := hY.1
  rw [ite_eq_left rfl] at h
  rw [← hb]
  exact (TopCat.finrank_singularCohomology (k := ZMod p) (X := TopCat.of Y) (n := 0)).symm.trans h

private theorem exists_move_pathComponent [Finite G] [ParacompactSpace Y] [T2Space Y]
    (hcomm : ∀ g h : G, g * h = h * g) (hexp : ∀ g : G, g ^ p = 1)
    (hfin : Cech.Finitistic Y) (hfree : ∀ y : Y, ∃ g : G, g • y ≠ y)
    (hY : IsCohomologySphere (ZMod p) Y 0) (x : Y) :
    ∃ g : G, ZerothHomotopy.mk (g • x) ≠ ZerothHomotopy.mk x := by
  by_contra! hx
  let A : SubMulAction G Y :=
    { carrier := pathComponent x
      smul_mem' := fun g y hy =>
        (show Joined (g • x) x from Quotient.exact (hx g)).symm.trans
          (hy.map (continuous_const_smul g)) }
  let : PathConnectedSpace A := inferInstanceAs (PathConnectedSpace (pathComponent x))
  let : ContinuousConstSMul G A :=
    ⟨fun g => ((continuous_const_smul g).comp continuous_subtype_val).subtype_mk _⟩
  let f : EquivariantMap G A Y := ⟨⟨Subtype.val, continuous_subtype_val⟩, fun _ _ => rfl⟩
  have hA : AcyclicThrough (ZMod p) A 0 :=
    ⟨(pathConnectedSpace_iff_finrank_singularCohomology_zero_eq_one
      (ZMod p) (TopCat.of A)).mp inferInstance, fun _ hj hj' => (not_lt_of_ge hj' hj).elim⟩
  obtain ⟨y, hy⟩ := fixedPoint_of_cohomology_vanishing hcomm hexp hfin hA
    (fun j hj => hY.2.2 j hj (Nat.ne_of_gt hj)) f
  obtain ⟨g, hg⟩ := hfree y
  exact hg (hy g)

private def pathComponentPerm : G →* Equiv.Perm (ZerothHomotopy Y) where
  toFun g := (Homeomorph.smul (α := Y) g).zerothHomotopyCongr
  map_one' := by
    apply Equiv.ext
    intro c
    obtain ⟨y, rfl⟩ := ZerothHomotopy.mk_surjective c
    simp
  map_mul' g h := by
    apply Equiv.ext
    intro c
    obtain ⟨y, rfl⟩ := ZerothHomotopy.mk_surjective c
    simp [Equiv.Perm.mul_apply, mul_smul]

private theorem perm_zmod_two_apply (σ : Equiv.Perm (ZMod 2)) (a : ZMod 2) :
    σ a = σ 0 + a := by
  have hn : σ 1 ≠ σ 0 := σ.injective.ne (by decide)
  have hcases (b : ZMod 2) : b = 0 ∨ b = 1 := by
    fin_cases b
    · exact Or.inl rfl
    · exact Or.inr rfl
  fin_cases a
  · exact (add_zero (σ 0)).symm
  · change σ 1 = σ 0 + 1
    rcases hcases (σ 0) with h₀ | h₀ <;> rcases hcases (σ 1) with h₁ | h₁
    · exact (hn (h₁.trans h₀.symm)).elim
    · rw [h₁, h₀, zero_add]
    · rw [h₁, h₀]
      decide
    · exact (hn (h₁.trans h₀.symm)).elim

private def zmodTwoPermCharacter : Equiv.Perm (ZMod 2) →* Multiplicative (ZMod 2) where
  toFun σ := ofAdd (σ 0)
  map_one' := rfl
  map_mul' σ τ := ofAdd.injective (by
    change σ (τ 0) = σ 0 + τ 0
    exact perm_zmod_two_apply σ (τ 0))

private theorem zmodTwoPermCharacter_injective : Function.Injective zmodTwoPermCharacter := by
  intro σ τ h
  apply Equiv.ext
  intro a
  have h₀ : σ 0 = τ 0 := ofAdd.injective h
  rw [perm_zmod_two_apply σ a, perm_zmod_two_apply τ a, h₀]

private theorem exists_pathComponentCharacter [Finite G] [ParacompactSpace Y] [T2Space Y]
    (hcomm : ∀ g h : G, g * h = h * g) (hexp : ∀ g : G, g ^ p = 1)
    (hfin : Cech.Finitistic Y) (hfree : ∀ y : Y, ∃ g : G, g • y ≠ y)
    (hY : IsCohomologySphere (ZMod p) Y 0) :
    p = 2 ∧ ∃ (χ : G →* Multiplicative (ZMod 2)) (label : Y → ZMod 2), χ ≠ 1 ∧
      (∀ x y, Joined x y → label x = label y) ∧
      (∀ g y, label (g • y) = toAdd (χ g) + label y) := by
  classical
  have hc := card_pathComponents_of_cohomologyZeroSphere hY
  have ⟨hcne, hcfin⟩ := Nat.card_pos_iff.mp (show 0 < Nat.card (ZerothHomotopy Y) by omega)
  let := hcfin
  let := Fintype.ofFinite (ZerothHomotopy Y)
  let e : ZerothHomotopy Y ≃ ZMod 2 := Fintype.equivOfCardEq (by
    rw [← Nat.card_eq_fintype_card, hc, ZMod.card])
  let ρ : G →* Equiv.Perm (ZMod 2) := e.permCongrHom.toMonoidHom.comp pathComponentPerm
  let χ := zmodTwoPermCharacter.comp ρ
  let label (y : Y) := e (ZerothHomotopy.mk y)
  have hρ (g : G) (y : Y) : ρ g (label y) = label (g • y) := by
    simp [ρ, pathComponentPerm, label, Equiv.permCongrHom, Equiv.permCongr_def]
  obtain ⟨c⟩ := hcne
  obtain ⟨x, rfl⟩ := ZerothHomotopy.mk_surjective c
  obtain ⟨g, hg⟩ := exists_move_pathComponent hcomm hexp hfin hfree hY x
  have hne : ρ g ≠ 1 := by
    intro h
    apply hg
    apply e.injective
    change label (g • x) = label x
    rw [← hρ, h]
    rfl
  have hord : orderOf (ρ g) = p :=
    orderOf_eq_prime (by rw [← map_pow, hexp, map_one]) hne
  have hdvd : p ∣ 2 := by
    simpa only [hord, Nat.card_perm, Nat.card_zmod, Nat.factorial_two] using
      orderOf_dvd_natCard (ρ g)
  refine ⟨((Nat.dvd_prime Nat.prime_two).mp hdvd).resolve_left
    (Fact.out : p.Prime).ne_one, χ, label, ?_, ?_, ?_⟩
  · intro h
    apply hne
    apply zmodTwoPermCharacter_injective
    exact (DFunLike.congr_fun h g).trans zmodTwoPermCharacter.map_one.symm
  · intro a b hab
    exact congrArg e (Quotient.sound hab)
  · intro g y
    exact (hρ g y).symm.trans (perm_zmod_two_apply _ _)

open MonoidalCategory TauCeti.TopCat

/-- A continuous equivariant bijection along which maps from path-connected spaces lift
induces an isomorphism of the singular simplicial sets of the Borel spaces. -/
private theorem isIso_borelSimplexMap_of_lifts {X : Type} [TopologicalSpace X]
    [MulAction G X] [ContinuousConstSMul G X] (f : EquivariantMap G X Y)
    (hf : Function.Injective f)
    (hlift : ∀ {T : Type} [TopologicalSpace T] [PathConnectedSpace T] (c : C(T, Y)),
      ∃ a : C(T, X), f.toContinuousMap.comp a = c) :
    IsIso (TopCat.toSSet.map (TopCat.ofHom (borelMap f))) := by
  have hi : Function.Injective (borelMap f) := by
    intro a b hab
    obtain ⟨⟨e, x⟩, rfl⟩ := borelMk_surjective a
    obtain ⟨⟨e', x'⟩, rfl⟩ := borelMk_surjective b
    rw [borelMap_mk, borelMap_mk] at hab
    obtain ⟨g, hg, hfx⟩ := borelMk_eq_borelMk_iff.mp hab
    exact borelMk_eq_borelMk_iff.mpr ⟨g, hg, hf ((f.map_smul' g x').trans hfx)⟩
  rw [NatTrans.isIso_iff_isIso_app]
  intro n
  apply (CategoryTheory.isIso_iff_bijective _).2
  constructor
  · intro σ τ h
    apply simplexMap_injective
    ext t
    apply hi
    exact DFunLike.congr_fun (congrArg simplexMap h) t
  · intro σ
    let q : TopCat.of (universalGSpace G × Y) ⟶ TopCat.of (borelSpace G Y) :=
      TopCat.ofHom ⟨fun z => borelMk G z.1 z.2, continuous_quotient_mk'⟩
    have hq : IsQuotientCoveringMap q G :=
      BalancedProduct.isQuotientCoveringMap_mk Y (isQuotientCoveringMap_classifyingSpaceProj G)
    obtain ⟨τ, hτ⟩ := hq.toSSet_map_app_surjective n σ
    obtain ⟨a, ha⟩ := hlift (ContinuousMap.snd.comp (simplexMap τ))
    let d := (ContinuousMap.fst.comp (simplexMap τ)).prodMk a
    let q' : C(universalGSpace G × X, borelSpace G X) :=
      ⟨fun z => borelMk G z.1 z.2, continuous_quotient_mk'⟩
    obtain ⟨τ', hτ'⟩ := simplexMap_surjective
      (X := TopCat.of (borelSpace G X)) (n := n) (q'.comp d)
    refine ⟨τ', simplexMap_injective ?_⟩
    rw [simplexMap_app, hτ', ← hτ, simplexMap_app]
    ext t
    change borelMap f (borelMk G (simplexMap τ t).1 (a t)) =
      borelMk G (simplexMap τ t).1 (simplexMap τ t).2
    rw [borelMap_mk]
    exact congrArg (borelMk G (simplexMap τ t).1) (DFunLike.congr_fun ha t)

omit [ContinuousConstSMul G Y] in
private theorem volovikovIndex_le_of_borelSimplexIso (p : ℕ)
    {X : Type} [TopologicalSpace X] [MulAction G X]
    (f : EquivariantMap G X Y) [IsIso (TopCat.toSSet.map (TopCat.ofHom (borelMap f)))] :
    volovikovIndex p G Y ≤ volovikovIndex p G X := by
  refine le_iInf₂ fun j hx => volovikovIndex_le fun hy => hx ?_
  intro a b hab
  apply hy
  let R := 𝟙_ (ModuleCat.{0} (ZMod p))
  let u := TopCat.toSSet.map (TopCat.ofHom (borelMap f))
  let : IsIso u := inferInstanceAs (IsIso (TopCat.toSSet.map (TopCat.ofHom (borelMap f))))
  have : IsIso (SSet.chainComplexMap u R) := by
    change IsIso (((SSet.chainComplexFunctor (ModuleCat.{0} (ZMod p))).obj R).map u)
    infer_instance
  have hcochain : IsIso (TopCat.singularCochainComplexMap
      (R := R) (k := ZMod p) (M := R) (TopCat.ofHom (borelMap f))) := by
    change IsIso ((TauCeti.ChainComplex.linearYonedaFunctor (ZMod p) R).map
      (SSet.chainComplexMap u R).op)
    infer_instance
  have : IsIso (TopCat.singularCohomologyMap
      (R := R) (k := ZMod p) (M := R) (TopCat.ofHom (borelMap f)) j) :=
    Functor.map_isIso (HomologicalComplex.homologyFunctor _ _ j) _
  have hi : Function.Injective (TopCat.singularCohomologyMap
      (R := R) (k := ZMod p) (M := R) (TopCat.ofHom (borelMap f)) j) :=
    (ModuleCat.mono_iff_injective _).mp inferInstance
  apply hi
  change TopCat.singularCohomologyMap (TopCat.ofHom (borelMap f)) j
      (TopCat.singularCohomologyMap (TopCat.ofHom (borelBaseProj G Y)) j a) =
    TopCat.singularCohomologyMap (TopCat.ofHom (borelMap f)) j
      (TopCat.singularCohomologyMap (TopCat.ofHom (borelBaseProj G Y)) j b)
  rw [← singularCohomologyMap_ofHom_comp_apply, ← singularCohomologyMap_ofHom_comp_apply,
    borelBaseProj_comp_borelMap]
  exact hab

/-- A finitistic paracompact Hausdorff cohomological zero-sphere without global
fixed points has Volovikov index one. -/
theorem volovikovIndex_zeroSphere [Finite G] [ParacompactSpace Y] [T2Space Y]
    (hcomm : ∀ g h : G, g * h = h * g) (hexp : ∀ g : G, g ^ p = 1)
    (hfin : Cech.Finitistic Y) (hfree : ∀ y : Y, ∃ g : G, g • y ≠ y)
    (hY : IsCohomologySphere (ZMod p) Y 0) : volovikovIndex p G Y = 1 := by
  classical
  obtain ⟨hp, χ, label, hχ, hlabel, heq⟩ :=
    exists_pathComponentCharacter hcomm hexp hfin hfree hY
  subst p
  let : MulAction G (ZMod 2) :=
    { smul := fun g a => toAdd (χ g) + a
      one_smul := by
        intro a
        change toAdd (χ 1) + a = a
        rw [map_one, toAdd_one, zero_add]
      mul_smul := by
        intro g h a
        change toAdd (χ (g * h)) + a = toAdd (χ g) + (toAdd (χ h) + a)
        rw [map_mul, toAdd_mul, add_assoc] }
  let : ContinuousConstSMul G (ZMod 2) := ⟨fun _ => continuous_of_discreteTopology⟩
  let S : SubMulAction G (Y × ZMod 2) :=
    { carrier := {z | z.2 = label z.1}
      smul_mem' := fun g z hz => by
        change toAdd (χ g) + z.2 = label (g • z.1)
        rw [heq, show z.2 = label z.1 from hz] }
  let : ContinuousConstSMul G S :=
    ⟨fun g => ((continuous_const_smul g).comp continuous_subtype_val).subtype_mk _⟩
  let f : EquivariantMap G S Y :=
    ⟨⟨fun z => z.val.1, continuous_fst.comp continuous_subtype_val⟩, fun _ _ => rfl⟩
  have hf : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    exact Prod.ext hab (a.property.trans ((congrArg label hab).trans b.property.symm))
  have hlift {T : Type} [TopologicalSpace T] [PathConnectedSpace T] (c : C(T, Y)) :
      ∃ a : C(T, S), f.toContinuousMap.comp a = c := by
    let t₀ : T := Classical.choice inferInstance
    have hconst : label ∘ c = fun _ => label (c t₀) := by
      funext t
      exact hlabel _ _ ((PathConnectedSpace.joined t t₀).map c.continuous)
    have hc : Continuous (label ∘ c) := hconst ▸ continuous_const
    exact ⟨⟨fun t => ⟨(c t, label (c t)), rfl⟩,
      (c.continuous.prodMk hc).subtype_mk _⟩, rfl⟩
  let : IsIso (TopCat.toSSet.map (TopCat.ofHom (borelMap f))) :=
    isIso_borelSimplexMap_of_lifts f hf hlift
  have hc := card_pathComponents_of_cohomologyZeroSphere hY
  obtain ⟨c⟩ := (Nat.card_pos_iff.mp (show 0 < Nat.card (ZerothHomotopy Y) by omega)).1
  obtain ⟨y, -⟩ := ZerothHomotopy.mk_surjective c
  let : Nonempty Y := ⟨y⟩
  let a (z : S) : ZMod 2 := z.val.2
  let φ (z : S) : ℂ := ZMod.stdAddChar (a z)
  refine le_antisymm ((volovikovIndex_le_of_borelSimplexIso 2 f).trans ?_)
    (one_le_volovikovIndex 2)
  convert volovikovIndex_le_of_characters hcomm hexp (ι := Unit)
    (fun _ => χ) (fun _ => hχ) (fun _ => φ) ?_ ?_ ?_ ?_ using 1
  · simp [periodicityDegree]
  · exact fun _ => ((continuous_of_discreteTopology : Continuous
      (fun b : ZMod 2 => (ZMod.stdAddChar b : ℂ)))).comp
      (continuous_snd.comp continuous_subtype_val)
  · intro _ g z
    change (ZMod.stdAddChar (toAdd (χ g) + a z) : ℂ) =
      ζ 2 ^ (toAdd (χ g)).val * ZMod.stdAddChar (a z)
    rw [ζ_pow_val, AddChar.map_add_eq_mul]
  · intro _ _ z
    change (ZMod.stdAddChar (a z) : ℂ).im = 0
    rw [← Complex.conj_eq_iff_im, ← AddChar.map_neg_eq_conj, ZMod.neg_eq_self_mod_two]
  · intro z
    have hnorm : ‖φ z‖ = 1 := by
      change ‖(ZMod.stdAddChar (a z) : ℂ)‖ = 1
      rw [← ζ_pow_val]
      exact norm_ζ_pow (a z)
    exact ⟨(), fun hz => by simp [hz] at hnorm⟩

end TopComb.Volovikov
