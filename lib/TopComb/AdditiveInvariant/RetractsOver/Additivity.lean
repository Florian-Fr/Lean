module

public import TopComb.AdditiveInvariant.RetractsOver.TypeSum
public import TopComb.AdditiveInvariant.Over.Additivity
public import TopComb.EulerCharacteristic.NegativeSpace

@[expose] public section

/-!
# Homotopy invariance and additivity of `χ(Z(f, α)/Aut(α))` for equivariant retracts

Let `f : Z → X` be a `G`-map from a compact `G`-ENR to a `G`-space, for a compact Lie group `G`, and
`α : G/H → X` an object of the component category `π₀(G, X)`. The Euler characteristic
`fiberEulerChar α f = χ(Z(f, α)/Aut(α))` is formed with Čech cohomology.

* `GSpaceCat.points_of_isPushout`: a pushout of `G`-spaces along a `G`-cofibration `k : Z₀ → Z₁`,
  on the level of points.
* `IsGENR.fiberEulerChar_eq_of_isGHomotopyEquiv`: homotopy invariance
  (T. tom Dieck, *Transformation Groups*, IV(1.15)(i)).
* `IsGENR.fiberEulerChar_isPushout`: additivity for pushouts along `G`-cofibrations
  (IV(1.15)(ii)).
* `IsGENR.fiberEulerChar_sum`, `IsGENR.fiberEulerChar_prod_negComplex`: disjoint unions, and
  products with the wedge of two circles (p. 232).
-/

noncomputable section

attribute [-instance] PUnit.instMulAction PUnit.instSMul_mathlib

open Set Topology CategoryTheory MulAction

universe u

namespace TopComb

open Cech

variable {G : Type u} [Group G] [TopologicalSpace G] {X : GSpaceCat.{u} G}

/-! ### Pushouts along cofibrations -/

namespace GSpaceCat

variable {Z₀ Z₁ Z₂ P : GSpaceCat.{u} G} {k : Z₀ ⟶ Z₁} {l : Z₀ ⟶ Z₂} {j₁ : Z₁ ⟶ P} {j₂ : Z₂ ⟶ P}

/-- A `G`-space with the indiscrete topology. -/
def indiscrete (S : Type u) [MulAction G S] : GSpaceCat.{u} G :=
  let _ : TopologicalSpace S := ⊤
  have : ContinuousSMul G S := ⟨continuous_top⟩
  ⟨S⟩

/-- An equivariant function to a `G`-space with the indiscrete topology is a `G`-map. -/
def homIndiscrete {S : Type u} [MulAction G S] (Z : GSpaceCat.{u} G) (f : Z → S)
    (hf : ∀ (g : G) z, f (g • z) = g • f z) : Z ⟶ indiscrete (G := G) S where
  toFun := @ContinuousMap.mk Z S _ ⊤ f continuous_top
  map_smul := hf

open Classical in
/-- **A pushout along a `G`-cofibration, on the level of points**: for a pushout `P` of
`k : Z₀ → Z₁`, a `G`-cofibration, and `l : Z₀ → Z₂`, the maps `k` and `Z₂ → P` are injective, `P` is
covered by the images of `Z₁` and `Z₂`, points of `Z₁` whose image lies in the image of `Z₂` come
from `Z₀`, and `Z₁ → P` is injective outside the image of `Z₀`. -/
theorem points_of_isPushout [LocallyCompactSpace G] (hk : IsGCofibration k)
    (hP : IsPushout k l j₁ j₂) :
    Function.Injective k.toFun ∧ Function.Injective j₂.toFun ∧
      (∀ p, p ∈ range j₁.toFun ∨ p ∈ range j₂.toFun) ∧
      (∀ x y, j₁.toFun x = j₂.toFun y → x ∈ range k.toFun) ∧
      ∀ x x', x ∉ range k.toFun → j₁.toFun x = j₁.toFun x' → x = x' := by
  have hrk : ∀ (g : G) x, g • x ∈ range k.toFun ↔ x ∈ range k.toFun := by
    refine fun g x => ⟨?_, ?_⟩
    · rintro ⟨a, ha⟩
      exact ⟨g⁻¹ • a, by rw [k.map_smul, ha, inv_smul_smul]⟩
    · rintro ⟨a, rfl⟩
      exact ⟨g • a, k.map_smul g a⟩
  -- a homotopy in the double mapping cylinder
  have hcyl : ∀ {W : GSpaceCat.{u} G} (m : Z₀ ⟶ W), ∃ H : Z₁ ⟶ doubleCylinder k m,
      ∀ a, H.toFun (k.toFun a) = (cylRight k m).toFun (m.toFun a) := by
    intro W m
    obtain ⟨H, -, hH, hHk⟩ := hk (doubleCylinder k m) (cylLeft k m)
      ⟨fun p => cylPt k m p.1 p.2, continuous_cylPt k m⟩ (fun a => cylMid_zero k m a)
      (fun t g a => cylPt_smul k m t g a)
    exact ⟨⟨H.comp ((ContinuousMap.const _ 1).prodMk (.id _)), fun g x => hH 1 g x⟩,
      fun a => (hHk 1 a).trans (cylMid_one k m a)⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨H, hH⟩ := hcyl (𝟙 Z₀)
    intro a b hab
    have := (hH a).symm.trans ((congrArg H.toFun hab).trans (hH b))
    exact (isEmbedding_cylRight k (𝟙 Z₀)).injective this
  · obtain ⟨H, hH⟩ := hcyl l
    have hw : k ≫ H = l ≫ cylRight k l := hom_ext_apply hH
    intro y y' hyy'
    have h : ∀ z, (hP.desc H (cylRight k l) hw).toFun (j₂.toFun z) = (cylRight k l).toFun z :=
      fun z => congrArg (fun f : Z₂ ⟶ _ => f.toFun z) (hP.inr_desc H (cylRight k l) hw)
    exact (isEmbedding_cylRight k l).injective ((h y).symm.trans ((congrArg _ hyy').trans (h y')))
  · let act : MulAction G (ULift.{u} Prop) :=
      { smul := fun _ x => x, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
    have hinv : ∀ (g : G) p, (g • p ∈ range j₁.toFun ∨ g • p ∈ range j₂.toFun) ↔
        (p ∈ range j₁.toFun ∨ p ∈ range j₂.toFun) := by
      have h : ∀ (g : G) p, (p ∈ range j₁.toFun ∨ p ∈ range j₂.toFun) →
          (g • p ∈ range j₁.toFun ∨ g • p ∈ range j₂.toFun) := by
        rintro g p (⟨x, rfl⟩ | ⟨x, rfl⟩)
        exacts [Or.inl ⟨g • x, j₁.map_smul g x⟩, Or.inr ⟨g • x, j₂.map_smul g x⟩]
      exact fun g p => ⟨fun hp => by simpa using h g⁻¹ _ hp, h g p⟩
    let u : P ⟶ indiscrete (G := G) (ULift.{u} Prop) := homIndiscrete P
      (fun p => ⟨p ∈ range j₁.toFun ∨ p ∈ range j₂.toFun⟩)
      fun g p => congrArg ULift.up (propext (hinv g p))
    let v : P ⟶ indiscrete (G := G) (ULift.{u} Prop) := homIndiscrete P
      (fun _ => ⟨True⟩) fun _ _ => rfl
    have huv : u = v := hP.hom_ext
      (hom_ext_apply fun x => congrArg ULift.up (eq_true (Or.inl ⟨x, rfl⟩)))
      (hom_ext_apply fun x => congrArg ULift.up (eq_true (Or.inr ⟨x, rfl⟩)))
    intro p
    exact of_eq_true (congrArg ULift.down (congrArg (fun f : P ⟶ _ => f.toFun p) huv))
  · let act : MulAction G (ULift.{u} Prop) :=
      { smul := fun _ x => x, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
    let u : Z₁ ⟶ indiscrete (G := G) (ULift.{u} Prop) := homIndiscrete Z₁
      (fun x => ⟨x ∈ range k.toFun⟩) fun g x => congrArg ULift.up (propext (hrk g x))
    let v : Z₂ ⟶ indiscrete (G := G) (ULift.{u} Prop) := homIndiscrete Z₂
      (fun _ => ⟨True⟩) fun _ _ => rfl
    have hw : k ≫ u = l ≫ v := hom_ext_apply fun a => congrArg ULift.up (eq_true ⟨a, rfl⟩)
    intro x y hxy
    have h₁ : (hP.desc u v hw).toFun (j₁.toFun x) = u.toFun x :=
      congrArg (fun f : Z₁ ⟶ _ => f.toFun x) (hP.inl_desc u v hw)
    have h₂ : (hP.desc u v hw).toFun (j₂.toFun y) = v.toFun y :=
      congrArg (fun f : Z₂ ⟶ _ => f.toFun y) (hP.inr_desc u v hw)
    exact of_eq_true (congrArg ULift.down (h₁.symm.trans ((congrArg _ hxy).trans h₂)))
  · let act : MulAction G (Option Z₁) :=
      { smul := fun g => Option.map (g • ·)
        one_smul := by rintro (_ | x); exacts [rfl, congrArg some (one_smul G x)]
        mul_smul := by rintro g h (_ | x); exacts [rfl, congrArg some (mul_smul g h x)] }
    let u : Z₁ ⟶ indiscrete (G := G) (Option Z₁) := homIndiscrete Z₁
      (fun x => if x ∈ range k.toFun then none else some x) fun g x => by
        by_cases hx : x ∈ range k.toFun
        · rw [ite_eq_left ((hrk g x).2 hx), ite_eq_left hx]
          rfl
        · rw [ite_eq_right (mt (hrk g x).1 hx), ite_eq_right hx]
          rfl
    let v : Z₂ ⟶ indiscrete (G := G) (Option Z₁) := homIndiscrete Z₂ (fun _ => none) fun _ _ => rfl
    have hw : k ≫ u = l ≫ v := hom_ext_apply fun a => ite_eq_left ⟨a, rfl⟩
    intro x x' hx hxx'
    have h : ∀ x, (hP.desc u v hw).toFun (j₁.toFun x) = u.toFun x := fun x =>
      congrArg (fun f : Z₁ ⟶ _ => f.toFun x) (hP.inl_desc u v hw)
    have h₁ : u.toFun x = u.toFun x' := (h x).symm.trans ((congrArg _ hxx').trans (h x'))
    have h₂ : (if x ∈ range k.toFun then none else some x) =
      (if x' ∈ range k.toFun then none else some x') := h₁
    rw [ite_eq_right hx] at h₂
    by_cases hx' : x' ∈ range k.toFun
    · rw [ite_eq_left hx'] at h₂
      exact absurd h₂ (Option.some_ne_none x)
    · rw [ite_eq_right hx'] at h₂
      exact Option.some_injective _ h₂

end GSpaceCat

variable [IsTopologicalGroup G]

/-- **The Euler characteristic `χ(Z(f, α)/Aut(α))`** (tom Dieck, p. 232) of a space `f : Z → X` over
`X`, formed with Čech cohomology. -/
def fiberEulerChar (α : OrbitComponent G X) {Z : GSpaceCat.{u} G} (f : Z ⟶ X) : ℤ :=
  Cech.eulerChar (FiberOrbit α f) ∅

variable [CompactSpace G] (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)

include hG

/-- **Homotopy invariance** (tom Dieck IV(1.15)(i)): `χ(Z(f, α)/Aut(α)) = χ(W(g, α)/Aut(α))` if
there is a `G`-homotopy equivalence `σ : Z → W` with `g σ ≃_G f`. -/
theorem IsGENR.fiberEulerChar_eq_of_isGHomotopyEquiv {Z W : GSpaceCat.{u} G} [CompactSpace Z]
    [CompactSpace W] (hZ : IsGENR G Z) (hW : IsGENR G W) {f : Z ⟶ X} {g : W ⟶ X}
    (α : OrbitComponent G X) {σ : Z ⟶ W} (hσ : GSpaceCat.IsGHomotopyEquiv σ)
    (h : GSpaceCat.GHomotopic (σ ≫ g) f) : fiberEulerChar α f = fiberEulerChar α g := by
  have := hZ.isENR.metrizableSpace
  have := hW.isENR.metrizableSpace
  obtain ⟨h₁, _⟩ := hZ.isENR_fiberOrbit hG f α
  obtain ⟨h₂, _⟩ := hW.isENR_fiberOrbit hG g α
  have := h₁.metrizableSpace
  have := h₂.metrizableSpace
  exact Cech.eulerChar_eq_of_homotopyEquiv (FiberOrbit.nonempty_homotopyEquiv α hσ h).some

/-- **Additivity** (tom Dieck IV(1.15)(ii)): for a pushout `P` of compact `G`-ENRs along a
`G`-cofibration `k : Z₀ → Z₁` and a `G`-map `f : P → X`,
`χ(P(f, α)/Aut(α)) + χ(Z₀(f₀, α)/Aut(α)) = χ(Z₁(f₁, α)/Aut(α)) + χ(Z₂(f₂, α)/Aut(α))`. -/
theorem IsGENR.fiberEulerChar_isPushout {Z₀ Z₁ Z₂ P : GSpaceCat.{u} G} [CompactSpace Z₀]
    [CompactSpace Z₁] [CompactSpace Z₂] [CompactSpace P] (h₀ : IsGENR G Z₀) (h₁ : IsGENR G Z₁)
    (h₂ : IsGENR G Z₂) (h : IsGENR G P) {k : Z₀ ⟶ Z₁} {l : Z₀ ⟶ Z₂} {j₁ : Z₁ ⟶ P} {j₂ : Z₂ ⟶ P}
    (hk : GSpaceCat.IsGCofibration k) (hP : IsPushout k l j₁ j₂) (f : P ⟶ X)
    (α : OrbitComponent G X) :
    fiberEulerChar α f + fiberEulerChar α (k ≫ j₁ ≫ f) =
      fiberEulerChar α (j₁ ≫ f) + fiberEulerChar α (j₂ ≫ f) := by
  have := hG.t2Space
  have := h₀.isENR.metrizableSpace
  have := h₁.isENR.metrizableSpace
  have := h₂.isENR.metrizableSpace
  have := h.isENR.metrizableSpace
  obtain ⟨hkinj, hjinj, hcov, hmeet, hinj⟩ := GSpaceCat.points_of_isPushout hk hP
  obtain ⟨e₀, _⟩ := h₀.isENR_fiberOrbit hG (k ≫ j₁ ≫ f) α
  obtain ⟨e₁, _⟩ := h₁.isENR_fiberOrbit hG (j₁ ≫ f) α
  obtain ⟨e₂, _⟩ := h₂.isENR_fiberOrbit hG (j₂ ≫ f) α
  obtain ⟨e, _⟩ := h.isENR_fiberOrbit hG f α
  have := e₀.metrizableSpace
  have := e₁.metrizableSpace
  have := e₂.metrizableSpace
  have := e.metrizableSpace
  have hmem : ∀ {Z W : GSpaceCat.{u} G} (σ : Z ⟶ W) (g : W ⟶ X), ∀ z ∈ α.fiber (σ ≫ g),
      σ.toFun z ∈ α.fiber g := fun σ g z hz =>
    ⟨fun a ha => by rw [← σ.map_smul, hz.1 a ha], hz.2⟩
  obtain ⟨κ, hκ⟩ := FiberOrbit.exists_map (α := α) k (hmem k (j₁ ≫ f))
  obtain ⟨σ₁, hσ₁⟩ := FiberOrbit.exists_map (α := α) j₁ (hmem j₁ f)
  obtain ⟨σ₂, hσ₂⟩ := FiberOrbit.exists_map (α := α) j₂ (hmem j₂ f)
  -- maps induced by injective maps are injective
  have hinjective : ∀ {Z W : GSpaceCat.{u} G} (σ : Z ⟶ W) (g : W ⟶ X)
      (τ : C(FiberOrbit α (σ ≫ g), FiberOrbit α g))
      (_ : ∀ z : α.fiber (σ ≫ g), τ (.mk z) = .mk ⟨σ.toFun z, hmem σ g z z.2⟩)
      (_ : Function.Injective σ.toFun), Function.Injective τ := by
    intro Z W σ g τ hτ hσ a b hab
    obtain ⟨z, rfl⟩ := FiberOrbit.mk_surjective a
    obtain ⟨w, rfl⟩ := FiberOrbit.mk_surjective b
    rw [hτ, hτ] at hab
    obtain ⟨n, hn, hnz⟩ := FiberOrbit.mk_eq_mk_iff.1 hab
    exact FiberOrbit.mk_eq_mk_iff.2 ⟨n, hn, hσ ((σ.map_smul n w).trans hnz)⟩
  have hκe : IsClosedEmbedding κ :=
    κ.continuous.isClosedEmbedding (hinjective k (j₁ ≫ f) κ hκ hkinj)
  have hσ₂e : IsClosedEmbedding σ₂ := σ₂.continuous.isClosedEmbedding (hinjective j₂ f σ₂ hσ₂ hjinj)
  have hpre : σ₁ ⁻¹' range σ₂ = range κ := by
    ext q
    obtain ⟨z, rfl⟩ := FiberOrbit.mk_surjective q
    constructor
    · rintro ⟨q', hq'⟩
      obtain ⟨y, rfl⟩ := FiberOrbit.mk_surjective q'
      rw [hσ₁, hσ₂] at hq'
      obtain ⟨n, -, hnz⟩ := FiberOrbit.mk_eq_mk_iff.1 hq'.symm
      have hnz' : j₁.toFun (z : Z₁) = j₂.toFun (n • (y : Z₂)) :=
        hnz.symm.trans (j₂.map_smul n y).symm
      obtain ⟨a, ha⟩ := hmeet _ _ hnz'
      have hak : a ∈ α.fiber (k ≫ j₁ ≫ f) := by
        refine ⟨fun m hm => hkinj ?_, ?_⟩
        · rw [k.map_smul, ha, z.2.1 m hm]
        · change (j₁ ≫ f).toFun (k.toFun a) ∈ _
          rw [ha]
          exact z.2.2
      exact ⟨.mk ⟨a, hak⟩, (hκ _).trans (congrArg FiberOrbit.mk (Subtype.ext ha))⟩
    · rintro ⟨q', hq'⟩
      obtain ⟨a, rfl⟩ := FiberOrbit.mk_surjective q'
      rw [← hq', hκ]
      have hw : ∀ b, j₁.toFun (k.toFun b) = j₂.toFun (l.toFun b) := fun b =>
        congrArg (fun f : Z₀ ⟶ P => f.toFun b) hP.w
      refine ⟨.mk ⟨l.toFun a, ⟨fun m hm => by rw [← l.map_smul, a.2.1 m hm], ?_⟩⟩, ?_⟩
      · change f.toFun (j₂.toFun (l.toFun a)) ∈ _
        rw [← hw]
        exact a.2.2
      · rw [hσ₂, hσ₁]
        exact congrArg FiberOrbit.mk (Subtype.ext (hw a).symm)
  have hcover : range σ₁ ∪ range σ₂ = univ := by
    refine eq_univ_of_forall fun q => ?_
    obtain ⟨⟨p, hp⟩, rfl⟩ := FiberOrbit.mk_surjective q
    rcases hcov p with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · by_cases hx : x ∈ range k.toFun
      · obtain ⟨a, rfl⟩ := hx
        have hw : j₁.toFun (k.toFun a) = j₂.toFun (l.toFun a) :=
          congrArg (fun f : Z₀ ⟶ P => f.toFun a) hP.w
        refine Or.inr ⟨.mk ⟨l.toFun a, ⟨fun m hm => hjinj ?_, ?_⟩⟩, ?_⟩
        · rw [j₂.map_smul, ← hw, hp.1 m hm]
        · change f.toFun (j₂.toFun (l.toFun a)) ∈ _
          rw [← hw]
          exact hp.2
        · rw [hσ₂]
          exact congrArg FiberOrbit.mk (Subtype.ext hw.symm)
      · refine Or.inl ⟨.mk ⟨x, ⟨fun m hm => ?_, hp.2⟩⟩, hσ₁ _⟩
        refine (hinj x (m • x) hx ?_).symm
        rw [j₁.map_smul, hp.1 m hm]
    · refine Or.inr ⟨.mk ⟨y, ⟨fun m hm => hjinj ?_, hp.2⟩⟩, hσ₂ _⟩
      rw [j₂.map_smul, hp.1 m hm]
  have hσ₁inj : InjOn σ₁ (σ₁ ⁻¹' range σ₂)ᶜ := by
    rw [hpre]
    intro a ha b _ hab
    obtain ⟨z, rfl⟩ := FiberOrbit.mk_surjective a
    obtain ⟨w, rfl⟩ := FiberOrbit.mk_surjective b
    rw [hσ₁, hσ₁] at hab
    obtain ⟨n, hn, hnz⟩ := FiberOrbit.mk_eq_mk_iff.1 hab
    refine FiberOrbit.mk_eq_mk_iff.2 ⟨n, hn, (hinj (z : Z₁) _ (fun ⟨a, hz⟩ => ha ?_) ?_).symm⟩
    · refine ⟨.mk ⟨a, ⟨fun m hm => hkinj ?_, ?_⟩⟩, (hκ _).trans
        (congrArg FiberOrbit.mk (Subtype.ext hz))⟩
      · rw [k.map_smul, hz, z.2.1 m hm]
      · change (j₁ ≫ f).toFun (k.toFun a) ∈ _
        rw [hz]
        exact z.2.2
    · exact hnz.symm.trans (j₁.map_smul n w).symm
  -- the two pairs
  have key : ∀ {A Y : Type u} [TopologicalSpace A] [TopologicalSpace Y] [CompactSpace A]
      [CompactSpace Y] [T2Space Y] [T2Space A] (i : C(A, Y)) (_ : IsClosedEmbedding i)
      (_ : IsENR A) (_ : IsENR Y),
      Cech.eulerChar Y ∅ = Cech.eulerChar Y (range i) + Cech.eulerChar A ∅ := by
    intro A Y _ _ _ _ _ _ i hi hA hY
    have := hY.metrizableSpace
    let ε : A ≃ₜ range i := hi.isEmbedding.toHomeomorph
    have h₁ : CohomologyFG ↥(range i) (Subtype.val ⁻¹' ∅) intCoeff.{u} :=
      (cohomologyFG_iff_of_homeomorph ε rfl).1 hA.cohomologyFG
    rw [eulerChar_triple hi.isClosed_range (empty_subset _)
      (cohomologyFG_triple_quotient hi.isClosed_range (empty_subset _) hY.cohomologyFG h₁) h₁]
    exact congrArg _ (eulerChar_eq_of_homeomorph ε rfl).symm
  have E₁ := key κ hκe e₀ e₁
  have E₂ := key σ₂ hσ₂e e₂ e
  have E₃ := eulerChar_eq_of_relHomeomorph σ₁.continuous hσ₂e.isClosed_range hcover hσ₁inj
  rw [hpre] at E₃
  rw [fiberEulerChar, fiberEulerChar, fiberEulerChar, fiberEulerChar, E₂, E₁, E₃]
  ring

/-! ### Disjoint unions and products with a space with trivial action -/

omit hG [CompactSpace G] [IsTopologicalGroup G] in
/-- The `G`-map `Z ⊕ W → X` given by `f : Z → X` and `g : W → X`. -/
def GSpaceCat.sumDesc {Z W : GSpaceCat.{u} G} (f : Z ⟶ X) (g : W ⟶ X) : Z.sum W ⟶ X where
  toFun := ⟨Sum.elim f.toFun g.toFun, f.toFun.continuous.sumElim g.toFun.continuous⟩
  map_smul a := by
    rintro (z | w)
    exacts [f.map_smul a z, g.map_smul a w]

/-- **Disjoint unions** (tom Dieck, p. 232):
`χ((Z ⊕ W)(f ⊕ g, α)/Aut(α)) = χ(Z(f, α)/Aut(α)) + χ(W(g, α)/Aut(α))`. -/
theorem IsGENR.fiberEulerChar_sum {Z W : GSpaceCat.{u} G} [CompactSpace Z] [CompactSpace W]
    (hZ : IsGENR G Z) (hW : IsGENR G W) (f : Z ⟶ X) (g : W ⟶ X) (α : OrbitComponent G X) :
    fiberEulerChar α (GSpaceCat.sumDesc f g) = fiberEulerChar α f + fiberEulerChar α g := by
  let act : MulAction G PEmpty.{u + 1} :=
    { smul := fun _ x => x, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  have : ContinuousSMul G PEmpty.{u + 1} := ⟨continuous_snd⟩
  let E : GSpaceCat.{u} G := ⟨PEmpty.{u + 1}⟩
  have hE : IsGENR G E := Or.inl (inferInstanceAs (IsEmpty PEmpty))
  have : IsEmpty E := inferInstanceAs (IsEmpty PEmpty)
  let ini : ∀ T : GSpaceCat.{u} G, E ⟶ T := fun T =>
    ⟨⟨isEmptyElim, continuous_of_const fun x => isEmptyElim x⟩, fun _ x => isEmptyElim x⟩
  have hcof : GSpaceCat.IsGCofibration (ini Z) := fun T t h _ _ =>
    ⟨t.toFun.comp ContinuousMap.snd, fun _ => rfl, fun _ a x => t.map_smul a x,
      fun _ a => isEmptyElim a⟩
  let j₁ : Z ⟶ Z.sum W := ⟨⟨Sum.inl, continuous_inl⟩, fun _ _ => rfl⟩
  let j₂ : W ⟶ Z.sum W := ⟨⟨Sum.inr, continuous_inr⟩, fun _ _ => rfl⟩
  have hP : IsPushout (ini Z) (ini W) j₁ j₂ :=
    GSpaceCat.isPushout_of_isClosedMap (GSpaceCat.hom_ext_apply fun x => isEmptyElim x)
      isClosedMap_inl isClosedMap_inr (by rintro (z | w); exacts [Or.inl ⟨z, rfl⟩, Or.inr ⟨w, rfl⟩])
      Sum.inr_injective (fun x y h => absurd h Sum.inl_ne_inr)
      fun x x' h => Or.inl (Sum.inl_injective h)
  have key := hE.fiberEulerChar_isPushout hG hZ hW (hZ.sum hG hW) hcof hP
    (GSpaceCat.sumDesc f g) α
  have : IsEmpty (FiberOrbit α (ini Z ≫ j₁ ≫ GSpaceCat.sumDesc f g)) :=
    ⟨fun q => isEmptyElim ((FiberOrbit.mk_surjective q).choose : E)⟩
  rw [show fiberEulerChar α (ini Z ≫ j₁ ≫ GSpaceCat.sumDesc f g) = 0 from
    Cech.eulerChar_of_isEmpty _ _, add_zero] at key
  exact key

/-- **Products with the wedge `A` of two circles** (tom Dieck, p. 232): for a `G`-space `P` with an
equivariant homeomorphism `P ≅ Z × A`, `A` with trivial action,
`χ(P(f pr, α)/Aut(α)) = -χ(Z(f, α)/Aut(α))`. -/
theorem IsGENR.fiberEulerChar_prod_negComplex {Z P : GSpaceCat.{u} G} [CompactSpace Z]
    (hZ : IsGENR G Z) (e : P ≃ₜ Z × negComplex.{u}.space)
    (he : ∀ (g : G) p, e (g • p) = (g • (e p).1, (e p).2)) (f : Z ⟶ X) (h : P ⟶ X)
    (hh : ∀ p, h.toFun p = f.toFun (e p).1) (α : OrbitComponent G X) :
    fiberEulerChar α h = -fiberEulerChar α f := by
  obtain ⟨h₁, _⟩ := hZ.isENR_fiberOrbit hG f α
  let _ : MulAction α.stabilizer negComplex.{u}.space :=
    { smul := fun _ x => x, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  have hfst : ∀ p : P, p ∈ α.fiber h ↔ (e p).1 ∈ α.fiber f := fun p => by
    refine and_congr ⟨fun hp k hk => ?_, fun hp k hk => e.injective ?_⟩ (by rw [hh])
    · exact congrArg Prod.fst ((he k p).symm.trans (congrArg e (hp k hk)))
    · rw [he]
      exact Prod.ext (hp k hk) rfl
  let e' : α.fiber h ≃ₜ α.fiber f × negComplex.{u}.space :=
    { toFun := fun p => (⟨(e p).1, (hfst p).1 p.2⟩, (e p).2)
      invFun := fun p => ⟨e.symm (p.1, p.2), (hfst _).2 (by
        rw [e.apply_symm_apply]
        exact p.1.2)⟩
      left_inv := fun p => Subtype.ext (e.symm_apply_apply p)
      right_inv := fun p => by
        refine Prod.ext (Subtype.ext ?_) ?_
        · change (e (e.symm (p.1, p.2))).1 = p.1
          rw [e.apply_symm_apply]
        · change (e (e.symm (p.1, p.2))).2 = p.2
          rw [e.apply_symm_apply]
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hsm : ∀ (n : α.stabilizer) (p : α.fiber h), e' (n • p) = n • e' p := fun n p =>
    Prod.ext (Subtype.ext (congrArg Prod.fst (he n p) :)) (congrArg Prod.snd (he n p) :)
  let ε := (orbitQuotientCongr e' hsm).trans (orbitProdHomeomorphOfTrivial fun _ _ => rfl)
  exact (Cech.eulerChar_eq_of_homeomorph ε (B := ∅) preimage_empty).trans
    (eulerChar_prod_negComplex h₁)

end TopComb
