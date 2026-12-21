module

public import PaperLib.AlgebraicTopology.Equivariant.BorelConstruction
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Basic

/-!
# Formal properties of Borel cohomology for discrete groups

For a discrete group `G` acting on a space `X`, the Borel construction `X_G = EG ×_G X` and
`H*_G(X) = H*(X_G)` are the vendored PaperLib's `AlgebraicTopology.borelSpace` and
`AlgebraicTopology.borelCohomology`, over Milnor's `EG`. This file adds:

* `TopComb.borelChangeMap_comp`: the change-of-group maps `X_H → X_G` compose strictly;
* `TopComb.borelCohomologyChange`: the induced map `H*_G(X) → H*_H(X)` along `φ : H →* G` (the
  restriction `res^G_K` for a subgroup), its composition law
  (`TopComb.borelCohomologyChange_comp`) and its compatibility with the `H*(BG)`-module
  structure (`TopComb.borelCohomologyChange_borelCupAction`);
* `TopComb.bijective_borelCohomology_of_quotientCovering`: for a free action with quotient
  covering map `X → B`, the pullback `H*(B; k) → H*_G(X; k)` is an isomorphism (field `k`);
* `TopComb.borelFiberIncl_comp_smul_homotopic`: `j ∘ l_g ≃ j` for the fibre inclusion
  `j : X → X_G`, so the image of `j* : H*_G(X) → H*(X)` consists of `G`-invariant classes
  (`TopComb.smul_singularCohomologyMap_borelFiberIncl`);
* `TopComb.exists_rightInverse_of_surjective_projective`: a surjective `j*` onto a projective
  module has a right inverse (a cohomology extension of the fibre).

These are the formal properties (1.3), (1.6)–(1.8), (1.11), (1.15) and (1.16) of T. tom Dieck,
*Transformation Groups* (de Gruyter, 1987), III.1, pp. 178–182, for discrete groups.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory TauCeti AlgebraicTopology

namespace TopComb

universe w v u

section ChangeOfGroup

variable {G H L X : Type w} [Group G] [Group H] [Group L] [TopologicalSpace X] [MulAction G X]
  [MulAction H X] [MulAction L X]

/-- The change-of-group map `X_H → X_G`, `[e, x] ↦ [φ_* e, x]`, for an `H`-action on `X`
through `φ : H →* G`. -/
def borelChangeMap (φ : H →* G) (hφ : ∀ (h : H) (x : X), h • x = φ h • x) :
    C(borelSpace H X, borelSpace G X) :=
  borelChangeOfGroup φ (ContinuousMap.id X) fun h x => hφ h x

@[simp]
theorem borelChangeMap_mk (φ : H →* G) (hφ : ∀ (h : H) (x : X), h • x = φ h • x)
    (e : universalGSpace H) (x : X) :
    borelChangeMap φ hφ (borelMk H e x) = borelMk G (φ.universalGSpaceMap e) x :=
  rfl

/-- `π_G ∘ φ_* = Bφ ∘ π_H`. -/
theorem borelBaseProj_comp_borelChangeMap (φ : H →* G)
    (hφ : ∀ (h : H) (x : X), h • x = φ h • x) :
    (borelBaseProj G X).comp (borelChangeMap φ hφ) =
      φ.classifyingSpaceMap.comp (borelBaseProj H X) :=
  borelBaseProj_comp_borelChangeOfGroup φ _ _

/-- **The change-of-group maps compose**: for `ψ : L →* H` and `φ : H →* G` compatible with
the actions on `X`, `φ_* ∘ ψ_* = (φ ∘ ψ)_* : X_L → X_G`. -/
theorem borelChangeMap_comp (φ : H →* G) (ψ : L →* H)
    (hφ : ∀ (h : H) (x : X), h • x = φ h • x) (hψ : ∀ (l : L) (x : X), l • x = ψ l • x) :
    (borelChangeMap φ hφ).comp (borelChangeMap ψ hψ) =
      borelChangeMap (φ.comp ψ) (fun l x => by rw [hψ, hφ]; rfl) := by
  ext z
  obtain ⟨⟨e, x⟩, rfl⟩ := borelMk_surjective z
  simp [MonoidHom.universalGSpaceMap_comp]

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] {R : C} {k : Type*}
  [Ring k] [Linear k C] {M : C}

variable (R k M) in
/-- **The change-of-group map** `H*_G(X) → H*_H(X)` along `φ : H →* G` for an `H`-action on `X`
through `φ`; for the inclusion of a subgroup it is the restriction `res^G_K`. -/
def borelCohomologyChange (φ : H →* G) (hφ : ∀ (h : H) (x : X), h • x = φ h • x) (n : ℕ) :
    borelCohomology G X R k M n ⟶ borelCohomology H X R k M n :=
  TopCat.singularCohomologyMap (TopCat.ofHom (borelChangeMap φ hφ)) n

/-- **Restrictions compose**: `res_ψ ∘ res_φ = res_{φ ∘ ψ}`. -/
theorem borelCohomologyChange_comp (φ : H →* G) (ψ : L →* H)
    (hφ : ∀ (h : H) (x : X), h • x = φ h • x) (hψ : ∀ (l : L) (x : X), l • x = ψ l • x)
    (n : ℕ) :
    borelCohomologyChange R k M φ hφ n ≫ borelCohomologyChange R k M ψ hψ n =
      borelCohomologyChange R k M (φ.comp ψ) (fun l x => by rw [hψ, hφ]; rfl) n := by
  change TopCat.singularCohomologyMap (R := R) (k := k) (M := M)
      (TopCat.ofHom (borelChangeMap φ hφ)) n ≫
      TopCat.singularCohomologyMap (TopCat.ofHom (borelChangeMap ψ hψ)) n = _
  rw [← TopCat.singularCohomologyMap_comp, ← TopCat.ofHom_comp]
  exact congrArg (fun f => TopCat.singularCohomologyMap (TopCat.ofHom f) n)
    (borelChangeMap_comp φ ψ hφ hψ)

end ChangeOfGroup

section CupCompat

variable {G H X : Type w} [Group G] [Group H] [TopologicalSpace X] [MulAction G X]
  [MulAction H X] (k : Type w) [CommRing k]

/-- **Restriction is a module map over `res : H*(BG) → H*(BH)`**:
`res(x y) = res(x) res(y)` for `x ∈ H*(BG)` and `y ∈ H*_G(X)`. -/
theorem borelCohomologyChange_borelCupAction (M : ModuleCat.{w} k) (φ : H →* G)
    (hφ : ∀ (h : H) (x : X), h • x = φ h • x) (p q n : ℕ) (h : p + q = n)
    (c : (TopCat.of (classifyingSpace G)).singularCohomology
      (ModuleCat.of k k) k (ModuleCat.of k k) p)
    (α : borelCohomology G X (ModuleCat.of k k) k M q) :
    borelCohomologyChange (ModuleCat.of k k) k M φ hφ n (borelCupAction k M p q n h c α) =
      borelCupAction k M p q n h
        (TopCat.singularCohomologyMap (TopCat.ofHom φ.classifyingSpaceMap) p c)
        (borelCohomologyChange (ModuleCat.of k k) k M φ hφ q α) := by
  have hmor : TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k)
        (M := ModuleCat.of k k) (TopCat.ofHom φ.classifyingSpaceMap) p ≫
        TopCat.singularCohomologyMap (TopCat.ofHom (borelBaseProj H X)) p =
      TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k)
        (M := ModuleCat.of k k) (TopCat.ofHom (borelBaseProj G X)) p ≫
        TopCat.singularCohomologyMap (TopCat.ofHom (borelChangeMap φ hφ)) p := by
    rw [← TopCat.singularCohomologyMap_comp, ← TopCat.singularCohomologyMap_comp,
      ← TopCat.ofHom_comp, ← TopCat.ofHom_comp, borelBaseProj_comp_borelChangeMap]
  have hc : borelBaseCohomologyPullback H X (ModuleCat.of k k) k (ModuleCat.of k k) p
      (TopCat.singularCohomologyMap (TopCat.ofHom φ.classifyingSpaceMap) p c) =
      TopCat.singularCohomologyMap (TopCat.ofHom (borelChangeMap φ hφ)) p
        (borelBaseCohomologyPullback G X (ModuleCat.of k k) k (ModuleCat.of k k) p c) := by
    have := ConcreteCategory.congr_hom hmor c
    simp only [ConcreteCategory.comp_apply] at this
    exact this
  rw [borelCupAction_apply, borelCupAction_apply, hc]
  exact (TopCat.singularCup_naturality (TopCat.ofHom (borelChangeMap φ hφ)) k
    (λ_ (ModuleCat.of k k)).inv (λ_ M).hom p q n h _ α).symm

end CupCompat

section Free

variable {G X B : Type w} [Group G] [TopologicalSpace X] [TopologicalSpace B] [MulAction G X]
  {q : X → B}

/-- **Free actions: `H*_G(X) ≅ H*(X/G)`.** If `q : X → B` is the quotient covering map of the
action of `G` on `X`, the Cartan–Borel projection `p_q : X_G → B` induces isomorphisms
`p_q^* : Hⁿ(B; k) ≅ Hⁿ_G(X; k)` for coefficients in a field `k` (PaperLib's
`borelCohomologyFieldEquivOfQuotientCovering`). -/
theorem bijective_borelCohomology_of_quotientCovering (hq : IsQuotientCoveringMap q G)
    (k : Type w) [Field k] (n : ℕ) :
    Function.Bijective (TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k)
      (M := ModuleCat.of k k) (TopCat.ofHom (borelQuotientProj hq)) n) := by
  have h := (borelCohomologyFieldEquivOfQuotientCovering hq k n).bijective
  have he : ⇑(borelCohomologyFieldEquivOfQuotientCovering hq k n) =
      ⇑(TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k)
        (M := ModuleCat.of k k) (TopCat.ofHom (borelQuotientProj hq)) n) :=
    funext fun α => borelCohomologyFieldEquivOfQuotientCovering_apply hq k n α
  rwa [he] at h

end Free

section Fibre

variable {G X : Type w} [Group G] [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]

/-- The left translation `l_g : X → X`, `x ↦ g • x`. -/
def smulMap (g : G) : C(X, X) := ⟨(g • ·), continuous_const_smul g⟩

/-- **`j ∘ l_g` is homotopic to `j`** for the fibre inclusion `j : X → X_G`: `j(g x)` is the
class of `(e₀, g x) ~ (g⁻¹ e₀, x)`, and a path from `g⁻¹ e₀` to `e₀` in the contractible space
`EG` gives the homotopy. -/
theorem borelFiberIncl_comp_smul_homotopic (g : G) :
    ((borelFiberIncl G X).comp (smulMap g)).Homotopic (borelFiberIncl G X) := by
  have hpc : PathConnectedSpace (universalGSpace G) := inferInstance
  let γ : Path (g⁻¹ • universalGSpaceBasepoint G) (universalGSpaceBasepoint G) :=
    (PathConnectedSpace.joined _ _).somePath
  refine ⟨{ toFun := fun tx => borelMk G (γ tx.1) tx.2
            continuous_toFun := continuous_quotient_mk'.comp
              ((γ.continuous.comp continuous_fst).prodMk continuous_snd)
            map_zero_left := fun x => ?_
            map_one_left := fun x => ?_ }⟩
  · simp only [Path.source, ContinuousMap.comp_apply, borelFiberIncl_apply]
    change borelMk G (g⁻¹ • universalGSpaceBasepoint G) x =
      borelMk G (universalGSpaceBasepoint G) (g • x)
    rw [borelMk_smul_left, inv_inv]
  · simp only [Path.target, borelFiberIncl_apply]

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] (R : C) (k : Type*)
  [Ring k] [Linear k C] (M : C)

/-- **The image of `j*` consists of `G`-invariant classes**: `l_g^* ∘ j^* = j^*`. -/
theorem smul_singularCohomologyMap_borelFiberIncl (g : G) (n : ℕ) :
    TopCat.singularCohomologyMap (R := R) (k := k) (M := M)
        (TopCat.ofHom (borelFiberIncl G X)) n ≫
      TopCat.singularCohomologyMap (TopCat.ofHom (smulMap g)) n =
      TopCat.singularCohomologyMap (TopCat.ofHom (borelFiberIncl G X)) n := by
  rw [← TopCat.singularCohomologyMap_comp, ← TopCat.ofHom_comp]
  exact TopCat.Homotopy.congr_singularCohomologyMap
    (f := TopCat.ofHom ((borelFiberIncl G X).comp (smulMap g)))
    (g := TopCat.ofHom (borelFiberIncl G X)) (borelFiberIncl_comp_smul_homotopic g).some R k M n

/-- **If `j*` is surjective, `G` acts trivially on `H*(X)`**: `l_g^* = id` on `Hⁿ(X)`. -/
theorem singularCohomologyMap_smulMap_eq_id_of_surjective (n : ℕ)
    (hj : Function.Surjective (TopCat.singularCohomologyMap (R := R) (k := k) (M := M)
      (TopCat.ofHom (borelFiberIncl G X)) n)) (g : G) :
    TopCat.singularCohomologyMap (R := R) (k := k) (M := M) (TopCat.ofHom (smulMap (X := X) g)) n =
      𝟙 _ := by
  ext y
  obtain ⟨x, rfl⟩ := hj y
  exact ConcreteCategory.congr_hom (smul_singularCohomologyMap_borelFiberIncl R k M g n) x

end Fibre

section Extension

variable {k : Type*} [Ring k] {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W]
  [Module k W] [Module.Projective k W]

/-- **A surjection onto a projective module splits**: a surjective linear map `j : V → W` onto a
projective module has a right inverse `t` with `j ∘ t = id` (a cohomology extension of the
fibre when `j` is `j*`). -/
theorem exists_rightInverse_of_surjective_projective (j : V →ₗ[k] W)
    (hj : Function.Surjective j) : ∃ t : W →ₗ[k] V, j ∘ₗ t = LinearMap.id :=
  Module.projective_lifting_property j LinearMap.id hj

end Extension

end TopComb
