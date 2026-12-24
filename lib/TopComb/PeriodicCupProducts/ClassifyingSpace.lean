module

public import TopComb.PeriodicCupProducts.PeriodShift
public import TopComb.IntegralCohomologySpheres.CochainClasses
public import TopComb.Cohomology.PeriodicExtensions.EulerExtension
public import TopComb.Cohomology.Generated
public import TauCeti.AlgebraicTopology.Cohomology.GradedCommutativity

/-!
# Periodicity by the cup product of the classifying space

Let a finite group `G` act freely on a finite-dimensional complex which is an integral homology
`n`-sphere with preserved orientation, or let more generally `K` be an oriented spherical complex
of projective representations. The class `u ∈ Hⁿ⁺¹(BG; ℤ)` of `K` is a periodicity generator for
the cup product of singular cohomology: `x ↦ x ∪ u` and `x ↦ u ∪ x` are isomorphisms
`Hⁱ(BG; ℤ) → Hⁱ⁺ⁿ⁺¹(BG; ℤ)` for `i > 0`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory HomologicalComplex TauCeti TopComb.SpherePeriod
  TopComb.PeriodicExtensions TopComb.CochainClasses

namespace TopComb.PeriodicCup

attribute [local instance 2000] ModuleCat.instLinear

local notation "A" => ModuleCat.of ℤ ℤ

/-- The pairing of integral coefficients is the multiplication. -/
theorem multiplication_eq : Postnikov.multiplication ℤ = (λ_ A).hom := by
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro a b
  rfl

section Classes

variable {X : TopCat.{0}} {p q n : ℕ}

theorem d_cochainCup (h : p + q = n) (f : ((singularChains ℤ).obj X).X p ⟶ A)
    (g : ((singularChains ℤ).obj X).X q ⟶ A)
    (hf : ((singularChains ℤ).obj X).d (p + 1) p ≫ f = 0)
    (hg : ((singularChains ℤ).obj X).d (q + 1) q ≫ g = 0) :
    ((singularChains ℤ).obj X).d (n + 1) n ≫ cochainCup X A h f g = 0 := by
  let a := (X.singularCochainComplex A ℤ A).cyclesMk f (p + 1) (by simp) hf
  let b := (X.singularCochainComplex A ℤ A).cyclesMk g (q + 1) (by simp) hg
  have h₁ := TauCeti.ChainComplex.iCycles_cupCycles (k := ℤ) (diagonal X) (λ_ A).hom p q n h a b
  have h₂ := TauCeti.ChainComplex.d_comp_linearYonedaObj_iCycles n (n + 1)
    (TauCeti.ChainComplex.cupCycles ℤ (diagonal X) (λ_ A).hom p q n h a b)
  rw [h₁] at h₂
  rw [show f = (X.singularCochainComplex A ℤ A).iCycles p a from (iCycles_cyclesMk f hf).symm,
    show g = (X.singularCochainComplex A ℤ A).iCycles q b from (iCycles_cyclesMk g hg).symm]
  exact h₂

/-- The cup product of classes is the class of the product of cocycles. -/
theorem cup_cls (h : p + q = n) (f : ((singularChains ℤ).obj X).X p ⟶ A)
    (g : ((singularChains ℤ).obj X).X q ⟶ A)
    (hf : ((singularChains ℤ).obj X).d (p + 1) p ≫ f = 0)
    (hg : ((singularChains ℤ).obj X).d (q + 1) q ≫ g = 0) :
    Postnikov.cup (X := X) (Postnikov.multiplication ℤ) h (cls f hf) (cls g hg) =
      cls (cochainCup X A h f g) (d_cochainCup h f g hf hg) := by
  rw [multiplication_eq]
  refine (X.singularCup_homologyπ ℤ (λ_ A).inv (λ_ A).hom p q n h _ _).trans ?_
  refine congrArg _ (cyclesMk_unique _ _ _ ?_).symm
  refine (TauCeti.ChainComplex.iCycles_cupCycles (k := ℤ) (diagonal X) (λ_ A).hom p q n h _ _).trans
    ?_
  exact congrArg₂ (cochainCup X A h) (iCycles_cyclesMk f hf) (iCycles_cyclesMk g hg)

end Classes

variable (G : Type) [Group G] [Fintype G]

local notation "Z" => Rep.trivial ℤ G ℤ

/-- The map from the cohomology of `BG` to the Tate cohomology of `G`. -/
def toTate (i : ℕ) : Coh (TopCat.of (classifyingSpace G)) i → tateCohomology Z (i : ℤ) :=
  fun x ↦ Rep.fromGroupCohomology Z i
    ((classifyingSpaceSingularCohomologyIsoGroupCohomology ℤ G ℤ i).hom x)

variable {G}

theorem bijective_toTate {i : ℕ} (hi : i ≠ 0) : Function.Bijective (toTate G i) := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
  have h₁ : Function.Bijective (Rep.fromGroupCohomology Z (i + 1)) := by
    rw [Rep.fromGroupCohomology_succ]
    exact ConcreteCategory.bijective_of_isIso
      ((TateCohomology.isoGroupCohomology (R := ℤ) (G := G) (i + 1)).inv.app Z)
  exact h₁.comp (ConcreteCategory.bijective_of_isIso
    (classifyingSpaceSingularCohomologyIsoGroupCohomology ℤ G ℤ (i + 1)).hom)

theorem toTate_toBase {i : ℕ} (x : tateCohomology Z ((i + 1 : ℕ) : ℤ)) :
    toTate G (i + 1) (toBase G (i + 1) x) = x := by
  let e := classifyingSpaceSingularCohomologyIsoGroupCohomology ℤ G ℤ (i + 1)
  let c := (TateCohomology.isoGroupCohomology (R := ℤ) (G := G) (i + 1)).app Z
  have h₁ : toTate G (i + 1) (toBase G (i + 1) x) = c.inv (e.hom (e.inv (c.hom x))) := by
    change Rep.fromGroupCohomology Z (i + 1) _ = _
    rw [Rep.fromGroupCohomology_succ]
    rfl
  rw [h₁, Iso.inv_hom_id_apply, Iso.hom_inv_id_apply]

omit [Fintype G] in
/-- A cochain on `BG` is a cocycle if and only if its pullback to `EG` is one. -/
theorem d_eq_zero {n : ℕ}
    (f : ((singularChains ℤ).obj (TopCat.of (classifyingSpace G))).X n ⟶ A)
    (φ : (chainResolution G).complex.X n ⟶ Z)
    (h : ∀ s, f (((singularChains ℤ).map (proj G)).f n s) = φ.hom s) :
    ((singularChains ℤ).obj (TopCat.of (classifyingSpace G))).d (n + 1) n ≫ f = 0 ↔
      (chainResolution G).complex.d (n + 1) n ≫ φ = 0 := by
  have h₁ (s : ((singularChains ℤ).obj (TopCat.of (universalGSpace G))).X (n + 1)) :
      (((singularChains ℤ).obj (TopCat.of (classifyingSpace G))).d (n + 1) n ≫ f)
        (((singularChains ℤ).map (proj G)).f (n + 1) s) =
      ((chainResolution G).complex.d (n + 1) n ≫ φ).hom s := by
    have h₂ := ConcreteCategory.congr_hom (((singularChains ℤ).map (proj G)).comm (n + 1) n) s
    have h₃ : ((chainResolution G).complex.d (n + 1) n ≫ φ).hom s =
        φ.hom (((singularChains ℤ).obj (TopCat.of (universalGSpace G))).d (n + 1) n s) :=
      congrFun (congrArg DFunLike.coe
        (congrArg ModuleCat.Hom.hom (under_d (E := TopCat.of (universalGSpace G)) φ))) s
    exact (congrArg f h₂).trans ((h _).trans h₃.symm)
  constructor
  · intro hf
    refine Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun s ↦ ?_))
    exact (h₁ s).symm.trans (congrArg (fun t : ((singularChains ℤ).obj
      (TopCat.of (classifyingSpace G))).X (n + 1) ⟶ A ↦
        t (((singularChains ℤ).map (proj G)).f (n + 1) s)) hf)
  · intro hφ
    refine cochain_ext (E := TopCat.of (universalGSpace G)) (p := proj G)
      (isQuotientCoveringMap_classifyingSpaceProj G) fun s ↦ ?_
    exact (h₁ s).trans (congrArg (fun t : (chainResolution G).complex.X (n + 1) ⟶ Z ↦ t.hom s) hφ)

/-- The class of a cocycle on `BG` in Tate cohomology. -/
theorem toTate_cls {n : ℕ}
    (f : ((singularChains ℤ).obj (TopCat.of (classifyingSpace G))).X n ⟶ A)
    (hf : ((singularChains ℤ).obj (TopCat.of (classifyingSpace G))).d (n + 1) n ≫ f = 0)
    (φ : (chainResolution G).complex.X n ⟶ Z)
    (h : ∀ s, f (((singularChains ℤ).map (proj G)).f n s) = φ.hom s) :
    toTate G n (cls f hf) = tateClass (chainResolution G) φ ((d_eq_zero f φ h).1 hf) :=
  congrArg (Rep.fromGroupCohomology Z n) (classifying_cls G f hf φ _ fun s ↦ (h s).symm)

variable {n : ℕ} {K : ChainComplex (Rep ℤ G) ℕ} (h : Oriented K n)

/-- **Periodicity by the cup product of singular cohomology.** The class of an oriented spherical
complex of projective representations of `G` gives isomorphisms `x ↦ x ∪ u` in positive degrees. -/
theorem bijective_cup_right {i : ℕ} (hi : i ≠ 0) :
    Function.Bijective fun x : Postnikov.H (classifyingSpace G) Postnikov.integers i ↦
      Postnikov.cup (Postnikov.multiplication ℤ) rfl x (toBase G (n + 1) h.euler) := by
  obtain ⟨φ⟩ := PartialMap.nonempty (chainResolution G) h
  obtain ⟨F, hF, hs⟩ := shifts_topCocycle (E := TopCat.of (universalGSpace G)) φ i
  have hG := isQuotientCoveringMap_classifyingSpaceProj G
  obtain ⟨g, hg⟩ := exists_descend (E := TopCat.of (universalGSpace G)) (p := proj G) hG
    φ.topCocycle
  have hg₀ := (d_eq_zero g _ hg).2 φ.d_topCocycle
  have hu : toBase G (n + 1) h.euler = cls g hg₀ := by
    refine (bijective_toTate (G := G) (Nat.succ_ne_zero n)).1 ?_
    exact (toTate_toBase _).trans (φ.euler_eq.trans (toTate_cls g hg₀ _ hg).symm)
  have H (x : Postnikov.H (classifyingSpace G) Postnikov.integers i) :
      toTate G (i + (n + 1)) (Postnikov.cup (Postnikov.multiplication ℤ) rfl x
        (toBase G (n + 1) h.euler)) = F (toTate G i x) := by
    obtain ⟨f, hf, rfl⟩ := cls_surjective x
    obtain ⟨ψ, hψ⟩ := exists_pullback (E := TopCat.of (universalGSpace G)) (p := proj G) hG f
    have h₁ := toTate_cls f hf ψ fun s ↦ (hψ s).symm
    have h₂ := cup_cls (X := TopCat.of (classifyingSpace G)) (n := i + (n + 1)) rfl f g hf hg₀
    refine (congrArg (toTate G (i + (n + 1))) ((congrArg (Postnikov.cup (Postnikov.multiplication ℤ)
      rfl (cls f hf)) hu).trans h₂)).trans ?_
    refine (toTate_cls _ _ (cup (E := TopCat.of (universalGSpace G)) rfl ψ φ.topCocycle) ?_).trans
      ((congrArg F h₁).trans (hs ψ _)).symm
    intro s
    have h₃ := cochainCup_naturality (proj G) A (n := i + (n + 1)) rfl f g
    have h₄ : ((singularChains ℤ).map (proj G)).f i ≫ f = under ψ :=
      ConcreteCategory.hom_ext _ _ fun s ↦ (hψ s).symm
    have h₅ : ((singularChains ℤ).map (proj G)).f (n + 1) ≫ g = under φ.topCocycle :=
      ConcreteCategory.hom_ext _ _ hg
    rw [h₄, h₅] at h₃
    exact (ConcreteCategory.congr_hom h₃ s).symm
  exact ((bijective_toTate (G := G) (Nat.succ_ne_zero (i + n))).of_comp_iff' _).1
    ((congrArg Function.Bijective (funext H)).mpr (hF.comp (bijective_toTate (G := G) hi)))

/-- **Periodicity by the cup product of singular cohomology**, with the class on the left. -/
theorem bijective_cup_left {i : ℕ} (hi : i ≠ 0) :
    Function.Bijective fun x : Postnikov.H (classifyingSpace G) Postnikov.integers i ↦
      Postnikov.cup (Postnikov.multiplication ℤ) (add_comm (n + 1) i) (toBase G (n + 1) h.euler)
        x := by
  have h₂ : (λ_ (𝟙_ (ModuleCat.{0} ℤ))).inv ≫ (β_ _ _).hom = (λ_ _).inv := by
    rw [braiding_tensorUnit_left, Iso.inv_hom_id_assoc, unitors_inv_equal]
  have h₃ : (β_ (𝟙_ (ModuleCat.{0} ℤ)) (𝟙_ _)).hom ≫ (λ_ _).hom = (λ_ _).hom := by
    rw [braiding_leftUnitor, unitors_equal]
  have h₁ (x : Postnikov.H (classifyingSpace G) Postnikov.integers i) :
      Postnikov.cup (Postnikov.multiplication ℤ) (add_comm (n + 1) i) (toBase G (n + 1) h.euler) x =
        ((-1 : ℤ) ^ (i * (n + 1))) • Postnikov.cup (Postnikov.multiplication ℤ) rfl x
          (toBase G (n + 1) h.euler) := by
    rw [multiplication_eq]
    exact TopCat.singularCup_gradedComm (TopCat.of (classifyingSpace G)) ℤ (R := A) (S := A)
      (M := A) (N := A) (P := A) (u := (λ_ A).inv) (u' := (λ_ A).inv) h₂ (μ := (λ_ A).hom)
      (μ' := (λ_ A).hom) h₃ rfl x (toBase G (n + 1) h.euler)
  have h₄ := bijective_cup_right h hi
  rw [funext h₁]
  rcases neg_one_pow_eq_or ℤ (i * (n + 1)) with e | e
  · refine (congrArg Function.Bijective (funext fun x ↦ ?_)).mpr h₄
    rw [e]
    exact one_zsmul _
  · refine (congrArg Function.Bijective (funext fun x ↦ ?_)).mpr
      ((Equiv.neg _).bijective.comp h₄)
    rw [e]
    exact neg_one_zsmul _

end TopComb.PeriodicCup
