module

public import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Relative.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Excision

/-!
# Relative chains and simplices outside of the subcomplex

The relative chains of a pair `P` of simplicial sets are determined by the classes
`TopComb.simplexGen` of the simplices of `P.right`, and a homomorphism on the relative chains can be
prescribed on these classes, with the value zero on the simplices of `P.left`
(`TopComb.relativeDesc`). As an application, two maps `P ⟶ Q ⟶ S` of pairs give a split short exact
sequence of relative chains in every degree, if the simplices of `Q` outside of its subcomplex are
the disjoint union of those of `P` and those of `S` (`TopComb.chainComplexMapSplitting`).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Opposite Simplicial

universe w

namespace TopComb

variable {C : Type*} [Category* C] [HasCoproducts.{w} C] [Preadditive C] (R : C)
  {P Q S : SSetPair.{w}} {n : ℕ}

/-- The class of a simplex in the relative chains. -/
def simplexGen (P : SSetPair.{w}) (x : P.right _⦋n⦌) : R ⟶ (P.chainComplex R).X n :=
  P.right.ιChainComplex x ≫ (P.chainComplexπ R).f n

theorem simplexGen_eq_zero {x : P.right _⦋n⦌} (hx : x ∈ Set.range (P.hom.app (op ⦋n⦌))) :
    simplexGen R P x = 0 := by
  obtain ⟨a, rfl⟩ := hx
  have h := congrArg (fun g ↦ P.left.ιChainComplex a ≫ g) (P.chainComplex_condition_f R n)
  rw [simplexGen]
  exact (SSet.ι_chainComplexMap_f_assoc (f := P.hom) (R := R) (x := a)
    (h := (P.chainComplexπ R).f n)).symm.trans (h.trans comp_zero)

@[reassoc]
theorem simplexGen_map (f : P ⟶ Q) (x : P.right _⦋n⦌) :
    simplexGen R P x ≫ (SSetPair.chainComplexMap f R).f n =
      simplexGen R Q (f.right.app (op ⦋n⦌) x) := by
  have h := congrArg (fun g ↦ P.right.ιChainComplex x ≫ HomologicalComplex.Hom.f g n)
    (SSetPair.chainComplexπ_naturality R f)
  rw [simplexGen, Category.assoc, simplexGen]
  refine h.symm.trans ?_
  exact (congrArg (P.right.ιChainComplex x ≫ ·) (HomologicalComplex.comp_f _ _ n)).trans
    (SSet.ι_chainComplexMap_f_assoc (f := f.right) (R := R) (x := x)
      (h := (Q.chainComplexπ R).f n))

variable {R}

theorem relativeChain_hom_ext {W : C} {g g' : (P.chainComplex R).X n ⟶ W}
    (h : ∀ x, simplexGen R P x ≫ g = simplexGen R P x ≫ g') : g = g' := by
  rw [← cancel_epi ((P.chainComplexπ R).f n)]
  refine SSet.chainComplex_hom_ext fun x ↦ ?_
  simpa only [simplexGen, Category.assoc] using h x

/-- **A homomorphism on the relative chains with prescribed values** on the simplices, which are
zero on the simplices of the subcomplex. -/
def relativeDesc {W : C} (φ : P.right _⦋n⦌ → (R ⟶ W))
    (hφ : ∀ a, φ (P.hom.app (op ⦋n⦌) a) = 0) : (P.chainComplex R).X n ⟶ W :=
  (P.isColimitCokernelCoforkChainComplexX R n).desc (CokernelCofork.ofπ
    ((P.right.isColimitChainComplexXCofan R n).desc (Cofan.mk _ φ)) (by
      refine SSet.chainComplex_hom_ext fun a ↦ ?_
      refine (SSet.ι_chainComplexMap_f_assoc (f := P.hom) (R := R) (x := a)
        (h := (P.right.isColimitChainComplexXCofan R n).desc (Cofan.mk _ φ))).trans ?_
      exact ((P.right.isColimitChainComplexXCofan R n).fac (Cofan.mk _ φ) ⟨_⟩).trans
        ((hφ a).trans comp_zero.symm)))

@[reassoc (attr := simp)]
theorem simplexGen_relativeDesc {W : C} (φ : P.right _⦋n⦌ → (R ⟶ W))
    (hφ : ∀ a, φ (P.hom.app (op ⦋n⦌) a) = 0) (x : P.right _⦋n⦌) :
    simplexGen R P x ≫ relativeDesc φ hφ = φ x := by
  rw [simplexGen, Category.assoc]
  refine (congrArg (_ ≫ ·) ((P.isColimitCokernelCoforkChainComplexX R n).fac
    (CokernelCofork.ofπ _ _) WalkingParallelPair.one)).trans ?_
  exact (P.right.isColimitChainComplexXCofan R n).fac (Cofan.mk _ φ) ⟨x⟩

/-! ### Split sequences -/

section Splitting

variable (f : P ⟶ Q) (g : Q ⟶ S)

theorem chainComplexMap_comp_eq_zero
    (h : ∀ (n : ℕ) (x : P.right _⦋n⦌),
      g.right.app _ (f.right.app _ x) ∈ Set.range (S.hom.app (op ⦋n⦌))) :
    SSetPair.chainComplexMap f R ≫ SSetPair.chainComplexMap g R = 0 := by
  refine HomologicalComplex.hom_ext _ _ fun n ↦ relativeChain_hom_ext fun x ↦ ?_
  rw [HomologicalComplex.comp_f, simplexGen_map_assoc, simplexGen_map, HomologicalComplex.zero_f,
    comp_zero, simplexGen_eq_zero R (h n x)]

open Classical in
/-- **The split sequence of relative chains.** Let `f : P ⟶ Q` and `g : Q ⟶ S` be maps of pairs of
simplicial sets, such that `f` is injective and `g` is bijective on the `n`-simplices of the ambient
simplicial sets. Assume that a simplex of `P` belongs to the subcomplex if its image in `Q` does,
that the images of the simplices of `P` in `S` belong to the subcomplex, and that a simplex of `Q`,
whose image in `S` belongs to the subcomplex, belongs to the subcomplex of `Q` or comes from `P`.
Then the sequence of the relative `n`-chains splits. -/
def chainComplexMapSplitting (n : ℕ)
    (w : (SSetPair.chainComplexMap f R).f n ≫ (SSetPair.chainComplexMap g R).f n = 0)
    (hf : Function.Injective (f.right.app (op ⦋n⦌)))
    (hg : Function.Bijective (g.right.app (op ⦋n⦌)))
    (h₁ : ∀ x, f.right.app _ x ∈ Set.range (Q.hom.app (op ⦋n⦌)) →
      x ∈ Set.range (P.hom.app (op ⦋n⦌)))
    (h₂ : ∀ x, g.right.app _ (f.right.app _ x) ∈ Set.range (S.hom.app (op ⦋n⦌)))
    (h₃ : ∀ y, g.right.app _ y ∈ Set.range (S.hom.app (op ⦋n⦌)) →
      y ∈ Set.range (Q.hom.app (op ⦋n⦌)) ∨ y ∈ Set.range (f.right.app (op ⦋n⦌))) :
    (ShortComplex.mk _ _ w).Splitting :=
  let e := Equiv.ofBijective _ hg
  let r : Q.right _⦋n⦌ → (R ⟶ (P.chainComplex R).X n) := fun y ↦
    if h : ∃ x, f.right.app (op ⦋n⦌) x = y then simplexGen R P h.choose else 0
  have hr : ∀ a, r (Q.hom.app (op ⦋n⦌) a) = 0 := fun a ↦ by
    dsimp only [r]
    split_ifs with h
    · exact simplexGen_eq_zero R (h₁ _ ⟨a, h.choose_spec.symm⟩)
    · rfl
  let s : S.right _⦋n⦌ → (R ⟶ (Q.chainComplex R).X n) := fun z ↦
    if ∃ x, f.right.app (op ⦋n⦌) x = e.symm z then 0 else simplexGen R Q (e.symm z)
  have hs : ∀ a, s (S.hom.app (op ⦋n⦌) a) = 0 := fun a ↦ by
    dsimp only [s]
    split_ifs with h
    · rfl
    · refine simplexGen_eq_zero R ((h₃ (e.symm (S.hom.app _ a)) ?_).resolve_right h)
      exact ⟨a, (e.apply_symm_apply _).symm⟩
  { r := relativeDesc r hr
    s := relativeDesc s hs
    f_r := relativeChain_hom_ext fun x ↦ by
      refine (simplexGen_map_assoc R f x _).trans ((simplexGen_relativeDesc r hr _).trans ?_)
      have h : ∃ x', f.right.app (op ⦋n⦌) x' = f.right.app (op ⦋n⦌) x := ⟨x, rfl⟩
      refine (dite_eq_left h).trans ?_
      rw [hf h.choose_spec]
      exact (Category.comp_id _).symm
    s_g := relativeChain_hom_ext fun z ↦ by
      refine (simplexGen_relativeDesc_assoc s hs z _).trans ?_
      dsimp only [s]
      split_ifs with h
      · obtain ⟨x, hx⟩ := h
        refine zero_comp.trans (Eq.trans ?_ (Category.comp_id _).symm)
        refine (simplexGen_eq_zero R ?_).symm
        have h₄ := h₂ x
        rw [hx] at h₄
        exact (e.apply_symm_apply z) ▸ h₄
      · refine (simplexGen_map R g _).trans (Eq.trans ?_ (Category.comp_id _).symm)
        exact congrArg _ (e.apply_symm_apply z)
    id := relativeChain_hom_ext fun y ↦ by
      have hy : e.symm (g.right.app (op ⦋n⦌) y) = y := e.symm_apply_apply y
      have h₅ : simplexGen R Q y ≫ relativeDesc r hr ≫ (SSetPair.chainComplexMap f R).f n =
          r y ≫ (SSetPair.chainComplexMap f R).f n := simplexGen_relativeDesc_assoc r hr y _
      have h₆ : simplexGen R Q y ≫ (SSetPair.chainComplexMap g R).f n ≫ relativeDesc s hs =
          s (g.right.app (op ⦋n⦌) y) :=
        (simplexGen_map_assoc R g y _).trans (simplexGen_relativeDesc s hs _)
      refine (Preadditive.comp_add _ _ _ _ _ _).trans ?_
      refine (congrArg₂ (· + ·) h₅ h₆).trans (Eq.trans ?_ (Category.comp_id _).symm)
      dsimp only [r, s]
      rw [hy]
      split_ifs with h
      · rw [add_zero, simplexGen_map, h.choose_spec]
      · rw [zero_comp, zero_add] }

end Splitting

end TopComb
