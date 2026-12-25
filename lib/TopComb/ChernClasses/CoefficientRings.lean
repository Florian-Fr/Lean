module

public import TopComb.Cohomology.AnnihilatorLocalization.Square
public import TopComb.ClassifyingSpaces.Circle.CohomologyRing

/-!
# Change of the coefficient ring in singular cohomology

A ring homomorphism `f : K → L` induces an additive map `Hⁿ(X; K) → Hⁿ(X; L)`: a class represented
by a function `φ` on the singular `n`-simplices is mapped to the class represented by `f ∘ φ`.

* `TopComb.changeRing`: the map, with `TopComb.represents_changeRing`;
* `TopComb.changeRing_smul`, `TopComb.changeRing_changeRing`, `TopComb.changeRing_cohomologyMap`,
  `TopComb.changeRing_cohomologyCup`, `TopComb.changeRing_cohomologyOne`: it is semilinear,
  functorial in the ring, natural in the space, and compatible with products and units.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory TauCeti

namespace TopComb

namespace SimplexCochains

variable {X : TopCat.{0}} {n : ℕ}

section Classes

variable {k : Type} [CommRing k] {M : ModuleCat.{0} k}

local notation "𝕜" => ModuleCat.of k k

theorem Represents.add {φ ψ : Sing X n → M} {x y : X.singularCohomology 𝕜 k M n}
    (h : Represents φ x) (h' : Represents ψ y) : Represents (φ + ψ) (x + y) := by
  obtain ⟨z, rfl, rfl⟩ := h
  obtain ⟨w, rfl, rfl⟩ := h'
  exact ⟨z + w, map_add _ _ _, (congrArg (cochainValuesEquiv k M (TopCat.toSSet.obj X) n)
    (map_add ((X.singularCochainComplex 𝕜 k M).iCycles n).hom z w)).trans
      (map_add (cochainValuesEquiv k M (TopCat.toSSet.obj X) n) _ _)⟩

theorem Represents.smul (a : k) {φ : Sing X n → M} {x : X.singularCohomology 𝕜 k M n}
    (h : Represents φ x) : Represents (a • φ) (a • x) := by
  obtain ⟨z, rfl, rfl⟩ := h
  refine ⟨a • z, map_smul _ _ _, (congrArg (cochainValuesEquiv k M (TopCat.toSSet.obj X) n)
    (map_smul ((X.singularCochainComplex 𝕜 k M).iCycles n).hom a z)).trans (funext fun σ ↦ ?_)⟩
  rw [Pi.smul_apply]
  exact (cochainValuesEquiv_apply k M _ n _ σ).trans
    (congrArg (a • ·) (cochainValuesEquiv_apply k M _ n _ σ).symm)

theorem IsCoboundary.isCocycle {A : Type} [AddCommGroup A] {φ : Sing X n → A}
    (h : IsCoboundary φ) : IsCocycle φ := by
  cases n with
  | zero =>
    rw [show φ = 0 from h]
    intro σ
    simp [coboundary]
  | succ n =>
    obtain ⟨θ, rfl⟩ := h
    exact congrFun (coboundary_coboundary θ)

/-- Cocycles that differ by a coboundary represent the same class. -/
theorem Represents.of_isCoboundary {φ ψ : Sing X n → M} {x : X.singularCohomology 𝕜 k M n}
    (h : Represents φ x) (hc : IsCoboundary (ψ - φ)) : Represents ψ x := by
  obtain ⟨y, hy⟩ := hc.isCocycle.exists_represents
  have h' := h.add hy
  rwa [hy.eq_zero_iff.2 hc, add_zero, add_sub_cancel] at h'

/-- A cocycle represents only one class. -/
theorem Represents.unique {φ : Sing X n → M} {x y : X.singularCohomology 𝕜 k M n}
    (h : Represents φ x) (h' : Represents φ y) : x = y := by
  have h₁ := h.add (h'.smul (-1))
  rw [neg_one_smul, neg_one_smul, add_neg_cancel] at h₁
  exact add_neg_eq_zero.1 (h₁.eq_zero_iff.2 isCoboundary_zero)

/-- Two representatives of a class differ by a coboundary. -/
theorem Represents.isCoboundary_sub {φ ψ : Sing X n → M} {x : X.singularCohomology 𝕜 k M n}
    (h : Represents φ x) (h' : Represents ψ x) : IsCoboundary (ψ - φ) := by
  have h₁ := h'.add (h.smul (-1))
  rw [neg_one_smul, neg_one_smul, add_neg_cancel, ← sub_eq_add_neg] at h₁
  exact h₁.eq_zero_iff.1 rfl

end Classes

theorem IsCocycle.map {A B : Type} [AddCommGroup A] [AddCommGroup B] (g : A →+ B)
    {φ : Sing X n → A} (h : IsCocycle φ) : IsCocycle fun σ ↦ g (φ σ) := fun σ ↦ by
  rw [coboundary_map, h σ, map_zero]

end SimplexCochains

open SimplexCochains

variable {K L L' : Type} [CommRing K] [CommRing L] [CommRing L'] (f : K →+* L)
  {X Y : TopCat.{0}} {n : ℕ}

theorem exists_represents_changeRing (x : CohomologyGroup K X n) :
    ∃ y : CohomologyGroup L X n, ∀ φ : Sing X n → K, Represents (M := ModuleCat.of K K) φ x →
      Represents (M := ModuleCat.of L L) (fun σ ↦ f (φ σ)) y := by
  obtain ⟨φ₀, h₀⟩ := exists_represents x
  obtain ⟨y, hy⟩ := (h₀.isCocycle.map (A := K) (B := L) f.toAddMonoidHom).exists_represents
    (M := ModuleCat.of L L)
  refine ⟨y, fun φ h ↦ hy.of_isCoboundary ?_⟩
  have h₁ := (h₀.isCoboundary_sub h).map (A := K) (B := L) f.toAddMonoidHom
  refine (congrArg IsCoboundary (funext fun σ ↦ ?_)).mp h₁
  exact map_sub f _ _

/-- **Change of the coefficient ring**: the map `Hⁿ(X; K) → Hⁿ(X; L)` of a ring homomorphism
`f : K → L`, given on cocycles by `φ ↦ f ∘ φ`. -/
def changeRing (n : ℕ) : CohomologyGroup K X n →+ CohomologyGroup L X n :=
  AddMonoidHom.mk' (fun x ↦ (exists_represents_changeRing f x).choose) fun x y ↦ by
    obtain ⟨φ, hφ⟩ := exists_represents x
    obtain ⟨ψ, hψ⟩ := exists_represents y
    refine ((exists_represents_changeRing f (x + y)).choose_spec _ (hφ.add hψ)).unique ?_
    refine (congrArg (Represents (M := ModuleCat.of L L) · _) (funext fun σ ↦ ?_)).mpr
      (((exists_represents_changeRing f x).choose_spec _ hφ).add
        ((exists_represents_changeRing f y).choose_spec _ hψ))
    exact map_add f _ _

/-- The class `changeRing f n x` is represented by `f ∘ φ` if `φ` represents `x`. -/
theorem represents_changeRing {x : CohomologyGroup K X n} {φ : Sing X n → K}
    (h : Represents (M := ModuleCat.of K K) φ x) :
    Represents (M := ModuleCat.of L L) (fun σ ↦ f (φ σ)) (changeRing f n x) :=
  (exists_represents_changeRing f x).choose_spec φ h

/-- The change of rings is semilinear. -/
theorem changeRing_smul (a : K) (x : CohomologyGroup K X n) :
    changeRing f n (a • x) = f a • changeRing f n x := by
  obtain ⟨φ, hφ⟩ := exists_represents x
  refine (represents_changeRing f (hφ.smul a)).unique ?_
  refine (congrArg (Represents (M := ModuleCat.of L L) · _) (funext fun σ ↦ ?_)).mpr
    ((represents_changeRing f hφ).smul (f a))
  exact map_mul f _ _

/-- The change of rings is functorial. -/
theorem changeRing_changeRing (g : L →+* L') (x : CohomologyGroup K X n) :
    changeRing g n (changeRing f n x) = changeRing (g.comp f) n x := by
  obtain ⟨φ, hφ⟩ := exists_represents x
  exact (represents_changeRing g (represents_changeRing f hφ)).unique
    (represents_changeRing (g.comp f) hφ)

/-- The change of rings is natural in the space. -/
theorem changeRing_cohomologyMap (p : X ⟶ Y) (x : CohomologyGroup K Y n) :
    changeRing f n (cohomologyMap p n x) = cohomologyMap p n (changeRing f n x) := by
  obtain ⟨φ, hφ⟩ := exists_represents x
  exact (represents_changeRing f (hφ.push p)).unique ((represents_changeRing f hφ).push p)

/-- The change of rings is compatible with cup products. -/
theorem changeRing_cohomologyCup {p q : ℕ} (h : p + q = n) (x : CohomologyGroup K X p)
    (y : CohomologyGroup K X q) : changeRing f n (cohomologyCup h x y) =
      cohomologyCup h (changeRing f p x) (changeRing f q y) := by
  obtain ⟨φ, hφ⟩ := exists_represents x
  obtain ⟨ψ, hψ⟩ := exists_represents y
  refine (represents_changeRing f (hφ.cup hψ h)).unique ?_
  refine (congrArg (Represents (M := ModuleCat.of L L) · _) (funext fun σ ↦ ?_)).mpr
    ((represents_changeRing f hφ).cup (represents_changeRing f hψ) h)
  exact map_mul f _ _

/-- The unit class is represented by the constant function with value one. -/
theorem represents_cohomologyOne :
    Represents (M := ModuleCat.of K K) (fun _ : Sing X 0 ↦ (1 : K)) cohomologyOne := by
  obtain ⟨e, he⟩ := (isCocycle_const (X := X) (1 : K)).exists_represents (M := ModuleCat.of K K)
  obtain ⟨φ, hφ⟩ := exists_represents (cohomologyOne (K := K) (X := X))
  have h₁ : cohomologyCup (zero_add 0) e cohomologyOne = cohomologyOne := by
    refine (he.cup hφ (zero_add 0)).unique ?_
    refine (congrArg (Represents (M := ModuleCat.of K K) · _) (funext fun σ ↦ ?_)).mpr hφ
    exact (one_smul K _).trans (congrArg φ (face_self _ σ))
  rw [cohomologyCup_one_right] at h₁
  rwa [h₁] at he

/-- The change of rings preserves the unit class. -/
theorem changeRing_cohomologyOne :
    changeRing f 0 (cohomologyOne (X := X)) = cohomologyOne := by
  refine (represents_changeRing f represents_cohomologyOne).unique ?_
  refine (congrArg (Represents (M := ModuleCat.of L L) · _) (funext fun σ ↦ ?_)).mpr
    represents_cohomologyOne
  exact map_one f

end TopComb
