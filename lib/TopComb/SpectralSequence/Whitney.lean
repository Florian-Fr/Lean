module

public import TopComb.SpectralSequence.PivotPoset

/-!
# Whitney cohomology of posets

The Whitney cohomology group `W^d(P)` of a poset `P` is the product of the reduced cohomology
groups `H̃^{d-1}(Δ(P_{<a}))` over all `a ∈ P`. If `f` is a strictly monotone function on `P` with
positive values, for example the rank function of a ranked poset, then `W^d(P)` is the product of
the entries `E₁^{p,q}`, `p + q = d`, of the spectral sequence of the pivot filtration of `Δ(P)` by
`f`.

* `TopComb.WhitneyCohomology`: the groups `W^d(P)`.
* `TopComb.wholePivot`: the pivot function of a strictly monotone function on `P`.
* `TopComb.wholePageOneEquiv`: the first page of the pivot filtration.
* `TopComb.whitneyEquiv`: the product of the entries of the first page on a diagonal is `W^d(P)`.

## References

* D. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008, Section 16.4.1.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits HomologicalComplex Module Opposite Simplicial SSet

universe u v w

namespace TopComb

open GluingData AcyclicCat

section Vanishing

variable (R : Type*) [Ring R] (M : Type w) [AddCommGroup M] [Module R M] {X : SSet.{u}}

/-- If two consecutive subcomplexes `X_{p-1}` and `X_p` of a filtration are equal, then the column
`p` of the spectral sequence vanishes. -/
theorem subsingleton_cellPage_of_le (F : ℤ →o X.Subcomplex) {p : ℤ} (h : F p ≤ F (p - 1)) (r : ℤ)
    (hr : 0 ≤ r) (q : ℤ) :
    Subsingleton (((cellFiltration R M F).spectralSequence.page r hr).X (p, q)) := by
  refine CochainFiltration.subsingleton_page _ ?_ r hr q rfl
  refine iInf₂_mono fun n _ ↦ Submodule.comap_mono fun φ hφ ↦ ?_
  refine (mem_cellFiltrationSub R (M := M) φ).2 fun σ hσ ↦ ?_
  rw [add_sub_cancel_right] at hσ
  exact (mem_cellFiltrationSub R (M := M) φ).1 hφ σ (h _ hσ)

end Vanishing

section Whole

variable {P : Type u} [PartialOrder P] (f : P → ℕ) (hf : StrictMono f)

/-- The pivot function on a poset that is given by a strictly monotone function on the poset. -/
abbrev wholePivot : PivotFunction P :=
  posetPivot ⊤ (fun a ↦ f a.1) fun _ _ h ↦ hf h

variable {f} (hpos : ∀ a, 0 < f a)

theorem wholePivot_weight (a : P) : (wholePivot f hf).weight a = f a :=
  posetPivot_weight (J := ⊤) (f := fun a ↦ f a.1) _ ⟨a, trivial⟩

variable (R : Type*) [Ring R] (M : Type w) [AddCommGroup M] [Module R M]

include hpos in
/-- The columns `p ≤ 0` of the pivot filtration of a poset by a strictly monotone function with
positive values vanish. -/
theorem subsingleton_wholePage {p : ℤ} (hp : p ≤ 0) (r : ℤ) (hr : 0 ≤ r) (q : ℤ) :
    Subsingleton (((cellFiltration R M (wholePivot f hf).filtration).spectralSequence.page r hr).X
      (p, q)) := by
  refine subsingleton_cellPage_of_le R M _ (fun n s hs ↦ ?_) r hr q
  induction n using Opposite.rec with | _ n
  induction n using SimplexCategory.rec with | _ n
  have h := ((wholePivot f hf).mem_filtration_iff s).1 hs 0
  rw [wholePivot_weight hf] at h
  have := hpos (s.obj 0)
  lia

/-- **The first page of the pivot filtration of a poset by a function on the whole poset**: the
entry `E₁^{p,q}` is the product of the groups `H̃^{p+q-1}(Δ(P_{<a}); M)` over the elements `a` with
`f a = p`. This holds for all `p, q ∈ ℤ`. -/
def wholePageOneEquiv (p q : ℤ) :
    ((cellFiltration R M (wholePivot f hf).filtration).spectralSequence.page 1).X (p, q) ≃ₗ[R]
      ∀ a : {a : P // (f a : ℤ) = p},
        augCellCohomology R M (nerve (Set.Iio a.1)) (p + q - 1) :=
  if hp : 0 < p then
    posetPageOneEquiv (J := ⊤) (f := fun a ↦ f a.1) _ (fun a ↦ hpos a.1) R M hp q ≪≫ₗ
      { toFun := fun g a ↦ augCellCohomologyEquivOfIso R M
          (have : IsEmpty {b : P // a.1 < b ∧ b ∉ (⊤ : LowerSet P)} := ⟨fun b ↦ b.2.2 trivial⟩
          joinNerveEmptyIso _ _).symm _ (g ⟨⟨a.1, trivial⟩, a.2⟩)
        map_add' := fun _ _ ↦ funext fun _ ↦ map_add _ _ _
        map_smul' := fun _ _ ↦ funext fun _ ↦ map_smul _ _ _
        invFun := fun g a ↦ (augCellCohomologyEquivOfIso R M
          (have : IsEmpty {b : P // a.1.1 < b ∧ b ∉ (⊤ : LowerSet P)} := ⟨fun b ↦ b.2.2 trivial⟩
          joinNerveEmptyIso _ _).symm _).symm (g ⟨a.1.1, a.2⟩)
        left_inv := fun _ ↦ funext fun _ ↦ LinearEquiv.symm_apply_apply _ _
        right_inv := fun _ ↦ funext fun _ ↦ LinearEquiv.apply_symm_apply _ _ }
  else
    have := subsingleton_wholePage hf hpos R M (not_lt.1 hp) 1 zero_le_one q
    have : IsEmpty {a : P // (f a : ℤ) = p} := ⟨fun a ↦ hp (a.2 ▸ Nat.cast_pos.2 (hpos a.1))⟩
    { toFun := fun _ ↦ 0
      map_add' := fun _ _ ↦ (add_zero 0).symm
      map_smul' := fun _ _ ↦ (smul_zero _).symm
      invFun := fun _ ↦ 0
      left_inv := fun _ ↦ Subsingleton.elim _ _
      right_inv := fun _ ↦ Subsingleton.elim _ _ }

variable (P) in
/-- **The Whitney cohomology groups** of a poset `P`: the group `W^d(P; M)`, `d ∈ ℤ`, is the product
of the groups `H̃^{d-1}(Δ(P_{<a}); M)` over all `a ∈ P`. For a finite poset this is the direct
sum. -/
abbrev WhitneyCohomology (d : ℤ) : Type _ :=
  ∀ a : P, augCellCohomology R M (nerve (Set.Iio a)) (d - 1)

/-- **The Whitney cohomology is read off from the first page**: the product of the entries
`E₁^{p,q}`, `p + q = d`, of the pivot filtration by a strictly monotone function with positive
values is the Whitney cohomology `W^d(P)`. -/
def whitneyEquiv (d : ℤ) :
    (∀ p : ℤ, ((cellFiltration R M (wholePivot f hf).filtration).spectralSequence.page 1).X
      (p, d - p)) ≃ₗ[R] WhitneyCohomology P R M d :=
  LinearEquiv.piCongrRight (fun p ↦ wholePageOneEquiv hf hpos R M p (d - p) ≪≫ₗ
    LinearEquiv.piCongrRight fun a ↦
      augCellCohomologyCongr R M (nerve (Set.Iio a.1)) (d' := d - 1) (by lia)) ≪≫ₗ
    { toFun := fun g a ↦ g (f a) ⟨a, rfl⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun g _ a ↦ g a.1
      left_inv := fun g ↦ by
        funext p ⟨a, ha⟩
        subst ha
        rfl
      right_inv := fun _ ↦ rfl }

end Whole

end TopComb
