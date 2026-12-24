module

public import Mathlib.CategoryTheory.Abelian.Refinements
public import TopComb.Homology.ConeOnSubspace

/-!
# The reduced long exact homology sequence of a pair

For a pair of spaces `(X, A)` the sequence
`⋯ → Hₙ₊₁(X, A) → H̃ₙ(A) → H̃ₙ(X) → Hₙ(X, A) → ⋯ → H̃₀(X) → H₀(X, A)` of reduced and relative
singular homology is exact, and the last map is an epimorphism if `A` is nonempty. The maps are
`TopPair.reducedSingularHomologyδ`, the map induced by the inclusion, and
`TopComb.reducedToRelative`.

## Main declarations

* `TopComb.reducedHomology_exact_subspace`: exactness at `H̃ₙ(A)`;
* `TopComb.reducedHomology_exact_space`: exactness at `H̃ₙ(X)`;
* `TopComb.reducedHomology_exact_relative`: exactness at `Hₙ₊₁(X, A)`;
* `TopComb.epi_reducedToRelative_zero`: the end of the sequence.
-/

@[expose] public section

open CategoryTheory Limits AlgebraicTopology TauCeti

noncomputable section

universe w v u

namespace TopComb

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] (R : C)
  (P : TopPair.{w})

/-- The inclusion of the reduced homology commutes with the maps induced by the inclusion of the
subspace. -/
theorem reducedHomologyMap_comp_ι (n : ℕ) :
    (reducedSingularHomologyFunctor R n).map P.map ≫ (reducedSingularHomologyι R n).app P.fst =
      (reducedSingularHomologyι R n).app P.snd ≫ SSet.homologyMap (TopCat.toSSet.map P.map) R n :=
  (reducedSingularHomologyι R n).naturality P.map

/-- The composite `Hₙ₊₁(X, A) → H̃ₙ(A) → H̃ₙ(X)` is zero. -/
theorem reducedHomologyδ_comp_map (n : ℕ) :
    P.reducedSingularHomologyδ R n ≫ (reducedSingularHomologyFunctor R n).map P.map = 0 := by
  refine (cancel_mono ((reducedSingularHomologyι R n).app P.fst)).1 ?_
  refine (Category.assoc _ _ _).trans ((congrArg (P.reducedSingularHomologyδ R n ≫ ·)
    (reducedHomologyMap_comp_ι R P n)).trans ((Category.assoc _ _ _).symm.trans ?_))
  refine (congrArg (· ≫ SSet.homologyMap (TopCat.toSSet.map P.map) R n)
    (P.reducedSingularHomologyδ_comp_ι R n)).trans ?_
  exact (P.singularHomologyδ_comp R (n + 1) n).trans zero_comp.symm

/-- The composite `H̃ₙ(A) → H̃ₙ(X) → Hₙ(X, A)` is zero. -/
theorem reducedHomologyMap_comp_reducedToRelative (n : ℕ) :
    (reducedSingularHomologyFunctor R n).map P.map ≫ reducedToRelative R P n = 0 := by
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ P.singularHomologyπ R n)
    (reducedHomologyMap_comp_ι R P n)).trans ((Category.assoc _ _ _).trans ?_))
  exact (congrArg ((reducedSingularHomologyι R n).app P.snd ≫ ·)
    (P.homologyMap_comp_singularHomologyπ R n)).trans comp_zero

/-- The composite `H̃ₙ₊₁(X) → Hₙ₊₁(X, A) → H̃ₙ(A)` is zero. -/
theorem reducedToRelative_comp_reducedHomologyδ (n : ℕ) :
    reducedToRelative R P (n + 1) ≫ P.reducedSingularHomologyδ R n = 0 := by
  refine (cancel_mono ((reducedSingularHomologyι R n).app P.snd)).1 ?_
  refine (Category.assoc _ _ _).trans ((congrArg (reducedToRelative R P (n + 1) ≫ ·)
    (P.reducedSingularHomologyδ_comp_ι R n)).trans ((Category.assoc _ _ _).trans ?_))
  exact ((congrArg ((reducedSingularHomologyι R (n + 1)).app P.fst ≫ ·)
    (P.singularHomologyπ_comp_singularHomologyδ R (n + 1) n)).trans comp_zero).trans zero_comp.symm

/-- **Exactness at `H̃ₙ(A)`** of the reduced long exact homology sequence of a pair. -/
theorem reducedHomology_exact_subspace (n : ℕ) :
    (ShortComplex.mk _ _ (reducedHomologyδ_comp_map R P n)).Exact := by
  rw [ShortComplex.exact_iff_exact_up_to_refinements]
  intro T x hx
  have hx : x ≫ (reducedSingularHomologyFunctor R n).map P.map = 0 := hx
  have h0 : (x ≫ (reducedSingularHomologyι R n).app P.snd) ≫
      SSet.homologyMap (TopCat.toSSet.map P.map) R n = 0 := by
    refine (Category.assoc _ _ _).trans ((congrArg (x ≫ ·)
      (reducedHomologyMap_comp_ι R P n).symm).trans ((Category.assoc _ _ _).symm.trans ?_))
    exact (congrArg (· ≫ (reducedSingularHomologyι R n).app P.fst) hx).trans zero_comp
  obtain ⟨T', e, he, y, hy⟩ :=
    (P.singularHomology_exact_subspace R (n + 1) n).exact_up_to_refinements _ h0
  refine ⟨T', e, he, y, (cancel_mono ((reducedSingularHomologyι R n).app P.snd)).1 ?_⟩
  refine (Category.assoc _ _ _).trans (hy.trans ?_)
  exact (congrArg (y ≫ ·) (P.reducedSingularHomologyδ_comp_ι R n)).symm.trans
    (Category.assoc _ _ _).symm

private theorem exists_lift_zero (X : TopCat.{w}) {T : C}
    (y : T ⟶ ((singularHomologyFunctor C 0).obj R).obj X) (h : y ≫ X.singularHomology₀ε R = 0) :
    ∃ z, z ≫ (reducedSingularHomologyι R 0).app X = y := by
  refine ⟨kernel.lift _ y h ≫ eqToHom (reducedSingularHomologyFunctor_zero_obj R X).symm, ?_⟩
  rw [reducedSingularHomologyι_zero_app]
  simp

private theorem lift_succ_comp_ι (X : TopCat.{w}) (n : ℕ) {T : C}
    (y : T ⟶ ((singularHomologyFunctor C (n + 1)).obj R).obj X) :
    (y ≫ (reducedSingularHomologySuccIso R n).inv.app X) ≫
      (reducedSingularHomologyι R (n + 1)).app X = y := by
  rw [← reducedSingularHomologySuccIso_hom, Category.assoc, Iso.inv_hom_id_app]
  exact Category.comp_id y

/-- **Exactness at `H̃ₙ(X)`** of the reduced long exact homology sequence of a pair. -/
theorem reducedHomology_exact_space (n : ℕ) :
    (ShortComplex.mk _ _ (reducedHomologyMap_comp_reducedToRelative R P n)).Exact := by
  rw [ShortComplex.exact_iff_exact_up_to_refinements]
  intro T x hx
  obtain ⟨T', e, he, y, hy⟩ := (P.singularHomology_exact_space R n).exact_up_to_refinements
    (x ≫ (reducedSingularHomologyι R n).app P.fst) ((Category.assoc _ _ _).trans hx)
  have hy : e ≫ x ≫ (reducedSingularHomologyι R n).app P.fst =
    y ≫ SSet.homologyMap (TopCat.toSSet.map P.map) R n := hy
  obtain ⟨z, hz⟩ : ∃ z, z ≫ (reducedSingularHomologyι R n).app P.snd = y := by
    cases n with
    | zero =>
      have h : y ≫ P.snd.singularHomology₀ε R = 0 := by
        have h1 : SSet.homologyMap (TopCat.toSSet.map P.map) R 0 ≫ P.fst.singularHomology₀ε R =
          P.snd.singularHomology₀ε R := singularHomologyMap_singularHomology₀ε R P.map
        have h2 : (reducedSingularHomologyι R 0).app P.fst ≫ P.fst.singularHomology₀ε R = 0 := by
          rw [reducedSingularHomologyι_zero_app, Category.assoc, kernel.condition, comp_zero]
        refine (congrArg (y ≫ ·) h1).symm.trans ((Category.assoc _ _ _).symm.trans ?_)
        refine (congrArg (· ≫ P.fst.singularHomology₀ε R) hy).symm.trans ?_
        refine (Category.assoc _ _ _).trans ((congrArg (e ≫ ·) ((Category.assoc _ _ _).trans
          ((congrArg (x ≫ ·) h2).trans comp_zero))).trans comp_zero)
      exact exists_lift_zero R P.snd y h
    | succ n =>
      exact ⟨y ≫ (reducedSingularHomologySuccIso R n).inv.app P.snd,
        lift_succ_comp_ι R P.snd n y⟩
  refine ⟨T', e, he, z, (cancel_mono ((reducedSingularHomologyι R n).app P.fst)).1 ?_⟩
  refine (Category.assoc _ _ _).trans (hy.trans ?_)
  rw [← hz]
  exact (Category.assoc _ _ _).trans ((congrArg (z ≫ ·)
    (reducedHomologyMap_comp_ι R P n)).symm.trans (Category.assoc _ _ _).symm)

/-- **Exactness at `Hₙ₊₁(X, A)`** of the reduced long exact homology sequence of a pair. -/
theorem reducedHomology_exact_relative (n : ℕ) :
    (ShortComplex.mk _ _ (reducedToRelative_comp_reducedHomologyδ R P n)).Exact := by
  rw [ShortComplex.exact_iff_exact_up_to_refinements]
  intro T x hx
  have hx : x ≫ P.reducedSingularHomologyδ R n = 0 := hx
  have h0 : x ≫ P.singularHomologyδ R (n + 1) n = 0 := by
    refine (congrArg (x ≫ ·) (P.reducedSingularHomologyδ_comp_ι R n)).symm.trans ?_
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ (reducedSingularHomologyι R n).app P.snd) hx).trans zero_comp)
  obtain ⟨T', e, he, y, hy⟩ :=
    (P.singularHomology_exact_relative R (n + 1) n).exact_up_to_refinements x h0
  refine ⟨T', e, he, y ≫ (reducedSingularHomologySuccIso R n).inv.app P.fst, hy.trans ?_⟩
  have h : (reducedSingularHomologySuccIso R n).inv.app P.fst ≫
      (reducedSingularHomologyι R (n + 1)).app P.fst = 𝟙 _ := by
    rw [← reducedSingularHomologySuccIso_hom, Iso.inv_hom_id_app]
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine congrArg (y ≫ ·) (Eq.trans ?_ (Category.assoc _ _ _))
  exact (Category.id_comp _).symm.trans (congrArg (· ≫ P.singularHomologyπ R (n + 1)) h.symm)

/-- **The end of the reduced long exact homology sequence of a pair** `(X, A)`: if `A` is nonempty,
the map `H̃₀(X) → H₀(X, A)` is an epimorphism. -/
theorem epi_reducedToRelative_zero [Nonempty P.snd] : Epi (reducedToRelative R P 0) := by
  obtain ⟨c⟩ : Nonempty P.snd := inferInstance
  let H := ((singularHomologyFunctor C 0).obj R).obj P.fst
  let s : R ⟶ H := singularHomology₀Section R (P.map c)
  have hs' : s ≫ P.fst.singularHomology₀ε R = 𝟙 R := singularHomology₀Section_singularHomology₀ε R _
  have h0 : (𝟙 H - P.fst.singularHomology₀ε R ≫ s) ≫ P.fst.singularHomology₀ε R = 0 := by
    rw [Preadditive.sub_comp, Category.assoc, hs']
    exact sub_eq_zero.2 ((Category.id_comp _).trans (Category.comp_id _).symm)
  let r : H ⟶ (reducedSingularHomologyFunctor R 0).obj P.fst :=
    kernel.lift _ _ h0 ≫ eqToHom (reducedSingularHomologyFunctor_zero_obj R P.fst).symm
  have hr : r ≫ (reducedSingularHomologyι R 0).app P.fst =
      𝟙 H - P.fst.singularHomology₀ε R ≫ s := by
    rw [reducedSingularHomologyι_zero_app]
    simp [r]
  have hs : s ≫ P.singularHomologyπ R 0 = 0 := P.singularHomology₀Section_comp_singularHomologyπ R c
  have hπ : Epi (P.singularHomologyπ R 0) := inferInstance
  have h : r ≫ reducedToRelative R P 0 = P.singularHomologyπ R 0 := by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ P.singularHomologyπ R 0) hr).trans ?_)
    refine (Preadditive.sub_comp _ _ _).trans ?_
    refine (congrArg₂ (· - ·) (Category.id_comp _) ((Category.assoc _ _ _).trans
      ((congrArg (P.fst.singularHomology₀ε R ≫ ·) hs).trans comp_zero))).trans (sub_zero _)
  have h' : Epi (r ≫ reducedToRelative R P 0) := h ▸ hπ
  exact epi_of_epi r _

end TopComb

end
