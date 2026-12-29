module

public import Mathlib.Algebra.Homology.Augment
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologySequence
public import Mathlib.Algebra.Homology.SingleHomology
public import TauCeti.Algebra.Homology.HomotopyCofiber

/-!
# Chain complexes without homology in degree zero

This module has two constructions for a chain complex `C` in an abelian category, which allow
arguments by induction on the degree of homology.

* The chain map from `C` to its homology `H_0(C)`, as a complex in degree zero. It is an epimorphism
  and an isomorphism on homology in degree zero. So its kernel has the homology of `C` in the
  positive degrees, and no homology in degree zero.
* If `H_0(C) = 0`, then `C` is a quotient of an acyclic complex `P`. The kernel of `P ⟶ C` has the
  homology of `C`, shifted by one degree. For `P` one can take the mapping cone of the identity of
  the complex `C_1 ⟵ C_2 ⟵ ⋯`.

## Main results

* `TopComb.GraphAsymptotics.isIso_homologyMap_toHomologyZero`: the map `C ⟶ H_0(C)`.
* `TopComb.GraphAsymptotics.exists_acyclic_epi`: the epimorphism from an acyclic complex.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits HomologicalComplex HomologicalComplex.homotopyCofiber

namespace TopComb.GraphAsymptotics

universe v u

variable {𝒜 : Type u} [Category.{v} 𝒜] [Abelian 𝒜]

/-- **The chain map from a complex to its homology in degree zero.** -/
def toHomologyZero (C : ChainComplex 𝒜 ℕ) : C ⟶ (ChainComplex.single₀ 𝒜).obj (C.homology 0) :=
  mkHomToSingle (C.pOpcycles 0 ≫ C.isoHomologyι₀.inv) (by simp)

instance (C : ChainComplex 𝒜 ℕ) : Epi (toHomologyZero C) := by
  refine epi_of_epi_f _ fun i => ?_
  cases i with
  | zero =>
    rw [toHomologyZero, mkHomToSingle_f]
    infer_instance
  | succ i => exact (isZero_single_obj_X _ _ _ _ (Nat.succ_ne_zero i)).epi _

theorem homologyMap_toHomologyZero (C : ChainComplex 𝒜 ℕ) :
    homologyMap (toHomologyZero C) 0 ≫ (singleObjHomologySelfIso (.down ℕ) 0 _).hom = 𝟙 _ := by
  rw [← cancel_epi (C.homologyπ 0), homologyπ_naturality_assoc,
    homologyπ_singleObjHomologySelfIso_hom, singleObjCyclesSelfIso_hom, cyclesMap_i_assoc,
    toHomologyZero, mkHomToSingle_f, Category.comp_id]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← homology_π_ι_assoc, isoHomologyι_hom_inv_id, Category.comp_id]

/-- The chain map `C ⟶ H_0(C)` is an isomorphism on homology in degree zero. -/
instance isIso_homologyMap_toHomologyZero (C : ChainComplex 𝒜 ℕ) :
    IsIso (homologyMap (toHomologyZero C) 0) :=
  have : IsIso (homologyMap (toHomologyZero C) 0 ≫
    (singleObjHomologySelfIso (.down ℕ) 0 _).hom) := homologyMap_toHomologyZero C ▸ inferInstance
  IsIso.of_isIso_comp_right _ (singleObjHomologySelfIso (.down ℕ) 0 _).hom

/-- **An acyclic cover.** A chain complex without homology in degree zero is a quotient of an
acyclic complex. -/
theorem exists_acyclic_epi (C : ChainComplex 𝒜 ℕ) (h : IsZero (C.homology 0)) :
    ∃ (P : ChainComplex 𝒜 ℕ) (p : P ⟶ C), P.Acyclic ∧ Epi p := by
  let E := ChainComplex.truncate.obj C
  let s : ∀ i j, (ComplexShape.down ℕ).Rel j i → (E.X i ⟶ C.X j) :=
    fun i j hij => eqToHom (congrArg C.X hij)
  have h0 : Epi (C.d 1 0) := by
    have h1 : Epi (C.sc' 1 0 0).f :=
      ((exactAt_iff' C 1 0 0 (by simp) (by simp)).1 (exactAt_iff_isZero_homology _ _ |>.2 h)).epi_f
        (C.shape 0 0 (by simp))
    exact h1
  refine ⟨homotopyCofiber (𝟙 E), desc (𝟙 E) (Homotopy.nullHomotopicMap' s)
    ((Homotopy.ofEq (Category.id_comp _)).trans (Homotopy.nullHomotopy' s)),
    acyclic_id E fun j => ⟨j + 1, rfl⟩, epi_of_epi_f _ fun i => ?_⟩
  cases i with
  | zero =>
    have h2 : (Homotopy.nullHomotopicMap' s).f 0 = C.d 1 0 :=
      (Homotopy.nullHomotopicMap'_f_of_not_rel_left (k₁ := 1) (k₀ := 0) rfl (by simp) s).trans
        (Category.id_comp _)
    have h3 := inrX_desc_f (𝟙 E) (Homotopy.nullHomotopicMap' s)
      ((Homotopy.ofEq (Category.id_comp _)).trans (Homotopy.nullHomotopy' s)) 0
    rw [h2] at h3
    exact @epi_of_epi_fac _ _ _ _ _ _ _ _ h0 h3
  | succ i =>
    have hr : (ComplexShape.down ℕ).Rel (i + 1) i := rfl
    have h3 := inlX_desc_f (𝟙 E) (Homotopy.nullHomotopicMap' s)
      ((Homotopy.ofEq (Category.id_comp _)).trans (Homotopy.nullHomotopy' s)) i (i + 1) hr
    have h4 : ((Homotopy.ofEq (Category.id_comp (Homotopy.nullHomotopicMap' s))).trans
        (Homotopy.nullHomotopy' s)).hom i (i + 1) = 𝟙 (C.X (i + 1)) := by
      simp [Homotopy.nullHomotopy', Homotopy.trans, Homotopy.ofEq, s, Homotopy.nullHomotopy]
      rfl
    rw [h4] at h3
    exact @epi_of_epi_fac _ _ _ _ _ _ _ _ (inferInstanceAs (Epi (𝟙 _))) h3

end TopComb.GraphAsymptotics
