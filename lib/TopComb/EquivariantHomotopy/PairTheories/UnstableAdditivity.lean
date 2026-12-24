module

public import TopComb.EquivariantHomotopy.PairTheories.UnstableExact
public import TopComb.EquivariantHomotopy.StableTheories.WedgeSupport

/-!
# Additive unstable homology theories

An unstable equivariant homology theory on a class of pointed `G`-spaces is **additive** if it takes
wedges to direct sums (`TopComb.UnstableHomologyTheory.IsAdditive`; T. tom Dieck, *Transformation
Groups*, de Gruyter, 1987, p. 146). A theory is additive if each element of the group of a wedge is
fixed by the map which is induced by the retraction onto a finite subwedge
(`TopComb.UnstableHomologyTheory.isAdditive_of_finiteRetract`).
-/

@[expose] public section

noncomputable section

open Set Topology CategoryTheory

universe u v w

namespace TopComb.UnstableHomologyTheory

open PointedGSpace

variable {G : Type v} [Group G] {C : ObjectProperty (PointedGSpace.{u} G)}
  (T : UnstableHomologyTheory.{u, v, w} C)

/-- The functors `h_n` of an unstable equivariant homology theory are half exact. -/
theorem isHalfExact (hP : ContainsPoints C) (n : ℤ) : IsHalfExact (T.h n) where
  map_congr f g h := T.homotopy_invariance n f g h
  map_const f h := AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x ↦ T.ind_eq_zero hP n h x)
  factor {X Y} i p hi hip Z u hu := by
    refine AddCommGrpCat.hom_ext (AddMonoidHom.ext fun z ↦ ?_)
    obtain ⟨x, hx⟩ := (T.exact n i hi (u z)).1 (congrArg (fun f ↦ f.hom z) hu)
    change T.ind n i (T.ind n p (u z)) = u z
    have h1 : T.ind n i x = u z := hx
    rw [← h1, ← T.ind_comp n i p, hip, ind_id]

open scoped Classical in
/-- **An additive homology theory** (T. tom Dieck, *Transformation Groups*, p. 146): for each family
`(X_j)` of pointed `G`-spaces of `C` whose wedge belongs to `C` the inclusions induce isomorphisms
`⨁ h_n(X_j) ≅ h_n(⋁ X_j)`. -/
def IsAdditive : Prop :=
  ∀ (n : ℤ) (J : Type u) (X : J → C.FullSubcategory) (hX : C (wedge fun j ↦ (X j).obj)),
    Function.Bijective (DirectSum.toAddMonoid (β := fun j ↦ (T.h n).obj (X j)) fun j ↦
      T.ind n (ObjectProperty.homMk (wedgeIncl (fun j ↦ (X j).obj) j) : X j ⟶ ⟨_, hX⟩))

/-- **A criterion for additivity**: each element of the group of a wedge is fixed by the map which
is induced by the retraction onto a finite subwedge. -/
theorem isAdditive_of_finiteRetract (hP : ContainsPoints C)
    (hcone : ∀ {X Y : PointedGSpace.{u} G} (f : X ⟶ Y), C X → C Y → C (cone f))
    (h : ∀ (n : ℤ) (J : Type u) (X : J → C.FullSubcategory) (hX : C (wedge fun j ↦ (X j).obj))
      (z : (T.h n).obj ⟨_, hX⟩), ∃ F : Finset J, T.ind n
        (ObjectProperty.homMk (finiteRetract (fun j ↦ (X j).obj) F) :
          (⟨_, hX⟩ : C.FullSubcategory) ⟶ ⟨_, hX⟩) z = z) : T.IsAdditive := by
  classical
  intro n J X hX
  let W : C.FullSubcategory := ⟨_, hX⟩
  let i : ∀ j, X j ⟶ W := fun j ↦ ObjectProperty.homMk (wedgeIncl (fun j ↦ (X j).obj) j)
  let p : ∀ j, W ⟶ X j := fun j ↦ ObjectProperty.homMk (wedgeProj (fun j ↦ (X j).obj) j)
  let r : Finset J → (W ⟶ W) := fun F ↦
    ObjectProperty.homMk (finiteRetract (fun j ↦ (X j).obj) F)
  have hz : ∀ {Y Z : C.FullSubcategory} (f : Y ⟶ Z) (y : (T.h n).obj Y),
      f.hom = constHom _ _ → T.ind n f y = 0 := fun f y hf ↦ T.ind_eq_zero hP n (.of_eq hf) y
  have hip : ∀ j, i j ≫ p j = 𝟙 _ := fun j ↦
    ObjectProperty.hom_ext _ (wedgeIncl_comp_wedgeProj_self (X := fun j ↦ (X j).obj) j)
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun x hx ↦ DFinsupp.ext fun j ↦ ?_
    have h1 : ∀ x, T.ind n (p j) (DirectSum.toAddMonoid
        (β := fun j ↦ (T.h n).obj (X j)) (fun j ↦ T.ind n (i j)) x) = x j := by
      intro x
      induction x using DirectSum.induction_on with
      | zero =>
        rw [map_zero, map_zero]
        rfl
      | of k y =>
        rw [DirectSum.toAddMonoid_of, ← ind_comp]
        by_cases hk : k = j
        · subst hk
          rw [hip, ind_id, DirectSum.of_eq_same]
        · rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm hk)]
          exact hz _ y (wedgeIncl_comp_wedgeProj_of_ne (X := fun j ↦ (X j).obj) hk)
      | add y y' h h' =>
        rw [map_add, map_add]
        exact congrArg₂ (· + ·) h h'
    exact (h1 x).symm.trans ((congrArg _ hx).trans (map_zero _))
  · intro z
    obtain ⟨F, hF⟩ := h n J X hX z
    have h1 : ∀ F : Finset J, T.ind n (r F) z ∈ (DirectSum.toAddMonoid
        (β := fun j ↦ (T.h n).obj (X j)) fun j ↦ T.ind n (i j)).range := by
      intro F
      induction F using Finset.induction_on with
      | empty =>
        rw [hz (r ∅) z finiteRetract_empty]
        exact zero_mem _
      | insert j F hj ih =>
        have h2 := (T.isHalfExact hP n).map_eq_add (i j) (p j)
          (hcone _ (X j).property hX) (hip j) (r F) (r (insert j F))
          (by
            change Homotopic (finiteRetract (fun j ↦ (X j).obj) F ≫ wedgeProj _ j) _
            rw [finiteRetract_comp_wedgeProj hj]
            exact .refl _)
          (ObjectProperty.hom_ext _ (finiteRetract_comp_wedgeProj_of_mem
            (Finset.mem_insert_self j F)))
          (finiteRetract_insert_homotopic F j)
        have h3 : T.ind n (r (insert j F)) z = T.ind n (r F) z + T.ind n (p j ≫ i j) z :=
          congrArg (fun f ↦ f.hom z) h2
        rw [h3]
        refine add_mem ih ⟨DirectSum.of (fun j ↦ (T.h n).obj (X j)) j (T.ind n (p j) z), ?_⟩
        rw [DirectSum.toAddMonoid_of]
        exact (T.ind_comp n (p j) (i j) z).symm
    exact hF ▸ h1 F

end TopComb.UnstableHomologyTheory
