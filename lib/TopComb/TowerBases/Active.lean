module

public import TopComb.TowerBases.Edges
public import Mathlib.Order.Atoms.Finite

/-!
# The list of active simplices

A list contains one representative for each simplex at each grade. The
local section maps assemble boundary columns by choosing the corresponding
representatives for their faces.
-/

@[expose] public section

noncomputable section

open CategoryTheory Module TopComb.PersistenceModules TopComb.PosetTowers
open scoped Classical

universe u

namespace TopComb.TowerBases

variable {P : Type u} [PartialOrder P] {k : Type} [Field k]
variable {X Y Z : Diagram P k}

/-- A simple test for a coordinate absent from the image of a partial function. -/
theorem coord_zero {I J U W : Type u} [AddCommGroup U] [Module k U]
    [AddCommGroup W] [Module k W]
    (A : Basis I k U) (B : Basis J k W) (L : U →ₗ[k] W)
    (h : ∀ i, L (A i) = 0 ∨ ∃ j, L (A i) = B j)
    (j : J) (hm : ∀ i, L (A i) ≠ B j) :
    B.coord j ∘ₗ L = 0 := by
  refine A.ext fun i => ?_
  rw [LinearMap.comp_apply, LinearMap.zero_apply]
  rcases h i with hi | ⟨r,hr⟩
  · rw [hi,map_zero]
  have hne : r ≠ j := fun he => hm i (he ▸ hr)
  rw [hr, Basis.coord_apply, Basis.repr_self, Finsupp.single_apply, ite_eq_right hne]

/-- Indices of currently present generator rows. -/
abbrev Available (A : Generators X) (s : P) := {i // A.graded.birth i ≤ s}

/-- One live row per simplex, as in the list after Generator in Lemma 30. -/
structure Representative (D : Coordinate X) (A : Generators X) where
  /-- Representative labels. -/
  rep : ∀ s, D.index s → Available A s
  image : ∀ s i, (A.α.app s).hom (A.graded.columns.basis s (rep s i)) = D.basis s i

theorem representative (D : Coordinate X) (A : Generators X) (h : Simplicial D A) :
    Nonempty (Representative D A) := by
  have hr (s : P) (j : D.index s) :
      ∃ i, (A.α.app s).hom (A.graded.columns.basis s i) = D.basis s j := by
    by_contra! hno
    have hz := coord_zero _ _ _ (h s) j hno
    obtain ⟨x,hx⟩ := A.onto s (D.basis s j)
    have he := LinearMap.congr_fun hz x
    rw [LinearMap.comp_apply, hx, Basis.coord_apply, Basis.repr_self,
      Finsupp.single_eq_same, LinearMap.zero_apply] at he
    exact one_ne_zero he
  choose r hr using hr
  exact ⟨⟨r,hr⟩⟩

variable {D : Coordinate X} {A : Generators X}

/-- Extend the choice of representatives linearly on each simplex basis. -/
def Representative.sectionMap (R : Representative D A) (s : P) : X.obj s →ₗ[k] A.G.obj s :=
  (D.basis s).constr k (fun i => A.graded.columns.basis s (R.rep s i))

theorem Representative.section_spec (R : Representative D A) (s : P) (x : X.obj s) :
    (A.α.app s).hom (R.sectionMap s x) = x := by
  refine LinearMap.congr_fun (f := (A.α.app s).hom ∘ₗ R.sectionMap s)
    (g := LinearMap.id) ((D.basis s).ext ?_) x
  intro i
  rw [LinearMap.comp_apply, sectionMap, Basis.constr_basis, R.image, LinearMap.id_apply]

/-- Definition 2 for coordinate diagrams, using only the Hasse diagram. -/
def Fresh (D : Coordinate X) (s : P) (j : D.index s) : Prop :=
  ∀ (t : P) (ht : t ⋖ s) i, structureMap X ht.le (D.basis t i) ≠ D.basis s j

theorem fresh_iff [Finite P] (s : P) (j : D.index s) :
    Fresh D s j ↔ D.basis s j ∉ rad X s := by
  refine ⟨fun h hmem => ?_, fun h _ ht i he =>
    h (he ▸ from_below ht.lt (D.basis _ i))⟩
  have hz : rad X s ≤ LinearMap.ker ((D.basis s).coord j) := by
    refine rad_le.mpr fun t ht x => ?_
    obtain ⟨m,hm,hms⟩ := exists_le_covBy_of_lt ht
    have he := coord_zero _ _ _ (D.transition hms.le) j (h m hms)
    have hx := LinearMap.congr_fun he (structureMap X hm x)
    rw [LinearMap.comp_apply, structureMap_structureMap, LinearMap.zero_apply] at hx
    exact LinearMap.mem_ker.mpr hx
  have he := LinearMap.mem_ker.mp (hz hmem)
  rw [Basis.coord_apply, Basis.repr_self, Finsupp.single_eq_same] at he
  exact one_ne_zero he

theorem birth_iff {s : P} {i : Available A s} (hc : Cover A.α) :
    A.graded.birth i.val = s ↔
      (A.α.app s).hom (A.graded.columns.basis s i) ∉ rad X s := by
  rw [hc.preimage]
  constructor
  · intro he hn
    have hz := LinearMap.mem_ker.mp (coord_rad A.graded _ he hn)
    rw [A.graded.columns.coord_of_mem i.2] at hz
    change (A.graded.columns.basis s).coord i (A.graded.columns.basis s i) = 0 at hz
    rw [Basis.coord_apply, Basis.repr_self, Finsupp.single_eq_same] at hz
    exact one_ne_zero hz
  · intro h
    rcases (show A.graded.birth i.val ≤ s from i.2).eq_or_lt with he | hl
    · exact he
    have y := from_below hl (A.graded.columns.basis _ ⟨i.val,le_rfl⟩)
    rw [A.graded.columns.map_basis_of_mem hl.le i.val le_rfl i.2] at y
    exact (h y).elim

theorem distinct_at_birth {s : P} {i j : Available A s} (hc : Cover A.α)
    (hi : A.graded.birth i.val = s)
    (he : (A.α.app s).hom (A.graded.columns.basis s i) =
      (A.α.app s).hom (A.graded.columns.basis s j)) : i = j := by
  by_contra hn
  have hk : A.graded.columns.basis s i - A.graded.columns.basis s j ∈
      LinearMap.ker (A.α.app s).hom := LinearMap.mem_ker.mpr (by rw [map_sub,he,sub_self])
  have hz := LinearMap.mem_ker.mp (coord_rad A.graded _ hi (hc.2 s hk))
  rw [A.graded.columns.coord_of_mem i.2] at hz
  change (A.graded.columns.basis s).coord i
    (A.graded.columns.basis s i - A.graded.columns.basis s j) = 0 at hz
  rw [map_sub, Basis.coord_apply, Basis.repr_self,
    Finsupp.single_eq_same, Basis.coord_apply, Basis.repr_self, Finsupp.single_apply,
    ite_eq_right (Ne.symm hn), sub_zero] at hz
  exact one_ne_zero hz

end TopComb.TowerBases
