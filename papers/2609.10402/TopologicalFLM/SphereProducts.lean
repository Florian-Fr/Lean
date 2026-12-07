module

public import TopologicalFLM.GeneratedClasses

@[expose] public section
noncomputable section
open Finset
namespace TopologicalFLM.Postnikov

open CategoryTheory Linear MonoidalCategory CartesianMonoidalCategory TauCeti Module Topology
attribute [local instance 1500] ModuleCat.instLinear

variable {V : Type} [Fintype V] (K : AbstractSimplicialComplex V)
theorem nodes {R : Type} [CommRing R] [∀ M : ModuleCat.{0} R,HasProjectiveDimensionLE M 1]
    {M : ModuleCat.{0} R} {n : ℕ} (hn : 0 < n) {x : H K.Realization M n} (hx : x ≠ 0) :
    2 ≤ Fintype.card V := by
  by_contra! h
  let _ : LinearOrder V := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  let _ := K.realizationCWComplex
  have hd (m) (hm : 0 < m) : IsEmpty (RelCWComplex.cell (Set.univ : Set K.Realization) m) := by
    refine ⟨fun i => ?_⟩
    let j := K.realizationCellEquiv m i
    have e := j.property
    have := card_le_univ j.val.val
    omega
  have : Subsingleton (H K.Realization M n) := ModuleCat.subsingleton_of_isZero
    (isZero_singularCohomology_univ_of_isEmpty_cell_gt K.Realization _ M hd hn)
  exact hx (Subsingleton.elim _ _)

def spheres : List ℕ → TopCat.{0}
  | [] => TopCat.of Unit
  | [d] => TopCat.sphere d
  | d::e::l => TopCat.sphere d ⊗ spheres (e::l)

theorem add_factor (Y : TopCat.{0}) {r n d : ℕ} (hd : d+1 ≤ r) (x : H Y integers n)
    (hx : Generated Y r _ n x) (h : x ≠ 0) :
    ∃ z : H (TopCat.sphere (d+1) ⊗ Y : TopCat) integers (n+(d+1)), Generated _ r _ _ z ∧ z ≠ 0 := by
  let S := TopCat.sphere.{0} (d+1)
  let x₀ : S := ⟨⟨EuclideanSpace.single 0 1,by simp⟩⟩
  let e := TopCat.singularCohomologySphereProdSlantEquiv integers Y x₀ n
  let z := e.symm (0,x)
  refine ⟨z,?_,fun hh => h ?_⟩
  · have he := TopCat.singularCohomologySphereProdSlantEquiv_symm_apply integers Y x₀ n (0,x)
    rw [map_zero,zero_add] at he
    change Generated _ _ _ _ (e.symm (0,x))
    rw [he]
    exact Generated.mul (λ_ integers).hom (add_comm _ _)
      (Generated.input _ hd) (hx.map (snd S Y).hom)
  have he := congrArg e hh
  change e (e.symm (0,x)) = e 0 at he
  rw [e.apply_symm_apply,map_zero] at he
  exact congrArg Prod.snd he

theorem generated_top (l : List ℕ) {r : ℕ} (hne : l ≠ []) (hr : ∀ d ∈ l,0 < d ∧ d ≤ r) :
    ∃ x : H (spheres l) integers l.sum, Generated _ r _ _ x ∧ x ≠ 0 := by
  induction l with
  | nil => contradiction
  | cons d l ih =>
    obtain ⟨hd,hd'⟩ := hr d (by simp)
    obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
    cases l with
    | nil =>
      change ∃ x : H (TopCat.sphere (d+1)) integers (d+1),Generated _ r _ _ x ∧ x ≠ 0
      let e := singularCohomologyTopCatSphereEquiv ℤ integers d
      refine ⟨e.symm 1,.input _ hd',fun h => ?_⟩
      have he := congrArg e h
      rw [e.apply_symm_apply,map_zero] at he
      exact (show (1 : ℤ) ≠ 0 by decide) he
    | cons c l =>
      obtain ⟨x,hx,h⟩ := ih (by simp) (fun v hv => hr v (List.mem_cons_of_mem _ hv))
      rw [List.sum_cons,add_comm]
      exact add_factor _ hd' x hx h

/-- Corollaries 8 and 26, products of spheres of positive dimensions bounded by r. -/
theorem sphere_product (l : List ℕ) {r} (hne : l ≠ []) (hr : ∀ d ∈ l,0 < d ∧ d ≤ r)
    (e : ContinuousMap.HomotopyEquiv K.Realization (spheres l)) : Estimates r l.sum (Fintype.card V) := by
  obtain ⟨x,hx,h⟩ := generated_top l hne hr
  have hd : 0 < l.sum := by
    cases l with
    | nil => contradiction
    | cons a l => have := (hr a (by simp)).1; rw [List.sum_cons];omega
  exact homotopy_generated_bound K (nodes K hd (pull_ne e h)) e hx h
end TopologicalFLM.Postnikov
