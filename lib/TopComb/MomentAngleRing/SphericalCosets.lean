module

public import TopComb.DavisComplex.Cosets
public import TopComb.MomentAngleRing.DavisCovering

/-!
# The cubes of the Davis complex are the spherical cosets

For a right-angled Coxeter system with finitely many simple reflections, a set of simple reflections
generates a finite subgroup if and only if its elements commute pairwise. So the cubes of the
Davis complex, defined as the cube complex of the Cayley graph, are the cosets of the finite
standard parabolic subgroups, and its poset of cells is the poset
`TopComb.DavisComplex.SphericalCoset`.

## Main statements

* `TopComb.MomentAngleRing.isSpherical_iff_isCommuting`: spherical sets are the sets of pairwise
  commuting reflections.
* `TopComb.MomentAngleRing.nerve_eq_commutingComplex`: the nerve is the complex of the nonempty sets
  of pairwise commuting reflections.
* `TopComb.MomentAngleRing.davisCellOrderIso`: the isomorphism of the posets.

## References

* M. W. Davis, *The geometry and topology of Coxeter groups*, 2008.
-/

@[expose] public section

noncomputable section

open Set TopComb.CubeComplexes TopComb.DavisComplex

namespace TopComb.MomentAngleRing

variable {ι W : Type*} [DecidableEq ι] [Finite ι] [Group W] {M : CoxeterMatrix ι}
  (cs : CoxeterSystem M W) (hM : IsRightAngled M)

include hM in
/-- **A set of simple reflections of a right-angled Coxeter system generates a finite subgroup if
and only if its elements commute pairwise.** -/
theorem isSpherical_iff_isCommuting (σ : Finset ι) :
    IsSpherical cs (σ : Set ι) ↔ IsCommuting M σ := by
  constructor
  · intro h i hi j hj hij
    refine (hM i j hij).resolve_right fun h₀ => ?_
    have : Finite (cs.parabolic (σ : Set ι)) := h
    have h₁ := isOfFinOrder_of_finite (⟨cs.simple i * cs.simple j,
      mul_mem (cs.simple_mem_parabolic hi) (cs.simple_mem_parabolic hj)⟩ :
        cs.parabolic (σ : Set ι))
    have h₂ := (cs.parabolic (σ : Set ι)).subtype.isOfFinOrder h₁
    exact (orderOf_pos_iff.mpr h₂).ne' ((cs.orderOf_simple_mul_simple i j).trans h₀)
  · intro h
    refine Finite.of_injective (fun x : cs.parabolic (σ : Set ι) => coxeterSign cs hM x.1)
      fun x y hxy => Subtype.ext ?_
    have h₁ := eq_one_of_coxeterSign_eq_one cs hM h (mul_mem (inv_mem x.2) y.2) (by
      rw [map_mul, map_inv, inv_mul_eq_one]
      exact hxy)
    exact inv_mul_eq_one.mp h₁

include hM in
/-- **The nerve of a right-angled Coxeter system** with finitely many simple reflections is the
complex of the sets of pairwise commuting reflections. -/
theorem nerve_eq_commutingComplex :
    (nerve cs).toPreAbstractSimplicialComplex = commutingComplex M :=
  SetLike.ext fun σ => and_congr_right fun _ => isSpherical_iff_isCommuting cs hM σ

/-- **The cells of the Davis complex of a right-angled Coxeter system are the spherical cosets.** -/
def davisCellOrderIso : (davisComplex cs hM).Cell ≃o SphericalCoset cs where
  toFun C := ⟨C.1, by
    obtain ⟨g, σ, hσ, h⟩ := (mem_davisComplex_iff cs hM).mp C.2
    refine ⟨g, σ, (isSpherical_iff_isCommuting cs hM σ).mpr hσ, h.trans ?_⟩
    exact Set.ext fun x => (SphericalCoset.mem_mk (cs := cs)
      (hT := (isSpherical_iff_isCommuting cs hM σ).mpr hσ)).symm⟩
  invFun C := ⟨C.1, by
    obtain ⟨g, T, hT, h⟩ := C.2
    obtain ⟨σ, rfl⟩ := T.toFinite.exists_finset_coe
    refine (mem_davisComplex_iff cs hM).mpr
      ⟨g, σ, (isSpherical_iff_isCommuting cs hM σ).mp hT, h.trans ?_⟩
    exact Set.ext fun x => SphericalCoset.mem_mk (cs := cs) (hT := hT)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

end TopComb.MomentAngleRing
