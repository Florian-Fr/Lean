module

public import TopComb.CW.ConnectivityGluing
public import TopComb.CW.SubcomplexVanKampen
public import TopComb.CW.SphereWedge

/-!
# Chapter 6, Section 7: connectivity of unions of subcomplexes, and wedges of spheres

D. N. Kozlov, *Combinatorial Algebraic Topology*, Section 6.7, pp. 98–100.

A CW complex is a Hausdorff space `X` with a structure `CWComplex (Set.univ : Set X)` of Mathlib.
The pieces of a union are subcomplexes. `ConnGE X k` says that `X` is `k`-connected, for an integer
`k`: for `k = -1` this means that `X` is nonempty, for `k = 0` that it is path-connected, and for
`k = 1` that it is simply connected.
-/

@[expose] public section

open CategoryTheory Limits Set Topology Topology.RelCWComplex TopComb
open scoped ContinuousMap

universe v

namespace CombinatorialAlgebraicTopology

section VanKampen

variable {X : Type v} [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)]

/-- **Remark 6.23** (p. 98), van Kampen's theorem for subcomplexes. Let the CW complex `X` be the
union of subcomplexes `A i` that contain the base point `x`, and let the intersections of at most
three of them be path-connected. Then `π₁(X, x)` is the colimit of the diagram of the fundamental
groups of all finite intersections, with the maps induced by the inclusions. -/
theorem remark_6_23 {ι : Type v} (A : ι → Subcomplex (univ : Set X)) (x : X)
    (hx : ∀ i, x ∈ (A i : Set X)) (hcov : ⋃ i, (A i : Set X) = univ)
    (hpc : ∀ i j k, IsPathConnected ((A i : Set X) ∩ A j ∩ A k)) :
    Nonempty (IsColimit (fundamentalGroupCocone (fun i => (A i : Set X)) x hx)) :=
  nonempty_isColimit_fundamentalGroupCocone_subcomplex A x hx hcov hpc

variable {A B : Subcomplex (univ : Set X)}

/-- **Remark 6.23** (p. 98) for two subcomplexes `A` and `B`, the diagram **(6.3)** (p. 97): if `A`,
`B` and `A ∩ B` are path-connected and `x ∈ A ∩ B`, then `π₁(A ∪ B, x)` is the pushout of `π₁(A, x)`
and `π₁(B, x)` over `π₁(A ∩ B, x)`. -/
theorem remark_6_23_two (h : (A : Set X) ∪ B = univ) (hA : IsPathConnected (A : Set X))
    (hB : IsPathConnected (B : Set X)) (hAB : IsPathConnected ((A : Set X) ∩ B)) {x : X}
    (hxA : x ∈ (A : Set X)) (hxB : x ∈ (B : Set X)) :
    IsPushout (GrpCat.ofHom (fundamentalGroupIncl x inter_subset_left ⟨hxA, hxB⟩))
      (GrpCat.ofHom (fundamentalGroupIncl x inter_subset_right ⟨hxA, hxB⟩))
      (GrpCat.ofHom (fundamentalGroupVal x hxA)) (GrpCat.ofHom (fundamentalGroupVal x hxB)) :=
  isPushout_fundamentalGroup_subcomplex h hA hB hAB hxA hxB

/-- **Corollary 6.25(2)** (p. 98). Let `A` and `B` be path-connected subcomplexes with simply
connected intersection. Then the inclusions induce an isomorphism from the free product
`π₁(A) * π₁(B)` to `π₁(A ∪ B)`. -/
theorem corollary_6_25_2 (h : (A : Set X) ∪ B = univ) (hA : IsPathConnected (A : Set X))
    (hB : IsPathConnected (B : Set X)) (hAB : IsSimplyConnected ((A : Set X) ∩ B)) {x : X}
    (hxA : x ∈ (A : Set X)) (hxB : x ∈ (B : Set X)) :
    ∃ e : Monoid.Coprod (FundamentalGroup (A : Set X) ⟨x, hxA⟩)
        (FundamentalGroup (B : Set X) ⟨x, hxB⟩) ≃* FundamentalGroup X x,
      (∀ a, e (Monoid.Coprod.inl a) = fundamentalGroupVal x hxA a) ∧
        ∀ b, e (Monoid.Coprod.inr b) = fundamentalGroupVal x hxB b :=
  ⟨MulEquiv.ofBijective _ (bijective_vanKampenLift_subcomplex h hA hB hAB hxA hxB),
    fun _ => TauCeti.vanKampenLift_apply_inl ..,
    fun _ => TauCeti.vanKampenLift_apply_inr ..⟩

end VanKampen

variable {X : Type} [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)]

section Gluing

variable {A B : Subcomplex (univ : Set X)}

/-- **Corollary 6.29** (p. 99). If the subcomplexes `A` and `B` are `k`-connected and `A ∩ B` is
`(k - 1)`-connected, for some `k ≥ -1`, then `A ∪ B` is `k`-connected. -/
theorem corollary_6_29 (h : (A : Set X) ∪ B = univ) {k : ℤ} (hA : ConnGE (A : Set X) k)
    (hB : ConnGE (B : Set X) k) (hAB : ConnGE ((A : Set X) ∩ B : Set X) (k - 1)) : ConnGE X k :=
  connGE_of_union_eq_univ h hA hB hAB

/-- **Corollary 6.30** (p. 99). If `A ∪ B` and `A ∩ B` are `k`-connected, for some `k ≥ -1`, then
both `A` and `B` are `k`-connected. -/
theorem corollary_6_30 (h : (A : Set X) ∪ B = univ) {k : ℤ} (hX : ConnGE X k)
    (hAB : ConnGE ((A : Set X) ∩ B : Set X) k) : ConnGE (A : Set X) k ∧ ConnGE (B : Set X) k :=
  ⟨connGE_left_of_union_eq_univ h hX hAB, connGE_left_of_union_eq_univ (A := B) (B := A)
    ((union_comm _ _).trans h) hX (by rwa [inter_comm])⟩

/-- **Corollary 6.25(1)** (p. 98). If the subcomplexes `A` and `B` are simply connected and `A ∩ B`
is path-connected, then `A ∪ B` is simply connected. -/
theorem corollary_6_25_1 (h : (A : Set X) ∪ B = univ) (hA : IsSimplyConnected (A : Set X))
    (hB : IsSimplyConnected (B : Set X)) (hAB : IsPathConnected ((A : Set X) ∩ B)) :
    SimplyConnectedSpace X := by
  have key : ∀ {Y : Type} [TopologicalSpace Y], ConnGE Y 1 ↔ SimplyConnectedSpace Y := by
    intro Y _
    rw [← isConnBelow_two_iff_simplyConnectedSpace, ← connGE_sub_one_iff]
    norm_num
  refine key.1 (connGE_of_union_eq_univ h (key.2 hA) (key.2 hB) ?_)
  exact connGE_zero_iff.2 (isPathConnected_iff_pathConnectedSpace.1 hAB)

end Gluing

/-- **Proposition 6.35** (p. 100). A `(k - 1)`-connected CW complex of dimension at most `k`, where
`k ≥ 0`, is homotopy equivalent to a wedge of `k`-dimensional spheres. The wedge is indexed by a set
`J`; for empty `J` it is a point. -/
theorem proposition_6_35 {k : ℕ} (hX : ∀ m, k < m → IsEmpty (cell (univ : Set X) m))
    (h : ConnGE X ((k : ℤ) - 1)) :
    ∃ J : Type, Nonempty (X ≃ₕ TopCat.sphereWedge.{0} fun _ : J => k) :=
  exists_homotopyEquiv_sphereWedge_univ hX h

end CombinatorialAlgebraicTopology
