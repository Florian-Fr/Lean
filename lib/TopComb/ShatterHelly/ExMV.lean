module

public import TopComb.ShatterHelly.TopThin
public import TauCeti.Algebra.Category.ModuleCat.Finrank
public import TauCeti.AlgebraicTopology.Singular.MayerVietoris.Basic
public import TauCeti.LinearAlgebra.Exact

/-!
# Betti numbers along the Mayer–Vietoris sequence

For open subsets `U` and `V` of a space and homology over a field, the Mayer–Vietoris sequence
`⋯ ⟶ H_{m+1}(U ∪ V) ⟶ H_m(U ∩ V) ⟶ H_m(U) ⊕ H_m(V) ⟶ H_m(U ∪ V) ⟶ H_{m-1}(U ∩ V) ⟶ ⋯`
gives the inequalities
`b_m(U ∪ V) ≤ b_m(U) + b_m(V) + b_{m-1}(U ∩ V)` and
`b_m(U ∩ V) ≤ b_m(U) + b_m(V) + b_{m+1}(U ∪ V)`,
together with the finiteness of the left sides if the right sides are finite.

## Main results

* `TopComb.ShatterHelly.finite_finrank_le_of_exact`: the linear algebra.
* `TopComb.ShatterHelly.betti_union_le_zero`, `TopComb.ShatterHelly.betti_union_le`,
  `TopComb.ShatterHelly.betti_inter_le`: the inequalities.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Module AlgebraicTopology

universe u

namespace TopComb.ShatterHelly

/-- In an exact sequence `A ⟶ B ⟶ C` of vector spaces with `A` and `C` finite-dimensional, `B` is
finite-dimensional and `dim B ≤ dim A + dim C`. -/
theorem finite_finrank_le_of_exact {K A B C : Type*} [Field K] [AddCommGroup A] [Module K A]
    [AddCommGroup B] [Module K B] [AddCommGroup C] [Module K C] {f : A →ₗ[K] B} {g : B →ₗ[K] C}
    (h : Function.Exact f g) [Module.Finite K A] [Module.Finite K C] :
    Module.Finite K B ∧ finrank K B ≤ finrank K A + finrank K C := by
  have h' : Function.Exact f g.rangeRestrict := h.rangeRestrict
  have : Module.Finite K B := Module.Finite.of_exact h' g.surjective_rangeRestrict
  refine ⟨this, ?_⟩
  have h1 := LinearMap.finrank_range_add_finrank_ker g
  have h2 : LinearMap.ker g = LinearMap.range f := LinearMap.exact_iff.1 h
  rw [h2] at h1
  have h3 := LinearMap.finrank_range_le f
  have h4 := Submodule.finrank_le (LinearMap.range g)
  omega

variable (K : Type u) [Field K] {X : Type u} [TopologicalSpace X]

/-- A subset of `U ∪ V`, as a subset of the subspace `U ∪ V`, is homeomorphic to itself. -/
def homeomorphPreimageUnion {U V s : Set X} (hs : s ⊆ U ∪ V) :
    ↥(Subtype.val ⁻¹' s : Set ↥(U ∪ V)) ≃ₜ ↥s where
  toFun p := ⟨p.1.1, p.2⟩
  invFun q := ⟨⟨q.1, hs q.2⟩, q.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The homology of a subset of `U ∪ V`, computed in the subspace `U ∪ V`. -/
def homologyEquivPreimage {U V s : Set X} (hs : s ⊆ U ∪ V) (n : ℕ) :
    fieldHomology K ↥(Subtype.val ⁻¹' s : Set ↥(U ∪ V)) n ≃ₗ[K] fieldHomology K s n :=
  (fieldHomologyIsoOfHomeomorph (homeomorphPreimageUnion hs) n).toLinearEquiv

variable {K}

theorem finite_biprod {M N : ModuleCat.{u} K} [Module.Finite K M] [Module.Finite K N] :
    Module.Finite K ↑(M ⊞ N) :=
  Module.Finite.equiv (ModuleCat.biprodIsoProd M N).toLinearEquiv.symm

variable {U V : Set X}

omit [TopologicalSpace X] in
/-- The open cover of `U ∪ V` by `U` and `V`. -/
theorem union_preimage_eq (U V : Set X) :
    (Subtype.val ⁻¹' U : Set ↥(U ∪ V)) ∪ Subtype.val ⁻¹' V = Set.univ := by
  ext ⟨x, hx⟩
  simpa using hx

/-- **Mayer–Vietoris in degree `0`.** `b_0(U ∪ V) ≤ b_0(U) + b_0(V)`. -/
theorem betti_union_le_zero (hU : IsOpen U) (hV : IsOpen V)
    [Module.Finite K (fieldHomology K U 0)] [Module.Finite K (fieldHomology K V 0)] :
    Module.Finite K (fieldHomology K ↥(U ∪ V) 0) ∧
      betti K ↥(U ∪ V) 0 ≤ betti K U 0 + betti K V 0 := by
  let Y := TopCat.of ↥(U ∪ V)
  let U' : Set Y := Subtype.val ⁻¹' U
  let V' : Set Y := Subtype.val ⁻¹' V
  have hU' : IsOpen U' := hU.preimage continuous_subtype_val
  have hV' : IsOpen V' := hV.preimage continuous_subtype_val
  have eU := homologyEquivPreimage K (Set.subset_union_left : U ⊆ U ∪ V) 0
  have eV := homologyEquivPreimage K (Set.subset_union_right : V ⊆ U ∪ V) 0
  have : Module.Finite K (fieldHomology K U' 0) := Module.Finite.equiv eU.symm
  have : Module.Finite K (fieldHomology K V' 0) := Module.Finite.equiv eV.symm
  have hsurj := (ModuleCat.epi_iff_surjective _).1
    (TopCat.epi_mayerVietorisFromBiprod_zero (ModuleCat.of K K) (U := U') (V := V')
      (union_preimage_eq U V))
  have : Module.Finite K ((TopCat.toSSet.obj (TopCat.of U')).homology (ModuleCat.of K K) 0 :
      ModuleCat.{u} K) :=
    inferInstanceAs (Module.Finite K (fieldHomology K U' 0))
  have : Module.Finite K ((TopCat.toSSet.obj (TopCat.of V')).homology (ModuleCat.of K K) 0 :
      ModuleCat.{u} K) :=
    inferInstanceAs (Module.Finite K (fieldHomology K V' 0))
  have hfin : Module.Finite K ↑((TopCat.toSSet.obj (TopCat.of U')).homology (ModuleCat.of K K) 0 ⊞
      (TopCat.toSSet.obj (TopCat.of V')).homology (ModuleCat.of K K) 0) := finite_biprod
  have h1 : Module.Finite K (fieldHomology K ↥(U ∪ V) 0) := Module.Finite.of_surjective _ hsurj
  refine ⟨h1, ?_⟩
  have h2 := LinearMap.finrank_range_le
    (SSet.mayerVietorisFromBiprod (ModuleCat.of K K)
      (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal U')))
      (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal V'))) 0).hom
  rw [LinearMap.range_eq_top.2 hsurj, finrank_top] at h2
  rw [ModuleCat.finrank_biprod] at h2
  refine h2.trans (le_of_eq ?_)
  change finrank K (fieldHomology K U' 0) + finrank K (fieldHomology K V' 0) = _
  rw [eU.finrank_eq, eV.finrank_eq]

/-- **Mayer–Vietoris for unions.** `b_{m+1}(U ∪ V) ≤ b_{m+1}(U) + b_{m+1}(V) + b_m(U ∩ V)`. -/
theorem betti_union_le (hU : IsOpen U) (hV : IsOpen V) (m : ℕ)
    [Module.Finite K (fieldHomology K U (m + 1))] [Module.Finite K (fieldHomology K V (m + 1))]
    [Module.Finite K (fieldHomology K ↥(U ∩ V) m)] :
    Module.Finite K (fieldHomology K ↥(U ∪ V) (m + 1)) ∧
      betti K ↥(U ∪ V) (m + 1) ≤ betti K U (m + 1) + betti K V (m + 1) + betti K ↥(U ∩ V) m := by
  let Y := TopCat.of ↥(U ∪ V)
  let U' : Set Y := Subtype.val ⁻¹' U
  let V' : Set Y := Subtype.val ⁻¹' V
  have hU' : IsOpen U' := hU.preimage continuous_subtype_val
  have hV' : IsOpen V' := hV.preimage continuous_subtype_val
  have eU := homologyEquivPreimage K (Set.subset_union_left : U ⊆ U ∪ V) (m + 1)
  have eV := homologyEquivPreimage K (Set.subset_union_right : V ⊆ U ∪ V) (m + 1)
  have eI := homologyEquivPreimage K
    ((Set.inter_subset_left).trans Set.subset_union_left : U ∩ V ⊆ U ∪ V) m
  have : Module.Finite K (fieldHomology K U' (m + 1)) := Module.Finite.equiv eU.symm
  have : Module.Finite K (fieldHomology K V' (m + 1)) := Module.Finite.equiv eV.symm
  have : Module.Finite K (fieldHomology K ↥(U' ∩ V') m) := Module.Finite.equiv eI.symm
  have : Module.Finite K ((TopCat.toSSet.obj (TopCat.of U')).homology (ModuleCat.of K K)
      (m + 1) :
      ModuleCat.{u} K) := inferInstanceAs (Module.Finite K (fieldHomology K U' (m + 1)))
  have : Module.Finite K ((TopCat.toSSet.obj (TopCat.of V')).homology (ModuleCat.of K K)
      (m + 1) :
      ModuleCat.{u} K) := inferInstanceAs (Module.Finite K (fieldHomology K V' (m + 1)))
  have : Module.Finite K ((TopCat.toSSet.obj (TopCat.of ↥(U' ∩ V'))).homology (ModuleCat.of K K)
      m :
      ModuleCat.{u} K) := inferInstanceAs (Module.Finite K (fieldHomology K ↥(U' ∩ V') m))
  have hfin : Module.Finite K
      ↑((TopCat.toSSet.obj (TopCat.of U')).homology (ModuleCat.of K K) (m + 1) ⊞
      (TopCat.toSSet.obj (TopCat.of V')).homology (ModuleCat.of K K) (m + 1)) := finite_biprod
  have hex := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
    (TopCat.mayerVietoris_exact₃ (ModuleCat.of K K) hU' hV' (U := U') (V := V')
      (union_preimage_eq U V) (m + 1) m)
  obtain ⟨h1, h2⟩ := finite_finrank_le_of_exact hex
  refine ⟨h1, h2.trans (le_of_eq ?_)⟩
  dsimp only
  rw [ModuleCat.finrank_biprod]
  change finrank K (fieldHomology K U' (m + 1)) + finrank K (fieldHomology K V' (m + 1)) +
    finrank K (fieldHomology K ↥(U' ∩ V') m) = _
  rw [eU.finrank_eq, eV.finrank_eq, show finrank K (fieldHomology K ↥(U' ∩ V') m) =
    finrank K (fieldHomology K ↥(U ∩ V) m) from eI.finrank_eq]

/-- **Mayer–Vietoris for intersections.** `b_m(U ∩ V) ≤ b_m(U) + b_m(V) + b_{m+1}(U ∪ V)`. -/
theorem betti_inter_le (hU : IsOpen U) (hV : IsOpen V) (m : ℕ)
    [Module.Finite K (fieldHomology K U m)] [Module.Finite K (fieldHomology K V m)]
    [Module.Finite K (fieldHomology K ↥(U ∪ V) (m + 1))] :
    Module.Finite K (fieldHomology K ↥(U ∩ V) m) ∧
      betti K ↥(U ∩ V) m ≤ betti K U m + betti K V m + betti K ↥(U ∪ V) (m + 1) := by
  let Y := TopCat.of ↥(U ∪ V)
  let U' : Set Y := Subtype.val ⁻¹' U
  let V' : Set Y := Subtype.val ⁻¹' V
  have hU' : IsOpen U' := hU.preimage continuous_subtype_val
  have hV' : IsOpen V' := hV.preimage continuous_subtype_val
  have eU := homologyEquivPreimage K (Set.subset_union_left : U ⊆ U ∪ V) m
  have eV := homologyEquivPreimage K (Set.subset_union_right : V ⊆ U ∪ V) m
  have eI := homologyEquivPreimage K
    ((Set.inter_subset_left).trans Set.subset_union_left : U ∩ V ⊆ U ∪ V) m
  have : Module.Finite K (fieldHomology K U' m) := Module.Finite.equiv eU.symm
  have : Module.Finite K (fieldHomology K V' m) := Module.Finite.equiv eV.symm
  have : Module.Finite K ((TopCat.toSSet.obj (TopCat.of U')).homology (ModuleCat.of K K) m :
      ModuleCat.{u} K) :=
    inferInstanceAs (Module.Finite K (fieldHomology K U' m))
  have : Module.Finite K ((TopCat.toSSet.obj (TopCat.of V')).homology (ModuleCat.of K K) m :
      ModuleCat.{u} K) :=
    inferInstanceAs (Module.Finite K (fieldHomology K V' m))
  have hfin : Module.Finite K
      ↑((TopCat.toSSet.obj (TopCat.of U')).homology (ModuleCat.of K K) m ⊞
      (TopCat.toSSet.obj (TopCat.of V')).homology (ModuleCat.of K K) m) := finite_biprod
  have hfinY : Module.Finite K
      ((TopCat.toSSet.obj Y).homology (ModuleCat.of K K) (m + 1) : ModuleCat.{u} K) :=
    inferInstanceAs (Module.Finite K (fieldHomology K ↥(U ∪ V) (m + 1)))
  have hex := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
    (TopCat.mayerVietoris_exact₁ (ModuleCat.of K K) hU' hV' (U := U') (V := V')
      (union_preimage_eq U V) (m + 1) m)
  obtain ⟨h1, h2⟩ := finite_finrank_le_of_exact hex
  have : Module.Finite K
      (fieldHomology K ↥(Subtype.val ⁻¹' (U ∩ V) : Set ↥(U ∪ V)) m) := h1
  have h1' : Module.Finite K (fieldHomology K ↥(U ∩ V) m) := Module.Finite.equiv eI
  refine ⟨h1', ?_⟩
  dsimp only at h2
  rw [ModuleCat.finrank_biprod] at h2
  change finrank K (fieldHomology K ↥(U' ∩ V') m) ≤ finrank K (fieldHomology K ↥(U ∪ V) (m + 1)) +
    (finrank K (fieldHomology K U' m) + finrank K (fieldHomology K V' m)) at h2
  rw [eU.finrank_eq, eV.finrank_eq, show finrank K (fieldHomology K ↥(U' ∩ V') m) =
    finrank K (fieldHomology K ↥(U ∩ V) m) from eI.finrank_eq] at h2
  change finrank K (fieldHomology K ↥(U ∩ V) m) ≤ finrank K (fieldHomology K U m) +
    finrank K (fieldHomology K V m) + finrank K (fieldHomology K ↥(U ∪ V) (m + 1))
  omega

end TopComb.ShatterHelly
