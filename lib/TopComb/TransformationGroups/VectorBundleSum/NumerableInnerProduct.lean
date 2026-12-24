module

public import TopComb.TransformationGroups.VectorBundleSum.InnerProduct
public import TopComb.TransformationGroups.VectorBundleSum.RepresentationMap
public import TauCeti.Topology.PartitionOfUnity.Shrink

/-!
# Invariant inner products on numerable equivariant vector bundles

Let `G` be a compact group such that the maps `G → G/H`, for closed subgroups `H`, have local
sections; compact Lie groups have this property. Let `𝕜` be `ℝ` or `ℂ`.

* `invariantInnerProductOfMaps`: a locally finite family of maps `T_j` from a `G`-vector bundle `E`
  to unitary representations, jointly injective on the fibres, defines the invariant inner product
  `⟨v, w⟩ = ∑ⱼ ⟨T_j v, T_j w⟩` on `E`.
* `IsNumerable.exists_representationMaps`: a numerable bundle has such a family.
* `IsNumerable.exists_invariantInnerProduct`: a numerable bundle has an invariant inner product
  (T. tom Dieck, *Transformation Groups*, Exercise I.(9.10.2)). The Haar integral enters through
  the invariant inner products on the representations of `G`.
* `IsNumerable.exists_section`: short exact sequences of `G`-vector bundles with numerable middle
  term split.
-/

@[expose] public section

noncomputable section

open Set Topology CategoryTheory Function
open Bundle (TotalSpace)
open TopComb.TwistedProduct (HasLocalSection)

namespace TopComb

universe u v w t

namespace EquivariantVectorBundle

variable {𝕜 : Type w} [RCLike 𝕜] {G : Type t} [Group G] [TopologicalSpace G] {X : Type u}
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]

section Family

variable {E : EquivariantVectorBundle.{u, v, w, t} 𝕜 G X} {ι : Type*} {W : ι → Type*}
  [∀ j, NormedAddCommGroup (W j)] [∀ j, InnerProductSpace 𝕜 (W j)]
  {ρ : ∀ j, ContRepresentation 𝕜 G (W j)} (T : ∀ j, E.RepresentationMap (ρ j))
  {S : ι → Set X} (hS : LocallyFinite S) (hT : ∀ j, ∀ x ∉ S j, (T j).app x = 0)

/-- The sesquilinear form `∑ⱼ ⟨T_j v, T_j w⟩` on the fibres. -/
def mapsForm (x : X) (v w : E.Fiber x) : 𝕜 :=
  ∑ᶠ j, inner 𝕜 ((T j).app x v) ((T j).app x w)

include hT in
omit [ContinuousSMul G X] in
theorem mapsForm_eq_sum (x : X) (v w : E.Fiber x) : mapsForm T x v w =
    ∑ j ∈ (hS.point_finite x).toFinset, inner 𝕜 ((T j).app x v) ((T j).app x w) := by
  refine finsum_eq_sum_of_support_subset _ fun j hj => ?_
  rw [Finite.coe_toFinset]
  by_contra h
  exact hj (by
    beta_reduce
    rw [hT j x h, LinearMap.zero_apply, inner_zero_left])

include hS hT in
omit [ContinuousSMul G X] in
/-- The form `∑ⱼ ⟨T_j v, T_j w⟩` vanishes on `(v, v)` only if all the vectors `T_j v` are zero. -/
theorem eq_zero_of_mapsForm {x : X} {v : E.Fiber x} (h : mapsForm T x v v = 0) (j : ι) :
    (T j).app x v = 0 := by
  by_cases hj : x ∈ S j
  · rw [mapsForm_eq_sum T hS hT] at h
    have h1 := congrArg RCLike.re h
    rw [map_sum, map_zero, Finset.sum_eq_zero_iff_of_nonneg fun _ _ => inner_self_nonneg] at h1
    exact (inner_self_eq_zero (𝕜 := 𝕜)).1 (by
      rw [← inner_self_ofReal_re, h1 j ((Finite.mem_toFinset _).2 hj), RCLike.ofReal_zero])
  · rw [hT j x hj, LinearMap.zero_apply]

/-- **Invariant inner products from maps to representations**: a locally finite family of maps
`T_j : E → W_j` to unitary representations which are jointly injective on the fibres defines the
invariant inner product `⟨v, w⟩ = ∑ⱼ ⟨T_j v, T_j w⟩`. -/
def invariantInnerProductOfMaps (hρ : ∀ j, ContRepresentation.IsUnitary (ρ j))
    (hinj : ∀ x (v : E.Fiber x), (∀ j, (T j).app x v = 0) → v = 0) : E.InvariantInnerProduct where
  core x :=
    { inner := mapsForm T x
      conj_inner_symm := fun v w => by
        simp only [mapsForm_eq_sum T hS hT, map_sum, inner_conj_symm]
      re_inner_nonneg := fun v => by
        simp only [mapsForm_eq_sum T hS hT, map_sum]
        exact Finset.sum_nonneg fun _ _ => inner_self_nonneg
      add_left := fun v v' w => by
        simp only [mapsForm_eq_sum T hS hT, map_add, inner_add_left, Finset.sum_add_distrib]
      smul_left := fun v w a => by
        simp only [mapsForm_eq_sum T hS hT, map_smul, inner_smul_left, Finset.mul_sum]
      definite := fun v h => hinj x v (eq_zero_of_mapsForm T hS hT h) }
  continuous_core := by
    refine continuous_finsum (f := fun j (e : (E.whitneySum E).Total) =>
      inner 𝕜 ((T j).toFun (E.sumFst E e)) ((T j).toFun (E.sumSnd E e))) (fun j => ?_) ?_
    · exact ((T j).continuous_toFun.comp (E.continuous_sumFst E)).inner
        ((T j).continuous_toFun.comp (E.continuous_sumSnd E))
    · refine (hS.preimage_continuous (E.whitneySum E).continuous_proj).subset fun j e he => ?_
      by_contra h
      refine he ?_
      have h1 : (T j).toFun (E.sumFst E e) = 0 := LinearMap.congr_fun (hT j e.proj h) _
      beta_reduce
      rw [h1, inner_zero_left]
  inner_smul g e := by
    refine finsum_congr fun j => ?_
    have h1 := (T j).map_smul g (E.sumFst E e)
    have h2 := (T j).map_smul g (E.sumSnd E e)
    rw [← sumFst_smul] at h1
    rw [← sumSnd_smul] at h2
    exact (congrArg₂ (inner 𝕜) h1 h2).trans ((hρ j).inner_map_map g _ _)

end Family

/-- **Invariant inner products on trivial bundles** and their subbundles: a fibrewise injective map
from `E` to a unitary representation defines an invariant inner product on `E`. -/
def RepresentationMap.IsFibrewiseInjective.invariantInnerProduct
    {E : EquivariantVectorBundle.{u, v, w, t} 𝕜 G X} {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace 𝕜 W] {ρ : ContRepresentation 𝕜 G W} {T : E.RepresentationMap ρ}
    (hT : T.IsFibrewiseInjective) (hρ : ContRepresentation.IsUnitary ρ) :
    E.InvariantInnerProduct :=
  invariantInnerProductOfMaps (fun _ : Unit => T) (S := fun _ => univ) (locallyFinite_of_finite _)
    (fun _ _ h => absurd (mem_univ _) h) (fun _ => hρ) fun x _ h =>
      hT x ((h ()).trans (map_zero _).symm)

variable [IsTopologicalGroup G] [T2Space G] [CompactSpace G]

/-- An invariant partition of unity which is subordinate, in the sense of the open supports, to an
open covering by `G`-sets over which `E` is trivial, defines a locally finite family of maps from
`E` to unitary representations which is jointly injective on the fibres. -/
theorem exists_representationMaps_of_partition (hG : ∀ H : Subgroup G, IsClosed (H : Set G) →
      HasLocalSection H) {E : EquivariantVectorBundle.{u, v, w, t} 𝕜 G X} {J : Type*}
    {U : J → SubMulAction G X} (s : PartitionOfUnity J X) (hU : ∀ j, IsOpen (U j : Set X))
    (hs : ∀ j, support (s j) ⊆ U j) (hinv : ∀ j (g : G) (x : X), s j (g • x) = s j x)
    (hE : ∀ j, E.IsTrivialOver (U j)) :
    ∃ (n : J → ℕ) (ρ : ∀ j, ContRepresentation 𝕜 G (EuclideanSpace 𝕜 (Fin (n j))))
      (T : ∀ j, E.RepresentationMap (ρ j)), (∀ j, Continuous (ρ j)) ∧
        (∀ j, ContRepresentation.IsUnitary (ρ j)) ∧
        (∀ j, ∀ x ∉ support (s j), (T j).app x = 0) ∧
        ∀ x (v : E.Fiber x), (∀ j, (T j).app x v = 0) → v = 0 := by
  choose n ρ T hρ hu hT using fun j => (hE j).exists_representationMap hG
  have hsub : ∀ j, tsupport (s.shrink j) ⊆ U j := fun j =>
    (s.tsupport_shrink_subset_support j).trans (hs j)
  have hinv' : ∀ j (g : G) (x : X), s.shrink j (g • x) = s.shrink j x := fun j g x => by
    simp only [PartitionOfUnity.shrink_apply, hinv]
  refine ⟨n, ρ, fun j => (T j).cutoff (hU j) (s.shrink j) (hsub j) (hinv' j), hρ, hu,
    fun j x hx => LinearMap.ext fun v => ?_, fun x v hv => ?_⟩
  · refine (T j).cutoff_eq_zero (hU j) _ (hsub j) (hinv' j) ⟨x, v⟩ ?_
    by_contra h
    exact hx (s.support_shrink_subset j h)
  · obtain ⟨j, hj⟩ := s.shrink.exists_pos (mem_univ x)
    exact (hT j).cutoff_injective (hU j) (s.shrink j) (hsub j) (hinv' j) hj.ne'
      ((hv j).trans (map_zero _).symm)

/-- **Exercise I.(9.10.2)** of tom Dieck, *Transformation Groups*, first half: a numerable
`G`-vector bundle has an invariant inner product. Here `G` is a compact group such that the maps
`G → G/H`, `H` a closed subgroup, have local sections; compact Lie groups have this property. -/
theorem IsNumerable.exists_invariantInnerProduct {E : EquivariantVectorBundle.{u, v, w, t} 𝕜 G X}
    (hE : E.IsNumerable) (hG : ∀ H : Subgroup G, IsClosed (H : Set G) → HasLocalSection H) :
    Nonempty E.InvariantInnerProduct := by
  obtain ⟨J, U, s, hU, hs, hinv, ht⟩ := hE
  obtain ⟨n, ρ, T, -, hu, hT, hinj⟩ :=
    exists_representationMaps_of_partition hG s hU hs hinv ht
  exact ⟨invariantInnerProductOfMaps T s.locallyFinite hT hu hinj⟩

/-- **Exercise I.(9.10.2)** of tom Dieck, *Transformation Groups*, second half: a short exact
sequence `0 → E' → E → E'' → 0` of `G`-vector bundles with `E` numerable splits: there are a right
inverse `r` of `q : E → E''` and the isomorphism `(i, r) : E' ⊕ E'' ≅ E`. -/
theorem IsNumerable.exists_section {E E' E'' : EquivariantVectorBundle.{u, v, w, t} 𝕜 G X}
    (hE : E.IsNumerable) (hG : ∀ H : Subgroup G, IsClosed (H : Set G) → HasLocalSection H)
    (i : E' ⟶ E) (hi : ∀ x, Function.Injective (fiberMap i x)) (q : E ⟶ E'')
    (hq : ∀ x, Surjective (fiberMap q x))
    (hiq : ∀ x, LinearMap.range (fiberMap i x) = LinearMap.ker (fiberMap q x)) :
    ∃ (r : E'' ⟶ E) (φ : E'.whitneySum E'' ≅ E), r ≫ q = 𝟙 E'' ∧
      ∀ x (p : E'.Fiber x × E''.Fiber x),
        fiberMap φ.hom x p = fiberMap i x p.1 + fiberMap r x p.2 := by
  obtain ⟨m⟩ := hE.exists_invariantInnerProduct hG
  exact m.exists_section i hi q hq hiq

end EquivariantVectorBundle

end TopComb
