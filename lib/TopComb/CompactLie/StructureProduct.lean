module

public import TopComb.CompactLie.StructureSubgroup
public import Mathlib.GroupTheory.NoncommCoprod
public import Mathlib.GroupTheory.NoncommPiCoprod

/-!
# Products of commuting subgroups of a compact Lie group

Let `G` be a compact connected Lie group, `T` a closed central subgroup and `S i` (`i` in a finite
index type) closed subgroups which commute pairwise, such that the Lie algebras of `T` and of the
`S i` generate the Lie algebra of `G` and each `S i` meets the centre of `G` in a finite set. Then
multiplication `T × ∏ S i → G` is a surjective continuous homomorphism with finite central kernel
`K`, and it induces an isomorphism of topological groups `(T × ∏ S i) / K ≅ G`. This is the
last step of the structure theorem (Bredon, *Introduction to Compact Transformation Groups*,
Theorem 0.6.9, p. 30).

## Main results

* `TopComb.CompactLieStructure.productHom`: the multiplication homomorphism.
* `TopComb.CompactLieStructure.surjective_productHom`, `finite_ker_productHom`,
  `ker_productHom_le_center`, `productQuotientEquiv`.
* `TopComb.CompactLieStructure.finite_of_lieSubalgebraOfSubgroup_eq_bot`: a closed subgroup of a
  compact Lie group with Lie algebra `0` is finite.
-/

@[expose] public section

noncomputable section

open Set Topology Filter TauCeti TauCeti.Lie
open scoped ContDiff Manifold

namespace TopComb.CompactLieStructure

section Product

variable {G : Type*} [Group G] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The multiplication homomorphism** `T × ∏ S i → G`, `(t, s) ↦ t ∏ s i`, for a central
subgroup `T` and pairwise commuting subgroups `S i`. -/
def productHom (T : Subgroup G) (S : ι → Subgroup G) (hT : T ≤ Subgroup.center G)
    (hS : Pairwise fun i j ↦ ∀ a ∈ S i, ∀ b ∈ S j, Commute a b) :
    T × (∀ i, S i) →* G :=
  MonoidHom.noncommCoprod T.subtype
    (MonoidHom.noncommPiCoprod (fun i ↦ (S i).subtype) fun _ _ hij x y ↦ hS hij _ x.2 _ y.2)
    fun t _ ↦ ((Subgroup.mem_center_iff.1 (hT t.2) _).symm)

variable {T : Subgroup G} {S : ι → Subgroup G} {hT : T ≤ Subgroup.center G}
  {hS : Pairwise fun i j ↦ ∀ a ∈ S i, ∀ b ∈ S j, Commute a b}

omit [DecidableEq ι] in
theorem productHom_apply (x : T × (∀ i, S i)) :
    productHom T S hT hS x = (x.1 : G) *
      (MonoidHom.noncommPiCoprod (fun i ↦ (S i).subtype)
        (fun _ _ hij x y ↦ hS hij _ x.2 _ y.2) x.2) := rfl

omit [DecidableEq ι] in
theorem productHom_apply_eq_noncommProd (x : T × (∀ i, S i)) :
    productHom T S hT hS x = (x.1 : G) * Finset.univ.noncommProd (fun i ↦ ((x.2 i : S i) : G))
      (fun i _ j _ hij ↦ hS hij _ (x.2 i).2 _ (x.2 j).2) := rfl

omit [DecidableEq ι] in
/-- On `T` the multiplication homomorphism is the inclusion. -/
@[simp]
theorem productHom_fst (t : T) : productHom T S hT hS (t, 1) = t := by
  simp [productHom_apply]

/-- On the factor `S i` the multiplication homomorphism is the inclusion. -/
@[simp]
theorem productHom_mulSingle (i : ι) (g : S i) :
    productHom T S hT hS (1, Pi.mulSingle i g) = g := by
  have := MonoidHom.noncommPiCoprod_mulSingle (ϕ := fun i ↦ (S i).subtype)
    (hcomm := fun _ _ hij x y ↦ hS hij _ x.2 _ y.2) i g
  rw [productHom_apply]
  simpa using this

omit [DecidableEq ι] in
/-- The multiplication homomorphism is continuous. -/
theorem continuous_productHom [TopologicalSpace G] [IsTopologicalGroup G] :
    Continuous (productHom T S hT hS) := by
  classical
  let l := (Finset.univ : Finset ι).toList
  have h : ∀ x : T × (∀ i, S i), productHom T S hT hS x =
      (x.1 : G) * (l.map fun i ↦ ((x.2 i : S i) : G)).prod := by
    intro x
    rw [productHom_apply_eq_noncommProd]
    congr 1
    have hc : (l.toFinset : Set ι).Pairwise
        (Function.onFun Commute fun i ↦ ((x.2 i : S i) : G)) :=
      fun i _ j _ hij ↦ hS hij _ (x.2 i).2 _ (x.2 j).2
    rw [← Finset.noncommProd_toFinset l (fun i ↦ ((x.2 i : S i) : G)) hc (Finset.nodup_toList _)]
    congr 1
    exact (Finset.toList_toFinset _).symm
  simp_rw [show ⇑(productHom T S hT hS) = _ from funext h]
  refine (continuous_subtype_val.comp continuous_fst).mul (continuous_list_prod _ fun i _ ↦ ?_)
  exact continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd)

/-- **The kernel lies in the centre.** If the multiplication homomorphism is surjective, every
component of an element of its kernel is central in `G`. -/
theorem mem_center_of_mem_ker (hsurj : Function.Surjective (productHom T S hT hS))
    {x : T × (∀ i, S i)} (hx : x ∈ (productHom T S hT hS).ker) (i : ι) :
    ((x.2 i : S i) : G) ∈ Subgroup.center G := by
  set φ := productHom T S hT hS
  -- `s i` commutes with `S i`.
  have hii : ∀ c ∈ S i, Commute ((x.2 i : S i) : G) c := by
    intro c hc
    let y : T × (∀ i, S i) := (1, Pi.mulSingle i (x.2 i))
    let w : T × (∀ i, S i) := (x.1, Function.update x.2 i 1)
    have hw : w = x * y⁻¹ := by
      ext j
      · simp [w, y]
      · by_cases hj : j = i
        · subst hj; simp [w, y]
        · simp [w, y, hj]
    have hφw : φ w = ((x.2 i : S i) : G)⁻¹ := by
      rw [hw, map_mul, map_inv, MonoidHom.mem_ker.1 hx, one_mul]
      exact congrArg _ (productHom_mulSingle i (x.2 i))
    have hcomm : Commute w (1, Pi.mulSingle i ⟨c, hc⟩) := by
      ext j
      · simp [w]
      · by_cases hj : j = i
        · subst hj; simp [w]
        · simp [w, hj]
    have := hcomm.map φ
    rw [hφw, productHom_mulSingle] at this
    simpa using this.inv_left
  have hcen : ∀ y : T × (∀ i, S i), φ y ∈ Subgroup.centralizer {((x.2 i : S i) : G)} := by
    intro y
    rw [productHom_apply_eq_noncommProd]
    refine Subgroup.mul_mem _ ?_ (Subgroup.noncommProd_mem _ _ fun j _ ↦ ?_)
    · rw [Subgroup.mem_centralizer_singleton_iff]
      exact (Subgroup.mem_center_iff.1 (hT y.1.2) _).symm
    · rw [Subgroup.mem_centralizer_singleton_iff]
      by_cases hj : j = i
      · subst hj
        exact (hii _ (y.2 j).2).symm
      · exact (hS (Ne.symm hj) _ (x.2 i).2 _ (y.2 j).2).symm
  rw [Subgroup.mem_center_iff]
  intro g
  obtain ⟨y, rfl⟩ := hsurj g
  exact Subgroup.mem_centralizer_singleton_iff.1 (hcen y)

/-- **The kernel is central** in `T × ∏ S i`, when the multiplication homomorphism is
surjective. -/
theorem ker_productHom_le_center (hsurj : Function.Surjective (productHom T S hT hS)) :
    (productHom T S hT hS).ker ≤ Subgroup.center (T × (∀ i, S i)) := by
  intro x hx
  rw [Subgroup.mem_center_iff]
  intro y
  ext j
  · exact Subgroup.mem_center_iff.1 (hT x.1.2) _
  · exact Subgroup.mem_center_iff.1 (mem_center_of_mem_ker hsurj hx j) _

/-- **The kernel is finite** when the multiplication homomorphism is surjective and each `S i`
meets the centre of `G` in a finite set. -/
theorem finite_ker_productHom (hsurj : Function.Surjective (productHom T S hT hS))
    (hfin : ∀ i, ((S i : Set G) ∩ Subgroup.center G).Finite) :
    ((productHom T S hT hS).ker : Set (T × (∀ i, S i))).Finite := by
  set φ := productHom T S hT hS
  let f : T × (∀ i, S i) → (ι → G) := fun x i ↦ ((x.2 i : S i) : G)
  refine Set.Finite.of_finite_image (f := f) ((Set.Finite.pi hfin).subset ?_) ?_
  · rintro _ ⟨x, hx, rfl⟩ i -
    exact ⟨(x.2 i).2, mem_center_of_mem_ker hsurj hx i⟩
  · intro x hx x' hx' hxx'
    have h2 : x.2 = x'.2 := funext fun i ↦ Subtype.ext (congrFun hxx' i)
    have h1 : (x.1 : G) = x'.1 := by
      have h := (MonoidHom.mem_ker.1 hx).trans (MonoidHom.mem_ker.1 hx').symm
      rw [productHom_apply, productHom_apply, h2] at h
      exact mul_right_cancel h
    exact Prod.ext (Subtype.ext h1) h2

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]

/-- **The induced isomorphism** `(T × ∏ S i) / K ≅ G` of topological groups, for closed `T` and
`S i` and a surjective multiplication homomorphism with kernel `K`. -/
def productQuotientEquiv (hTc : IsClosed (T : Set G)) (hSc : ∀ i, IsClosed (S i : Set G))
    (hsurj : Function.Surjective (productHom T S hT hS)) :
    ((T × (∀ i, S i)) ⧸ (productHom T S hT hS).ker) ≃ₜ* G :=
  have : CompactSpace T := isCompact_iff_compactSpace.1 hTc.isCompact
  have : ∀ i, CompactSpace (S i) := fun i ↦ isCompact_iff_compactSpace.1 (hSc i).isCompact
  let e := QuotientGroup.quotientKerEquivOfSurjective _ hsurj
  have hc : Continuous e :=
    (QuotientGroup.isQuotientMap_mk _).continuous_iff.2
      (continuous_productHom (hT := hT) (hS := hS))
  { e with
    continuous_toFun := hc
    continuous_invFun := (hc.homeoOfEquivCompactToT2 (f := e.toEquiv)).symm.continuous }

omit [DecidableEq ι] in
theorem productQuotientEquiv_mk (hTc : IsClosed (T : Set G)) (hSc : ∀ i, IsClosed (S i : Set G))
    (hsurj : Function.Surjective (productHom T S hT hS)) (x : T × (∀ i, S i)) :
    productQuotientEquiv hTc hSc hsurj (QuotientGroup.mk x) = productHom T S hT hS x :=
  rfl

end Product

section LieGroup

attribute [local instance] finiteDimensional_lieAlgebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Hm : Type*} [TopologicalSpace Hm]
  {I : ModelWithCorners ℝ E Hm} {G : Type*} [TopologicalSpace G] [ChartedSpace Hm G] [Group G]
  [FiniteDimensional ℝ E] [LieGroup I ∞ G] [T2Space G]

include I in
/-- **Closed subgroups with Lie algebra `0` are finite** in a compact Lie group. -/
theorem finite_of_lieSubalgebraOfSubgroup_eq_bot [CompactSpace G] {K : Subgroup G}
    (hK : IsClosed (K : Set G)) (h : lieSubalgebraOfSubgroup (I := I) K = ⊥) :
    (K : Set G).Finite :=
  hK.isCompact.finite (isDiscrete_iff_discreteTopology.2
    ((discreteTopology_iff_lieSubalgebraOfSubgroup_eq_bot hK).2 h))

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {T : Subgroup G} {S : ι → Subgroup G}
  {hT : T ≤ Subgroup.center G} {hS : Pairwise fun i j ↦ ∀ a ∈ S i, ∀ b ∈ S j, Commute a b}

include I in
/-- **The multiplication homomorphism is onto** when `T` and the `S i` are closed and their Lie
algebras generate the Lie algebra of the compact connected group `G`. -/
theorem surjective_productHom [IsTopologicalGroup G] [CompactSpace G] [ConnectedSpace G]
    (hTc : IsClosed (T : Set G)) (hSc : ∀ i, IsClosed (S i : Set G))
    (hgen : ∀ L : LieSubalgebra ℝ (LeftInvariantDerivation I G),
      lieSubalgebraOfSubgroup (I := I) T ≤ L →
        (∀ i, lieSubalgebraOfSubgroup (I := I) (S i) ≤ L) → L = ⊤) :
    Function.Surjective (productHom T S hT hS) := by
  have : CompactSpace T := isCompact_iff_compactSpace.1 hTc.isCompact
  have : ∀ i, CompactSpace (S i) := fun i ↦ isCompact_iff_compactSpace.1 (hSc i).isCompact
  set φ := productHom T S hT hS
  have hHc : IsClosed (φ.range : Set G) := by
    rw [MonoidHom.coe_range]
    exact (isCompact_range continuous_productHom).isClosed
  have hLie : lieSubalgebraOfSubgroup (I := I) φ.range = ⊤ := by
    apply hgen
    · apply lieSubalgebraOfSubgroup_mono
      intro t ht
      exact ⟨(⟨t, ht⟩, 1), productHom_fst _⟩
    · intro i
      apply lieSubalgebraOfSubgroup_mono
      intro g hg
      exact ⟨(1, Pi.mulSingle i ⟨g, hg⟩), productHom_mulSingle _ _⟩
  rw [← MonoidHom.range_eq_top, eq_top_iff]
  refine le_of_lieSubalgebraOfSubgroup_le (I := I) (by simp) (by simpa using isPreconnected_univ)
    hHc ?_
  rw [lieSubalgebraOfSubgroup_top, hLie]

end LieGroup

end TopComb.CompactLieStructure
