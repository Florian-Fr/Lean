module

public import TopComb.Cech.ProVanishing
public import TopComb.Cech.FixedCohomology
public import TopComb.Cech.SubgroupTransfer

@[expose] public section

/-!
# Čech cohomology of unions of fixed point sets

Let a finite group `Q` act on a paracompact Hausdorff space `Y` that is the union of the fixed
point sets `Y^{H j}` of finitely many subgroups `H j`, with `H j ⊔ H j' = Q` for `j ≠ j'` (so that
two of the pieces meet in `Y^Q`). If `Ȟⁱ(Y^{H j}, A^{H j}) = 0` and `Ȟⁱ(Y^Q, A^Q) = 0` for
`i ≤ N`, then `Ȟⁱ(Y, A) = 0` for `i ≤ N` (`Cech.subsingleton_cohomology_of_iUnion_fixedPoints`).
This is the Čech form of the Mayer–Vietoris step in the proof of Theorem III.5.5 (Bredon,
*Introduction to Compact Transformation Groups*, p. 132), used in the proof of Theorem III.7.13
(p. 146).

* `Cech.NerveSystem.nerve A`: the nerve pairs `(K(𝒰), K(𝒰|A))` over the `Q`-coverings.
* `Cech.NerveSystem.proZero_restrict_fixedPoints`: by Theorem III.6.6 for a subgroup `H`, the
  vanishing of `Ȟⁿ(Y^H, A^H)` means that every class of `Hⁿ(K(𝒰)^H, K(𝒰|A)^H)` is killed by some
  equivariant refinement projection.
* `Cech.NerveSystem.subsingleton_cohomology_of_proZero`: conversely, eventual vanishing of the
  nerve pairs gives `Ȟⁿ(Y, A) = 0`.

The faces of `K(𝒰)` lie in the fixed subcomplexes `K(𝒰)^{H j}` (a member of `𝒰` containing a
point fixed by `H j` is invariant under `H j`), and a vertex fixed by `H j` and `H j'` is fixed by
`Q`; so `Cech.NerveSystem.proZero_of_iUnion` applies.
-/

noncomputable section

open CategoryTheory Limits MulAction

namespace TopComb.Cech

open Smith GCovering PreAbstractSimplicialComplex

universe u v

attribute [local instance 1100] LinearOrder.toDecidableEq

variable {Q : Type*} [Group Q] {Y : Type u} [TopologicalSpace Y] [MulAction Q Y]

namespace NerveSystem

variable (Q) in
/-- **The nerve pairs** `(K(𝒰), K(𝒰|A))` over the `Q`-coverings `𝒰` of `Y`, with the maps of
the equivariant refinement projections. -/
def nerve (A : Set Y) : NerveSystem Q Y where
  V 𝒰 := 𝒰.Vertex
  K 𝒰 := 𝒰.nerve
  L 𝒰 := 𝒰.subnerve .rel A
  map hp := IsProjectionAlong.simplicialMap (f := id) hp.1
  map_L hp _ hs := IsProjectionAlong.image_mem_subnerve (f := id) hp.1 subset_rfl hs
  map_comp _ _ _ := rfl

/-- The vertices fixed by a subgroup are preserved by the equivariant refinement projections. -/
theorem isStable_fixedPoints (A : Set Y) (H : Subgroup Q) :
    (nerve Q A).IsStable fun 𝒰 => fixedPoints H 𝒰.Vertex :=
  fun _ _ p hp V hV h => (hp.2 h V).symm.trans (congrArg p (hV h))

variable {R : Type v} [CommRing R] {M : ModuleCat.{max u v} R} {n : ℕ}

/-- **Theorem III.6.6 as eventual vanishing**: if `Ȟⁿ(Y^H, A^H; M) = 0` for a subgroup `H`, then
every class of `Hⁿ(K(𝒰)^H, K(𝒰|A)^H; M)` is killed by some equivariant refinement projection
(Bredon, *Introduction to Compact Transformation Groups*, Theorem III.6.6, p. 140, for the
subgroup `H`; the `Q`-coverings are cofinal among the `H`-coverings). -/
theorem proZero_restrict_fixedPoints [Finite Q] [ContinuousConstSMul Q Y] [ParacompactSpace Y]
    [T2Space Y] {A : Set Y} (hA : IsClosed A) (H : Subgroup Q)
    (h : Subsingleton (cohomology PUnit.{1} ↥(fixedPoints H Y) (Subtype.val ⁻¹' A) M n)) :
    ((nerve Q A).restrict _ (isStable_fixedPoints A H)).ProZero M n := by
  intro 𝒰 x
  -- the fixed complex of `𝒰` as an `H`-covering
  let θ : ∀ 𝒱 : GCovering Q Y, SimplicialMap
      (fixedComplex H (𝒱.restrict H).nerve).toPreAbstractSimplicialComplex
      (𝒱.nerve.restrict (fixedPoints H 𝒱.Vertex)).toPreAbstractSimplicialComplex :=
    fun 𝒱 => restrictMap (isProjection_unrestrictVertex H 𝒱).simplicialMap fun V hV g =>
      (unrestrictVertex_smul g V).symm.trans (congrArg unrestrictVertex (hV g))
  let θ' : ∀ 𝒱 : GCovering Q Y, SimplicialMap
      (𝒱.nerve.restrict (fixedPoints H 𝒱.Vertex)).toPreAbstractSimplicialComplex
      (fixedComplex H (𝒱.restrict H).nerve).toPreAbstractSimplicialComplex :=
    fun 𝒱 => restrictMap (isProjection_restrictVertex H 𝒱).simplicialMap fun V hV g =>
      (restrictVertex_smul g V).symm.trans (congrArg restrictVertex (hV g))
  have hθ : ∀ 𝒱 : GCovering Q Y, ∀ ⦃s⦄, s ∈ preFixedComplex H ((𝒱.restrict H).subnerve .rel A) →
      s.image (θ 𝒱) ∈ (𝒱.subnerve .rel A).restrict (fixedPoints H 𝒱.Vertex) := fun 𝒱 =>
    restrictMap_mapsTo _ _ fun _ hs =>
      IsProjectionAlong.image_mem_subnerve (f := id) (p := unrestrictVertex)
        (isProjection_unrestrictVertex H 𝒱)
        subset_rfl hs
  have hθ' : ∀ 𝒱 : GCovering Q Y, ∀ ⦃s⦄, s ∈ (𝒱.subnerve .rel A).restrict (fixedPoints H 𝒱.Vertex) →
      s.image (θ' 𝒱) ∈ preFixedComplex H ((𝒱.restrict H).subnerve .rel A) := fun 𝒱 =>
    restrictMap_mapsTo _ _ fun _ hs =>
      IsProjectionAlong.image_mem_subnerve (f := id) (p := restrictVertex)
        (isProjection_restrictVertex H 𝒱)
        subset_rfl hs
  have hinj : ∀ 𝒱 : GCovering Q Y, Function.Injective
      (Smith.cohomologyMap (relChainComplexMap R (θ 𝒱) (hθ 𝒱)) M n).hom := fun 𝒱 a b hab => by
    have e := congrArg (Smith.cohomologyMap (relChainComplexMap R (θ' 𝒱) (hθ' 𝒱)) M n).hom hab
    rwa [← ModuleCat.comp_apply, ← ModuleCat.comp_apply, cohomologyMap_relChainComplexMap_comp
      (θ' 𝒱) (hθ' 𝒱) (θ 𝒱) (hθ 𝒱) (SimplicialMap.id _) (image_id_mem le_rfl)
      (fun _ => by rw [SimplicialMap.id_apply]; rfl), cohomologyMap_relChainComplexMap_id _ _
      (fun _ => SimplicialMap.id_apply _)] at e
  -- the class dies in the colimit, hence at some `H`-covering
  set y := (Smith.cohomologyMap (relChainComplexMap R (θ 𝒰) (hθ 𝒰)) M n).hom x
  have hy : (colimit.ι (fixedCohomologyDiagram H Y .rel A M n) (𝒰.restrict H)).hom y = 0 := by
    apply (fixedPointsCohomologyIso A M n hA).toLinearEquiv.injective
    rw [map_zero]
    exact Subsingleton.elim _ _
  obtain ⟨𝒱', f, hf⟩ := exists_map_eq_zero_of_ι_eq_zero _ hy
  obtain ⟨𝒲, -, -, href, -⟩ :=
    exists_regular_refinement (G := Q) (ofSets 𝒱'.sets 𝒱'.isOpen 𝒱'.sUnion_eq)
  have h𝒲' : (𝒲.restrict H).Refines 𝒱' := href
  have h𝒲 : 𝒲.Refines 𝒰 := h𝒲'.trans (leOfHom f)
  have hp := h𝒲.isEquivProjection
  refine ⟨𝒲, _, hp, hinj 𝒲 ?_⟩
  -- the map of the `H`-coverings
  let p' : (𝒲.restrict H).Vertex → (𝒰.restrict H).Vertex :=
    fun V => restrictVertex (h𝒲.projection (unrestrictVertex V))
  have hp' : IsProjection (𝒲.restrict H) (𝒰.restrict H) p' := fun V => hp.1 (unrestrictVertex V)
  have hpe' : ∀ (g : H) V, p' (g • V) = g • p' V := fun g V => by
    change restrictVertex (h𝒲.projection ((g : Q) • unrestrictVertex V)) = _
    rw [hp.2]
    rfl
  have hz : (hp'.fixedCohomologyMap .rel hpe' A M n).hom y = 0 := by
    rw [← fixedCohomologyDiagram_map (f ≫ homOfLE h𝒲') hp' hpe', Functor.map_comp]
    change ((fixedCohomologyDiagram H Y .rel A M n).map (homOfLE h𝒲')).hom
      (((fixedCohomologyDiagram H Y .rel A M n).map f).hom y) = 0
    rw [hf]
    exact map_zero _
  have key : (Smith.cohomologyMap (relChainComplexMap R (θ 𝒲) (hθ 𝒲)) M n).hom
      ((((nerve Q A).restrict _ (isStable_fixedPoints A H)).cohMap M n hp).hom x) =
        (hp'.fixedCohomologyMap .rel hpe' A M n).hom y :=
    cohomologyMap_relChainComplexMap_comm_apply (θ 𝒲) (hθ 𝒲) _ _ _ _ (θ 𝒰) (hθ 𝒰)
      (fun _ => rfl) M n x
  exact key.trans (hz.trans (map_zero _).symm)

/-- **Eventual vanishing of the nerve pairs gives the vanishing of Čech cohomology**: if every
class of `Hⁿ(K(𝒰), K(𝒰|A); M)` is killed by some equivariant refinement projection, then
`Ȟⁿ(Y, A; M) = 0`. -/
theorem subsingleton_cohomology_of_proZero [Finite Q] [ContinuousConstSMul Q Y]
    [ParacompactSpace Y] [T2Space Y] {A : Set Y} (h : (nerve Q A).ProZero M n) :
    Subsingleton (cohomology PUnit.{1} Y A M n) := by
  have hz : IsZero (cohomology Q Y A M n) := by
    refine (IsZero.iff_id_eq_zero _).mpr (cohomology_hom_ext fun 𝒰 => ?_)
    rw [Category.comp_id, Limits.comp_zero]
    refine ModuleCat.hom_ext (LinearMap.ext fun y => ?_)
    obtain ⟨𝒱, p, hp, hy⟩ := h 𝒰 y
    have hq := (inf_refines_left 𝒱 𝒰).isEquivProjection
    rw [← IsProjection.cohomologyMap_comp_toCohomology (inf_refines_right 𝒱 𝒰) (hp.comp hq).1,
      IsProjection.cohomologyMap_comp]
    change (toCohomology .rel A M n (𝒱.inf 𝒰)).hom ((hq.1.cohomologyMap .rel A M n).hom
      ((hp.1.cohomologyMap .rel A M n).hom y)) = 0
    rw [show (hp.1.cohomologyMap .rel A M n).hom y = 0 from hy, map_zero, map_zero]
  exact ModuleCat.subsingleton_of_isZero
    (hz.of_iso (cohomologyIsoCovering (G := Q) .rel A M n).symm)

end NerveSystem

/-- **The members of a face meeting a fixed point set**: if the members of a face of `K(𝒰)` have
a common point fixed by `H`, they are invariant under `H`. -/
theorem GCovering.mem_fixedPoints_of_mem_iInter {H : Subgroup Q} {𝒰 : GCovering Q Y}
    {s : Finset 𝒰.Vertex} {y : Y} (hy : y ∈ ⋂ V ∈ s, V.val) (hyH : y ∈ fixedPoints H Y) :
    ∀ V ∈ s, V ∈ fixedPoints H 𝒰.Vertex := fun V hV g =>
  Vertex.ext (GCovering.smul_eq_of_mem_fixedPoints (𝒱 := 𝒰.restrict H) V.mem
    (Set.mem_iInter₂.mp hy V hV) hyH g)

/-- A point fixed by `H` and by `H'` is fixed by `Q` when `H ⊔ H' = Q`. -/
theorem mem_fixedPoints_top_of_sup_eq_top {α : Type*} [MulAction Q α] {H H' : Subgroup Q}
    (hHH' : H ⊔ H' = ⊤) {a : α} (ha : a ∈ fixedPoints H α) (ha' : a ∈ fixedPoints H' α) :
    a ∈ fixedPoints (⊤ : Subgroup Q) α := by
  have hle : H ⊔ H' ≤ stabilizer Q a := sup_le (fun h hh => ha ⟨h, hh⟩) fun h hh => ha' ⟨h, hh⟩
  rw [hHH'] at hle
  exact fun g => hle g.2

variable {R : Type v} [CommRing R] {M : ModuleCat.{max u v} R}

/-- **Čech cohomology of a union of fixed point sets** (the Mayer–Vietoris step in the proof of
Theorem III.5.5, Bredon, *Introduction to Compact Transformation Groups*, p. 132, in Čech
cohomology): let a finite group `Q` act on a paracompact Hausdorff space `Y`, let `A ⊆ Y` be
closed, and let `Y` be the union of the fixed point sets of finitely many subgroups `H j` with
`H j ⊔ H j' = Q` for `j ≠ j'`. If `Ȟᵏ(Y^Q, A^Q; M) = 0` and `Ȟᵏ(Y^{H j}, A^{H j}; M) = 0` for all
`j` and `k ≤ N`, then `Ȟᵏ(Y, A; M) = 0` for `k ≤ N`. -/
theorem subsingleton_cohomology_of_iUnion_fixedPoints [Finite Q] [ContinuousConstSMul Q Y]
    [ParacompactSpace Y] [T2Space Y] {A : Set Y} (hA : IsClosed A) {J : Type*} [Finite J]
    (H : J → Subgroup Q) (hcov : ∀ y : Y, ∃ j, y ∈ fixedPoints (H j) Y)
    (hsup : ∀ j j', j ≠ j' → H j ⊔ H j' = ⊤) {N : ℕ}
    (h₀ : ∀ k ≤ N, Subsingleton (cohomology PUnit.{1} ↥(fixedPoints (⊤ : Subgroup Q) Y)
      (Subtype.val ⁻¹' A) M k))
    (h : ∀ j, ∀ k ≤ N, Subsingleton (cohomology PUnit.{1} ↥(fixedPoints (H j) Y)
      (Subtype.val ⁻¹' A) M k)) :
    ∀ k ≤ N, Subsingleton (cohomology PUnit.{1} Y A M k) := by
  have := Fintype.ofFinite J
  intro k hk
  refine NerveSystem.subsingleton_cohomology_of_proZero (NerveSystem.proZero_of_iUnion
    (NerveSystem.isStable_fixedPoints A ⊤) (fun j => NerveSystem.isStable_fixedPoints A (H j))
    (fun j 𝒰 V hV g => hV ⟨g, Subgroup.mem_top _⟩) (fun 𝒰 s hs => ?_)
    (fun 𝒰 j j' hjj' V hV =>
      mem_fixedPoints_top_of_sup_eq_top (α := 𝒰.Vertex) (hsup j j' hjj') hV.1 hV.2)
    (fun k hk => NerveSystem.proZero_restrict_fixedPoints hA ⊤ (h₀ k hk))
    (fun j k hk => NerveSystem.proZero_restrict_fixedPoints hA (H j) (h j k hk)) k hk)
  obtain ⟨-, y, hy⟩ := hs
  obtain ⟨j, hj⟩ := hcov y
  exact ⟨j, GCovering.mem_fixedPoints_of_mem_iInter hy hj⟩

end TopComb.Cech
