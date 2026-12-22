module

public import TopComb.Cech.TopDegreeBasic
public import TopComb.Cech.Spheres
public import PaperLib.Topology.Dimension.ZeroDimensional
import TopComb.Cech.SemifreeThom

/-!
# Relative Čech cohomology in degree one and separation

If all first relative groups for closed pairs vanish, disjoint closed sets
can be separated by a clopen set. Indeed a constant nonzero class splits
as a sum of two classes vanishing on the respective closed sets, and
point evaluations of a degree-zero class are locally constant.
-/

@[expose] public section

noncomputable section

open Set Topology TopologicalSpace CategoryTheory

namespace TopComb.Cech

universe u v

variable {X : Type u} [TopologicalSpace X] {A : Set X}
  {R : Type v} [CommRing R] {M : ModuleCat.{max u v} R}

/-- Evaluation of a relative degree-zero class at a point. -/
def evalZero (M : ModuleCat.{max u v} R) (A : Set X) (x : X) :
    cohomology PUnit.{1} X A M 0 ⟶
      cohomology PUnit.{1} PUnit.{u + 1} ∅ M 0 :=
  cohomologyMap .rel M 0 (continuous_const (y := x)) (fun _ _ => rfl) (empty_subset _)

/-- The same vertex of a representing cover can be used to evaluate at
all points in its open set, proving local constancy. -/
theorem isLocallyConstant_evalZero (a : cohomology PUnit.{1} X A M 0) :
    IsLocallyConstant fun x => (evalZero M A x).hom a := by
  obtain ⟨𝒰, b, hb⟩ := exists_ι_eq_of_isFiltered (cohomologyDiagram PUnit.{1} X .rel A M 0) a
  change Smith.relCohomology 𝒰.nerve (𝒰.subnerve .rel A) R M 0 at b
  change (toCohomology .rel A M 0 𝒰).hom b = a at hb
  subst a
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun x => ?_
  obtain ⟨U, hu, hx⟩ := 𝒰.exists_mem x
  let π : pointCovering.{u}.Vertex → 𝒰.Vertex := fun _ => ⟨U, hu, ⟨x, hx⟩⟩
  have hp (y : X) (hy : y ∈ U) :
      GCovering.IsProjectionAlong (fun _ : PUnit.{u + 1} => y) pointCovering 𝒰 π :=
    fun _ _ _ => hy
  refine Filter.eventually_of_mem ((𝒰.isOpen _ hu).mem_nhds hx) fun y hy => ?_
  unfold evalZero
  rw [toCohomology_cohomologyMap_apply _ _ (hp y hy),
    toCohomology_cohomologyMap_apply _ _ (hp x hx)]
  rfl

/-- A relative class evaluates to zero on its distinguished subspace. -/
theorem evalZero_eq_zero_of_mem (a : cohomology PUnit.{1} X A M 0) {x : X} (hx : x ∈ A) :
    (evalZero M A x).hom a = 0 := by
  let f : PUnit.{u + 1} → X := fun _ => x
  have h : univ ⊆ f ⁻¹' A := fun _ _ => hx
  have := subsingleton_cohomology_of_eq_univ (G := PUnit.{1})
    (rfl : (univ : Set PUnit.{u + 1}) = univ) .rel M 0
  unfold evalZero
  rw [← restrictMap_cohomologyMap_apply M 0 (show Continuous f from continuous_const)
    (empty_subset _) h, Subsingleton.elim ((cohomologyMap .rel M 0
      (show Continuous f from continuous_const) (punit_equivariant f) h).hom a) 0, map_zero]

variable [ParacompactSpace X] [T2Space X]

/-- If the first cohomology relative to a disjoint union of two closed sets
vanishes, a clopen set separates them. -/
theorem exists_isClopen_of_subsingleton_cohomology_one
    {F K : Set X} (hF : IsClosed F) (hK : IsClosed K) (hd : Disjoint F K)
    (hn : Nontrivial (cohomology PUnit.{1} PUnit.{u + 1} ∅ M 0))
    (hv : Subsingleton (cohomology PUnit.{1} X (F ∪ K) M 1)) :
    ∃ U : Set X, IsClopen U ∧ F ⊆ U ∧ Disjoint U K := by
  obtain ⟨c, hc⟩ := exists_ne (0 : cohomology PUnit.{1} PUnit.{u + 1} ∅ M 0)
  let p : X → PUnit.{u + 1} := fun _ => PUnit.unit
  have hp : Continuous p := continuous_const
  have hem : F ∩ K ⊆ p ⁻¹' ∅ := fun _ h => (disjoint_left.mp hd h.1 h.2).elim
  let a := (cohomologyMap .rel M 0 hp (punit_equivariant _) hem).hom c
  obtain ⟨b, e, he⟩ := surjective_restrictMap_inter_add M hF hK 0 hv a
  refine ⟨_, (isLocallyConstant_evalZero b).isClopen_fiber 0,
    fun _ hx => evalZero_eq_zero_of_mem b hx, disjoint_left.mpr fun x hx hk => hc ?_⟩
  have h₀ : (evalZero M (F ∩ K) x).hom a = c := by
    unfold evalZero a
    rw [cohomologyMap_cohomologyMap_apply M 0 _ hp continuous_id (fun _ => rfl)
      _ _ (empty_subset _), cohomologyMap_eq_id .rel _ _ _ _ rfl]
    rfl
  change (evalZero M F x).hom b = 0 at hx
  have h₁ := evalZero_eq_zero_of_mem e hk
  rw [← h₀, ← he, map_add]
  unfold evalZero at *
  rw [cohomologyMap_restrictMap_apply _ _ _ _ _ (empty_subset _),
    cohomologyMap_restrictMap_apply _ _ _ _ _ (empty_subset _), hx, h₁, add_zero]

/-- Unless a space is zero-dimensional, some closed pair has nonzero
first Čech cohomology with coefficients in the two-element field. -/
theorem exists_nontrivial_cohomology_one (h : ¬ HasCoveringDimLE X 0) :
    ∃ A : Set X, IsClosed A ∧ Nontrivial (cohomology PUnit.{1} X A
      (Smith.fieldCoeff.{0, u} (ZMod 2)) 1) := by
  have hn : Nontrivial (cohomology PUnit.{1} PUnit.{u + 1} ∅
      (Smith.fieldCoeff.{0, u} (ZMod 2)) 0) := by
    rcases subsingleton_or_nontrivial (cohomology PUnit.{1} PUnit.{u + 1} ∅
      (Smith.fieldCoeff.{0, u} (ZMod 2)) 0) with hs | hs
    · have h₀ := one_le_rankENat_cohomology_point.{u} 2
      rw [rankENat_eq_zero] at h₀
      exact (not_le_of_gt zero_lt_one h₀).elim
    · exact hs
  by_contra! hvan
  apply h
  refine hasCoveringDimLE_zero_iff_ultranormalSpace.mpr ⟨fun F K hF hK hd => ?_⟩
  exact exists_isClopen_of_subsingleton_cohomology_one hF hK hd hn (hvan _ (hF.union hK))

end TopComb.Cech
