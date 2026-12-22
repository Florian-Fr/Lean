module

public import TopComb.TransformationGroups.DiscreteInduction
public import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain

/-!
# Change of groups in equal dimensions

Brouwer invariance of domain makes a subgroup with the same manifold dimension
open. For compact groups the restricted orbit set is therefore finite, and the
admissibility and index results for open subgroups apply.
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe u

namespace TopComb.DiscreteFundamental

variable {G X : Type u} [Group G] [TopologicalSpace G] {H : Subgroup G}
  {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [ChartedSpace E H] [ChartedSpace F G]

/-- No smoothness of the inclusion is needed for openness. -/
theorem isOpen_subgroup_of_finrank_eq (H : Subgroup G) [ChartedSpace E H]
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F) : IsOpen (H : Set G) := by
  have h := (continuous_subtype_val (p := fun g => g ∈ H)).isOpenEmbedding_of_injective
    Subtype.val_injective hdim
  have he : Set.range (Subtype.val : H → G) = (H : Set G) := by
    ext g
    exact ⟨by rintro ⟨z, rfl⟩; exact z.property, fun hg => ⟨⟨g, hg⟩, rfl⟩⟩
  rw [← he]
  exact h.isOpen_range

variable [IsTopologicalGroup G] [CompactSpace G] [CompactSpace H]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]

variable (X H) in
/-- Change of groups on discrete equivariant fundamental categories in equal dimensions. -/
def manifoldChange (hdim : Module.finrank ℝ E = Module.finrank ℝ F) :
    DiscreteFundamental H X ⥤ DiscreteFundamental G X :=
  openChange X (isOpen_subgroup_of_finrank_eq H hdim)

variable (X H) in
/-- **I.(11.40)(i)** for compact manifold groups. -/
theorem manifoldChange_admissible (hdim : Module.finrank ℝ E = Module.finrank ℝ F) :
    KAdmissible (manifoldChange X H hdim) :=
  openChange_admissible X (isOpen_subgroup_of_finrank_eq H hdim)

/-- **I.(11.40)(ii)** for compact manifold groups. -/
theorem manifoldChange_index (hdim : Module.finrank ℝ E = Module.finrank ℝ F)
    (x : DiscreteFundamental H X) (y : DiscreteFundamental G X) :
    irreducibleIndex (manifoldChange X H hdim) x y =
      Cardinal.mk {i : Pieces H y // Matches x y i} :=
  openChange_index x y (isOpen_subgroup_of_finrank_eq H hdim)

end TopComb.DiscreteFundamental
