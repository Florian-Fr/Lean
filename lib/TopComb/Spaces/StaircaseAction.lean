module

public import TopComb.Spaces.Basic
public import TopComb.Spaces.Staircase
public import PaperLib.Topology.BorsukUlam.SimplicialDold
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Finite

@[expose] public section

/-!
# The deleted staircase complex as a free simplicial complex

The vertices are the tuples of pairwise distinct vertices of the simplex. A face is a
staircase chain with pairwise disjoint coordinate projections. Permutation of the rows
acts freely on the geometric realization, and `Theta` gives an equivariant continuous
map from the deleted product to this realization.
-/

noncomputable section

open Finset AbstractSimplicialComplex

namespace TopComb.Staircase

/-- A vertex of the deleted staircase complex. -/
abbrev Vertex (r N : ℕ) := {w : Fin r → Fin (N + 1) // Function.Injective w}

variable {r N k : ℕ}

/-- The inclusion of deleted staircase vertices into the set of all tuples. -/
abbrev Vertex.toTuple (r N : ℕ) : Vertex r N ↪ (Fin r → Fin (N + 1)) :=
  Function.Embedding.subtype _

/-- The deletion condition ensures that the entire vertex set consists of valid singletons. -/
def complex (r N : ℕ) : AbstractSimplicialComplex (Vertex r N) where
  faces := {σ | IsFace (σ.map (Vertex.toTuple r N))}
  isRelLowerSet_faces := by
    intro σ hσ
    exact ⟨Finset.map_nonempty.mp hσ.1, fun _ hτ hne =>
      hσ.mono (Finset.map_subset_map.mpr hτ) hne.map⟩
  singleton_mem w := by
    change IsFace (({w} : Finset (Vertex r N)).map (Vertex.toTuple r N))
    rw [Finset.map_singleton]
    refine ⟨singleton_nonempty _, ?_, ?_⟩
    · intro u hu v hv
      rw [mem_singleton.mp hu, mem_singleton.mp hv]
      exact Or.inl le_rfl
    · intro i j hij
      simp [proj, w.2.ne hij]

instance : MulAction (Equiv.Perm (Fin r)) (Vertex r N) where
  smul π w := ⟨tupAct π w.1, w.2.comp π.symm.injective⟩
  one_smul w := Subtype.ext (tupAct_one w.1)
  mul_smul π τ w := Subtype.ext (tupAct_mul π τ w.1)

private theorem map_vertices_smul (π : Equiv.Perm (Fin r)) (σ : Finset (Vertex r N)) :
    (σ.map ⟨(π • ·), MulAction.injective π⟩).map (Vertex.toTuple r N) =
      (σ.map (Vertex.toTuple r N)).map (tupActEquiv π).toEmbedding := by
  rw [Finset.map_map, Finset.map_map]
  rfl

instance : (complex r N).IsSimplicialAction (Equiv.Perm (Fin r)) where
  smul_mem π σ hσ := by
    change IsFace ((σ.map ⟨(π • ·), MulAction.injective π⟩).map (Vertex.toTuple r N))
    rw [map_vertices_smul]
    exact IsFace.map hσ π

instance : MulAction (Equiv.Perm (Fin r)) (complex r N).Realization :=
  (complex r N).realizationMulAction _

instance : ContinuousConstSMul (Equiv.Perm (Fin r)) (complex r N).Realization :=
  (complex r N).continuousConstSMul_realization _

/-- Permuting rows acts freely on the realization of the deleted staircase complex. -/
theorem isFreeAction_complex_realization (r N : ℕ) :
    IsFreeAction (Equiv.Perm (Fin r)) (complex r N).Realization := by
  refine IsSimplicialAction.isFreeAction_realization_of_trivial_stabilizer _ _
    fun π σ hσ hmap => IsFace.eq_one_of_map_eq hσ ?_
  rw [← map_vertices_smul, hmap]

/-- The deleted staircase complex has dimension at most `N + 1 - r`. -/
theorem complex_dimension_le (r N : ℕ) :
    (complex r N).dimension ≤ ((N + 1 - r : ℕ) : WithBot ℕ∞) := by
  rw [dimension_le_iff]
  intro σ hσ
  have h := IsFace.card_add_le hσ
  rw [Finset.card_map] at h
  have hdim : σ.card - 1 ≤ N + 1 - r := by omega
  exact_mod_cast hdim

/-- The point of the deleted staircase realization with barycentric coordinates `Theta`. -/
def thetaRealization (hr : 0 < r) (x : X r N k) : (complex r N).Realization := by
  classical
  let F := Finsupp.equivFunOnFinite.symm fun w : Vertex r N => Theta x.1 w.1
  have h := Theta_mem_realization hr x.2
  have hsupp : F.support.map (Vertex.toTuple r N) = supp (fun w => Theta x.1 w) := by
    ext w
    simp only [Finset.mem_map, Finsupp.mem_support_iff, Finsupp.coe_equivFunOnFinite_symm,
      mem_supp, F]
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact hv
    · intro hw
      exact ⟨⟨w, h.2.2.injective (mem_supp.mpr hw)⟩, hw, rfl⟩
  refine ⟨F, TauCeti.mem_standardGeometricComplex_space_iff.mpr ⟨fun w => Theta_nonneg, ?_, ?_⟩⟩
  · calc
      F.sum (fun _ a => a) = ∑ w ∈ F.support.map (Vertex.toTuple r N), Theta x.1 w := by
        simp only [Finsupp.sum, Finset.sum_map, F, Finsupp.coe_equivFunOnFinite_symm]
        rfl
      _ = ∑ w, Theta x.1 w := by
        rw [hsupp, supp, sum_filter_of_ne (fun _ _ hne => hne)]
      _ = 1 := h.2.1
  · change IsFace (F.support.map (Vertex.toTuple r N))
    rw [hsupp]
    exact h.2.2

theorem continuous_thetaRealization (hr : 0 < r) :
    Continuous (thetaRealization (N := N) (k := k) hr) := by
  rw [((complex r N).isClosedEmbedding_realization_coe (Set.toFinite _)).continuous_iff]
  exact continuous_pi fun w => (continuous_Theta w.1).comp continuous_subtype_val

theorem thetaRealization_tupAct (hr : 0 < r) (π : Equiv.Perm (Fin r)) (x : X r N k) :
    thetaRealization hr ⟨tupAct π x.1, tupAct_mem_X π x.2⟩ = π • thetaRealization hr x := by
  apply Subtype.ext
  rw [realizationMulAction_smul_val (complex r N) π]
  ext w
  have hw : w = π • (π⁻¹ • w) := (smul_inv_smul π w).symm
  conv_rhs => rw [hw, Finsupp.mapDomain_apply_of_injective (MulAction.injective π)]
  exact Theta_tupAct_apply π x.1 w.1

end TopComb.Staircase

end
