module

public import NeuralCodes.Realization
public import PaperLib.AlgebraicTopology.SimplicialComplex.HomotopyNerve
public import TopComb.Nerve.Polyhedron

/-!
# Proposition 2.15: good-cover codes are locally good

Let `U_1, …, U_n` be a realization of `C` by open sets whose nonempty intersections are
contractible, and let `σ ≠ ∅` with `U_σ ≠ ∅` and `U_σ ⊆ ⋃_{i ∈ τ} U_i`, `σ ∩ τ = ∅`. The sets
`U_σ ∩ U_i`, `i ∈ τ`, that are nonempty form a good open cover of the contractible space `U_σ`,
and their nerve is `Lk_σ(Δ(C)|_{σ ∪ τ})`. By the nerve theorem the link is contractible, so
`(σ, τ)` is no local obstruction.

## Main results

* `NeuralCodes.Realization.isContractible_link`: the link above is contractible.
* `NeuralCodes.proposition_2_15`: Proposition 2.15, convex codes are good-cover codes and
  good-cover codes are locally good.
* `NeuralCodes.Code.IsGoodCover.locallyGood`: the second implication of Proposition 2.15.
* `NeuralCodes.Code.IsConvex.locallyGood`: convex codes are locally good.
-/

@[expose] public section

open Set PreAbstractSimplicialComplex

namespace NeuralCodes

/-- A subset `S` of a subspace `A` is homeomorphic to its image `B ⊆ A`. -/
def subtypeSubtypeHomeomorph {Z : Type*} [TopologicalSpace Z] {A B : Set Z} (S : Set A)
    (hB : B ⊆ A) (h : ∀ y : A, y ∈ S ↔ (y : Z) ∈ B) : S ≃ₜ B where
  toFun y := ⟨y.1.1, (h y.1).mp y.2⟩
  invFun x := ⟨⟨x.1, hB x.2⟩, (h _).mpr x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

namespace Realization

variable {n d : ℕ} {C : Code n} (R : Realization C d)

theorem inter_eq_biInter {σ : Finset (Fin n)} (hσ : σ.Nonempty) :
    R.inter σ = ⋂ i ∈ σ, R.U i := by
  obtain ⟨i, hi⟩ := hσ
  exact inter_subset_right.antisymm (subset_inter ((biInter_subset_of_mem hi).trans (R.subset i))
    subset_rfl)

theorem inter_mono {σ σ' : Finset (Fin n)} (h : σ ⊆ σ') : R.inter σ' ⊆ R.inter σ :=
  fun _ hx => R.mem_inter.mpr ⟨(R.mem_inter.mp hx).1, h.trans (R.mem_inter.mp hx).2⟩

/-- The neurons of `τ` whose receptive field meets `U_σ`. -/
abbrev Meets (σ τ : Finset (Fin n)) : Type :=
  {i : Fin n // i ∈ τ ∧ (R.inter (insert i σ)).Nonempty}

/-- The cover of `U_σ` by the sets `U_σ ∩ U_i`, `i` a neuron of `τ` whose field meets `U_σ`. -/
def restrictCover (σ τ : Finset (Fin n)) : R.Meets σ τ → Set (R.inter σ) :=
  fun i => {y | (y : E d) ∈ R.U i.1}

theorem mem_iInter_restrictCover {σ τ : Finset (Fin n)} (ρ : Finset (R.Meets σ τ))
    (y : R.inter σ) :
    y ∈ ⋂ i ∈ ρ, R.restrictCover σ τ i ↔ (y : E d) ∈ R.inter (σ ∪ ρ.image Subtype.val) := by
  obtain ⟨hyX, hyσ⟩ := R.mem_inter.mp y.2
  simp only [mem_iInter₂, restrictCover, mem_ofPred_eq, R.mem_inter, Finset.union_subset_iff]
  refine ⟨fun h => ⟨hyX, hyσ, fun i hi => ?_⟩, fun h i hi => R.mem_codeAt.mp
    (h.2.2 (Finset.mem_image_of_mem _ hi))⟩
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
  exact R.mem_codeAt.mpr (h j hj)

/-- The faces of the nerve of the restricted cover. -/
theorem mem_nerve_restrictCover {σ τ : Finset (Fin n)} (hσ : σ.Nonempty)
    (hU : ∀ i, (R.restrictCover σ τ i).Nonempty) (ρ : Finset (R.Meets σ τ)) :
    ρ ∈ AbstractSimplicialComplex.nerve (R.restrictCover σ τ) hU ↔
      ρ.Nonempty ∧ σ ∪ ρ.image Subtype.val ∈ C.complex := by
  rw [AbstractSimplicialComplex.mem_nerve_iff, ← R.inter_nonempty_iff (hσ.mono
    Finset.subset_union_left)]
  refine and_congr_right fun _ => ⟨fun ⟨y, hy⟩ => ⟨y, (R.mem_iInter_restrictCover ρ y).mp hy⟩,
    fun ⟨x, hx⟩ => ?_⟩
  exact ⟨⟨x, R.inter_mono Finset.subset_union_left hx⟩,
    (R.mem_iInter_restrictCover ρ _).mpr hx⟩

/-- The nerve of the restricted cover, relabeled to the neurons, is `Lk_σ(Δ(C)|_{σ ∪ τ})`. -/
theorem map_nerve_restrictCover {σ τ : Finset (Fin n)} (hσ : σ.Nonempty) (hdisj : Disjoint σ τ)
    (hU : ∀ i, (R.restrictCover σ τ i).Nonempty) :
    (AbstractSimplicialComplex.nerve (R.restrictCover σ τ) hU).toPreAbstractSimplicialComplex.map
        (Function.Embedding.subtype _) =
      link (TopComb.Nerve.fullSub C.complex ↑(σ ∪ τ)) σ := by
  classical
  refine SetLike.ext fun ρ => ?_
  rw [mem_map_iff, mem_link]
  simp only [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
    R.mem_nerve_restrictCover hσ hU, TopComb.Nerve.mem_fullSub, Finset.coe_union,
    Function.Embedding.coe_subtype]
  constructor
  · rintro ⟨ρ', ⟨hne, hface⟩, rfl⟩
    have hτ : ∀ i ∈ ρ'.image Subtype.val, i ∈ τ := by
      intro i hi
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hi
      exact j.2.1
    have hsub : ((ρ'.image Subtype.val : Finset (Fin n)) : Set (Fin n)) ⊆ ↑σ ∪ ↑τ :=
      fun i hi => Or.inr (hτ i hi)
    refine ⟨⟨(C.complex.isRelLowerSet_faces hface).2 Finset.subset_union_right (hne.image _),
      hsub⟩, Finset.disjoint_left.mpr fun i hi hiσ => Finset.disjoint_left.mp hdisj hiσ
        (hτ i hi), ?_, ?_⟩
    · rwa [Finset.union_comm]
    · exact union_subset hsub subset_union_left
  · rintro ⟨⟨hρ, hρsub⟩, hρσ, hun, -⟩
    have hp : ∀ i ∈ ρ, i ∈ τ ∧ (R.inter (insert i σ)).Nonempty := by
      intro i hi
      refine ⟨(hρsub hi).resolve_left fun h => Finset.disjoint_left.mp hρσ hi h, ?_⟩
      have hsub : insert i σ ⊆ ρ ∪ σ := Finset.insert_subset (Finset.mem_union_left _ hi)
        Finset.subset_union_right
      exact (R.inter_nonempty_iff (Finset.insert_nonempty i σ)).mpr
        ((C.complex.isRelLowerSet_faces hun).2 hsub (Finset.insert_nonempty i σ))
    have himg : (ρ.subtype _).image (Subtype.val : R.Meets σ τ → Fin n) = ρ := by
      have h := Finset.subtype_map_of_mem hp
      rwa [Finset.map_eq_image, Function.Embedding.coe_subtype] at h
    refine ⟨ρ.subtype _, ⟨?_, ?_⟩, himg⟩
    · rw [← Finset.image_nonempty (f := (Subtype.val : R.Meets σ τ → Fin n)), himg]
      exact (C.complex.isRelLowerSet_faces hρ).1
    · rwa [himg, Finset.union_comm]

/-- In a realization by open sets with contractible nonempty intersections, the link
`Lk_σ(Δ(C)|_{σ ∪ τ})` is contractible whenever `U_σ ≠ ∅` and `U_σ ⊆ ⋃_{i ∈ τ} U_i`. -/
theorem isContractible_link (hopen : ∀ i, IsOpen (R.U i))
    (hgood : ∀ σ : Finset (Fin n), σ.Nonempty → (⋂ i ∈ σ, R.U i).Nonempty →
      ContractibleSpace ↥(⋂ i ∈ σ, R.U i))
    {σ τ : Finset (Fin n)} (hσ : σ.Nonempty) (hne : (R.inter σ).Nonempty) (hdisj : Disjoint σ τ)
    (hcov : R.inter σ ⊆ ⋃ i ∈ τ, R.U i) :
    IsContractible (link (TopComb.Nerve.fullSub C.complex ↑(σ ∪ τ)) σ) := by
  classical
  have hY : ContractibleSpace (R.inter σ) := by
    have h := hgood σ hσ (by rwa [← R.inter_eq_biInter hσ])
    rwa [← R.inter_eq_biInter hσ] at h
  have hU : ∀ i, (R.restrictCover σ τ i).Nonempty := by
    rintro ⟨i, -, x, hx⟩
    exact ⟨⟨x, R.inter_mono (Finset.subset_insert i σ) hx⟩,
      R.mem_codeAt.mp ((R.mem_inter.mp hx).2 (Finset.mem_insert_self i σ))⟩
  have hopen' : ∀ i, IsOpen (R.restrictCover σ τ i) :=
    fun i => (hopen i.1).preimage continuous_subtype_val
  have hcover : ⋃ i, R.restrictCover σ τ i = univ := by
    refine eq_univ_of_forall fun y => ?_
    obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.mp (hcov y.2)
    have hyins : (y : E d) ∈ R.inter (insert i σ) :=
      R.mem_inter.mpr ⟨(R.mem_inter.mp y.2).1,
        Finset.insert_subset (R.mem_codeAt.mpr hyi) (R.mem_inter.mp y.2).2⟩
    exact mem_iUnion.mpr ⟨⟨i, hi, _, hyins⟩, hyi⟩
  have hgood' : ∀ ρ : Finset (R.Meets σ τ), ρ.Nonempty →
      (⋂ i ∈ ρ, R.restrictCover σ τ i).Nonempty →
        ContractibleSpace ↥(⋂ i ∈ ρ, R.restrictCover σ τ i) := by
    intro ρ hρ hρne
    have hne' : σ ∪ ρ.image Subtype.val ∈ C.complex :=
      ((R.mem_nerve_restrictCover hσ hU ρ).mp ⟨hρ, hρne⟩).2
    have hσρ : (σ ∪ ρ.image Subtype.val).Nonempty := hσ.mono Finset.subset_union_left
    have hint := (R.inter_nonempty_iff hσρ).mpr hne'
    have h := hgood _ hσρ (by rwa [← R.inter_eq_biInter hσρ])
    rw [← R.inter_eq_biInter hσρ] at h
    exact (subtypeSubtypeHomeomorph _ (R.inter_mono Finset.subset_union_left)
      (R.mem_iInter_restrictCover ρ)).contractibleSpace
  obtain ⟨e⟩ := AbstractSimplicialComplex.nerveHomotopyEquiv_of_pseudoMetric
    (R.restrictCover σ τ) hopen' hU hcover hgood'
  have hreal : ContractibleSpace (AbstractSimplicialComplex.nerve _ hU).Realization :=
    e.symm.contractibleSpace
  have hpoly := (TopComb.Nerve.realizationHomeomorph
    (AbstractSimplicialComplex.nerve _ hU)).symm.contractibleSpace
  unfold IsContractible
  rw [← R.map_nerve_restrictCover hσ hdisj hU]
  exact (TopComb.Nerve.relabelHomeomorph _ _).symm.contractibleSpace

end Realization

/-- **Proposition 2.15**, second implication: good-cover codes are locally good. -/
theorem Code.IsGoodCover.locallyGood {n : ℕ} {C : Code n} (h : C.IsGoodCover) :
    C.LocallyGood := by
  obtain ⟨d, R, hopen, hgood⟩ := h
  rw [Code.locallyGood_iff]
  rintro σ τ hob
  obtain ⟨hσ, hne, -, hdisj, hcov, hlink⟩ := R.localObstruction_iff.mpr hob
  exact hlink (R.isContractible_link hopen hgood hσ hne hdisj hcov)

/-- Convex codes are locally good. -/
theorem Code.IsConvex.locallyGood {n : ℕ} {C : Code n} (h : C.IsConvex) : C.LocallyGood :=
  h.isGoodCover.locallyGood

/-- **Proposition 2.15.** Convex codes are good-cover codes, and good-cover codes are locally
good. -/
theorem proposition_2_15 {n : ℕ} {C : Code n} :
    (C.IsConvex → C.IsGoodCover) ∧ (C.IsGoodCover → C.LocallyGood) :=
  ⟨Code.IsConvex.isGoodCover, Code.IsGoodCover.locallyGood⟩

end NeuralCodes
