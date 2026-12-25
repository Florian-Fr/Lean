module

public import Mathlib.Analysis.Convex.Contractible
public import PaperLib.AlgebraicTopology.PersistentHomology.SimplicialFiltration
public import PaperLib.AlgebraicTopology.SimplicialComplex.HomotopyNerve
public import TopComb.Nerve.Polyhedron

/-!
# The nerve theorem for open convex covers

Let `A i` be convex subsets of a real normed space that are open in their union. The union is
homotopy equivalent to the nerve of the cover
(`TopComb.Nerve.nonempty_homotopyEquiv_iUnion_of_isOpen_of_convex`). The sets `A i` that are empty
are not vertices of the nerve. For finitely many closed convex sets see
`TopComb.Nerve.nonempty_homotopyEquiv_iUnion_of_convex`.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Corollary 4G.3.
-/

@[expose] public section

noncomputable section

open Set Topology
open scoped ContinuousMap

namespace TopComb.Nerve

variable {E κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The nerve theorem for open convex covers.** Let `A i` be convex subsets of a real normed
space, each of them open in the union. The union is homotopy equivalent to the complex of the
nonempty finite sets of indices `σ` for which `⋂ i ∈ σ, A i` is nonempty. -/
theorem nonempty_homotopyEquiv_iUnion_of_isOpen_of_convex {A : κ → Set E}
    (hopen : ∀ i, ∃ O, IsOpen O ∧ A i = O ∩ ⋃ j, A j) (hconv : ∀ i, Convex ℝ (A i)) :
    Nonempty (↥(⋃ i, A i) ≃ₕ Poly (PreAbstractSimplicialComplex.nerve univ A)) := by
  classical
  let C : {i // (A i).Nonempty} → Set ↥(⋃ i, A i) := fun i => Subtype.val ⁻¹' A i
  have hC : ∀ i, (C i).Nonempty := fun i =>
    ⟨⟨i.2.some, mem_iUnion.2 ⟨i, i.2.some_mem⟩⟩, i.2.some_mem⟩
  have hCopen : ∀ i, IsOpen (C i) := fun i => by
    obtain ⟨O, hO, hAO⟩ := hopen i
    convert hO.preimage (continuous_subtype_val (p := (· ∈ ⋃ i, A i))) using 1
    ext x
    exact ⟨fun h => ((hAO ▸ h : (x : E) ∈ O ∩ ⋃ j, A j)).1,
      fun h => (hAO ▸ ⟨h, x.2⟩ : (x : E) ∈ A i)⟩
  have hcover : ⋃ i, C i = univ := by
    refine eq_univ_of_forall fun x => ?_
    obtain ⟨i, hi⟩ := mem_iUnion.1 x.2
    exact mem_iUnion.2 ⟨⟨i, x, hi⟩, hi⟩
  have hgood : ∀ σ : Finset {i // (A i).Nonempty}, σ.Nonempty → (⋂ i ∈ σ, C i).Nonempty →
      ContractibleSpace ↥(⋂ i ∈ σ, C i) := by
    rintro σ ⟨j, hj⟩ ⟨x, hx⟩
    have h1 : Subtype.val '' (⋂ i ∈ σ, C i) = ⋂ i ∈ σ, A i := by
      ext y
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact mem_iInter₂.2 fun i hi => mem_iInter₂.1 hy i hi
      · intro hy
        exact ⟨⟨y, mem_iUnion.2 ⟨j, mem_iInter₂.1 hy j hj⟩⟩,
          mem_iInter₂.2 fun i hi => mem_iInter₂.1 hy i hi, rfl⟩
    have h2 : (⋂ i ∈ σ, A i).Nonempty := ⟨x, mem_iInter₂.2 fun i hi => mem_iInter₂.1 hx i hi⟩
    have := (convex_iInter₂ fun i (_ : i ∈ σ) => hconv i).contractibleSpace h2
    exact ((IsEmbedding.subtypeVal.homeomorphImage _).trans
      (Homeomorph.setCongr h1)).contractibleSpace
  obtain ⟨e⟩ := AbstractSimplicialComplex.nerveHomotopyEquiv_of_pseudoMetric C hCopen hC hcover
    hgood
  have hN : (AbstractSimplicialComplex.nerve C hC).toPreAbstractSimplicialComplex.map
      (Function.Embedding.subtype fun i => (A i).Nonempty) =
      PreAbstractSimplicialComplex.nerve univ A := by
    refine SetLike.ext fun ρ => ?_
    rw [PreAbstractSimplicialComplex.mem_map_iff, PreAbstractSimplicialComplex.mem_nerve_iff]
    constructor
    · rintro ⟨τ, hτ, rfl⟩
      obtain ⟨hne, x, hx⟩ := AbstractSimplicialComplex.mem_nerve_iff.1 hτ
      refine ⟨hne.image _, subset_univ _, x.1, mem_iInter₂.2 fun i hi => ?_⟩
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hi
      exact mem_iInter₂.1 hx j hj
    · rintro ⟨hne, -, x, hx⟩
      have hx' : ∀ i ∈ ρ, x ∈ A i := mem_iInter₂.1 hx
      have h2 : (ρ.subtype fun i => (A i).Nonempty).map (Function.Embedding.subtype _) = ρ :=
        Finset.subtype_map_of_mem fun i hi => ⟨x, hx' i hi⟩
      refine ⟨ρ.subtype fun i => (A i).Nonempty, AbstractSimplicialComplex.mem_nerve_iff.2
        ⟨?_, ?_⟩, by rw [← Finset.map_eq_image, h2]⟩
      · rw [← Finset.map_nonempty (f := Function.Embedding.subtype _), h2]
        exact hne
      · obtain ⟨i, hi⟩ := hne
        exact ⟨⟨x, mem_iUnion.2 ⟨i, hx' i hi⟩⟩,
          mem_iInter₂.2 fun j hj => hx' j (Finset.mem_subtype.1 hj)⟩
  exact ⟨e.trans ((realizationHomeomorph _).trans ((relabelHomeomorph _
    (Function.Embedding.subtype _)).trans (congrHomeomorph hN))).toHomotopyEquiv⟩

end TopComb.Nerve
