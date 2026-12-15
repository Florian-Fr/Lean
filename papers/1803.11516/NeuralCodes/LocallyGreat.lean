module

public import NeuralCodes.Approx
public import NeuralCodes.Examples
public import NeuralCodes.Mandatory

/-!
# Theorem 5.10 and Corollary 5.12: convex codes are locally great

For a convex code `C` realized by convex open sets `U_i` and a face `σ ∈ Δ(C)` that is not a
codeword, the sets `U_σ ∩ U_j` (`j ∉ σ`) are open and convex and cover the convex set `U_σ`, and
their nerve is `Lk_σ(Δ(C))`. Lemma 5.9 makes the link collapsible (Theorem 5.10).

## Main results

* `NeuralCodes.theorem_5_10`: Theorem 5.10.
* `NeuralCodes.corollary_5_12`: Corollary 5.12, from `NeuralCodes.Code.IsConvex.locallyGreat`
  and `NeuralCodes.Code.LocallyGreat.locallyGood`.
-/

@[expose] public section

open Set Finset PreAbstractSimplicialComplex

namespace NeuralCodes

namespace Realization

variable {n d : ℕ} {C : Code n} (R : Realization C d)

open Classical in
/-- The sets `U_σ ∩ U_j` for `j ∉ σ`, and `∅` for `j ∈ σ`. -/
noncomputable def linkCover (σ : Finset (Fin n)) (j : Fin n) : Set (E d) :=
  if j ∈ σ then ∅ else R.inter σ ∩ R.U j

theorem mem_iInter_linkCover {σ ρ : Finset (Fin n)} (hρ : ρ.Nonempty) (hdisj : Disjoint ρ σ)
    {x : E d} : x ∈ ⋂ j ∈ ρ, R.linkCover σ j ↔ x ∈ R.inter (ρ ∪ σ) := by
  have hρσ : ∀ j ∈ ρ, j ∉ σ := fun j hj => Finset.disjoint_left.mp hdisj hj
  have key : ∀ j ∈ ρ, R.linkCover σ j = R.inter σ ∩ R.U j := fun j hj => by
    simp only [linkCover, hρσ j hj, ↓reduceIte]
  rw [Set.mem_iInter₂]
  constructor
  · intro h
    obtain ⟨j, hj⟩ := hρ
    have hx : x ∈ R.inter σ ∩ R.U j := key j hj ▸ h j hj
    obtain ⟨hX, hσ'⟩ := R.mem_inter.mp hx.1
    refine R.mem_inter.mpr ⟨hX, Finset.union_subset (fun i hi => R.mem_codeAt.mpr ?_) hσ'⟩
    have hxi : x ∈ R.inter σ ∩ R.U i := key i hi ▸ h i hi
    exact hxi.2
  · intro hx j hj
    obtain ⟨hX, hsub⟩ := R.mem_inter.mp hx
    rw [key j hj]
    exact ⟨R.mem_inter.mpr ⟨hX, (Finset.union_subset_iff.mp hsub).2⟩,
      R.mem_codeAt.mp ((Finset.union_subset_iff.mp hsub).1 hj)⟩

/-- The nerve of the sets `U_σ ∩ U_j` (`j ∉ σ`) is `Lk_σ(Δ(C))`. -/
theorem nerveSets_linkCover (σ : Finset (Fin n)) :
    nerveSets (R.linkCover σ) = link C.complex σ := by
  classical
  refine SetLike.ext fun ρ => ?_
  rw [mem_nerveSets, mem_link_nonempty]
  refine and_congr_right fun hρ => ?_
  by_cases hdisj : Disjoint ρ σ
  · simp only [hdisj, true_and]
    rw [← R.inter_nonempty_iff (hρ.mono Finset.subset_union_left)]
    exact ⟨fun ⟨x, hx⟩ => ⟨x, (R.mem_iInter_linkCover hρ hdisj).mp hx⟩,
      fun ⟨x, hx⟩ => ⟨x, (R.mem_iInter_linkCover hρ hdisj).mpr hx⟩⟩
  · simp only [hdisj, false_and, iff_false, Set.not_nonempty_iff_eq_empty]
    obtain ⟨j, hjρ, hjσ⟩ := Finset.not_disjoint_iff.mp hdisj
    refine Set.eq_empty_of_forall_notMem fun x hx => ?_
    have := Set.mem_iInter₂.mp hx j hjρ
    simp [linkCover, hjσ] at this

/-- If `σ` is not a codeword, the sets `U_σ ∩ U_j` (`j ∉ σ`) cover `U_σ`. -/
theorem iUnion_linkCover {σ : Finset (Fin n)} (hσC : σ ∉ C) :
    ⋃ j, R.linkCover σ j = R.inter σ := by
  refine Set.Subset.antisymm (Set.iUnion_subset fun j x hx => ?_) fun x hx => ?_
  · unfold linkCover at hx
    split_ifs at hx with h
    · exact hx.elim
    · exact hx.1
  · obtain ⟨hX, hσ⟩ := R.mem_inter.mp hx
    have hne : R.codeAt x ≠ σ := fun h => hσC (h ▸ R.codeAt_mem hX)
    obtain ⟨j, hj, hjσ⟩ : ∃ j ∈ R.codeAt x, j ∉ σ := by
      by_contra h
      push Not at h
      exact hne (Finset.Subset.antisymm h hσ)
    refine Set.mem_iUnion.mpr ⟨j, ?_⟩
    simp only [linkCover, hjσ, ↓reduceIte]
    exact ⟨hx, R.mem_codeAt.mp hj⟩

end Realization

/-- **Theorem 5.10.** If `C` is convex and `σ ∈ Δ(C)` is not a codeword, the link `Lk_σ(Δ(C))`
is collapsible. -/
theorem theorem_5_10 {n : ℕ} {C : Code n} (hC : C.IsConvex) {σ : Finset (Fin n)}
    (hσ : σ ∈ C.complex) (hσC : σ ∉ C) : PaperCollapsible (link C.complex σ) := by
  classical
  obtain ⟨d, R, hR⟩ := hC
  have hσne := (Code.mem_complex.mp hσ).1
  have hinter : R.inter σ = ⋂ i ∈ σ, R.U i := by
    obtain ⟨i, hi⟩ := hσne
    exact Set.inter_eq_right.mpr ((Set.biInter_subset_of_mem hi).trans (R.subset i))
  have hopen : IsOpen (R.inter σ) := hinter ▸ isOpen_biInter_finset fun i _ => (hR i).1
  have hconv : Convex ℝ (R.inter σ) := hinter ▸ convex_iInter₂ fun i _ => (hR i).2
  rw [← R.nerveSets_linkCover σ]
  refine lemma_5_9 _ (fun j => ?_) (fun j => ?_) ?_ ?_
  · unfold Realization.linkCover
    split_ifs
    · exact isOpen_empty
    · exact hopen.inter (hR j).1
  · unfold Realization.linkCover
    split_ifs
    · exact convex_empty
    · exact hconv.inter (hR j).2
  · rw [R.iUnion_linkCover hσC]
    exact hconv
  · rw [R.iUnion_linkCover hσC]
    exact (R.inter_nonempty_iff hσne).mpr hσ

/-- **Corollary 5.12**, first implication: convex codes are locally great. -/
theorem Code.IsConvex.locallyGreat {n : ℕ} {C : Code n} (hC : C.IsConvex) : C.LocallyGreat :=
  fun _ hσ hσC => theorem_5_10 hC hσ hσC

/-- **Corollary 5.12**, second implication: locally great codes are locally good. -/
theorem Code.LocallyGreat.locallyGood {n : ℕ} {C : Code n} (hC : C.LocallyGreat) :
    C.LocallyGood :=
  proposition_2_18.mpr hC.containsMandatory

/-- **Corollary 5.12.** Convex codes are locally great, and locally great codes are locally
good. -/
theorem corollary_5_12 {n : ℕ} {C : Code n} :
    (C.IsConvex → C.LocallyGreat) ∧ (C.LocallyGreat → C.LocallyGood) :=
  ⟨Code.IsConvex.locallyGreat, Code.LocallyGreat.locallyGood⟩

end NeuralCodes
