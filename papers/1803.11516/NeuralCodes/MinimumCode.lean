module

public import NeuralCodes.Mandatory

/-!
# The minimum code of a simplicial complex

Theorem 1.3 and Lemma 1.4 of Curto et al., *What makes a neural code convex?*
(arXiv:1508.00150). We include the empty codeword as in the paper. The complex records
only nonempty faces, so adjoining the empty word leaves the complex unchanged.

Every facet is mandatory because its link has empty realization. Consequently the mandatory
faces generate the entire complex. Proposition 2.18 of arXiv:1803.11516 then identifies the
codes without local obstructions as the codes containing the minimum code, for a fixed complex.

Local obstructions are taken in the combinatorial form of Definition 2.14 of arXiv:1803.11516
(`Code.IsLocalObstruction`). Curto et al. define them through receptive field relationships;
the two notions can differ for individual pairs `(σ, τ)`, but for codes containing the empty word
both reduce absence of local obstructions to containing every mandatory face.
-/

@[expose] public section

open PreAbstractSimplicialComplex Finset

namespace NeuralCodes

/-- A facet is mandatory because its link has no nonempty faces. -/
theorem IsFacet.mem_mandatory {ι : Type*} [DecidableEq ι]
    {K : _root_.PreAbstractSimplicialComplex ι} {σ : Finset ι}
    (hσ : IsFacet K σ) : σ ∈ mandatory K := by
  refine ⟨hσ.1, ?_⟩
  intro h
  let : ContractibleSpace (TopComb.Nerve.Poly (link K σ)) := h
  obtain ⟨y⟩ := (inferInstance : Nonempty (TopComb.Nerve.Poly (link K σ)))
  have hy : y.1.1.support ∈ link K σ := y.2
  obtain ⟨hρ, hd, hu⟩ := mem_link.mp hy
  obtain ⟨x, hx⟩ := (K.isRelLowerSet_faces hρ).1
  have hx' := mem_union_left σ hx
  rw [hσ.2 hu subset_union_right] at hx'
  exact disjoint_left.mp hd hx hx'

variable {n : ℕ} {K : _root_.PreAbstractSimplicialComplex (Fin n)}
    {σ : Finset (Fin n)} {C : Code n}

open Classical in
/-- The minimum code of `K` consists of the empty word and all mandatory faces of `K`. -/
noncomputable def minimumCode (K : _root_.PreAbstractSimplicialComplex (Fin n)) : Code n :=
  insert ∅ (univ.filter (· ∈ mandatory K))

@[simp] theorem mem_minimumCode : σ ∈ minimumCode K ↔ σ = ∅ ∨ σ ∈ mandatory K := by
  classical
  simp [minimumCode]

@[simp] theorem empty_mem_minimumCode (K : _root_.PreAbstractSimplicialComplex (Fin n)) :
    ∅ ∈ minimumCode K :=
  mem_minimumCode.mpr (Or.inl rfl)

@[simp] theorem minimumCode_bot :
    minimumCode (⊥ : _root_.PreAbstractSimplicialComplex (Fin n)) = {∅} := by
  ext
  simp [mandatory]
  intro h
  exact False.elim h

/-- The minimum code generates the given complex, since every face lies in a facet. -/
@[simp] theorem complex_minimumCode (K : _root_.PreAbstractSimplicialComplex (Fin n)) :
    (minimumCode K).complex = K := by
  refine SetLike.ext fun σ => ?_
  rw [Code.mem_complex]
  constructor
  · rintro ⟨hne, c, hc, hσc⟩
    rcases mem_minimumCode.mp hc with rfl | h
    · exact absurd (hne.mono hσc) (by simp)
    exact (K.isRelLowerSet_faces h.1).2 hσc hne
  · intro h
    obtain ⟨F, hF, hσF⟩ := exists_isFacet_superset h
    exact ⟨(K.isRelLowerSet_faces h).1, F, mem_minimumCode.mpr (.inr hF.mem_mandatory), hσF⟩

/-- For codes containing the empty word and generating `K`, local goodness is equivalent
to containing the minimum code of `K`. -/
theorem minimumCode_spec (h0 : ∅ ∈ C) (hC : C.complex = K) :
    C.LocallyGood ↔ minimumCode K ⊆ C := by
  rw [proposition_2_18, Code.ContainsMandatory, hC]
  constructor
  · intro h σ hσ
    rcases mem_minimumCode.mp hσ with rfl | hm
    · exact h0
    exact h hm
  · exact fun h _ hm => h (mem_minimumCode.mpr (.inr hm))

/-- The minimum code itself is locally good. -/
theorem locallyGood_minimumCode (K : _root_.PreAbstractSimplicialComplex (Fin n)) :
    (minimumCode K).LocallyGood :=
  (minimumCode_spec (empty_mem_minimumCode K) (complex_minimumCode K)).mpr subset_rfl

/-- Omitting a word of the minimum code produces an explicit local obstruction. -/
theorem isLocalObstruction_of_missing_minimumCode (h0 : ∅ ∈ C) (hC : C.complex = K)
    (hσ : σ ∈ minimumCode K) (hmiss : σ ∉ C) : C.IsLocalObstruction σ (univ \ σ) := by
  apply isLocalObstruction_of_mem_mandatory _ hmiss
  rw [hC]
  exact (mem_minimumCode.mp hσ).resolve_left fun he => hmiss (he.symm ▸ h0)

/-- The no-obstruction characterization of the minimum code. -/
theorem minimumCode_no_obstructions_iff (h0 : ∅ ∈ C) (hC : C.complex = K) :
    (∀ σ τ, ¬ C.IsLocalObstruction σ τ) ↔ minimumCode K ⊆ C :=
  (Code.locallyGood_iff C).symm.trans (minimumCode_spec h0 hC)

/-- **Theorem 1.3 of arXiv:1508.00150.** For a fixed complex there is a unique code
whose inclusion in any code with this complex characterizes absence of local obstructions.
All codes here contain the empty word. -/
theorem theorem_1_3 (K : _root_.PreAbstractSimplicialComplex (Fin n)) :
    ∃! D : Code n, ∅ ∈ D ∧ D.complex = K ∧
      ∀ C : Code n, ∅ ∈ C → C.complex = K → ((∀ σ τ, ¬ C.IsLocalObstruction σ τ) ↔ D ⊆ C) := by
  refine ⟨minimumCode K, ⟨empty_mem_minimumCode K, complex_minimumCode K,
    fun _ => minimumCode_no_obstructions_iff⟩, ?_⟩
  rintro D ⟨h0, hD, h⟩
  apply Subset.antisymm
  · exact (h _ (empty_mem_minimumCode K) (complex_minimumCode K)).mp
      ((Code.locallyGood_iff _).mp (locallyGood_minimumCode K))
  · exact (minimumCode_no_obstructions_iff h0 hD).mp ((h D h0 hD).mpr subset_rfl)

/-- **Lemma 1.4 of arXiv:1508.00150.** Each nonempty word of the minimum code is the
intersection of the nonempty family of facets containing it, expressed vertexwise. -/
theorem lemma_1_4 (hσ : σ ∈ minimumCode K) (hne : σ.Nonempty) :
    (∃ F, IsFacet K F ∧ σ ⊆ F) ∧ ∀ i, i ∈ σ ↔ ∀ F, IsFacet K F → σ ⊆ F → i ∈ F := by
  have hm := (mem_minimumCode.mp hσ).resolve_left hne.ne_empty
  exact ⟨exists_isFacet_superset hm.1, mem_iff_forall_isFacet_of_mem_mandatory hm⟩

/-- In any code generating the same complex, a nonempty minimum word is the intersection
of the maximal codewords that contain it. -/
theorem minimumCode_maximal_intersection (hC : C.complex = K) (hσ : σ ∈ minimumCode K)
    (hne : σ.Nonempty) (i : Fin n) :
    i ∈ σ ↔ ∀ c ∈ C, (∀ c' ∈ C, c ⊆ c' → c' = c) → σ ⊆ c → i ∈ c := by
  apply proposition_2_18_inter
  rw [hC]
  exact (mem_minimumCode.mp hσ).resolve_left hne.ne_empty

end NeuralCodes
