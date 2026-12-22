module

public import NeuralCodes.FacePrinter
public import NeuralCodes.Hardness

/-!
# Reductions by tests of individual faces

For dimension at most three, a test of membership for four vertices, allowing
repetition, suffices to generate the entire incidence table. In particular the loop
bound may be a polynomial upper bound on the number of vertices. Unused columns have
no effect on collapsibility.
-/

@[expose] public section

namespace NeuralCodes.Cook

open PreAbstractSimplicialComplex Finset

variable {c d : ℕ} {P : List Bool → ℕ → ℕ → ℕ → ℕ → Prop}

/-- The rows of a face table generate the underlying complex. -/
theorem generated_faceSet {n : ℕ} (K : PreAbstractSimplicialComplex (Fin n))
    [DecidablePred (· ∈ K)] : Code.complex (faceSet K) = K := by
  refine SetLike.ext fun σ => ?_
  rw [Code.mem_complex]
  constructor
  · rintro ⟨hn, τ, ht, hs⟩
    exact (K.isRelLowerSet_faces (mem_faceSet.mp ht)).2 hs hn
  · intro h
    exact ⟨(K.isRelLowerSet_faces h).1, σ, mem_faceSet.mpr h, Subset.rfl⟩

/-- A four-vertex test yields a polynomial time reduction to explicit face tables. -/
theorem QuadTest.reduces (hp : QuadTest c d P)
    (K : ∀ w : List Bool, PreAbstractSimplicialComplex (Fin (span c d w)))
    (hn : ∀ w, K w ≠ ⊥) (hd : ∀ w σ, σ ∈ K w → σ.card ≤ 4)
    (he : ∀ w (i j k l : Fin (span c d w)),
      P w i.val j.val k.val l.val ↔ ({i, j, k, l} : Finset _) ∈ K w) :
    PolyReduces (fun w => PaperCollapsible (K w)) collapseProblem := by
  classical
  obtain ⟨M, hm⟩ := quadTable_polyTime c d P hp
  refine ⟨_, M, hm, fun w => ⟨_, _, quadTable_encodes (K w) (hn w) (hd w) _ (he w), ?_, ?_⟩⟩
  · unfold faceTable
    ext σ
    rw [mem_faceSet, generated_faceSet, mem_faceSet]
  change PaperCollapsible (Code.complex (faceSet (K w))) ↔ _
  rw [generated_faceSet]

/-- A linear envelope for the numbered complex on every bit string. -/
theorem label_bound (w : List Bool) :
    (SAT.vertices (SAT.total w).formula).card ≤ span 176 1 w := by
  apply (SAT.vertices_bound _).trans
  unfold SAT.vertexBound span SAT.total
  cases h : SAT.decode w with
  | none =>
    simp only [Option.getD_none, SAT.contradictionInstance, pow_one]
    omega
  | some p =>
    have he := SAT.encode_lower p
    rw [SAT.decode_iff.mp h] at he
    simp only [Option.getD_some, pow_one]
    omega

/-- Embeddings can leave unused columns of the incidence table. -/
abbrev Columns (c d : ℕ) :=
  ∀ w : List Bool, Fin (SAT.vertices (SAT.total w).formula).card ↪ Fin (span c d w)

/-- Number the vertices with the initial segment of the available columns. -/
def initialColumns : Columns 176 1 :=
  fun w => ⟨Fin.castLE (label_bound w),
    fun _ _ h => Fin.ext (congrArg (Fin.val (n := span 176 1 w)) h)⟩

/-- Test membership of four column indices in a relabelled formula complex. -/
def columnsQuery (e : Columns c d) (w : List Bool) (a b r t : ℕ) : Prop :=
  ∃ σ ∈ SAT.numbered (SAT.total w).formula,
    σ.image (fun i => (e w i).val) = ({a, b, r, t} : Finset ℕ)

private theorem query_iff (e : Columns c d) (w : List Bool) (a b r t : Fin (span c d w)) :
    columnsQuery e w a.val b.val r.val t.val ↔
      ({a, b, r, t} : Finset _) ∈ (SAT.numbered (SAT.total w).formula).map (e w) := by
  rw [columnsQuery, mem_map_iff]
  refine exists_congr fun σ => and_congr_right fun _ => ?_
  rw [← (Finset.image_injective (Fin.val_injective (n := span c d w))).eq_iff
    (a := σ.image (e w))]
  simp only [image_image, image_insert, image_singleton, Function.comp_def]

/-- It suffices to implement the four-column membership test in any polynomial
numbering of the formula complex. -/
theorem hardness_of_columns (e : Columns c d) (h : QuadTest c d (columnsQuery e)) :
    TableHard collapseProblem ∧ TableHard greatnessProblem := by
  let K (w : List Bool) := (SAT.numbered (SAT.total w).formula).map (e w)
  have hn (w) : K w ≠ ⊥ := by
    intro ht
    apply SAT.numbered_ne_bot (SAT.total w).formula
    refine le_bot_iff.mp fun σ hs => ?_
    have hmem : σ.image (e w) ∈ K w := mem_map_iff.mpr ⟨σ, hs, rfl⟩
    rw [ht] at hmem
    exact (show False from hmem).elim
  have hd (w) (σ) (hs : σ ∈ K w) : σ.card ≤ 4 := by
    obtain ⟨τ, ht, rfl⟩ := mem_map_iff.mp hs
    exact card_image_le.trans (SAT.numbered_dim _ ht)
  have he : (fun w => PaperCollapsible (K w)) = SAT.threeSAT := by
    funext w
    apply propext
    rw [proposition_B_2, Collapsible.map_iff_of_injective (e w) (e w).injective,
      ← proposition_B_2, SAT.numbered_iff, SAT.total_iff]
  rw [hardness_pair_iff, ← he]
  exact h.reduces K hn hd (query_iff e)

end NeuralCodes.Cook
