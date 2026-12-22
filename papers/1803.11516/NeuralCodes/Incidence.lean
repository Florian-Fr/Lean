module

public import NeuralCodes.ConeMachine
public import NeuralCodes.EmptyWord
public import NeuralCodes.Reductions

/-!
# Incidence tapes for the cone reductions

Each row has one bit for each vertex, followed by a delimiter. A nonempty list of rows encodes
a code independently of row order and repetition. The width is recovered from the first row,
including when there are zero vertices. For complexes the rows list all nonempty faces.

On this representation the cone machine writes the cone code with the empty word omitted.
This omission preserves local goodness and local greatness.
-/

@[expose] public section

namespace NeuralCodes

/-- Incidence bits `some b` and row delimiters `none`. -/
abbrev Tape := List (Option Bool)

/-- The incidence vector of a set of vertices, followed by a delimiter. -/
def incidenceRow {m : ℕ} (σ : Finset (Fin m)) : Tape :=
  List.ofFn (fun i => some (decide (i ∈ σ))) ++ [none]

/-- The rows of `w` form a nonempty enumeration of the codewords of `C`. -/
def Encodes {m : ℕ} (C : Code m) (w : Tape) : Prop :=
  ∃ L : List (Finset (Fin m)), L ≠ [] ∧ L.toFinset = C ∧ L.flatMap incidenceRow = w

variable {m : ℕ} {C D : Code m} {w : Tape}

/-- Every nonempty code has an incidence tape. -/
theorem exists_tape (h : C.Nonempty) : ∃ w, Encodes C w :=
  ⟨_, C.toList, mt Finset.toList_eq_nil.mp h.ne_empty, C.toList_toFinset, rfl⟩

theorem Encodes.nonempty (h : Encodes C w) : C.Nonempty := by
  obtain ⟨L, hL, rfl, -⟩ := h
  obtain ⟨σ, hσ⟩ := L.exists_mem_of_ne_nil hL
  exact ⟨σ, List.mem_toFinset.mpr hσ⟩

/-- Counting the symbols before the first delimiter determines the number of vertices. -/
theorem Encodes.width (h : Encodes C w) : (w.takeWhile Option.isSome).length = m := by
  obtain ⟨L, hL, -, rfl⟩ := h
  cases L with
  | nil => contradiction
  | cons σ L =>
    rw [List.flatMap_cons, incidenceRow, List.append_assoc, List.takeWhile_append_of_pos]
    · simp
    · intro a ha
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
      rfl

private theorem incidenceRow_injective : Function.Injective (@incidenceRow m) := by
  intro σ τ h
  have he := List.ofFn_injective (List.append_cancel_right h)
  ext i
  exact decide_eq_decide.mp (Option.some.inj (congrFun he i))

private theorem rows_injective :
    Function.Injective (fun L : List (Finset (Fin m)) => L.flatMap incidenceRow) := by
  intro L
  induction L with
  | nil =>
    intro M he
    cases M with
    | nil => rfl
    | cons τ M => simp [incidenceRow] at he
  | cons σ L ih =>
    intro M he
    cases M with
    | nil => simp [incidenceRow] at he
    | cons τ M =>
      simp only [List.flatMap_cons] at he
      obtain ⟨hrow, htail⟩ := List.append_inj he (by simp [incidenceRow])
      rw [incidenceRow_injective hrow, ih htail]

/-- An incidence tape determines its code. -/
theorem Encodes.unique (h : Encodes C w) (h' : Encodes D w) : C = D := by
  obtain ⟨L, -, rfl, rfl⟩ := h
  obtain ⟨M, -, rfl, he⟩ := h'
  exact congrArg List.toFinset (rows_injective he.symm)

private def liftRow (b : Bool) (σ : Finset (Fin m)) : Finset (Fin (m + 1)) :=
  if b then insert (Fin.last m) (σ.image Fin.castSucc) else σ.image Fin.castSucc

private theorem incidenceRow_lift (b : Bool) (σ : Finset (Fin m)) :
    incidenceRow (liftRow b σ) = (incidenceRow σ).flatMap (tag b) := by
  have he : ∀ i : Fin m, i.castSucc ∈ liftRow b σ ↔ i ∈ σ := by
    intro i
    cases b <;> simp [liftRow, Fin.castSucc_ne_last]
  have hb : decide (Fin.last m ∈ liftRow b σ) = b := by
    cases b <;> simp [liftRow, Fin.castSucc_ne_last]
  have ht : (List.ofFn (fun i => some (decide (i ∈ σ)))).flatMap (tag b) =
      List.ofFn (fun i => some (decide (i ∈ σ))) := by
    refine (List.flatMap_congr ?_).trans (List.flatMap_singleton' _)
    intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    rfl
  rw [incidenceRow, List.ofFn_succ', List.concat_eq_append, incidenceRow, List.flatMap_append,
    ht, List.flatMap_singleton]
  simp [he, hb, tag]

private theorem liftRows (L : List (Finset (Fin m))) :
    (L.map (liftRow false) ++ L.map (liftRow true)).flatMap incidenceRow =
      coneTape (L.flatMap incidenceRow) := by
  simp only [List.flatMap_append, List.flatMap_map, incidenceRow_lift, coneTape,
    List.flatMap_assoc]

variable {K : _root_.PreAbstractSimplicialComplex (Fin m)} [DecidablePred (· ∈ K)]

/-- The machine's output lists each input face twice, without and with the cone vertex. -/
theorem Encodes.coneTape (h : Encodes (faceSet K) w) :
    Encodes ((coneCode K).erase ∅) (NeuralCodes.coneTape w) := by
  obtain ⟨L, hL, he, rfl⟩ := h
  refine ⟨_, ?_, ?_, liftRows L⟩
  · simp [hL]
  · have hne : ∅ ∉ (faceSet K).image (fun σ => σ.image Fin.castSucc) ∪
        (faceSet K).image (fun σ => insert (Fin.last m) (σ.image Fin.castSucc)) := by
      rintro h
      rcases Finset.mem_union.mp h with h | h
      · obtain ⟨σ, hσ, heq⟩ := Finset.mem_image.mp h
        exact ((K.isRelLowerSet_faces (mem_faceSet.mp hσ)).1.image _).ne_empty heq
      · obtain ⟨σ, -, heq⟩ := Finset.mem_image.mp h
        exact Finset.insert_ne_empty _ _ heq
    rw [coneCode, Finset.erase_insert hne, ← he]
    ext σ
    simp [liftRow]

/-- The tape transformation implements both cone reductions and raises the sparsity bound
by one relative to the largest face size. -/
theorem coneTape_correct (h : Encodes (faceSet K) w) :
    ∃ C : Code (m + 1), Encodes C (coneTape w) ∧ (C.LocallyGood ↔ IsContractible K) ∧
      (C.LocallyGreat ↔ PaperCollapsible K) ∧
      ∀ d, (∀ σ ∈ K, σ.card ≤ d + 1) → C.IsSparse (d + 2) := by
  have hK : K ≠ ⊥ := by
    obtain ⟨σ, hσ⟩ := h.nonempty
    have hs := mem_faceSet.mp hσ
    intro he
    rw [he] at hs
    exact hs
  refine ⟨_, h.coneTape, ?_, ?_, ?_⟩
  · exact (Code.locallyGood_iff_of_erase_eq Finset.erase_idem).trans (theorem_4_3_reduction hK)
  · exact (Code.locallyGreat_iff_of_erase_eq Finset.erase_idem).trans (theorem_5_18_reduction hK)
  · exact fun _ hd σ hσ => coneCode_isSparse hd σ (Finset.mem_erase.mp hσ).2

end NeuralCodes
