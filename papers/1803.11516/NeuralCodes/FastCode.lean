module

public import NeuralCodes.NetworkDecide
public import NeuralCodes.Numbering

/-!
# Direct construction of cone codes of formulas

The enumeration of the faces in the component simplices yields a code without a search
through the powerset of the numbered ambient vertex set. Each face contributes a base
word and a word containing the apex.
-/

@[expose] public section

open PreAbstractSimplicialComplex Finset

namespace NeuralCodes.SAT

variable {m n : ℕ} (φ : Formula m n)

/-- Translate each enumerated face to indices in a common vertex table. -/
def numberedFaces : Finset (Finset (Fin (vertices φ).card)) :=
  let table := Vector.ofFn (label (vertices φ))
  (networkFaces φ).image fun τ => univ.filter fun i => table[i.val] ∈ τ

private theorem recover_face (σ : Finset (Fin (vertices φ).card)) :
    (univ.filter fun i : Fin (vertices φ).card =>
      (Vector.ofFn (label (vertices φ)))[i.val] ∈ σ.image (label (vertices φ))) = σ := by
  ext i
  simp [mem_image, (label (vertices φ)).injective.eq_iff]

/-- The resulting family represents the complex on the numbered vertex set. -/
theorem mem_numberedFaces {σ : Finset (Fin (vertices φ).card)} :
    σ ∈ numberedFaces φ ↔ σ ∈ numbered φ := by
  rw [numberedFaces, mem_image]
  constructor
  · rintro ⟨τ, ht, rfl⟩
    have h := (mem_networkFaces φ).mp ht
    rw [← numbered_map φ] at h
    obtain ⟨ρ, hr, rfl⟩ := mem_map_iff.mp h
    rwa [recover_face]
  · intro hs
    exact ⟨_, (mem_networkFaces φ).mpr ((mem_numbered φ).mp hs), recover_face φ σ⟩

/-- The enumeration agrees with the face set defined by exhaustive membership tests. -/
theorem numberedFaces_eq [DecidablePred (· ∈ numbered φ)] :
    numberedFaces φ = faceSet (numbered φ) :=
  Finset.ext fun _ => (mem_numberedFaces φ).trans mem_faceSet.symm

/-- Numbering preserves the exact count of distinct faces. -/
theorem numberedFaces_card : (numberedFaces φ).card = (networkFaces φ).card := by
  have hn : (networkFaces φ : Set _) = (network φ).faces :=
    Set.ext fun _ => mem_networkFaces φ
  have ht : (numberedFaces φ : Set _) = (numbered φ).faces :=
    Set.ext fun _ => mem_numberedFaces φ
  rw [← Set.ncard_coe_finset (networkFaces φ), ← Set.ncard_coe_finset (numberedFaces φ),
    ht, hn, ← numbered_map φ, faces_map,
    Set.ncard_image_of_injective _ (image_injective (label (vertices φ)).injective)]

/-- The enumeration respects the bound on the number of faces. -/
theorem numberedFaces_bound : (numberedFaces φ).card ≤ faceBound m n :=
  (numberedFaces_card φ).trans_le (networkFaces_bound φ)

/-- Append a last coordinate, absent or present. Lowering the result recovers
the input, so either operation preserves distinct faces. -/
def copyFace {d : ℕ} (apex : Bool) : Finset (Fin d) ↪ Finset (Fin (d + 1)) where
  toFun σ := if apex then insert (Fin.last d) (σ.image Fin.castSucc)
    else σ.image Fin.castSucc
  inj' := by
    intro σ τ he
    cases apex <;> simpa only [Bool.false_eq_true, ↓reduceIte, lower_insert_last, lower_image]
      using congrArg lower he

theorem copies_disjoint {d : ℕ} (s : Finset (Finset (Fin d))) :
    Disjoint (s.map (copyFace false)) (s.map (copyFace true)) := by
  apply disjoint_left.mpr
  intro ρ hb hc
  obtain ⟨σ, -, rfl⟩ := Finset.mem_map.mp hb
  obtain ⟨τ, -, ht⟩ := Finset.mem_map.mp hc
  have ha : Fin.last d ∈ copyFace true τ := mem_insert_self _ _
  rw [ht] at ha
  obtain ⟨i, -, hi⟩ := mem_image.mp ha
  exact Fin.castSucc_ne_last i hi

/-- Form the cone code of Theorem 5.18 of arXiv:1803.11516 directly from the face enumeration.
The two embedded copies are disjoint, so concatenation requires no duplicate checks. -/
def formulaCode : Code ((vertices φ).card + 1) :=
  let faces := numberedFaces φ
  insert ∅ ((faces.map (copyFace false)).disjUnion (faces.map (copyFace true))
    (copies_disjoint faces))

/-- The directly generated code is the cone code of the formula complex. -/
theorem formulaCode_eq [DecidablePred (· ∈ numbered φ)] :
    formulaCode φ = coneCode (numbered φ) := by
  simp only [formulaCode, numberedFaces_eq, disjUnion_eq_union, Finset.map_eq_image]
  rfl

/-- The empty word is distinct from both words of every nonempty face. The apex
separates the two copies of the face family. -/
theorem formulaCode_card : (formulaCode φ).card = 2 * (numberedFaces φ).card + 1 := by
  unfold formulaCode
  dsimp only
  rw [card_insert_of_notMem, card_disjUnion, card_map, card_map, two_mul]
  intro he
  rcases mem_disjUnion.mp he with hb | hc
  · obtain ⟨σ, hs, e⟩ := Finset.mem_map.mp hb
    have hn := ((numbered φ).isRelLowerSet_faces ((mem_numberedFaces φ).mp hs)).1
    exact hn.ne_empty (image_eq_empty.mp e)
  · obtain ⟨σ, -, e⟩ := Finset.mem_map.mp hc
    exact (insert_nonempty _ _).ne_empty e

/-- A bound on the number of codewords in terms of the formula parameters. -/
theorem formulaCode_bound : (formulaCode φ).card ≤ 2 * faceBound m n + 1 := by
  rw [formulaCode_card]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (numberedFaces_bound φ)) _

end NeuralCodes.SAT
