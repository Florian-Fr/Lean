module

public import TopComb.KneserProducts.Graphs
public import TopComb.KneserProducts.Uniform

@[expose] public section

/-!
# Multiple Kneser graphs

Multiple Kneser graphs have vertices the bases of truncations of partition
matroids. The ordered alternation bound for an interval ordering of the
classes gives the altermatic equality, including the edgeless case.
-/

noncomputable section

namespace TopComb.KneserProducts

open SimpleGraph Finset
open scoped ENat

lemma one_altermatic {V : Type*} {G : SimpleGraph V} (h : G.chromaticNumber = 1) :
    G.chromaticNumber = altermatic G := by
  refine le_antisymm ?_ (altermatic_le _)
  obtain ⟨e, ⟨v⟩⟩ := chromaticNumber_eq_one_iff.mp h
  subst G
  let F := kSets 1 1
  have ne : ∅ ∉ F := by simp [F, mem_kSets]
  have full (s : F) : s.val = univ :=
    eq_univ_of_card _ ((mem_kSets.mp s.property).trans (Fintype.card_fin _).symm)
  let A : Representation (⊥ : SimpleGraph V) :=
    { ground := Fin 1
      finite := inferInstance
      edges := F
      ne := ne
      forward := ⟨fun _ => v, fun {s t} a =>
        (a.1 (Subtype.ext ((full s).trans (full t).symm))).elim⟩
      backward := ⟨fun _ => ⟨univ, by simp [F, mem_kSets]⟩, fun {_ _} a => a.elim⟩ }
  refine le_trans ?_ (le_iSup (fun R : Representation (⊥ : SimpleGraph V) =>
    (R.deficit : ℕ∞)) A)
  rw [h]
  suffices (1 : ℕ) ≤ Fintype.card (Fin 1) - alternationNumber 2 0 F by
    exact_mod_cast (show 1 ≤ A.deficit from this)
  exact le_trans (by unfold F; rw [colorabilityDefect_kSets 2 1 le_rfl])
    (colorabilityDefect_le_card_sub_alternationNumber (by decide : 0 < 2))

variable {α β ι κ : Type} [Fintype α] [Fintype β] [Fintype ι] [Fintype κ]
variable [DecidableEq ι] [DecidableEq κ] {k l : ℕ}

/-- Altermatic equality for the Kneser graphs of truncations of partition matroids. -/
theorem multiple_altermatic (col : α → ι) (s : ι → ℕ) (hk : 1 ≤ k) :
    (kneserGraph (multipleKSets col s k)).chromaticNumber =
      altermatic (kneserGraph (multipleKSets col s k)) := by
  let F := multipleKSets col s k
  have ne : ∅ ∉ F := empty_notMem_multipleKSets hk
  have eh : (kneserGraph F).chromaticNumber = familyChromatic 2 F :=
    chromaticNumber_kneserGraph_eq_familyChromatic ne
  by_cases one : familyChromatic 2 F = 1
  · exact one_altermatic (by rw [eh, one, Nat.cast_one])
  refine le_antisymm ?_ (altermatic_le _)
  apply le_trans _ (deficit_le ne)
  rw [eh, ENat.natCast_le_natCast]
  obtain ⟨J, hj, eq⟩ := exists_eq_multipleKneserBound 2 col s k
  have hi : familyChromatic 2 F ≤ 1 + (Fintype.card α - multipleKneserBound 2 col s k) := by
    apply familyChromatic_le
    apply familyColorable_multipleKSets le_rfl hk hj
    rw [← eq]
    omega
  obtain ⟨_, ord⟩ := exists_linearOrder_forall_fiber col
  have ha : alternationNumber 2 0 F < multipleKneserBound 2 col s k :=
    (alternationNumber_le_orderAlternation _ _ _).trans_lt
      (orderAlternation_two_multipleKSets_lt hk ord)
  omega

/-- Hedetniemi's equality for two multiple Kneser graphs, §3.2(3). -/
theorem multiple_product (a : α → ι) (b : β → κ) (s : ι → ℕ) (t : κ → ℕ)
    (hk : 1 ≤ k) (hl : 1 ≤ l) :
    (tensor (kneserGraph (multipleKSets a s k))
      (kneserGraph (multipleKSets b t l))).chromaticNumber =
      min (kneserGraph (multipleKSets a s k)).chromaticNumber
        (kneserGraph (multipleKSets b t l)).chromaticNumber :=
  tensor_chromatic (multiple_altermatic a s hk) (multiple_altermatic b t hl)

end TopComb.KneserProducts
