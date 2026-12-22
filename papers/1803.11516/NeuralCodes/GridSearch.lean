module

public import NeuralCodes.GridPrimrec
public import NeuralCodes.GridBridge
public import NeuralCodes.GridComplete
public import NeuralCodes.GridSound
public import NeuralCodes.Recognition

/-!
# Searching for a contraction

The contraction criterion gives a primitive recursive predicate of a list of generators
and a natural number coding the mesh, terminal vertex and vertex labels. Unbounded search
terminates precisely for contractible complexes. The single-complex reduction of Section 4
gives the same semidecision procedure for locally good codes.
-/

@[expose] public section

namespace NeuralCodes.Grid

open Finset

/-- A finite grid witness exists exactly when the complex is contractible. -/
theorem exists_witness_iff {n : ℕ} (K : Complex n) :
    (∃ m, Witness K m) ↔ IsContractible K :=
  ⟨fun ⟨_, h⟩ => isContractible_of_witness h, witness_of_isContractible⟩

/-- A primitive recursive upper bound on the labels in the input. -/
def width (L : Rows) : ℕ := L.flatten.sum + 1

theorem numbering (L : Rows) :
    ∃ C : Code (width L), wordSet L = C.image (Finset.image Fin.valEmbedding) := by
  let f : ℕ → Fin (width L) := fun i =>
    ⟨min i L.flatten.sum, Nat.lt_succ_of_le (min_le_right _ _)⟩
  refine ⟨(wordSet L).image (Finset.image f), ?_⟩
  rw [image_image]
  symm
  refine (image_congr (g := id) ?_).trans image_id
  intro s hs
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hs)
  change (r.toFinset.image f).image Fin.valEmbedding = r.toFinset
  rw [image_image]
  refine (image_congr (g := id) ?_).trans image_id
  intro i hi
  exact min_eq_left (List.le_sum_of_mem
    (List.mem_flatten.mpr ⟨r, hr, List.mem_toFinset.mp hi⟩))

abbrev Certificate := ℕ × ℕ × Table

/-- Check one code for a possible null homotopy on the specified generating list. -/
def trial (L : Rows) (k : ℕ) : Bool :=
  let c := (Encodable.decode (α := Certificate) k).getD (0, 0, [])
  checkBool L (width L) c.1 c.2.1 c.2.2

open Primrec in
theorem primrec_trial : Primrec₂ trial := by
  have hw : Primrec width := Primrec.succ.comp (list_sum list_flatten)
  have hc : Primrec fun k =>
      (Encodable.decode (α := Certificate) k).getD (0, 0, []) :=
    option_getD.comp Primrec.decode (const _)
  exact primrec_checkBool.comp (fst.pair ((hw.comp fst).pair (hc.comp snd)))

theorem trial_iff (L : Rows) :
    (∃ k, trial L k = true) ↔ IsContractible (listComplex L) := by
  obtain ⟨C, h⟩ := numbering L
  rw [listComplex_eq_map Fin.valEmbedding h,
    ← (show IsContractible C.complex ↔ IsContractible (C.complex.map Fin.valEmbedding) from
      (TopComb.Nerve.relabelHomeomorph _ _).contractibleSpace_iff), ← exists_witness_iff]
  constructor
  · rintro ⟨k, hk⟩
    let c := (Encodable.decode (α := Certificate) k).getD (0, 0, [])
    refine ⟨c.1, (check_iff_witness h).mp ⟨c.2.1, c.2.2, ?_⟩⟩
    exact (checkBool_eq_true_iff ..).mp hk
  · rintro ⟨m, hm⟩
    obtain ⟨v, t, ht⟩ := (check_iff_witness h).mpr hm
    refine ⟨Encodable.encode (m, v, t), ?_⟩
    simpa only [trial, Encodable.encodek, Option.getD_some] using
      (checkBool_eq_true_iff ..).mpr ht

/-- Search the natural-number encodings of contraction certificates. -/
def search (L : Rows) : Part ℕ := Nat.rfind fun k => Part.some (trial L k)

theorem search_partrec : Partrec search :=
  Partrec.rfind primrec_trial.to_comp.partrec₂

theorem search_dom (L : Rows) : (search L).Dom ↔ IsContractible (listComplex L) := by
  refine (Nat.rfind_dom (p := fun k => Part.some (trial L k))).trans ?_
  simp [← trial_iff]

/-- Contractibility is recursively enumerable, with no dimension bound. -/
theorem contractibility_re : REPred (fun L => IsContractible (listComplex L)) :=
  search_partrec.dom_re.of_eq search_dom


/-- A successful search returns the first code of a valid contraction. -/
theorem search_spec {L : Rows} {k : ℕ} (hk : k ∈ search L) :
    trial L k = true ∧ ∀ j < k, trial L j = false := by
  have hs := Nat.rfind_spec (p := fun i => Part.some (trial L i)) hk
  refine ⟨(Part.mem_some_iff.mp hs).symm, fun j hj => ?_⟩
  exact (Part.mem_some_iff.mp (Nat.rfind_min (p := fun i => Part.some (trial L i)) hk hj)).symm

/-- A computable reduction preserves semidecidability. -/
private theorem preimage_re {P Q : Rows → Prop} (hr : P ≤₀ Q) (hq : REPred Q) : REPred P := by
  obtain ⟨f, hf, he⟩ := hr
  rw [show P = fun L => Q (f L) from funext fun L => propext (he L)]
  exact Partrec.comp hq hf

private theorem restricted_re {P : Rows → Prop} (hp : PrimrecPred P) :
    REPred (fun L => P L ∧ IsContractible (listComplex L)) := by
  classical
  refine preimage_re ⟨_, (Primrec.ite hp Primrec.id (Primrec.const [])).to_comp, ?_⟩
    contractibility_re
  intro L
  by_cases h : P L
  · simp [h]
  · have hv : listComplex [] = ⊥ := JoinQueries.bot_of_flatten rfl
    simp [h, hv, not_contractible_bot]

/-- The contractibility problem of Lemma 4.2 is recursively enumerable. -/
theorem exactContractible_re (d : ℕ) : REPred (exactContractible d) := by
  apply preimage_re (exactContractible_manyOneEquiv d).1
  exact restricted_re (primrec_sparseLists (d + 1))

/-- The single link test gives a partial recursive search on codes, without a
sparsity bound. -/
def searchLinks (L : Rows) : Part ℕ := search (linkTest L)

theorem searchLinks_partrec : Partrec searchLinks :=
  search_partrec.comp primrec_linkTest.to_comp

theorem searchLinks_dom (L : Rows) : (searchLinks L).Dom ↔ goodLists L :=
  (search_dom _).trans (isContractible_linkTest_iff L)

theorem localGoodness_re : REPred goodLists :=
  searchLinks_partrec.dom_re.of_eq searchLinks_dom

/-- Positive instances of Theorem 4.3 at every bound `d + 2` are semidecidable. -/
theorem sparseGood_re (d : ℕ) : REPred (sparseGood (d + 2)) :=
  preimage_re (exactContractible_manyOneEquiv_sparseGood d).2 (exactContractible_re d)

theorem sparseGoodCover_re (d : ℕ) : REPred (sparseGoodCover (d + 2)) :=
  preimage_re (theorem_4_3_goodCover d).2 (exactContractible_re d)

/-- With the positive search available, the lower bound in Theorem 4.3 is equivalent
to the absence of a semidecision procedure for negative instances of Lemma 4.2. -/
theorem theorem_4_3_iff_not_re_noncontractible :
    ¬ ComputablePred (sparseGood 6) ↔ ¬ REPred (fun L => ¬ exactContractible 4 L) := by
  rw [← lemma_4_2_iff_theorem_4_3, ComputablePred.computable_iff_re_compl_re',
    and_iff_right (exactContractible_re 4)]

end NeuralCodes.Grid
