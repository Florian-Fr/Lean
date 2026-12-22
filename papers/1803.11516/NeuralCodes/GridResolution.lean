module

public import NeuralCodes.GridSearch
public import NeuralCodes.GridBounded
public import NeuralCodes.GridMaximum

/-!
# Computability of bounds on contraction grids

For a fixed dimension bound, a computable bound on the required grid resolution as a
function only of the number of vertices is equivalent to decidability of contractibility.
One direction searches a finite collection of grids. In the other direction the decision
procedure lets the search skip negative instances before taking a maximum over all
complexes on the given vertex set.
-/

@[expose] public section

namespace NeuralCodes.Grid

open Finset

/-- Every contractible complex on `Fin n` of dimension at most `d` admits a grid
witness at a resolution no larger than `b n`. -/
def Bounds (d : ℕ) (b : ℕ → ℕ) : Prop :=
  ∀ (n : ℕ) (K : Complex n), (∀ σ ∈ K, σ.card ≤ d + 1) →
    IsContractible K → ∃ m ≤ b n, Witness K m

private def Has (L : Rows) (n m : ℕ) := ∃ v table, Check L n m v table

private theorem has_iff {n m : ℕ} {C : Code n} {L : Rows}
    (h : wordSet L = C.image (Finset.image Fin.valEmbedding)) :
    Has L n m ↔ Witness C.complex m :=
  check_iff_witness h

private theorem relabel {n : ℕ} {C : Code n} {L : Rows}
    (h : wordSet L = C.image (Finset.image Fin.valEmbedding)) :
    IsContractible (listComplex L) ↔ IsContractible C.complex := by
  rw [listComplex_eq_map Fin.valEmbedding h]
  exact (TopComb.Nerve.relabelHomeomorph _ Fin.valEmbedding).contractibleSpace_iff.symm

open Primrec in
private theorem primrec_limited :
    PrimrecPred fun p : Rows × ℕ => ∃ m ≤ p.2, Has p.1 (width p.1) m := by
  have hw : Primrec width := Primrec.succ.comp (list_sum list_flatten)
  have hr : PrimrecRel fun (m : ℕ) (L : Rows) => Has L (width L) m :=
    primrec_hasWitness.comp (snd.pair ((hw.comp snd).pair fst))
  exact (hr.exists_mem_list.comp (list_range.comp (Primrec.succ.comp snd)) fst).of_eq fun _ => by
    simp only [List.mem_range, Nat.lt_succ_iff]

/-- A computable grid bound gives a decision procedure. -/
theorem decidable_of_bound {d : ℕ} {b : ℕ → ℕ} (hb : Computable b) (h : Bounds d b) :
    ComputablePred (contractibleDim d) := by
  have hr : contractibleDim d ≤₀
      (fun p : Rows × ℕ => sparseLists (d+1) p.1 ∧ ∃ m ≤ p.2, Has p.1 (width p.1) m) := by
    have hw : Primrec width := Primrec.succ.comp (Primrec.list_sum Primrec.list_flatten)
    refine ⟨_, Computable.id.pair (hb.comp hw.to_comp), fun L => ?_⟩
    obtain ⟨C, hC⟩ := numbering L
    apply and_congr_right
    intro hs
    have hdim : C.IsSparse (d+1) := (sparseLists_iff _ hC _).mp hs
    rw [relabel hC]
    constructor
    · intro hc
      have hface (σ) (hσ : σ ∈ C.complex) : σ.card ≤ d + 1 := by
        obtain ⟨-, τ, ht, hsub⟩ := Code.mem_complex.mp hσ
        exact (card_le_card hsub).trans (hdim τ ht)
      obtain ⟨m, hm, hf⟩ := h _ _ hface hc
      exact ⟨m, hm, (has_iff hC).mpr hf⟩
    · rintro ⟨m, -, hf⟩
      exact isContractible_of_witness ((has_iff hC).mp hf)
  exact ComputablePred.computable_of_manyOneReducible hr
    (((primrec_sparseLists _).comp Primrec.fst).and primrec_limited).computablePred

private def Suitable (d : ℕ) (p : Rows × ℕ) (m : ℕ) : Prop :=
  (p.1 ∈ allCodes p.2 ∧ contractibleDim d p.1) → Has p.1 p.2 m

open Computable in
private theorem suitable_computable {d : ℕ} (h : ComputablePred (contractibleDim d)) :
    ComputablePred fun p : (Rows × ℕ) × ℕ => Suitable d p.1 p.2 := by
  classical
  have hmem : PrimrecPred fun p : (Rows × ℕ) × ℕ => p.1.1 ∈ allCodes p.1.2 :=
    (Primrec.eq.exists_mem_list.comp (primrec_allCodes.comp (Primrec.snd.comp Primrec.fst))
      (Primrec.fst.comp Primrec.fst)).of_eq fun _ => by simp
  have hc : PrimrecPred fun p : (Rows × ℕ) × ℕ => Has p.1.1 p.1.2 p.2 :=
    primrec_hasWitness.comp ((Primrec.fst.comp Primrec.fst).pair
      ((Primrec.snd.comp Primrec.fst).pair Primrec.snd))
  have htest := Primrec.and.to_comp.comp hmem.decide.to_comp (h.decide.comp (fst.comp fst))
  apply ComputablePred.computable_iff.mpr
  refine ⟨_, Primrec.or.to_comp.comp (Primrec.not.to_comp.comp htest) hc.decide.to_comp, ?_⟩
  funext p
  simp [Suitable, imp_iff_not_or]

private theorem suitable_exists (d : ℕ) (p : Rows × ℕ) : ∃ m, Suitable d p m := by
  by_cases hp : p.1 ∈ allCodes p.2 ∧ contractibleDim d p.1
  · obtain ⟨C, hC⟩ := allCodes_bounded hp.1
    obtain ⟨m, hm⟩ := witness_of_isContractible ((relabel hC).mp hp.2.2)
    exact ⟨m, fun _ => (has_iff hC).mpr hm⟩
  · exact ⟨0, fun hh => (hp hh).elim⟩

private theorem complex_of_faces {n : ℕ} (K : Complex n) [DecidablePred (· ∈ K)] :
    Code.complex (faceSet K) = K := by
  refine SetLike.ext fun σ => ?_
  rw [Code.mem_complex]
  constructor
  · rintro ⟨hne, τ, ht, hsub⟩
    exact (K.isRelLowerSet_faces (mem_faceSet.mp ht)).2 hsub hne
  · intro h
    exact ⟨(K.isRelLowerSet_faces h).1, σ, mem_faceSet.mpr h, Subset.rfl⟩

/-- A decision procedure gives a computable grid bound. One can take the pointwise
least bound, by maximizing the least resolution over all complexes on each vertex set. -/
theorem least_bound_of_decidable {d : ℕ} (h : ComputablePred (contractibleDim d)) :
    ∃ b, Computable b ∧ Bounds d b ∧ ∀ g, Bounds d g → b ≤ g := by
  classical
  let f := fun L n => Nat.find (suitable_exists d (L, n))
  have hf : Computable₂ f :=
    Computable₂.mk (Computable.find (P := Suitable d) (suitable_computable h) (suitable_exists d))
  obtain ⟨b, hb, hmax⟩ := exists_computable_maximum f hf
  refine ⟨b, hb, ?_, ?_⟩
  · intro n K hd hc
    obtain ⟨L, hl, he⟩ := mem_allCodes (faceSet K)
    have hdim : sparseLists (d+1) L :=
      (sparseLists_iff _ he _).mpr fun σ hs => hd σ (mem_faceSet.mp hs)
    have hcon : IsContractible (listComplex L) := by
      rw [relabel he, complex_of_faces]
      exact hc
    have ha := Nat.find_spec (suitable_exists d (L, n)) ⟨hl, hdim, hcon⟩
    refine ⟨f L n, (hmax n (b n)).mp le_rfl L hl, ?_⟩
    rw [← complex_of_faces K]
    exact (has_iff he).mp ha
  · intro g hg n
    apply (hmax n (g n)).mpr
    intro L hl
    by_cases hs : contractibleDim d L
    · obtain ⟨C, he⟩ := allCodes_bounded hl
      have hd := (sparseLists_iff _ he _).mp hs.1
      have hdim (σ) (hσ : σ ∈ C.complex) : σ.card ≤ d + 1 := by
        obtain ⟨-, τ, ht, hsub⟩ := Code.mem_complex.mp hσ
        exact (card_le_card hsub).trans (hd τ ht)
      obtain ⟨m, hm, hw⟩ := hg n C.complex hdim ((relabel he).mp hs.2)
      exact (Nat.find_min' (suitable_exists d (L, n)) (show Suitable d (L,n) m from
        fun _ => (has_iff he).mpr hw)).trans hm
    · exact Nat.find_min' (suitable_exists d (L, n)) (fun hh => (hs hh.2).elim)

/-- Contractibility in bounded dimension is decidable exactly when a computable
resolution bound exists. -/
theorem computable_iff_bound (d : ℕ) :
    ComputablePred (contractibleDim d) ↔ ∃ b, Computable b ∧ Bounds d b := by
  constructor
  · intro h
    obtain ⟨b, hb, hh, -⟩ := least_bound_of_decidable h
    exact ⟨b, hb, hh⟩
  · rintro ⟨b, hb, hh⟩
    exact decidable_of_bound hb hh

/-- **Theorem 4.3**, the lower bound at sparsity six is equivalent to the
existence of contractible examples exceeding every proposed computable mesh bound. -/
theorem theorem_4_3_iff_unbounded :
    ¬ ComputablePred (sparseGood 6) ↔
      ∀ b : ℕ → ℕ, Computable b → ∃ (n : ℕ) (K : Complex n),
        (∀ σ ∈ K, σ.card ≤ 5) ∧ IsContractible K ∧ ∀ m ≤ b n, ¬ Witness K m := by
  rw [theorem_4_3_undecidability_iff, computable_iff_bound]
  simp only [Bounds, not_exists, not_and, not_forall, exists_prop]

end NeuralCodes.Grid
