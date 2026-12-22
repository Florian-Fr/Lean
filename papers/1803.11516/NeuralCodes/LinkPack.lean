module

public import NeuralCodes.LinkCertificate

/-!
# Combining certificates of individual links

A free pair of the link at `σ` is tagged by adjoining `σ` to its lower face. Containment
of the lower face in the upper face and disjointness of the upper face from `σ` let
the two tracks recover the tag and the original pair. Concatenating the tagged lists
costs at most one row of the joint certificate per original pair.
-/

@[expose] public section

namespace NeuralCodes.LinkCert

open OrderCert Finset

variable {m : ℕ}

private theorem zip_vec (f : Bool → Bool → Bool) (a b : Fin m → Bool) :
    List.zipWith f (List.ofFn a) (List.ofFn b) = List.ofFn (fun i => f (a i) (b i)) := by
  induction m with
  | zero => simp
  | succ n ih => simp only [List.ofFn_succ, List.zipWith_cons_cons, ih]

private def tagPair (σ : Finset (Fin m)) (p : Entry (Fin m)) : Entry (Fin m) :=
  (σ ∪ p.1, p.2)

private theorem read_tag {σ : Finset (Fin m)} {p : Entry (Fin m)} (hp : p.1 ⊆ p.2)
    (hd : Disjoint σ p.2) :
    key (row (tagPair σ p)) = vec σ ∧ clean (row (tagPair σ p)) = row p := by
  have h₁ (i : Fin m) : i ∈ p.1 → i ∈ p.2 := fun h => hp h
  have h₂ (i : Fin m) : i ∈ σ → i ∉ p.2 := fun h => disjoint_left.mp hd h
  simp only [key, clean, row, vec, tagPair, zip_vec, List.ofFn_inj, Prod.mk.injEq]
  refine ⟨?_, ?_, rfl⟩ <;> funext i <;>
    by_cases hi : i ∈ σ <;> by_cases hj : i ∈ p.1
  all_goals
    simp only [mem_union]
    grind

private theorem tagged_group (σ τ : Finset (Fin m)) (L : List (Entry (Fin m)))
    (h : ∀ p ∈ L, p.1 ⊆ p.2 ∧ Disjoint σ p.2) :
    group (vec τ) ((L.map (tagPair σ)).map row) =
      if σ = τ then L.map row else [] := by
  induction L with
  | nil => simp [group]
  | cons p L ih =>
    obtain ⟨hp, hd⟩ := h p (by simp)
    obtain ⟨hk, hc⟩ := read_tag hp hd
    have hi := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    unfold group at *
    simp only [List.map_cons, List.filter_cons, hk, decide_eq_true_eq, vec_eq]
    split <;> simp only [List.map_cons, hc, hi] <;> split <;> first | rfl | contradiction

private theorem combine (S : Finset (Finset (Fin m)))
    (E : Finset (Fin m) → List (Entry (Fin m)))
    (h : ∀ σ ∈ S, ∀ p ∈ E σ, p.1 ⊆ p.2 ∧ Disjoint σ p.2) :
    ∃ L : List (Entry (Fin m)), L.length = ∑ σ ∈ S, (E σ).length ∧
      ∀ σ, group (vec σ) (L.map row) = if σ ∈ S then (E σ).map row else [] := by
  induction S using Finset.induction_on with
  | empty => exact ⟨[], by simp, fun σ => by simp [group]⟩
  | @insert σ S hs ih =>
    obtain ⟨L, hl, hg⟩ := ih (fun τ ht => h τ (mem_insert_of_mem ht))
    refine ⟨(E σ).map (tagPair σ) ++ L, ?_, fun τ => ?_⟩
    · rw [List.length_append, List.length_map, hl, sum_insert hs]
    have ha (r : List BitPair) :
        group (vec τ) (r ++ L.map row) = group (vec τ) r ++ group (vec τ) (L.map row) := by
      simp only [group, List.filter_append, List.map_append]
    rw [List.map_append, ha, tagged_group σ τ _ (h σ (mem_insert_self _ _)), hg]
    by_cases he : σ = τ
    · subst τ
      simp [hs]
    · simp [he, Ne.symm he]

/-- All the tagged link certificates fit on one tape with at most `m + 1` symbols
per pair. Selecting the rows of a missing face recovers its certificate in order. -/
theorem pack_links (w : Tape) (S : Finset (Finset (Fin m)))
    (E : Finset (Fin m) → List (Entry (Fin m)))
    (h : ∀ σ ∈ S, ∀ p ∈ E σ, p.1 ⊆ p.2 ∧ Disjoint σ p.2)
    (hn : ∀ σ ∈ S, E σ ≠ []) :
    ∃ c : ProofTape, c.length ≤ (∑ σ ∈ S, (E σ).length) * (m + 1) ∧
      ∀ σ ∈ S, group (vec σ) (pairs (pack w c)) = (E σ).map row := by
  obtain ⟨L, hl, hg⟩ := combine S E h
  have hr (σ) (hs : σ ∈ S) : group (vec σ) (L.map row) = (E σ).map row :=
    (hg σ).trans (ite_eq_left hs)
  by_cases he : L = []
  · refine ⟨[], Nat.zero_le _, fun σ hs => ?_⟩
    have ht := hr σ hs
    rw [he] at ht
    exact (hn σ hs (List.map_eq_nil_iff.mp ht.symm)).elim
  obtain ⟨c, hc, hL⟩ := exists_proofTape w L he
  exact ⟨c, hl ▸ hc, fun σ hs => by rw [hL]; exact hr σ hs⟩

end NeuralCodes.LinkCert
