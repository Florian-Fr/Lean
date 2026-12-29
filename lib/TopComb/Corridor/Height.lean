module

public import TopComb.Corridor.Longest

/-! # Measuring diameter by the index of a facet -/

@[expose] public section
noncomputable section
namespace TopComb.Corridor
open Finset SimpleGraph

variable {V : Type} [DecidableEq V] {d L : ℕ}

theorem layers [Fintype V] (K : Set (Finset V)) (hc : (dual K).Connected)
    (P : ℕ → Finset V → Prop) (ha : ∀ A ∈ K, ∃ i ≤ L, P i A)
    (hh : ∀ i ≤ L, ∀ j ≤ L, ∀ A B, P i A → P j B → A = B ∨ Touch A B → j ≤ i+1)
    (hu : ∀ i ≤ L, ∀ j ≤ L, ∀ A, P i A → P j A → i = j)
    (h₀ : ∃ A ∈ K, P 0 A) (hL : ∃ B ∈ K, P L B) : L ≤ (dual K).diam := by
  choose f hf he using fun A : K => ha A A.property
  obtain ⟨A,hA,hA'⟩ := h₀
  obtain ⟨B,hB,hB'⟩ := hL
  exact diam_ge hc f (fun X Y h => hh _ (hf X) _ (hf Y) _ _ (he X) (he Y) (.inr h.2))
    ⟨A,hA⟩ ⟨B,hB⟩ (hu _ (hf _) 0 (Nat.zero_le _) A (he _) hA')
    (hu _ (hf _) L le_rfl B (he _) hB')

/-- Every corridor of length `L` gives a pure strongly connected complex on
the given vertex set of diameter at least `L`. -/
theorem realization [Fintype V] {F : ℕ → Finset V} (h : Path F d L) (hd : 2 ≤ d) :
    ∃ K : Set (Finset V), Pure K d ∧ (dual K).Connected ∧ L ≤ (dual K).diam := by
  obtain ⟨m,G,hm,hg,hv⟩ := full h hd
  let K := {A | ∃ i ≤ m, G i = A}
  have hmem (i) (hi : i ≤ m) : G i ∈ K := ⟨i,hi,rfl⟩
  let x : K := ⟨G 0,hmem 0 (by omega)⟩
  have reach (i) (hi : i ≤ m) : (dual K).Reachable x ⟨_,hmem i hi⟩ := by
    induction i with
    | zero => exact .rfl
    | succ i ih => exact (ih (by omega)).trans ((hg.step i hi).2 |> reachable)
  have all (A : K) : (dual K).Reachable x A := by
    rcases A with ⟨A,i,hi,rfl⟩
    exact reach i hi
  have : Nonempty K := ⟨x⟩
  have hc : (dual K).Connected := ⟨fun A B => (all A).symm.trans (all B)⟩
  refine ⟨K, ⟨?_,?_⟩, hc, hm.trans (layers K hc (fun i A => G i = A) (fun _ h => h)
    ?_ ?_ ⟨_,hmem _ (Nat.zero_le _),rfl⟩ ⟨_,hmem _ le_rfl,rfl⟩)⟩
  · rintro _ ⟨i,hi,rfl⟩
    exact hg.size i hi
  · intro v
    obtain ⟨i,hi,hv⟩ := hv v
    exact ⟨_,hmem i hi,hv⟩
  · rintro i hi j hj _ _ rfl rfl (he|ht)
    · have := hg.inj (by omega) hi hj he
      omega
    · exact le_of_not_gt fun hl => hg.far i j hl hj ht
  · intro i hi j hj A he hf
    exact hg.inj (by omega) hi hj (he.trans hf.symm)

end TopComb.Corridor
