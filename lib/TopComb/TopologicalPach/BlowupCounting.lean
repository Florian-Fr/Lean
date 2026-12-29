module

public import TopComb.TopologicalPach.PatternEntropy
public import TopComb.Combinatorics.DenseBoxes

/-! # Pattern count and extraction of distinct entries
The counting steps in the proof of Mubayi's large blow-up theorem,
arXiv:2611.33108, Section 3. -/

@[expose] public section
noncomputable section
namespace TopComb.TopologicalPach

open Finset

variable {ι V κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
variable [Fintype κ] {s k : ℕ}

/-- If membership in a relation is tested by finitely many restrictions on `k` coordinates,
then the realized patterns are determined by at most `|κ| s^k` binary entries. -/
theorem card_realizedPatterns_le (A : Finset (ι → V)) (e : κ → Fin k → ι)
    (E : κ → Finset (Fin k → V))
    (hA : ∀ a, a ∈ A ↔ ∀ j, (fun l => a (e j l)) ∈ E j) :
    #(realizedPatterns A s) ≤ 2 ^ (Fintype.card κ * s^k) := by
  classical
  let Code := κ → Finset (Fin k → Fin s)
  let decode (c : Code) : Finset (ι → Fin s) :=
    univ.filter fun a => ∀ j, (fun l => a (e j l)) ∈ c j
  let code (X : ι → Fin s → V) : Code := fun j =>
    univ.filter fun b => (fun l => X (e j l) (b l)) ∈ E j
  have hsub : realizedPatterns A s ⊆ univ.image decode := by
    intro J hJ
    obtain ⟨X, _, rfl⟩ := mem_image.1 hJ
    refine mem_image.2 ⟨code X, mem_univ _, ?_⟩
    ext a
    simp [decode, code, realizedPattern, hA]
  refine (card_le_card hsub).trans (card_image_le.trans_eq ?_)
  simp [Code, Fintype.card_finset, ← pow_mul, Nat.mul_comm]

/-- An array all of whose rows have at least `t` distinct entries contains an injective
subarray of side length `t`. -/
private theorem injective_box_of_large_ranges (A : Finset (ι → V)) {s t : ℕ}
    {X : ι → Fin s → V} (hX : X ∈ boxArrays A s)
    (h : ∀ i, t ≤ Fintype.card (Set.range (X i))) :
    ∃ v : ι → Fin t → V, (∀ i, Function.Injective (v i)) ∧ v ∈ boxArrays A t := by
  classical
  have he (i : ι) : Nonempty (Fin t ↪ Set.range (X i)) :=
    Function.Embedding.nonempty_of_card_le (by simpa using h i)
  let e (i : ι) := (he i).some
  refine ⟨fun i j => (e i j).val, fun i => Subtype.val_injective.comp (e i).injective, ?_⟩
  apply mem_boxArrays.2
  intro g
  have hp (i : ι) : ∃ j, X i j = (e i (g i)).val := (e i (g i)).property
  choose j hj using hp
  convert mem_boxArrays.1 hX j using 1
  ext i
  exact (hj i).symm

private theorem small_row_count [Nonempty V] {s t : ℕ} (i : ι) :
    #{X : ι → Fin s → V | Fintype.card (Set.range (X i)) < t} *
        Fintype.card V ^ s ≤
      (Fintype.card V ^ t * t^s) * Fintype.card (ι → Fin s → V) := by
  classical
  let R := {j : ι // j ≠ i} → Fin s → V
  let e := Equiv.funSplitAt i (Fin s → V)
  let Code := ((Fin t → V) × (Fin s → Fin t)) × R
  let decode (p : Code) : ι → Fin s → V :=
    e.symm (p.1.1 ∘ p.1.2, p.2)
  have hsub : (univ.filter fun X : ι → Fin s → V => Fintype.card (Set.range (X i)) < t)
      ⊆ univ.image decode := by
    intro X hX
    have he : Nonempty (Set.range (X i) ↪ Fin t) :=
      Function.Embedding.nonempty_of_card_le (by
        simpa using (mem_filter.1 hX).2.le)
    let v := he.some
    let b : Fin s → Fin t := fun u => v ⟨X i u, ⟨u,rfl⟩⟩
    let a : Fin t → V :=
      Function.extend v Subtype.val (fun _ => Classical.choice ‹Nonempty V›)
    refine mem_image.2 ⟨((a,b), (e X).2), mem_univ _, ?_⟩
    unfold decode
    apply e.injective
    rw [e.apply_symm_apply]
    congr 1
    funext u
    change a (b u) = X i u
    exact v.injective.extend_apply Subtype.val (fun _ => Classical.choice ‹Nonempty V›)
      ⟨X i u, ⟨u, rfl⟩⟩
  have hc := (card_le_card hsub).trans card_image_le
  rw [card_univ] at hc
  have hsplit : Fintype.card (ι → Fin s → V) = Fintype.card V ^ s * Fintype.card R := by
    simpa [R, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin] using Fintype.card_congr e
  have hcode : Fintype.card Code = (Fintype.card V ^ t * t^s) * Fintype.card R := by
    simp [Code]
  rw [hcode] at hc
  calc
    _ ≤ ((Fintype.card V ^ t * t^s) * Fintype.card R) * Fintype.card V ^ s :=
      Nat.mul_le_mul_right _ hc
    _ = _ := by rw [hsplit]; ac_rfl

/-- If there is no injective box of side `t`, the full arrays of side `2t` have small
density: one row has fewer than `t` distinct entries. -/
theorem card_full_arrays_mul_le [Nonempty V] (A : Finset (ι → V)) (t : ℕ)
    (h : ¬ ∃ v : ι → Fin t → V, (∀ i, Function.Injective (v i)) ∧ v ∈ boxArrays A t) :
    #(patternArrays A (univ : Finset (ι → Fin (2*t)))) * Fintype.card V ^ t ≤
      Fintype.card ι * t^(2*t) * Fintype.card (ι → Fin (2*t) → V) := by
  classical
  let Bad (i : ι) := univ.filter fun X : ι → Fin (2*t) → V =>
    Fintype.card (Set.range (X i)) < t
  have hsub : patternArrays A (univ : Finset (ι → Fin (2*t))) ⊆ univ.biUnion Bad := by
    intro X hX
    by_contra hnot
    have hl : ∀ i, t ≤ Fintype.card (Set.range (X i)) := by
      intro i
      exact le_of_not_gt fun hi => hnot (mem_biUnion.2 ⟨i,mem_univ _,mem_filter.2 ⟨mem_univ _, hi⟩⟩)
    exact h (injective_box_of_large_ranges A (by simpa [mem_patternArrays] using hX) hl)
  have hc : #(patternArrays A (univ : Finset (ι → Fin (2*t)))) * Fintype.card V ^ (2*t) ≤
      Fintype.card ι * ((Fintype.card V ^ t * t^(2*t)) * Fintype.card (ι → Fin (2*t) → V)) := by
    calc
      _ ≤ (∑ i, #(Bad i)) * Fintype.card V ^ (2*t) :=
        Nat.mul_le_mul_right _ ((card_le_card hsub).trans card_biUnion_le)
      _ ≤ _ := by
        rw [sum_mul]
        exact (sum_le_sum fun i _ => small_row_count (s := 2*t) (t := t) i).trans_eq (by simp)
  have hn : 0 < Fintype.card V ^ t := pow_pos Fintype.card_pos _
  apply Nat.le_of_mul_le_mul_right _ hn
  convert hc using 1 <;> rw [two_mul t, pow_add] <;> ac_rfl

end TopComb.TopologicalPach
