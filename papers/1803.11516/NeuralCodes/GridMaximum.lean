module

public import NeuralCodes.GridEnumeration

/-!
# A uniform bound over the finite enumeration of codes

For a computable grid size assigned to each code, maximize that size over a list of
codes by recursion on the length. The resulting bound depends only on the number of
vertices.
-/

@[expose] public section

namespace NeuralCodes.Grid

private def prefixMax (g : ℕ → List Rows) (f : Rows → ℕ → ℕ) (n : ℕ) : ℕ → ℕ :=
  Nat.rec 0 fun i a => max a (f ((g n).getD i []) n)

open Computable in
private theorem computable_max (g : ℕ → List Rows) (hg : Computable g)
    (f : Rows → ℕ → ℕ) (hf : Computable₂ f) :
    Computable fun n => prefixMax g f n (g n).length := by
  have step : Computable₂ fun (n : ℕ) (p : ℕ × ℕ) => max p.2 (f ((g n).getD p.1 []) n) :=
    Primrec.nat_max.to_comp.comp (snd.comp snd)
      (hf.comp ((Primrec.list_getD []).to_comp.comp (hg.comp fst) (fst.comp snd)) fst)
  exact nat_rec (list_length.comp hg) (const 0) step

private theorem le_prefixMax (g : ℕ → List Rows) (f : Rows → ℕ → ℕ) (n i k : ℕ)
    (hi : i < k) : f ((g n).getD i []) n ≤ prefixMax g f n k := by
  induction k with
  | zero => omega
  | succ k ih =>
    change _ ≤ max (prefixMax g f n k) (f ((g n).getD k []) n)
    by_cases he : i = k
    · subst i
      exact le_max_right _ _
    · exact (ih (by omega)).trans (le_max_left _ _)

private theorem mem_le_max (g : ℕ → List Rows) (f : Rows → ℕ → ℕ) (n : ℕ) (L : Rows)
    (h : L ∈ g n) : f L n ≤ prefixMax g f n (g n).length := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp h
  simpa only [List.getD, List.getElem?_eq_getElem hi, Option.getD_some] using
    le_prefixMax g f n i _ hi

private theorem max_le_bound (g : ℕ → List Rows) (f : Rows → ℕ → ℕ) (n r : ℕ)
    (h : ∀ L ∈ g n, f L n ≤ r) :
    ∀ k ≤ (g n).length, prefixMax g f n k ≤ r := by
  intro k
  induction k with
  | zero => exact fun _ => Nat.zero_le _
  | succ k ih =>
    intro hk
    change max (prefixMax g f n k) (f ((g n).getD k []) n) ≤ r
    refine max_le (ih (by omega)) ?_
    have hi : k < (g n).length := hk
    simpa only [List.getD, List.getElem?_eq_getElem hi, Option.getD_some] using
      h _ (List.getElem_mem hi)

/-- The largest value returned on the codes with `n` labels is computable in `n`. -/
theorem exists_computable_maximum (f : Rows → ℕ → ℕ) (hf : Computable₂ f) :
    ∃ b : ℕ → ℕ, Computable b ∧ ∀ n r, b n ≤ r ↔ ∀ L ∈ allCodes n, f L n ≤ r := by
  refine ⟨_, computable_max allCodes primrec_allCodes.to_comp f hf, fun n r => ?_⟩
  constructor
  · exact fun hb L hL => (mem_le_max allCodes f n L hL).trans hb
  · exact fun h => max_le_bound allCodes f n r h _ le_rfl

/-- Uniformize a computable choice of grid size in the contractibility test of Lemma 4.2. -/
theorem exists_computable_bound (f : Rows → ℕ → ℕ) (hf : Computable₂ f) :
    ∃ b : ℕ → ℕ, Computable b ∧ ∀ (n : ℕ) (L : Rows), L ∈ allCodes n → f L n ≤ b n := by
  obtain ⟨b, hb, hmax⟩ := exists_computable_maximum f hf
  exact ⟨b, hb, fun n => (hmax n (b n)).mp le_rfl⟩

end NeuralCodes.Grid
