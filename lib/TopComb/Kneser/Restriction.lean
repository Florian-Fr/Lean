module

public import TopComb.Kneser.Stable
public import Mathlib.Data.Finset.Sort

@[expose] public section

/-!
# Restrictions of Kneser families and cyclic stability

A family restricted to a finite subset is renumbered in its induced order. Increasing
embeddings of finite cyclically ordered sets do not decrease directed cyclic distances,
so stable sets in a restriction remain stable in the original ground set. These are the
transport facts used in Lemma 3.5 and the proof of Theorem 4.2 of arXiv:1710.09434.
-/

noncomputable section

open Finset

namespace TopComb

private theorem orderEmbedding_gap_le {m n : ℕ} (e : Fin m ↪o Fin n) (i j : Fin m)
    (hij : i ≤ j) : j.val - i.val ≤ (e j).val - (e i).val := by
  let g : Fin (j.val - i.val) → Fin m := fun t => ⟨i.val + t.val, by
    have := t.isLt
    have := j.isLt
    omega⟩
  have hgi (t : Fin (j.val - i.val)) : i ≤ g t := by
    change i.val ≤ i.val + t.val
    omega
  have hgj (t : Fin (j.val - i.val)) : g t < j := by
    change i.val + t.val < j.val
    have := t.isLt
    change i.val ≤ j.val at hij
    omega
  let f : Fin (j.val - i.val) → Fin ((e j).val - (e i).val) := fun t =>
    ⟨(e (g t)).val - (e i).val, by
      have hi : (e i).val ≤ (e (g t)).val := e.monotone (hgi t)
      have hj : (e (g t)).val < (e j).val := e.strictMono (hgj t)
      omega⟩
  have hf : Function.Injective f := by
    intro a b hab
    have heq := congrArg Fin.val hab
    change (e (g a)).val - (e i).val = (e (g b)).val - (e i).val at heq
    have ha : (e i).val ≤ (e (g a)).val := e.monotone (hgi a)
    have hb : (e i).val ≤ (e (g b)).val := e.monotone (hgi b)
    have hg : g a = g b := e.injective (Fin.ext (by omega))
    have hval := congrArg Fin.val hg
    change i.val + a.val = i.val + b.val at hval
    exact Fin.ext (by omega)
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f hf

/-- An order embedding `Fin m ↪o Fin n` moves the `i`-th point at least `i` up and leaves at least
`m - 1 - i` points after it. -/
theorem orderEmbedding_endpoint_bounds {m n : ℕ} (e : Fin m ↪o Fin n)
    (i : Fin m) : i.val ≤ (e i).val ∧ (e i).val + m ≤ n + i.val := by
  have hm : 0 < m := lt_of_le_of_lt (Nat.zero_le _) i.isLt
  let first : Fin m := ⟨0, hm⟩
  let last : Fin m := ⟨m - 1, by omega⟩
  have hfirst : first ≤ i := Nat.zero_le i.val
  have hlast : i ≤ last := by change i.val ≤ m - 1; have := i.isLt; omega
  have h₁ := orderEmbedding_gap_le e first i hfirst
  have h₂ := orderEmbedding_gap_le e i last hlast
  have h₃ : (e i).val ≤ (e last).val := e.monotone hlast
  have h₄ := (e last).isLt
  simp only [first, last, Nat.sub_zero] at h₁ h₂
  have := i.isLt
  omega

/-- Stability in the cyclic order of a subset implies stability in the ambient cyclic order.
The restriction step in Lemma 3.5 and Theorem 4.2 of arXiv:1710.09434. -/
theorem IsStable.map_orderEmbedding {m n s : ℕ} (e : Fin m ↪o Fin n)
    {σ : Finset (Fin m)} (hσ : IsStable s σ) : IsStable s (σ.map e.toEmbedding) := by
  intro x hx y hy hxy
  obtain ⟨i, hi, rfl⟩ := mem_map.mp hx
  obtain ⟨j, hj, rfl⟩ := mem_map.mp hy
  have hij : i ≠ j := fun h => hxy (congrArg e h)
  have hs := hσ i hi j hj hij
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hlt' : (e i).val < (e j).val := e.strictMono hlt
    have hgap := orderEmbedding_gap_le e i j hlt.le
    have hi' := i.isLt
    have hj' := j.isLt
    have hei := (e i).isLt
    have hej := (e j).isLt
    have he₁ : (j.val + m - i.val) % m = j.val - i.val := by
      rw [show j.val + m - i.val = (j.val - i.val) + m by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have he₂ : ((e j).val + n - (e i).val) % n = (e j).val - (e i).val := by
      rw [show (e j).val + n - (e i).val = ((e j).val - (e i).val) + n by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [he₁] at hs
    change s ≤ ((e j).val + n - (e i).val) % n
    rw [he₂]
    omega
  · have hgt' : (e j).val < (e i).val := e.strictMono hgt
    have hi' := i.isLt
    have hj' := j.isLt
    have hei := (e i).isLt
    have hej := (e j).isLt
    have hb₁ := (orderEmbedding_endpoint_bounds e i).2
    have hb₂ := (orderEmbedding_endpoint_bounds e j).1
    rw [Nat.mod_eq_of_lt (by omega)] at hs
    change s ≤ ((e j).val + n - (e i).val) % n
    rw [Nat.mod_eq_of_lt (by omega)]
    omega

/-- The family of members contained in `E`, renumbered in the induced order on `E`.
This is the restriction used in the proof of Theorem 4.2 of arXiv:1710.09434. -/
def restrictFamily {n : ℕ} (F : Set (Finset (Fin n))) (E : Finset (Fin n)) :
    Set (Finset (Fin E.card)) :=
  {σ | σ.map (E.orderEmbOfFin rfl).toEmbedding ∈ F}

/-- Restriction preserves the absence of the empty set. -/
theorem empty_not_mem_restrictFamily {n : ℕ} {F : Set (Finset (Fin n))}
    (hF : ∅ ∉ F) (E : Finset (Fin n)) : ∅ ∉ restrictFamily F E := by
  simpa only [restrictFamily, Set.mem_ofPred_eq, map_empty] using hF

/-- Every renumbered subset maps into the restricting ground set. -/
theorem map_orderEmbOfFin_subset {n : ℕ} (E : Finset (Fin n))
    (σ : Finset (Fin E.card)) : σ.map (E.orderEmbOfFin rfl).toEmbedding ⊆ E := by
  intro x hx
  obtain ⟨i, _, rfl⟩ := mem_map.mp hx
  exact E.orderEmbOfFin_mem rfl i

/-- A proper coloring restricts to any subset of the ground set. -/
theorem FamilyColorable.restrict {n r c : ℕ} {F : Set (Finset (Fin n))}
    (h : FamilyColorable r c F) (E : Finset (Fin n)) :
    FamilyColorable r c (restrictFamily F E) := by
  obtain ⟨col, hc, hp⟩ := h
  let e := (E.orderEmbOfFin rfl).toEmbedding
  refine ⟨fun σ => col (σ.map e), fun σ hσ => hc _ hσ, ?_⟩
  intro σ hσ hd
  exact hp (fun i => (σ i).map e) hσ
    (fun i j hij => (disjoint_map e).mpr (hd i j hij))

/-- A coloring of stable members restricts to stable members in the induced cyclic order.
The coloring transport in Lemma 3.5 and Theorem 4.2 of arXiv:1710.09434. -/
theorem FamilyColorable.restrict_stable {n r c s : ℕ} {F : Set (Finset (Fin n))}
    (h : FamilyColorable r c {σ ∈ F | IsStable s σ}) (E : Finset (Fin n)) :
    FamilyColorable r c {σ ∈ restrictFamily F E | IsStable s σ} := by
  apply (h.restrict E).mono
  intro σ hσ
  exact ⟨hσ.1, hσ.2.map_orderEmbedding (E.orderEmbOfFin rfl)⟩

end TopComb
