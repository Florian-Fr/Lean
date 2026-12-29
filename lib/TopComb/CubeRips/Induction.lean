module

public import TopComb.CubeRips.Initial

/-! # Scale two on initial segments of the cube

Lemma 7 and Theorem 8 of arXiv:2103.01040 via acyclic matchings
on successive links and deletions.
-/

@[expose] public section
noncomputable section
namespace TopComb.CubeRips

open Finset TauCeti.SetLike PreAbstractSimplicialComplex
open scoped ContinuousMap

variable {n m : ℕ} {x : Word n}

/-- Equation (1) of arXiv:2103.01040. Each non-leading one-bit
contributes the sum of the one-based positions of lower one-bits. -/
def alpha (x : Word n) : ℕ :=
  ∑ a ∈ ones x with ∃ c ∈ ones x, a < c, ∑ b ∈ ones x with b < a, b

theorem linkMatching (hx : 0 < Nat.ofBits x) :
    HasSphereMatching (earlierLink x) 2 (alpha x) := by
  have he : (fun a => ∃ c ∈ ones x, a < c) =
      (fun a => a < (ones x).max' (ones_nonempty hx)) := by
    funext a
    exact propext ⟨fun ⟨_,hc,h⟩ => h.trans_le (le_max' _ _ hc),
      fun h => ⟨_,max'_mem _ _,h⟩⟩
  simpa only [alpha,he] using (earlierLabels hx).matching

/-- Lemma 7 of arXiv:2103.01040, for a nonempty earlier neighborhood. -/
theorem earlierLink_homotopyEquiv (hx : 0 < Nat.ofBits x) :
    Nonempty (Nerve.Poly (earlierLink x) ≃ₕ TopCat.sphereBouquet (alpha x) 2) :=
  (linkMatching hx).nonempty_homotopyEquiv_sphereBouquet (Set.toFinite _)

/-- Binary expansion in `n` coordinates. -/
def word (n k : ℕ) : Word n := fun i => k.testBit i

theorem ofBits_word {k : ℕ} (h : k < 2^n) : Nat.ofBits (word n k) = k :=
  (Nat.ofBits_testBit k n).trans (Nat.mod_eq_of_lt h)

theorem zero_ones (n : ℕ) : ones (word n 0) = ∅ := by simp [ones,word]

theorem initial_one (n r : ℕ) : IsCone (initial n 1 r) (word n 0) := by
  have hz := ofBits_word (n := n) (Nat.two_pow_pos n)
  have h (σ : Finset (Word n)) (hσ : σ ∈ initial n 1 r) : σ = {word n 0} := by
    apply (mem_initial.mp hσ).1.subset_singleton_iff.mp
    intro y hy
    exact mem_singleton.mpr (value_injective (by have := hσ.2.1 y hy; omega))
  have hs : ({word n 0} : Finset _) ∈ initial n 1 r := by simp [mem_initial,hz]
  exact ⟨hs,fun σ hσ => by rw [h σ hσ,insert_eq_of_mem (mem_singleton_self _)]; exact hs⟩

theorem initial_matching (hm : 0 < m) (hn : m ≤ 2^n) :
    HasSphereMatching (initial n m 2) 3 (∑ k ∈ range m, alpha (word n k)) := by
  induction m, hm using Nat.le_induction with
  | base =>
    have h : alpha (word n 0) = 0 := by simp [alpha,zero_ones]
    rw [sum_range_one,h]
    exact .of_collapsible ((initial_one n 2).collapsible (Set.toFinite _)) _
  | succ m hm ih =>
    have he := ofBits_word (n := n) (k := m) hn
    have hl := linkMatching (x := word n m) (by omega)
    rw [earlierLink,he] at hl
    have hd := delete_last (word n m) 2
    rw [he] at hd
    rw [sum_range_succ,add_comm _ (alpha _)]
    exact .of_link_deletion hl (hd.symm ▸ ih (by omega))

/-- Theorem 8 of arXiv:2103.01040 for every initial segment fitting in `n` bits. -/
theorem initial_homotopyEquiv (hm : 0 < m) (hn : m ≤ 2^n) :
    Nonempty (Nerve.Poly (initial n m 2) ≃ₕ
      TopCat.sphereBouquet (∑ k ∈ range m, alpha (word n k)) 3) :=
  (initial_matching hm hn).nonempty_homotopyEquiv_sphereBouquet (Set.toFinite _)

end TopComb.CubeRips
