module

public import TopComb.RainbowFractional.Uniform
public import TopComb.Combinatorics.MatchingsAndLines
public import TopComb.Combinatorics.RainbowMatching

/-! # The integral Aharoni–Berger theorem via fractional matchings

Aharoni, Holzman and Jiang, arXiv:1805.09732.
-/

@[expose] public section
noncomputable section
namespace TopComb.RainbowFractional

open Finset


variable {A B C : Type*} {n : ℕ} {U : C → Finset (A × B)}

section
variable [DecidableEq A] [DecidableEq B]

private def pair (e : A × B) : Finset (A ⊕ B) := {.inl e.1,.inr e.2}

private theorem partite_pair (U : C → Finset (A × B)) : Partite pair U 2 := by
  refine ⟨Sum.elim (fun _ => 0) (fun _ => 1),fun i e _ j => ?_⟩
  have h : j = 0 ∨ j = 1 := by omega
  rcases h with rfl|rfl <;> simp [pair,filter_insert,filter_singleton]

private theorem unit_matching {M : Finset (A × B)} (hM : IsBipartiteMatching M)
    (h : n ≤ #M) : Supports pair M n := by
  refine ⟨fun _ => 1,⟨fun _ _ => zero_le_one,?_⟩,by simpa using h⟩
  intro v
  suffices #{e ∈ M | v ∈ pair e} ≤ 1 by simpa
  apply card_le_one.mpr
  intro e he f hf
  cases v with
  | inl x =>
    simp [pair] at he hf
    exact hM.1 he.1 hf.1 (he.2.symm.trans hf.2)
  | inr y =>
    simp [pair] at he hf
    exact hM.2 he.1 hf.1 (he.2.symm.trans hf.2)

private theorem cover_bound {M : Finset (A × B)} {w : A × B → ℝ} (hw : Matching pair M w)
    {R : Finset A} {S : Finset B} (h : ∀ e ∈ M, e.1 ∈ R ∨ e.2 ∈ S) :
    ∑ e ∈ M, w e ≤ (#R : ℝ) + #S := by
  calc
    _ ≤ ∑ e ∈ M, ((if e.1 ∈ R then w e else 0) + (if e.2 ∈ S then w e else 0)) := by
      refine sum_le_sum fun e he => ?_
      have := hw.1 e he
      rcases h e he with h|h
      · rw [ite_eq_left h]
        split <;> linarith
      · rw [ite_eq_left h]
        split <;> linarith
    _ = (∑ x ∈ R, ∑ e ∈ M with e.1 = x, w e) +
        ∑ y ∈ S, ∑ e ∈ M with e.2 = y, w e := by
      rw [sum_add_distrib,← sum_filter,← sum_filter,
        sum_fiberwise_eq_sum_filter,sum_fiberwise_eq_sum_filter]
    _ ≤ (∑ _ ∈ R, (1 : ℝ)) + ∑ _ ∈ S, (1 : ℝ) := by
      apply add_le_add
      · exact sum_le_sum fun x _ => by simpa [pair,eq_comm] using hw.2 (.inl x)
      · exact sum_le_sum fun y _ => by simpa [pair,eq_comm] using hw.2 (.inr y)
    _ = _ := by simp

end

/-- Theorem 1.2 from Theorem 1.4 in the introduction. König's theorem gives
a matching inside the rainbow set supporting a fractional matching. -/
theorem integral [Fintype C] (hu : ∀ i, IsBipartiteMatching (U i)) (hn : 1 ≤ n)
    (hsize : ∀ i, n ≤ #(U i)) (hc : 2*n-1 ≤ Fintype.card C) :
    ∃ I e, IsRainbowMatching U I e ∧ #I = n := by
  classical
  obtain ⟨M,⟨color,hinj,hcol⟩,w,hw,hwt⟩ := bipartite (partite_pair U) hn hc
    (fun i => unit_matching (hu i) (hsize i))
  obtain ⟨R,S,u,v,hc,hu,hv,hmem⟩ := exists_lines_and_matching M
  have hle : n ≤ Fintype.card (R ⊕ S) := by
    have h' := cover_bound hw hc
    rw [hwt] at h'
    rw [Fintype.card_sum,Fintype.card_coe,Fintype.card_coe]
    exact_mod_cast h'
  have : Nonempty (R ⊕ S) := Fintype.card_pos_iff.mp (hn.trans hle)
  let g (x : R ⊕ S) := color (u x,v x)
  have hg : Function.Injective g :=
    fun i j hij => hu (congrArg Prod.fst (hinj (hmem i) (hmem j) hij))
  let f := Function.invFun g
  have hf : Set.InjOn f (↑(univ.image g) : Set C) := by
    intro i hi j hj h
    obtain ⟨x,_,rfl⟩ := mem_image.mp hi
    obtain ⟨y,_,rfl⟩ := mem_image.mp hj
    exact congrArg g (by simpa [f,Function.leftInverse_invFun hg _] using h)
  have hM : IsRainbowMatching U (univ.image g) (fun i => (u (f i),v (f i))) := by
    refine ⟨?_,fun _ hi _ hj he => hf hi hj (hu he),fun _ hi _ hj he => hf hi hj (hv he)⟩
    intro i hi
    obtain ⟨x,_,rfl⟩ := mem_image.mp hi
    rw [show f (g x) = x from Function.leftInverse_invFun hg _]
    exact hcol _ (hmem x)
  obtain ⟨I,hI,he⟩ := exists_subset_card_eq (show n ≤ #(univ.image g) by
    rw [card_image_of_injective _ hg,card_univ]
    exact hle)
  exact ⟨I,_,hM.mono hI,he⟩

end TopComb.RainbowFractional
