module

public import TopComb.Index.Spaces
public import Mathlib.Topology.UrysohnsLemma

/-!
# The mapping index of compact Hausdorff free actions

A compact Hausdorff free `C₂`-space has finite index: Urysohn's lemma separates the two points of
each orbit by a real-valued function, antisymmetrizing gives odd coordinates, and a finite
subcover gives a finite-dimensional odd map.
-/

@[expose] public section

noncomputable section
open Set Topology
open TopComb Examples
namespace TopComb.Hedetniemi.Endgame

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [MulAction ℤˣ X] [ContinuousConstSMul ℤˣ X] [IsCancelSMul ℤˣ X]

/-- Compactness provides a finite list of continuous odd coordinates with
no common zero. -/
theorem exists_finite_odd_coordinates :
    ∃ d : ℕ, ∃ f : Fin (d+1) → C(X, ℝ),
      (∀ i x, f i ((-1 : ℤˣ) • x) = -f i x) ∧
      ∀ x, ∃ i, f i x ≠ 0 := by
  classical
  rcases isEmpty_or_nonempty X with h | h
  · exact ⟨0, fun _ => 0, fun _ x => isEmptyElim x, isEmptyElim⟩
  have hsep (x : X) : ∃ f : C(X,ℝ), f x = 0 ∧ f ((-1 : ℤˣ) • x) = 1 := by
    obtain ⟨f,h0,h1,_⟩ := exists_continuous_zero_one_of_isClosed
      (s := {x}) (t := {(-1 : ℤˣ) • x}) isClosed_singleton isClosed_singleton
      (Set.disjoint_singleton.mpr (Z2.neg_one_smul_ne x).symm)
    exact ⟨f, h0 (by simp), h1 (by simp)⟩
  choose f hf0 hf1 using hsep
  let g (x : X) : C(X,ℝ) := f x - (f x).comp Z2.negOne
  have hg (x y : X) : g x ((-1 : ℤˣ) • y) = -g x y := by
    change f x ((-1 : ℤˣ) • y) - f x ((-1 : ℤˣ) • ((-1 : ℤˣ) • y)) =
      -(f x y - f x ((-1 : ℤˣ) • y))
    rw [Z2.neg_one_smul_neg_one_smul, neg_sub]
  have hg' (x : X) : g x x ≠ 0 := by
    change f x x - f x ((-1 : ℤˣ) • x) ≠ 0
    rw [hf0, hf1]
    norm_num
  let U (x : X) : Set X := {y | g x y ≠ 0}
  have hU : ∀ x, IsOpen (U x) := fun x =>
    isOpen_ne_fun (g x).continuous continuous_const
  have hcover : (Set.univ : Set X) ⊆ ⋃ x, U x := fun x _ =>
    Set.mem_iUnion.mpr ⟨x, hg' x⟩
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover U hU hcover
  have hsubs (x : X) : ∃ i : s, g i.val x ≠ 0 := by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hs (Set.mem_univ x))
    obtain ⟨hi, hxi⟩ := Set.mem_iUnion.mp hi
    exact ⟨⟨i,hi⟩, hxi⟩
  obtain ⟨x⟩ := h
  obtain ⟨i,_⟩ := hsubs x
  have hpos := Finset.card_pos.mpr ⟨i.val,i.property⟩
  let d := s.card - 1
  have hd : d+1 = s.card := by omega
  let e : s ≃ Fin (d+1) := s.equivFin.trans (finCongr hd.symm)
  refine ⟨d, fun i => g (e.symm i).val, fun i x => hg _ x, fun x => ?_⟩
  obtain ⟨i, hi⟩ := hsubs x
  exact ⟨e i, by simpa only [Equiv.symm_apply_apply] using hi⟩

/-- Compact Hausdorff free C₂-spaces have an odd map to some sphere. -/
theorem exists_indexLE_of_compact : ∃ d, Z2.IndexLE X d := by
  obtain ⟨d,f,ho,hne⟩ := exists_finite_odd_coordinates (X := X)
  exact ⟨d, TopComb.indexLE_of_coordinates
    (fun i x => f i x) (fun i => (f i).continuous) ho hne⟩

/-- For a nonempty compact Hausdorff free C₂-space the mapping index
is a finite nonnegative integer. -/
theorem exists_ind_eq_of_compact [Nonempty X] : ∃ m : ℕ, Z2.ind X = m := by
  classical
  have e := exists_indexLE_of_compact (X := X)
  refine ⟨Nat.find e, ?_⟩
  unfold Z2.ind
  rw [ite_eq_right (not_isEmpty_of_nonempty X), dite_eq_left e]

end TopComb.Hedetniemi.Endgame
