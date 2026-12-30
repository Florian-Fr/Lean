module

public import TauCeti.AlgebraicTopology.Singular.Reduced
public import TauCeti.AlgebraicTopology.Singular.ModuleChains.Basic
public import Mathlib.Algebra.Order.Ring.WithTop

/-!
# Homological connectivity

`HomologyConnGE k X d`, for a nonzero ring `k`, a space `X` and `d : ℤ`: the reduced singular
homology groups `H̃_i(X; k)` vanish for `-1 ≤ i ≤ d`. The group `H̃_{-1}(X; k)` is `k` for the empty
space and `0` otherwise, so the condition in degree `-1` is that `X` is nonempty.

`homologyConn k X : WithTop ℤ` is the largest such `d` (`le_homologyConn_iff`): `-2` for the empty
space, `-1` for a nonempty space that is not path-connected, and `⊤` if all reduced homology groups
of a nonempty space vanish. This is the number `conn_k(X) = sup {d : H̃_i(X; k) = 0 for -1 ≤ i ≤ d}`
of H. R. Daneshpajouh, F. Meunier, *Box complexes: at the crossroad of graph theory and topology*,
Section 4.2, and of arXiv:2612.10355. It is a homotopy invariant (`homologyConn_congr`).
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits TauCeti
open scoped ContinuousMap

universe u

namespace TopComb

variable (k : Type u) [Ring k] (X : Type u) [TopologicalSpace X]

/-- The reduced homology groups `H̃_i(X; k)` vanish for `-1 ≤ i ≤ d`. In degree `-1` this says that
`X` is nonempty. -/
def HomologyConnGE (d : ℤ) : Prop :=
  (-1 ≤ d → Nonempty X) ∧ ∀ i : ℕ, (i : ℤ) ≤ d →
    IsZero ((reducedSingularHomologyFunctor (ModuleCat.of k k) i).obj (TopCat.of X))

variable {k X} {Y : Type u} [TopologicalSpace Y]

theorem HomologyConnGE.mono {c d : ℤ} (h : HomologyConnGE k X d) (hcd : c ≤ d) :
    HomologyConnGE k X c :=
  ⟨fun hc => h.1 (hc.trans hcd), fun i hi => h.2 i (hi.trans hcd)⟩

theorem homologyConnGE_of_le_neg_two {d : ℤ} (hd : d ≤ -2) : HomologyConnGE k X d :=
  ⟨fun h => by omega, fun i hi => by omega⟩

theorem homologyConnGE_neg_one_iff : HomologyConnGE k X (-1) ↔ Nonempty X :=
  ⟨fun h => h.1 le_rfl, fun h => ⟨fun _ => h, fun i hi => by omega⟩⟩

/-- `conn_k(X) ≥ 0` if and only if `X` is path-connected. -/
theorem homologyConnGE_zero_iff [Nontrivial k] : HomologyConnGE k X 0 ↔ PathConnectedSpace X := by
  constructor
  · intro h
    have : Nonempty (TopCat.of X) := h.1 (by norm_num)
    exact pathConnectedSpace_of_isZero_reducedSingularHomologyFunctor_zero (X := TopCat.of X)
      (h.2 0 le_rfl)
  · intro h
    refine ⟨fun _ => h.nonempty, fun i hi => ?_⟩
    obtain rfl : i = 0 := by omega
    have : PathConnectedSpace (TopCat.of X) := h
    exact isZero_reducedSingularHomologyFunctor_zero _ _

/-- In positive degrees reduced homology is singular homology. -/
theorem isZero_reducedSingularHomology_succ_iff {i : ℕ} :
    IsZero ((reducedSingularHomologyFunctor (ModuleCat.of k k) (i + 1)).obj (TopCat.of X)) ↔
      Subsingleton (((singularChains k).obj (TopCat.of X)).homology (i + 1)) := by
  rw [((reducedSingularHomologySuccIso (ModuleCat.of k k) i).app (TopCat.of X)).isZero_iff,
    singularHomologyFunctor_obj_obj]
  exact ⟨fun h => ModuleCat.subsingleton_of_isZero h, fun _ => ModuleCat.isZero_of_subsingleton _⟩

/-- `conn_k(X) ≥ d`, `d ≥ 0`, for a path-connected space: the singular homology groups `H_i(X; k)`
vanish for `0 < i ≤ d`. -/
theorem homologyConnGE_iff_of_pathConnectedSpace [PathConnectedSpace X] {d : ℤ} :
    HomologyConnGE k X d ↔ ∀ i : ℕ, 0 < i → (i : ℤ) ≤ d →
      Subsingleton (((singularChains k).obj (TopCat.of X)).homology i) := by
  constructor
  · intro h i hi hd
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
    exact isZero_reducedSingularHomology_succ_iff.1 (h.2 _ hd)
  · refine fun h => ⟨fun _ => inferInstance, fun i hd => ?_⟩
    rcases i with _ | i
    · have : PathConnectedSpace (TopCat.of X) := ‹_›
      exact isZero_reducedSingularHomologyFunctor_zero _ _
    · exact isZero_reducedSingularHomology_succ_iff.2 (h _ i.succ_pos hd)

theorem homologyConnGE_congr (e : X ≃ₕ Y) {d : ℤ} : HomologyConnGE k X d ↔ HomologyConnGE k Y d :=
  and_congr (imp_congr_right fun _ => ⟨fun h => h.map e, fun h => h.map e.symm⟩)
    (forall₂_congr fun i _ => (e.reducedSingularHomologyIso _ i).isZero_iff)

/-! ### The number -/

variable (k X)

open Classical in
/-- The homological connectivity `conn_k(X)`: the largest `d` such that `H̃_i(X; k) = 0` for
`-1 ≤ i ≤ d`; `-2` for the empty space, and `⊤` if this holds for every `d`. -/
def homologyConn : WithTop ℤ :=
  if h : ∃ m : ℕ, ¬ HomologyConnGE k X ((m : ℤ) - 1) then (((Nat.find h : ℕ) : ℤ) - 2 : ℤ) else ⊤

variable {k X}

theorem le_homologyConn_iff {d : ℤ} :
    (d : WithTop ℤ) ≤ homologyConn k X ↔ HomologyConnGE k X d := by
  classical
  unfold homologyConn
  split_ifs with h
  · rw [WithTop.coe_le_coe]
    have key (m : ℕ) : HomologyConnGE k X ((m : ℤ) - 1) ↔ m < Nat.find h :=
      ⟨fun hm => by
        by_contra hc
        exact Nat.find_spec h (hm.mono (by omega)),
      fun hm => not_not.mp (Nat.find_min h hm)⟩
    rcases le_or_gt d (-2) with hd | hd
    · exact ⟨fun _ => homologyConnGE_of_le_neg_two hd, fun _ => by omega⟩
    · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ d + 1 by omega)
      obtain rfl : d = (m : ℤ) - 1 := by omega
      rw [key]
      omega
  · refine ⟨fun _ => ?_, fun _ => le_top⟩
    exact (not_not.mp (not_exists.mp h (d + 1).toNat)).mono (by omega)

/-- `conn_k(X) = -2` if and only if `X` is empty. -/
theorem homologyConn_eq_neg_two_iff : homologyConn k X = ((-2 : ℤ) : WithTop ℤ) ↔ IsEmpty X := by
  rw [← not_nonempty_iff, ← homologyConnGE_neg_one_iff (k := k), ← le_homologyConn_iff]
  have h₂ : ((-2 : ℤ) : WithTop ℤ) ≤ homologyConn k X :=
    le_homologyConn_iff.2 (homologyConnGE_of_le_neg_two le_rfl)
  revert h₂
  cases homologyConn k X with
  | top => exact fun _ => ⟨fun h => (WithTop.top_ne_coe h).elim, fun h => (h le_top).elim⟩
  | coe d =>
    rw [WithTop.coe_le_coe, WithTop.coe_le_coe, WithTop.coe_inj]
    omega

theorem homologyConn_congr (e : X ≃ₕ Y) : homologyConn k X = homologyConn k Y :=
  WithTop.eq_of_forall_coe_le_iff fun d => by
    rw [le_homologyConn_iff, le_homologyConn_iff, homologyConnGE_congr e]

end TopComb
