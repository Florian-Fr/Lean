module

public import TopComb.BierIndependence.Bound

/-!
# Sharp Bier spheres for every number of vertices

On `m` labels choose the complex consisting of the empty face and the singletons of
a set `T`. For `m ≥ 3` all negative vertices occur, while `T` is an independent set
on the positive shore.
-/

@[expose] public section

noncomputable section

open Finset SimpleGraph TopComb.Bier
open scoped Classical

namespace TopComb.BierIndependence

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A discrete complex with prescribed active labels. -/
def points (T : Finset V) : Set (Finset V) := {s | s ⊆ T ∧ #s ≤ 1}

omit [Fintype V] [DecidableEq V] in
theorem points_lower (T : Finset V) : IsLowerSet (points T) := by
  intro s t hst ht
  exact ⟨Subset.trans hst ht.1, (card_le_card hst).trans ht.2⟩

omit [DecidableEq V] in
theorem points_active (T : Finset V) : active (points T) = T := by
  ext
  simp [points]

theorem points_dual_active (T : Finset V) (hm : 3 ≤ Fintype.card V) :
    active (alexanderDual (points T)) = univ := by
  apply eq_univ_of_forall
  intro v
  rw [mem_active, mem_alexanderDual]
  intro h
  have he := h.2
  rw [card_compl, card_singleton] at he
  omega

theorem points_free (T : Finset V) : Free (points T) T := by
  refine ⟨(points_active T).ge, fun a _ b _ hn h => ?_⟩
  have he := h.2
  rw [card_pair hn] at he
  omega

theorem free_single {K : Set (Finset V)} {x : V} (h : x ∈ active K) : Free K {x} := by
  exact ⟨singleton_subset_iff.mpr h, by simp⟩

theorem free_empty (K : Set (Finset V)) : Free K ∅ := by simp [Free]

/-- The discrete complex attains the desired ratio for the choices of parameters
in Theorem 1.4, including `#T = 0, 1` on three labels. -/
theorem points_lower_bound (T : Finset V) (hm : 3 ≤ Fintype.card V) :
    max (#T) (if T.Nonempty then 2 else 1) ≤ (graph (bierComplex (points T))).indepNum := by
  have h0 : ∅ ∈ points T := ⟨empty_subset _, by simp⟩
  have h1 : univ ∉ points T := by
    intro h
    have he := h.2
    rw [card_univ] at he
    omega
  have hd := points_dual_active T hm
  have hh := free_bier h0 h1
  apply max_le
  · have he := (hh T ∅).mpr ⟨points_free T, free_empty _, by simp⟩
    simpa using he.card_le
  split
  · next hn =>
      obtain ⟨x,hx⟩ := hn
      have he := (hh {x} {x}).mpr ⟨free_single (by rwa [points_active]),
        free_single (by simp [hd]), by simp⟩
      simpa using he.card_le
  · have hv : 0 < #(@univ V _) := by rw [card_univ]; omega
    obtain ⟨x,_⟩ := card_pos.mp hv
    have he := (hh ∅ {x}).mpr ⟨free_empty _, free_single (by simp [hd]), by simp⟩
    simpa using he.card_le

/-- Theorem 1.4 of arXiv:2608.05568, sharpness for every `N ≥ 3`. -/
theorem sharp {N : ℕ} (hn : 3 ≤ N) :
    ∃ (m : ℕ) (K : Set (Finset (Fin m))), IsLowerSet K ∧ ∅ ∈ K ∧ univ ∉ K ∧
      #(active (bierComplex K)) = N ∧ (graph (bierComplex K)).indepNum = N / 2 := by
  let m := max 3 ((N + 1) / 2)
  have hm : 3 ≤ Fintype.card (Fin m) := by rw [Fintype.card_fin]; exact le_max_left _ _
  obtain ⟨T, _, ht⟩ := exists_subset_card_eq (s := (univ : Finset (Fin m)))
    (show N - m ≤ _ by rw [card_univ, Fintype.card_fin]; dsimp [m]; omega)
  have h0 : ∅ ∈ points T := ⟨empty_subset _, by simp⟩
  have h1 : univ ∉ points T := by
    intro h
    have he := h.2
    rw [card_univ] at he
    omega
  have he : #(active (bierComplex (points T))) = N := by
    rw [active_bier h0 h1, card_disjSum, points_active, points_dual_active T hm,
      card_univ, Fintype.card_fin, ht]
    dsimp [m]; omega
  refine ⟨m, points T, points_lower T, h0, h1, he, le_antisymm ?_ ?_⟩
  · have h := upper (points_lower T) h0 h1 (by omega)
    rwa [he] at h
  · refine le_trans ?_ (points_lower_bound T hm)
    dsimp [m] at ht
    split
    · next ha => have := card_pos.mpr ha; omega
    · next ha => have := not_imp_not.mpr card_pos.mp ha; omega

end TopComb.BierIndependence
