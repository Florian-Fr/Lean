module

public import FairSplittings.Obstructions

/-!
# Adding a part of new vertices

The reduction in the proof of Theorem 5.3(a) of arXiv:1809.03268: new vertices form a new part,
an almost fair splitting of the enlarged vertex set restricts to one of the original vertex set,
and independence and path stability restrict as well. The new vertices come after the original
ones, so a path in the original order extends along them. Graphs are transported along the
embedding of the original vertices; isolated new vertices keep Engström's local condition.
-/

@[expose] public section

noncomputable section

open Finset TopComb

namespace FairSplittings

variable {q m N N' : ℕ}

/-- The embedding of the original vertices as the first `N + 1` vertices. -/
def padEmb (h : N ≤ N') : Fin (N + 1) ↪ Fin (N' + 1) :=
  Fin.castLEEmb (Nat.succ_le_succ h)

@[simp] theorem padEmb_val (h : N ≤ N') (v : Fin (N + 1)) : (padEmb h v).val = v.val := rfl

/-- The partition with one new part, made of the vertices after the first `N + 1`. -/
def padColor (N' : ℕ) (c : Fin (N + 1) → Fin m) : Fin (N' + 1) → Fin (m + 1) :=
  fun v => if hv : v.val < N + 1 then (c ⟨v.val, hv⟩).castSucc else Fin.last m

theorem padColor_padEmb (h : N ≤ N') (c : Fin (N + 1) → Fin m) (v : Fin (N + 1)) :
    padColor N' c (padEmb h v) = (c v).castSucc := by
  simp [padColor, v.isLt]

theorem exists_of_padColor_eq (h : N ≤ N') (c : Fin (N + 1) → Fin m) {v : Fin (N' + 1)}
    {j : Fin m} (hv : padColor N' c v = j.castSucc) :
    ∃ w, padEmb h w = v ∧ c w = j := by
  unfold padColor at hv
  split_ifs at hv with hlt
  · exact ⟨⟨v.val, hlt⟩, Fin.ext rfl, Fin.castSucc_injective _ hv⟩
  · exact ((Fin.castSucc_lt_last j).ne hv.symm).elim

/-- The original vertices of a set of the enlarged vertex set. -/
def restrictPad (h : N ≤ N') (S : Finset (Fin (N' + 1))) : Finset (Fin (N + 1)) :=
  univ.filter fun v => padEmb h v ∈ S

@[simp] theorem mem_restrictPad {h : N ≤ N'} {S : Finset (Fin (N' + 1))} {v : Fin (N + 1)} :
    v ∈ restrictPad h S ↔ padEmb h v ∈ S := by
  simp [restrictPad]

theorem map_restrictPad_inter_part (h : N ≤ N') (c : Fin (N + 1) → Fin m)
    (T : Finset (Fin (N' + 1))) (j : Fin m) :
    (restrictPad h T ∩ part c j).map (padEmb h) = T ∩ part (padColor N' c) j.castSucc := by
  ext x
  simp only [mem_map, mem_inter, mem_restrictPad, mem_part]
  constructor
  · rintro ⟨w, ⟨hwT, hcw⟩, rfl⟩
    exact ⟨hwT, by rw [padColor_padEmb, hcw]⟩
  · rintro ⟨hxT, hxc⟩
    obtain ⟨w, rfl, hcw⟩ := exists_of_padColor_eq h c hxc
    exact ⟨w, ⟨hxT, hcw⟩, rfl⟩

theorem card_restrictPad_inter_part (h : N ≤ N') (c : Fin (N + 1) → Fin m)
    (T : Finset (Fin (N' + 1))) (j : Fin m) :
    (restrictPad h T ∩ part c j).card = (T ∩ part (padColor N' c) j.castSucc).card := by
  rw [← map_restrictPad_inter_part h c T j, card_map]

theorem card_part_padColor_castSucc (h : N ≤ N') (c : Fin (N + 1) → Fin m) (j : Fin m) :
    (part (padColor N' c) j.castSucc).card = (part c j).card := by
  have := card_restrictPad_inter_part h c univ j
  simp only [univ_inter] at this
  rw [← this]
  congr 1
  ext v
  simp

theorem card_part_padColor_last (h : N ≤ N') (c : Fin (N + 1) → Fin m) :
    (part (padColor N' c) (Fin.last m)).card = N' - N := by
  have h1 := sum_card_part (padColor N' c)
  rw [Fin.sum_univ_castSucc] at h1
  simp only [card_part_padColor_castSucc h c, Fintype.card_fin] at h1
  have h2 := sum_card_part c
  simp only [Fintype.card_fin] at h2
  omega

/-- The enlarged partition has parts of at least `q - 1` vertices. -/
theorem padColor_parts_large (h : N ≤ N') (c : Fin (N + 1) → Fin m)
    (hV : ∀ j, q - 1 ≤ (part c j).card) (hN : q - 1 ≤ N' - N) :
    ∀ j, q - 1 ≤ (part (padColor N' c) j).card := by
  intro j
  induction j using Fin.lastCases with
  | last => rw [card_part_padColor_last h c]; exact hN
  | cast j => rw [card_part_padColor_castSucc h c]; exact hV j

/-- An almost fair splitting of the enlarged partition restricts to one of the original. -/
theorem almostFair_restrictPad (h : N ≤ N') (c : Fin (N + 1) → Fin m)
    {S : Fin q → Finset (Fin (N' + 1))} (hS : IsAlmostFairSplitting (padColor N' c) S) :
    IsAlmostFairSplitting c (fun i => restrictPad h (S i)) := by
  have hdisj : ∀ i i', i ≠ i' → Disjoint (restrictPad h (S i)) (restrictPad h (S i')) :=
    fun i i' hii => disjoint_left.mpr fun v hv hv' =>
      disjoint_left.mp (hS.disjoint i i' hii) (mem_restrictPad.mp hv) (mem_restrictPad.mp hv')
  refine ⟨hdisj, fun i j => ?_, fun j => ?_⟩
  · rw [card_restrictPad_inter_part, ← card_part_padColor_castSucc h c]
    exact hS.large i j.castSucc
  · have h1 := uncovered_add_sum c _ hdisj j
    have h2 := uncovered_add_sum (padColor N' c) S hS.disjoint j.castSucc
    have h3 := hS.covers j.castSucc
    simp only [card_restrictPad_inter_part h c] at h1
    rw [card_part_padColor_castSucc h c] at h2
    omega

theorem IsIndep.restrictPad {h : N ≤ N'} {G : SimpleGraph (Fin (N + 1))}
    {T : Finset (Fin (N' + 1))} (hT : IsIndep (G.map (padEmb h)) T) :
    IsIndep G (restrictPad h T) := fun _ hv _ hw hadj =>
  hT _ (mem_restrictPad.mp hv) _ (mem_restrictPad.mp hw) (SimpleGraph.map_adj_apply.mpr hadj)

theorem IsPathStable.restrictPad {h : N ≤ N'} {s : ℕ} {T : Finset (Fin (N' + 1))}
    (hT : IsPathStable s T) : IsPathStable s (restrictPad h T) := fun _ hv _ hw hvw =>
  hT _ (mem_restrictPad.mp hv) _ (mem_restrictPad.mp hw) ((padEmb h).injective.ne hvw)

theorem IsSimplePath.map_padEmb {P : SimpleGraph (Fin (N + 1))} (hP : IsSimplePath P)
    (h : N ≤ N') : IsSimplePath (P.map (padEmb h)) := by
  obtain ⟨l, e, he⟩ := hP
  refine ⟨l, e.trans (padEmb h), fun v w => ?_⟩
  simp only [SimpleGraph.map_adj, Function.Embedding.trans_apply]
  constructor
  · rintro ⟨a, b, hab, rfl, rfl⟩
    obtain ⟨i, j, rfl, rfl, hij⟩ := (he a b).mp hab
    exact ⟨i, j, rfl, rfl, hij⟩
  · rintro ⟨i, j, rfl, rfl, hij⟩
    exact ⟨e i, e j, (he _ _).mpr ⟨i, j, rfl, rfl, hij⟩, rfl, rfl⟩

/-- Engström's local condition survives adding isolated vertices. -/
theorem engstrom_map {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (H : SimpleGraph V) [DecidableRel H.Adj] (e : V ↪ W) [DecidableRel (H.map e).Adj]
    (hq : 0 < q) (h : ∀ v, 2 * (IndCx.nbr H univ v).card + (IndCx.nbr2 H univ v).card < q)
    (x : W) :
    2 * (IndCx.nbr (H.map e) univ x).card + (IndCx.nbr2 (H.map e) univ x).card < q := by
  by_cases hx : ∃ a, e a = x
  · obtain ⟨a, rfl⟩ := hx
    have h1 : IndCx.nbr (H.map e) univ (e a) ⊆ (IndCx.nbr H univ a).map e := by
      intro u hu
      obtain ⟨-, hadj⟩ := IndCx.mem_nbr.mp hu
      obtain ⟨a', b, hab, ha', rfl⟩ := (SimpleGraph.map_adj _ _ _ _).mp hadj
      obtain rfl := e.injective ha'
      exact mem_map_of_mem _ (IndCx.mem_nbr.mpr ⟨mem_univ _, hab⟩)
    have h2 : IndCx.nbr2 (H.map e) univ (e a) ⊆ (IndCx.nbr2 H univ a).map e := by
      intro u hu
      obtain ⟨-, hne, hnadj, w, -, haw, hwu⟩ := IndCx.mem_nbr2.mp hu
      obtain ⟨a', b, hab, ha', rfl⟩ := (SimpleGraph.map_adj _ _ _ _).mp haw
      obtain rfl := e.injective ha'
      obtain ⟨b', d, hbd, hb', rfl⟩ := (SimpleGraph.map_adj _ _ _ _).mp hwu
      obtain rfl := e.injective hb'
      exact mem_map_of_mem _ (IndCx.mem_nbr2.mpr ⟨mem_univ _, fun hda => hne (congrArg e hda),
        fun had => hnadj (SimpleGraph.map_adj_apply.mpr had), b', mem_univ _, hab, hbd⟩)
    have h3 := card_le_card h1
    have h4 := card_le_card h2
    rw [card_map] at h3 h4
    have := h a
    omega
  · have hnone : ∀ u, ¬ (H.map e).Adj x u := by
      intro u hadj
      obtain ⟨a', b, -, ha', -⟩ := (SimpleGraph.map_adj _ _ _ _).mp hadj
      exact hx ⟨a', ha'⟩
    have h1 : IndCx.nbr (H.map e) univ x = ∅ := by
      ext u
      simp only [IndCx.mem_nbr, notMem_empty, iff_false, not_and]
      exact fun _ => hnone u
    have h2 : IndCx.nbr2 (H.map e) univ x = ∅ := by
      ext u
      simp only [IndCx.mem_nbr2, notMem_empty, iff_false]
      rintro ⟨-, -, -, w, -, hxw, -⟩
      exact hnone w hxw
    rw [h1, h2]
    simpa using hq

/-- A padding to `(q - 1) * n' + 1` vertices with `n' ≥ m + 2` and at least `q - 1` new
vertices. -/
theorem exists_padding (hq : 2 ≤ q) (N m : ℕ) :
    ∃ n' N', N ≤ N' ∧ q - 1 ≤ N' - N ∧ N' = (q - 1) * n' ∧ m + 2 ≤ n' := by
  obtain ⟨a, ha⟩ : ∃ a, q - 1 = a + 1 := ⟨q - 2, by omega⟩
  have hle : (q - 1) + N ≤ (q - 1) * (N + m + 2) := by
    rw [ha, Nat.add_mul, one_mul]
    nlinarith
  exact ⟨N + m + 2, (q - 1) * (N + m + 2), by omega, by omega, rfl, by omega⟩

end FairSplittings
