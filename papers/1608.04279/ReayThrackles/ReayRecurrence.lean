module

public import ReayThrackles.Reay
public import TopComb.Convex.HyperplaneFace

@[expose] public section

/-!
# The dimension recurrence for Reay numbers

Theorem 2.2 of arXiv:1608.04279, obtained by adjoining fewer than `k` points above a hyperplane.
-/

noncomputable section

open Finset TopComb

namespace ReayThrackles

variable {d r k n q : ℕ}

/-- Adjoin `q` points of height one to a configuration in the zero hyperplane. -/
def positiveLift (a : Fin n → Fin d → ℝ) (q : ℕ) : Fin (n + q) → Fin (d + 1) → ℝ :=
  Fin.addCases (fun i => Fin.snoc (a i) 0) (fun _ => Fin.snoc 0 1)

theorem positiveLift_last_nonneg (a : Fin n → Fin d → ℝ) (i : Fin (n + q)) :
    0 ≤ lastLinear d (positiveLift a q i) := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [positiveLift]

/-- A `k`-good lifted partition restricts to a `k`-good original partition when `q < k`. -/
theorem KGood.of_positiveLift {a : Fin n → Fin d → ℝ}
    {P : Fin (n + q) → Fin r} (hP : KGood (positiveLift a q) P k) (hq : q < k) :
    KGood a (fun i => P (i.castAdd q)) k := by
  classical
  intro K hK
  let J := univ.image (fun i : Fin q => P (Fin.natAdd n i))
  have hJ : #J < #K := (card_image_le.trans (by simp)).trans_lt (hK ▸ hq)
  obtain ⟨j, hjK, hjJ⟩ := exists_mem_notMem_of_card_lt_card hJ
  obtain ⟨x, hx⟩ := hP K hK
  have hxj := Set.mem_iInter₂.mp hx j hjK
  have hheight : lastLinear d x = 0 := by
    apply le_antisymm
    · have hnonpos := linearMap_nonneg_of_mem_convexHull (-lastLinear d)
        (s := positiveLift a q '' {i | P i = j}) ?_ hxj
      · simpa using hnonpos
      rintro _ ⟨i, hi, rfl⟩
      refine Fin.addCases (fun l hl => ?_) (fun l hl => ?_) i hi
      · simp [positiveLift]
      · exact False.elim (hjJ (mem_image.mpr ⟨l, mem_univ _, hl⟩))
    · exact linearMap_nonneg_of_mem_convexHull (lastLinear d)
        (s := positiveLift a q '' {i | P i = j})
        (fun _ ⟨i, _, hi⟩ => hi ▸ positiveLift_last_nonneg a i) hxj
  refine ⟨initLinear d x, Set.mem_iInter₂.mpr fun j hj => ?_⟩
  have hface := mem_convexHull_zero_of_nonneg (lastLinear d)
    (s := positiveLift a q '' {i | P i = j})
    (fun _ ⟨i, _, hi⟩ => hi ▸ positiveLift_last_nonneg a i)
    (Set.mem_iInter₂.mp hx j hj) hheight
  have hproj : initLinear d x ∈ convexHull ℝ
      (initLinear d '' {y ∈ positiveLift a q '' {i | P i = j} | lastLinear d y = 0}) := by
    rw [← (initLinear d).image_convexHull]
    exact ⟨x, hface, rfl⟩
  apply convexHull_mono _ hproj
  rintro _ ⟨_, ⟨⟨i, hi, rfl⟩, hzero⟩, rfl⟩
  revert hi hzero
  refine Fin.addCases (fun l hl hz => ?_) (fun l hl hz => ?_) i
  · exact ⟨l, hl, by simp [positiveLift]⟩
  · simp [positiveLift] at hz

/-- Theorem 2.2 of arXiv:1608.04279: raising the dimension increases the Reay number by
at least `k - 1`. -/
theorem theorem_2_2 (hk : 2 ≤ k) (hkr : k ≤ r) :
    T d r k + k - 1 ≤ T (d + 1) r k := by
  have hr : 1 ≤ r := by omega
  have hpos := T_pos (d := d) (by omega : 1 ≤ k) hkr
  obtain ⟨a, ha⟩ := exists_not_KGood (d := d) (by omega : 1 ≤ k) hkr
  have hbad : ¬ ReayProp (d + 1) r k ((T d r k - 1) + (k - 1)) := by
    intro h
    obtain ⟨P, hP⟩ := h (positiveLift a (k - 1))
    exact ha _ (hP.of_positiveLift (by omega))
  have hlt := lt_of_not_ge (fun h => hbad ((reayProp_iff hr).2 h))
  omega

end ReayThrackles
