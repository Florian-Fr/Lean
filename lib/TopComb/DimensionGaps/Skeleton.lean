module

public import TopComb.DimensionGaps.Moment
public import TopComb.Tverberg.Tverberg

/-!
# A collapsible nerve of large representability

Use the nerve of the faces of size at most `k+1` on `2k+3` vertices.
An induced boundary of a simplex forces the collapsibility lower bound.
The van Kampen–Flores theorem excludes representations through dimension `2k`.
-/

@[expose] public section
noncomputable section
namespace TopComb.Leray.DimensionGaps

open Finset

/-- The skeleton in the van Kampen–Flores theorem, including the empty face. -/
def skeleton (k : ℕ) : Set (Finset (Fin (k*2+2+1))) := {s | #s ≤ k+1}

theorem skeleton_lower (k : ℕ) : IsLowerSet (skeleton k) :=
  fun _ _ h hs => (card_le_card h).trans hs

/-- Complementing each singleton in a set of `k + 2` vertices gives a missing face of the
nerve with `k + 2` vertices. -/
theorem collapsibilityNumber_faceNerve (k : ℕ) :
    collapsibilityNumber (faceNerve (skeleton k)) = ↑(k+1) := by
  classical
  have he : IsLowerSet (faceNerve (skeleton k)) := isLowerSet_nerveFaces _
  apply le_antisymm
  · exact (isCollapsible_nerveFaces_of_card_le
      (fun s : ↥(skeleton k) => s.val) (d := k+1) (fun i => i.property)).collapsibilityNumber_le
  · let V := Fin (k*2+2+1)
    obtain ⟨W, _, hw⟩ := exists_subset_card_eq (s := (univ : Finset V))
      (n := k+2) (by simp [V]; omega)
    let F (i : ↥W) : ↥(skeleton k) :=
      ⟨W.erase i.val, by
        change #(W.erase i.val) ≤ k+1
        rw [card_erase_of_mem i.property, hw]
        omega⟩
    have hinj : Function.Injective F := by
      intro i j hij
      apply Subtype.ext
      by_contra hne
      have hh : i.val ∈ (F j).val := mem_erase.mpr ⟨hne, i.property⟩
      rw [← hij] at hh
      exact notMem_erase _ _ hh
    let A := univ.image F
    have ha : #A = k+2 := by simp [A, card_image_of_injective _ hinj, hw]
    by_contra! hn
    rw [Nat.cast_add, Nat.cast_one, ENat.lt_natCast_add_one_iff] at hn
    let _ : LinearOrder ↥(skeleton k) := linearOrderOfSTO WellOrderingRel
    have h := (collapsibilityNumber_le_iff.mp hn).isLeray (R := ℚ) he
    have hall : A ∈ faceNerve (skeleton k) := by
      apply h.mem_of_forall_card_le
      intro s hs hc
      have hss : s ⊂ A := ⟨hs, fun hh => by have := card_le_card hh; omega⟩
      obtain ⟨u, hu, hu'⟩ := (ssubset_iff_of_subset hs).mp hss
      obtain ⟨i, _, rfl⟩ := mem_image.mp hu
      apply mem_nerve.mpr
      refine ⟨i.val, fun v hv => ?_⟩
      obtain ⟨j, _, rfl⟩ := mem_image.mp (hs hv)
      exact mem_erase.mpr ⟨fun hij => hu' (Subtype.ext hij ▸ hv), i.property⟩
    obtain ⟨v, hv⟩ := mem_nerve.mp hall
    have hf (j : ↥W) : v ∈ W.erase j.val := hv _ (mem_image_of_mem F (mem_univ j))
    obtain ⟨j, hj⟩ := card_pos.mp (by omega : 0 < #W)
    have hvW := (mem_erase.mp (hf ⟨j, hj⟩)).2
    exact notMem_erase _ _ (hf ⟨v, hvW⟩)

private def pad {m n : ℕ} (x : EuclideanSpace ℝ (Fin m)) (i : Fin n) : ℝ :=
  if h : i.val < m then x ⟨i.val, h⟩ else 0

private theorem pad_injective {m n : ℕ} (h : m ≤ n) :
    Function.Injective (pad (m := m) (n := n)) := by
  intro x y he
  ext i
  simpa [pad, i.isLt] using congrFun he (Fin.castLE h i)

/-- A representation in dimension at most `2k` would send disjoint faces of the
`k`-skeleton to disjoint simplices, contradicting van Kampen–Flores. -/
theorem not_hasRepresentation_faceNerve {k m : ℕ} (hm : m ≤ k*2) :
    ¬ HasRepresentation (faceNerve (skeleton k)) m := by
  intro h
  obtain ⟨p, hp⟩ := exists_injOn_of_faceNerve (skeleton_lower k) h
  let f (x : Fin (k*2+2+1) → ℝ) : Fin (k*2) → ℝ := pad (∑ v, x v • p v)
  have hc : Continuous f := by
    apply continuous_pi
    intro i
    unfold f pad
    split <;> fun_prop
  have hv := van_kampen_flores (r := 2) (k := k) Nat.prime_two.isPrimePow
  rw [show (k*2+2)*(2-1) = k*2+2 by omega] at hv
  simp only [Nat.reduceSub, Nat.mul_one] at hv
  obtain ⟨σ, hσ, y, hy⟩ := hv f hc.continuousOn
  have hh (i) {x} (hx : x ∈ face (σ i)) : x ∈ points (skeleton k) :=
    ⟨hx.1.1, hx.1.2, (card_le_card hx.2).trans (hσ.1 i).2⟩
  obtain ⟨x, hx, hx'⟩ := hy 0
  obtain ⟨z, hz, hz'⟩ := hy 1
  have he : x = z := hp (hh 0 hx) (hh 1 hz) (pad_injective hm (hx'.trans hz'.symm))
  subst z
  obtain ⟨i, hi⟩ := supp_nonempty_of_mem_Simplex hx.1
  exact disjoint_left.mp (hσ.2 0 1 (by decide)) (hx.2 hi) (hz.2 hi)

/-- Theorem 1.1(a) of arXiv:0803.3520. For each positive `d` there is a finite complex
of collapsibility number `d` and least representation dimension `2d-1`. -/
theorem exists_collapsibilityNumber_representation {d : ℕ} (hd : 1 ≤ d) :
    ∃ (ι : Type) (_ : Finite ι) (X : Set (Finset ι)), IsLowerSet X ∧ ∅ ∈ X ∧
      collapsibilityNumber X = d ∧ IsLeast {m | HasRepresentation X m} (2*d-1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  rw [show 2*(k+1)-1 = 2*k+1 by omega]
  refine ⟨↥(skeleton k), inferInstance, faceNerve (skeleton k), isLowerSet_nerveFaces _,
    mem_nerve.mpr ⟨0, by simp⟩, collapsibilityNumber_faceNerve k,
    hasRepresentation_faceNerve (fun s hs => hs), ?_⟩
  exact fun m hm => le_of_not_gt fun h =>
    not_hasRepresentation_faceNerve (k := k) (by omega : m ≤ k*2) hm

end TopComb.Leray.DimensionGaps
