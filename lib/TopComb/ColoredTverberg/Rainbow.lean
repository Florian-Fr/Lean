module

public import TopComb.PL.Cochain

@[expose] public section

/-!
# Rainbow complexes and the standard BMZ coloring

The ordinary color classes have `r - 1` consecutive vertices. The final vertex has its own
color. The definition of a special cell includes the deleted-product cell conditions; its
remaining clauses specify the distinguished singleton factor and the ordinary colors in
every other factor.
-/

noncomputable section

open Finset

namespace TopComb

/-- The complex of nonempty sets on which the coloring is injective. -/
def Cx.rainbow {N : ℕ} {ι : Type*} (col : Fin (N + 1) → ι) : Cx N where
  faces := {σ | σ.Nonempty ∧ Set.InjOn col (σ : Set (Fin (N + 1)))}
  nonempty_of_mem _ h := h.1
  down_closed _ h _ hsub hne := ⟨hne, h.2.mono hsub⟩

@[simp]
theorem Cx.mem_rainbow_faces {N : ℕ} {ι : Type*} {col : Fin (N + 1) → ι}
    {σ : Finset (Fin (N + 1))} :
    σ ∈ (Cx.rainbow col).faces ↔ σ.Nonempty ∧ Set.InjOn col (σ : Set (Fin (N + 1))) :=
  Iff.rfl

/-- The standard BMZ coloring: consecutive blocks of `r - 1` vertices, then one singleton. -/
def bmzCol (r d : ℕ) (v : Fin ((r - 1) * (d + 1) + 1)) : Fin (d + 2) :=
  if h : (v : ℕ) < (r - 1) * (d + 1) then
    ⟨(v : ℕ) / (r - 1), by
      have hm : 0 < r - 1 := by
        by_contra hm
        have hm' : r - 1 = 0 := by omega
        simp [hm'] at h
      have hv := (Nat.div_lt_iff_lt_mul hm).2 (by simpa [Nat.mul_comm] using h)
      omega⟩
  else Fin.last (d + 1)

/-- BMZ's rainbow complex. -/
abbrev bmzCx (r d : ℕ) : Cx ((r - 1) * (d + 1)) := Cx.rainbow (bmzCol r d)

/-- The `k`th vertex of ordinary color `c`. -/
def bmzVertex (r d : ℕ) (c : Fin (d + 1)) (k : Fin (r - 1)) :
    Fin ((r - 1) * (d + 1) + 1) :=
  ⟨c.val * (r - 1) + k.val, by
    have h := Nat.mul_le_mul_right (r - 1) c.isLt
    have hk := k.isLt
    nlinarith⟩

@[simp]
theorem bmzVertex_val (r d : ℕ) (c : Fin (d + 1)) (k : Fin (r - 1)) :
    (bmzVertex r d c k : ℕ) = c.val * (r - 1) + k.val := rfl

@[simp]
theorem bmzCol_last (r d : ℕ) :
    bmzCol r d (Fin.last ((r - 1) * (d + 1))) = Fin.last (d + 1) := by
  simp [bmzCol]

theorem bmzVertex_lt_last (r d : ℕ) (c : Fin (d + 1)) (k : Fin (r - 1)) :
    bmzVertex r d c k < Fin.last ((r - 1) * (d + 1)) := by
  have h := Nat.mul_le_mul_right (r - 1) c.isLt
  have hk := k.isLt
  simp only [Fin.lt_def, bmzVertex_val, Fin.val_last]
  nlinarith

@[simp]
theorem bmzCol_bmzVertex (r d : ℕ) (c : Fin (d + 1)) (k : Fin (r - 1)) :
    bmzCol r d (bmzVertex r d c k) = c.castSucc := by
  have hm : 0 < r - 1 := Nat.zero_lt_of_lt k.isLt
  have hv := bmzVertex_lt_last r d c k
  rw [bmzCol, dite_eq_left (show (bmzVertex r d c k : ℕ) < (r - 1) * (d + 1) from hv)]
  apply Fin.ext
  change (c.val * (r - 1) + k.val) / (r - 1) = c.val
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt k.isLt]
  simp

@[simp]
theorem bmzCol_eq_last_iff {r d : ℕ} (hr : 2 ≤ r)
    {v : Fin ((r - 1) * (d + 1) + 1)} :
    bmzCol r d v = Fin.last (d + 1) ↔ v = Fin.last ((r - 1) * (d + 1)) := by
  constructor
  · intro hc
    by_contra hv
    have hv' : (v : ℕ) < (r - 1) * (d + 1) := by
      have := v.isLt
      have : v.val ≠ (r - 1) * (d + 1) := by simpa [Fin.ext_iff] using hv
      omega
    have hm : 0 < r - 1 := by omega
    have hb := (Nat.div_lt_iff_lt_mul hm).2 (by simpa [Nat.mul_comm] using hv')
    have he : v.val / (r - 1) = d + 1 := by
      simpa [bmzCol, hv'] using congrArg Fin.val hc
    omega
  · rintro rfl
    exact bmzCol_last r d

theorem bmzCol_monotone (r d : ℕ) : Monotone (bmzCol r d) := by
  intro v w hvw
  by_cases hw : (w : ℕ) < (r - 1) * (d + 1)
  · have hv : (v : ℕ) < (r - 1) * (d + 1) := lt_of_le_of_lt hvw hw
    simpa [bmzCol, hv, hw, Fin.le_def] using Nat.div_le_div_right hvw
  · have hw' : w = Fin.last ((r - 1) * (d + 1)) := by
      apply Fin.ext
      have := w.isLt
      simp only [Fin.val_last]
      omega
    rw [hw', bmzCol_last]
    exact Fin.le_last _

theorem bmzCol_lt_imp_lt {r d : ℕ} {v w : Fin ((r - 1) * (d + 1) + 1)}
    (h : bmzCol r d v < bmzCol r d w) : v < w :=
  lt_of_not_ge fun hvw => (not_le_of_gt h) (bmzCol_monotone r d hvw)

theorem bmzVertex_injective (r d : ℕ) (c : Fin (d + 1)) :
    Function.Injective (bmzVertex r d c) := by
  intro k l h
  apply Fin.ext
  have h' := congrArg Fin.val h
  simp only [bmzVertex_val] at h'
  omega

theorem bmzCol_eq_castSucc_iff {r d : ℕ} (hr : 2 ≤ r)
    (c : Fin (d + 1)) (v : Fin ((r - 1) * (d + 1) + 1)) :
    bmzCol r d v = c.castSucc ↔ ∃ k : Fin (r - 1), bmzVertex r d c k = v := by
  constructor
  · intro hc
    have hm : 0 < r - 1 := by omega
    have hv : (v : ℕ) < (r - 1) * (d + 1) := by
      by_contra hv
      have hc' := congrArg Fin.val hc
      simp only [bmzCol, dite_eq_right hv, Fin.val_last, Fin.val_castSucc] at hc'
      have := c.isLt
      omega
    have he : v.val / (r - 1) = c.val := by
      simpa [bmzCol, hv] using congrArg Fin.val hc
    refine ⟨⟨v.val % (r - 1), Nat.mod_lt _ hm⟩, ?_⟩
    apply Fin.ext
    simp only [bmzVertex_val]
    have := Nat.div_add_mod v.val (r - 1)
    simpa [he, Nat.mul_comm] using this
  · rintro ⟨k, rfl⟩
    exact bmzCol_bmzVertex r d c k

theorem card_bmzCol_fiber {r d : ℕ} (hr : 2 ≤ r) (c : Fin (d + 1)) :
    (univ.filter fun v => bmzCol r d v = c.castSucc).card = r - 1 := by
  have hset : (univ.filter fun v => bmzCol r d v = c.castSucc) =
      univ.image (bmzVertex r d c) := by
    ext v
    simpa using bmzCol_eq_castSucc_iff hr c v
  rw [hset, card_image_of_injective _ (bmzVertex_injective r d c)]
  simp

/-- The special coincidence cells of the BMZ reference map. -/
def IsBMZSpecial (r d : ℕ)
    (μ : Fin r → Finset (Fin ((r - 1) * (d + 1) + 1))) : Prop :=
  IsPiCell (bmzCx r d) (fun _ => (r - 1) * (d + 1)) μ ∧
    ∃ j : Fin r, μ j = {Fin.last ((r - 1) * (d + 1))} ∧
      ∀ i, i ≠ j → ∀ c : Fin (d + 1), ∃ v ∈ μ i, bmzCol r d v = c.castSucc

end TopComb
