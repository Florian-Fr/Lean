module

public import TopComb.Manifold.Surface.A2Complex

/-!
# Merging two discs of a polygon complex along a glued edge

Two different discs of a polygon complex glued along an edge form one disc. For discs `j₁ ≠ j₂`
with `m₁, m₂ ≥ 2` edges whose last edges are glued reversing the direction, `PolyComplex.merge`
replaces them by one disc with `m₁ + m₂ - 2` edges: the first `m₁ - 1` edges of `j₁`, then the
first `m₂ - 1` edges of `j₂`. The homeomorphism `PolyComplex.mergeHomeomorph` maps disc `j₁` onto
the upper half of the new disc and disc `j₂` onto the lower half (`squashUp`, `squashDown`), the
glued edges onto the diameter, after piecewise linear reparametrizations of the boundary circles.

Rotations and reflections of discs (`PolyComplex.rotate`, `PolyComplex.reflect`) bring any glued
edge between two different discs into this position, and a complex with one disc and no free edge
is a polygon model. With the connectedness of the space this gives the normal form:

* `TopComb.Surface.PolyComplex.exists_homeomorph_polygon`: the space of a polygon complex without
  free edges, with at least two edges on each disc, is homeomorphic to a polygon model
  `Polygon w`, as soon as it is connected.
-/

@[expose] public section

open Set Topology Function Real

noncomputable section

namespace TopComb.Surface

/-! ### The piecewise linear maps of a merge -/

/-- The values of the first boundary reparametrization of a merge: the first `m - 1` edges of a
disc with `m` edges go to `[0, 1 / 2]`, the last one to `[1 / 2, 1]`. -/
def mergeB (m k : ℕ) : ℝ :=
  if k + 1 ≤ m then (k : ℝ) / (2 * ((m : ℝ) - 1)) else 1 / 2 + ((k : ℝ) - ((m : ℝ) - 1)) / 2

theorem mergeB_strictMono {m : ℕ} (hm : 2 ≤ m) : StrictMono (mergeB m) := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  apply strictMono_nat_of_lt_succ
  intro k
  unfold mergeB
  have hpos : (0 : ℝ) < 2 * ((m : ℝ) - 1) := by linarith
  split_ifs with h1 h2 h2
  · push_cast
    exact div_lt_div_of_pos_right (by linarith) hpos
  · have hk : (k : ℝ) + 1 = m := by exact_mod_cast (show k + 1 = m by omega)
    push_cast
    rw [show (k : ℝ) = m - 1 by linarith, div_lt_iff₀ hpos]
    nlinarith
  · omega
  · push_cast; linarith

theorem mergeB_zero {m : ℕ} (hm : 2 ≤ m) : mergeB m 0 = 0 := by
  unfold mergeB; simp only [show 0 + 1 ≤ m by omega, ↓reduceIte]; simp

theorem mergeB_sub_one {m : ℕ} (hm : 2 ≤ m) : mergeB m (m - 1) = 1 / 2 := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hne : (m : ℝ) - 1 ≠ 0 := by linarith
  unfold mergeB
  simp only [show m - 1 + 1 ≤ m by omega, ↓reduceIte]
  rw [Nat.cast_sub (by omega), Nat.cast_one, div_eq_iff (by positivity)]
  ring

theorem mergeB_self (m : ℕ) : mergeB m m = 1 := by
  unfold mergeB
  simp only [show ¬ m + 1 ≤ m by omega, ↓reduceIte]
  ring

theorem mergeB_of_lt {m k : ℕ} (hk : k + 1 ≤ m) : mergeB m k = (k : ℝ) / (2 * ((m : ℝ) - 1)) := by
  unfold mergeB; simp only [hk, ↓reduceIte]

/-- The first boundary reparametrization of a merge. -/
def mergePL (m : ℕ) (hm : 2 ≤ m) : PLData where
  m := m
  a k := (k : ℝ) / m
  b := mergeB m
  m_pos := by omega
  a_mono := fun k k' h => div_lt_div_of_pos_right (by exact_mod_cast h)
    (by have : (2 : ℝ) ≤ m := by exact_mod_cast hm
        linarith)
  b_mono := mergeB_strictMono hm
  a_zero := by simp
  a_m := div_self (by have : (2 : ℝ) ≤ m := by exact_mod_cast hm
                      linarith)
  b_zero := mergeB_zero hm
  b_m := mergeB_self m

/-- The breakpoints of the final reparametrization of a merge: the `m₁ - 1` edges of the first
disc on `[0, 1 / 2]`, the `m₂ - 1` edges of the second on `[1 / 2, 1]`. -/
def mergeA (m₁ m₂ k : ℕ) : ℝ :=
  if k + 1 ≤ m₁ then (k : ℝ) / (2 * ((m₁ : ℝ) - 1))
  else 1 / 2 + ((k : ℝ) - ((m₁ : ℝ) - 1)) / (2 * ((m₂ : ℝ) - 1))

theorem mergeA_strictMono {m₁ m₂ : ℕ} (hm₁ : 2 ≤ m₁) (hm₂ : 2 ≤ m₂) :
    StrictMono (mergeA m₁ m₂) := by
  have hm₁' : (2 : ℝ) ≤ m₁ := by exact_mod_cast hm₁
  have hm₂' : (2 : ℝ) ≤ m₂ := by exact_mod_cast hm₂
  apply strictMono_nat_of_lt_succ
  intro k
  unfold mergeA
  have hpos₁ : (0 : ℝ) < 2 * ((m₁ : ℝ) - 1) := by linarith
  have hpos₂ : (0 : ℝ) < 2 * ((m₂ : ℝ) - 1) := by linarith
  split_ifs with h1 h2 h2
  · push_cast
    exact div_lt_div_of_pos_right (by linarith) hpos₁
  · have hk : (k : ℝ) + 1 = m₁ := by exact_mod_cast (show k + 1 = m₁ by omega)
    push_cast
    rw [show (k : ℝ) = m₁ - 1 by linarith]
    have : 0 < ((m₁ : ℝ) - 1 + 1 - (m₁ - 1)) / (2 * ((m₂ : ℝ) - 1)) := div_pos (by linarith) hpos₂
    have h12 : (m₁ - 1 : ℝ) / (2 * ((m₁ : ℝ) - 1)) = 1 / 2 := by
      rw [div_eq_iff hpos₁.ne']; ring
    linarith
  · omega
  · push_cast
    have := div_lt_div_of_pos_right (show (k : ℝ) - (m₁ - 1) < k + 1 - (m₁ - 1) by linarith) hpos₂
    linarith

/-- The final boundary reparametrization of a merge, onto `m₁ + m₂ - 2` edges of equal length. -/
def mergeFinalPL (m₁ m₂ : ℕ) (hm₁ : 2 ≤ m₁) (hm₂ : 2 ≤ m₂) : PLData where
  m := m₁ + m₂ - 2
  a := mergeA m₁ m₂
  b k := (k : ℝ) / ((m₁ + m₂ - 2 : ℕ) : ℝ)
  m_pos := by omega
  a_mono := mergeA_strictMono hm₁ hm₂
  b_mono := fun k k' h => div_lt_div_of_pos_right (by exact_mod_cast h)
    (by have : 0 < m₁ + m₂ - 2 := by omega
        exact_mod_cast this)
  a_zero := by unfold mergeA; simp only [show 0 + 1 ≤ m₁ by omega, ↓reduceIte]; simp
  a_m := by
    have hm₂' : (2 : ℝ) ≤ m₂ := by exact_mod_cast hm₂
    unfold mergeA
    simp only [show ¬ m₁ + m₂ - 2 + 1 ≤ m₁ by omega, ↓reduceIte]
    rw [Nat.cast_sub (by omega)]
    push_cast
    have : ((m₁ : ℝ) + m₂ - 2 - (m₁ - 1)) / (2 * ((m₂ : ℝ) - 1)) = 1 / 2 := by
      rw [div_eq_iff (by linarith)]; ring
    linarith
  b_zero := by simp
  b_m := div_self (by have : 0 < m₁ + m₂ - 2 := by omega
                      exact_mod_cast this.ne')

theorem mergeA_of_lt {m₁ m₂ k : ℕ} (hk : k + 1 ≤ m₁) :
    mergeA m₁ m₂ k = (k : ℝ) / (2 * ((m₁ : ℝ) - 1)) := by
  unfold mergeA; simp only [hk, ↓reduceIte]

theorem mergeA_of_ge {m₁ m₂ k : ℕ} (hm₁ : 2 ≤ m₁) (hk : m₁ - 1 ≤ k) :
    mergeA m₁ m₂ k = 1 / 2 + ((k : ℝ) - ((m₁ : ℝ) - 1)) / (2 * ((m₂ : ℝ) - 1)) := by
  have hm₁' : (2 : ℝ) ≤ m₁ := by exact_mod_cast hm₁
  unfold mergeA
  split_ifs with h
  · have hk' : (k : ℝ) = m₁ - 1 := by
      have : k = m₁ - 1 := by omega
      rw [this, Nat.cast_sub (by omega)]; simp
    rw [hk', sub_self, zero_div, add_zero, div_eq_iff (by linarith)]
    ring
  · rfl

/-! ### The disc maps of a merge -/

section DiskMaps

variable {m₁ m₂ : ℕ} (hm₁ : 2 ≤ m₁) (hm₂ : 2 ≤ m₂)

/-- The reparametrization of the first disc of a merge. -/
def mergeA₁ : Disk ≃ₜ Disk := (AngleMap.pl (mergePL m₁ hm₁)).diskHomeomorph

/-- The reparametrization of the second disc of a merge: its last edge onto `[0, 1 / 2]`, the
others onto `[1 / 2, 1]`. -/
def mergeA₂ : Disk ≃ₜ Disk :=
  ((AngleMap.pl (mergePL m₂ hm₂)).trans (AngleMap.rotate (1 / 2))).diskHomeomorph

/-- The final reparametrization of the merged disc. -/
def mergeG : Disk ≃ₜ Disk := (AngleMap.pl (mergeFinalPL m₁ m₂ hm₁ hm₂)).diskHomeomorph

include hm₁ in
theorem mergePL_edgeTurn {k : ℕ} (hk : k < m₁) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    AngleMap.pl (mergePL m₁ hm₁) (edgeTurn m₁ k τ) =
      mergeB m₁ k + τ * (mergeB m₁ (k + 1) - mergeB m₁ k) := by
  have h := AngleMap.pl_affine (mergePL m₁ hm₁) (k := k) hk hτ
  have hm : (m₁ : ℝ) ≠ 0 := by have : (2 : ℝ) ≤ m₁ := by exact_mod_cast hm₁
                               linarith
  have : edgeTurn m₁ k τ = (mergePL m₁ hm₁).a k +
      τ * ((mergePL m₁ hm₁).a (k + 1) - (mergePL m₁ hm₁).a k) := by
    simp only [mergePL, edgeTurn]; push_cast; field_simp; ring
  rw [this]
  exact h

theorem mergeA₁_edgeDisk {k : ℕ} (hk : k + 1 < m₁) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    mergeA₁ hm₁ (edgeDisk m₁ k τ) = polarD 1 one_mem_Icc ((k + τ) / (2 * ((m₁ : ℝ) - 1))) := by
  have hm₁' : (2 : ℝ) ≤ m₁ := by exact_mod_cast hm₁
  rw [mergeA₁, edgeDisk, AngleMap.diskHomeomorph_polarD, mergePL_edgeTurn hm₁ (by omega) hτ,
    mergeB_of_lt (by omega), mergeB_of_lt (by omega)]
  congr 1
  push_cast
  field_simp
  ring

theorem mergeA₁_edgeDisk_last {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    mergeA₁ hm₁ (edgeDisk m₁ (m₁ - 1) τ) = polarD 1 one_mem_Icc (1 / 2 + τ / 2) := by
  rw [mergeA₁, edgeDisk, AngleMap.diskHomeomorph_polarD, mergePL_edgeTurn hm₁ (by omega) hτ,
    mergeB_sub_one hm₁, show m₁ - 1 + 1 = m₁ by omega, mergeB_self]
  congr 1
  ring

theorem mergeA₂_edgeDisk {l : ℕ} (hl : l + 1 < m₂) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    mergeA₂ hm₂ (edgeDisk m₂ l τ) =
      polarD 1 one_mem_Icc ((l + τ) / (2 * ((m₂ : ℝ) - 1)) + 1 / 2) := by
  have hm₂' : (2 : ℝ) ≤ m₂ := by exact_mod_cast hm₂
  rw [mergeA₂, edgeDisk, AngleMap.diskHomeomorph_polarD, AngleMap.trans_apply,
    AngleMap.rotate_apply, mergePL_edgeTurn hm₂ (by omega) hτ, mergeB_of_lt (by omega),
    mergeB_of_lt (by omega)]
  congr 1
  push_cast
  field_simp
  ring

theorem mergeA₂_edgeDisk_last {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    mergeA₂ hm₂ (edgeDisk m₂ (m₂ - 1) τ) = polarD 1 one_mem_Icc (τ / 2) := by
  rw [mergeA₂, edgeDisk, AngleMap.diskHomeomorph_polarD, AngleMap.trans_apply,
    AngleMap.rotate_apply, mergePL_edgeTurn hm₂ (by omega) hτ, mergeB_sub_one hm₂,
    show m₂ - 1 + 1 = m₂ by omega, mergeB_self]
  rw [show 1 / 2 + τ * (1 - 1 / 2) + 1 / 2 = τ / 2 + ((1 : ℤ) : ℝ) by push_cast; ring,
    polarD_add_int]

theorem squashUpD_polarD {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (1 / 2)) :
    squashUpD (polarD 1 one_mem_Icc t) = polarD 1 one_mem_Icc t := by
  apply Subtype.ext
  simp only [squashUpD, coe_polarD, polar, Complex.ofReal_one, one_mul]
  exact squashUp_circ ht

theorem squashDownD_polarD {t : ℝ} (ht : t ∈ Icc (1 / 2 : ℝ) 1) :
    squashDownD (polarD 1 one_mem_Icc t) = polarD 1 one_mem_Icc t := by
  apply Subtype.ext
  simp only [squashDownD, coe_polarD, polar, Complex.ofReal_one, one_mul]
  exact squashDown_circ ht

theorem mergeG_first {k : ℕ} (hk : k + 1 < m₁) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    mergeG hm₁ hm₂ (polarD 1 one_mem_Icc ((k + τ) / (2 * ((m₁ : ℝ) - 1)))) =
      polarD 1 one_mem_Icc ((k + τ) / ((m₁ + m₂ - 2 : ℕ) : ℝ)) := by
  have hm₁' : (2 : ℝ) ≤ m₁ := by exact_mod_cast hm₁
  have h := AngleMap.pl_affine (mergeFinalPL m₁ m₂ hm₁ hm₂) (k := k)
    (by simp only [mergeFinalPL]; omega) hτ
  simp only [mergeFinalPL] at h
  rw [mergeA_of_lt (by omega), mergeA_of_lt (by omega)] at h
  rw [mergeG, AngleMap.diskHomeomorph_polarD]
  congr 1
  have : ((k : ℝ) + τ) / (2 * ((m₁ : ℝ) - 1)) = (k : ℝ) / (2 * ((m₁ : ℝ) - 1)) +
      τ * (((k + 1 : ℕ) : ℝ) / (2 * ((m₁ : ℝ) - 1)) - (k : ℝ) / (2 * ((m₁ : ℝ) - 1))) := by
    push_cast; field_simp; ring
  simp only [mergeFinalPL] at this ⊢
  rw [this, h]
  have h0 : (0 : ℝ) < ((m₁ + m₂ - 2 : ℕ) : ℝ) := by
    have : 0 < m₁ + m₂ - 2 := by omega
    exact_mod_cast this
  push_cast
  field_simp
  ring

theorem mergeG_second {l : ℕ} (hl : l + 1 < m₂) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    mergeG hm₁ hm₂ (polarD 1 one_mem_Icc ((l + τ) / (2 * ((m₂ : ℝ) - 1)) + 1 / 2)) =
      polarD 1 one_mem_Icc (((m₁ - 1 + l : ℕ) + τ) / ((m₁ + m₂ - 2 : ℕ) : ℝ)) := by
  have hm₁' : (2 : ℝ) ≤ m₁ := by exact_mod_cast hm₁
  have hm₂' : (2 : ℝ) ≤ m₂ := by exact_mod_cast hm₂
  have h := AngleMap.pl_affine (mergeFinalPL m₁ m₂ hm₁ hm₂) (k := m₁ - 1 + l)
    (by simp only [mergeFinalPL]; omega) hτ
  simp only [mergeFinalPL] at h
  rw [mergeA_of_ge hm₁ (by omega), mergeA_of_ge hm₁ (by omega)] at h
  rw [mergeG, AngleMap.diskHomeomorph_polarD]
  congr 1
  have hc : ((m₁ - 1 + l : ℕ) : ℝ) = (m₁ : ℝ) - 1 + l := by
    rw [Nat.cast_add, Nat.cast_sub (by omega)]; simp
  have : ((l : ℝ) + τ) / (2 * ((m₂ : ℝ) - 1)) + 1 / 2 =
      1 / 2 + (((m₁ - 1 + l : ℕ) : ℝ) - ((m₁ : ℝ) - 1)) / (2 * ((m₂ : ℝ) - 1)) +
      τ * (1 / 2 + (((m₁ - 1 + l + 1 : ℕ) : ℝ) - ((m₁ : ℝ) - 1)) / (2 * ((m₂ : ℝ) - 1)) -
        (1 / 2 + (((m₁ - 1 + l : ℕ) : ℝ) - ((m₁ : ℝ) - 1)) / (2 * ((m₂ : ℝ) - 1)))) := by
    rw [Nat.cast_succ, hc]; field_simp; ring
  simp only [mergeFinalPL] at this ⊢
  rw [this, h]
  have h0 : (0 : ℝ) < ((m₁ + m₂ - 2 : ℕ) : ℝ) := by
    have : 0 < m₁ + m₂ - 2 := by omega
    exact_mod_cast this
  push_cast
  ring

/-- The seam of a merge: the last edge of the first disc and the last edge of the second disc,
run backwards, have the same image. -/
theorem merge_seam {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    squashUpD (mergeA₁ hm₁ (edgeDisk m₁ (m₁ - 1) τ)) =
      squashDownD (mergeA₂ hm₂ (edgeDisk m₂ (m₂ - 1) (1 - τ))) := by
  rw [mergeA₁_edgeDisk_last hm₁ hτ, mergeA₂_edgeDisk_last hm₂ ⟨by linarith [hτ.2],
    by linarith [hτ.1]⟩]
  apply Subtype.ext
  simp only [squashUpD, squashDownD, coe_polarD, polar, Complex.ofReal_one, one_mul]
  rw [squashUp_eq_squashDown_iff (by simp [norm_circ]) (by simp [norm_circ])]
  refine ⟨squashUp_circ_lower ⟨by linarith [hτ.1], by linarith [hτ.2]⟩, ?_⟩
  rw [conj_circ, ← circ_add_int (-(1 / 2 + τ / 2)) 1]
  congr 1
  push_cast
  ring


/-- The inverse of the seam: two points with the same image under the merge maps of the two
discs lie on the glued last edges, at parameters `τ` and `1 - τ`. -/
theorem merge_seam_inv {za zb : Disk}
    (h : squashUpD (mergeA₁ hm₁ za) = squashDownD (mergeA₂ hm₂ zb)) :
    ∃ τ ∈ Icc (0 : ℝ) 1, za = edgeDisk m₁ (m₁ - 1) τ ∧ zb = edgeDisk m₂ (m₂ - 1) (1 - τ) := by
  have h' := congrArg Subtype.val h
  simp only [squashUpD, squashDownD] at h'
  rw [squashUp_eq_squashDown_iff (mergeA₁ hm₁ za).2 (mergeA₂ hm₂ zb).2] at h'
  obtain ⟨him, hconj⟩ := h'
  obtain ⟨t, ht, hct⟩ := exists_circ_of_im_eq_neg (mergeA₁ hm₁ za).2 him
  have hτ : 2 * t - 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine ⟨2 * t - 1, hτ, ?_, ?_⟩
  · apply (mergeA₁ hm₁).injective
    rw [mergeA₁_edgeDisk_last hm₁ hτ]
    apply Subtype.ext
    rw [hct, coe_polarD, polar, Complex.ofReal_one, one_mul]
    congr 1; ring
  · apply (mergeA₂ hm₂).injective
    rw [mergeA₂_edgeDisk_last hm₂ ⟨by linarith [hτ.2], by linarith [hτ.1]⟩]
    apply Subtype.ext
    rw [hconj, hct, coe_polarD, polar, Complex.ofReal_one, one_mul, conj_circ,
      ← circ_add_int (-t) 1]
    congr 1; push_cast; ring

end DiskMaps

namespace PolyComplex

/-- The data of a merge of two discs of `P`: two different discs `j₁`, `j₂` with at least two
edges each, whose last edges are glued, reversing the direction. -/
structure MergeData (P : PolyComplex) where
  /-- The first disc. -/
  j₁ : P.ι
  /-- The second disc, merged into the first one. -/
  j₂ : P.ι
  ne : j₁ ≠ j₂
  two_le₁ : 2 ≤ P.e j₁
  two_le₂ : 2 ≤ P.e j₂
  pair_last : P.pair (j₁, P.e j₁ - 1) = (j₂, P.e j₂ - 1)
  inv_last : P.inv (j₁, P.e j₁ - 1) = true

namespace MergeData

variable {P : PolyComplex} (M : MergeData P)

/-- The discs after the merge. -/
abbrev ι' : Type := {j : P.ι // j ≠ M.j₂}

/-- The merged disc. -/
def j₁' : M.ι' := ⟨M.j₁, M.ne⟩

/-- The numbers of edges after the merge. -/
def e' (j : M.ι') : ℕ := if j.1 = M.j₁ then P.e M.j₁ + P.e M.j₂ - 2 else P.e j.1

/-- The edges after the merge: edge `l` of `j₂` becomes edge `e j₁ - 1 + l` of the merged disc;
the other edges keep their numbers. -/
def fwd (y : P.ι × ℕ) : M.ι' × ℕ :=
  if h : y.1 = M.j₂ then (M.j₁', P.e M.j₁ - 1 + y.2) else (⟨y.1, h⟩, y.2)

/-- The inverse of `fwd`. -/
def bwd (y : M.ι' × ℕ) : P.ι × ℕ :=
  if y.1.1 = M.j₁ ∧ P.e M.j₁ - 1 ≤ y.2 then (M.j₂, y.2 - (P.e M.j₁ - 1)) else (y.1.1, y.2)

/-- The edges of `P` other than the two glued last edges. -/
def Good (y : P.ι × ℕ) : Prop :=
  P.IsEdge y ∧ (y.1 = M.j₁ → y.2 + 1 < P.e M.j₁) ∧ (y.1 = M.j₂ → y.2 + 1 < P.e M.j₂)

/-- The edges after the merge. -/
def IsEdge' (y : M.ι' × ℕ) : Prop := y.2 < M.e' y.1

theorem e'_j₁' : M.e' M.j₁' = P.e M.j₁ + P.e M.j₂ - 2 := by
  simp [e', j₁']

theorem e'_of_ne {j : M.ι'} (h : j.1 ≠ M.j₁) : M.e' j = P.e j.1 := by
  simp [e', h]

theorem e'_pos (j : M.ι') : 0 < M.e' j := by
  unfold e'
  have := M.two_le₁; have := M.two_le₂
  split_ifs
  · omega
  · exact P.e_pos _

theorem eq_j₁' {j : M.ι'} (h : j.1 = M.j₁) : j = M.j₁' := Subtype.ext h

theorem fwd_j₂ (l : ℕ) : M.fwd (M.j₂, l) = (M.j₁', P.e M.j₁ - 1 + l) := by
  simp [fwd]

theorem fwd_of_ne {j : P.ι} (hj : j ≠ M.j₂) (k : ℕ) : M.fwd (j, k) = (⟨j, hj⟩, k) := by
  simp [fwd, hj]

theorem bwd_of_ge {k : ℕ} (hk : P.e M.j₁ - 1 ≤ k) :
    M.bwd (M.j₁', k) = (M.j₂, k - (P.e M.j₁ - 1)) := by
  simp [bwd, j₁', hk]

theorem bwd_of_lt {k : ℕ} (hk : k < P.e M.j₁ - 1) : M.bwd (M.j₁', k) = (M.j₁, k) := by
  simp [bwd, j₁', show ¬ P.e M.j₁ - 1 ≤ k by omega]

theorem bwd_of_ne {j : M.ι'} (hj : j.1 ≠ M.j₁) (k : ℕ) : M.bwd (j, k) = (j.1, k) := by
  simp [bwd, hj]

theorem good_of_ne {y : P.ι × ℕ} (hy : P.IsEdge y) (h₁ : y ≠ (M.j₁, P.e M.j₁ - 1))
    (h₂ : y ≠ (M.j₂, P.e M.j₂ - 1)) : M.Good y := by
  obtain ⟨j, k⟩ := y
  unfold IsEdge at hy
  simp only at hy
  refine ⟨hy, fun hj => ?_, fun hj => ?_⟩
  · simp only at hj
    subst hj
    have : k ≠ P.e M.j₁ - 1 := fun hk => h₁ (by rw [hk])
    simp only; omega
  · simp only at hj
    subst hj
    have : k ≠ P.e M.j₂ - 1 := fun hk => h₂ (by rw [hk])
    simp only; omega

theorem isEdge_last₁ : P.IsEdge (M.j₁, P.e M.j₁ - 1) := by
  unfold IsEdge; have := M.two_le₁; simp only; omega

theorem good_pair {y : P.ι × ℕ} (hy : M.Good y) : M.Good (P.pair y) := by
  refine M.good_of_ne (P.isEdge_pair hy.1) (fun h => ?_) (fun h => ?_)
  · have : y = (M.j₂, P.e M.j₂ - 1) := by
      rw [← P.pair_pair y hy.1, h, M.pair_last]
    have h2 := hy.2.2 (by rw [this])
    rw [this] at h2; simp only at h2; omega
  · have : y = (M.j₁, P.e M.j₁ - 1) := by
      rw [← P.pair_pair y hy.1, h, ← M.pair_last, P.pair_pair _ M.isEdge_last₁]
    have h2 := hy.2.1 (by rw [this])
    rw [this] at h2; simp only at h2; omega

theorem isEdge'_fwd {y : P.ι × ℕ} (hy : M.Good y) : M.IsEdge' (M.fwd y) := by
  obtain ⟨j, k⟩ := y
  obtain ⟨hk, h₁, h₂⟩ := hy
  unfold IsEdge at hk
  simp only at hk h₁ h₂
  have := M.two_le₁; have := M.two_le₂
  unfold IsEdge'
  by_cases hj₂ : j = M.j₂
  · subst hj₂
    rw [M.fwd_j₂, M.e'_j₁']
    have := h₂ rfl; omega
  · rw [M.fwd_of_ne hj₂]
    by_cases hj₁ : j = M.j₁
    · subst hj₁
      rw [M.eq_j₁' (j := ⟨M.j₁, hj₂⟩) rfl, M.e'_j₁']
      have := h₁ rfl; omega
    · rw [M.e'_of_ne hj₁]; exact hk

theorem good_bwd {y : M.ι' × ℕ} (hy : M.IsEdge' y) : M.Good (M.bwd y) := by
  obtain ⟨j, k⟩ := y
  unfold IsEdge' at hy
  simp only at hy
  have := M.two_le₁; have := M.two_le₂
  by_cases hj₁ : j.1 = M.j₁
  · rw [M.eq_j₁' hj₁] at hy ⊢
    rw [M.e'_j₁'] at hy
    by_cases hk : P.e M.j₁ - 1 ≤ k
    · rw [M.bwd_of_ge hk]
      refine ⟨?_, fun h => absurd h M.ne.symm, fun _ => ?_⟩
      · unfold IsEdge; simp only; omega
      · simp only; omega
    · rw [M.bwd_of_lt (by omega)]
      refine ⟨?_, fun _ => ?_, fun h => absurd h M.ne⟩
      · unfold IsEdge; simp only; omega
      · simp only; omega
  · rw [M.bwd_of_ne hj₁]
    rw [M.e'_of_ne hj₁] at hy
    exact ⟨hy, fun h => absurd h hj₁, fun h => absurd h j.2⟩

theorem bwd_fwd {y : P.ι × ℕ} (hy : M.Good y) : M.bwd (M.fwd y) = y := by
  obtain ⟨j, k⟩ := y
  obtain ⟨hk, h₁, h₂⟩ := hy
  simp only at h₁ h₂
  by_cases hj₂ : j = M.j₂
  · subst hj₂
    rw [M.fwd_j₂, M.bwd_of_ge (by omega)]
    ext <;> simp only; omega
  · rw [M.fwd_of_ne hj₂]
    by_cases hj₁ : j = M.j₁
    · subst hj₁
      have := h₁ rfl
      rw [M.eq_j₁' (j := ⟨M.j₁, hj₂⟩) rfl, M.bwd_of_lt (by omega)]
    · rw [M.bwd_of_ne hj₁]

theorem fwd_bwd {y : M.ι' × ℕ} (hy : M.IsEdge' y) : M.fwd (M.bwd y) = y := by
  obtain ⟨j, k⟩ := y
  by_cases hj₁ : j.1 = M.j₁
  · rw [M.eq_j₁' hj₁]
    by_cases hk : P.e M.j₁ - 1 ≤ k
    · rw [M.bwd_of_ge hk, M.fwd_j₂]
      ext <;> simp only; omega
    · rw [M.bwd_of_lt (by omega), M.fwd_of_ne M.ne]
      rfl
  · rw [M.bwd_of_ne hj₁, M.fwd_of_ne j.2]

theorem fwd_injective {y z : P.ι × ℕ} (hy : M.Good y) (hz : M.Good z)
    (h : M.fwd y = M.fwd z) : y = z := by
  rw [← M.bwd_fwd hy, h, M.bwd_fwd hz]

/-- The complex after the merge. -/
def toComplex : PolyComplex where
  ι := M.ι'
  e := M.e'
  e_pos := M.e'_pos
  pair y := M.fwd (P.pair (M.bwd y))
  inv y := P.inv (M.bwd y)
  pair_lt y hy := M.isEdge'_fwd (M.good_pair (M.good_bwd hy))
  pair_pair y hy := by
    rw [M.bwd_fwd (M.good_pair (M.good_bwd hy)), P.pair_pair _ (M.good_bwd hy).1,
      M.fwd_bwd hy]
  inv_pair y hy := by
    rw [M.bwd_fwd (M.good_pair (M.good_bwd hy)), P.inv_pair _ (M.good_bwd hy).1]

theorem toComplex_pair_fwd {y : P.ι × ℕ} (hy : M.Good y) :
    M.toComplex.pair (M.fwd y) = M.fwd (P.pair y) := by
  change M.fwd (P.pair (M.bwd (M.fwd y))) = _
  rw [M.bwd_fwd hy]

theorem toComplex_inv_fwd {y : P.ι × ℕ} (hy : M.Good y) :
    M.toComplex.inv (M.fwd y) = P.inv y := by
  change P.inv (M.bwd (M.fwd y)) = _
  rw [M.bwd_fwd hy]

/-- The map of the discs of a merge. -/
def map (p : P.Pt) : M.toComplex.Pt :=
  if h : p.1 = M.j₂ then
    ⟨M.j₁', mergeG M.two_le₁ M.two_le₂ (squashDownD (mergeA₂ M.two_le₂ p.2))⟩
  else if p.1 = M.j₁ then
    ⟨⟨p.1, h⟩, mergeG M.two_le₁ M.two_le₂ (squashUpD (mergeA₁ M.two_le₁ p.2))⟩
  else ⟨⟨p.1, h⟩, p.2⟩

theorem map_j₂ (z : Disk) :
    M.map ⟨M.j₂, z⟩ = ⟨M.j₁', mergeG M.two_le₁ M.two_le₂ (squashDownD (mergeA₂ M.two_le₂ z))⟩ := by
  simp [map]

theorem map_j₁ (z : Disk) :
    M.map ⟨M.j₁, z⟩ = ⟨M.j₁', mergeG M.two_le₁ M.two_le₂ (squashUpD (mergeA₁ M.two_le₁ z))⟩ := by
  simp [map, M.ne, j₁']

theorem map_of_ne {j : P.ι} (h₁ : j ≠ M.j₁) (h₂ : j ≠ M.j₂) (z : Disk) :
    M.map ⟨j, z⟩ = ⟨⟨j, h₂⟩, z⟩ := by
  simp [map, h₁, h₂]

theorem continuous_map : Continuous M.map := by
  apply continuous_sigma
  intro j
  by_cases h₂ : j = M.j₂
  · subst h₂
    simp only [map_j₂]
    exact continuous_sigmaMk.comp ((mergeG _ _).continuous.comp
      (continuous_squashDownD.comp (mergeA₂ _).continuous))
  · by_cases h₁ : j = M.j₁
    · subst h₁
      simp only [map_j₁]
      exact continuous_sigmaMk.comp ((mergeG _ _).continuous.comp
        (continuous_squashUpD.comp (mergeA₁ _).continuous))
    · simp only [M.map_of_ne h₁ h₂]
      exact continuous_sigmaMk (σ := fun _ : M.ι' => Disk)

theorem map_point {y : P.ι × ℕ} (hy : M.Good y) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    M.map (P.point y τ) = M.toComplex.point (M.fwd y) τ := by
  obtain ⟨j, k⟩ := y
  obtain ⟨hk, h₁, h₂⟩ := hy
  unfold IsEdge at hk
  simp only at hk h₁ h₂
  have hm₁ := M.two_le₁
  have hm₂ := M.two_le₂
  simp only [point]
  by_cases hj₂ : j = M.j₂
  · subst hj₂
    have hl := h₂ rfl
    rw [M.map_j₂, M.fwd_j₂]
    refine Sigma.ext rfl (heq_of_eq ?_)
    change _ = edgeDisk (M.e' M.j₁') _ τ
    rw [M.e'_j₁', mergeA₂_edgeDisk _ hl hτ, squashDownD_polarD, mergeG_second _ _ hl hτ]
    · rfl
    · have hm₂' : (2 : ℝ) ≤ P.e M.j₂ := by exact_mod_cast hm₂
      have hkl : (k : ℝ) + 1 ≤ P.e M.j₂ - 1 := by
        have : ((k + 1 + 1 : ℕ) : ℝ) ≤ P.e M.j₂ := by exact_mod_cast hl
        push_cast at this; linarith
      constructor
      · have : 0 ≤ ((k : ℝ) + τ) / (2 * ((P.e M.j₂ : ℝ) - 1)) :=
          div_nonneg (by linarith [hτ.1, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]) (by linarith)
        linarith
      · have : ((k : ℝ) + τ) / (2 * ((P.e M.j₂ : ℝ) - 1)) ≤ 1 / 2 := by
          rw [div_le_iff₀ (by linarith)]; linarith [hτ.2]
        linarith
  · rw [M.fwd_of_ne hj₂]
    by_cases hj₁ : j = M.j₁
    · subst hj₁
      have hl := h₁ rfl
      rw [M.map_j₁, M.eq_j₁' (j := ⟨M.j₁, hj₂⟩) rfl]
      refine Sigma.ext rfl (heq_of_eq ?_)
      change _ = edgeDisk (M.e' M.j₁') _ τ
      rw [M.e'_j₁', mergeA₁_edgeDisk _ hl hτ, squashUpD_polarD, mergeG_first _ _ hl hτ]
      · rfl
      · have hm₁' : (2 : ℝ) ≤ P.e M.j₁ := by exact_mod_cast hm₁
        have hkl : (k : ℝ) + 1 ≤ P.e M.j₁ - 1 := by
          have : ((k + 1 + 1 : ℕ) : ℝ) ≤ P.e M.j₁ := by exact_mod_cast hl
          push_cast at this; linarith
        constructor
        · exact div_nonneg (by linarith [hτ.1, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
            (by linarith)
        · rw [div_le_iff₀ (by linarith)]; linarith [hτ.2]
    · rw [M.map_of_ne hj₁ hj₂]
      refine Sigma.ext rfl (heq_of_eq ?_)
      change _ = edgeDisk (M.e' ⟨j, hj₂⟩) _ τ
      rw [M.e'_of_ne hj₁]

theorem map_seam {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    M.map (P.point (M.j₁, P.e M.j₁ - 1) τ) = M.map (P.point (M.j₂, P.e M.j₂ - 1) (1 - τ)) := by
  simp only [point]
  rw [M.map_j₁, M.map_j₂, merge_seam M.two_le₁ M.two_le₂ hτ]

theorem sigma_mk_eq {ι : Type} {i i' : ι} {z z' : Disk}
    (h : (⟨i, z⟩ : Σ _ : ι, Disk) = ⟨i', z'⟩) : i = i' ∧ z = z' := by
  obtain ⟨h1, h2⟩ := Sigma.mk.inj h
  exact ⟨h1, eq_of_heq h2⟩

theorem rel_seam {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    P.Rel (P.point (M.j₁, P.e M.j₁ - 1) τ) (P.point (M.j₂, P.e M.j₂ - 1) (1 - τ)) := by
  refine ⟨(M.j₁, P.e M.j₁ - 1), M.isEdge_last₁, ?_, τ, hτ, rfl, ?_⟩
  · rw [M.pair_last]; intro h; exact M.ne (congrArg Prod.fst h).symm
  · rw [M.pair_last, M.inv_last, flipParam_true]

theorem map_fib {a b : P.Pt} (h : M.map a = M.map b) : Relation.EqvGen P.Rel a b := by
  obtain ⟨ja, za⟩ := a
  obtain ⟨jb, zb⟩ := b
  have seam : ∀ za zb : Disk, M.map ⟨M.j₁, za⟩ = M.map ⟨M.j₂, zb⟩ →
      Relation.EqvGen P.Rel ⟨M.j₁, za⟩ ⟨M.j₂, zb⟩ := by
    intro za zb h
    rw [M.map_j₁, M.map_j₂] at h
    replace h := sigma_mk_eq h
    obtain ⟨τ, hτ, rfl, rfl⟩ := merge_seam_inv M.two_le₁ M.two_le₂ ((mergeG _ _).injective h.2)
    exact .rel _ _ (M.rel_seam hτ)
  by_cases ha₂ : ja = M.j₂
  · subst ha₂
    by_cases hb₂ : jb = M.j₂
    · subst hb₂
      rw [M.map_j₂, M.map_j₂] at h
      replace h := sigma_mk_eq h
      rw [(mergeA₂ _).injective (injective_squashDownD ((mergeG _ _).injective h.2))]
      exact .refl _
    · by_cases hb₁ : jb = M.j₁
      · subst hb₁
        exact .symm _ _ (seam _ _ h.symm)
      · rw [M.map_j₂, M.map_of_ne hb₁ hb₂] at h
        replace h := sigma_mk_eq h
        exact absurd (congrArg Subtype.val h.1).symm hb₁
  · by_cases ha₁ : ja = M.j₁
    · subst ha₁
      by_cases hb₂ : jb = M.j₂
      · subst hb₂; exact seam _ _ h
      · by_cases hb₁ : jb = M.j₁
        · subst hb₁
          rw [M.map_j₁, M.map_j₁] at h
          replace h := sigma_mk_eq h
          rw [(mergeA₁ _).injective (injective_squashUpD ((mergeG _ _).injective h.2))]
          exact .refl _
        · rw [M.map_j₁, M.map_of_ne hb₁ hb₂] at h
          replace h := sigma_mk_eq h
          exact absurd (congrArg Subtype.val h.1).symm hb₁
    · rw [M.map_of_ne ha₁ ha₂] at h
      by_cases hb₂ : jb = M.j₂
      · subst hb₂
        rw [M.map_j₂] at h
        replace h := sigma_mk_eq h
        exact absurd (congrArg Subtype.val h.1) ha₁
      · by_cases hb₁ : jb = M.j₁
        · subst hb₁
          rw [M.map_j₁] at h
          replace h := sigma_mk_eq h
          exact absurd (congrArg Subtype.val h.1) ha₁
        · rw [M.map_of_ne hb₁ hb₂] at h
          replace h := sigma_mk_eq h
          have hj : ja = jb := congrArg Subtype.val h.1
          subst hj
          rw [h.2]
          exact .refl _

theorem surjective_map : Surjective M.map := by
  rintro ⟨j, w⟩
  by_cases hj : j.1 = M.j₁
  · rw [M.eq_j₁' hj]
    set u := (mergeG M.two_le₁ M.two_le₂).symm w with hu
    by_cases him : 0 ≤ (u : ℂ).im
    · obtain ⟨v, hv, hvu⟩ := exists_squashUp u.2 him
      refine ⟨⟨M.j₁, (mergeA₁ M.two_le₁).symm ⟨v, hv⟩⟩, ?_⟩
      rw [M.map_j₁, Homeomorph.apply_symm_apply]
      have : squashUpD ⟨v, hv⟩ = u := Subtype.ext hvu
      rw [this, hu, Homeomorph.apply_symm_apply]
    · obtain ⟨v, hv, hvu⟩ := exists_squashDown u.2 (le_of_lt (not_le.1 him))
      refine ⟨⟨M.j₂, (mergeA₂ M.two_le₂).symm ⟨v, hv⟩⟩, ?_⟩
      rw [M.map_j₂, Homeomorph.apply_symm_apply]
      have : squashDownD ⟨v, hv⟩ = u := Subtype.ext hvu
      rw [this, hu, Homeomorph.apply_symm_apply]
  · exact ⟨⟨j.1, w⟩, M.map_of_ne hj j.2 w⟩

/-- **Merging two discs along a glued edge** does not change the space. -/
def mergeHomeomorph : P.Space ≃ₜ M.toComplex.Space :=
  P.homeomorphOfMap M.toComplex M.map M.continuous_map M.surjective_map
    (fun _ _ h => M.map_fib h)
    (by
      rintro a b ⟨y, hy, hne, τ, hτ, rfl, rfl⟩
      by_cases hyx : y = (M.j₁, P.e M.j₁ - 1)
      · subst hyx
        rw [M.pair_last, M.inv_last, flipParam_true, M.map_seam hτ]
        exact .refl _
      by_cases hyx' : y = (M.j₂, P.e M.j₂ - 1)
      · subst hyx'
        have hp : P.pair (M.j₂, P.e M.j₂ - 1) = (M.j₁, P.e M.j₁ - 1) := by
          rw [← M.pair_last, P.pair_pair _ M.isEdge_last₁]
        have hi : P.inv (M.j₂, P.e M.j₂ - 1) = true := by
          rw [← M.pair_last, P.inv_pair _ M.isEdge_last₁, M.inv_last]
        rw [hp, hi, flipParam_true, M.map_seam ⟨by linarith [hτ.2], by linarith [hτ.1]⟩,
          sub_sub_cancel]
        exact .refl _
      have hg := M.good_of_ne hy hyx hyx'
      refine .rel _ _ ⟨M.fwd y, M.isEdge'_fwd hg, ?_, τ, hτ, M.map_point hg hτ, ?_⟩
      · rw [M.toComplex_pair_fwd hg]
        exact fun h => hne (M.fwd_injective (M.good_pair hg) hg h)
      · rw [M.map_point (M.good_pair hg) (flipParam_mem hτ), M.toComplex_pair_fwd hg,
          M.toComplex_inv_fwd hg])
    (by
      rintro c d ⟨y', hy', hne, τ, hτ, rfl, rfl⟩
      have hg := M.good_bwd hy'
      refine ⟨P.point (M.bwd y') τ, P.point (P.pair (M.bwd y'))
        (flipParam (P.inv (M.bwd y')) τ), ?_, ?_, .rel _ _ ⟨M.bwd y', hg.1, ?_, τ, hτ, rfl, rfl⟩⟩
      · rw [M.map_point hg hτ, M.fwd_bwd hy']
      · rw [M.map_point (M.good_pair hg) (flipParam_mem hτ)]
        rfl
      · intro h
        apply hne
        change M.fwd (P.pair (M.bwd y')) = y'
        rw [h, M.fwd_bwd hy'])

theorem mergeHomeomorph_proj (a : P.Pt) :
    M.mergeHomeomorph (P.proj a) = M.toComplex.proj (M.map a) :=
  homeomorphOfMap_proj _ _ _ _ _ _ _ _ _

theorem toComplex_isClosed (h : P.IsClosed) : M.toComplex.IsClosed := by
  intro y' hy' hpy
  have hg := M.good_bwd hy'
  apply h _ hg.1
  apply M.fwd_injective (M.good_pair hg) hg
  rw [M.fwd_bwd hy']
  exact hpy

theorem toComplex_two_le (h : ∀ j, 2 ≤ P.e j) (j : M.toComplex.ι) : 2 ≤ M.toComplex.e j := by
  change 2 ≤ M.e' j
  unfold e'
  have := M.two_le₁; have := M.two_le₂
  split_ifs
  · omega
  · exact h _

theorem card_toComplex_lt : Fintype.card M.toComplex.ι < Fintype.card P.ι :=
  Fintype.card_subtype_lt (p := fun j => j ≠ M.j₂) (x := M.j₂) (fun h => h rfl)

end MergeData

/-! ### The normal form -/

variable (P : PolyComplex)

theorem rotEdge_of_ne {j₀ : P.ι} {r : ℕ} {x : P.ι × ℕ} (h : x.1 ≠ j₀) : P.rotEdge j₀ r x = x := by
  simp [rotEdge, h]

theorem reflEdge_of_ne {j₀ : P.ι} {x : P.ι × ℕ} (h : x.1 ≠ j₀) : P.reflEdge j₀ x = x := by
  simp [reflEdge, h]

theorem rotate_isClosed {j₀ : P.ι} {r : ℕ} (hr : r < P.e j₀) (h : P.IsClosed) :
    (P.rotate j₀ r hr).IsClosed := by
  intro x hx hpx
  have hx' : P.IsEdge (P.unrotEdge j₀ r x) := P.isEdge_unrotEdge hx
  apply h _ hx'
  have : P.rotEdge j₀ r (P.pair (P.unrotEdge j₀ r x)) = P.rotEdge j₀ r (P.unrotEdge j₀ r x) := by
    rw [P.rotEdge_unrotEdge hr hx]; exact hpx
  rw [← P.unrotEdge_rotEdge hr (P.isEdge_pair hx'), this, P.unrotEdge_rotEdge hr hx']

theorem reflect_isClosed {j₀ : P.ι} (h : P.IsClosed) : (P.reflect j₀).IsClosed := by
  intro x hx hpx
  have hx' : P.IsEdge (P.reflEdge j₀ x) := P.isEdge_reflEdge hx
  apply h _ hx'
  have : P.reflEdge j₀ (P.pair (P.reflEdge j₀ x)) = P.reflEdge j₀ (P.reflEdge j₀ x) := by
    rw [P.reflEdge_reflEdge hx]; exact hpx
  rw [← P.reflEdge_reflEdge (P.isEdge_pair hx'), this, P.reflEdge_reflEdge hx']

theorem rotEdge_self_last {j₀ : P.ι} {i : ℕ} (hi : i < P.e j₀) :
    P.rotEdge j₀ (P.e j₀ - 1 - i) (j₀, i) = (j₀, P.e j₀ - 1) := by
  simp only [rotEdge, ↓reduceIte]
  rw [show i + (P.e j₀ - 1 - i) = P.e j₀ - 1 by omega, Nat.mod_eq_of_lt (by omega)]

/-- A glued edge between two different discs, reversing the direction, can be brought into the
position of a merge by rotating the numbering of the edges of both discs. -/
theorem exists_mergeData_of_inv (hcl : P.IsClosed) (h2 : ∀ j, 2 ≤ P.e j) {y : P.ι × ℕ}
    (hy : P.IsEdge y) (hcross : (P.pair y).1 ≠ y.1) (hinv : P.inv y = true) :
    ∃ (P' : PolyComplex) (_ : MergeData P'), Nonempty (P.Space ≃ₜ P'.Space) ∧ P'.IsClosed ∧
      (∀ j, 2 ≤ P'.e j) ∧ Fintype.card P'.ι = Fintype.card P.ι := by
  obtain ⟨j₁, i₁⟩ := y
  obtain ⟨⟨j₂, i₂⟩, hp⟩ : ∃ z, P.pair (j₁, i₁) = z := ⟨_, rfl⟩
  rw [hp] at hcross
  simp only at hcross
  have hy₂ : P.IsEdge (j₂, i₂) := hp ▸ P.isEdge_pair hy
  unfold IsEdge at hy hy₂
  simp only at hy hy₂
  have hr₁ : P.e j₁ - 1 - i₁ < P.e j₁ := by omega
  set P₁ := P.rotate j₁ (P.e j₁ - 1 - i₁) hr₁ with hP₁
  have hp₁ : P₁.pair (j₁, P.e j₁ - 1) = (j₂, i₂) := by
    rw [← P.rotEdge_self_last hy, P.rotate_pair_rotEdge hr₁ (x := (j₁, i₁)) hy, hp,
      P.rotEdge_of_ne hcross]
  have hinv₁ : P₁.inv (j₁, P.e j₁ - 1) = true := by
    rw [← P.rotEdge_self_last hy, P.rotate_inv_rotEdge hr₁ (x := (j₁, i₁)) hy, hinv]
  have hr₂ : P₁.e j₂ - 1 - i₂ < P₁.e j₂ := by change P.e j₂ - 1 - i₂ < P.e j₂; omega
  have hy₁ : P₁.IsEdge (j₁, P.e j₁ - 1) := by
    change P.e j₁ - 1 < P.e j₁; omega
  set P₂ := P₁.rotate j₂ (P₁.e j₂ - 1 - i₂) hr₂ with hP₂
  have hfix : P₁.rotEdge j₂ (P₁.e j₂ - 1 - i₂) (j₁, P.e j₁ - 1) = (j₁, P.e j₁ - 1) :=
    P₁.rotEdge_of_ne (Ne.symm hcross)
  have hp₂ : P₂.pair (j₁, P₂.e j₁ - 1) = (j₂, P₂.e j₂ - 1) := by
    change P₂.pair (j₁, P.e j₁ - 1) = (j₂, P.e j₂ - 1)
    rw [← hfix, P₁.rotate_pair_rotEdge hr₂ hy₁, hp₁]
    exact P₁.rotEdge_self_last (j₀ := j₂) (i := i₂) hy₂
  have hinv₂ : P₂.inv (j₁, P₂.e j₁ - 1) = true := by
    change P₂.inv (j₁, P.e j₁ - 1) = true
    rw [← hfix, P₁.rotate_inv_rotEdge hr₂ hy₁, hinv₁]
  refine ⟨P₂, ⟨j₁, j₂, Ne.symm hcross, h2 j₁, h2 j₂, hp₂, hinv₂⟩,
    ⟨(P.rotateHomeomorph j₁ _ hr₁).trans (P₁.rotateHomeomorph j₂ _ hr₂)⟩,
    P₁.rotate_isClosed hr₂ (P.rotate_isClosed hr₁ hcl), h2, rfl⟩

/-- Any glued edge between two different discs can be brought into the position of a merge. -/
theorem exists_mergeData (hcl : P.IsClosed) (h2 : ∀ j, 2 ≤ P.e j) {y : P.ι × ℕ}
    (hy : P.IsEdge y) (hcross : (P.pair y).1 ≠ y.1) :
    ∃ (P' : PolyComplex) (_ : MergeData P'), Nonempty (P.Space ≃ₜ P'.Space) ∧ P'.IsClosed ∧
      (∀ j, 2 ≤ P'.e j) ∧ Fintype.card P'.ι = Fintype.card P.ι := by
  by_cases hi : P.inv y = true
  · exact P.exists_mergeData_of_inv hcl h2 hy hcross hi
  · have hcross' : ((P.reflect (P.pair y).1).pair y).1 ≠ y.1 := by
      change (P.reflEdge _ (P.pair (P.reflEdge _ y))).1 ≠ y.1
      rw [P.reflEdge_fst, P.reflEdge_of_ne (Ne.symm hcross)]
      exact hcross
    have hinv' : (P.reflect (P.pair y).1).inv y = true := by
      change xor (P.inv (P.reflEdge _ y)) (xor (decide (y.1 = (P.pair y).1))
        (decide ((P.pair (P.reflEdge _ y)).1 = (P.pair y).1))) = true
      rw [P.reflEdge_of_ne (Ne.symm hcross)]
      simp [Ne.symm hcross, hi]
    obtain ⟨P', M, ⟨e⟩, hcl', h2', hcard⟩ := (P.reflect (P.pair y).1).exists_mergeData_of_inv
      (P.reflect_isClosed hcl) h2 hy hcross' hinv'
    exact ⟨P', M, ⟨(P.reflectHomeomorph _).trans e⟩, hcl', h2', hcard⟩

/-- In a connected complex with at least two discs, some edge is glued to an edge of another
disc. -/
theorem exists_cross_edge [ConnectedSpace P.Space] {j₀ j₁ : P.ι} (hne : j₀ ≠ j₁) :
    ∃ y, P.IsEdge y ∧ (P.pair y).1 ≠ y.1 := by
  by_contra h'
  have h : ∀ y, P.IsEdge y → (P.pair y).1 = y.1 := fun y hy =>
    by_contra fun hne => h' ⟨y, hy, hne⟩
  have hrel : ∀ a b, P.Rel a b → a.1 = b.1 := by
    rintro a b ⟨y, hy, -, τ, -, rfl, rfl⟩
    exact (h y hy).symm
  have heqv : ∀ a b, Relation.EqvGen P.Rel a b → a.1 = b.1 := by
    intro a b hab
    induction hab with
    | rel a b hab => exact hrel a b hab
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  set S : Set P.Space := P.proj '' range (Sigma.mk j₀) with hS
  have hpre : P.proj ⁻¹' S = range (Sigma.mk j₀) := by
    ext a
    constructor
    · rintro ⟨b, ⟨z, rfl⟩, hb⟩
      have := heqv _ _ ((P.proj_eq_proj_iff).1 hb)
      obtain ⟨ja, za⟩ := a
      change j₀ = ja at this
      subst this
      exact ⟨za, rfl⟩
    · intro ha; exact ⟨a, ha, rfl⟩
  have hclo : IsClopen S := by
    constructor
    · rw [← P.isQuotientMap_proj.isCoinducing.isClosed_preimage, hpre]
      exact isClopen_range_sigmaMk.1
    · rw [← P.isQuotientMap_proj.isCoinducing.isOpen_preimage, hpre]
      exact isClopen_range_sigmaMk.2
  have z₀ : Disk := ⟨0, by simp⟩
  rcases isClopen_iff.1 hclo with h' | h'
  · have : P.proj ⟨j₀, z₀⟩ ∈ S := ⟨⟨j₀, z₀⟩, ⟨z₀, rfl⟩, rfl⟩
    rw [h'] at this; exact this
  · have : (⟨j₁, z₀⟩ : P.Pt) ∈ P.proj ⁻¹' S := by rw [h']; trivial
    rw [hpre] at this
    obtain ⟨_, h''⟩ := this
    exact hne (congrArg Sigma.fst h'')

/-- A finite set with a fixed-point-free involution has an even number of elements. -/
theorem exists_eq_two_mul_of_involution {m : ℕ} (f : Fin m → Fin m) (hf : ∀ i, f (f i) = i)
    (hne : ∀ i, f i ≠ i) : ∃ n, m = 2 * n := by
  classical
  have h := Equiv.Perm.card_fixedPoints_modEq (p := 2) (n := 1) (f := f) (by
    funext i; exact hf i)
  have h0 : Fintype.card (Function.fixedPoints f) = 0 := by
    rw [Fintype.card_eq_zero_iff]
    exact ⟨fun ⟨i, hi⟩ => hne i hi⟩
  rw [h0, Fintype.card_fin] at h
  exact ⟨m / 2, by unfold Nat.ModEq at h; omega⟩

theorem flipParam_eq_partnerParam {n : ℕ} (w : EdgePairing n) (i : Fin (2 * n)) (τ : ℝ) :
    flipParam (w.inv i) τ = w.partnerParam i τ := by
  unfold flipParam EdgePairing.partnerParam; cases w.inv i <;> rfl

/-- **One disc.** A polygon complex with one disc and no free edge is a polygon model. -/
theorem exists_homeomorph_polygon_of_forall_eq {j₀ : P.ι} (hj : ∀ j, j = j₀)
    (hcl : P.IsClosed) : ∃ (n : ℕ) (w : EdgePairing n), Nonempty (P.Space ≃ₜ Polygon w) := by
  have hfst : ∀ x, (P.pair x).1 = j₀ := fun x => hj _
  have hlt : ∀ k, k < P.e j₀ → (P.pair (j₀, k)).2 < P.e j₀ := fun k hk => by
    have := P.pair_lt (j₀, k) hk
    rwa [hfst] at this
  have hpe : ∀ k, P.pair (j₀, k) = (j₀, (P.pair (j₀, k)).2) := fun k => Prod.ext (hfst _) rfl
  let f : Fin (P.e j₀) → Fin (P.e j₀) := fun i => ⟨(P.pair (j₀, i)).2, hlt i i.2⟩
  have hff : ∀ i, f (f i) = i := fun i => Fin.ext (by
    change (P.pair (j₀, (P.pair (j₀, (i : ℕ))).2)).2 = i
    rw [← hpe, P.pair_pair _ i.2])
  have hfne : ∀ i, f i ≠ i := fun i h => hcl (j₀, i) i.2 (by
    rw [hpe]; exact Prod.ext rfl (congrArg Fin.val h))
  obtain ⟨n, hn⟩ := exists_eq_two_mul_of_involution f hff hfne
  let w : EdgePairing n :=
    { pair := fun i => ⟨(P.pair (j₀, i)).2, by have := i.2; have := hlt i (by omega); omega⟩
      pair_pair := fun i => Fin.ext (by
        change (P.pair (j₀, (P.pair (j₀, (i : ℕ))).2)).2 = i
        rw [← hpe, P.pair_pair _ (by have := i.2; change (i : ℕ) < P.e j₀; omega)])
      pair_ne := fun i h => hcl (j₀, i) (by have := i.2; change (i : ℕ) < P.e j₀; omega) (by
        rw [hpe]; exact Prod.ext rfl (congrArg Fin.val h))
      inv := fun i => P.inv (j₀, i)
      inv_pair := fun i => by
        change P.inv (j₀, (P.pair (j₀, (i : ℕ))).2) = P.inv (j₀, i)
        rw [← hpe, P.inv_pair _ (by have := i.2; change (i : ℕ) < P.e j₀; omega)] }
  refine ⟨n, w, ⟨quotHomeomorphOfMap (fun p : P.Pt => p.2) (isQuotientMap_of_compact
    (continuous_sigma fun _ => continuous_id) fun z => ⟨⟨j₀, z⟩, rfl⟩) ?_ ?_ ?_⟩⟩
  · rintro ⟨ja, za⟩ ⟨jb, zb⟩ h
    obtain rfl := hj ja
    obtain rfl := hj jb
    change za = zb at h
    subst h
    exact .refl _
  · rintro a b ⟨⟨j, k⟩, hy, hne, τ, hτ, rfl, rfl⟩
    obtain rfl := hj j
    have hk : k < 2 * n := by have : k < P.e j := hy; omega
    refine .rel _ _ ⟨⟨k, hk⟩, τ, hτ, ?_, ?_⟩
    · change edgeDisk (P.e j) k τ = _
      rw [edgePointDisk_eq_edgeDisk, hn]
    · change edgeDisk (P.e (P.pair (j, k)).1) (P.pair (j, k)).2 (flipParam (P.inv (j, k)) τ) = _
      rw [edgePointDisk_eq_edgeDisk, hfst, hn, ← flipParam_eq_partnerParam]
  · rintro c d ⟨i, τ, hτ, rfl, rfl⟩
    have hi : (i : ℕ) < P.e j₀ := by have := i.2; omega
    refine ⟨P.point (j₀, i) τ, P.point (P.pair (j₀, i)) (flipParam (P.inv (j₀, i)) τ), ?_, ?_,
      .rel _ _ ⟨(j₀, i), hi, hcl _ hi, τ, hτ, rfl, rfl⟩⟩
    · change edgeDisk (P.e j₀) i τ = _
      rw [edgePointDisk_eq_edgeDisk, hn]
    · change edgeDisk (P.e (P.pair (j₀, i)).1) (P.pair (j₀, i)).2
        (flipParam (P.inv (j₀, i)) τ) = _
      rw [edgePointDisk_eq_edgeDisk, hfst, hn, ← flipParam_eq_partnerParam]

/-- **Normal form of polygon complexes.** The space of a connected polygon complex without free
edges, with at least two edges on each disc, is homeomorphic to a polygon model `Polygon w`. -/
theorem exists_homeomorph_polygon [ConnectedSpace P.Space] (hcl : P.IsClosed)
    (h2 : ∀ j, 2 ≤ P.e j) : ∃ (n : ℕ) (w : EdgePairing n), Nonempty (P.Space ≃ₜ Polygon w) := by
  suffices H : ∀ k (Q : PolyComplex), Fintype.card Q.ι = k → ConnectedSpace Q.Space →
      Q.IsClosed → (∀ j, 2 ≤ Q.e j) →
        ∃ (n : ℕ) (w : EdgePairing n), Nonempty (Q.Space ≃ₜ Polygon w) from
    H _ P rfl inferInstance hcl h2
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro Q hk hconn hcl h2
    obtain ⟨q⟩ := hconn.toNonempty
    obtain ⟨⟨j₀, _⟩, -⟩ := Q.surjective_proj q
    by_cases hsub : ∃ j₁ : Q.ι, j₁ ≠ j₀
    · obtain ⟨j₁, hne⟩ := hsub
      obtain ⟨y, hy, hcross⟩ := Q.exists_cross_edge hne
      obtain ⟨P', M, ⟨e⟩, hcl', h2', hcard⟩ := Q.exists_mergeData hcl h2 hy hcross
      have : ConnectedSpace P'.Space := e.surjective.connectedSpace e.continuous
      have hc : ConnectedSpace M.toComplex.Space :=
        M.mergeHomeomorph.surjective.connectedSpace M.mergeHomeomorph.continuous
      obtain ⟨n, w, ⟨e'⟩⟩ := ih _ (by rw [← hk, ← hcard]; exact M.card_toComplex_lt)
        M.toComplex rfl hc (M.toComplex_isClosed hcl') (M.toComplex_two_le h2')
      exact ⟨n, w, ⟨e.trans (M.mergeHomeomorph.trans e')⟩⟩
    · exact Q.exists_homeomorph_polygon_of_forall_eq
        (fun j => by_contra fun h => hsub ⟨j, h⟩) hcl

end PolyComplex

end TopComb.Surface
