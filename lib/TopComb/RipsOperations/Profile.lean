module

public import TopComb.OperationStability.Interleaving

/-!
# Direct interleavings for diagrams with a constant initial interval

For the estimates of §5 of arXiv:2503.17130 it suffices to know that the
transition maps are invertible at small positive scales, and vanish in
certain regions. The proof constructs the interleaving directly. The argument applies
to diagrams in any category with zero morphisms.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits PaperLib.CategoryTheory
open TopComb.OperationStability
open scoped Classical ENNReal NNReal

universe v w

namespace TopComb.RipsOperations

variable {C : Type v} [Category.{w} C] [HasZeroMorphisms C]
  {V W : ℝ ⥤ C} {q z c b δ : ℝ}

/-- A profile with invertible transitions on `(0,q]`, support in `(0,b]`,
and no bar meeting both `(-∞,z)` and `(c,∞)`, stated in terms of morphisms. -/
structure Profile (V : ℝ ⥤ C) (q z c b : ℝ) : Prop where
  flat : ∀ s, 0 < s → ∀ h : s ≤ q, IsIso (V.map (homOfLE h))
  vanish : ∀ {s t} (h : s ≤ t), s ≤ 0 ∨ b < t ∨ s < z ∧ c < t → V.map (homOfLE h) = 0

namespace Profile

variable (D : Profile V q z c b) (E : Profile W q z c b)

/-- Transport from the reference value at `q` to every positive scale. -/
def fromBase (t : ℝ) (ht : 0 < t) : V.obj q ⟶ V.obj t :=
  if h : t ≤ q then
    letI := D.flat _ ht h
    inv (V.map (homOfLE h))
  else V.map (homOfLE (le_of_not_ge h))

theorem fromBase_inv {s : ℝ} (hs : 0 < s) (h : s ≤ q) :
    D.fromBase s hs ≫ V.map (homOfLE h) = 𝟙 _ := by
  have := D.flat s hs h
  rw [fromBase, dite_eq_left h]
  exact IsIso.inv_hom_id _

theorem inv_fromBase {s : ℝ} (hs : 0 < s) (h : s ≤ q) :
    V.map (homOfLE h) ≫ D.fromBase s hs = 𝟙 _ := by
  have := D.flat s hs h
  rw [fromBase, dite_eq_left h]
  exact IsIso.hom_inv_id _

theorem fromBase_natural {s t : ℝ} (hs : 0 < s) (h : s ≤ t) :
    D.fromBase s hs ≫ V.map (homOfLE h) = D.fromBase t (hs.trans_le h) := by
  by_cases ht : t ≤ q
  · have := D.flat t (hs.trans_le h) ht
    apply (cancel_mono (V.map (homOfLE ht))).mp
    rw [Category.assoc, ← V.map_comp, homOfLE_comp, D.fromBase_inv, D.fromBase_inv]
  rw [fromBase.eq_def D t, dite_eq_right ht]
  by_cases hs' : s ≤ q
  · have := D.flat s hs hs'
    apply (cancel_epi (V.map (homOfLE hs'))).mp
    rw [← Category.assoc, D.inv_fromBase, Category.id_comp, ← V.map_comp, homOfLE_comp]
  rw [fromBase.eq_def D s, dite_eq_right hs', ← V.map_comp, homOfLE_comp]

theorem fromBase_zero (hq : q < z) (hc : q ≤ c) {s : ℝ} (hs : 0 < s) (h : c < s) :
    D.fromBase s hs = 0 := by
  rw [fromBase, dite_eq_right (not_le_of_gt (hc.trans_lt h))]
  exact D.vanish _ (.inr (.inr ⟨hq, h⟩))

variable (e : V.obj q ≅ W.obj q) (hd : 0 ≤ δ)

/-- At early scales, go to the reference fiber and transport in the target.
After the constant portion, use zero. -/
def shift (s : ℝ) : V.obj s ⟶ W.obj (s + δ) :=
  if h : 0 < s ∧ s ≤ q then
    V.map (homOfLE h.2) ≫ e.hom ≫ E.fromBase (s + δ) (by linarith [h.1])
  else 0

include D in
theorem shift_natural (hq : q < z) (hc : q ≤ c) (hdc : c ≤ q + δ) {s t : ℝ} (h : s ≤ t) :
    V.map (homOfLE h) ≫ E.shift e hd t =
      E.shift e hd s ≫ W.map (homOfLE (add_le_add_left h δ)) := by
  by_cases hs : 0 < s ∧ s ≤ q
  · rw [shift.eq_def E e hd s, dite_eq_left hs, Category.assoc, Category.assoc, E.fromBase_natural]
    by_cases ht : t ≤ q
    · rw [shift, dite_eq_left ⟨hs.1.trans_le h, ht⟩, ← Category.assoc, ← V.map_comp,
        homOfLE_comp]
    · rw [shift, dite_eq_right (by tauto), E.fromBase_zero hq hc _ (by linarith)]
      simp
  rw [shift.eq_def E e hd s, dite_eq_right hs, zero_comp]
  by_cases hp : 0 < s
  · rw [shift, dite_eq_right (fun ht => hs ⟨hp, h.trans ht.2⟩), comp_zero]
  · rw [D.vanish _ (.inl (le_of_not_gt hp)), zero_comp]

theorem shift_shift (hdc : c ≤ q + δ) (hdb : b < z + δ + δ) (s : ℝ) :
    E.shift e hd s ≫ D.shift e.symm hd (s + δ) =
      V.map (homOfLE (show s ≤ s + δ + δ by linarith)) := by
  by_cases hs : 0 < s
  · by_cases ht : s + δ ≤ q
    · have hs' : s ≤ q := by linarith
      have ht' : 0 < s + δ := by linarith
      rw [shift, dite_eq_left ⟨hs, hs'⟩, shift, dite_eq_left ⟨ht', ht⟩]
      simp only [Category.assoc, Iso.symm_hom]
      rw [← Category.assoc (E.fromBase _ _), E.fromBase_inv, Category.id_comp,
        Iso.hom_inv_id_assoc, ← D.fromBase_natural hs (show s ≤ s + δ + δ by linarith),
        ← Category.assoc, D.inv_fromBase, Category.id_comp]
    have hv : s ≤ 0 ∨ b < s + δ + δ ∨ s < z ∧ c < s + δ + δ := by
      by_cases h : s < z
      · exact .inr (.inr ⟨h, by linarith⟩)
      · exact .inr (.inl (by linarith))
    rw [shift.eq_def D, dite_eq_right (fun h => ht h.2), comp_zero, D.vanish _ hv]
  rw [shift.eq_def E, dite_eq_right (fun h => hs h.1), zero_comp,
    D.vanish _ (.inl (le_of_not_gt hs))]

/-- A direct comparison using only the fiber at `q` and the two vanishing regions. -/
def interleave (hq : q < z) (hc : q ≤ c) (hdc : c ≤ q + δ) (hdb : b < z + δ + δ) :
    Interleaving V W hd where
  φ := E.shift e hd
  ψ := D.shift e.symm hd
  naturality_φ := D.shift_natural E e hd hq hc hdc
  naturality_ψ := E.shift_natural D e.symm hd hq hc hdc
  φ_ψ := D.shift_shift E e hd hdc hdb
  ψ_φ := E.shift_shift D e.symm hd hdc hdb

include D E e hd in
/-- The distance bound, allowing equality in both numerical conditions
and arbitrary decorations at the boundary scales. -/
theorem distance (hq : q < z) (hc : q ≤ c) (hdc : c ≤ q + δ) (hdb : b ≤ z + δ + δ) :
    dI V W ≤ ENNReal.ofReal δ := by
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  have hp : 0 < (ε : ℝ) := hε
  have h : 0 ≤ δ + ε := by linarith
  have he : ENNReal.ofReal (ε : ℝ) = ε := ENNReal.ofReal_eq_coe_nnreal ε.2
  rw [← he, ← ENNReal.ofReal_add hd hp.le,
    ENNReal.ofReal_eq_coe_nnreal h]
  exact interleavingDist_le_of_interleaving (δ := ⟨_, h⟩)
    (D.interleave E e h hq hc (by linarith) (by linarith))

end Profile

/-- An early vanishing range on one side and nonzero transitions on the other
force the lower bound of §5.1.4. This also applies in the opposite category. -/
theorem distance_lower (hz : ∀ t, 0 < t → t < z → IsZero (V.obj t))
    (hl : ∀ ⦃s t⦄, 0 < s → ∀ h : s ≤ t, t < c → W.map (homOfLE h) ≠ 0) :
    ENNReal.ofReal (min (c / 2) z) ≤ dI V W := by
  rw [dI, interleavingDist_def]
  apply le_sInf
  rintro _ ⟨d, ⟨F⟩, rfl⟩
  have hcoe : ENNReal.ofReal (d : ℝ) = d := ENNReal.ofReal_eq_coe_nnreal d.2
  dsimp only
  rw [← hcoe]
  apply ENNReal.ofReal_le_ofReal
  by_contra! hd
  rw [lt_min_iff] at hd
  obtain ⟨s, hs, ht⟩ := exists_between (show 0 < min (c - d - d) (z - d) by
    rw [lt_min_iff]
    constructor <;> linarith)
  rw [lt_min_iff] at ht
  have hd' : 0 ≤ (d : ℝ) := d.2
  have he : F.ψ s = 0 := (hz (s + d) (by linarith) (by linarith)).eq_of_tgt _ _
  apply hl hs (show s ≤ s + d + d by linarith) (by linarith)
  exact (F.ψ_φ s).symm.trans (by rw [he, zero_comp]; rfl)

end TopComb.RipsOperations
