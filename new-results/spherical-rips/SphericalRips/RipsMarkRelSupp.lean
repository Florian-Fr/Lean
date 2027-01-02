import SphericalRips.RipsMarkRelGeom
import SphericalRips.RipsCircBunAttFib

/-!
# Supports of laws and of marked lifts

Manuscript, proof of Theorem `thm:marked`. Membership in the subspaces `B'^C_N ⊆ B'_N` and
`C^{(p)}_N ⊆ C_N` is a property of the support of a law, and the support of a marked lift is the
lifted point set of the support:

* `mem_range_forgetC_iff`: for a hereditary condition `C`, a law lies in `B'^C_N` exactly when its
  support has property `C`;
* `suppF_rot`, `suppF_liftTup`: supports of rotated and of marked-lifted tuples;
* `lawKey_eq_of_mass`: tuples without repeated points have the same law when they have the same
  points and the same masses;
* `liftB_injective`: the marked lift `L_a` is injective on laws;
* `suppF_eq_poly_of_not_noPairCov`: a circle law with `p` labels whose support contains a
  pair-covering set of `p` points is supported on a rotated regular `p`-gon (Lemma `lem:attach` for
  the regular `p`-gon, `attCond_polyM`), and `exists_partner_poly`: in a rotated regular `p`-gon,
  `p ≥ 4`, every vertex has a non-obtuse neighbour.
-/

noncomputable section

open Finset Real
open Set (range Icc)
open scoped RealInnerProductSpace

namespace SphericalRips.MarkRel

open SphericalRips.Law SphericalRips.Attach SphericalRips.CircLaw SphericalRips.MarkLift

/-! ## Supports and the conditions -/

section Supp

variable {m N : ℕ} {α : ℝ} {C : Finset (Eu m) → Prop}

/-- **Laws of `B'^C_N` are the laws whose support has property `C`** (for hereditary `C`). -/
theorem mem_range_forgetC_iff (hα : BandParam m α) (hC : Hereditary C) (z : TLab m N α) :
    BLaw.mk z ∈ range (forgetC : BLaw m N α C → TLaw m N α) ↔ C (suppF z.1.1 z.1.2) := by
  constructor
  · rintro ⟨μ, hμ⟩
    induction μ using BLaw.ind with
    | h w =>
      rw [forgetC_mk, BLaw.mk_eq_mk_iff] at hμ
      rw [← suppF_eq_of_lawKey_eq hμ]
      exact hC _ _ (suppF_subset_image _ _) w.2.2.1
  · intro h
    refine ⟨BLaw.mk ⟨(cleanX z, z.1.2), cleanX_mem hα z h⟩, ?_⟩
    rw [forgetC_mk, BLaw.mk_eq_mk_iff]
    exact lawKey_cleanX z

theorem suppF_rot (g : SOg m) (x : Fin N → Eu m) (p : Fin N → ℝ) :
    suppF (fun i => rot m g (x i)) p = (suppF x p).image (rot m g) := by
  rw [suppF, suppF, Finset.image_image]; rfl

open scoped Classical in
theorem mass_of_injective {x : Fin N → Eu m} (hx : Function.Injective x) (p : Fin N → ℝ)
    (i : Fin N) : mass x p (x i) = p i := by
  unfold mass
  rw [sum_eq_single i]
  · simp
  · intro j _ hj; simp [show x j ≠ x i from fun h => hj (hx h)]
  · simp

/-- **Laws of tuples without repeated points are determined by their points and masses.** -/
theorem lawKey_eq_of_mass {N' : ℕ} {x : Fin N → Eu m} {x' : Fin N' → Eu m} (p : Fin N → ℝ)
    (p' : Fin N' → ℝ) (hx : Function.Injective x) (hx' : Function.Injective x')
    (himg : univ.image x = univ.image x') (hm : ∀ v ∈ univ.image x, mass x p v = mass x' p' v) :
    lawKey (x, p) = lawKey (x', p') := by
  have key : ∀ {n : ℕ} (y : Fin n → Eu m) (q : Fin n → ℝ), Function.Injective y →
      lawKey (y, q) = ((univ.image y).val.map fun v => (v, mass y q v)).filter
        fun b => b.2 ≠ 0 := by
    intro n y q hy
    rw [lawKey, image_val_of_injOn hy.injOn, Multiset.map_map]
    congr 1
    exact Multiset.map_congr rfl fun i _ => by simp [mass_of_injective hy]
  rw [key x p hx, key x' p' hx', ← himg]
  congr 1
  exact Multiset.map_congr rfl fun v hv => by rw [hm v hv]

end Supp

section Lift

variable {N : ℕ} {a : ℝ}

theorem suppF_liftTup (ha : 0 < a) (x : Fin N → Eu 2) (q : Fin N → ℝ) :
    suppF (liftTup a x) (liftW a q) = liftSet a (suppF x q) := by
  have h1 : (1 : ℝ) + a ≠ 0 := by linarith
  ext v
  simp only [mem_suppF, Fin.exists_fin_succ, liftTup_zero, liftW_zero, liftTup_succ, liftW_succ,
    mem_liftSet]
  have hw : a / (1 + a) ≠ 0 := div_ne_zero ha.ne' h1
  constructor
  · rintro (⟨rfl, -⟩ | ⟨i, rfl, hi⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨x i, ⟨i, rfl, fun h => hi (by simp [h])⟩, rfl⟩
  · rintro (rfl | ⟨y, ⟨i, rfl, hi⟩, rfl⟩)
    · exact Or.inl ⟨rfl, hw⟩
    · exact Or.inr ⟨i, rfl, div_ne_zero hi h1⟩

theorem liftKey_injective (ha0 : 0 ≤ a) (ha1 : a < 1) :
    Function.Injective (liftKey a) := by
  have hsq : a ^ 2 < 1 := by nlinarith
  have h1 : (1 : ℝ) + a ≠ 0 := by linarith
  intro κ κ' h
  unfold liftKey at h
  have h' := add_left_cancel h
  refine Multiset.map_injective (fun b b' hb => ?_) h'
  simp only [Prod.mk.injEq] at hb
  exact Prod.ext (ringPt_injective hsq hb.1) ((div_left_inj₀ h1).mp hb.2)

variable {α α' a₀ a₁ : ℝ} {C : Finset (Eu 2) → Prop} {C' : Finset (Eu 3) → Prop}
  (hD : LiftData N α α' a₀ a₁ C C')

/-- **The marked lift is injective on laws.** -/
theorem liftB_injective (t : Icc a₀ a₁) {q q' : BLaw 2 N α C}
    (h : liftB hD (t, q) = liftB hD (t, q')) : q = q' := by
  induction q using BLaw.ind with
  | h z =>
  induction q' using BLaw.ind with
  | h z' =>
    rw [liftB_mk, liftB_mk, BLaw.mk_eq_mk_iff, lawKey_liftLab, lawKey_liftLab] at h
    exact BLaw.mk_eq_mk_iff.mpr (liftKey_injective (hD.param t t.2).nonneg
      (hD.param t t.2).lt_one h)

end Lift

/-! ## Circle laws failing `C^{(p)}` -/

section Circle

variable {p : ℕ}

theorem image_fx_eq {ι : Type} [Fintype ι] [DecidableEq ι] {m N : ℕ} {α : ℝ} {X : ι → Eu m}
    (w : Fib X N α) (hcov : ∀ e, ∃ i, fx w i = X e) : univ.image (fx w) = univ.image X := by
  ext v
  simp only [mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩; exact ⟨idxX X w i, X_idxX w i⟩
  · rintro ⟨e, rfl⟩; exact hcov e

/-- **Circle laws outside `C^{(p)}_p(u_p)` are supported on rotated regular `p`-gons.** -/
theorem suppF_eq_poly_of_not_noPairCov [NeZero p] (hp : Odd p) (hp3 : 3 ≤ p)
    (z : TLab 2 p (-cos (uP p)))
    (h : ¬ NoPairCov p (suppF z.1.1 z.1.2)) :
    ∃ ψ : SOg 2, suppF z.1.1 z.1.2 = (univ.image (polyM p)).image (rot 2 ψ) := by
  have hα := bandParam_circ hp3
  let zc : TLab 2 p (-cos (uP p)) :=
    ⟨(cleanX z, z.1.2), cleanX_mem (C := fun _ => True) hα z trivial⟩
  have himg : univ.image zc.1.1 = suppF z.1.1 z.1.2 := image_cleanX z
  obtain ⟨g, w, hgw, hcov⟩ := exists_bad_rep hα (attCond_polyM hp hp3) zc (by rw [himg]; exact h)
  refine ⟨g, ?_⟩
  rw [← himg, ← image_fx_eq w hcov, Finset.image_image]
  have : zc.1.1 = fun i => rot 2 g (fx w i) := by rw [← hgw]; rfl
  rw [this]; rfl

/-- In a rotated regular `p`-gon (`p ≥ 4`) every vertex has a non-obtuse neighbour. -/
theorem exists_partner_poly [NeZero p] (hp4 : 4 ≤ p) (ψ : SOg 2) :
    ∀ y ∈ (univ.image (polyM p)).image (rot 2 ψ), ∃ y' ∈ (univ.image (polyM p)).image (rot 2 ψ),
      y' ≠ y ∧ 0 ≤ ⟪y, y'⟫ := by
  intro y hy
  obtain ⟨v, hv, rfl⟩ := mem_image.mp hy
  obtain ⟨b, -, rfl⟩ := mem_image.mp hv
  refine ⟨rot 2 ψ (polyM p (b + 1)), mem_image_of_mem _ (mem_image_of_mem _ (mem_univ _)),
    fun e => ?_, ?_⟩
  · have h1 := polyM_injective ((rot 2 ψ).injective e)
    have h2 : (1 : ZMod p) = 0 := by simpa using h1
    have : (1 : ZMod p).val = 1 := ZMod.val_one'' (by omega)
    rw [h2, ZMod.val_zero] at this
    exact absurd this (by norm_num)
  · rw [inner_rot, real_inner_comm, inner_polyM_add_one]
    apply cos_nonneg_of_mem_Icc
    have hp : (4 : ℝ) ≤ p := by exact_mod_cast hp4
    constructor
    · have : 0 < 2 * π / p := by positivity
      linarith [pi_pos]
    · rw [div_le_iff₀ (by positivity)]
      nlinarith [pi_pos]

end Circle

end SphericalRips.MarkRel
