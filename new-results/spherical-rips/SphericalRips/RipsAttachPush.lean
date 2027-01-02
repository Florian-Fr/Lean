import SphericalRips.RipsAttachRetract
import SphericalRips.RipsLawDesc
import Mathlib.Topology.Category.TopCat.Limits.Pullbacks
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# Lemma `lem:attach` in the non-merging law spaces

Manuscript, Lemma `lem:attach`, for one rigid configuration `X`, in the non-merging balanced law
spaces `B'_N(t)` (closed pair bound `-α`). The hypotheses are bundled in `AttCond C X α`:

* `X` is rigid at `-α` (every unit vector compatible with `X` is a point of `X`);
* a labeled tuple of the band with full positive span fails `C` exactly when its points contain
  a rotated copy of `X` (for `X` with a symmetry of determinant `-1`, every congruent copy is a
  rotated copy, `exists_rot_copy`).

together with `AttData m α X`, admissibility (`CAdm`) and heredity of `C`. Then

`B'_N(t) = B'^C_N(t) ∪_{S_N} D_N`

is a pushout in `TopCat` (`isPushout_attach`), where `D_N = SO(m) ×_{G⁺_X} F_N` is the split-weight
disk bundle (laws supported in a copy of `X`, with the copy), `S_N ⊆ D_N` its boundary (the laws
missing a point of their copy), `lawD : D_N → B'_N` the law map, `lawC : S_N → B'^C_N` the law map
on the boundary (boundary laws have property `C`, `mem_SN_iff`), and `forgetC : B'^C_N → B'_N` the
inclusion (a closed embedding, `isClosedEmbedding_forgetC`). The proof checks the universal
property directly: a compatible pair of maps on `D_N` and `B'^C_N` descends to `B'_N` through the
labeled space `E_N`, which splits into the clopen pieces of tuples with and without property `C`;
on the second piece the map goes through `D_N` by the compact covering `(g, w) ↦ g w`
(`badCover`), using rigidity.
-/

noncomputable section

open CategoryTheory Finset Topology
open scoped RealInnerProductSpace

namespace SphericalRips.Attach

open SphericalRips.AttHom SphericalRips.Law

variable {m N : ℕ} {α : ℝ} {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Eu m}
  {C : Finset (Eu m) → Prop}

/-! ## Forgetting the condition -/

section Forget

/-- `E^C_N ⊆ E_N`. -/
def forgetLab : C(BalLab m N α C, TLab m N α) :=
  ⟨fun z => ⟨z.1, z.2.1, trivial, z.2.2.2⟩, continuous_subtype_val.subtype_mk _⟩

/-- **The inclusion `B'^C_N ⊆ B'_N`.** -/
def forgetC : C(BLaw m N α C, TLaw m N α) :=
  BLaw.lift ((⟨BLaw.mk, BLaw.continuous_mk⟩ : C(TLab m N α, TLaw m N α)).comp forgetLab)
    fun _ _ h => BLaw.mk_eq_mk_iff.mpr h

theorem forgetC_mk (z : BalLab m N α C) : forgetC (BLaw.mk z) = BLaw.mk (forgetLab z) := rfl

theorem forgetC_injective : Function.Injective (forgetC : BLaw m N α C → TLaw m N α) := by
  intro a b h
  induction a using BLaw.ind with
  | h z =>
  induction b using BLaw.ind with
  | h z' =>
    have h1 : BLaw.mk (forgetLab z) = BLaw.mk (forgetLab z') := h
    have h2 := BLaw.mk_eq_mk_iff.mp h1
    exact BLaw.mk_eq_mk_iff.mpr h2

theorem isClosedEmbedding_forgetC (hα : BandParam m α) (hC : CClosed m N α C) :
    IsClosedEmbedding (forgetC : BLaw m N α C → TLaw m N α) := by
  have := compactSpace_bLaw hα hC
  exact forgetC.continuous.isClosedEmbedding forgetC_injective

end Forget

/-! ## Supports -/

section Supp

/-- The support of a weighted tuple: the points of its labels of nonzero weight. -/
def suppF (x : Fin N → Eu m) (p : Fin N → ℝ) : Finset (Eu m) :=
  (univ.filter fun i => p i ≠ 0).image x

theorem mem_suppF {x : Fin N → Eu m} {p : Fin N → ℝ} {v : Eu m} :
    v ∈ suppF x p ↔ ∃ i, x i = v ∧ p i ≠ 0 := by
  simp [suppF, and_comm]

theorem suppF_eq_of_lawKey_eq {x x' : Fin N → Eu m} {p p' : Fin N → ℝ}
    (h : lawKey (x, p) = lawKey (x', p')) : suppF x p = suppF x' p' := by
  ext v
  have : ∀ (y : Fin N → Eu m) (q : Fin N → ℝ), v ∈ suppF y q ↔ ∃ a ∈ lawKey (y, q), a.1 = v := by
    intro y q
    rw [mem_suppF]
    constructor
    · rintro ⟨i, rfl, hi⟩; exact ⟨_, mem_lawKey.mpr ⟨i, rfl, hi⟩, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨i, rfl, hi⟩ := mem_lawKey.mp ha
      exact ⟨i, rfl, hi⟩
  rw [this, this, h]

theorem exists_pos_of_isBal {x : Fin N → Eu m} {p : Fin N → ℝ} (hp : IsBal x univ p) :
    ∃ i, p i ≠ 0 := by
  by_contra h
  push Not at h
  have := hp.2.2.1
  simp [h] at this

/-- The clean tuple: labels of weight zero moved to a point of the support. -/
def cleanX (z : TLab m N α) : Fin N → Eu m :=
  fun i => if z.1.2 i ≠ 0 then z.1.1 i else z.1.1 (exists_pos_of_isBal z.2.2.2).choose

theorem image_cleanX (z : TLab m N α) : univ.image (cleanX z) = suppF z.1.1 z.1.2 := by
  ext v
  simp only [mem_image, mem_univ, true_and, mem_suppF, cleanX]
  constructor
  · rintro ⟨i, rfl⟩
    split_ifs with h
    · exact ⟨i, rfl, h⟩
    · exact ⟨_, rfl, (exists_pos_of_isBal z.2.2.2).choose_spec⟩
  · rintro ⟨i, rfl, hi⟩
    exact ⟨i, by simp [hi]⟩

theorem cleanX_mem (hα : BandParam m α) (z : TLab m N α) (hC : C (suppF z.1.1 z.1.2)) :
    (cleanX z, z.1.2) ∈ balLab m N α C := by
  obtain ⟨⟨hu, hb⟩, -, hp⟩ := z.2
  set i₀ := (exists_pos_of_isBal z.2.2.2).choose
  have hpair : ∀ a b, -α ≤ ⟪z.1.1 a, z.1.1 b⟫ := by
    intro a b
    by_cases hab : a = b
    · subst hab; rw [real_inner_self_eq_norm_sq, hu a]; linarith [hα.1]
    · exact hb a b hab
  have hsel : ∀ i, ∃ a, cleanX z i = z.1.1 a := fun i => by
    unfold cleanX; split_ifs
    · exact ⟨i, rfl⟩
    · exact ⟨i₀, rfl⟩
  refine ⟨⟨fun i => ?_, fun i j _ => ?_⟩, by rw [image_cleanX]; exact hC, ⟨hp.1, hp.2.1,
    hp.2.2.1, ?_⟩⟩
  · obtain ⟨a, ha⟩ := hsel i; change ‖cleanX z i‖ = 1; rw [ha]; exact hu a
  · obtain ⟨a, ha⟩ := hsel i; obtain ⟨b, hb'⟩ := hsel j
    change -α ≤ ⟪cleanX z i, cleanX z j⟫; rw [ha, hb']; exact hpair a b
  · change ∑ i ∈ univ, z.1.2 i • cleanX z i = 0
    rw [← hp.2.2.2]
    refine sum_congr rfl fun i _ => ?_
    unfold cleanX
    split_ifs with h
    · rfl
    · push Not at h; simp [h]

theorem lawKey_cleanX (z : TLab m N α) : lawKey (cleanX z, z.1.2) = lawKey z.1 := by
  refine lawKey_eq_of_lawFun_eq fun f => sum_congr rfl fun i _ => ?_
  change z.1.2 i * f (cleanX z i, z.1.2 i) = _
  unfold cleanX
  split_ifs with h
  · rfl
  · push Not at h; simp [h]

end Supp

/-! ## The hypotheses of the attaching lemma -/

/-- **The hypotheses of Lemma `lem:attach`** for one configuration `X` and a condition `C` at the
closed pair bound `-α`: `X` is rigid, and a labeled tuple of the band with full positive span
fails `C` exactly when its points contain a rotated copy of `X`. -/
structure AttCond (C : Finset (Eu m) → Prop) (X : ι → Eu m) (α : ℝ) : Prop where
  rigid : Rigid X α
  fail : ∀ {N : ℕ} (x : Fin N → Eu m), x ∈ bandTup m (Fin N) α → FullPosSpan x →
    (¬ C (univ.image x) ↔ ∃ g : SOg m, ∀ e, rot m g (X e) ∈ Set.range x)

section Cond

variable (hα : BandParam m α) (D : AttData m α X) (hc : AttCond C X α)
include hα

theorem fullPosSpan_of_mem {x : Fin N → Eu m} (hx : x ∈ bandTup m (Fin N) α) {p : Fin N → ℝ}
    (hp : IsBal x univ p) : FullPosSpan x :=
  (fullPosSpan_iff_exists_isBal (hα.noSmall hx univ)).mpr ⟨p, hp⟩

omit [DecidableEq ι] in
include hc D in
/-- **Condition on the support of a law in `F_N`**: the support of `g w` has property `C`
exactly when some point of `X` carries no weight. -/
theorem suppF_cond_iff (g : SOg m) (w : Fib X N α) :
    C (suppF (fun i => rot m g (fx w i)) (fp w)) ↔ ∃ e, wt w e = 0 := by
  classical
  set z := rotLab g w.1
  have himg := image_cleanX z
  have hclean : cleanX z ∈ bandTup m (Fin N) α := by
    have := cleanX_mem (C := fun _ => True) hα z trivial
    exact this.1
  have hpos := fullPosSpan_of_mem hα hclean (p := z.1.2) (by
    have := cleanX_mem (C := fun _ => True) hα z trivial
    exact this.2.2)
  have hf := hc.fail (cleanX z) hclean hpos
  change C (suppF z.1.1 z.1.2) ↔ _
  rw [← himg]
  have hwt : ∀ e, wt w e ≠ 0 ↔ rot m g (X e) ∈ suppF z.1.1 z.1.2 := by
    intro e
    rw [mem_suppF]
    constructor
    · intro he
      by_contra hne
      push Not at hne
      refine he ?_
      rw [wt, mass]
      refine sum_eq_zero fun i _ => ?_
      split_ifs with h
      · have := hne i (by change rot m g (fx w i) = _; rw [h])
        exact this
      · rfl
    · rintro ⟨i, hi, hpi⟩
      have hxi : fx w i = X e := (rot m g).injective hi
      intro h0
      have hle : fp w i ≤ wt w e := by
        rw [wt, mass]
        have := single_le_sum (f := fun j => if fx w j = X e then fp w j else 0)
          (fun j _ => by split_ifs <;> simp [fp_nonneg w j]) (mem_univ i)
        simpa [hxi] using this
      exact hpi (le_antisymm (h0 ▸ hle) (fp_nonneg w i))
  constructor
  · intro hC
    by_contra hall
    push Not at hall
    refine (hf.mpr ⟨g, fun e => ?_⟩) hC
    have := (hwt e).mp (hall e)
    rw [← himg] at this
    obtain ⟨i, -, hi⟩ := mem_image.mp this
    exact ⟨i, hi⟩
  · rintro ⟨e, he⟩
    by_contra hC
    obtain ⟨g', hg'⟩ := hf.mp hC
    have hmem : ∀ e', ∃ e'', wt w e'' ≠ 0 ∧ rot m g' (X e') = rot m g (X e'') := by
      intro e'
      obtain ⟨i, hi⟩ := hg' e'
      have hs : cleanX z i ∈ suppF z.1.1 z.1.2 := by
        rw [← himg]; exact mem_image_of_mem _ (mem_univ i)
      obtain ⟨j, hj, hpj⟩ := mem_suppF.mp hs
      obtain ⟨e'', he''⟩ := w.2 j
      refine ⟨e'', (hwt e'').mpr (mem_suppF.mpr ⟨j, ?_, hpj⟩), ?_⟩
      · exact congrArg (fun v => rot m g v) he''.symm
      · rw [← hi, ← hj]; exact (congrArg (fun v => rot m g v) he'').symm
    choose φ hφ using hmem
    have hinj : Function.Injective φ := by
      intro a b hab
      have := (hφ a).2.trans ((congrArg (fun e => rot m g (X e)) hab).trans (hφ b).2.symm)
      exact D.inj ((rot m g').injective this)
    have hsurj := Finite.injective_iff_surjective.mp hinj
    obtain ⟨a, ha⟩ := hsurj e
    exact (hφ a).1 (ha ▸ he)

omit [Fintype ι] [DecidableEq ι] in
include hc in
/-- **Bad tuples cover a copy of `X`**: a labeled tuple failing `C` is a rotated tuple of `F_N`
whose points cover `X`. -/
theorem exists_bad_rep (z : TLab m N α) (hz : ¬ C (univ.image z.1.1)) :
    ∃ g : SOg m, ∃ w : Fib X N α, rotLab g w.1 = z ∧ ∀ e, ∃ i, fx w i = X e := by
  obtain ⟨⟨hu, hb⟩, -, hp⟩ := z.2
  obtain ⟨g, hg⟩ := (hc.fail z.1.1 z.2.1 (fullPosSpan_of_mem hα z.2.1 hp)).mp hz
  have hin : ∀ i, rot m g⁻¹ (z.1.1 i) ∈ Set.range X := by
    intro i
    have hcomp : ∀ e, -α ≤ ⟪rot m g⁻¹ (z.1.1 i), X e⟫ := by
      intro e
      obtain ⟨j, hj⟩ := hg e
      rw [← rot_inv_apply g (X e), inner_rot, ← hj]
      by_cases hij : i = j
      · subst hij; rw [real_inner_self_eq_norm_sq, hu i]; linarith [hα.1]
      · exact hb i j hij
    obtain ⟨e, he⟩ := hc.rigid (rot m g⁻¹ (z.1.1 i)) (by rw [norm_rot]; exact hu i) hcomp
    exact ⟨e, he.symm⟩
  refine ⟨g, ⟨rotLab g⁻¹ z, hin⟩, ?_, fun e => ?_⟩
  · apply Subtype.ext
    refine Prod.ext (funext fun i => ?_) rfl
    change rot m g (rot m g⁻¹ (z.1.1 i)) = z.1.1 i
    exact rot_apply_inv g _
  · obtain ⟨i, hi⟩ := hg e
    exact ⟨i, by change rot m g⁻¹ (z.1.1 i) = X e; rw [hi, rot_inv_apply]⟩

end Cond

end SphericalRips.Attach
