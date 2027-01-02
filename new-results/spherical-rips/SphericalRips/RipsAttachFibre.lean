import SphericalRips.RipsAttachDisk
import SphericalRips.RipsLawQuot

/-!
# The split-weight fibre over a configuration

Manuscript, Lemma `lem:attach`, in the non-merging law spaces `B'_N`. A law of `B'_N(t)` supported
on a copy `g X` of a rigid configuration may carry the weight of one point of the copy on several
labels (equal points are never merged), so the piece of `B'_N(t)` attached along the copies of
`X` is a *split-weight* version of `SO(m) ×_{G⁺_X} P(X)`. This file sets up its fibre.

* `mass x p v`: the total weight of a weighted tuple at a point; it only depends on the key
  (`mass_eq_of_lawKey_eq`) and is rotation invariant (`mass_rot`); `lawKey_rot` describes the
  key of a rotated tuple.
* `rotLab g`: the rotation of a labeled balanced tuple (`continuous_rotLab`).
* `Fib X N α` (`F_N`): labeled balanced `N`-tuples all of whose points lie in `X` (zero weights
  included), a closed subspace of `E_N` (`isClosed_fibSet`).
* `wt z : ι → ℝ`: the merged weights of `z ∈ F_N` at the points of `X`, a point of `P(X)`
  (`wt_isBal`), continuous (`continuous_wt`, via bump functions at the isolated points of `X`);
  `lmass z j`: the merged weight at the point of the label `j` (`continuous_lmass`).
* `pGauge_eq_one_iff`: the relative boundary of `P(X)` is the set of balanced vectors with a
  vanishing coordinate.
-/

noncomputable section

open Finset Topology
open scoped RealInnerProductSpace

namespace SphericalRips.Attach

open SphericalRips.AttHom SphericalRips.Law

/-! ## Masses of weighted tuples -/

section Mass

variable {m N : ℕ}

open scoped Classical in
/-- The total weight of a weighted tuple at a point. -/
def mass (x : Fin N → Eu m) (p : Fin N → ℝ) (v : Eu m) : ℝ := ∑ i, if x i = v then p i else 0

open scoped Classical in
theorem mass_eq_of_lawKey_eq {x x' : Fin N → Eu m} {p p' : Fin N → ℝ}
    (h : lawKey (x, p) = lawKey (x', p')) (v : Eu m) : mass x p v = mass x' p' v := by
  have h1 := sum_eq_lawKey (x, p) fun a => if a.1 = v then 1 else 0
  have h2 := sum_eq_lawKey (x', p') fun a => if a.1 = v then 1 else 0
  simp only [mul_ite, mul_one, mul_zero] at h1 h2
  rw [mass, mass, h1, h2, h]

/-- The key of a rotated tuple. -/
theorem lawKey_rot (g : SOg m) (x : Fin N → Eu m) (p : Fin N → ℝ) :
    lawKey (fun i => rot m g (x i), p) = (lawKey (x, p)).map fun a => (rot m g a.1, a.2) := by
  unfold lawKey
  have h1 : (Finset.univ.val.map fun i => (rot m g (x i), p i)) =
      (Finset.univ.val.map fun i => (x i, p i)).map fun a => (rot m g a.1, a.2) := by
    rw [Multiset.map_map]; rfl
  change Multiset.filter _ (Finset.univ.val.map fun i => (rot m g (x i), p i)) = _
  rw [h1, Multiset.filter_map]
  rfl

theorem lawKey_rot_eq_iff (g : SOg m) {x x' : Fin N → Eu m} {p p' : Fin N → ℝ} :
    lawKey (fun i => rot m g (x i), p) = lawKey (fun i => rot m g (x' i), p') ↔
      lawKey (x, p) = lawKey (x', p') := by
  rw [lawKey_rot, lawKey_rot]
  refine ⟨fun h => Multiset.map_injective ?_ h, fun h => by rw [h]⟩
  intro a b hab
  simp only [Prod.mk.injEq] at hab
  exact Prod.ext ((rot m g).injective hab.1) hab.2

open scoped Classical in
theorem mass_rot (g : SOg m) (x : Fin N → Eu m) (p : Fin N → ℝ) (v : Eu m) :
    mass (fun i => rot m g (x i)) p (rot m g v) = mass x p v := by
  unfold mass
  refine sum_congr rfl fun i _ => ?_
  simp only [(rot m g).injective.eq_iff]

theorem mass_nonneg {x : Fin N → Eu m} {p : Fin N → ℝ} (hp : ∀ i, 0 ≤ p i) (v : Eu m) :
    0 ≤ mass x p v := by
  classical
  exact sum_nonneg fun i _ => by split_ifs <;> simp [hp i]

end Mass

/-! ## Rotating labeled tuples -/

section Rot

variable {m N : ℕ} {α : ℝ}

/-- `E_N` for the condition satisfied by every set. -/
abbrev TLab (m N : ℕ) (α : ℝ) := BalLab m N α fun _ => True

/-- `B'_N` for the condition satisfied by every set. -/
abbrev TLaw (m N : ℕ) (α : ℝ) := BLaw m N α fun _ => True

theorem rot_mem_balLab (g : SOg m) (z : TLab m N α) :
    ((fun i => rot m g (z.1.1 i)), z.1.2) ∈ balLab m N α fun _ => True := by
  obtain ⟨⟨hu, hb⟩, -, hp⟩ := z.2
  refine ⟨⟨fun i => by rw [norm_rot]; exact hu i, fun i j hij => ?_⟩, trivial,
    ⟨hp.1, hp.2.1, hp.2.2.1, ?_⟩⟩
  · simp only [inner_rot]; exact hb i j hij
  · have h2 : ∑ i ∈ univ, z.1.2 i • z.1.1 i = 0 := hp.2.2.2
    change ∑ i ∈ univ, z.1.2 i • rot m g (z.1.1 i) = 0
    have h3 : ∑ i ∈ univ, z.1.2 i • rot m g (z.1.1 i) =
        rot m g (∑ i ∈ univ, z.1.2 i • z.1.1 i) := by
      rw [map_sum]; simp only [map_smul]
    rw [h3, h2, map_zero]

/-- The rotation of a labeled balanced tuple. -/
def rotLab (g : SOg m) (z : TLab m N α) : TLab m N α := ⟨_, rot_mem_balLab g z⟩

theorem continuous_rotLab : Continuous fun q : SOg m × TLab m N α => rotLab q.1 q.2 := by
  refine Continuous.subtype_mk ?_ _
  have h1 : Continuous fun q : SOg m × TLab m N α => (q.1, q.2.1.1) :=
    continuous_fst.prodMk (continuous_fst.comp (continuous_subtype_val.comp continuous_snd))
  have h2 : Continuous fun q : SOg m × TLab m N α => fun i => rot m q.1 (q.2.1.1 i) :=
    (continuous_rot_apply_pi (m := m) (ι := Fin N)).comp
      (f := fun q : SOg m × TLab m N α => (q.1, q.2.1.1)) h1
  exact h2.prodMk (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))

end Rot

/-! ## The split fibre `F_N` -/

section Fib

variable {m N : ℕ} {α : ℝ} {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Eu m}

/-- The labeled balanced `N`-tuples with all points in `X`. -/
def fibSet (X : ι → Eu m) (N : ℕ) (α : ℝ) : Set (TLab m N α) :=
  {z | ∀ i, z.1.1 i ∈ Set.range X}

/-- **The split fibre `F_N`.** -/
abbrev Fib (X : ι → Eu m) (N : ℕ) (α : ℝ) := ↥(fibSet X N α)

/-- The points of `z ∈ F_N`. -/
abbrev fx (z : Fib X N α) : Fin N → Eu m := z.1.1.1

/-- The weights of `z ∈ F_N`. -/
abbrev fp (z : Fib X N α) : Fin N → ℝ := z.1.1.2

omit [Fintype ι] [DecidableEq ι] in
theorem fp_nonneg (z : Fib X N α) (i : Fin N) : 0 ≤ fp z i := z.1.2.2.2.1 i

omit [Fintype ι] [DecidableEq ι] in
theorem fp_isBal (z : Fib X N α) : IsBal (fx z) univ (fp z) := z.1.2.2.2

omit [DecidableEq ι] in
theorem isClosed_fibSet : IsClosed (fibSet X N α) := by
  have : fibSet X N α = ⋂ i, {z : TLab m N α | z.1.1 i ∈ Set.range X} := by
    ext z; simp [fibSet]
  rw [this]
  refine isClosed_iInter fun i => ?_
  exact (Set.finite_range X).isClosed.preimage
    ((continuous_apply i).comp (continuous_fst.comp continuous_subtype_val))

omit [Fintype ι] [DecidableEq ι] in
theorem continuous_fx : Continuous (fx : Fib X N α → Fin N → Eu m) :=
  continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)

omit [Fintype ι] [DecidableEq ι] in
theorem continuous_fp : Continuous (fp : Fib X N α → Fin N → ℝ) :=
  continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)

/-! ### Separation and bump functions -/

omit [DecidableEq ι] in
theorem exists_sep (hX : Function.Injective X) :
    ∃ δ > 0, ∀ e e', e ≠ e' → δ ≤ dist (X e) (X e') := by
  classical
  by_cases hne : (univ.offDiag : Finset (ι × ι)).Nonempty
  · obtain ⟨q, hq, hmin⟩ := exists_min_image univ.offDiag (fun q => dist (X q.1) (X q.2)) hne
    refine ⟨dist (X q.1) (X q.2), dist_pos.mpr (hX.ne (mem_offDiag.mp hq).2.2),
      fun e e' hee => ?_⟩
    exact hmin (e, e') (mem_offDiag.mpr ⟨mem_univ _, mem_univ _, hee⟩)
  · refine ⟨1, one_pos, fun e e' hee => ?_⟩
    exact absurd (show (univ.offDiag : Finset (ι × ι)).Nonempty from
      ⟨(e, e'), mem_offDiag.mpr ⟨mem_univ _, mem_univ _, hee⟩⟩) hne

/-- A separation constant for the points of `X`. -/
def sepX (hX : Function.Injective X) : ℝ := (exists_sep hX).choose

omit [DecidableEq ι] in
theorem sepX_pos (hX : Function.Injective X) : 0 < sepX hX := (exists_sep hX).choose_spec.1

omit [DecidableEq ι] in
theorem sepX_le (hX : Function.Injective X) {e e' : ι} (h : e ≠ e') :
    sepX hX ≤ dist (X e) (X e') := (exists_sep hX).choose_spec.2 e e' h

/-- A bump function at `c`, vanishing at the other points of `X`. -/
def bump (hX : Function.Injective X) (c v : Eu m) : ℝ := max 0 (1 - dist v c / sepX hX)

omit [DecidableEq ι] in
theorem continuous_bump (hX : Function.Injective X) :
    Continuous fun q : Eu m × Eu m => bump hX q.1 q.2 := by
  unfold bump
  have := sepX_pos hX
  fun_prop

omit [DecidableEq ι] in
theorem bump_range (hX : Function.Injective X) (e e' : ι) :
    bump hX (X e) (X e') = if X e' = X e then 1 else 0 := by
  unfold bump
  split_ifs with h
  · rw [h, dist_self, zero_div, sub_zero]; exact max_eq_right zero_le_one
  · have hne : e' ≠ e := fun h' => h (h' ▸ rfl)
    have h1 := sepX_le hX hne
    have h2 : 1 - dist (X e') (X e) / sepX hX ≤ 0 := by
      rw [sub_nonpos, le_div_iff₀ (sepX_pos hX), one_mul]; exact h1
    exact max_eq_left h2

omit [DecidableEq ι] in
theorem bump_mem (hX : Function.Injective X) {c v : Eu m} (hc : c ∈ Set.range X)
    (hv : v ∈ Set.range X) : bump hX c v = if v = c then 1 else 0 := by
  obtain ⟨e, rfl⟩ := hc
  obtain ⟨e', rfl⟩ := hv
  exact bump_range hX e e'

omit [DecidableEq ι] in
theorem mass_eq_bump (hX : Function.Injective X) (z : Fib X N α) {c : Eu m}
    (hc : c ∈ Set.range X) : mass (fx z) (fp z) c = ∑ i, fp z i * bump hX c (fx z i) := by
  classical
  unfold mass
  refine sum_congr rfl fun i _ => ?_
  rw [bump_mem hX hc (z.2 i)]
  split_ifs <;> simp

/-! ### Merged weights -/

/-- **The merged weights** of `z ∈ F_N` at the points of `X`. -/
def wt (z : Fib X N α) (e : ι) : ℝ := mass (fx z) (fp z) (X e)

omit [DecidableEq ι] in
theorem continuous_wt (hX : Function.Injective X) : Continuous (wt : Fib X N α → ι → ℝ) := by
  refine continuous_pi fun e => ?_
  have : (fun z : Fib X N α => wt z e) = fun z => ∑ i, fp z i * bump hX (X e) (fx z i) :=
    funext fun z => mass_eq_bump hX z ⟨e, rfl⟩
  rw [this]
  refine continuous_finsetSum _ fun i _ => ?_
  have hb : Continuous fun z : Fib X N α => bump hX (X e) (fx z i) :=
    (continuous_bump hX).comp (f := fun z : Fib X N α => (X e, fx z i))
      (continuous_const.prodMk ((continuous_apply i).comp continuous_fx))
  exact ((continuous_apply i).comp continuous_fp).mul hb

/-- The index of the point of a label. -/
def idxX (X : ι → Eu m) (z : Fib X N α) (i : Fin N) : ι := (z.2 i).choose

omit [Fintype ι] [DecidableEq ι] in
theorem X_idxX (z : Fib X N α) (i : Fin N) : X (idxX X z i) = fx z i := (z.2 i).choose_spec

omit [DecidableEq ι] in
/-- Sums over labels regrouped by the points of `X`. -/
theorem sum_regroup (hX : Function.Injective X) {M : Type*} [AddCommMonoid M] [Module ℝ M]
    (z : Fib X N α) (f : Eu m → M) :
    ∑ i, fp z i • f (fx z i) = ∑ e, wt z e • f (X e) := by
  classical
  simp only [wt, mass, sum_smul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← X_idxX z i, sum_eq_single (idxX X z i)]
  · simp
  · intro e _ he
    have hne : ¬ X (idxX X z i) = X e := fun h => he (hX h.symm)
    simp [hne]
  · simp

omit [DecidableEq ι] in
theorem wt_isBal (hX : Function.Injective X) (z : Fib X N α) : IsBal X univ (wt z) := by
  have hb := fp_isBal z
  refine ⟨fun e => mass_nonneg (fp_nonneg z) _, fun e he => absurd (mem_univ e) he, ?_, ?_⟩
  · have := sum_regroup hX z (fun _ => (1 : ℝ))
    simp only [smul_eq_mul, mul_one] at this
    rw [← this]; exact hb.2.2.1
  · have := sum_regroup hX z id
    simp only [id] at this
    rw [← this]; exact hb.2.2.2

/-- The merged weight at the point of a label. -/
def lmass (z : Fib X N α) (j : Fin N) : ℝ := mass (fx z) (fp z) (fx z j)

omit [DecidableEq ι] in
theorem continuous_lmass (hX : Function.Injective X) (j : Fin N) :
    Continuous fun z : Fib X N α => lmass z j := by
  have : (fun z : Fib X N α => lmass z j) = fun z => ∑ i, fp z i * bump hX (fx z j) (fx z i) :=
    funext fun z => mass_eq_bump hX z (z.2 j)
  rw [this]
  refine continuous_finsetSum _ fun i _ => ?_
  have hb : Continuous fun z : Fib X N α => bump hX (fx z j) (fx z i) :=
    (continuous_bump hX).comp (f := fun z : Fib X N α => (fx z j, fx z i))
      (((continuous_apply j).comp continuous_fx).prodMk ((continuous_apply i).comp continuous_fx))
  exact ((continuous_apply i).comp continuous_fp).mul hb

omit [Fintype ι] [DecidableEq ι] in
theorem lmass_eq_wt (z : Fib X N α) (j : Fin N) : lmass z j = wt z (idxX X z j) := by
  rw [lmass, wt, X_idxX z j]

end Fib

/-! ## The boundary of `P(X)` -/

section Boundary

variable {m : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Eu m}

/-- **The relative boundary of `P(X)`**: for `v` with `ctr + v ∈ P(X)`, the gauge of `v` is one
exactly when some coordinate of `ctr + v` vanishes. -/
theorem pGauge_eq_one_iff (hX : Function.Injective X) (hP : HasIntPt X) (v : plane X)
    (hv : IsBal X univ (ctr hX + (v : ι → ℝ))) :
    pGauge hX v = 1 ↔ ∃ e, ctr hX e + (v : ι → ℝ) e = 0 := by
  have hμ := isDiskGauge_pGauge hX hP
  have hle : pGauge hX v ≤ 1 := (mem_diskSet_pGauge_iff hX hP v).mpr hv
  constructor
  · intro h1
    by_contra hne
    push Not at hne
    have hpos : ∀ e, 0 < ctr hX e + (v : ι → ℝ) e :=
      fun e => lt_of_le_of_ne (hv.1 e) (hne e).symm
    have hne' : (univ : Finset ι).Nonempty := by
      by_contra h
      rw [not_nonempty_iff_eq_empty] at h
      have := hv.2.2.1; rw [h, sum_empty] at this; exact zero_ne_one this
    set δ := univ.inf' hne' fun e => ctr hX e + (v : ι → ℝ) e
    have hδ : 0 < δ := (lt_inf'_iff hne').mpr fun e _ => hpos e
    set κ : ℝ := δ / (1 + ‖(v : ι → ℝ)‖)
    have hκ : 0 < κ := div_pos hδ (by positivity)
    have hmem : (1 + κ) • v ∈ diskSet (pGauge hX) := by
      rw [mem_diskSet_pGauge_iff hX hP]
      obtain ⟨-, h1, h2⟩ := v.2
      have hb := ctr_isBal hX hP
      refine ⟨fun e => ?_, fun e he => absurd (mem_univ e) he, ?_, ?_⟩
      · change 0 ≤ ctr hX e + (1 + κ) * (v : ι → ℝ) e
        have hve : |(v : ι → ℝ) e| ≤ ‖(v : ι → ℝ)‖ := by
          have := norm_le_pi_norm (v : ι → ℝ) e
          rwa [Real.norm_eq_abs] at this
        have hde : δ ≤ ctr hX e + (v : ι → ℝ) e := inf'_le _ (mem_univ e)
        have hfrac : κ * |(v : ι → ℝ) e| ≤ δ := by
          have h3 : κ * (1 + ‖(v : ι → ℝ)‖) = δ := div_mul_cancel₀ _ (by positivity)
          nlinarith [abs_nonneg ((v : ι → ℝ) e), norm_nonneg (v : ι → ℝ)]
        nlinarith [neg_abs_le ((v : ι → ℝ) e)]
      · change ∑ x ∈ univ, (ctr hX x + (1 + κ) * (v : ι → ℝ) x) = 1
        rw [sum_add_distrib, ← mul_sum, h1, mul_zero, add_zero]
        exact hb.2.2.1
      · change ∑ x ∈ univ, (ctr hX x + (1 + κ) * (v : ι → ℝ) x) • X x = 0
        have e1 : ∀ x, (ctr hX x + (1 + κ) * (v : ι → ℝ) x) • X x =
            ctr hX x • X x + (1 + κ) • ((v : ι → ℝ) x • X x) := fun x => by
          rw [add_smul, mul_smul]
        rw [sum_congr rfl fun x _ => e1 x, sum_add_distrib, ← smul_sum]
        change ∑ x ∈ univ, ctr hX x • X x + (1 + κ) • ∑ x ∈ univ, (v : ι → ℝ) x • X x = 0
        rw [h2, smul_zero, add_zero]
        exact hb.2.2.2
    have h4 : pGauge hX ((1 + κ) • v) ≤ 1 := hmem
    rw [hμ.smul (by linarith), h1, mul_one] at h4
    linarith
  · rintro ⟨e, he⟩
    refine le_antisymm hle ?_
    by_contra hlt
    push Not at hlt
    have hg0 : 0 < pGauge hX v := by
      refine hμ.pos fun h0 => ?_
      rw [h0] at he
      simp only [ZeroMemClass.coe_zero, Pi.zero_apply, add_zero] at he
      exact (ctr_pos hX hP e).ne' he
    have hmem : (pGauge hX v)⁻¹ • v ∈ diskSet (pGauge hX) := by
      change pGauge hX _ ≤ 1
      rw [hμ.smul (inv_nonneg.mpr hg0.le), inv_mul_cancel₀ hg0.ne']
    rw [mem_diskSet_pGauge_iff hX hP] at hmem
    have h1 := hmem.1 e
    change 0 ≤ ctr hX e + (pGauge hX v)⁻¹ * (v : ι → ℝ) e at h1
    have hve : (v : ι → ℝ) e = -ctr hX e := by linarith
    rw [hve] at h1
    have hc := ctr_pos hX hP e
    have : 1 < (pGauge hX v)⁻¹ := (one_lt_inv₀ hg0).mpr hlt
    nlinarith

end Boundary

end SphericalRips.Attach
