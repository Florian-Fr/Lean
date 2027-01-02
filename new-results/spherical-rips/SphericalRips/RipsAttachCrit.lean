import SphericalRips.RipsAttachPad
import SphericalRips.RipsPentNoPent
import SphericalRips.RipsMonoOrient
import TopComb.MetricThickening.CriticalSphere.SimplexModuli

/-!
# The critical attachment at `r*_n`: `B'_N(r*_n) ≃ Y_d`

Manuscript, Section `sec:second` ("The critical attachment") and the proof of Theorem
`thm:second`, in the non-merging law spaces `B'_N`. Throughout `n = k + 1 ≥ 2` (`1 ≤ k`),
`d = n + 1 = k + 2`, the rigid configuration is `X^*_d` in the labelling `critM k` by
`ZMod 5 ⊕ Fin k` (ring and apices), and the level is `t = r*_n`, i.e. pair bound
`αs k = -cos r*_n = α*_n`.

* `critData k : AttData (k+2) (αs k) (critM k)` and `critCond hk : AttCond PentFreePts (critM k)
  (αs k)`: `X^*_d` is rigid (Lemma `lem:rigid`), and by Theorem `thm:pent` a tuple of diameter at
  most `r*_n` fails to be pentagon-free exactly when it contains a rotated copy of `X^*_d`
  (equality clause `pentagonEquality`, a symmetry of determinant `-1` of `X^*_d`, and the
  stress of `X^*_d` against Corollary `cor:nopentstat` for the converse).
* `DStarCrit k = SO(d) ×_{G⁺} P_*` and `SStarCrit k = SO(d) ×_{G⁺} ∂P_*` (the pentagonal disk
  bundle and its boundary circle bundle), `fCrit hk : S_* → Q_d` the attaching map `R⁰ ∘ law`
  (law of the boundary laws on `d + 3` labels, then the recovery `R⁰` of
  `SphericalRips.Law.recZero`), and **`Yd hk = Q_d ∪_f D_*`** (`SphericalRips.Attach.AttSp`).
* `recF_eq_of_mass`: `R⁰` only depends on the merged law (splitting the weight of a point over
  several labels does not change it), which gives the compatibility `fCrit_compat` of `R⁰` on
  `B'⁰_N` with `f` for every `N`.
* **`exists_homotopyEquiv_Yd hk hN`**: for `N ≥ d + 3`, `B'_N(r*_n) ≃ Y_d`, by the map
  `attachMap` which is `R⁰` on the pentagon-free laws and the merge map on the split-weight disk
  bundle.
* `isAttachment_Yd`, `isPushout_Yd`: `Y_d` is an attachment in the sense of
  `SphericalRips.AttHom.IsAttachment` and a pushout in `TopCat`.
-/

noncomputable section

open Finset Topology Real CategoryTheory
open scoped RealInnerProductSpace

namespace SphericalRips.Attach

open SphericalRips.AttHom SphericalRips.Law TopComb.Rips.Plateau

/-! ## Regrouping weighted tuples by their support points -/

section Regroup

variable {m N : ℕ}

open scoped Classical in
/-- The support points of a weighted tuple with nonnegative weights are the points of positive
mass. -/
theorem mem_suppPts_iff_mass {n : ℕ} {z : (Fin N → Eu (n + 1)) × (Fin N → ℝ)}
    (hp : ∀ i, 0 ≤ z.2 i) (v : Eu (n + 1)) : v ∈ suppPts z ↔ mass z.1 z.2 v ≠ 0 := by
  rw [suppPts, mem_image]
  constructor
  · rintro ⟨i, hi, rfl⟩
    have hi' := (mem_spt.mp hi).2
    intro h0
    have hle : z.2 i ≤ mass z.1 z.2 (z.1 i) := by
      unfold mass
      have := single_le_sum (f := fun j => if z.1 j = z.1 i then z.2 j else 0)
        (fun j _ => by split_ifs <;> simp [hp j]) (mem_univ i)
      simpa using this
    exact hi' (le_antisymm (h0 ▸ hle) (hp i))
  · intro h
    by_contra hne
    push Not at hne
    refine h (sum_eq_zero fun i _ => ?_)
    split_ifs with hx
    · by_contra hpi
      exact hne i (mem_spt.mpr ⟨mem_univ i, hpi⟩) hx
    · rfl

open scoped Classical in
/-- Weighted sums over labels are sums over the support points with the masses. -/
theorem sum_eq_sum_suppPts {n : ℕ} {M : Type*} [AddCommMonoid M] [Module ℝ M]
    (z : (Fin N → Eu (n + 1)) × (Fin N → ℝ)) (F : Eu (n + 1) → M) :
    ∑ i, z.2 i • F (z.1 i) = ∑ v ∈ suppPts z, mass z.1 z.2 v • F v := by
  have h1 : ∑ i, z.2 i • F (z.1 i) = ∑ i ∈ spt univ z.2, z.2 i • F (z.1 i) := by
    rw [spt, sum_filter]
    refine sum_congr rfl fun i _ => ?_
    split_ifs with h
    · rfl
    · push Not at h; rw [h, zero_smul]
  rw [h1, ← sum_fiberwise_of_maps_to (g := z.1) (t := suppPts z)
    (fun i hi => mem_image_of_mem _ hi)]
  refine sum_congr rfl fun v hv => ?_
  rw [mass, sum_smul]
  have : ∀ i ∈ (spt univ z.2).filter (fun i => z.1 i = v), z.2 i • F (z.1 i) = z.2 i • F v :=
    fun i hi => by rw [(mem_filter.mp hi).2]
  rw [sum_congr rfl this]
  rw [← sum_filter_add_sum_filter_not univ (fun i => z.2 i ≠ 0)]
  have h0 : ∑ i ∈ univ.filter (fun i => ¬ z.2 i ≠ 0),
      (if z.1 i = v then z.2 i else 0) • F v = 0 :=
    sum_eq_zero fun i hi => by
      have := (mem_filter.mp hi).2; push Not at this; simp [this]
  rw [h0, add_zero, sum_filter, sum_filter, spt, sum_filter]
  refine sum_congr rfl fun i _ => ?_
  split_ifs <;> simp_all

variable {n N' : ℕ} {α : ℝ}

/-- **`R⁰` only depends on the merged law**: two pentagon-free weighted tuples (possibly with
different numbers of labels) with the same mass at every point have the same recovered simplex. -/
theorem recF_eq_of_mass (hα : BandParam (n + 1) α) (z : BalLab (n + 1) N α PentFreePts)
    (z' : BalLab (n + 1) N' α PentFreePts)
    (h : ∀ v, mass z.1.1 z.1.2 v = mass z'.1.1 z'.1.2 v) : recF hα z = recF hα z' := by
  classical
  have hP : suppPts z.1 = suppPts z'.1 := by
    ext v
    rw [mem_suppPts_iff_mass z.2.2.2.1, mem_suppPts_iff_mass z'.2.2.2.1, h]
  have hmass : ∀ c, colMass (recCol z.1) z.1.2 c = colMass (recCol z'.1) z'.1.2 c := by
    intro c
    have e : ∀ (y : (Fin N → Eu (n + 1)) × (Fin N → ℝ)) (g : Eu (n + 1) → Fin (n + 2)),
        colMass (g ∘ y.1) y.2 c = ∑ i, y.2 i • (if g (y.1 i) = c then (1 : ℝ) else 0) := by
      intro y g; unfold colMass; refine sum_congr rfl fun i _ => ?_
      simp only [Function.comp_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    have e' : ∀ (y : (Fin N' → Eu (n + 1)) × (Fin N' → ℝ)) (g : Eu (n + 1) → Fin (n + 2)),
        colMass (g ∘ y.1) y.2 c = ∑ i, y.2 i • (if g (y.1 i) = c then (1 : ℝ) else 0) := by
      intro y g; unfold colMass; refine sum_congr rfl fun i _ => ?_
      simp only [Function.comp_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [recCol, recCol, e, e', ← hP,
      sum_eq_sum_suppPts z.1 (fun v => if ptCol (suppPts z.1) v = c then (1 : ℝ) else 0),
      sum_eq_sum_suppPts z'.1 (fun v => if ptCol (suppPts z.1) v = c then (1 : ℝ) else 0), hP]
    exact sum_congr rfl fun v _ => by rw [h]
  have hmom : ∀ c, colMom (recCol z.1) z.1.1 z.1.2 c = colMom (recCol z'.1) z'.1.1 z'.1.2 c := by
    intro c
    have e : ∀ (y : (Fin N → Eu (n + 1)) × (Fin N → ℝ)) (g : Eu (n + 1) → Fin (n + 2)),
        colMom (g ∘ y.1) y.1 y.2 c = ∑ i, y.2 i • (if g (y.1 i) = c then y.1 i else 0) := by
      intro y g; unfold colMom; refine sum_congr rfl fun i _ => ?_
      simp only [Function.comp_apply, smul_ite, smul_zero]
    have e' : ∀ (y : (Fin N' → Eu (n + 1)) × (Fin N' → ℝ)) (g : Eu (n + 1) → Fin (n + 2)),
        colMom (g ∘ y.1) y.1 y.2 c = ∑ i, y.2 i • (if g (y.1 i) = c then y.1 i else 0) := by
      intro y g; unfold colMom; refine sum_congr rfl fun i _ => ?_
      simp only [Function.comp_apply, smul_ite, smul_zero]
    rw [recCol, recCol, e, e', ← hP,
      sum_eq_sum_suppPts z.1 (fun v => if ptCol (suppPts z.1) v = c then v else 0),
      sum_eq_sum_suppPts z'.1 (fun v => if ptCol (suppPts z.1) v = c then v else 0), hP]
    exact sum_congr rfl fun v _ => by rw [h]
  have hcen : colCen (recCol z.1) z.1.1 z.1.2 = colCen (recCol z'.1) z'.1.1 z'.1.2 := by
    funext c; simp only [colCen, colMean, hmass, hmom]
  have hv : recVec (recCol z.1) z.1.1 z.1.2 = recVec (recCol z'.1) z'.1.1 z'.1.2 := by
    rw [recVec, recVec, hcen]
  simp only [recF, recLab]
  exact congrArg _ (mkLab_congr _ _ hv)

end Regroup


/-! ## The critical configuration `X^*_d` -/

section Crit

variable (k : ℕ)

/-- The pair bound `-cos r*_n = α*_n` at the critical level, `n = k + 1`. -/
abbrev αs (k : ℕ) : ℝ := -cos (rStar (k + 1))

theorem αs_eq : αs k = alphaStar (k + 1) := by
  change -cos (rStar (k + 1)) = _
  rw [cos_rStar (by omega), neg_neg]

theorem bandParam_αs : BandParam (k + 2) (αs k) :=
  bandParam_of_mem (n := k + 1) (by omega) (zeta_lt_rStar (by omega))
    (rStar_lt_zeta_pred (by omega))

theorem critM_pairBound : PairBound (critM k) (αs k) := by
  intro I J hIJ
  obtain ⟨a, ha⟩ : critM k I ∈ Set.range (crit k) := by rw [← range_critM]; exact ⟨I, rfl⟩
  obtain ⟨b, hb⟩ : critM k J ∈ Set.range (crit k) := by rw [← range_critM]; exact ⟨J, rfl⟩
  have hab : a ≠ b := by
    rintro rfl; exact hIJ (critM_injective k (ha.symm.trans hb))
  rw [← ha, ← hb, αs_eq]
  exact (crit_pairBound k).1 a b hab

theorem critM_rigid : Rigid (critM k) (αs k) := by
  intro y hy hc
  have hc' : ∀ a, -alphaStar (k + 1) ≤ ⟪y, crit k a⟫ := by
    intro a
    obtain ⟨I, hI⟩ : crit k a ∈ Set.range (critM k) := by rw [range_critM]; exact ⟨a, rfl⟩
    rw [← hI, ← αs_eq]; exact hc I
  obtain ⟨a, ha⟩ := crit_rigid k y hy hc'
  obtain ⟨I, hI⟩ : crit k a ∈ Set.range (critM k) := by rw [range_critM]; exact ⟨a, rfl⟩
  exact ⟨I, ha.trans hI.symm⟩

theorem critM_hasIntPt : HasIntPt (critM k) := by
  obtain ⟨p, hp, hpos⟩ := SphericalRips.Mono.exists_balanced_pos_critM k
  exact ⟨p, ⟨hp.1, fun i hi => absurd (mem_univ i) hi, hp.2.1, hp.2.2⟩, hpos⟩

/-- **The standing data of `X^*_d` at `r*_n`.** -/
theorem critData : AttData (k + 2) (αs k) (critM k) :=
  ⟨critM_injective k, critM_unit k, critM_pairBound k, (bandParam_αs k).1, critM_hasIntPt k⟩

/-- A rotated copy of a stressed configuration is stressed. -/
theorem isStress_rot {ι : Type*} [Fintype ι] {m : ℕ} (g : SOg m) {x : ι → Eu m} {a : ℝ}
    {w : ι → ι → ℝ} (hw : IsStress x a w) : IsStress (fun i => rot m g (x i)) a w := by
  obtain ⟨h1, h2, h3, h4⟩ := hw
  refine ⟨h1, h2, fun i j hij => ?_, fun i => ?_⟩
  · obtain ⟨hne, hin⟩ := h3 i j hij
    exact ⟨hne, by rw [inner_rot]; exact hin⟩
  · have := congrArg (rot m g) (h4 i)
    simp only [map_sum, map_smul] at this
    exact this

open scoped Classical in
/-- **The hypotheses of `lem:attach` for `X^*_d` at `r*_n`** (from Theorem `thm:pent`). -/
theorem critCond (hk : 1 ≤ k) : AttCond PentFreePts (critM k) (αs k) := by
  refine ⟨critM_rigid k, fun {N} x hx _ => ⟨fun hnp => ?_, fun ⟨g, hg⟩ hpf => ?_⟩⟩
  · -- a pentagonal two-face is a copy of `X^*_d`
    simp only [PentFreePts, not_forall, not_le] at hnp
    obtain ⟨T, hTx, hTc, hT5⟩ := hnp
    have hu : ∀ v ∈ T, ‖v‖ = 1 := fun v hv => by
      obtain ⟨i, -, rfl⟩ := mem_image.mp (hTx hv); exact hx.1 i
    have hpair : ∀ v ∈ T, ∀ w ∈ T, v ≠ w → -alphaStar (k + 1) ≤ ⟪v, w⟫ := by
      intro v hv w hw hvw
      obtain ⟨i, -, rfl⟩ := mem_image.mp (hTx hv)
      obtain ⟨j, -, rfl⟩ := mem_image.mp (hTx hw)
      rw [← αs_eq]
      exact hx.2 i j fun h => hvw (by rw [h])
    obtain ⟨e, L, hL⟩ := pentagonEquality hk T hTc hu hpair (by omega)
    obtain ⟨s, hs, hdet⟩ := exists_critSymm_det_neg k
    obtain ⟨g, hg⟩ := exists_rot_copy hs hdet L
    refine ⟨g, fun I => ?_⟩
    obtain ⟨a, ha⟩ : critM k I ∈ Set.range (crit k) := by rw [← range_critM]; exact ⟨I, rfl⟩
    have h1 : rot (k + 2) g (crit k a) ∈ Set.range fun i => L (crit k i) := by
      rw [← hg]; exact ⟨a, rfl⟩
    obtain ⟨b, hb⟩ := h1
    have h2 : (e b : Eu (k + 2)) ∈ T := (e b).2
    obtain ⟨i, -, hi⟩ := mem_image.mp (hTx h2)
    refine ⟨i, ?_⟩
    rw [hi, ← ha, ← hL b]
    exact hb
  · -- a copy of `X^*_d` is not pentagon-free: it is stationary at `α*_n ≠ 1/d`
    set y : Idx k → Eu (k + 2) := fun i => rot (k + 2) g (crit k i)
    have hsub : univ.image y ⊆ univ.image x := by
      intro v hv
      obtain ⟨a, -, rfl⟩ := mem_image.mp hv
      obtain ⟨I, hI⟩ : crit k a ∈ Set.range (critM k) := by rw [range_critM]; exact ⟨a, rfl⟩
      obtain ⟨i, hi⟩ := hg I
      exact mem_image.mpr ⟨i, mem_univ i, by rw [hi, hI]⟩
    have hpf' : PentFreePts (univ.image y) := hpf.mono hsub
    obtain ⟨w, hw, hwpos⟩ := crit_posStressed k
    have hw0 : w ≠ 0 := by
      rintro rfl
      have := hwpos (Classical.arbitrary _)
      simp at this
    have hyu : IsUnit y := fun i => by simp only [y]; rw [norm_rot]; exact (crit_props k).1 i
    have hyb : PairBound y (alphaStar (k + 1)) := fun i j hij => by
      simp only [y]; rw [inner_rot]; exact (crit_pairBound k).1 i j hij
    have hαpos := alphaStar_pos (n := k + 1) (by omega)
    have hαk : alphaStar (k + 1) * ((k + 1 : ℕ) : ℝ) < 1 := alphaStar_mul_lt (by omega)
    obtain ⟨he, -⟩ := alpha_eq_of_pentFree (n := k + 1) y hyu hαpos hαk hyb
      (isStress_rot g hw) hw0 hpf'
    have h2 := two_lt_sqrt5
    have h3 := sqrt5_lt_three
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    rw [alphaStar] at he
    push_cast at he
    have hden : 0 < (k : ℝ) + 1 - 2 + √5 := by linarith
    rw [one_div, inv_mul_eq_div, div_eq_one_iff_eq hden.ne'] at he
    linarith

end Crit


/-! ## The attaching map and `Y_d` -/

section Yd

variable {m : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Eu m} {N N' : ℕ} {α : ℝ}

omit [Fintype ι] [DecidableEq ι] in
/-- Two fibre points with the same merged weights have the same masses everywhere. -/
theorem mass_eq_of_wt_eq {w : Fib X N α} {w' : Fib X N' α} (h : wt w = wt w') (u : Eu m) :
    mass (fx w) (fp w) u = mass (fx w') (fp w') u := by
  classical
  by_cases hu : u ∈ Set.range X
  · obtain ⟨e, rfl⟩ := hu; exact congrFun h e
  · have h0 : ∀ {N₀ : ℕ} (v : Fib X N₀ α), mass (fx v) (fp v) u = 0 := by
      intro N₀ v
      refine sum_eq_zero fun i _ => ?_
      have hi : ¬ fx v i = u := fun hi => hu (hi ▸ v.2 i)
      simp [hi]
    rw [h0 w, h0 w']

end Yd

section YdCrit

variable {k : ℕ} (hk : 1 ≤ k)

theorem card_critIdx (k : ℕ) : Fintype.card (ZMod 5 ⊕ Fin k) = k + 5 := by
  rw [Fintype.card_sum, ZMod.card, Fintype.card_fin]; ring

/-- **The pentagonal disk bundle `D_* = SO(d) ×_{G⁺} P_*`.** -/
abbrev DStarCrit (k : ℕ) := DStar (critData k).inj

/-- **Its boundary circle bundle `S_* = SO(d) ×_{G⁺} ∂P_*`.** -/
abbrev SStarCrit (k : ℕ) : Set (DStarCrit k) := SStar (critData k).inj

/-- The law map on the boundary `S_* → B'⁰_{d+3}(r*_n)`. -/
def lawStar : C(SStarCrit k, BLaw (k + 2) (k + 5) (αs k) PentFreePts) :=
  (lawC (bandParam_αs k) (critData k) (critCond k hk) (cAdm_pentFree (bandParam_αs k))).comp
    (unsplitS (critData k) (card_critIdx k).le)

/-- **The attaching map `f = R⁰ ∘ law : S_* → Q_d`.** -/
def fCrit : C(SStarCrit k, SimplexSpace (k + 1)) :=
  (recZero (n := k + 1) (N := k + 5) (bandParam_αs k)).comp (lawStar hk)

/-- **The space `Y_d = Q_d ∪_f D_*`** (`d = k + 2`). -/
abbrev Yd : Type := AttSp (SStarCrit k) (fCrit hk)

/-- `Y_d` is the pushout of `S_* ⊂ D_*` and `f`. -/
theorem isPushout_Yd :
    IsPushout (TopCat.ofHom (sIncl (SStarCrit k))) (TopCat.ofHom (fCrit hk))
      (TopCat.ofHom (attDk (SStarCrit k) (fCrit hk)))
      (TopCat.ofHom (attIn (SStarCrit k) (fCrit hk))) :=
  isPushout_attSp _ _

/-- `Y_d` is obtained from the closed copy of `Q_d` by attaching `D_*` along `S_*`. -/
theorem isAttachment_Yd :
    IsAttachment (SStarCrit k) (Set.range (attIn (SStarCrit k) (fCrit hk)))
      (attDk (SStarCrit k) (fCrit hk)) :=
  isAttachment_attSp _ _ (isClosed_sStar _ (critData k).intPt)

/-- The rotation of `R⁰` computed through a fibre point: masses of a rotated fibre point. -/
theorem recZero_lawC_eq (N : ℕ) (a : SN (critData k) N) (zc : BalLab (k + 2) N (αs k) PentFreePts)
    (hzc : lawC (bandParam_αs k) (critData k) (critCond k hk) (cAdm_pentFree (bandParam_αs k)) a =
      BLaw.mk zc) (q : SOg (k + 2) × Fib (critM k) N (αs k)) (hq : a.1 = dMk q) (v : Eu (k + 2)) :
    mass zc.1.1 zc.1.2 v = mass (fx q.2) (fp q.2) (rot (k + 2) q.1⁻¹ v) := by
  have h1 := forgetC_lawC (bandParam_αs k) (critData k) (critCond k hk)
    (cAdm_pentFree (bandParam_αs k)) a
  rw [hzc, hq, forgetC_mk, lawD_dMk] at h1
  have h2 := BLaw.mk_eq_mk_iff.mp h1
  have h3 := mass_rot q.1 (fx q.2) (fp q.2) (rot (k + 2) q.1⁻¹ v)
  rw [rot_apply_inv] at h3
  rw [← h3]
  exact mass_eq_of_lawKey_eq h2 v

/-- **The compatibility `R⁰ ∘ lawC = f ∘ merge` on `S_N`**, for every `N`. -/
theorem fCrit_compat (N : ℕ) (a : SN (critData k) N) :
    recZero (n := k + 1) (bandParam_αs k) (lawC (bandParam_αs k) (critData k) (critCond k hk)
      (cAdm_pentFree (bandParam_αs k)) a) = fCrit hk (mergeS (critData k) a) := by
  obtain ⟨q, hq⟩ := dMk_surjective a.1
  obtain ⟨zc, hzc⟩ := BLaw.mk_surjective (lawC (bandParam_αs k) (critData k) (critCond k hk)
    (cAdm_pentFree (bandParam_αs k)) a)
  set b := unsplitS (critData k) (card_critIdx k).le (mergeS (critData k) a)
  obtain ⟨zc', hzc'⟩ := BLaw.mk_surjective (lawC (bandParam_αs k) (critData k) (critCond k hk)
    (cAdm_pentFree (bandParam_αs k)) b)
  have hb : b.1 = dMk (unsplitTot (card_critIdx k).le (critData k)
      ((q.1, mergeDisk (critData k) q.2) : SOg (k + 2) × Disk (pGauge (critData k).inj))) := by
    change unsplit _ _ (merge _ a.1) = _
    rw [← hq]; rfl
  change recZero _ (lawC (bandParam_αs k) (critData k) (critCond k hk)
    (cAdm_pentFree (bandParam_αs k)) a) = recZero _ (lawC (bandParam_αs k) (critData k)
      (critCond k hk) (cAdm_pentFree (bandParam_αs k)) b)
  rw [← hzc, ← hzc', recZero_mk, recZero_mk]
  refine recF_eq_of_mass (bandParam_αs k) zc zc' fun v => ?_
  rw [recZero_lawC_eq hk N a zc hzc.symm q hq.symm v,
    recZero_lawC_eq hk (k + 5) b zc' hzc'.symm _ hb v]
  refine mass_eq_of_wt_eq ?_ _
  change wt q.2 = wt (padFib (card_critIdx k).le (critData k)
    (uVec (critData k) ((q.1, mergeDisk (critData k) q.2) :
      SOg (k + 2) × Disk (pGauge (critData k).inj)))
    (mem_unsplit_aux (critData k) (mergeDisk (critData k) q.2)))
  rw [wt_padFib]
  funext e
  change wt q.2 e = ctr (critData k).inj e + (wt q.2 - ctr (critData k).inj) e
  simp

/-- **`B'_N(r*_n) ≃ Y_d`** (Theorem `thm:second`, the homotopy type at the critical level, in
the non-merging law spaces): for `n = k + 1 ≥ 2` and `N ≥ d + 3`, the map `attachMap`, which is
`R⁰` on the pentagon-free laws and the merge map on the split-weight disk bundle, is a homotopy
equivalence `B'_N(r*_n) → Y_d`. -/
theorem exists_homotopyEquiv_Yd {N : ℕ} (hN : k + 5 ≤ N) :
    ∃ e : ContinuousMap.HomotopyEquiv (TLaw (k + 2) N (αs k)) (Yd hk),
      e.toFun = attachMap (bandParam_αs k) (critData k) (critCond k hk)
        (cAdm_pentFree (bandParam_αs k)) hereditary_pentFree
        (recZero (n := k + 1) (bandParam_αs k)) (fCrit hk) (fCrit_compat hk N) := by
  obtain ⟨eR, heR⟩ := recZero_homotopyEquiv (n := k + 1) (N := N) (by omega)
    (zeta_lt_rStar (by omega)) (rStar_lt_zeta_pred (by omega)) (by omega)
  exact exists_homotopyEquiv_attach (bandParam_αs k) (critData k) (critCond k hk)
    (cAdm_pentFree (bandParam_αs k)) hereditary_pentFree _ (fCrit hk) (fCrit_compat hk N)
    (by rw [card_critIdx]; exact hN) eR heR

end YdCrit


/-! ## Padding at the critical level -/

section PadCrit

variable {k : ℕ}

/-- **The padding maps `B'_N(r*_n) ↪ B'_{N+1}(r*_n)` are homotopy equivalences** for
`N ≥ d + 3` (they commute with the identifications with `Y_d`, `attachMap_pad`). -/
theorem exists_homotopyEquiv_pad_rStar (hk : 1 ≤ k) {N : ℕ} (hN : k + 5 ≤ N) :
    ∃ p : ContinuousMap.HomotopyEquiv (TLaw (k + 2) N (αs k)) (TLaw (k + 2) (N + 1) (αs k)),
      p.toFun = BLaw.pad (bandParam_αs k) := by
  obtain ⟨e, he⟩ := exists_homotopyEquiv_Yd hk hN
  obtain ⟨e', he'⟩ := exists_homotopyEquiv_Yd hk (N := N + 1) (by omega)
  exact exists_homotopyEquiv_pad (bandParam_αs k) (critData k) (critCond k hk)
    (cAdm_pentFree (bandParam_αs k)) (cAdm_pentFree (bandParam_αs k)) hereditary_pentFree
    _ _ (fCrit hk) (fCrit_compat hk N) (fCrit_compat hk (N + 1))
    (recZero_pad (bandParam_αs k)) e he e' he'

end PadCrit

/-! ## The data consumed by the homology computations -/

section Orient

variable (k : ℕ)

theorem plane_critM_eq : plane (critM k) = SphericalRips.Mono.pentDir k := by
  ext v
  rw [SphericalRips.Mono.mem_pentDir]
  constructor
  · rintro ⟨-, h1, h2⟩; exact ⟨h2, h1⟩
  · rintro ⟨h2, h1⟩; exact ⟨fun i hi => absurd (mem_univ i) hi, h1, h2⟩

/-- **The fibre `P_*` is two-dimensional**: `finrank (plane X^*_d) = 2`. -/
theorem finrank_plane_critM : Module.finrank ℝ (plane (critM k)) = 2 := by
  rw [(LinearEquiv.ofEq _ _ (plane_critM_eq k)).finrank_eq]
  exact SphericalRips.Mono.finrank_pentDir k

/-- An element of `G⁺` as an orientation-preserving symmetry. -/
def plusOf (h : attGrp (critM k)) : symmGroupPlus (critM k) := ⟨rot (k + 2) h, h.2⟩

theorem det_pRep_eq (h : attGrp (critM k)) :
    ((pRep (critM_injective k) h : plane (critM k) ≃L[ℝ] plane (critM k)) :
      plane (critM k) →L[ℝ] plane (critM k)).det =
    ((SphericalRips.Mono.pentPlus k (plusOf k h) : _ ≃L[ℝ] _) :
      SphericalRips.Mono.pentDir k →L[ℝ] SphericalRips.Mono.pentDir k).det := by
  set e := LinearEquiv.ofEq _ _ (plane_critM_eq k)
  have hconj : ((SphericalRips.Mono.pentPlus k (plusOf k h) : _ ≃L[ℝ] _) :
      SphericalRips.Mono.pentDir k →ₗ[ℝ] SphericalRips.Mono.pentDir k) =
      e.toLinearMap ∘ₗ ((pRep (critM_injective k) h : _ ≃L[ℝ] _) : _ →ₗ[ℝ] _) ∘ₗ
        e.symm.toLinearMap := by
    ext v I
    rfl
  change LinearMap.det _ = LinearMap.det _
  rw [show ((SphericalRips.Mono.pentPlus k (plusOf k h) : _ ≃L[ℝ] _) :
      SphericalRips.Mono.pentDir k →L[ℝ] SphericalRips.Mono.pentDir k).toLinearMap = _ from hconj,
    LinearMap.det_conj]
  rfl

/-- **`d = 3`: `G⁺` preserves the orientation of `P_*`** (manuscript `eq:relH2`). -/
theorem det_pRep_pos_one (h : attGrp (critM 1)) :
    0 < ((pRep (critM_injective 1) h : plane (critM 1) ≃L[ℝ] plane (critM 1)) :
      plane (critM 1) →L[ℝ] plane (critM 1)).det := by
  rw [det_pRep_eq]; exact SphericalRips.Mono.det_pentPlus_pos _

/-- **`d ≥ 4`: some element of `G⁺` reverses the orientation of `P_*`** (`eq:relH2`). -/
theorem exists_det_pRep_neg (hk : 2 ≤ k) :
    ∃ h : attGrp (critM k),
      ((pRep (critM_injective k) h : plane (critM k) ≃L[ℝ] plane (critM k)) :
        plane (critM k) →L[ℝ] plane (critM k)).det < 0 := by
  obtain ⟨h', hh'⟩ := SphericalRips.Mono.exists_pentPlus_det_neg k hk
  obtain ⟨g, hg⟩ := exists_rot_eq (mem_symmGroupPlus.mp h'.2).2
  have hmem : g ∈ attGrp (critM k) := by
    rw [mem_attGrp, hg]; exact (mem_symmGroupPlus.mp h'.2).1
  refine ⟨⟨g, hmem⟩, ?_⟩
  rw [det_pRep_eq]
  have : plusOf k ⟨g, hmem⟩ = h' := Subtype.ext hg
  rw [this]; exact hh'

/-- **`G⁺` is finite.** -/
theorem finite_attGrp_critM : Finite (attGrp (critM k)) :=
  finite_attGrp (critM_injective k) (span_critM k)

/-- **The identification `Q_d ≃ SO(d)/A_{d+1}`** of the recovered simplices with the rotation
quotient, for the homology computations of `Q_d`. -/
def eQd (k : ℕ) :
    SimplexSpace (k + 1) ≃ₜ TopComb.CriticalSphere.RegularFrame.SimplexRotationQuotient (k + 1) :=
  (TopComb.CriticalSphere.RegularFrame.simplexModuliHomeomorph (k + 1)).symm

/-- **The identification of the copy of `Q_d` in `Y_d` with `SO(d)/A_{d+1}`**, in the form used
by the homology computations of the attachment. -/
def eQY {k : ℕ} (hk : 1 ≤ k) :
    Set.range (attIn (SStarCrit k) (fCrit hk)) ≃ₜ
      TopComb.CriticalSphere.RegularFrame.SimplexRotationQuotient (k + 1) :=
  ((isClosedEmbedding_attIn (SStarCrit k) (fCrit hk)
    (isClosed_sStar _ (critData k).intPt)).isEmbedding.toHomeomorph).symm.trans (eQd k)

theorem eQY_attIn {k : ℕ} (hk : 1 ≤ k) (q : SimplexSpace (k + 1)) :
    eQY hk ⟨attIn (SStarCrit k) (fCrit hk) q, q, rfl⟩ = eQd k q := by
  simp [eQY]

end Orient

end SphericalRips.Attach
