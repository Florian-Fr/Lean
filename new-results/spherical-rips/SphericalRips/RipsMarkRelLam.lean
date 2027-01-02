import SphericalRips.RipsMarkRelSupp
import SphericalRips.RipsMarkRelGen

/-!
# The marked lift as a relative homeomorphism

Manuscript, Theorem `thm:marked` and its proof. Fix odd `p ≥ 5` and `N = p` circle labels. Let
`T_p = C_p(u_p)` (`Tp p`), `M_p = SO(3) ×_K T_p` (`Mp p`) and `M⁰_p ⊆ M_p` the image of
`SO(3) ×_K C^{(p)}_p(u_p)` (`M0 p`). The marked lift at `a = a_p` gives
`Λ = lamOf hD : M_p → B'^{C_amb}_{p+1}(α')`, `[g, μ] ↦ g L_{a_p}(μ)` (`MarkLift.bunLift`). Let
`B⁰ = Bzero α' C_amb C_in p` be the laws of `B'^{C_amb}_{p+1}` with property `C_in`.

Under the hypotheses `RelHyp` (the lifted conditions and Lemma `lem:attach` for a configuration `X`
at the bound `α'`) and a matching `LiftModel` (a rotation `R` carrying `X` to the marked lift of
the regular `p`-gon, up to relabeling), the map `Λ`:

* carries `M⁰_p` into `B⁰` (`lamOf_mapsTo`) and `M_p ∖ M⁰_p` into the complement (`lamOf_not_mem`):
  membership is decided on supports, and the lift of a rotated regular `p`-gon is a rotated copy
  of `X`;
* is injective on `M_p ∖ M⁰_p` (`lamOf_injOn`): the apex is the only point of such a lift tight to
  all the others, so equal lifts differ by a rotation fixing the pole, i.e. by `K`;
* is onto the complement of `B⁰` (`lamOf_cover`): a law failing `C_in` is supported on a rotated
  copy of `X` (Lemma `lem:attach`), and the balancing weights of `X` are lifted weights.

With the circle attachment `CircBunAtt.isAttachment_circ` this gives **`isIso_lamOf`**: `Λ`
induces isomorphisms `Hₙ(M_p, M⁰_p) ≅ Hₙ(B'^{C_amb}_{p+1}, B⁰)` in every degree, by excision on
both sides of the same disk bundle `SO(3) ×_{C_p} (P°_p, ∂P°_p)`
(`SphericalRips.MarkRel.isIso_rel_of_attach`).
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset Real CategoryTheory
open Set (range Icc MapsTo InjOn)
open scoped RealInnerProductSpace

namespace SphericalRips.MarkRel

open SphericalRips.Law SphericalRips.Attach SphericalRips.CircLaw SphericalRips.MarkLift
  SphericalRips.AttHom
open SphericalRips.ModelHom (K SO3 Bun)

/-! ## The spaces -/

/-- The circle law space `T_p = C_p(u_p)` (`p` labels). -/
abbrev Tp (p : ℕ) : Type := TLaw 2 p (-cos (uP p))

/-- `M_p = SO(3) ×_K T_p`. -/
abbrev Mp (p : ℕ) : Type := Bun (Tp p)

/-- `M⁰_p ⊆ M_p`: the image of `SO(3) ×_K C^{(p)}_p(u_p)`. -/
def M0 (p : ℕ) : Set (Mp p) :=
  range (Bun.map (forgetC : C(BLaw 2 p (-cos (uP p)) (NoPairCov p), Tp p)) forgetC_kSmul)

/-- The laws of `B'^{C_amb}_N` with property `C_in`. -/
def Bzero (α' : ℝ) (Camb Cin : Finset (Eu 3) → Prop) (N : ℕ) : Set (BLaw 3 N α' Camb) :=
  forgetC ⁻¹' range (forgetC : BLaw 3 N α' Cin → TLaw 3 N α')

/-- The lift parameter `a_p` as a point of `[a_p, a_p]`. -/
def aPt (p : ℕ) : Icc (aP p) (aP p) := ⟨aP p, Set.left_mem_Icc.mpr le_rfl⟩

variable {p : ℕ} {α' : ℝ} {Camb : Finset (Eu 3) → Prop} [RotInv 3 Camb]
  (hD : LiftData p (-cos (uP p)) α' (aP p) (aP p) (fun _ => True) Camb)

/-- **The marked lift `Λ : M_p → B'^{C_amb}_{p+1}(α')`**, `[g, μ] ↦ g L_{a_p}(μ)`. -/
def lamOf : C(Mp p, BLaw 3 (p + 1) α' Camb) :=
  (bunLift hD).comp ⟨fun y => (aPt p, y), continuous_const.prodMk continuous_id⟩

theorem lamOf_mk (g : SO3) (t : Tp p) :
    lamOf hD (Bun.mk g t) = rotB (soCast g) (liftB hD (aPt p, t)) := rfl

/-- A rotation of `SOg 3`, as an element of `SO(3)`. -/
def soBack (g : SOg 3) : SO3 := g

/-! ## Membership through supports -/

theorem mem_M0_iff (hp3 : 3 ≤ p) (g : SO3) (z : TLab 2 p (-cos (uP p))) :
    Bun.mk g (BLaw.mk z : Tp p) ∈ M0 p ↔ NoPairCov p (suppF z.1.1 z.1.2) := by
  rw [M0, mk_mem_range_bunMap_iff]
  exact mem_range_forgetC_iff (bandParam_circ hp3) (hereditary_noPairCov p) z

theorem mem_Bzero_iff {Cin : Finset (Eu 3) → Prop} (hα' : BandParam 3 α') (hCin : Hereditary Cin)
    {N : ℕ} (w : BalLab 3 N α' Camb) :
    BLaw.mk w ∈ Bzero α' Camb Cin N ↔ Cin (suppF w.1.1 w.1.2) := by
  show forgetC (BLaw.mk w) ∈ range (forgetC : BLaw 3 N α' Cin → TLaw 3 N α') ↔ _
  rw [forgetC_mk]
  exact mem_range_forgetC_iff hα' hCin (forgetLab w)

theorem isClosed_Bzero {Cin : Finset (Eu 3) → Prop} (hα' : BandParam 3 α') {N : ℕ}
    (hC : CClosed 3 N α' Cin) : IsClosed (Bzero α' Camb Cin N) :=
  (isClosedEmbedding_forgetC hα' hC).isClosed_range.preimage forgetC.continuous

theorem suppF_lamRep (hp3 : 3 ≤ p) (g : SOg 3) (z : BalLab 2 p (-cos (uP p)) fun _ => True) :
    suppF (rotLabC g (liftLab hD (aPt p, z))).1.1 (rotLabC g (liftLab hD (aPt p, z))).1.2 =
      (liftSet (aP p) (suppF z.1.1 z.1.2)).image (rot 3 g) := by
  change suppF (fun i => rot 3 g (liftTup (aP p) z.1.1 i)) (liftW (aP p) z.1.2) = _
  rw [suppF_rot, suppF_liftTup (aP_pos (by omega))]

include hD in
/-- A balanced tuple of the band whose points form a rotated lift of the support of a circle law. -/
theorem exists_tup (hp3 : 3 ≤ p) (hα' : BandParam 3 α') (z : TLab 2 p (-cos (uP p)))
    (g : SOg 3) : ∃ x : Fin (p + 1) → Eu 3, x ∈ bandTup 3 (Fin (p + 1)) α' ∧ FullPosSpan x ∧
      univ.image x = (liftSet (aP p) (suppF z.1.1 z.1.2)).image (rot 3 g) := by
  let zc : BalLab 2 p (-cos (uP p)) fun _ => True :=
    ⟨(cleanX z, z.1.2), cleanX_mem (C := fun _ => True) (bandParam_circ hp3) z trivial⟩
  let L := rotLabC g (liftLab hD (aPt p, zc))
  refine ⟨L.1.1, L.2.1, fullPosSpan_of_mem hα' L.2.1 L.2.2.2, ?_⟩
  change univ.image ((rot 3 g) ∘ liftTup (aP p) (cleanX z)) = _
  rw [← Finset.image_image, image_liftTup, image_cleanX]

theorem rot_mul_apply (g h : SOg 3) (v : Eu 3) : rot 3 (g * h) v = rot 3 g (rot 3 h v) := by
  rw [map_mul]; rfl

theorem kS_mem_liftSet (k : K) {T : Finset (Eu 2)} {v : Eu 3} (hv : v ∈ liftSet (aP p) T) :
    rot 3 (kS k) v ∈ liftSet (aP p) (T.image (rot 2 (kRot k))) := by
  rcases mem_liftSet.mp hv with rfl | ⟨y, hy, rfl⟩
  · rw [rot_kS_apexPt]; exact apexPt_mem_liftSet
  · rw [rot_kS_ringPt]; exact ringPt_mem_liftSet (mem_image_of_mem _ hy)

/-! ## Models of the attached configuration -/

/-- **A marked-lift model of a configuration `X`**: a rotation `R` and a labeling
`σ : Fin (p + 1) ≃ ι` such that `R X_σ` is the marked lift (apex `e₀` at label `0`) of a labeled
regular `p`-gon `y` (vertices those of `polyM p`, in the band of `u_p`). -/
structure LiftModel (p : ℕ) [NeZero p] (a : ℝ) {ι : Type} (X : ι → Eu 3) where
  /-- The labeling. -/
  σ : Fin (p + 1) ≃ ι
  /-- The rotation. -/
  R : SOg 3
  /-- The labeled polygon. -/
  y : Fin p → Eu 2
  apex : rot 3 R (X (σ 0)) = apexPt
  ring : ∀ j, rot 3 R (X (σ j.succ)) = MarkLift.ringPt a (y j)
  inj : Function.Injective y
  band : y ∈ bandTup 2 (Fin p) (-cos (uP p))
  image : univ.image y = univ.image (polyM p)

/-- **The hypotheses on the sphere side**: the band, admissibility and heredity of the conditions,
Lemma `lem:attach` for `X` with the condition `C_fail`, how `C_fail` compares with `C_in`, and the
lifted conditions (lifts of circle laws with property `C^{(p)}` have property `C_in`). -/
structure RelHyp (p : ℕ) (α' : ℝ) (Camb Cin Cfail : Finset (Eu 3) → Prop) {ι : Type}
    [Fintype ι] (X : ι → Eu 3) : Prop where
  band : BandParam 3 α'
  amb : CAdm 3 (p + 1) α' Camb
  her_amb : Hereditary Camb
  inn : CAdm 3 (p + 1) α' Cin
  her_in : Hereditary Cin
  inj : Function.Injective X
  cond : AttCond Cfail X α'
  in_fail : ∀ S, Cin S → Cfail S
  fail : ∀ S, Camb S → ¬ Cin S → ¬ Cfail S
  lift : ∀ (z : TLab 2 p (-cos (uP p))) (g : SOg 3), NoPairCov p (suppF z.1.1 z.1.2) →
    Cin ((liftSet (aP p) (suppF z.1.1 z.1.2)).image (rot 3 g))

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Eu 3} {Cin Cfail : Finset (Eu 3) → Prop}

theorem LiftModel.rot_apply [NeZero p] {a : ℝ} (M : LiftModel p a X) (i : Fin (p + 1)) :
    rot 3 M.R (X (M.σ i)) = liftTup a M.y i := by
  cases i using Fin.cases with
  | zero => exact M.apex
  | succ j => exact M.ring j

theorem LiftModel.rot_mem [NeZero p] {a : ℝ} (M : LiftModel p a X) (e : ι) :
    rot 3 M.R (X e) ∈ liftSet a (univ.image (polyM p)) := by
  obtain ⟨i, rfl⟩ := M.σ.surjective e
  rw [M.rot_apply, ← M.image, ← image_liftTup]
  exact mem_image_of_mem _ (mem_univ _)

/-! ## The four properties of `Λ` -/

/-- **`Λ` carries `M⁰_p` into `B⁰`.** -/
theorem lamOf_mapsTo (hp3 : 3 ≤ p) (hH : RelHyp p α' Camb Cin Cfail X) :
    MapsTo (lamOf hD) (M0 p) (Bzero α' Camb Cin (p + 1)) := by
  intro y hy
  induction y using Bun.ind with
  | h g t =>
  induction t using BLaw.ind with
  | h z =>
    rw [mem_M0_iff hp3] at hy
    rw [lamOf_mk, liftB_mk, rotB_mk, mem_Bzero_iff hH.band hH.her_in, suppF_lamRep hD hp3]
    exact hH.lift z _ hy

/-- **`Λ` carries `M_p ∖ M⁰_p` off `B⁰`.** -/
theorem lamOf_not_mem [NeZero p] (hp : Odd p) (hp3 : 3 ≤ p) (hH : RelHyp p α' Camb Cin Cfail X)
    (M : LiftModel p (aP p) X) : ∀ y, y ∉ M0 p → lamOf hD y ∉ Bzero α' Camb Cin (p + 1) := by
  intro y hy
  induction y using Bun.ind with
  | h g t =>
  induction t using BLaw.ind with
  | h z =>
    rw [mem_M0_iff hp3] at hy
    obtain ⟨ψ, hψ⟩ := suppF_eq_poly_of_not_noPairCov hp hp3 z hy
    obtain ⟨k, rfl⟩ := CircBunAtt.kRot_surjective ψ
    rw [lamOf_mk, liftB_mk, rotB_mk, mem_Bzero_iff hH.band hH.her_in, suppF_lamRep hD hp3]
    intro hC
    obtain ⟨x, hxb, hxf, hximg⟩ := exists_tup hD hp3 hH.band z (soCast g)
    refine (hH.cond.fail x hxb hxf).mpr ⟨soCast g * kS k * M.R, fun e => ?_⟩
      (hximg ▸ hH.in_fail _ hC)
    have hmem : rot 3 (soCast g * kS k * M.R) (X e) ∈ univ.image x := by
      rw [hximg, hψ, rot_mul_apply, rot_mul_apply]
      exact mem_image_of_mem _ (kS_mem_liftSet k (M.rot_mem e))
    obtain ⟨i, -, hi⟩ := mem_image.mp hmem
    exact ⟨i, hi⟩

omit [DecidableEq ι] in
/-- **`Λ` is injective on `M_p ∖ M⁰_p`.** -/
theorem lamOf_injOn [NeZero p] (hp : Odd p) (hp5 : 5 ≤ p) : InjOn (lamOf hD) (M0 p)ᶜ := by
  have hp3 : 3 ≤ p := by omega
  have ha0 : 0 < aP p := aP_pos (by omega)
  have ha1 : aP p < 1 := by linarith [aP_lt_half (p := p) (by omega)]
  intro y hy y' hy' h
  induction y using Bun.ind with
  | h g t =>
  induction y' using Bun.ind with
  | h g' t' =>
  induction t using BLaw.ind with
  | h z =>
  induction t' using BLaw.ind with
  | h z' =>
    have hz := (not_congr (mem_M0_iff hp3 g z)).mp hy
    have hz' := (not_congr (mem_M0_iff hp3 g' z')).mp hy'
    obtain ⟨ψ, hψ⟩ := suppF_eq_poly_of_not_noPairCov hp hp3 z hz
    have hsupp : (liftSet (aP p) (suppF z.1.1 z.1.2)).image (rot 3 (soCast g)) =
        (liftSet (aP p) (suppF z'.1.1 z'.1.2)).image (rot 3 (soCast g')) := by
      have h' := h
      rw [lamOf_mk, lamOf_mk, liftB_mk, liftB_mk, rotB_mk, rotB_mk, BLaw.mk_eq_mk_iff] at h'
      rw [← suppF_lamRep hD hp3, ← suppF_lamRep hD hp3]
      exact suppF_eq_of_lawKey_eq h'
    set S := suppF z.1.1 z.1.2
    set S' := suppF z'.1.1 z'.1.2
    set G := soCast g
    set G' := soCast g'
    -- the rotation `g⁻¹ g'` fixes the pole
    have hv : rot 3 G⁻¹ (rot 3 G' apexPt) ∈ liftSet (aP p) S := by
      have : rot 3 G' apexPt ∈ (liftSet (aP p) S).image (rot 3 G) := by
        rw [hsupp]; exact mem_image_of_mem _ apexPt_mem_liftSet
      obtain ⟨u, hu, hue⟩ := mem_image.mp this
      rw [← hue, rot_inv_apply]; exact hu
    have hfix : rot 3 G⁻¹ (rot 3 G' apexPt) = apexPt := by
      refine eq_apexPt_of_tight ha0 ha1 (hψ ▸ exists_partner_poly (by omega) ψ) hv
        fun w hw hwv => ?_
      have : rot 3 G w ∈ (liftSet (aP p) S').image (rot 3 G') := by
        rw [← hsupp]; exact mem_image_of_mem _ hw
      obtain ⟨w'', hw'', hwe⟩ := mem_image.mp this
      have hw''a : w'' ≠ apexPt := by
        rintro rfl
        refine hwv ?_
        rw [hwe, rot_inv_apply]
      rcases mem_liftSet.mp hw'' with h0 | ⟨y'', -, rfl⟩
      · exact absurd h0 hw''a
      · rw [← inner_rot G, rot_apply_inv, ← hwe, inner_rot, inner_apexPt_ringPt]
    have hK : g⁻¹ * g' ∈ K := by
      rw [mem_K_iff]
      change rot 3 (G⁻¹ * G') apexPt = apexPt
      rw [rot_mul_apply]; exact hfix
    let κ : K := ⟨g⁻¹ * g', hK⟩
    have hL : liftB hD (aPt p, BLaw.mk z) = liftB hD (aPt p, κ • BLaw.mk z') := by
      rw [liftB_kSmul]
      have h2 : rotB (soCast g) (liftB hD (aPt p, BLaw.mk z)) =
          rotB (soCast g) (rotB (kS κ) (liftB hD (aPt p, BLaw.mk z'))) := by
        rw [← rotB_mul]
        exact h.trans (congrArg (fun G'' => rotB G'' (liftB hD (aPt p, BLaw.mk z')))
          (show soCast g' = soCast g * kS κ by
            change g' = g * (g⁻¹ * g'); rw [mul_inv_cancel_left]))
      have h3 := congrArg (rotB (soCast g)⁻¹) h2
      rwa [← rotB_mul, ← rotB_mul, inv_mul_cancel, rotB_one, rotB_one] at h3
    have ht := liftB_injective hD (aPt p) hL
    rw [ht, ← Bun.mk_smul]
    change Bun.mk (g * (g⁻¹ * g')) _ = _
    rw [mul_inv_cancel_left]

/-- **`Λ` is onto the complement of `B⁰`.** -/
theorem lamOf_cover [NeZero p] (hp3 : 3 ≤ p) (hH : RelHyp p α' Camb Cin Cfail X)
    (M : LiftModel p (aP p) X) :
    ∀ μ, μ ∉ Bzero α' Camb Cin (p + 1) → ∃ y, lamOf hD y = μ := by
  have ha0 : 0 < aP p := aP_pos (by omega)
  have ha1 : aP p < 1 := by linarith [aP_lt_half (p := p) (by omega)]
  have hsq : aP p ^ 2 < 1 := by nlinarith
  set a := aP p
  intro μ hμ
  induction μ using BLaw.ind with
  | h w =>
  rw [mem_Bzero_iff hH.band hH.her_in] at hμ
  have hnf := hH.fail _ (hH.her_amb _ _ (suppF_subset_image _ _) w.2.2.1) hμ
  let zc : TLab 3 (p + 1) α' :=
    ⟨(cleanX (forgetLab w), w.1.2), cleanX_mem (C := fun _ => True) hH.band (forgetLab w) trivial⟩
  have himg : univ.image zc.1.1 = suppF w.1.1 w.1.2 := image_cleanX (forgetLab w)
  obtain ⟨G, w'', hGw, hcov⟩ := exists_bad_rep hH.band hH.cond zc (by rw [himg]; exact hnf)
  -- the balancing weights of `X`, read through the model
  have hbal := wt_isBal hH.inj w''
  set W : Fin (p + 1) → ℝ := fun i => wt w'' (M.σ i) with hWdef
  have hsum1 : ∑ i, W i = 1 := by
    rw [hWdef, Equiv.sum_comp M.σ (wt w'')]; exact hbal.2.2.1
  have hsumv : ∑ i, W i • liftTup a M.y i = 0 := by
    have : ∑ i, W i • liftTup a M.y i = rot 3 M.R (∑ e, wt w'' e • X e) := by
      rw [map_sum, ← Equiv.sum_comp M.σ]
      exact sum_congr rfl fun i _ => by rw [map_smul, M.rot_apply]
    rw [this, hbal.2.2.2, map_zero]
  rw [Fin.sum_univ_succ] at hsum1 hsumv
  simp only [liftTup_zero, liftTup_succ] at hsumv
  have hc0 := congrArg (fun v : Eu 3 => v 0) hsumv
  have hc1 := congrArg (fun v : Eu 3 => v 1) hsumv
  have hc2 := congrArg (fun v : Eu 3 => v 2) hsumv
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, sum_smul_apply, PiLp.zero_apply,
    apexPt_zero, apexPt_one, apexPt_two, ringPt_zero, ringPt_one, ringPt_two] at hc0 hc1 hc2
  have hs : √(1 - a ^ 2) ≠ 0 := by rw [Real.sqrt_ne_zero']; linarith
  have hS : ∑ j : Fin p, W j.succ = 1 / (1 + a) := by
    rw [eq_div_iff (by linarith)]
    have : ∑ j : Fin p, W j.succ * -a = -a * ∑ j : Fin p, W j.succ := by
      rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
    rw [this] at hc0
    linarith
  have hW0 : W 0 = a / (1 + a) := by
    have : W 0 = 1 - 1 / (1 + a) := by linarith
    rw [this]; field_simp; ring
  have hk : ∀ k : Fin 2, ∑ j : Fin p, W j.succ * M.y j k = 0 := by
    intro k
    fin_cases k
    · have : √(1 - a ^ 2) * ∑ j : Fin p, W j.succ * M.y j 0 = 0 := by
        rw [mul_sum]; simp only [mul_zero, zero_add] at hc1; rw [← hc1]
        exact sum_congr rfl fun j _ => by ring
      exact (mul_eq_zero.mp this).resolve_left hs
    · have : √(1 - a ^ 2) * ∑ j : Fin p, W j.succ * M.y j 1 = 0 := by
        rw [mul_sum]; simp only [mul_zero, zero_add] at hc2; rw [← hc2]
        exact sum_congr rfl fun j _ => by ring
      exact (mul_eq_zero.mp this).resolve_left hs
  -- the circle law
  set q : Fin p → ℝ := fun j => (1 + a) * W j.succ with hqdef
  have hq : IsBal M.y univ q := by
    refine ⟨fun j => mul_nonneg (by linarith) (hbal.1 _), fun j hj => absurd (mem_univ j) hj,
      ?_, ?_⟩
    · rw [hqdef, ← mul_sum, hS]; field_simp
    · refine eu2_ext' ?_ ?_
      · rw [sum_smul_apply, PiLp.zero_apply, hqdef]
        simp only [mul_assoc, ← mul_sum, hk 0, mul_zero]
      · rw [sum_smul_apply, PiLp.zero_apply, hqdef]
        simp only [mul_assoc, ← mul_sum, hk 1, mul_zero]
  let t : TLab 2 p (-cos (uP p)) := ⟨(M.y, q), M.band, trivial, hq⟩
  refine ⟨Bun.mk (soBack (G * M.R⁻¹)) (BLaw.mk t), ?_⟩
  rw [lamOf_mk, liftB_mk, rotB_mk, BLaw.mk_eq_mk_iff]
  have hrhs : lawKey w.1 = lawKey (fun i => rot 3 G (fx w'' i), fp w'') := by
    change lawKey (forgetLab w).1 = _
    rw [← lawKey_cleanX (forgetLab w)]
    change lawKey zc.1 = _
    rw [← hGw]; rfl
  rw [hrhs]
  have hx : (fun i => rot 3 (G * M.R⁻¹) (liftTup a M.y i)) = fun i => rot 3 G (X (M.σ i)) := by
    funext i
    rw [← M.rot_apply, rot_mul_apply, rot_inv_apply]
  change lawKey (fun i => rot 3 (G * M.R⁻¹) (liftTup a M.y i), liftW a q) = _
  rw [hx]
  have hXinj : Function.Injective fun i => rot 3 G (X (M.σ i)) :=
    fun i j hij => M.σ.injective (hH.inj ((rot 3 G).injective hij))
  have hfx : univ.image (fx w'') = univ.image X := image_fx_eq w'' hcov
  have hfxinj : Function.Injective (fx w'') := by
    have hc : (univ.image (fx w'')).card = (univ : Finset (Fin (p + 1))).card := by
      rw [hfx, card_image_of_injective _ hH.inj, card_univ, card_univ,
        Fintype.card_congr M.σ.symm]
    intro i j hij
    exact (card_image_iff.mp hc) (mem_univ i) (mem_univ j) hij
  refine lawKey_eq_of_mass _ _ hXinj (fun i j hij => hfxinj ((rot 3 G).injective hij)) ?_ ?_
  · change univ.image ((rot 3 G) ∘ (X ∘ M.σ)) = univ.image ((rot 3 G) ∘ fx w'')
    rw [← Finset.image_image, ← Finset.image_image (f := fx w''), hfx, ← Finset.image_image,
      Finset.image_univ_equiv]
  · intro v hv
    obtain ⟨i, -, rfl⟩ := mem_image.mp hv
    rw [mass_of_injective hXinj, mass_rot]
    change liftW a q i = wt w'' (M.σ i)
    cases i using Fin.cases with
    | zero => rw [liftW_zero, ← hW0]
    | succ j =>
      rw [liftW_succ, hqdef]
      change (1 + a) * W j.succ / (1 + a) = W j.succ
      field_simp

/-! ## The relative isomorphism -/

/-- **Theorem `thm:marked`, relative form.** The marked lift `Λ` induces isomorphisms
`Hₙ(M_p, M⁰_p) ≅ Hₙ(B'^{C_amb}_{p+1}(α'), B⁰)` in every degree (any subset `Q'` equal to `B⁰`). -/
theorem isIso_lamOf [NeZero p] (hp : Odd p) (hp5 : 5 ≤ p) (hH : RelHyp p α' Camb Cin Cfail X)
    (M : LiftModel p (aP p) X) {Q' : Set (BLaw 3 (p + 1) α' Camb)}
    (hQ' : Bzero α' Camb Cin (p + 1) = Q') (hmaps : MapsTo (lamOf hD) (M0 p) Q')
    (R : ModuleCat.{0} ℤ) (n : ℕ) :
    IsIso (TopPair.singularHomologyMap (TopPair.ofSubsetMap
      (Y := TopCat.of (BLaw 3 (p + 1) α' Camb)) (TopCat.ofHom (lamOf hD)) hmaps) R n) := by
  subst hQ'
  have hp3 : 3 ≤ p := by omega
  have := CircBunAtt.compactSpace_cDisk hp hp3
  have := compactSpace_bLaw hH.band hH.amb.cClosed
  exact isIso_rel_of_attach (CircBunAtt.cGrp p) (CircBunAtt.cRep p) (CircBunAtt.cRep_gauge p)
    (isDiskGauge_pGauge polyM_injective (attData_polyM hp hp3).intPt)
    (attBun (CircBunAtt.cGrp p) (CircBunAtt.cRep p) (CircBunAtt.cRep_gauge p)
      (CircBunAtt.cGrp_le_K p) (CircBunAtt.phiC hp hp3) (CircBunAtt.phiC_smul hp hp3))
    (CircBunAtt.isAttachment_circ hp hp3) (lamOf hD) (isClosed_Bzero hH.band hH.inn.cClosed)
    hmaps (lamOf_not_mem hD hp hp3 hH M) (lamOf_injOn hD hp hp5) (lamOf_cover hD hp3 hH M) R n

end SphericalRips.MarkRel
