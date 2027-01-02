import SphericalRips.RipsMarkLiftBun
import SphericalRips.RipsCircLawEquiv
import SphericalRips.RipsS2HomLow

/-!
# The circle attachment as an attachment of associated bundles

Manuscript, Proposition `prop:circle`(1) and Section `sec:marked`. For odd `p ≥ 3` and `N = p`
labels, the circle law space `T = C_p(u_p)` is obtained from `T' = C^{(p)}_p(u_p)` by attaching
the polygon bundle `SO(2) ×_{C_p} P°_p` (Lemma `lem:attach`). In terms of the rotations `K`
about the pole of `S²`, this is a `K`-equivariant attachment of the disk `P°_p` along
`φ(v) = [1, v] ↦ law`, with the rotation group `C_p ⊆ K` of the regular `p`-gon acting on
`P°_p` by relabeling. With more than `p` labels the interior of the split-weight bundle also
contains split laws, which are not values of `φ`; there the attachment holds only up to
homotopy (`SphericalRips.CircLaw.circle_attach_hequiv`). The associated bundles
`SO(3) ×_K (−)` then carry the attachment `SO(3) ×_K T = SO(3) ×_K T' ∪ SO(3) ×_{C_p} P°_p`
(`SphericalRips.MarkLift.isAttachment_bun`).

* `circRot_surjective`, `kRot_surjective`, `eq_one_of_rot_circRot`: the rotations of the plane
  are the rotations about the pole, and only the identity fixes a unit vector.
* `cGrp p`: the group `C_p ⊆ K ⊆ SO(3)`; `cRep`: its action on the direction plane of `P°_p`;
  `card_cGrp_dvd`: `|C_p|` divides `p` (it acts freely on the vertices); `odd_card_cGrp`.
* `lawD_unsplit_merge`: with exactly one label per point available (`N = |X|`), a split-weight
  pair with no vanishing weight has the law of its unsplit form.
* `lawD_injOn`: the law map is injective off the boundary `S_N` (the interior of `lem:attach`).
* `phiC`: the law of the unsplit fibre point, `P°_p → C_p(u_p)`.
* **`isAttachment_circ`**: `SO(3) ×_K C_p(u_p)` is obtained from the image of
  `SO(3) ×_K C^{(p)}_p(u_p)` by attaching `SO(3) ×_{C_p} (P°_p, ∂P°_p)` through
  `[g, v] ↦ [g, φ v]`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Topology Finset Real

namespace SphericalRips.CircBunAtt

open SphericalRips.Law SphericalRips.Attach SphericalRips.CircLaw SphericalRips.AttHom
  SphericalRips.MarkLift
open SphericalRips.ModelHom (K SO3 Bun angle toK angle_toK toK_angle)

/-! ## Rotations of the plane -/

section Plane

/-- **Every rotation of the plane is a `circRot`.** -/
theorem circRot_surjective : Function.Surjective circRot := by
  rintro ⟨M, hM⟩
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff] at hM
  obtain ⟨hO, hdet⟩ := hM
  have h00 := congrFun (congrFun hO 0) 0
  have h01 := congrFun (congrFun hO 0) 1
  have h11 := congrFun (congrFun hO 1) 1
  simp [Matrix.mul_apply, Fin.sum_univ_succ] at h00 h01 h11
  rw [Matrix.det_fin_two] at hdet
  have hda : M 1 1 = M 0 0 := by nlinarith [sq_nonneg (M 1 1 - M 0 0), sq_nonneg (M 0 1 + M 1 0)]
  have hbc : M 0 1 = -M 1 0 := by
    nlinarith [sq_nonneg (M 1 1 - M 0 0), sq_nonneg (M 0 1 + M 1 0)]
  have hn : ‖((M 0 0 : ℂ) + (M 1 0 : ℂ) * Complex.I)‖ = 1 := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
      Complex.mul_im, zero_add]
    rw [Real.sqrt_eq_one]
    have : M 1 0 ^ 2 = M 0 1 ^ 2 := by rw [hbc]; ring
    nlinarith
  refine ⟨⟨_, mem_sphere_zero_iff_norm.mpr hn⟩, Subtype.ext ?_⟩
  change circMat _ = M
  ext i j
  fin_cases i <;> fin_cases j <;> simp [circMat, hda, hbc]

theorem kRot_surjective : Function.Surjective kRot := by
  intro g
  obtain ⟨z, rfl⟩ := circRot_surjective g
  exact ⟨toK z, by simp [kRot]⟩

/-- **Only the identity rotation fixes a unit vector of the plane.** -/
theorem eq_one_of_rot_circRot (z : Circle) {v : Eu 2} (hv : ‖v‖ = 1)
    (h : rot 2 (circRot z) v = v) : z = 1 := by
  rw [rot_circRot_apply] at h
  have h0 := congrFun (congrArg (fun w : Eu 2 => (w : Fin 2 → ℝ)) h) 0
  have h1 := congrFun (congrArg (fun w : Eu 2 => (w : Fin 2 → ℝ)) h) 1
  simp at h0 h1
  have hv2 : v 0 ^ 2 + v 1 ^ 2 = 1 := by
    have := hv
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_two] at this
    simpa using this
  have hre' : ((z : ℂ).re - 1) * (v 0 ^ 2 + v 1 ^ 2) = 0 := by
    linear_combination v 0 * h0 + v 1 * h1
  have him' : (z : ℂ).im * (v 0 ^ 2 + v 1 ^ 2) = 0 := by
    linear_combination -v 1 * h0 + v 0 * h1
  rw [hv2, mul_one] at hre' him'
  have hre : (z : ℂ).re = 1 := by linarith
  exact Circle.ext (Complex.ext (by simpa using hre) (by simpa using him'))

theorem eq_one_of_rot_kRot (k : K) {v : Eu 2} (hv : ‖v‖ = 1) (h : rot 2 (kRot k) v = v) :
    k = 1 := by
  have := eq_one_of_rot_circRot (angle k) hv h
  rw [← toK_angle k, this, map_one]

end Plane

/-! ## Free actions -/

/-- **A group acting freely on a finite set has order dividing its size.** -/
theorem card_dvd_of_free {G α : Type*} [Group G] [Finite G] [Finite α] (σ : G →* Equiv.Perm α)
    (hfree : ∀ g a, σ g a = a → g = 1) : Nat.card G ∣ Nat.card α := by
  classical
  let _ : MulAction G α := MulAction.compHom α σ
  have hst : ∀ a : α, MulAction.stabilizer G a = ⊥ := fun a =>
    (Subgroup.eq_bot_iff_forall _).2 fun g hg => hfree g a hg
  have : Fintype (MulAction.orbitRel.Quotient G α) := Fintype.ofFinite _
  rw [Nat.card_congr (MulAction.selfEquivSigmaOrbitsQuotientStabilizer G α), Nat.card_sigma]
  refine Finset.dvd_sum fun ω _ => ?_
  change _ ∣ (MulAction.stabilizer G ω.out).index
  rw [hst, Subgroup.index_bot]

/-! ## The rotation group of the regular polygon -/

section Group

variable (p : ℕ) [NeZero p]

/-- **The rotation group `C_p ⊆ K ⊆ SO(3)` of the regular `p`-gon**: the rotations about the
pole whose rotation of the plane is a symmetry of the polygon. -/
def cGrp : Subgroup SO3 := ((attGrp (polyM p)).comap kRot).map K.subtype

theorem cGrp_le_K : cGrp p ≤ K := by
  rintro _ ⟨k, -, rfl⟩
  exact k.2

theorem toKOf_one : toKOf (cGrp p) (cGrp_le_K p) 1 = 1 := rfl

theorem toKOf_mul (a b : cGrp p) :
    toKOf (cGrp p) (cGrp_le_K p) (a * b) =
      toKOf (cGrp p) (cGrp_le_K p) a * toKOf (cGrp p) (cGrp_le_K p) b := rfl

theorem kRot_toKOf_mem (h : cGrp p) :
    kRot (toKOf (cGrp p) (cGrp_le_K p) h) ∈ attGrp (polyM p) := by
  obtain ⟨k, hk, hkh⟩ := h.2
  have : toKOf (cGrp p) (cGrp_le_K p) h = k := Subtype.ext hkh.symm
  rw [this]
  exact hk

theorem mem_cGrp {k : K} (hk : kRot k ∈ attGrp (polyM p)) : (k : SO3) ∈ cGrp p :=
  ⟨k, hk, rfl⟩

/-- `C_p → G⁺_X`, `h ↦ kRot h` (the rotation of the plane). -/
def cHom : cGrp p →* attGrp (polyM p) where
  toFun h := ⟨kRot (toKOf (cGrp p) (cGrp_le_K p) h), kRot_toKOf_mem p h⟩
  map_one' := Subtype.ext (show kRot (toKOf (cGrp p) (cGrp_le_K p) 1) = 1 by
    rw [toKOf_one, map_one])
  map_mul' a b := Subtype.ext (show kRot (toKOf (cGrp p) (cGrp_le_K p) (a * b)) =
      kRot (toKOf (cGrp p) (cGrp_le_K p) a) * kRot (toKOf (cGrp p) (cGrp_le_K p) b) by
    rw [toKOf_mul, map_mul])

theorem coe_cHom (h : cGrp p) :
    ((cHom p h : attGrp (polyM p)) : SOg 2) = kRot (toKOf (cGrp p) (cGrp_le_K p) h) := rfl

/-- **The action of `C_p` on the direction plane of `P°_p`**, by relabeling. -/
def cRep : cGrp p →* (plane (polyM p) ≃L[ℝ] plane (polyM p)) :=
  (pRep polyM_injective).comp (cHom p)

theorem cRep_gauge (h : cGrp p) (v : plane (polyM p)) :
    pGauge polyM_injective (cRep p h v) = pGauge polyM_injective v :=
  pGauge_pRep _ _ v

/-- The permutation of the vertices of the polygon by `C_p`. -/
def cPerm : cGrp p →* Equiv.Perm (ZMod p) := (attPerm polyM_injective).comp (cHom p)

/-- **`C_p` acts freely on the vertices.** -/
theorem cPerm_free (h : cGrp p) (e : ZMod p) (he : cPerm p h e = e) : h = 1 := by
  have hr := rot_attPerm polyM_injective (cHom p h) e
  change rot 2 (kRot (toKOf (cGrp p) (cGrp_le_K p) h)) (polyM p e) = polyM p (cPerm p h e) at hr
  rw [he] at hr
  have h1 := eq_one_of_rot_kRot _ (polyM_unit e) hr
  exact Subtype.ext (show (h : SO3) = ((1 : K) : SO3) from congrArg Subtype.val h1)

theorem cPerm_injective (e : ZMod p) : Function.Injective fun h : cGrp p => cPerm p h e := by
  intro a b hab
  have hab' : cPerm p a e = cPerm p b e := hab
  have : cPerm p (b⁻¹ * a) e = e := by
    rw [map_mul, Equiv.Perm.mul_apply, hab', map_inv, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
  exact (inv_mul_eq_one.mp (cPerm_free p _ e this)).symm

instance : Finite (cGrp p) := Finite.of_injective _ (cPerm_injective p 0)

/-- `|C_p|` divides `p`. -/
theorem card_cGrp_dvd : Nat.card (cGrp p) ∣ p := by
  have := card_dvd_of_free (cPerm p) (cPerm_free p)
  rwa [Nat.card_zmod] at this

/-- **`C_p` has odd order** for odd `p`. -/
theorem odd_card_cGrp (hp : Odd p) : Odd (Nat.card (cGrp p)) :=
  Odd.of_dvd_nat hp (card_cGrp_dvd p)

end Group

/-! ## The law map on the interior of the split-weight bundle -/

section Law

variable {m N : ℕ} {α : ℝ} {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Eu m}

/-- With at most one label per point of `X` available and no vanishing merged weight, the labels
of a fibre point correspond to the points of `X`. -/
theorem sum_fib_eq_wt (hX : Function.Injective X) (hN : N ≤ Fintype.card ι) (w : Fib X N α)
    (hw : ∀ e, wt w e ≠ 0) (g : SOg m) (f : Eu m × ℝ → ℝ) :
    ∑ i, fp w i * f (rot m g (fx w i), fp w i) = ∑ e, wt w e * f (rot m g (X e), wt w e) := by
  classical
  have hw2 : ∀ i, ∃ e, X e = fx w i := w.2
  choose σ hσ using hw2
  have hfx : ∀ i e, fx w i = X e ↔ σ i = e := fun i e => by rw [← hσ i]; exact hX.eq_iff
  have hsurj : Function.Surjective σ := by
    intro e
    by_contra hne
    push Not at hne
    refine hw e ?_
    unfold wt mass
    exact Finset.sum_eq_zero fun i _ =>
      ite_eq_right_iff.2 fun h => absurd ((hfx i e).1 h) (hne i)
  have hbij : Function.Bijective σ := by
    refine (Fintype.bijective_iff_surjective_and_card σ).2 ⟨hsurj, ?_⟩
    have := Fintype.card_le_of_surjective σ hsurj
    rw [Fintype.card_fin] at this ⊢
    omega
  have hwt : ∀ i, wt w (σ i) = fp w i := by
    intro i
    unfold wt mass
    rw [Finset.sum_eq_single i]
    · exact ite_eq_left_iff.2 fun h => absurd ((hfx i _).2 rfl) h
    · intro j _ hj
      exact ite_eq_right_iff.2 fun h => absurd (hbij.1 ((hfx j _).1 h)) hj
    · simp
  rw [← (Equiv.ofBijective σ hbij).sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Equiv.ofBijective_apply, hwt, hσ]

variable (D : AttData m α X)

/-- **Unsplitting after merging keeps the law** when there are exactly as many labels as points
of `X` and no merged weight vanishes. -/
theorem lawD_unsplit_merge (hN : Fintype.card ι ≤ N) (hN' : N ≤ Fintype.card ι)
    (q : SOg m × Fib X N α) (hq : ∀ e, wt q.2 e ≠ 0) :
    lawD X N α (unsplit hN D (merge D (dMk q))) = lawD X N α (dMk q) := by
  rw [merge_dMk, unsplit_attMk, lawD_dMk, lawD_dMk]
  refine BLaw.mk_eq_mk_iff.mpr (lawKey_eq_of_lawFun_eq fun f => ?_)
  have h1 := sum_unsplitTot hN D q.1 ((q.1, mergeDisk D q.2) : SOg m × Disk (pGauge D.inj)) f
  refine h1.trans ?_
  refine (Eq.trans ?_ (sum_fib_eq_wt D.inj hN' q.2 hq q.1 f).symm)
  refine Finset.sum_congr rfl fun e _ => ?_
  have : uVec D ((q.1, mergeDisk D q.2) : SOg m × Disk (pGauge D.inj)) e = wt q.2 e := by
    simp [uVec, mergeDisk]
  rw [this]

/-- **The law map is injective off the boundary `S_N`.** -/
theorem lawD_injOn {d d' : DN X N α} (hd : d ∉ SN D N) (hd' : d' ∉ SN D N)
    (h : lawD X N α d = lawD X N α d') : d = d' := by
  induction d using DN.ind with
  | h q =>
  induction d' using DN.ind with
  | h q' =>
    rw [dMk_mem_SN_iff] at hd hd'
    push Not at hd hd'
    rw [lawD_dMk, lawD_dMk] at h
    have hk := BLaw.mk_eq_mk_iff.mp h
    refine dMk_eq_iff.mpr (Prod.ext ?_ hk)
    have e1 := suppF_eq_copy q.1 q.2 hd
    have e2 := suppF_eq_copy q'.1 q'.2 hd'
    refine QuotientGroup.eq.mpr (mem_attGrp_of_range_eq ?_)
    rw [← e1, ← e2]
    exact congrArg (fun S : Finset (Eu m) => (S : Set (Eu m))) (suppF_eq_of_lawKey_eq hk)

variable {C : Finset (Eu m) → Prop} (hα : BandParam m α) (hc : AttCond C X α)

include hα hc in
/-- **Laws with property `C` come from the boundary `S_N`** (`C` hereditary). -/
theorem mem_SN_of_lawD_mem (hCh : Hereditary C) (d : DN X N α)
    (h : lawD X N α d ∈ Set.range (forgetC : BLaw m N α C → TLaw m N α)) : d ∈ SN D N := by
  induction d using DN.ind with
  | h q =>
    obtain ⟨c, hc'⟩ := h
    induction c using BLaw.ind with
    | h zc =>
      rw [mem_SN_iff_cond hα D hc]
      rw [forgetC_mk, lawD_dMk] at hc'
      have hs := suppF_eq_of_lawKey_eq (BLaw.mk_eq_mk_iff.mp hc')
      change C (suppF (rotLab q.1 q.2.1).1.1 (rotLab q.1 q.2.1).1.2)
      rw [← hs]
      exact hCh _ _ (suppF_subset_image _ _) zc.2.2.1

end Law

/-! ## The circle attachment -/

section Circle

variable {p : ℕ} [NeZero p] (hp : Odd p) (hp3 : 3 ≤ p)

/-- The fibre point `[1, v]` of `D°_p = SO(2) ×_{C_p} P°_p`. -/
def oneMk : C(Disk (pGauge (polyM_injective (p := p))), DStar (polyM_injective (p := p))) :=
  (attMkC polyM_injective).comp
    ⟨fun v => ((1 : SOg 2), v), continuous_const.prodMk continuous_id⟩

/-- **The law of the unsplit fibre point**, `φ : P°_p → C_p(u_p)`, `v ↦ law [1, v]`
(`p` labels). -/
def phiC : C(Disk (pGauge (polyM_injective (p := p))), TLaw 2 p (-cos (uP p))) :=
  (lawD (polyM p) p (-cos (uP p))).comp
    ((unsplit (card_zmod_le le_rfl) (attData_polyM hp hp3)).comp oneMk)

theorem phiC_apply (v : Disk (pGauge (polyM_injective (p := p)))) :
    phiC hp hp3 v = lawD (polyM p) p (-cos (uP p)) (unsplit (card_zmod_le le_rfl)
      (attData_polyM hp hp3) (attMk _ _ _ (((1 : SOg 2), v) : SOg 2 × Disk _))) := rfl

theorem rotB_phiC (g : SOg 2) (v : Disk (pGauge (polyM_injective (p := p)))) :
    rotB g (phiC hp hp3 v) = lawD (polyM p) p (-cos (uP p)) (unsplit (card_zmod_le le_rfl)
      (attData_polyM hp hp3) (attMk _ _ _ ((g, v) : SOg 2 × Disk _))) := by
  have e : ((g * (1 : SOg 2), v) : SOg 2 × Disk (pGauge (polyM_injective (p := p)))) = (g, v) := by
    rw [mul_one]
  rw [phiC_apply, ← lawD_dRot, ← unsplit_attLeft, attLeft_attMk]
  exact congrArg (fun x => lawD (polyM p) p (-cos (uP p)) (unsplit (card_zmod_le le_rfl)
    (attData_polyM hp hp3) (attMk _ _ _ x))) e

theorem unsplit_notMem_SN (g : SOg 2) (v : Disk (pGauge (polyM_injective (p := p))))
    (hv : pGauge polyM_injective v.1 ≠ 1) :
    unsplit (card_zmod_le le_rfl) (attData_polyM hp hp3)
      (attMk _ _ _ ((g, v) : SOg 2 × Disk _)) ∉ SN (attData_polyM hp hp3) p := by
  intro h
  change merge _ (unsplit _ _ _) ∈ SStar _ at h
  rw [merge_unsplit] at h
  exact hv h

/-- **`φ` is `C_p`-equivariant.** -/
theorem phiC_smul (h : cGrp p) (v : Disk (pGauge (polyM_injective (p := p)))) :
    phiC hp hp3 (linMap (cRep p h) (cRep_gauge p h) v) =
      toKOf (cGrp p) (cGrp_le_K p) h • phiC hp hp3 v := by
  rw [kSmul_def, rotB_phiC, phiC_apply]
  have key : attMk (attGrp (polyM p)) (pRep polyM_injective) (pGauge_pRep polyM_injective)
      (((1 : SOg 2), linMap (cRep p h) (cRep_gauge p h) v) : SOg 2 × Disk _) =
      attMk _ _ _ ((kRot (toKOf (cGrp p) (cGrp_le_K p) h), v) : SOg 2 × Disk _) := by
    refine Eq.trans ?_ (attMk_smul _ _ _ (cHom p h)
      (((kRot (toKOf (cGrp p) (cGrp_le_K p) h), v) : SOg 2 × Disk _) : AttTot _ _ _))
    congr 1
    refine Eq.trans ?_ (AttHom.smul_def _ _ _ (cHom p h) _).symm
    exact Prod.ext (mul_inv_cancel (kRot (toKOf (cGrp p) (cGrp_le_K p) h))).symm rfl
  exact congrArg (fun x => lawD (polyM p) p (-cos (uP p)) (unsplit (card_zmod_le le_rfl)
    (attData_polyM hp hp3) x)) key

/-- **The boundary of `P°_p` goes to `C^{(p)}_p(u_p)`.** -/
theorem phiC_mem (v : Disk (pGauge (polyM_injective (p := p))))
    (hv : pGauge polyM_injective v.1 = 1) :
    phiC hp hp3 v ∈ Set.range (forgetC : BLaw 2 p (-cos (uP p)) (NoPairCov p) → _) := by
  have hy : oneMk v ∈ SStar (attData_polyM hp hp3).inj := hv
  exact lawD_mem_range (bandParam_circ hp3) (attData_polyM hp hp3) (attCond_polyM hp hp3)
    ⟨_, unsplit_mem_SN (attData_polyM hp hp3) (card_zmod_le le_rfl) hy⟩

/-- **The interior of `P°_p` goes off `C^{(p)}_p(u_p)`.** -/
theorem phiC_notMem (v : Disk (pGauge (polyM_injective (p := p))))
    (hv : pGauge polyM_injective v.1 ≠ 1) :
    phiC hp hp3 v ∉ Set.range (forgetC : BLaw 2 p (-cos (uP p)) (NoPairCov p) → _) := fun h =>
  unsplit_notMem_SN hp hp3 1 v hv (mem_SN_of_lawD_mem (attData_polyM hp hp3) (bandParam_circ hp3)
    (attCond_polyM hp hp3) (hereditary_noPairCov p) _ h)

/-- **`φ` is injective on the interior modulo `C_p`**, for the whole group `K`. -/
theorem phiC_inj (v v' : Disk (pGauge (polyM_injective (p := p)))) (k : K)
    (hv : pGauge polyM_injective v.1 ≠ 1) (hv' : pGauge polyM_injective v'.1 ≠ 1)
    (h : k • phiC hp hp3 v' = phiC hp hp3 v) :
    ∃ h' : cGrp p, toKOf (cGrp p) (cGrp_le_K p) h' = k ∧
      v = linMap (cRep p h') (cRep_gauge p h') v' := by
  rw [kSmul_def, rotB_phiC, phiC_apply] at h
  have hd := lawD_injOn (attData_polyM hp hp3) (unsplit_notMem_SN hp hp3 _ v' hv')
    (unsplit_notMem_SN hp hp3 _ v hv) h
  have hm := congrArg (merge (attData_polyM hp hp3)) hd
  rw [merge_unsplit, merge_unsplit] at hm
  obtain ⟨a, ha⟩ := MulAction.orbitRel_apply.mp (Quotient.exact hm)
  have ha2 : (((1 : SOg 2) * ((a : attGrp (polyM p)) : SOg 2)⁻¹,
      linMap (pRep polyM_injective a) (pGauge_pRep polyM_injective a) v) : SOg 2 × Disk _) =
      ((kRot k, v') : SOg 2 × Disk _) := ha
  have h1 : (1 : SOg 2) * ((a : attGrp (polyM p)) : SOg 2)⁻¹ = kRot k := congrArg Prod.fst ha2
  have h2 : linMap (pRep polyM_injective a) (pGauge_pRep polyM_injective a) v = v' :=
    congrArg Prod.snd ha2
  have hk : kRot k ∈ attGrp (polyM p) := by
    rw [← h1, one_mul]
    exact (attGrp (polyM p)).inv_mem a.2
  refine ⟨⟨k, mem_cGrp p hk⟩, rfl, ?_⟩
  have hc : cHom p ⟨k, mem_cGrp p hk⟩ = a⁻¹ := Subtype.ext (by
    show kRot k = ((a⁻¹ : attGrp (polyM p)) : SOg 2)
    rw [← h1, one_mul, Subgroup.coe_inv])
  apply Subtype.ext
  change (v : plane (polyM p)) = pRep polyM_injective (cHom p ⟨k, mem_cGrp p hk⟩) v'.1
  rw [hc, ← h2]
  change (v : plane (polyM p)) = pRep polyM_injective a⁻¹ (pRep polyM_injective a v.1)
  rw [map_inv]
  exact ((pRep polyM_injective a).symm_apply_apply _).symm

/-- **Every law off `C^{(p)}_p(u_p)` is a rotated value of `φ`.** -/
theorem phiC_cover (t : TLaw 2 p (-cos (uP p)))
    (ht : t ∉ Set.range (forgetC : BLaw 2 p (-cos (uP p)) (NoPairCov p) → _)) :
    ∃ (k : K) (v : Disk (pGauge (polyM_injective (p := p)))), t = k • phiC hp hp3 v := by
  induction t using BLaw.ind with
  | h z =>
    have hz : z ∉ goodSet (NoPairCov p) p (-cos (uP p)) := fun hg =>
      ht ⟨BLaw.mk ⟨z.1, z.2.1, hg, z.2.2.2⟩, rfl⟩
    obtain ⟨q, hq⟩ := exists_cover_of_bad (X := polyM p) (bandParam_circ hp3)
      (attCond_polyM hp hp3) z hz
    have hlaw : lawD (polyM p) p (-cos (uP p)) (dMk q.1) = BLaw.mk z := by rw [lawD_dMk, hq]
    have hnS : dMk q.1 ∉ SN (attData_polyM hp hp3) p := fun hS => ht (by
      rw [← hlaw]
      exact lawD_mem_range (bandParam_circ hp3) (attData_polyM hp hp3) (attCond_polyM hp hp3)
        ⟨_, hS⟩)
    have hw : ∀ e, wt q.1.2 e ≠ 0 := fun e he =>
      hnS ((dMk_mem_SN_iff (attData_polyM hp hp3) q.1).2 ⟨e, he⟩)
    obtain ⟨k, hk⟩ := kRot_surjective q.1.1
    refine ⟨k, mergeDisk (attData_polyM hp hp3) q.1.2, ?_⟩
    rw [kSmul_def, rotB_phiC, hk, ← hlaw, ← lawD_unsplit_merge (attData_polyM hp hp3)
      (card_zmod_le le_rfl) (ZMod.card p).ge q.1 hw, merge_dMk]

include hp hp3 in
/-- The disk bundle `SO(3) ×_{C_p} P°_p` is compact. -/
theorem compactSpace_cDisk : CompactSpace (AttDisk (cGrp p) (cRep p) (cRep_gauge p)) := by
  have : CompactSpace (Disk (pGauge (polyM_injective (p := p)))) :=
    isCompact_iff_compactSpace.mp (S2Hom.isCompact_diskSet (attData_polyM hp hp3))
  have : CompactSpace (AttTot (cGrp p) (cRep p) (cRep_gauge p)) :=
    inferInstanceAs (CompactSpace (SO3 × Disk (pGauge (polyM_injective (p := p)))))
  exact inferInstanceAs (CompactSpace (Quotient (MulAction.orbitRel (cGrp p)
    (AttTot (cGrp p) (cRep p) (cRep_gauge p)))))

theorem forgetC_kSmul_circ (k : K) (t : BLaw 2 p (-cos (uP p)) (NoPairCov p)) :
    forgetC (k • t) = k • forgetC t :=
  forgetC_kSmul k t

/-- **The circle attachment of associated bundles** (Proposition `prop:circle`(1), Section
`sec:marked`): for odd `p ≥ 3`, `SO(3) ×_K C_p(u_p)` is obtained from the image of
`SO(3) ×_K C^{(p)}_p(u_p)` by attaching the disk bundle `SO(3) ×_{C_p} P°_p` along
`SO(3) ×_{C_p} ∂P°_p` through `[g, v] ↦ [g, φ v]`. -/
theorem isAttachment_circ :
    IsAttachment (attSphere (cGrp p) (cRep p) (cRep_gauge p))
      (Set.range (Bun.map (forgetC : C(BLaw 2 p (-cos (uP p)) (NoPairCov p),
        TLaw 2 p (-cos (uP p)))) forgetC_kSmul_circ))
      (attBun (cGrp p) (cRep p) (cRep_gauge p) (cGrp_le_K p) (phiC hp hp3) (phiC_smul hp hp3)) := by
  have := compactSpace_cDisk hp hp3
  have : CompactSpace (BLaw 2 p (-cos (uP p)) (NoPairCov p)) :=
    compactSpace_bLaw (bandParam_circ hp3) (cAdm_noPairCov (bandParam_circ hp3) p).cClosed
  exact isAttachment_bun (cGrp p) (cRep p) (cRep_gauge p) (cGrp_le_K p) (phiC hp hp3)
    (phiC_smul hp hp3) forgetC forgetC_kSmul_circ (phiC_mem hp hp3) (phiC_notMem hp hp3)
    (phiC_inj hp hp3) (phiC_cover hp hp3)

end Circle

end SphericalRips.CircBunAtt
