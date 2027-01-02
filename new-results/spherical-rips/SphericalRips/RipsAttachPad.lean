import SphericalRips.RipsAttachGlue

/-!
# Compatibility of the attaching equivalence with the padding maps

The padding maps `B'_N ↪ B'_{N+1}` (a label of weight zero is added) commute with the
attachment models: padding on the split-weight bundles `padD : D_N → D_{N+1}` commutes with the
law maps (`lawD_padD`) and does not change the merged law (`merge_padD`), so a family of maps
`R_N : B'^C_N → Q` compatible with padding gives attaching maps `B'_N → Q ∪_f D` compatible
with padding (`attachMap_pad`). In particular the padding maps of `B'_N(t)` are homotopy
equivalences as soon as the attaching maps are (`exists_homotopyEquiv_pad`). This is the
statement "the inclusions `B_{d+3}(r*_n) ↪ B_N(r*_n)` commute with the identifications with
`Y_d` and are homotopy equivalences" in the proof of Theorem `thm:second`.
-/

noncomputable section

open CategoryTheory Finset Topology

namespace SphericalRips.Attach

open SphericalRips.AttHom SphericalRips.Law

variable {m N : ℕ} {α : ℝ} {ι : Type} {X : ι → Eu m} {C : Finset (Eu m) → Prop}

section PadD

variable (hα : BandParam m α)

theorem padPt_mem (w : Fib X N α) : padPt (fx w) ∈ Set.range X := by
  have hN : 0 < N := BalLab.pos_card w.1
  simp only [padPt, hN, ↓reduceDIte]
  exact w.2 _

/-- Padding a fibre point by a label of weight zero at its first point. -/
def padFibN (w : Fib X N α) : Fib X (N + 1) α :=
  ⟨balLabPad hα w.1, fun i => by
    induction i using Fin.lastCases with
    | last => simpa [balLabPad, padTup] using padPt_mem w
    | cast i => simpa [balLabPad, padTup] using w.2 i⟩

theorem continuous_padFibN : Continuous (padFibN hα : Fib X N α → Fib X (N + 1) α) :=
  ((balLabPad hα).continuous.comp continuous_subtype_val).subtype_mk _

theorem lawKey_rot_padFibN (g : SOg m) (w : Fib X N α) :
    lawKey (fun i => rot m g (fx (padFibN hα w) i), fp (padFibN hα w)) =
      lawKey (fun i => rot m g (fx w i), fp w) := by
  have e : ((fun i => rot m g (fx (padFibN hα w) i)), fp (padFibN hα w)) =
      padTup ((fun i => rot m g (fx w i)), fp w) := by
    refine Prod.ext (funext fun i => ?_) rfl
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [padFibN, balLabPad, padTup, padPt, Fin.snoc_last, ContinuousMap.coe_mk, fx]
      split_ifs <;> simp
    · simp [padFibN, balLabPad, padTup, fx]
  rw [e, lawKey_padTup]

open scoped Classical in
theorem wt_padFibN (w : Fib X N α) : wt (padFibN hα w) = wt w := by
  funext e
  unfold wt mass
  rw [Fin.sum_univ_castSucc]
  simp [padFibN, balLabPad, padTup, fx, fp]

/-- **Padding of the split-weight bundles `D_N → D_{N+1}`.** -/
def padD : C(DN X N α, DN X (N + 1) α) :=
  dLift ⟨fun q => dMk (q.1, padFibN hα q.2), continuous_dMk.comp
    (continuous_fst.prodMk ((continuous_padFibN hα).comp continuous_snd))⟩ fun q q' h => by
    refine dMk_eq_iff.mpr (Prod.ext (Prod.mk.inj h).1 ?_)
    change lawKey (fun i => rot m q.1 (fx (padFibN hα q.2) i), fp (padFibN hα q.2)) =
      lawKey (fun i => rot m q'.1 (fx (padFibN hα q'.2) i), fp (padFibN hα q'.2))
    rw [lawKey_rot_padFibN, lawKey_rot_padFibN]
    exact (Prod.mk.inj h).2

theorem lawD_padD (d : DN X N α) : lawD X (N + 1) α (padD hα d) = BLaw.pad hα (lawD X N α d) := by
  induction d using DN.ind with
  | h q =>
    change BLaw.mk (rotLab q.1 (padFibN hα q.2).1) = BLaw.mk (balLabPad hα (rotLab q.1 q.2.1))
    refine BLaw.mk_eq_mk_iff.mpr ?_
    change lawKey (fun i => rot m q.1 (fx (padFibN hα q.2) i), fp (padFibN hα q.2)) =
      lawKey (padTup ((fun i => rot m q.1 (fx q.2 i)), fp q.2))
    rw [lawKey_rot_padFibN, lawKey_padTup]

theorem merge_padD [Fintype ι] [DecidableEq ι] (D : AttData m α X) (d : DN X N α) :
    merge D (padD hα d) = merge D d := by
  induction d using DN.ind with
  | h q =>
    change AttHom.attMk _ _ _ ((q.1, mergeDisk D (padFibN hα q.2)) :
      SOg m × Disk (pGauge D.inj)) =
      AttHom.attMk _ _ _ ((q.1, mergeDisk D q.2) : SOg m × Disk (pGauge D.inj))
    congr 1
    refine Prod.ext rfl (Subtype.ext (Subtype.ext ?_))
    change wt (padFibN hα q.2) - ctr D.inj = wt q.2 - ctr D.inj
    rw [wt_padFibN]

theorem forgetC_pad (z : BLaw m N α C) :
    forgetC (BLaw.pad hα z) = BLaw.pad hα (forgetC z) := by
  induction z using BLaw.ind with
  | h z => rfl

end PadD

/-- A map homotopic to a homotopy equivalence is a homotopy equivalence. -/
theorem hequiv_of_homotopic' {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : ContinuousMap.HomotopyEquiv X Y) (g : C(X, Y)) (h : g.Homotopic e.toFun) :
    ∃ e' : ContinuousMap.HomotopyEquiv X Y, e'.toFun = g :=
  ⟨⟨g, e.invFun, ((ContinuousMap.Homotopic.refl e.invFun).comp h).trans e.left_inv,
    (h.comp (ContinuousMap.Homotopic.refl e.invFun)).trans e.right_inv⟩, rfl⟩

section Compat

variable [Fintype ι] [DecidableEq ι] (hα : BandParam m α) (D : AttData m α X) (hc : AttCond C X α)
  (hadm : CAdm m N α C) (hadm' : CAdm m (N + 1) α C) (hCh : Hereditary C) {Q : Type}
  [TopologicalSpace Q] (R : C(BLaw m N α C, Q)) (R' : C(BLaw m (N + 1) α C, Q))
  (f : C(SStar D.inj, Q)) (hRf : ∀ a : SN D N, R (lawC hα D hc hadm a) = f (mergeS D a))
  (hRf' : ∀ a : SN D (N + 1), R' (lawC hα D hc hadm' a) = f (mergeS D a))

/-- **The attaching maps commute with padding.** -/
theorem attachMap_pad (hRR : R'.comp (BLaw.pad hα) = R) :
    (attachMap hα D hc hadm' hCh R' f hRf').comp (BLaw.pad hα) =
      attachMap hα D hc hadm hCh R f hRf := by
  have hP := isPushout_attach hα D hc hadm hCh
  have := hP.hom_ext (k := TopCat.ofHom ((attachMap hα D hc hadm' hCh R' f hRf').comp
      (BLaw.pad hα))) (l := TopCat.ofHom (attachMap hα D hc hadm hCh R f hRf)) ?_ ?_
  · exact congrArg TopCat.Hom.hom this
  · ext d
    change attachMap hα D hc hadm' hCh R' f hRf' (BLaw.pad hα (lawD X N α d)) =
      attachMap hα D hc hadm hCh R f hRf (lawD X N α d)
    rw [← lawD_padD, attachMap_lawD, attachMap_lawD, merge_padD]
  · ext z
    change attachMap hα D hc hadm' hCh R' f hRf' (BLaw.pad hα (forgetC z)) =
      attachMap hα D hc hadm hCh R f hRf (forgetC z)
    rw [← forgetC_pad, attachMap_forgetC, attachMap_forgetC, ← hRR]
    rfl

/-- **Padding is a homotopy equivalence** when the attaching maps at `N` and `N + 1` are. -/
theorem exists_homotopyEquiv_pad (hRR : R'.comp (BLaw.pad hα) = R)
    (e : ContinuousMap.HomotopyEquiv (TLaw m N α) (AttSp (SStar D.inj) f))
    (he : e.toFun = attachMap hα D hc hadm hCh R f hRf)
    (e' : ContinuousMap.HomotopyEquiv (TLaw m (N + 1) α) (AttSp (SStar D.inj) f))
    (he' : e'.toFun = attachMap hα D hc hadm' hCh R' f hRf') :
    ∃ p : ContinuousMap.HomotopyEquiv (TLaw m N α) (TLaw m (N + 1) α),
      p.toFun = BLaw.pad hα := by
  have hcomp : e'.toFun.comp (BLaw.pad hα) = e.toFun := by
    rw [he, he']; exact attachMap_pad hα D hc hadm hadm' hCh R R' f hRf hRf' hRR
  refine hequiv_of_homotopic' (e.trans e'.symm) (BLaw.pad hα) ?_
  change (BLaw.pad hα).Homotopic (e'.invFun.comp e.toFun)
  rw [← hcomp, ← ContinuousMap.comp_assoc]
  have := (e'.left_inv).comp (ContinuousMap.Homotopic.refl (BLaw.pad hα (C := fun _ => True)))
  simpa using this.symm

end Compat

end SphericalRips.Attach
