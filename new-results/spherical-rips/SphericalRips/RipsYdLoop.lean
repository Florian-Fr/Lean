import SphericalRips.RipsYdEdge
import SphericalRips.RipsConnYd
import SphericalRips.RipsPentRot

/-!
# Frame monodromy of the attaching map of `Y_d` (`lem:monodromy`)

Manuscript, Lemma `lem:monodromy` and the proof of Proposition `prop:Yhom` (`d = 5, 6`), for the
attaching map `f = R⁰ ∘ law : S_* → Q_d` of `Y_d = Q_d ∪_f D_*` (`SphericalRips.Attach.Yd`),
`d = k + 2`.

* `exists_fCrit_eq`, `fCrit_eq_of_mass`: `f [g, v]` is the recovery `R⁰` of any labelled balanced
  tuple carrying the law of `g · (ctr + v)` on `X^*_d`.
* `fCrit_mul`, `eQY_attachSphereMap_mul`: **orthogonal equivariance** `f [h g, v] = h · f [g, v]`
  (by `recF_iso`).
* `fCrit_edgePt`: along the `j`-th edge of `∂P_*`, `f [1, ·]` is the regular simplex `recA k j s`
  recovered with the colouring of the edge (module `RipsYdEdge`).
* `recA_junction`, `recA_close`: the colourings of consecutive edges agree at the common vertex,
  and after the five edges the ring colours are permuted by the three-cycle `ringSigma`.
* **`pentagonLoop_Yd`**: the image under `f` of the boundary loop of the fibre over `1` lifts to a
  path of positively oriented frames (`liftRot`) whose frame monodromy is a three-cycle on three
  ring labels (the hypothesis `PentagonLoop` of `RipsMonoYhom`, discharged).
* **`apexData_Yd`** (`d ≥ 5`): a three-cycle of three apices is a rotation in `G⁺` fixing `P_*`
  pointwise, and it relabels the starting frame of the loop by a three-cycle of apex labels,
  disjoint from the ring monodromy (the apex data `YdApexData`, discharged).
-/

noncomputable section

open Finset Topology Real TopComb.CriticalSphere TopComb.CriticalSphere.RegularFrame
  TopComb.Rips.Plateau
open scoped RealInnerProductSpace

namespace SphericalRips.Yd

open SphericalRips.Law SphericalRips.Mono SphericalRips.Attach SphericalRips.AttHom

/-! ## Recovered simplices -/

section Recover

variable {N n : ℕ}

/-- The recovery only sees the points of positive weight. -/
theorem recVec_congr_x {c : Fin N → Fin (n + 2)} {x x' : Fin N → Eu (n + 1)} {p : Fin N → ℝ}
    (h : ∀ i, p i ≠ 0 → x i = x' i) : recVec c x p = recVec c x' p := by
  have hm : ∀ k, colMom c x p k = colMom c x' p k := fun k =>
    sum_congr rfl fun i _ => by
      by_cases hp : p i = 0
      · simp [hp]
      · rw [h i hp]
  rw [recVec, recVec]
  congr 1
  funext j
  simp only [colCen, colMean, hm]

/-- Relabelling the points of a tuple. -/
theorem recVec_reindex (c : Fin N → Fin (n + 2)) (x : Fin N → Eu (n + 1)) (p : Fin N → ℝ)
    (ψ : Equiv.Perm (Fin N)) :
    recVec c (fun i => x (ψ i)) p = recVec (fun i => c (ψ.symm i)) x (fun i => p (ψ.symm i)) := by
  have hmass : ∀ k, colMass c p k =
      colMass (fun i => c (ψ.symm i)) (fun i => p (ψ.symm i)) k := fun k =>
    (Equiv.sum_comp ψ.symm (fun i => if c i = k then p i else 0)).symm
  have hmom : ∀ k, colMom c (fun i => x (ψ i)) p k =
      colMom (fun i => c (ψ.symm i)) x (fun i => p (ψ.symm i)) k := fun k => by
    refine (Equiv.sum_comp ψ.symm (fun i => if c i = k then p i • x (ψ i) else 0)).symm.trans ?_
    simp only [Equiv.apply_symm_apply]
    rfl
  rw [recVec, recVec]
  congr 1
  funext j
  simp only [colCen, colMean, hmass, hmom]

end Recover

/-! ## The attaching map at a fibre point -/

section Attaching

variable {k : ℕ} (hk : 1 ≤ k)

open scoped Classical in
theorem mass_fib (w : Fib (critM k) (k + 5) (αs k)) (u : Eu (k + 2)) :
    mass (fx w) (fp w) u = ∑ e, if critM k e = u then wt w e else 0 := by
  by_cases hu : u ∈ Set.range (critM k)
  · obtain ⟨e₀, rfl⟩ := hu
    rw [sum_eq_single e₀ (fun e _ he => by simp [(critM_injective k).ne he]) (by simp)]
    simp [wt]
  · rw [sum_eq_zero fun e _ => by simp [show critM k e ≠ u from fun h => hu ⟨e, h⟩]]
    refine sum_eq_zero fun i _ => ?_
    have hi : ¬ fx w i = u := fun hi => hu (hi ▸ w.2 i)
    simp [hi]

/-- The fibre point `[g, v]` of `D_*` in the boundary `S_*`. -/
abbrev sPt (g : SOg (k + 2)) (v : sphereIn (pGauge (critData k).inj)) : SStarCrit k :=
  ⟨attMk (attGrp (critM k)) (pRep (critData k).inj) (pGauge_pRep _)
    ((g, (v : Disk (pGauge (critData k).inj))) : SOg (k + 2) × Disk _), v.2⟩

open scoped Classical in
/-- **`f [g, v]` is the recovery of a tuple carrying the law of `g · (ctr + v)`.** -/
theorem exists_fCrit_eq (g : SOg (k + 2)) (v : sphereIn (pGauge (critData k).inj)) :
    ∃ zc : BalLab (k + 2) (k + 5) (αs k) PentFreePts,
      fCrit hk (sPt g v) = recF (bandParam_αs k) zc ∧
      ∀ u, mass zc.1.1 zc.1.2 u = ∑ e, if critM k e = rot (k + 2) g⁻¹ u then
        (ctr (critData k).inj + (v.1.1 : CIdx k → ℝ)) e else 0 := by
  set a := unsplitS (critData k) (card_critIdx k).le (sPt g v)
  obtain ⟨zc, hzc⟩ := BLaw.mk_surjective (lawC (bandParam_αs k) (critData k) (critCond k hk)
    (cAdm_pentFree (bandParam_αs k)) a)
  refine ⟨zc, ?_, fun u => ?_⟩
  · change recZero (n := k + 1) (bandParam_αs k) (lawC (bandParam_αs k) (critData k)
      (critCond k hk) (cAdm_pentFree (bandParam_αs k)) a) = _
    rw [← hzc, recZero_mk]
  · rw [recZero_lawC_eq hk (k + 5) a zc hzc.symm
      (unsplitTot (card_critIdx k).le (critData k) (g, v.1)) rfl u, mass_fib]
    have hw : wt (unsplitTot (card_critIdx k).le (critData k) (g, v.1)).2 =
        ctr (critData k).inj + (v.1.1 : CIdx k → ℝ) :=
      wt_padFib _ _ _ (mem_unsplit_aux (critData k) v.1)
    rw [hw]
    rfl

open scoped Classical in
theorem fCrit_eq_of_mass (g : SOg (k + 2)) (v : sphereIn (pGauge (critData k).inj)) {N' : ℕ}
    (z : BalLab (k + 2) N' (αs k) PentFreePts)
    (hz : ∀ u, mass z.1.1 z.1.2 u = ∑ e, if critM k e = rot (k + 2) g⁻¹ u then
      (ctr (critData k).inj + (v.1.1 : CIdx k → ℝ)) e else 0) :
    fCrit hk (sPt g v) = recF (bandParam_αs k) z := by
  obtain ⟨zc, h1, h2⟩ := exists_fCrit_eq hk g v
  rw [h1]
  exact recF_eq_of_mass _ zc z fun u => (h2 u).trans (hz u).symm

theorem rotationIsometry_eq (g : SOg (k + 2)) (u : Eu (k + 2)) :
    rotationIsometry (n := k + 1) g u = rot (k + 2) g u := by
  rw [rot_apply]; rfl

open scoped Classical in
/-- **Orthogonal equivariance of the attaching map**: `f [h g, v] = h · f [g, v]`. -/
theorem fCrit_mul (h g : SOg (k + 2)) (v : sphereIn (pGauge (critData k).inj)) :
    fCrit hk (sPt (h * g) v) = rotateLaw (n := k + 1) h (fCrit hk (sPt g v)) := by
  obtain ⟨zc, h1, h2⟩ := exists_fCrit_eq hk g v
  rw [h1]
  change _ = rotateLaw (n := k + 1) h (LabelledSimplex.law _ (recLab (bandParam_αs k) zc))
  rw [← law_isoLab_rotate, ← recF_iso]
  refine fCrit_eq_of_mass hk (h * g) v _ fun u => ?_
  change mass (fun i => rotationIsometry (n := k + 1) h (zc.1.1 i)) zc.1.2 u = _
  simp only [rotationIsometry_eq]
  have hu : u = rot (k + 2) h (rot (k + 2) h⁻¹ u) := (rot_apply_inv h u).symm
  rw [hu, mass_rot, h2, ← hu]
  refine sum_congr rfl fun e _ => ?_
  rw [mul_inv_rev, map_mul]
  rfl

/-- `eQd` intertwines the rotation of laws with the action on `SO(d)/A_{d+1}`. -/
theorem eQd_rotateLaw (h : Rotation (k + 1)) (μ : SimplexSpace (k + 1)) :
    eQd k (rotateLaw h μ) = h • eQd k μ := by
  obtain ⟨g₀, hg₀⟩ := QuotientGroup.mk_surjective (eQd k μ)
  have hμ : μ = rotateLaw g₀ (referenceUniformLaw (k + 1)) := by
    rw [← (simplexModuliHomeomorph (k + 1)).apply_symm_apply μ]
    change simplexModuliHomeomorph (k + 1) (eQd k μ) = _
    rw [← hg₀]; rfl
  rw [← hg₀, MulAction.Quotient.smul_mk, hμ, ← rotateLaw_mul]
  change (simplexModuliHomeomorph (k + 1)).symm
    (simplexModuliHomeomorph (k + 1) (QuotientGroup.mk (h * g₀))) = _
  rw [Homeomorph.symm_apply_apply]
  rfl

theorem eQY_attachSphereMap (g : Rotation (k + 1)) (v : sphereIn (pGauge (critData k).inj)) :
    eQY hk (Torus.attachSphereMap (attGrp (critM k)) (pRep (critM_injective k))
      (pGauge_pRep _) (Conn.isAttachment_Yd' hk) (g, v)) = eQd k (fCrit hk (sPt g v)) := by
  have he : (Torus.attachSphereMap (attGrp (critM k)) (pRep (critM_injective k))
      (pGauge_pRep _) (Conn.isAttachment_Yd' hk) (g, v)) =
      ⟨attIn (SStarCrit k) (fCrit hk) (fCrit hk (sPt g v)), _, rfl⟩ :=
    Subtype.ext (attDk_of_mem (SStarCrit k) (fCrit hk) v.2)
  rw [he, eQY_attIn]

/-- **Orthogonal equivariance of the attaching map**, on `Q_d ≅ SO(d)/A_{d+1}`. -/
theorem eQY_attachSphereMap_mul (h g : Rotation (k + 1))
    (v : sphereIn (pGauge (critM_injective k))) :
    eQY hk (Torus.attachSphereMap (attGrp (critM k)) (pRep (critM_injective k))
        (pGauge_pRep _) (Conn.isAttachment_Yd' hk) (h * g, v)) =
      h • eQY hk (Torus.attachSphereMap (attGrp (critM k)) (pRep (critM_injective k))
        (pGauge_pRep _) (Conn.isAttachment_Yd' hk) (g, v)) := by
  rw [eQY_attachSphereMap, eQY_attachSphereMap, fCrit_mul, eQd_rotateLaw]

end Attaching

/-! ## The recovered simplices along the edges -/

section Edges

variable {k : ℕ} (hk : 1 ≤ k)

/-- The regular simplex recovered at the point `s` of the `j`-th edge. -/
def recA (k j : ℕ) (s : ℝ) : Fin (k + 3) → Eu (k + 2) :=
  recVec (tupCol k j) (xz k (ea j + 2)) (pw k j s)

theorem isRegU_recA {j : ℕ} (hj : j < 5) {s : ℝ} (hs : s ∈ unitInterval) :
    IsRegU (n := k + 1) (recA k j s) :=
  isRegU_recVec (isBal_pw k j hs) (sptCol_edge k hj hs)

theorem continuous_pw (j : ℕ) : Continuous fun s : ℝ => pw k j s :=
  continuous_pi fun _ => (continuous_apply _).comp (continuous_edgeWt k j)

theorem continuous_recA {j : ℕ} (hj : j < 5) :
    Continuous fun s : unitInterval => recA k j s := by
  rw [continuous_iff_continuousAt]
  intro s
  have hc := sptCol_edge k hj s.2
  have hb := isBal_pw k j s.2
  have h1 := continuousAt_recVec (tupCol k j) (z₀ := (xz k (ea j + 2), pw k j s))
    (fun c => (colMass_pos hb hc c).ne') (spans_colCen hb hc)
  exact h1.comp (f := fun s : unitInterval => (xz k (ea j + 2), pw k j s))
    (continuous_const.prodMk ((continuous_pw j).comp continuous_subtype_val)).continuousAt

/-- The recovered simplices along the `j`-th edge, as a path. -/
def recP {j : ℕ} (hj : j < 5) : Path (recA k j 0) (recA k j 1) where
  toFun s := recA k j s
  continuous_toFun := continuous_recA hj
  source' := rfl
  target' := rfl

open scoped Classical in
/-- **The attaching map along the `j`-th edge**: `f [1, edgePt k j s]` is the regular simplex
recovered with the colouring of the edge. -/
theorem fCrit_edgePt {j : ℕ} (hj : j < 5) (s : unitInterval) :
    fCrit hk (sPt 1 (edgePt k j s)) = LabelledSimplex.law (card_fin_vert (k + 1))
      (mkLab (recA k j s) (isRegU_recA hj s.2)) := by
  rw [fCrit_eq_of_mass hk 1 (edgePt k j s) ⟨_, mem_balLab_xz k (edgeWt_balanced k j s.2)
    (edgeWt_zero k j s)⟩ fun u => ?_]
  · exact recF_eq _ _ (sptCol_edge k hj s.2)
  · change mass (xz k (ea j + 2)) (fun i => edgeWt k j s (εk k i)) u = _
    rw [mass_xz k (edgeWt_zero k j s), ctr_add_edgePt]
    simp

theorem pw_junction (j : ℕ) : pw k j 1 = pw k (j + 1) 0 := by
  funext i; simp only [pw, edgeWt_at_one, edgeWt_at_zero, ea_succ]

theorem xz_congr {z z' b : ZMod 5} (h1 : z ≠ b ∧ z ≠ b + 2 → False)
    (h2 : z' ≠ b ∧ z' ≠ b + 2 → False) (i : Fin (k + 5)) (hi : vtxW k b (εk k i) ≠ 0) :
    xz k z i = xz k z' i := by
  rw [vtxW_ne_zero_iff] at hi
  have e1 : εk k i ≠ .inl z := fun e => h1 ⟨fun h => hi.1 (by rw [e, h]),
    fun h => hi.2 (by rw [e, h])⟩ |>.elim
  have e2 : εk k i ≠ .inl z' := fun e => h2 ⟨fun h => hi.1 (by rw [e, h]),
    fun h => hi.2 (by rw [e, h])⟩ |>.elim
  simp only [xz, rz, e1, e2, ite_false]

/-- **The colourings of consecutive edges agree at the common vertex.** -/
theorem recA_junction {j : ℕ} (hj : j < 4) : recA k j 1 = recA k (j + 1) 0 := by
  have hv : pw k (j + 1) 0 = fun i => vtxW k (ea j + 2) (εk k i) := by
    funext i; simp only [pw, edgeWt_at_zero, ea_succ]
  have hz : ∀ i, pw k (j + 1) 0 i ≠ 0 →
      εk k i ≠ .inl (ea j + 2) ∧ εk k i ≠ .inl (ea j + 4) := fun i hi => by
    rw [hv] at hi
    have := (vtxW_ne_zero_iff k _ _).mp hi
    rwa [show ea j + 2 + 2 = ea j + 4 by ring] at this
  rw [recA, recA, pw_junction]
  rw [recVec_congr_x (x' := xz k (ea (j + 1) + 2)) fun i hi => ?_]
  · have := recVec_perm (c := tupCol k j) (c' := tupCol k (j + 1)) (x := xz k (ea (j + 1) + 2))
      (p := pw k (j + 1) 0) 1 fun i hi => ?_
    · rw [this]; rfl
    · obtain ⟨h1, h2⟩ := hz i hi
      change edgeCol k (j + 1) (εk k i) = edgeCol k j (εk k i)
      rcases hI : εk k i with r | a
      · rw [hI] at h1 h2
        simp only [edgeCol, Sum.elim_inl]
        rw [ringCol_succ ⟨j, hj⟩ r (fun e => h1 (e ▸ rfl)) (fun e => h2 (e ▸ rfl))]
      · rfl
  · obtain ⟨h1, h2⟩ := hz i hi
    simp only [xz, rz, ea_succ, show ea j + 2 + 2 = ea j + 4 by ring, h1, h2, ite_false]

variable (k) in
/-- The three-cycle of the ring colours after one turn around `∂P_*`. -/
def ringSigma : Equiv.Perm (Fin (k + 3)) :=
  Equiv.swap (ringC k 0) (ringC k 1) * Equiv.swap (ringC k 0) (ringC k 2)

theorem ringSigma_ringC (c : Fin 3) : ringSigma k (ringC k c) = ringC k (ringShift c) := by
  simp only [ringSigma, ringShift, Equiv.Perm.mul_apply]
  rw [(ringC_injective k).swap_apply, (ringC_injective k).swap_apply]

theorem ringSigma_apexC (a : Fin k) : ringSigma k (apexC k a) = apexC k a := by
  simp only [ringSigma, Equiv.Perm.mul_apply]
  rw [Equiv.swap_apply_of_ne_of_ne (ringC_ne_apexC k _ _).symm (ringC_ne_apexC k _ _).symm,
    Equiv.swap_apply_of_ne_of_ne (ringC_ne_apexC k _ _).symm (ringC_ne_apexC k _ _).symm]

theorem ringSigma_isThreeCycle : (ringSigma k).IsThreeCycle := by
  refine Equiv.Perm.isThreeCycle_swap_mul_swap_same ?_ ?_ ?_ <;>
    exact fun e => absurd ((ringC_injective k) e) (by decide)

/-- **After the five edges the ring colours are permuted by the three-cycle `ringSigma`.** -/
theorem recA_close : recA k 4 1 = recA k 0 0 ∘ (ringSigma k).symm := by
  have hp : pw k 4 1 = pw k 0 0 := by
    funext i; simp only [pw, edgeWt_at_one, edgeWt_at_zero, ea_five]
  have hz : ∀ i, pw k 0 0 i ≠ 0 → εk k i ≠ .inl 0 ∧ εk k i ≠ .inl 2 := fun i hi => by
    simp only [pw, edgeWt_at_zero] at hi
    exact (vtxW_ne_zero_iff k _ _).mp hi
  rw [recA, recA, hp]
  rw [recVec_congr_x (x' := xz k (ea 0 + 2)) fun i hi => ?_]
  · refine recVec_perm (ringSigma k) fun i hi => ?_
    obtain ⟨h1, h2⟩ := hz i hi
    change edgeCol k 4 (εk k i) = ringSigma k (edgeCol k 0 (εk k i))
    rcases hI : εk k i with r | a
    · rw [hI] at h1 h2
      simp only [edgeCol, Sum.elim_inl]
      rw [ringSigma_ringC, ringCol_close r (fun e => h1 (e ▸ rfl)) (fun e => h2 (e ▸ rfl))]
    · simp only [edgeCol, Sum.elim_inr]; rw [ringSigma_apexC]
  · obtain ⟨h1, h2⟩ := hz i hi
    have e4 : ea 4 + 2 = 0 := by decide
    have e0 : ea 0 + 2 = 2 := by decide
    simp only [xz, rz, e4, e0, h1, h2, ite_false]

end Edges

end SphericalRips.Yd
