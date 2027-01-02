import SphericalRips.RipsAttachPad
import SphericalRips.RipsRightTrans
import TopComb.Homotopy.AttachEquiv

/-!
# Attachments of disk bundles relative to an ambient condition

Manuscript, Lemma `lem:attach` (including its last assertion, for a subspace `B'` of laws with an
additional admissible condition) and the way it is used in Propositions `prop:third`,
`prop:fourth` and `prop:circle`. Throughout, `X` is a rigid configuration (`AttData`, `AttCond`)
at the closed pair bound `-α`, `D_N = SO(m) ×_{G⁺_X} F_N` is its split-weight disk bundle with
boundary `S_N`, and `D = SO(m) ×_{G⁺_X} P(X) ⊇ S` is the merged disk bundle.

* `rigidModel_of_attCond`: the hypotheses of Lemma `lem:attach` for `X`, together with a symmetry
  of determinant `-1`, make `X` a rigid model in the sense of Proposition `prop:right`
  (`RigidModel`): a labeled tuple with full positive span fails the condition exactly when it is
  a congruent copy of `X`.
* `isPushout_attachRel`: **Lemma `lem:attach` relative to an ambient condition.** Let `C'` be a
  hereditary condition satisfied by every rotated copy of `X`, and let `C_in` be the conjunction
  of `C` and `C'`. Then the law space `B'^{C'}_N` is the pushout of `B'^{C_in}_N ← S_N → D_N`.
* `exists_hequiv_attSp`: if `P` is the pushout of `A ← S_N → D_N` along an attaching map
  `a : S_N → A`, and `h : A ≃ Q` is a homotopy equivalence, then for every `f : S → Q` such that
  `h ∘ a` is homotopic to `f ∘ merge`, the space `P` is homotopy equivalent to `Q ∪_f D`,
  compatibly with `h`.
* `exists_pad_hequiv`: if the padding maps of two such pushouts (with `N` and `N + 1` labels)
  commute with the attaching and law maps and padding is a homotopy equivalence on `A`, then
  padding is a homotopy equivalence on `P`.
-/

noncomputable section

open CategoryTheory Finset Topology
open scoped RealInnerProductSpace ContinuousMap

namespace SphericalRips.Attach

open SphericalRips.AttHom SphericalRips.Law

variable {m N : ℕ} {α : ℝ} {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Eu m}
  {C : Finset (Eu m) → Prop}

/-! ## Rigid models -/

section Rigid

theorem spans_of_fullPosSpan' {κ : Type*} {x : κ → Eu m} (h : FullPosSpan x) : Spans x := by
  intro u hu
  by_contra hu0
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h)
  have hsub : convexHull ℝ (Set.range x) ⊆ {v : Eu m | ⟪v, u⟫ = 0} := by
    refine convexHull_min (fun v ⟨i, hi⟩ => ?_) ?_
    · rw [← hi]; exact hu i
    · intro v hv w hw a b _ _ _
      change ⟪a • v + b • w, u⟫ = 0
      have hv' : ⟪v, u⟫ = 0 := hv
      have hw' : ⟪w, u⟫ = 0 := hw
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hv', hw']; ring
  have hnu : 0 < ‖u‖ := norm_pos_iff.mpr hu0
  set v : Eu m := (ε / 2 / ‖u‖) • u
  have hv : v ∈ Metric.ball (0 : Eu m) ε := by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by positivity), div_mul_cancel₀ _ hnu.ne']
    linarith
  have h0 : ⟪v, u⟫ = 0 := hsub (hball hv)
  rw [real_inner_smul_left, real_inner_self_eq_norm_sq] at h0
  have : 0 < ε / 2 / ‖u‖ * ‖u‖ ^ 2 := by positivity
  linarith

/-- Full positive span only depends on the set of points. -/
theorem fullPosSpan_of_range_eq {κ κ' : Type*} {x : κ → Eu m} {y : κ' → Eu m}
    (h : Set.range x = Set.range y) (hx : FullPosSpan x) : FullPosSpan y := by
  unfold FullPosSpan at *; rwa [← h]

/-- Full positive span is invariant under linear isometries. -/
theorem fullPosSpan_iso {κ : Type*} {x : κ → Eu m} (L : Eu m ≃ₗᵢ[ℝ] Eu m) (hx : FullPosSpan x) :
    FullPosSpan fun i => L (x i) := by
  unfold FullPosSpan at *
  have hr : Set.range (fun i => L (x i)) = L '' Set.range x := by
    rw [← Set.range_comp]; rfl
  rw [hr]
  have hc : convexHull ℝ (L '' Set.range x) = L '' convexHull ℝ (Set.range x) :=
    (L.toLinearEquiv.toLinearMap.image_convexHull (Set.range x)).symm
  rw [hc]
  have hi : interior (L.toHomeomorph '' convexHull ℝ (Set.range x)) =
      L.toHomeomorph '' interior (convexHull ℝ (Set.range x)) :=
    (L.toHomeomorph.image_interior _).symm
  change (0 : Eu m) ∈ interior (L.toHomeomorph '' convexHull ℝ (Set.range x))
  rw [hi]
  exact ⟨0, hx, by simp⟩

theorem fullPosSpan_of_attData (hα : BandParam m α) (D : AttData m α X) : FullPosSpan X := by
  obtain ⟨p, hp, -⟩ := D.intPt
  exact (fullPosSpan_iff_exists_isBal (hα.noSmall ⟨D.unit, D.pair⟩ univ)).mpr ⟨p, hp⟩

/-- **Rigid model data from the hypotheses of Lemma `lem:attach`**: if `X` satisfies `AttData`
and `AttCond` and has a symmetry of determinant `-1`, then, relabeled by `Fin q`, it is a rigid
model for `C` at the closed pair bound `-α`. -/
theorem rigidModel_of_attCond {q : ℕ} (eι : ι ≃ Fin q) (hα : BandParam m α) (D : AttData m α X)
    (hc : AttCond C X α) {s : OrthEu m} (hs : s ∈ symmGroup X) (hdet : isoDet m s = -1) :
    RigidModel m q α C (fun a => X (eι.symm a)) := by
  classical
  have hunit : ∀ a, ‖X (eι.symm a)‖ = 1 := fun a => D.unit _
  have hbound : ∀ a b, -α ≤ ⟪X (eι.symm a), X (eι.symm b)⟫ := by
    intro a b
    by_cases hab : a = b
    · rw [hab, real_inner_self_eq_norm_sq, hunit, one_pow]; linarith [hα.1]
    · exact D.pair _ _ fun h => hab (eι.symm.injective h)
  have hrange : Set.range (fun a => X (eι.symm a)) = Set.range X :=
    eι.symm.surjective.range_comp X
  have hF := fullPosSpan_of_attData hα D
  refine ⟨spans_of_fullPosSpan' (fullPosSpan_of_range_eq hrange.symm hF), hunit, hbound,
    fun {N} y hy => ?_, fun {N} y hy hFy hC => ?_⟩
  · -- a congruent copy of `X` fails `C`
    obtain ⟨L, c, hcs, hL⟩ := hy
    obtain ⟨g, hg⟩ := exists_rot_copy hs hdet L
    have hyr : Set.range y = Set.range fun e => L (X e) := by
      ext v; constructor
      · rintro ⟨i, rfl⟩; exact ⟨_, (hL i).symm⟩
      · rintro ⟨e, rfl⟩
        obtain ⟨i, hi⟩ := hcs (eι e)
        exact ⟨i, by simp only [hL i, hi, Equiv.symm_apply_apply]⟩
    have hyb : y ∈ bandTup m (Fin N) α := by
      refine ⟨fun i => by rw [hL i, LinearIsometryEquiv.norm_map]; exact hunit _,
        fun i j _ => by rw [hL i, hL j, LinearIsometryEquiv.inner_map_map]; exact hbound _ _⟩
    have hFy : FullPosSpan y := fullPosSpan_of_range_eq hyr.symm (fullPosSpan_iso L hF)
    refine (hc.fail y hyb hFy).mpr ⟨g, fun e => ?_⟩
    have : rot m g (X e) ∈ Set.range fun e => rot m g (X e) := ⟨e, rfl⟩
    rw [hg, ← hyr] at this
    exact this
  · -- a tuple failing `C` is a copy of `X`
    obtain ⟨g, hg⟩ := (hc.fail y hy hFy).mp hC
    have hcompat : ∀ i, ∃ e, y i = rot m g (X e) := by
      intro i
      have hcc : ∀ e, -α ≤ ⟪(rot m g).symm (y i), X e⟫ := by
        intro e
        obtain ⟨j, hj⟩ := hg e
        have h1 : ⟪(rot m g).symm (y i), X e⟫ = ⟪y i, y j⟫ := by
          rw [hj, ← LinearIsometryEquiv.inner_map_map (rot m g),
            LinearIsometryEquiv.apply_symm_apply]
        rw [h1]
        by_cases hij : i = j
        · rw [hij, real_inner_self_eq_norm_sq, hy.1 j, one_pow]; linarith [hα.1]
        · exact hy.2 i j hij
      obtain ⟨e, he⟩ := hc.rigid ((rot m g).symm (y i))
        (by rw [LinearIsometryEquiv.norm_map]; exact hy.1 i) hcc
      exact ⟨e, by rw [← he, LinearIsometryEquiv.apply_symm_apply]⟩
    choose e he using hcompat
    refine ⟨rot m g, fun i => eι (e i), fun a => ?_, fun i => ?_⟩
    · obtain ⟨j, hj⟩ := hg (eι.symm a)
      refine ⟨j, ?_⟩
      have h1 : rot m g (X (e j)) = rot m g (X (eι.symm a)) := by rw [← he j, hj]
      have h2 := D.inj ((rot m g).injective h1)
      show eι (e j) = a
      rw [h2, Equiv.apply_symm_apply]
    · show y i = rot m g (X (eι.symm (eι (e i))))
      rw [Equiv.symm_apply_apply]; exact he i

end Rigid

/-! ## Lemma `lem:attach` relative to an ambient condition -/

section Rel

/-- The hypotheses on the ambient condition `C'` and on the inner condition `C_in = C ∧ C'`:
`C'` is hereditary and holds on every rotated copy of `X`. -/
structure RelCond (X : ι → Eu m) (C C' Cin : Finset (Eu m) → Prop) : Prop where
  inner : ∀ S, Cin S ↔ C S ∧ C' S
  hered : Hereditary C'
  copy : ∀ g : SOg m, C' (univ.image fun e => rot m g (X e))

variable {C' Cin : Finset (Eu m) → Prop} (hR : RelCond X C C' Cin)

omit [DecidableEq ι] in
include hR in
theorem RelCond.fib (g : SOg m) (w : Fib X N α) :
    C' (univ.image fun i => rot m g (fx w i)) := by
  refine hR.hered _ _ (fun v hv => ?_) (hR.copy g)
  obtain ⟨i, -, rfl⟩ := mem_image.mp hv
  obtain ⟨e, he⟩ := w.2 i
  exact mem_image.mpr ⟨e, mem_univ e, show rot m g (X e) = _ by rw [he]⟩

/-- A rotated fibre point of `F_N` as a labeled tuple with property `C'`. -/
def fibLabRel (q : SOg m × Fib X N α) : BalLab m N α C' :=
  ⟨(rotLab q.1 q.2.1).1, (rotLab q.1 q.2.1).2.1, hR.fib q.1 q.2, (rotLab q.1 q.2.1).2.2.2⟩

/-- **The law map `D_N → B'^{C'}_N`.** -/
def lawDRel : C(DN X N α, BLaw m N α C') :=
  dLift ⟨fun q => BLaw.mk (fibLabRel hR q), by
    have h1 : Continuous fun q : SOg m × Fib X N α => (q.1, q.2.1) :=
      continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
    have h2 : Continuous fun q : SOg m × Fib X N α => rotLab q.1 q.2.1 :=
      continuous_rotLab.comp (f := fun q : SOg m × Fib X N α => (q.1, q.2.1)) h1
    exact BLaw.continuous_mk.comp ((continuous_subtype_val.comp h2).subtype_mk _)⟩
    fun _ _ h => BLaw.mk_eq_mk_iff.mpr (Prod.mk.inj h).2

omit [DecidableEq ι] in
theorem lawDRel_dMk (q : SOg m × Fib X N α) : lawDRel hR (dMk q) = BLaw.mk (fibLabRel hR q) :=
  rfl

omit [DecidableEq ι] in
theorem forgetC_lawDRel (d : DN X N α) : forgetC (lawDRel hR d) = lawD X N α d := by
  induction d using DN.ind with
  | h q => rfl

omit [DecidableEq ι] in
include hR in
theorem cin_imp (S : Finset (Eu m)) (h : Cin S) : C' S := ((hR.inner S).mp h).2

/-- **The inclusion `B'^{C_in}_N ⊆ B'^{C'}_N`.** -/
def forgetRel : C(BLaw m N α Cin, BLaw m N α C') :=
  BLaw.lift ((⟨BLaw.mk, BLaw.continuous_mk⟩ : C(BalLab m N α C', BLaw m N α C')).comp
    ⟨fun z => ⟨z.1, z.2.1, cin_imp hR _ z.2.2.1, z.2.2.2⟩, continuous_subtype_val.subtype_mk _⟩)
    fun _ _ h => BLaw.mk_eq_mk_iff.mpr h

omit [DecidableEq ι] in
theorem forgetC_forgetRel (z : BLaw m N α Cin) : forgetC (forgetRel hR z) = forgetC z := by
  induction z using BLaw.ind with
  | h z => rfl

variable (hα : BandParam m α) (D : AttData m α X) (hc : AttCond C X α)

include hR hα D hc in
theorem lawD_mem_range_rel (a : SN D N) :
    lawD X N α a.1 ∈ Set.range (forgetC : BLaw m N α Cin → TLaw m N α) := by
  obtain ⟨d, hd⟩ := a
  obtain ⟨q, rfl⟩ := dMk_surjective d
  have hC := (mem_SN_iff_cond hα D hc q).mp hd
  have hC' : C' (suppF (fun i => rot m q.1 (fx q.2 i)) (fp q.2)) :=
    hR.hered _ _ (suppF_subset_image _ _) (hR.fib q.1 q.2)
  set z := rotLab q.1 q.2.1
  refine ⟨BLaw.mk ⟨_, cleanX_mem hα z ((hR.inner _).mpr ⟨hC, hC'⟩)⟩, ?_⟩
  rw [forgetC_mk, lawD_dMk]
  exact BLaw.mk_eq_mk_iff.mpr (lawKey_cleanX z)

/-- **The law map on the boundary, `S_N → B'^{C_in}_N`.** -/
def lawCRel (hadmIn : CAdm m N α Cin) : C(SN D N, BLaw m N α Cin) :=
  ⟨fun a => (lawD_mem_range_rel hR hα D hc a).choose, by
    rw [(isClosedEmbedding_forgetC hα hadmIn.cClosed).isEmbedding.continuous_iff]
    have : (forgetC ∘ fun a : SN D N => (lawD_mem_range_rel hR hα D hc a).choose) =
        fun a : SN D N => lawD X N α a.1 :=
      funext fun a => (lawD_mem_range_rel hR hα D hc a).choose_spec
    rw [this]
    exact (lawD X N α).continuous.comp continuous_subtype_val⟩

theorem forgetC_lawCRel (hadmIn : CAdm m N α Cin) (a : SN D N) :
    forgetC (lawCRel hR hα D hc hadmIn a) = lawD X N α a.1 :=
  (lawD_mem_range_rel hR hα D hc a).choose_spec

theorem forgetRel_lawCRel (hadmIn : CAdm m N α Cin) (a : SN D N) :
    forgetRel hR (lawCRel hR hα D hc hadmIn a) = lawDRel hR a.1 := by
  apply forgetC_injective
  rw [forgetC_forgetRel, forgetC_lawCRel, forgetC_lawDRel]

variable (C C') in
/-- The labeled tuples of `E^{C'}_N` with property `C`. -/
def goodRel (N : ℕ) (α : ℝ) : Set (BalLab m N α C') := {z | C (univ.image z.1.1)}

omit hR in
include hα in
theorem isClopen_goodRel (hadm : CAdm m N α C) : IsClopen (goodRel C C' N α) :=
  (isClopen_goodSet hα hadm).preimage (forgetLab (C := C')).continuous

open scoped Classical in
/-- The candidate map out of `E^{C'}_N`. -/
def descRel {W : Type} [TopologicalSpace W] (u : C(DN X N α, W)) (v : C(BLaw m N α Cin, W))
    (z : BalLab m N α C') : W :=
  if h : z ∈ goodRel C C' N α then v (BLaw.mk ⟨z.1, z.2.1, (hR.inner _).mpr ⟨h, z.2.2.1⟩,
    z.2.2.2⟩)
  else u (toD hα D hc ⟨forgetLab z, h⟩)

omit [DecidableEq ι] in
theorem descRel_good {W : Type} [TopologicalSpace W] (u : C(DN X N α, W))
    (v : C(BLaw m N α Cin, W)) (z : BalLab m N α C') (h : z ∈ goodRel C C' N α) :
    descRel hR hα D hc u v z = v (BLaw.mk ⟨z.1, z.2.1, (hR.inner _).mpr ⟨h, z.2.2.1⟩,
      z.2.2.2⟩) := by
  simp [descRel, h]

omit [DecidableEq ι] in
theorem descRel_bad {W : Type} [TopologicalSpace W] (u : C(DN X N α, W))
    (v : C(BLaw m N α Cin, W)) (z : BalLab m N α C') (h : z ∉ goodRel C C' N α)
    (q : coverSet X N α) (hq : rotLab q.1.1 q.1.2.1 = forgetLab z) :
    descRel hR hα D hc u v z = u (dMk (q.1 : SOg m × Fib X N α)) := by
  simp only [descRel, h, dite_false]
  rw [← toD_badCover hα D hc q]
  congr 2
  exact Subtype.ext hq.symm

omit [DecidableEq ι] in
theorem continuous_descRel (hadm : CAdm m N α C) {W : Type} [TopologicalSpace W]
    (u : C(DN X N α, W)) (v : C(BLaw m N α Cin, W)) : Continuous (descRel hR hα D hc u v) := by
  refine continuous_of_isClopen (isClopen_goodRel hα hadm) ?_ ?_
  · rw [continuousOn_iff_continuous_domRestrict]
    have : (goodRel C C' N α).domRestrict (descRel hR hα D hc u v) =
        fun z => v (BLaw.mk ⟨z.1.1, z.1.2.1, (hR.inner _).mpr ⟨z.2, z.1.2.2.1⟩, z.1.2.2.2⟩) :=
      funext fun z => descRel_good hR hα D hc u v z.1 z.2
    rw [this]
    exact v.continuous.comp (BLaw.continuous_mk.comp
      ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _))
  · rw [continuousOn_iff_continuous_domRestrict]
    have : (goodRel C C' N α)ᶜ.domRestrict (descRel hR hα D hc u v) =
        fun z => u (toD hα D hc ⟨forgetLab z.1, z.2⟩) :=
      funext fun z => by
        change descRel hR hα D hc u v z.1 = _
        have h : (z : BalLab m N α C') ∉ goodRel C C' N α := z.2
        simp only [descRel, h, dite_false]
    rw [this]
    exact u.continuous.comp ((toD hα D hc).continuous.comp
      ((forgetLab.continuous.comp continuous_subtype_val).subtype_mk _))

theorem descRel_key (hadmIn : CAdm m N α Cin) (hCh : Hereditary C) {W : Type}
    [TopologicalSpace W] (u : C(DN X N α, W)) (v : C(BLaw m N α Cin, W))
    (hcomp : ∀ a : SN D N, u a.1 = v (lawCRel hR hα D hc hadmIn a))
    (z z' : BalLab m N α C') (hk : lawKey z.1 = lawKey z'.1) :
    descRel hR hα D hc u v z = descRel hR hα D hc u v z' := by
  have hsupp : suppF z.1.1 z.1.2 = suppF z'.1.1 z'.1.2 := suppF_eq_of_lawKey_eq hk
  have hSv : ∀ (q : coverSet X N α) (hS : dMk (q.1 : SOg m × Fib X N α) ∈ SN D N)
      (y : BalLab m N α Cin), lawKey (rotLab q.1.1 q.1.2.1).1 = lawKey y.1 →
      u (dMk (q.1 : SOg m × Fib X N α)) = v (BLaw.mk y) := by
    intro q hS y hy
    rw [hcomp ⟨_, hS⟩]
    congr 1
    apply forgetC_injective
    rw [forgetC_lawCRel, lawD_dMk, forgetC_mk]
    exact BLaw.mk_eq_mk_iff.mpr hy
  have hgb : ∀ (y y' : BalLab m N α C'), lawKey y.1 = lawKey y'.1 →
      (hy : y ∈ goodRel C C' N α) → y' ∉ goodRel C C' N α →
      descRel hR hα D hc u v y = descRel hR hα D hc u v y' := by
    intro y y' hyy hy hy'
    obtain ⟨q', hq'⟩ := exists_cover_of_bad hα hc (forgetLab y') hy'
    rw [descRel_good hR hα D hc u v y hy, descRel_bad hR hα D hc u v y' hy' q' hq']
    have hk' : lawKey (rotLab q'.1.1 q'.1.2.1).1 = lawKey y.1 := by
      rw [hq']; exact hyy.symm
    have e : suppF (rotLab q'.1.1 q'.1.2.1).1.1 (rotLab q'.1.1 q'.1.2.1).1.2 =
        suppF y.1.1 y.1.2 := suppF_eq_of_lawKey_eq hk'
    have hS : dMk (q'.1 : SOg m × Fib X N α) ∈ SN D N := by
      rw [mem_SN_iff_cond' hα D hc, e]
      exact hCh _ _ (suppF_subset_image _ _) hy
    exact (hSv q' hS _ hk').symm
  by_cases hz : z ∈ goodRel C C' N α <;> by_cases hz' : z' ∈ goodRel C C' N α
  · rw [descRel_good hR hα D hc u v z hz, descRel_good hR hα D hc u v z' hz']
    exact congrArg v (BLaw.mk_eq_mk_iff.mpr hk)
  · exact hgb z z' hk hz hz'
  · exact (hgb z' z hk.symm hz' hz).symm
  · obtain ⟨q, hq⟩ := exists_cover_of_bad hα hc (forgetLab z) hz
    obtain ⟨q', hq'⟩ := exists_cover_of_bad hα hc (forgetLab z') hz'
    rw [descRel_bad hR hα D hc u v z hz q hq, descRel_bad hR hα D hc u v z' hz' q' hq']
    have hsq : suppF (rotLab q.1.1 q.1.2.1).1.1 (rotLab q.1.1 q.1.2.1).1.2 =
        suppF (rotLab q'.1.1 q'.1.2.1).1.1 (rotLab q'.1.1 q'.1.2.1).1.2 := by
      rw [hq, hq']; exact hsupp
    have hkq : lawKey (rotLab q.1.1 q.1.2.1).1 = lawKey (rotLab q'.1.1 q'.1.2.1).1 := by
      rw [hq, hq']; exact hk
    by_cases hS : C (suppF (rotLab q.1.1 q.1.2.1).1.1 (rotLab q.1.1 q.1.2.1).1.2)
    · have h1 := (mem_SN_iff_cond' hα D hc q).mpr hS
      have h2 := (mem_SN_iff_cond' hα D hc q').mpr (hsq ▸ hS)
      rw [hcomp ⟨_, h1⟩, hcomp ⟨_, h2⟩]
      congr 1
      apply forgetC_injective
      rw [forgetC_lawCRel, forgetC_lawCRel, lawD_dMk, lawD_dMk]
      exact BLaw.mk_eq_mk_iff.mpr hkq
    · have h1 := mt (mem_SN_iff_cond' hα D hc q).mp hS
      have h2 := mt (mem_SN_iff_cond' hα D hc q').mp (hsq ▸ hS)
      rw [dMk_mem_SN_iff] at h1 h2
      push Not at h1 h2
      congr 1
      refine dMk_eq_iff.mpr (Prod.ext ?_ hkq)
      have e1 := suppF_eq_copy q.1.1 q.1.2 h1
      have e2 := suppF_eq_copy q'.1.1 q'.1.2 h2
      refine QuotientGroup.eq.mpr (mem_attGrp_of_range_eq ?_)
      rw [← e1, ← e2]
      exact congrArg (fun S : Finset (Eu m) => (S : Set (Eu m))) hsq

/-- **Lemma `lem:attach` relative to an ambient condition `C'`**: the law space `B'^{C'}_N(t)`
is the pushout of `B'^{C_in}_N(t) ← S_N → D_N`, where `C_in = C ∧ C'`, provided every rotated copy
of `X` has property `C'`. -/
theorem isPushout_attachRel (hadm : CAdm m N α C) (hadmIn : CAdm m N α Cin)
    (hCh : Hereditary C) :
    IsPushout (TopCat.ofHom (snIncl D N)) (TopCat.ofHom (lawCRel hR hα D hc hadmIn))
      (TopCat.ofHom (lawDRel hR (N := N))) (TopCat.ofHom (forgetRel hR)) := by
  have hcond : ∀ (s : Limits.PushoutCocone (TopCat.ofHom (snIncl D N))
      (TopCat.ofHom (lawCRel hR hα D hc hadmIn))) (a : SN D N),
      s.inl.hom a.1 = s.inr.hom (lawCRel hR hα D hc hadmIn a) :=
    fun s a => ConcreteCategory.congr_hom s.condition a
  let desc : ∀ s : Limits.PushoutCocone (TopCat.ofHom (snIncl D N))
      (TopCat.ofHom (lawCRel hR hα D hc hadmIn)), C(BLaw m N α C', s.pt) := fun s =>
    BLaw.lift ⟨descRel hR hα D hc s.inl.hom s.inr.hom,
      continuous_descRel hR hα D hc hadm s.inl.hom s.inr.hom⟩
      (descRel_key hR hα D hc hadmIn hCh s.inl.hom s.inr.hom (hcond s))
  refine ⟨⟨by ext a; exact (forgetRel_lawCRel hR hα D hc hadmIn a).symm⟩,
    ⟨Limits.PushoutCocone.IsColimit.mk _ (fun s => TopCat.ofHom (desc s))
    (fun s => ?_) (fun s => ?_) fun s mm hl hr => ?_⟩⟩
  · ext d
    obtain ⟨q, rfl⟩ := dMk_surjective d
    change descRel hR hα D hc s.inl.hom s.inr.hom (fibLabRel hR q) = s.inl.hom (dMk q)
    by_cases hg : fibLabRel hR q ∈ goodRel C C' N α
    · rw [descRel_good hR hα D hc _ _ _ hg]
      have hS : dMk q ∈ SN D N := by
        rw [mem_SN_iff_cond hα D hc]
        exact hCh _ _ (suppF_subset_image _ _) hg
      rw [hcond s ⟨_, hS⟩]
      congr 1
      apply forgetC_injective
      rw [forgetC_lawCRel, lawD_dMk, forgetC_mk]
      rfl
    · obtain ⟨q', hq'⟩ := exists_cover_of_bad hα hc (forgetLab (fibLabRel hR q)) hg
      rw [descRel_bad hR hα D hc _ _ _ hg q' hq']
      congr 1
      refine dMk_eq_iff.mpr (Prod.ext ?_ ?_)
      · have hx := congrArg (fun z : TLab m N α => (z : (Fin N → Eu m) × (Fin N → ℝ)).1) hq'
        refine QuotientGroup.eq.mpr (mem_attGrp_of_range_eq (range_rot_eq D fun e => ?_))
        obtain ⟨i, hi⟩ := q'.2 e
        obtain ⟨e', he'⟩ := q.2.2 i
        refine ⟨e', ?_⟩
        have hxi := congrFun hx i
        show rot m q.1 (X e') = rot m q'.1.1 (X e)
        rw [← hi, he']
        exact hxi.symm
      · change lawKey (rotLab q'.1.1 q'.1.2.1).1 = lawKey (rotLab q.1 q.2.1).1
        rw [hq']; rfl
  · ext c
    induction c using BLaw.ind with
    | h zc =>
      have hg : (⟨zc.1, zc.2.1, cin_imp hR _ zc.2.2.1, zc.2.2.2⟩ : BalLab m N α C') ∈
          goodRel C C' N α := ((hR.inner _).mp zc.2.2.1).1
      change descRel hR hα D hc s.inl.hom s.inr.hom ⟨zc.1, zc.2.1, cin_imp hR _ zc.2.2.1,
        zc.2.2.2⟩ = s.inr.hom (BLaw.mk zc)
      rw [descRel_good hR hα D hc _ _ _ hg]
  · ext y
    induction y using BLaw.ind with
    | h z =>
      change mm.hom (BLaw.mk z) = descRel hR hα D hc s.inl.hom s.inr.hom z
      by_cases hg : z ∈ goodRel C C' N α
      · rw [descRel_good hR hα D hc _ _ _ hg]
        exact ConcreteCategory.congr_hom hr
          (BLaw.mk ⟨z.1, z.2.1, (hR.inner _).mpr ⟨hg, z.2.2.1⟩, z.2.2.2⟩)
      · obtain ⟨q, hq⟩ := exists_cover_of_bad hα hc (forgetLab z) hg
        rw [descRel_bad hR hα D hc _ _ z hg q hq]
        have := ConcreteCategory.congr_hom hl (dMk (q.1 : SOg m × Fib X N α))
        refine Eq.trans ?_ this
        change mm.hom (BLaw.mk z) = mm.hom (lawDRel hR (dMk (q.1 : SOg m × Fib X N α)))
        congr 1
        rw [lawDRel_dMk]
        refine BLaw.mk_eq_mk_iff.mpr ?_
        change lawKey z.1 = lawKey (rotLab q.1.1 q.1.2.1).1
        rw [hq]; rfl

end Rel

/-! ## From a pushout along `S_N ⊂ D_N` to `Q ∪_f D` -/

section Glue

variable {P A Q : Type} [TopologicalSpace P] [TopologicalSpace A] [TopologicalSpace Q]
  (D : AttData m α X) (hN : Fintype.card ι ≤ N)

theorem isEmbedding_snIncl : IsEmbedding (TopCat.ofHom (snIncl D N)).hom :=
  IsEmbedding.subtypeVal

theorem hep_snIncl :
    TauCeti.HasHomotopyExtensionProperty (Set.range (TopCat.ofHom (snIncl D N)).hom) := by
  change TauCeti.HasHomotopyExtensionProperty (Set.range (Subtype.val : SN D N → DN X N α))
  rw [Subtype.range_coe]; exact hasHomotopyExtensionProperty_SN D

/-- The map `Q ∪_{f ∘ merge} D_N → Q ∪_f D` induced by the merge map. -/
def mergeAtt (f : C(SStar D.inj, Q)) :
    C(AttSp (SN D N) (f.comp (mergeS D)), AttSp (SStar D.inj) f) :=
  attDesc (SN D N) (f.comp (mergeS D)) ((attDk (SStar D.inj) f).comp (merge D))
    (attIn (SStar D.inj) f) fun s => attDk_of_mem (SStar D.inj) f s.2

include hN in
theorem exists_hequiv_mergeAtt (f : C(SStar D.inj, Q)) :
    ∃ e : AttSp (SN D N) (f.comp (mergeS D)) ≃ₕ AttSp (SStar D.inj) f,
      e.toFun = mergeAtt D f := by
  refine TopComb.exists_homotopyEquiv_of_isPushout_of_isPushout
    (isPushout_attSp (SN D N) (f.comp (mergeS D))) (isPushout_attSp (SStar D.inj) f)
    IsEmbedding.subtypeVal ?_ IsEmbedding.subtypeVal ?_ (sEquiv D hN) (dEquiv D hN)
    (ContinuousMap.HomotopyEquiv.refl Q) (mergeAtt D f) (fun a => rfl) (fun a => rfl)
    (fun d => rfl) (fun z => rfl)
  · change TauCeti.HasHomotopyExtensionProperty (Set.range (Subtype.val : SN D N → DN X N α))
    rw [Subtype.range_coe]; exact hasHomotopyExtensionProperty_SN D
  · change TauCeti.HasHomotopyExtensionProperty
      (Set.range (Subtype.val : SStar D.inj → DStar D.inj))
    rw [Subtype.range_coe]
    exact hasHomotopyExtensionProperty_sStar D.inj D.intPt

include hN in
/-- **A pushout along `S_N ⊂ D_N` is equivalent to an attachment of `D` along `S`.** Let `P` be
the pushout of `A ← S_N → D_N` along `a`, let `h : A ≃ Q` be a homotopy equivalence and let
`f : S → Q` be such that `h ∘ a` is homotopic to `f ∘ merge`. Then `P ≃ Q ∪_f D`, by an
equivalence extending `h`. -/
theorem exists_hequiv_attSp {a : C(SN D N, A)} {lD : C(DN X N α, P)} {κ : C(A, P)}
    (hP : IsPushout (TopCat.ofHom (snIncl D N)) (TopCat.ofHom a) (TopCat.ofHom lD)
      (TopCat.ofHom κ))
    (h : A ≃ₕ Q) (f : C(SStar D.inj, Q)) (hf : (h.toFun.comp a).Homotopic (f.comp (mergeS D))) :
    ∃ e : P ≃ₕ AttSp (SStar D.inj) f, ∀ z, e (κ z) = attIn (SStar D.inj) f (h z) := by
  obtain ⟨E₁, hE₁⟩ := TopComb.exists_homotopyEquiv_attach_of_homotopic hP
    (isPushout_attSp (SN D N) (f.comp (mergeS D))) (isEmbedding_snIncl D) (hep_snIncl D) h hf
  obtain ⟨E₂, hE₂⟩ := exists_hequiv_mergeAtt D hN f
  refine ⟨E₁.trans E₂, fun z => ?_⟩
  change E₂.toFun (E₁ (κ z)) = _
  rw [hE₂]
  have := hE₁ z
  change E₁ (κ z) = attIn (SN D N) (f.comp (mergeS D)) (h z) at this
  rw [this]
  rfl

end Glue

/-! ## Padding through attaching pushouts -/

section Pad

variable (hα : BandParam m α) (D : AttData m α X)

theorem padD_mem_SN (s : SN D N) : padD hα s.1 ∈ SN D (N + 1) := by
  change merge D (padD hα s.1) ∈ SStar D.inj
  rw [merge_padD]; exact s.2

/-- Padding of the boundaries `S_N → S_{N+1}`. -/
def padS : C(SN D N, SN D (N + 1)) :=
  ⟨fun s => ⟨padD hα s.1, padD_mem_SN hα D s⟩,
    ((padD hα).continuous.comp continuous_subtype_val).subtype_mk _⟩

include D in
theorem exists_hequiv_padD (hN : Fintype.card ι ≤ N) :
    ∃ e : DN X N α ≃ₕ DN X (N + 1) α, e.toFun = padD hα := by
  set e := dEquiv D hN
  set e' := dEquiv D (hN.trans N.le_succ)
  refine hequiv_of_homotopic' (e.trans e'.symm) (padD hα) ?_
  have h1 : e'.toFun.comp (padD hα) = e.toFun :=
    ContinuousMap.ext fun d => merge_padD hα D d
  have := (e'.left_inv.symm).comp (ContinuousMap.Homotopic.refl (padD hα))
  rw [ContinuousMap.id_comp, ContinuousMap.comp_assoc, h1] at this
  exact this

theorem exists_hequiv_padS (hN : Fintype.card ι ≤ N) :
    ∃ e : SN D N ≃ₕ SN D (N + 1), e.toFun = padS hα D := by
  set e := sEquiv D hN
  set e' := sEquiv D (hN.trans N.le_succ)
  refine hequiv_of_homotopic' (e.trans e'.symm) (padS hα D) ?_
  have h1 : e'.toFun.comp (padS hα D) = e.toFun :=
    ContinuousMap.ext fun s => Subtype.ext (merge_padD hα D s.1)
  have := (e'.left_inv.symm).comp (ContinuousMap.Homotopic.refl (padS hα D))
  rw [ContinuousMap.id_comp, ContinuousMap.comp_assoc, h1] at this
  exact this

/-- **Padding through attaching pushouts.** If the padding maps commute with the attaching maps,
the law maps and the inclusions of two pushouts of `A ← S_N → D_N` and `A' ← S_{N+1} → D_{N+1}`,
and padding `A → A'` is a homotopy equivalence, then padding `P → P'` is a homotopy
equivalence. -/
theorem exists_pad_hequiv (hN : Fintype.card ι ≤ N) {P P' A A' : Type} [TopologicalSpace P]
    [TopologicalSpace P'] [TopologicalSpace A] [TopologicalSpace A'] {a : C(SN D N, A)}
    {a' : C(SN D (N + 1), A')} {lD : C(DN X N α, P)} {lD' : C(DN X (N + 1) α, P')}
    {κ : C(A, P)} {κ' : C(A', P')}
    (hP : IsPushout (TopCat.ofHom (snIncl D N)) (TopCat.ofHom a) (TopCat.ofHom lD)
      (TopCat.ofHom κ))
    (hP' : IsPushout (TopCat.ofHom (snIncl D (N + 1))) (TopCat.ofHom a') (TopCat.ofHom lD')
      (TopCat.ofHom κ'))
    (pA : C(A, A')) (hpA : ∃ e : A ≃ₕ A', e.toFun = pA) (pP : C(P, P'))
    (ha : ∀ s, a' (padS hα D s) = pA (a s)) (hκ : ∀ z, pP (κ z) = κ' (pA z))
    (hl : ∀ d, pP (lD d) = lD' (padD hα d)) :
    ∃ e : P ≃ₕ P', e.toFun = pP := by
  obtain ⟨eS, heS⟩ := exists_hequiv_padS hα D hN
  obtain ⟨eD, heD⟩ := exists_hequiv_padD hα D hN
  obtain ⟨eA, heA⟩ := hpA
  refine TopComb.exists_homotopyEquiv_of_isPushout_of_isPushout hP hP'
    (isEmbedding_snIncl D) (hep_snIncl D) (isEmbedding_snIncl D) (hep_snIncl D) eS eD eA pP
    (fun s => ?_) (fun s => ?_) (fun d => ?_) (fun z => ?_)
  · change eD s.1 = (eS s).1
    rw [show (eD : DN X N α → DN X (N + 1) α) = padD hα from congrArg DFunLike.coe heD,
      show (eS : SN D N → SN D (N + 1)) = padS hα D from congrArg DFunLike.coe heS]
    rfl
  · change eA (a s) = a' (eS s)
    rw [show (eA : A → A') = pA from congrArg DFunLike.coe heA,
      show (eS : SN D N → SN D (N + 1)) = padS hα D from congrArg DFunLike.coe heS, ha]
  · change pP (lD d) = lD' (eD d)
    rw [show (eD : DN X N α → DN X (N + 1) α) = padD hα from congrArg DFunLike.coe heD, hl]
  · change pP (κ z) = κ' (eA z)
    rw [show (eA : A → A') = pA from congrArg DFunLike.coe heA, hκ]

end Pad

end SphericalRips.Attach
