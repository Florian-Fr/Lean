import SphericalRips.RipsAttachPush

/-!
# The attaching pushout `B'_N(t) = B'^C_N(t) ∪_{S_N} D_N`

Manuscript, Lemma `lem:attach` (one rigid configuration, non-merging law spaces, split-weight
fibres). Under `AttData m α X`, `AttCond C X α`, admissibility `CAdm m N α C` and heredity of `C`:

* `lawC : S_N → B'^C_N`: boundary laws have property `C` (`mem_SN_iff_cond`), so the law map on
  `S_N` factors through the closed embedding `forgetC` (`forgetC_lawC`);
* `isPushout_attach`: the square

```
  S_N ──incl──▶ D_N
   │ lawC        │ lawD
   ▼             ▼
 B'^C_N ─forgetC─▶ B'_N
```

  is a pushout in `TopCat`. Together with the cofibration `S_N ⊂ D_N` (`RipsAttachCollar`) it is a
  homotopy pushout, in the form consumed by the gluing lemma
  `TopComb.exists_homotopyEquiv_of_isPushout_of_isPushout`.
-/

noncomputable section

open CategoryTheory Finset Topology
open scoped RealInnerProductSpace

namespace SphericalRips.Attach

open SphericalRips.AttHom SphericalRips.Law

variable {m N : ℕ} {α : ℝ} {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Eu m}
  {C : Finset (Eu m) → Prop}

/-- A map continuous on a clopen set and on its complement is continuous. -/
theorem continuous_of_isClopen {Y W : Type*} [TopologicalSpace Y] [TopologicalSpace W]
    {s : Set Y} (hs : IsClopen s) {F : Y → W} (h1 : ContinuousOn F s) (h2 : ContinuousOn F sᶜ) :
    Continuous F := by
  rw [continuous_iff_continuousAt]
  intro y
  by_cases hy : y ∈ s
  · exact h1.continuousAt (hs.isOpen.mem_nhds hy)
  · exact h2.continuousAt (hs.isClosed.isOpen_compl.mem_nhds hy)

omit [Fintype ι] [DecidableEq ι] in
theorem wt_ne_zero_iff (g : SOg m) (w : Fib X N α) (e : ι) :
    wt w e ≠ 0 ↔ rot m g (X e) ∈ suppF (fun i => rot m g (fx w i)) (fp w) := by
  classical
  rw [mem_suppF]
  constructor
  · intro he
    by_contra hne
    push Not at hne
    refine he ?_
    rw [wt, mass]
    refine sum_eq_zero fun i _ => ?_
    split_ifs with h
    · exact hne i (by rw [h])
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

omit [Fintype ι] [DecidableEq ι] in
/-- With no vanishing merged weight, the support of `g w` is the whole copy `g X`. -/
theorem suppF_eq_copy (g : SOg m) (w : Fib X N α) (h : ∀ e, wt w e ≠ 0) :
    (suppF (fun i => rot m g (fx w i)) (fp w) : Set (Eu m)) =
      Set.range fun e => rot m g (X e) := by
  ext v
  constructor
  · intro hv
    obtain ⟨i, rfl, -⟩ := mem_suppF.mp hv
    obtain ⟨e, he⟩ := w.2 i
    exact ⟨e, by simp only; rw [he]⟩
  · rintro ⟨e, rfl⟩
    exact (wt_ne_zero_iff g w e).mp (h e)

omit [DecidableEq ι] in
/-- A rotated copy of `X` inside another rotated copy is that copy. -/
theorem range_rot_eq (D : AttData m α X) {g g' : SOg m}
    (h : ∀ e, rot m g' (X e) ∈ Set.range fun e => rot m g (X e)) :
    (Set.range fun e => rot m g' (X e)) = Set.range fun e => rot m g (X e) := by
  choose φ hφ using h
  have hinj : Function.Injective φ := fun a b hab => D.inj ((rot m g').injective
    ((hφ a).symm.trans ((congrArg (fun e => rot m g (X e)) hab).trans (hφ b))))
  have hsurj := Finite.injective_iff_surjective.mp hinj
  ext v
  constructor
  · rintro ⟨e, rfl⟩; exact ⟨φ e, hφ e⟩
  · rintro ⟨e, rfl⟩
    obtain ⟨a, rfl⟩ := hsurj e
    exact ⟨a, (hφ a).symm⟩

section Lemma

variable (hα : BandParam m α) (D : AttData m α X) (hc : AttCond C X α)

include hα D hc in
/-- **Boundary laws are the laws with property `C`.** -/
theorem mem_SN_iff_cond (q : SOg m × Fib X N α) :
    dMk q ∈ SN D N ↔ C (suppF (fun i => rot m q.1 (fx q.2 i)) (fp q.2)) := by
  rw [dMk_mem_SN_iff, suppF_cond_iff hα D hc]

include hα D hc in
theorem lawD_mem_range (a : SN D N) :
    lawD X N α a.1 ∈ Set.range (forgetC : BLaw m N α C → TLaw m N α) := by
  obtain ⟨d, hd⟩ := a
  obtain ⟨q, rfl⟩ := dMk_surjective d
  have hC := (mem_SN_iff_cond hα D hc q).mp hd
  set z := rotLab q.1 q.2.1
  refine ⟨BLaw.mk ⟨_, cleanX_mem hα z hC⟩, ?_⟩
  rw [forgetC_mk, lawD_dMk]
  exact BLaw.mk_eq_mk_iff.mpr (lawKey_cleanX z)

/-- **The law map on the boundary, `S_N → B'^C_N`.** -/
def lawC (hadm : CAdm m N α C) : C(SN D N, BLaw m N α C) :=
  ⟨fun a => (lawD_mem_range hα D hc a).choose, by
    rw [(isClosedEmbedding_forgetC hα hadm.cClosed).isEmbedding.continuous_iff]
    have : (forgetC ∘ fun a : SN D N => (lawD_mem_range hα D hc a).choose) =
        fun a : SN D N => lawD X N α a.1 :=
      funext fun a => (lawD_mem_range hα D hc a).choose_spec
    rw [this]
    exact (lawD X N α).continuous.comp continuous_subtype_val⟩

theorem forgetC_lawC (hadm : CAdm m N α C) (a : SN D N) :
    forgetC (lawC hα D hc hadm a) = lawD X N α a.1 :=
  (lawD_mem_range hα D hc a).choose_spec

/-! ### The bad labeled tuples -/

/-- The labeled tuples failing `C`. -/
def goodSet (C : Finset (Eu m) → Prop) (N : ℕ) (α : ℝ) : Set (TLab m N α) :=
  {z | C (univ.image z.1.1)}

include hα in
theorem isClopen_goodSet (hadm : CAdm m N α C) : IsClopen (goodSet C N α) := by
  have hcont : Continuous fun z : TLab m N α => (⟨z.1.1, z.2.1⟩ : bandTup m (Fin N) α) :=
    (continuous_fst.comp continuous_subtype_val).subtype_mk _
  convert hadm.preimage hcont using 1
  ext z
  simp only [goodSet, Set.mem_ofPred_eq, Set.mem_preimage]
  exact ⟨fun h => ⟨fullPosSpan_of_mem hα z.2.1 z.2.2.2, h⟩, fun h => h.2⟩

/-- The pairs `(g, w)` with `w` covering `X`. -/
def coverSet (X : ι → Eu m) (N : ℕ) (α : ℝ) : Set (SOg m × Fib X N α) :=
  {q | ∀ e, ∃ i, fx q.2 i = X e}

omit [Fintype ι] [DecidableEq ι] in
theorem isClosed_coverSet : IsClosed (coverSet X N α) := by
  have : coverSet X N α = ⋂ e, ⋃ i, {q : SOg m × Fib X N α | fx q.2 i = X e} := by
    ext q; simp [coverSet]
  rw [this]
  exact isClosed_iInter fun e => isClosed_iUnion_of_finite fun i =>
    isClosed_eq ((continuous_apply i).comp (continuous_fx.comp continuous_snd)) continuous_const

omit [Fintype ι] [DecidableEq ι] in
include hα hc in
theorem rotLab_not_good (q : coverSet X N α) : rotLab q.1.1 q.1.2.1 ∉ goodSet C N α := by
  intro hg
  have hx := (rotLab q.1.1 q.1.2.1).2
  refine (hc.fail _ hx.1 (fullPosSpan_of_mem hα hx.1 hx.2.2)).mpr ⟨q.1.1, fun e => ?_⟩ hg
  obtain ⟨i, hi⟩ := q.2 e
  exact ⟨i, by change rot m q.1.1 (fx q.1.2 i) = _; rw [hi]⟩

/-- The covering of the bad tuples by `SO(m) × F_N`. -/
def badCover : C(coverSet X N α, ↥(goodSet C N α)ᶜ) :=
  ⟨fun q => ⟨rotLab q.1.1 q.1.2.1, rotLab_not_good hα hc q⟩, by
    refine Continuous.subtype_mk ?_ _
    have h1 : Continuous fun q : coverSet X N α => (q.1.1, q.1.2.1) :=
      (continuous_fst.comp continuous_subtype_val).prodMk
        (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))
    exact continuous_rotLab.comp (f := fun q : coverSet X N α => (q.1.1, q.1.2.1)) h1⟩

omit [Fintype ι] [DecidableEq ι] in
theorem badCover_surjective : Function.Surjective (badCover hα hc (N := N)) := by
  rintro ⟨z, hz⟩
  obtain ⟨g, w, hgw, hcov⟩ := exists_bad_rep hα hc z hz
  exact ⟨⟨(g, w), hcov⟩, Subtype.ext hgw⟩

omit [DecidableEq ι] in
theorem isQuotientMap_badCover : IsQuotientMap (badCover hα hc (N := N)) := by
  have hTc : IsCompact (Set.univ : Set (TLab m N α)) :=
    isCompact_iff_isCompact_univ.mp (isCompact_balLab hα (cClosed_true α hα))
  have : CompactSpace (TLab m N α) := ⟨hTc⟩
  have : CompactSpace (Fib X N α) := isCompact_iff_compactSpace.mp isClosed_fibSet.isCompact
  have : CompactSpace (coverSet X N α) :=
    isCompact_iff_compactSpace.mp isClosed_coverSet.isCompact
  exact (badCover hα hc).continuous.isClosedMap.isQuotientMap
    (badCover hα hc).continuous (badCover_surjective hα hc)

omit [DecidableEq ι] in
include D in
theorem badCover_factors :
    Function.FactorsThrough (fun q : coverSet X N α => dMk (q.1 : SOg m × Fib X N α))
      (badCover hα hc) := by
  intro q q' h
  have h1 : rotLab q.1.1 q.1.2.1 = rotLab q'.1.1 q'.1.2.1 := congrArg Subtype.val h
  have hx : (fun i => rot m q.1.1 (fx q.1.2 i)) = fun i => rot m q'.1.1 (fx q'.1.2 i) := by
    have := congrArg (fun z : TLab m N α => (z : (Fin N → Eu m) × (Fin N → ℝ)).1) h1
    exact this
  have hp : fp q.1.2 = fp q'.1.2 := by
    have := congrArg (fun z : TLab m N α => (z : (Fin N → Eu m) × (Fin N → ℝ)).2) h1
    exact this
  refine dMk_eq_iff.mpr (Prod.ext ?_ ?_)
  · refine QuotientGroup.eq.mpr (mem_attGrp_of_range_eq (range_rot_eq D fun e => ?_))
    obtain ⟨i, hi⟩ := q.2 e
    obtain ⟨e', he'⟩ := q'.1.2.2 i
    refine ⟨e', ?_⟩
    show rot m q'.1.1 (X e') = rot m q.1.1 (X e)
    rw [← hi, he']
    exact (congrFun hx i).symm
  · change lawKey (fun i => rot m q.1.1 (fx q.1.2 i), fp q.1.2) =
      lawKey (fun i => rot m q'.1.1 (fx q'.1.2 i), fp q'.1.2)
    rw [hx, hp]

/-- The bad tuples, mapped to `D_N`. -/
def toD : C(↥(goodSet C N α)ᶜ, DN X N α) :=
  (isQuotientMap_badCover hα hc).lift ⟨fun q => dMk (q.1 : SOg m × Fib X N α),
    continuous_dMk.comp continuous_subtype_val⟩ (badCover_factors hα D hc)

omit [DecidableEq ι] in
theorem toD_badCover (q : coverSet X N α) :
    toD hα D hc (badCover hα hc q) = dMk (q.1 : SOg m × Fib X N α) := by
  have := (isQuotientMap_badCover hα hc).lift_comp
    (⟨fun q => dMk (q.1 : SOg m × Fib X N α), continuous_dMk.comp continuous_subtype_val⟩ :
      C(coverSet X N α, DN X N α)) (badCover_factors hα D hc)
  exact ContinuousMap.congr_fun this q

end Lemma


/-! ### The universal property -/

section Pushout

variable (hα : BandParam m α) (D : AttData m α X) (hc : AttCond C X α) (hadm : CAdm m N α C)

/-- The inclusion `S_N → D_N`. -/
def snIncl (D : AttData m α X) (N : ℕ) : C(SN D N, DN X N α) :=
  ⟨Subtype.val, continuous_subtype_val⟩

open scoped Classical in
/-- The candidate map out of `E_N`: through `B'^C_N` on the tuples with property `C`, through
`D_N` on the others. -/
def descFun {W : Type} [TopologicalSpace W] (u : C(DN X N α, W)) (v : C(BLaw m N α C, W))
    (z : TLab m N α) : W :=
  if h : z ∈ goodSet C N α then v (BLaw.mk ⟨z.1, z.2.1, h, z.2.2.2⟩)
  else u (toD hα D hc ⟨z, h⟩)

omit [DecidableEq ι] in
theorem descFun_good {W : Type} [TopologicalSpace W] (u : C(DN X N α, W))
    (v : C(BLaw m N α C, W)) (z : TLab m N α) (h : z ∈ goodSet C N α) :
    descFun hα D hc u v z = v (BLaw.mk ⟨z.1, z.2.1, h, z.2.2.2⟩) := by
  simp [descFun, h]

omit [DecidableEq ι] in
theorem descFun_bad {W : Type} [TopologicalSpace W] (u : C(DN X N α, W))
    (v : C(BLaw m N α C, W)) (q : coverSet X N α) :
    descFun hα D hc u v (rotLab q.1.1 q.1.2.1) = u (dMk (q.1 : SOg m × Fib X N α)) := by
  have h := rotLab_not_good hα hc q
  simp only [descFun, h, dite_false]
  rw [← toD_badCover hα D hc q]
  rfl

omit [DecidableEq ι] in
include hadm in
theorem continuous_descFun {W : Type} [TopologicalSpace W] (u : C(DN X N α, W))
    (v : C(BLaw m N α C, W)) : Continuous (descFun hα D hc u v) := by
  refine continuous_of_isClopen (isClopen_goodSet hα hadm) ?_ ?_
  · rw [continuousOn_iff_continuous_domRestrict]
    have : (goodSet C N α).domRestrict (descFun hα D hc u v) =
        fun z => v (BLaw.mk ⟨z.1.1, z.1.2.1, z.2, z.1.2.2.2⟩) :=
      funext fun z => descFun_good hα D hc u v z.1 z.2
    rw [this]
    exact v.continuous.comp (BLaw.continuous_mk.comp
      ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _))
  · rw [continuousOn_iff_continuous_domRestrict]
    have : (goodSet C N α)ᶜ.domRestrict (descFun hα D hc u v) = fun z => u (toD hα D hc z) :=
      funext fun z => by
        change descFun hα D hc u v z.1 = _
        have h : (z : TLab m N α) ∉ goodSet C N α := z.2
        simp only [descFun, h, dite_false]
    rw [this]
    exact u.continuous.comp (toD hα D hc).continuous

omit [Fintype ι] [DecidableEq ι] in
include hα hc in
/-- Every bad tuple is a rotated covering fibre point. -/
theorem exists_cover_of_bad (z : TLab m N α) (h : z ∉ goodSet C N α) :
    ∃ q : coverSet X N α, rotLab q.1.1 q.1.2.1 = z := by
  obtain ⟨q, hq⟩ := badCover_surjective hα hc (N := N) ⟨z, h⟩
  exact ⟨q, congrArg Subtype.val hq⟩

theorem suppF_subset_image (x : Fin N → Eu m) (p : Fin N → ℝ) : suppF x p ⊆ univ.image x :=
  image_subset_image (filter_subset _ _)

include hα D hc in
theorem mem_SN_iff_cond' (q : coverSet X N α) :
    dMk (q.1 : SOg m × Fib X N α) ∈ SN D N ↔
      C (suppF (rotLab q.1.1 q.1.2.1).1.1 (rotLab q.1.1 q.1.2.1).1.2) :=
  mem_SN_iff_cond hα D hc q.1

theorem u_eq_v_of_SN {W : Type} [TopologicalSpace W] (u : C(DN X N α, W))
    (v : C(BLaw m N α C, W)) (hcomp : ∀ a : SN D N, u a.1 = v (lawC hα D hc hadm a))
    (a : SN D N) (zc : BalLab m N α C) (hk : lawD X N α a.1 = BLaw.mk (forgetLab zc)) :
    u a.1 = v (BLaw.mk zc) := by
  rw [hcomp a]
  congr 1
  apply forgetC_injective
  rw [forgetC_lawC, hk]
  rfl

include hadm in
theorem descFun_key (hCh : Hereditary C) {W : Type} [TopologicalSpace W] (u : C(DN X N α, W))
    (v : C(BLaw m N α C, W)) (hcomp : ∀ a : SN D N, u a.1 = v (lawC hα D hc hadm a))
    (z z' : TLab m N α) (hk : lawKey z.1 = lawKey z'.1) :
    descFun hα D hc u v z = descFun hα D hc u v z' := by
  have hsupp : suppF z.1.1 z.1.2 = suppF z'.1.1 z'.1.2 := suppF_eq_of_lawKey_eq hk
  -- good against bad
  have hgb : ∀ (y y' : TLab m N α), lawKey y.1 = lawKey y'.1 → (hy : y ∈ goodSet C N α) →
      y' ∉ goodSet C N α → descFun hα D hc u v y = descFun hα D hc u v y' := by
    intro y y' hyy hy hy'
    obtain ⟨q', rfl⟩ := exists_cover_of_bad hα hc y' hy'
    rw [descFun_good hα D hc u v y hy, descFun_bad]
    have hS : dMk (q'.1 : SOg m × Fib X N α) ∈ SN D N := by
      rw [mem_SN_iff_cond' hα D hc]
      have e : suppF (rotLab q'.1.1 q'.1.2.1).1.1 (rotLab q'.1.1 q'.1.2.1).1.2 =
          suppF y.1.1 y.1.2 := (suppF_eq_of_lawKey_eq hyy).symm
      rw [e]
      exact hCh _ _ (suppF_subset_image _ _) hy
    refine (u_eq_v_of_SN hα D hc hadm u v hcomp ⟨_, hS⟩ ⟨y.1, y.2.1, hy, y.2.2.2⟩ ?_).symm
    rw [lawD_dMk]
    exact BLaw.mk_eq_mk_iff.mpr hyy.symm
  by_cases hz : z ∈ goodSet C N α <;> by_cases hz' : z' ∈ goodSet C N α
  · rw [descFun_good hα D hc u v z hz, descFun_good hα D hc u v z' hz']
    exact congrArg v (BLaw.mk_eq_mk_iff.mpr hk)
  · exact hgb z z' hk hz hz'
  · exact (hgb z' z hk.symm hz' hz).symm
  · obtain ⟨q, rfl⟩ := exists_cover_of_bad hα hc z hz
    obtain ⟨q', rfl⟩ := exists_cover_of_bad hα hc z' hz'
    rw [descFun_bad, descFun_bad]
    by_cases hS : C (suppF (rotLab q.1.1 q.1.2.1).1.1 (rotLab q.1.1 q.1.2.1).1.2)
    · have h1 := (mem_SN_iff_cond' hα D hc q).mpr hS
      have h2 := (mem_SN_iff_cond' hα D hc q').mpr (hsupp ▸ hS)
      rw [hcomp ⟨_, h1⟩, hcomp ⟨_, h2⟩]
      congr 1
      apply forgetC_injective
      rw [forgetC_lawC, forgetC_lawC, lawD_dMk, lawD_dMk]
      exact BLaw.mk_eq_mk_iff.mpr hk
    · have h1 := mt (mem_SN_iff_cond' hα D hc q).mp hS
      have h2 := mt (mem_SN_iff_cond' hα D hc q').mp (hsupp ▸ hS)
      rw [dMk_mem_SN_iff] at h1 h2
      push Not at h1 h2
      congr 1
      refine dMk_eq_iff.mpr (Prod.ext ?_ hk)
      have e1 := suppF_eq_copy q.1.1 q.1.2 h1
      have e2 := suppF_eq_copy q'.1.1 q'.1.2 h2
      refine QuotientGroup.eq.mpr (mem_attGrp_of_range_eq ?_)
      rw [← e1, ← e2]
      exact congrArg (fun S : Finset (Eu m) => (S : Set (Eu m))) hsupp

/-- **Lemma `lem:attach`** (one rigid configuration, non-merging law spaces): `B'_N(t)` is the
pushout of `B'^C_N(t) ← S_N → D_N`, the split-weight disk bundle attached along the law map of its
boundary. -/
theorem isPushout_attach (hCh : Hereditary C) :
    IsPushout (TopCat.ofHom (snIncl D N)) (TopCat.ofHom (lawC hα D hc hadm))
      (TopCat.ofHom (lawD X N α)) (TopCat.ofHom forgetC) := by
  have hcond : ∀ (s : Limits.PushoutCocone (TopCat.ofHom (snIncl D N))
      (TopCat.ofHom (lawC hα D hc hadm))) (a : SN D N),
      s.inl.hom a.1 = s.inr.hom (lawC hα D hc hadm a) :=
    fun s a => ConcreteCategory.congr_hom s.condition a
  let desc : ∀ s : Limits.PushoutCocone (TopCat.ofHom (snIncl D N))
      (TopCat.ofHom (lawC hα D hc hadm)), C(TLaw m N α, s.pt) := fun s =>
    BLaw.lift ⟨descFun hα D hc s.inl.hom s.inr.hom,
      continuous_descFun hα D hc hadm s.inl.hom s.inr.hom⟩
      (descFun_key hα D hc hadm hCh s.inl.hom s.inr.hom (hcond s))
  refine ⟨⟨by ext a; exact (forgetC_lawC hα D hc hadm a).symm⟩,
    ⟨Limits.PushoutCocone.IsColimit.mk _ (fun s => TopCat.ofHom (desc s))
    (fun s => ?_) (fun s => ?_) fun s mm hl hr => ?_⟩⟩
  · ext d
    obtain ⟨q, rfl⟩ := dMk_surjective d
    change descFun hα D hc s.inl.hom s.inr.hom (rotLab q.1 q.2.1) = s.inl.hom (dMk q)
    by_cases hg : rotLab q.1 q.2.1 ∈ goodSet C N α
    · rw [descFun_good hα D hc _ _ _ hg]
      have hS : dMk q ∈ SN D N := by
        rw [mem_SN_iff_cond hα D hc]
        exact hCh _ _ (suppF_subset_image _ _) hg
      exact (u_eq_v_of_SN hα D hc hadm _ _ (hcond s) ⟨_, hS⟩ _ rfl).symm
    · obtain ⟨q', hq'⟩ := exists_cover_of_bad hα hc _ hg
      rw [← hq', descFun_bad]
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
        rw [hq']
  · ext c
    induction c using BLaw.ind with
    | h zc =>
      change descFun hα D hc s.inl.hom s.inr.hom (forgetLab zc) = s.inr.hom (BLaw.mk zc)
      rw [descFun_good hα D hc _ _ _ zc.2.2.1]
      rfl
  · ext y
    induction y using BLaw.ind with
    | h z =>
      change mm.hom (BLaw.mk z) = descFun hα D hc s.inl.hom s.inr.hom z
      by_cases hg : z ∈ goodSet C N α
      · rw [descFun_good hα D hc _ _ _ hg]
        exact ConcreteCategory.congr_hom hr (BLaw.mk ⟨z.1, z.2.1, hg, z.2.2.2⟩)
      · obtain ⟨q, rfl⟩ := exists_cover_of_bad hα hc z hg
        rw [descFun_bad]
        exact ConcreteCategory.congr_hom hl (dMk (q.1 : SOg m × Fib X N α))

end Pushout

end SphericalRips.Attach
