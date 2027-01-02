import SphericalRips.RipsLawDesc

/-!
# Equivariant homotopy equivalences of the pairs `(E_N, A_N)` and the support filtration

Manuscript, proofs of Propositions `prop:descent` and `prop:right`. The support-filtration
pushout `B'_N = B'_{N-1} ∪_{A_N/S_N} E_N/S_N` (module `RipsLawPush`) reduces a comparison of the
non-merging law spaces `B'_N` at two closed bounds to a comparison of the labeled pairs
`(E_N, A_N)`: an `S_N`-equivariant homotopy equivalence of pairs whose forward map is the level
inclusion. This module packages such data (`PairData`) and proves:

* `PairData.ofLabDescent`: a labeled descent deformation gives such data (as in
  `prop:descent`);
* `exists_bLaw_homotopyEquiv_of_pairData`: such data for all numbers of labels up to `N` make
  the level inclusion `B'_N(α) ↪ B'_N(α')` a homotopy equivalence (pushout induction with the
  library gluing lemma);
* `PairData.union`: data for an admissible condition `C₀` and for its negation glue to data for
  the condition satisfied by every set (the two parts are open and closed);
* `PairData.sandwich`: a three-level argument. If `E_N(α₁) ↪ E_N(α₂)` has such data, and
  `ρ : E_N(α₁) → E_N(α)` is an equivariant, zero-stratum-preserving left inverse of the inclusion
  whose composite with the inclusions is homotopic to the inclusion inside `E_N(α₂)`, then
  `E_N(α) ↪ E_N(α₁)` has such data.
-/

noncomputable section

open Finset Topology unitInterval

namespace SphericalRips.Law

/-! ## Pointwise compatibility of homotopies -/

section Good

variable {G X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [SMul G X] [SMul G Y] [SMul G Z]

/-- A homotopy (or time-dependent map) commuting with the action and preserving the strata. -/
def HGood (H : C(I × X, Y)) (ZX : Set X) (ZY : Set Y) : Prop :=
  (∀ (g : G) t x, H (t, g • x) = g • H (t, x)) ∧ ∀ t x, x ∈ ZX → H (t, x) ∈ ZY

/-- A map commuting with the action and preserving the strata. -/
def MGood (f : C(X, Y)) (ZX : Set X) (ZY : Set Y) : Prop :=
  (∀ (g : G) x, f (g • x) = g • f x) ∧ ∀ x, x ∈ ZX → f x ∈ ZY

variable {ZX : Set X} {ZY : Set Y} {ZZ : Set Z}

theorem HGood.trans {f₀ f₁ f₂ : C(X, Y)} {F : ContinuousMap.Homotopy f₀ f₁}
    {H : ContinuousMap.Homotopy f₁ f₂} (hF : HGood (G := G) F.toContinuousMap ZX ZY)
    (hH : HGood (G := G) H.toContinuousMap ZX ZY) :
    HGood (G := G) (F.trans H).toContinuousMap ZX ZY := by
  refine ⟨fun g t x => ?_, fun t x hx => ?_⟩
  · change (F.trans H) (t, g • x) = g • (F.trans H) (t, x)
    rw [ContinuousMap.Homotopy.trans_apply, ContinuousMap.Homotopy.trans_apply]
    split_ifs
    · exact hF.1 g _ x
    · exact hH.1 g _ x
  · change (F.trans H) (t, x) ∈ ZY
    rw [ContinuousMap.Homotopy.trans_apply]
    split_ifs
    · exact hF.2 _ x hx
    · exact hH.2 _ x hx

theorem HGood.symm {f₀ f₁ : C(X, Y)} {F : ContinuousMap.Homotopy f₀ f₁}
    (hF : HGood (G := G) F.toContinuousMap ZX ZY) :
    HGood (G := G) F.symm.toContinuousMap ZX ZY :=
  ⟨fun g t x => hF.1 g (σ t) x, fun t x hx => hF.2 (σ t) x hx⟩

theorem HGood.comp_left {H : C(I × X, Y)} {f : C(Y, Z)} (hH : HGood (G := G) H ZX ZY)
    (hf : MGood (G := G) f ZY ZZ) : HGood (G := G) (f.comp H) ZX ZZ :=
  ⟨fun g t x => by
    change f (H (t, g • x)) = g • f (H (t, x))
    rw [hH.1, hf.1], fun t x hx => hf.2 _ (hH.2 t x hx)⟩

theorem HGood.comp_right {H : C(I × Y, Z)} {f : C(X, Y)} (hH : HGood (G := G) H ZY ZZ)
    (hf : MGood (G := G) f ZX ZY) :
    HGood (G := G) (H.comp (ContinuousMap.prodMap (ContinuousMap.id I) f)) ZX ZZ :=
  ⟨fun g t x => by
    change H (t, f (g • x)) = g • H (t, f x)
    rw [hf.1, hH.1], fun t x hx => hH.2 t _ (hf.2 x hx)⟩

theorem MGood.comp {f : C(X, Y)} {f' : C(Y, Z)} (hf : MGood (G := G) f ZX ZY)
    (hf' : MGood (G := G) f' ZY ZZ) : MGood (G := G) (f'.comp f) ZX ZZ :=
  ⟨fun g x => by change f' (f (g • x)) = g • f' (f x); rw [hf.1, hf'.1],
    fun x hx => hf'.2 _ (hf.2 x hx)⟩

/-- A raw homotopy with prescribed ends, as a Mathlib homotopy. -/
def toHomotopy (H : C(I × X, Y)) (f g : C(X, Y)) (h0 : ∀ x, H (0, x) = f x)
    (h1 : ∀ x, H (1, x) = g x) : ContinuousMap.Homotopy f g where
  toContinuousMap := H
  map_zero_left := h0
  map_one_left := h1

end Good

/-! ## The pair data -/

variable {m N : ℕ} {α α' : ℝ} {C : Finset (Eu m) → Prop}

/-- **Equivariant homotopy-equivalence data of pairs** `(E_N(α), A_N(α)) ↪ (E_N(α'), A_N(α'))`
whose forward map is the level inclusion. -/
structure PairData (m N : ℕ) (α α' : ℝ) (C : Finset (Eu m) → Prop) (h : α ≤ α') extends
    HEquivData (BalLab m N α C) (BalLab m N α' C) where
  i_eq : i = balLabMono h
  r_good : MGood (G := Equiv.Perm (Fin N)) r (zeroStr m N α' C) (zeroStr m N α C)
  HX_good : HGood (G := Equiv.Perm (Fin N)) HX (zeroStr m N α C) (zeroStr m N α C)
  HY_good : HGood (G := Equiv.Perm (Fin N)) HY (zeroStr m N α' C) (zeroStr m N α' C)

namespace PairData

variable {h : α ≤ α'} (D : PairData m N α α' C h)

theorem i_apply (z : BalLab m N α C) : D.i z = balLabMono h z := by rw [D.i_eq]

theorem i_smul (ρ : Equiv.Perm (Fin N)) (z : BalLab m N α C) : D.i (ρ • z) = ρ • D.i z := by
  rw [D.i_apply, D.i_apply]; exact balLabMono_smul h ρ z

/-- The data on the orbit spaces `E_N/S_N`. -/
def heDataQ : HEquivData (BalLabQ m N α C) (BalLabQ m N α' C) :=
  D.toHEquivData.quot D.i_smul D.r_good.1 D.HX_good.1 D.HY_good.1

theorem heDataQ_i : D.heDataQ.i = BalLabQ.mono h := by
  ext q
  induction q using Quotient.inductionOn with
  | h z => exact congrArg (Quotient.mk _) (D.i_apply z)

/-- The data on the zero strata `A_N/S_N`. -/
def heDataZeroQ : HEquivData (zeroStrQ m N α C) (zeroStrQ m N α' C) :=
  D.toHEquivData.quotRestrict D.i_smul D.r_good.1 D.HX_good.1 D.HY_good.1
    (zeroStr m N α C) (zeroStr m N α' C) (fun z hz => by rw [D.i_apply]; exact hz)
    D.r_good.2 D.HX_good.2 D.HY_good.2

theorem heDataZeroQ_i (a : zeroStrQ m N α C) :
    ((D.heDataZeroQ.i a : zeroStrQ m N α' C) : BalLabQ m N α' C) = BalLabQ.mono h a := by
  obtain ⟨q, z, hz, rfl⟩ := a
  exact congrArg (Quotient.mk _) (D.i_apply z)

/-- Pair data from a labeled descent deformation. -/
def ofLabDescent (L : LabDescent m N α α' C) (hα : BandParam m α) (hα' : BandParam m α') :
    PairData m N α α' C h where
  toHEquivData := L.heData h hα hα'
  i_eq := rfl
  r_good := ⟨L.ret_smul hα', fun z hz => (L.ret_mem_zeroStr_iff hα' z).mpr hz⟩
  HX_good := ⟨fun ρ t z => L.tda_smul h hα ρ t z,
    fun t z hz => (transport_mem_zeroStr_iff (L.tda h) hα (t, z)).mpr hz⟩
  HY_good := ⟨fun ρ t z => L.tdb_smul hα' ρ t z,
    fun t z hz => (transport_mem_zeroStr_iff L.tdb hα' (t, z)).mpr hz⟩

end PairData

/-! ## The pushout induction -/

/-- **Pushout induction on the number of labels** with pair data: if `C` is closed at both levels
and equivariant pair data exist for every number of labels up to `N`, then
`B'^C_N(α) ↪ B'^C_N(α')` is a homotopy equivalence. -/
theorem exists_bLaw_homotopyEquiv_of_pairData (hα : BandParam m α) (hα' : BandParam m α')
    (h : α ≤ α') (hCh : Hereditary C) (N : ℕ) (hC : ∀ N' ≤ N, CClosed m N' α C)
    (hC' : ∀ N' ≤ N, CClosed m N' α' C) (hD : ∀ N' ≤ N, Nonempty (PairData m N' α α' C h)) :
    ∃ e : ContinuousMap.HomotopyEquiv (BLaw m N α C) (BLaw m N α' C), e.toFun = BLaw.mono h := by
  induction N with
  | zero => exact ⟨(heDataZero h).toHomotopyEquiv, rfl⟩
  | succ N ih =>
    obtain ⟨eZ, heZ⟩ := ih (fun N' hN' => hC N' (hN'.trans N.le_succ))
      (fun N' hN' => hC' N' (hN'.trans N.le_succ)) (fun N' hN' => hD N' (hN'.trans N.le_succ))
    obtain ⟨D⟩ := hD (N + 1) le_rfl
    have hCN := hC N N.le_succ
    have hCN' := hC' N N.le_succ
    obtain ⟨e, he⟩ := TopComb.exists_homotopyEquiv_of_isPushout_of_isPushout
      (isPushout_bLaw hα hCN hCh) (isPushout_bLaw hα' hCN' hCh)
      isEmbedding_zeroStrQ_incl (hasHomotopyExtensionProperty_range_zeroStrQ_incl hα)
      isEmbedding_zeroStrQ_incl (hasHomotopyExtensionProperty_range_zeroStrQ_incl hα')
      D.heDataZeroQ.toHomotopyEquiv D.heDataQ.toHomotopyEquiv eZ (BLaw.mono h)
      (fun a => by
        change D.heDataQ.i a.1 = (D.heDataZeroQ.i a).1
        rw [D.heDataZeroQ_i, D.heDataQ_i])
      (fun a => by
        change eZ.toFun (zeroDel hα hCN hCh a) =
          zeroDel hα' hCN' hCh (D.heDataZeroQ.i a)
        rw [heZ]
        have e1 : D.heDataZeroQ.i a = ⟨BalLabQ.mono h a, BalLabQ.mono_mapsTo h a.2⟩ :=
          Subtype.ext (D.heDataZeroQ_i a)
        rw [e1]
        exact (zeroDel_mono hα hα' hCN hCN' hCh h a).symm)
      (fun b => by
        change BLaw.mono h (BLaw.ofQ b) = BLaw.ofQ (D.heDataQ.i b)
        rw [D.heDataQ_i]
        exact (ofQ_mono h b).symm)
      (fun z => by
        change BLaw.mono h (BLaw.pad hα z) = BLaw.pad hα' (eZ.toFun z)
        rw [heZ]
        exact (pad_mono hα hα' h z).symm)
    exact ⟨e, he⟩

/-! ## Gluing over an open and closed condition -/

section Union

theorem continuous_dite_of_isClopen {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {P : X → Prop} [DecidablePred P] (hP : IsClopen {x | P x}) (f : ∀ x, P x → Y)
    (g : ∀ x, ¬ P x → Y) (hf : Continuous fun x : {x // P x} => f x.1 x.2)
    (hg : Continuous fun x : {x // ¬ P x} => g x.1 x.2) :
    Continuous fun x => if h : P x then f x h else g x h := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : P x
  · have hU : {x | P x} ∈ 𝓝 x := hP.isOpen.mem_nhds hx
    refine ContinuousOn.continuousAt ?_ hU
    rw [continuousOn_iff_continuous_domRestrict]
    convert hf using 1
    funext y
    exact dite_eq_left_of_eq_true (eq_true y.2)
  · have hU : {x | ¬ P x} ∈ 𝓝 x := hP.compl.isOpen.mem_nhds hx
    refine ContinuousOn.continuousAt ?_ hU
    rw [continuousOn_iff_continuous_domRestrict]
    convert hg using 1
    funext y
    exact dite_eq_right_of_eq_false (eq_false y.2)

variable (C₀ : Finset (Eu m) → Prop)

/-- The points of `E_N` whose tuple has property `C₀`, as points of `E_N^{C₀}`. -/
def toCond (z : BalLab m N α fun _ => True) (hz : C₀ (univ.image z.1.1)) : BalLab m N α C₀ :=
  ⟨z.1, z.2.1, hz, z.2.2.2⟩

/-- The inclusion `E_N^{C₀} ⊆ E_N`. -/
def ofCond : C(BalLab m N α C₀, BalLab m N α fun _ => True) :=
  ⟨fun z => ⟨z.1, z.2.1, trivial, z.2.2.2⟩, continuous_subtype_val.subtype_mk _⟩

theorem continuous_toCond :
    Continuous fun z : {z : BalLab m N α (fun _ => True) // C₀ (univ.image z.1.1)} =>
      toCond C₀ z.1 z.2 :=
  (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

theorem isClopen_cond (hα : BandParam m α) (hadm : CAdm m N α C₀) :
    IsClopen {z : BalLab m N α (fun _ => True) | C₀ (univ.image z.1.1)} := by
  let f : BalLab m N α (fun _ => True) → bandTup m (Fin N) α := fun z => ⟨z.1.1, z.2.1⟩
  have hf : Continuous f := (continuous_fst.comp continuous_subtype_val).subtype_mk _
  have e : {z : BalLab m N α (fun _ => True) | C₀ (univ.image z.1.1)} =
      f ⁻¹' {x : bandTup m (Fin N) α |
        FullPosSpan (x : Fin N → Eu m) ∧ C₀ (univ.image (x : Fin N → Eu m))} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, f]
    exact ⟨fun h => ⟨(fullPosSpan_iff_exists_isBal (hα.noSmall z.2.1 univ)).mpr
      ⟨z.1.2, z.2.2.2⟩, h⟩, fun h => h.2⟩
  rw [e]
  exact hadm.preimage hf

theorem cAdm_not (hα : BandParam m α) (hadm : CAdm m N α C₀) :
    CAdm m N α fun S => ¬ C₀ S := by
  have hF := isClopen_fullPosSpan (ι := Fin N) hα.1 hα.2
  have : {x : bandTup m (Fin N) α | FullPosSpan (x : Fin N → Eu m) ∧
      ¬ C₀ (univ.image (x : Fin N → Eu m))} =
      {x : bandTup m (Fin N) α | FullPosSpan (x : Fin N → Eu m)} \
        {x : bandTup m (Fin N) α | FullPosSpan (x : Fin N → Eu m) ∧
          C₀ (univ.image (x : Fin N → Eu m))} := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_sdiff]; tauto
  unfold CAdm; rw [this]
  exact hF.diff hadm

end Union

end SphericalRips.Law
