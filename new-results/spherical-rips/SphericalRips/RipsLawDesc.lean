import SphericalRips.RipsLawDescE
import TopComb.Homotopy.CofibrationGluing

/-!
# Descent in the balanced law spaces, IV: Proposition `prop:descent` for `B'^C_N`

Manuscript, Proposition `prop:descent`, for the non-merging balanced law spaces `B'^C_N(t)`
(`BLaw` of `RipsLawQuot`, closed pair bound `-cos t`).

**Proposition (`prop:descent`, `bLaw_descent`).** Let `0 < a ≤ b < π` lie in the no-small-circuit
band (`BandParam`), and let `C` be an admissible condition: hereditary (`Hereditary`) and, for
each number `N` of labels, open and closed among the labeled `N`-tuples of diameter at most `b`
with full positive span (`CAdm`). Suppose that no stationary labeled configuration with
property `C` and full positive span has diameter in `[a, b]` (`StationaryC`). Then for every
`N` the inclusion `B'^C_N(a) ↪ B'^C_N(b)` (`BLaw.mono`) is a homotopy equivalence. These
inclusions commute with the padding maps `B'^C_N ↪ B'^C_{N+1}` (`pad_mono`), which is the
compatibility in `N`.

Proof (manuscript, with discrete descent steps and balanced law spaces in place of flows and
triangulations):
the discrete descent on the clopen condition (`exists_descentOn`) gives a `LabDescent`; the
balancing tilt transports the weights (`LabDescent.homotopyEquivQ`, `homotopyEquivZeroQ`); the
support filtration is the pushout `B'_{N+1} = B'_N ∪_{A_{N+1}/S_{N+1}} E_{N+1}/S_{N+1}`
(`isPushout_bLaw`) along the radial-collar cofibration, and the library gluing lemma
(`TopComb.exists_homotopyEquiv_of_isPushout_of_isPushout`) gives the induction on `N`
(`exists_bLaw_homotopyEquiv`, stated for abstract levels and reusable).

* `CAdm`, `cAdm_true`, `cAdm_of_eventually` (local constancy criterion), `CAdm.cClosed`,
  `cClosed_of_le`;
* `StationaryC`, `StationaryC.stationaryDiam`;
* `nonempty_labDescent`: the labeled descent from the hypotheses of `prop:descent`;
* `exists_bLaw_homotopyEquiv`: pushout induction (abstract levels);
* `bLaw_descent`, `bLaw_descent_all`, `bLaw_descent_true`: Proposition `prop:descent`.
-/

noncomputable section

open Real Finset Topology CategoryTheory

namespace SphericalRips.Law

/-! ## Admissible conditions -/

section Admissible

variable {m N : ℕ} {α : ℝ} {C : Finset (Eu m) → Prop}

/-- The labeled tuples with full positive span and property `C`. -/
def condTup (m N : ℕ) (C : Finset (Eu m) → Prop) : Set (Fin N → Eu m) :=
  {x | FullPosSpan x ∧ C (univ.image x)}

/-- The openness-and-closedness clause of an *admissible condition* (manuscript,
Section `sec:laws`): among the labeled `N`-tuples with closed pair bound `-α`, those with full
positive span and property `C` form an open and closed set. (Full positive span is itself open and
closed there, `isClopen_fullPosSpan`, so this is equivalent to `C` being open and closed among the
tuples with full positive span.) -/
def CAdm (m N : ℕ) (α : ℝ) (C : Finset (Eu m) → Prop) : Prop :=
  IsClopen {x : bandTup m (Fin N) α |
    FullPosSpan (x : Fin N → Eu m) ∧ C (univ.image (x : Fin N → Eu m))}

/-- The condition satisfied by every set is admissible. -/
theorem cAdm_true (hα : BandParam m α) : CAdm m N α fun _ => True := by
  simpa [CAdm] using isClopen_fullPosSpan (ι := Fin N) hα.1 hα.2

/-- **Local constancy criterion** for admissibility: if at every tuple of the band with full
positive span, property `C` is locally constant along the band, then `C` is admissible. -/
theorem cAdm_of_eventually (hα : BandParam m α)
    (hloc : ∀ x ∈ bandTup m (Fin N) α, FullPosSpan x →
      ∀ᶠ y in 𝓝 x, y ∈ bandTup m (Fin N) α → (C (univ.image y) ↔ C (univ.image x))) :
    CAdm m N α C := by
  have hlc : IsLocallyConstant fun x : bandTup m (Fin N) α =>
      FullPosSpan (x : Fin N → Eu m) ∧ C (univ.image (x : Fin N → Eu m)) := by
    refine (IsLocallyConstant.iff_eventually_eq _).mpr fun x => ?_
    have hF := (continuous_subtype_val.tendsto x).eventually
      (eventually_fullPosSpan_iff (hα.noSmall x.2 univ))
    by_cases hx : FullPosSpan (x : Fin N → Eu m)
    · have hC := (continuous_subtype_val.tendsto x).eventually (hloc x.1 x.2 hx)
      filter_upwards [hF, hC] with y hy hyC
      exact propext (and_congr hy (hyC y.2))
    · filter_upwards [hF] with y hy
      exact propext ⟨fun h => absurd (hy.mp h.1) hx, fun h => absurd h.1 hx⟩
  simpa [CAdm] using hlc.isClopen_fiber True

/-- An admissible condition is closed in the sense of `RipsLawSpace` (`CClosed`). -/
theorem CAdm.cClosed (h : CAdm m N α C) : CClosed m N α C := by
  have hc := (isClosed_bandTup (m := m) (ι := Fin N) α).isClosedEmbedding_subtypeVal.isClosedMap
    _ h.isClosed
  unfold CClosed
  convert hc using 1
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_image, Subtype.exists, exists_and_right,
    exists_eq_right]
  exact ⟨fun ⟨hx, hF, hC⟩ => ⟨⟨hx, hF⟩, hC⟩, fun ⟨⟨hx, hF⟩, hC⟩ => ⟨hx, hF, hC⟩⟩

/-- Closedness passes to lower levels. -/
theorem cClosed_of_le {α' : ℝ} (h : α ≤ α') (hC : CClosed m N α' C) : CClosed m N α C := by
  have : {x : Fin N → Eu m | x ∈ bandTup m (Fin N) α ∧ FullPosSpan x ∧ C (univ.image x)} =
      bandTup m (Fin N) α ∩
        {x | x ∈ bandTup m (Fin N) α' ∧ FullPosSpan x ∧ C (univ.image x)} := by
    ext x
    exact ⟨fun ⟨hx, hF, hC⟩ => ⟨hx, bandTup_mono h hx, hF, hC⟩,
      fun ⟨hx, _, hF, hC⟩ => ⟨hx, hF, hC⟩⟩
  rw [CClosed, this]
  exact (isClosed_bandTup α).inter hC

end Admissible

/-! ## Stationary configurations with property `C` -/

section StationaryC

variable {n N : ℕ} {C : Finset (Eu (n + 1)) → Prop}

/-- `D` is the diameter of a stationary labeled `N`-configuration with property `C` and full
positive span (the hypothesis of Proposition `prop:descent`). -/
def StationaryC (n N : ℕ) (C : Finset (Eu (n + 1)) → Prop) (D : ℝ) : Prop :=
  StationaryOn n N (condTup (n + 1) N C) D

theorem StationaryC.stationaryDiam {D : ℝ} (h : StationaryC n N C D) : StationaryDiam n D :=
  (StationaryOn.stationaryN h).stationaryDiam

end StationaryC

/-! ## The labeled descent from the hypotheses of `prop:descent` -/

theorem neg_cos_le_of_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ π) :
    -cos a ≤ -cos b :=
  neg_le_neg (cos_le_cos_of_nonneg_of_le_pi ha hb hab)

/-- The labeled `N`-tuples of diameter at most `b` with full positive span and property `C`. -/
def descSet (n N : ℕ) (b : ℝ) (C : Finset (Eu (n + 1)) → Prop) : Set (Fin N → Eu (n + 1)) :=
  {x | x ∈ bandTup (n + 1) (Fin N) (-cos b) ∧ FullPosSpan x ∧ C (univ.image x)}

/-- **The labeled descent** (manuscript, proof of Proposition `prop:descent`, *A descending
flow*): under the hypotheses of `prop:descent` for `N` labels there is an `S_N`-equivariant
descent deformation of the labeled tuples of `E_N(b)` into diameter `≤ a`. -/
theorem nonempty_labDescent {n N : ℕ} {C : Finset (Eu (n + 1)) → Prop} {a b : ℝ} (ha : 0 < a)
    (hab : a ≤ b) (hb : b < π) (hα' : BandParam (n + 1) (-cos b))
    (hadm : CAdm (n + 1) N (-cos b) C)
    (hst : ∀ D, a ≤ D → D ≤ b → ¬ StationaryC n N C D) :
    Nonempty (LabDescent (n + 1) N (-cos a) (-cos b) C) := by
  set K := descSet n N b C with hK
  have hKsub : K ⊆ DiamLe n N b := fun x hx => hx.1
  have hKcl : IsClopen ((Subtype.val : DiamLe n N b → Fin N → Eu (n + 1)) ⁻¹' K) := by
    have e : (Subtype.val : DiamLe n N b → Fin N → Eu (n + 1)) ⁻¹' K =
        {x : DiamLe n N b | FullPosSpan x.1 ∧ C (univ.image x.1)} :=
      Set.ext fun x => ⟨fun h => h.2, fun h => ⟨x.2, h⟩⟩
    rw [e]
    exact hadm
  have hKp : ∀ x ∈ K, ∀ τ : Equiv.Perm (Fin N), (fun i => x (τ i)) ∈ K := by
    rintro x ⟨hx, hF, hC⟩ τ
    refine ⟨comp_perm_mem_diamLe hx τ, ?_, ?_⟩
    · change (0 : Eu (n + 1)) ∈ interior (convexHull ℝ (Set.range (x ∘ τ)))
      rw [τ.surjective.range_comp]
      exact hF
    · change C (univ.image (x ∘ τ))
      rw [image_comp_equiv]
      exact hC
  have hstK : ∀ D, a ≤ D → D ≤ b → ¬ StationaryOn n N K D := fun D h1 h2 hD =>
    hst D h1 h2 (hD.mono fun x hx => hx.2)
  obtain ⟨H, hH⟩ := exists_descentOn ha hab hb hKsub hKcl hKp hstK
  exact ⟨{ K := K
           H := H
           mem := fun z => ⟨z.2.1,
             (fullPosSpan_iff_exists_isBal (hα'.noSmall z.2.1 univ)).mpr ⟨z.1.2, z.2.2.2⟩,
             z.2.2.1⟩
           band := fun x hx => hx.1
           cond := fun x hx => hx.2.2
           zero := hH.zero
           one := hH.one
           pairBound := fun s x hx => hH.pairBound s x _ hx
           equivariant := hH.equivariant }⟩

/-! ## The pushout induction -/

section Induction

variable {m : ℕ} {α α' : ℝ} {C : Finset (Eu m) → Prop}

theorem isEmpty_bLaw_zero : IsEmpty (BLaw m 0 α C) :=
  ⟨fun q => by
    induction q using BLaw.ind with
    | h z => exact lt_irrefl 0 (BalLab.pos_card z)⟩

theorem continuous_of_isEmpty' {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [IsEmpty X] (f : X → Y) : Continuous f :=
  ⟨fun s _ => by rw [Set.eq_empty_of_isEmpty (f ⁻¹' s)]; exact isOpen_empty⟩

/-- The base case: the spaces with no labels are empty. -/
def heDataZero (h : α ≤ α') : HEquivData (BLaw m 0 α C) (BLaw m 0 α' C) :=
  haveI := isEmpty_bLaw_zero (m := m) (α := α) (C := C)
  haveI := isEmpty_bLaw_zero (m := m) (α := α') (C := C)
  { i := BLaw.mono h
    r := ⟨fun y => isEmptyElim y, continuous_of_isEmpty' _⟩
    HX := ⟨fun q => isEmptyElim q.2, continuous_of_isEmpty' _⟩
    HY := ⟨fun q => isEmptyElim q.2, continuous_of_isEmpty' _⟩
    HX0 := fun x => isEmptyElim x
    HX1 := fun x => isEmptyElim x
    HY0 := fun y => isEmptyElim y
    HY1 := fun y => isEmptyElim y }

/-- **Pushout induction on the number of labels** (manuscript, proof of
Proposition `prop:descent`, *Quotients and the support filtration*): if the labeled descents exist
and `C` is closed at both levels for all numbers of labels up to `N`, then
`B'^C_N(α) ↪ B'^C_N(α')` is a homotopy equivalence. -/
theorem exists_bLaw_homotopyEquiv (hα : BandParam m α) (hα' : BandParam m α') (h : α ≤ α')
    (hCh : Hereditary C) (N : ℕ) (hC : ∀ N' ≤ N, CClosed m N' α C)
    (hC' : ∀ N' ≤ N, CClosed m N' α' C) (hD : ∀ N' ≤ N, Nonempty (LabDescent m N' α α' C)) :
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
      (D.homotopyEquivZeroQ h hα hα') (D.homotopyEquivQ h hα hα') eZ (BLaw.mono h)
      (fun a => rfl)
      (fun a => by
        change eZ.toFun (zeroDel hα hCN hCh a) =
          zeroDel hα' hCN' hCh ((D.homotopyEquivZeroQ h hα hα').toFun a)
        rw [heZ, LabDescent.homotopyEquivZeroQ_toFun]
        exact (zeroDel_mono hα hα' hCN hCN' hCh h a).symm)
      (fun b => (ofQ_mono h b).symm)
      (fun z => by
        change BLaw.mono h (BLaw.pad hα z) = BLaw.pad hα' (eZ.toFun z)
        rw [heZ]
        exact (pad_mono hα hα' h z).symm)
    exact ⟨e, he⟩

end Induction

/-! ## Proposition `prop:descent` -/

section Descent

variable {n : ℕ} {C : Finset (Eu (n + 1)) → Prop} {a b : ℝ}

/-- **Proposition `prop:descent`** (non-merging balanced law spaces `B'^C_N`, fixed `N`). Let
`0 < a ≤ b < π` with both closed pair bounds `-cos a`, `-cos b` in the no-small-circuit band, and
let `C` be hereditary and admissible at level `b` for every number of labels `N' ≤ N`. If no
stationary labeled configuration with at most `N` labels, property `C` and full positive span
has diameter in `[a, b]`, then the inclusion `B'^C_N(a) ↪ B'^C_N(b)` is a homotopy
equivalence. -/
theorem bLaw_descent (ha : 0 < a) (hab : a ≤ b) (hb : b < π)
    (hα : BandParam (n + 1) (-cos a)) (hα' : BandParam (n + 1) (-cos b))
    (hCh : Hereditary C) (N : ℕ) (hadm : ∀ N' ≤ N, CAdm (n + 1) N' (-cos b) C)
    (hst : ∀ N' ≤ N, ∀ D, a ≤ D → D ≤ b → ¬ StationaryC n N' C D) :
    ∃ e : ContinuousMap.HomotopyEquiv (BLaw (n + 1) N (-cos a) C) (BLaw (n + 1) N (-cos b) C),
      e.toFun = BLaw.mono (neg_cos_le_of_le ha.le hab hb.le) := by
  have h := neg_cos_le_of_le ha.le hab hb.le
  exact exists_bLaw_homotopyEquiv hα hα' h hCh N
    (fun N' hN' => cClosed_of_le h (hadm N' hN').cClosed) (fun N' hN' => (hadm N' hN').cClosed)
    fun N' hN' => nonempty_labDescent ha hab hb hα' (hadm N' hN') (hst N' hN')

/-- **Proposition `prop:descent`** for all numbers of labels at once. -/
theorem bLaw_descent_all (ha : 0 < a) (hab : a ≤ b) (hb : b < π)
    (hα : BandParam (n + 1) (-cos a)) (hα' : BandParam (n + 1) (-cos b))
    (hCh : Hereditary C) (hadm : ∀ N, CAdm (n + 1) N (-cos b) C)
    (hst : ∀ N D, a ≤ D → D ≤ b → ¬ StationaryC n N C D) (N : ℕ) :
    ∃ e : ContinuousMap.HomotopyEquiv (BLaw (n + 1) N (-cos a) C) (BLaw (n + 1) N (-cos b) C),
      e.toFun = BLaw.mono (neg_cos_le_of_le ha.le hab hb.le) :=
  bLaw_descent ha hab hb hα hα' hCh N (fun N' _ => hadm N') (fun N' _ => hst N')

/-- **Proposition `prop:descent` for the condition satisfied by every set** (as used in
Remark `rem:noMW1`): if no stationary diameter of `S^n` lies in `[a, b]`, then
`B'_N(a) ↪ B'_N(b)` is a homotopy equivalence for every `N`. -/
theorem bLaw_descent_true (ha : 0 < a) (hab : a ≤ b) (hb : b < π)
    (hα : BandParam (n + 1) (-cos a)) (hα' : BandParam (n + 1) (-cos b))
    (hst : ∀ D, a ≤ D → D ≤ b → ¬ StationaryDiam n D) (N : ℕ) :
    ∃ e : ContinuousMap.HomotopyEquiv (BLaw (n + 1) N (-cos a) fun _ => True)
      (BLaw (n + 1) N (-cos b) fun _ => True),
      e.toFun = BLaw.mono (neg_cos_le_of_le ha.le hab hb.le) :=
  bLaw_descent_all ha hab hb hα hα' (fun _ _ _ _ => trivial) (fun _ => cAdm_true hα')
    (fun _ D h1 h2 hD => hst D h1 h2 hD.stationaryDiam) N

/-- **Compatibility in `N`**: the level inclusions commute with the padding maps
`B'^C_N ↪ B'^C_{N+1}`. -/
theorem bLaw_descent_pad (ha : 0 < a) (hab : a ≤ b) (hb : b < π)
    (hα : BandParam (n + 1) (-cos a)) (hα' : BandParam (n + 1) (-cos b)) {N : ℕ}
    (q : BLaw (n + 1) N (-cos a) C) :
    BLaw.pad hα' (BLaw.mono (neg_cos_le_of_le ha.le hab hb.le) q) =
      BLaw.mono (neg_cos_le_of_le ha.le hab hb.le) (BLaw.pad hα q) :=
  pad_mono hα hα' _ q

end Descent

end SphericalRips.Law
