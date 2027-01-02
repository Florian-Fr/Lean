import SphericalRips.RipsLawQuot
import Mathlib.Topology.Category.TopCat.Limits.Pullbacks
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# The support-filtration pushout of the non-merging law spaces

Manuscript, proof of Proposition `prop:descent` (*Quotients and the support filtration*), in the
non-merging form. For a hereditary condition `C` closed in the band, the
non-merging law space `B'^C_{N+1}` is the pushout

```
A_{N+1}/S_{N+1} ──f──▶ E_{N+1}/S_{N+1}
      │ g                    │ ofQ
      ▼                      ▼
   B'^C_N ──────pad──────▶ B'^C_{N+1}
```

where `f` is the inclusion of the zero stratum (a cofibration,
`hasHomotopyExtensionProperty_zeroStrQ`) and `g` deletes a label of weight zero (`zeroDel`).
This is `isPushout_bLaw`, in the form consumed by the library gluing lemma `TopComb.exists_homotopyEquiv_of_isPushout_of_isPushout`
(`isEmbedding_zeroStrQ_incl`, `hasHomotopyExtensionProperty_range_zeroStrQ_incl`). No merging of
equal points and no triangulation is involved: the only cofibration is the radial collar of the
balancing polytopes.

The maps of the square commute with the level inclusions (`BalLabQ.mono`, `BLaw.mono`):
`ofQ_mono`, `pad_mono`, `zeroDel_mono`.
-/

noncomputable section

open CategoryTheory Finset Topology

namespace SphericalRips.Law

variable {m N : ℕ} {α : ℝ} {C : Finset (Eu m) → Prop}

/-- The quotient map `E_N → E_N / S_N`. -/
abbrev qmk (m N : ℕ) (α : ℝ) (C : Finset (Eu m) → Prop) :
    BalLab m N α C → BalLabQ m N α C :=
  Quotient.mk (MulAction.orbitRel (Equiv.Perm (Fin N)) (BalLab m N α C))

/-- The zero stratum of `E_N / S_N`. -/
def zeroStrQ (m N : ℕ) (α : ℝ) (C : Finset (Eu m) → Prop) : Set (BalLabQ m N α C) :=
  qmk m N α C '' zeroStr m N α C

theorem continuous_qmk : Continuous (qmk m N α C) :=
  (MulAction.isOpenQuotientMap_quotientMk).isQuotientMap.continuous

theorem mem_zeroStrQ_iff (z : BalLab m N α C) :
    qmk m N α C z ∈ zeroStrQ m N α C ↔ z ∈ zeroStr m N α C := by
  constructor
  · rintro ⟨a, ha, hax⟩
    obtain ⟨ρ, hρ⟩ := MulAction.orbitRel_apply.mp (Quotient.exact hax.symm)
    rw [← hρ, smul_mem_zeroStr_iff]; exact ha
  · intro hz; exact ⟨z, hz, rfl⟩

/-- `A_N / S_N ⊂ E_N / S_N` is a cofibration (restatement). -/
theorem hasHomotopyExtensionProperty_zeroStrQ' (hα : BandParam m α) :
    TauCeti.HasHomotopyExtensionProperty (zeroStrQ m N α C) :=
  hasHomotopyExtensionProperty_zeroStrQ hα

/-- Law equality and the zero stratum: if one of two pairs with the same law has a zero weight,
so does the other. -/
theorem mem_zeroStr_of_mk_eq {z z' : BalLab m N α C} (h : BLaw.mk z = BLaw.mk z')
    (hz : z ∈ zeroStr m N α C) : z' ∈ zeroStr m N α C := by
  by_contra hz'
  obtain ⟨ρ, hρ⟩ := exists_smul_eq_of_mk_eq hz' h.symm
  rw [hρ, smul_mem_zeroStr_iff] at hz
  exact hz' hz

section Square


theorem ofQ_mem_range_pad (hα : BandParam m α) (hCh : Hereditary C)
    (a : zeroStrQ m (N + 1) α C) :
    BLaw.ofQ (a : BalLabQ m (N + 1) α C) ∈
      Set.range (BLaw.pad hα : BLaw m N α C → BLaw m (N + 1) α C) := by
  obtain ⟨_, ⟨z, hz, rfl⟩⟩ := a
  rw [range_bLawPad hα hCh]
  exact ⟨z, hz, rfl⟩

/-- **Deletion of a zero weight** `A_{N+1}/S_{N+1} → B'_N`. -/
def zeroDel (hα : BandParam m α) (hC : CClosed m N α C) (hCh : Hereditary C) :
    C(zeroStrQ m (N + 1) α C, BLaw m N α C) :=
  ⟨fun a => (ofQ_mem_range_pad hα hCh a).choose, by
    rw [(isClosedEmbedding_bLawPad hα hC).isEmbedding.continuous_iff]
    have : (BLaw.pad hα ∘ fun a : zeroStrQ m (N + 1) α C =>
        (ofQ_mem_range_pad hα hCh a).choose) =
        fun a : zeroStrQ m (N + 1) α C => BLaw.ofQ (a : BalLabQ m (N + 1) α C) :=
      funext fun a => (ofQ_mem_range_pad hα hCh a).choose_spec
    rw [this]
    exact BLaw.ofQ.continuous.comp continuous_subtype_val⟩

theorem pad_zeroDel (hα : BandParam m α) (hC : CClosed m N α C) (hCh : Hereditary C)
    (a : zeroStrQ m (N + 1) α C) :
    BLaw.pad hα (zeroDel hα hC hCh a) = BLaw.ofQ (a : BalLabQ m (N + 1) α C) :=
  (ofQ_mem_range_pad hα hCh a).choose_spec

theorem zeroDel_pad (hα : BandParam m α) (hC : CClosed m N α C) (hCh : Hereditary C)
    (z : BalLab m N α C) :
    zeroDel hα hC hCh ⟨qmk m (N + 1) α C (balLabPad hα z),
      (mem_zeroStrQ_iff _).mpr (balLabPad_mem_zeroStr hα z)⟩ = BLaw.mk z := by
  apply BLaw.pad_injective hα
  rw [pad_zeroDel hα hC hCh]; rfl

/-- The inclusion `f : A_{N+1}/S_{N+1} → E_{N+1}/S_{N+1}`. -/
def zeroStrQIncl : C(zeroStrQ m (N + 1) α C, BalLabQ m (N + 1) α C) :=
  ⟨Subtype.val, continuous_subtype_val⟩

theorem isEmbedding_zeroStrQ_incl :
    IsEmbedding (zeroStrQIncl (m := m) (N := N) (α := α) (C := C)) :=
  IsEmbedding.subtypeVal

theorem hasHomotopyExtensionProperty_range_zeroStrQ_incl (hα : BandParam m α) :
    TauCeti.HasHomotopyExtensionProperty
      (Set.range (zeroStrQIncl (m := m) (N := N) (α := α) (C := C))) := by
  rw [show Set.range (zeroStrQIncl (m := m) (N := N) (α := α) (C := C)) = zeroStrQ m (N + 1) α C
    from Subtype.range_coe]
  exact hasHomotopyExtensionProperty_zeroStrQ hα

/-- The map out of the pushout, descended from compatible maps on `E_{N+1}/S_{N+1}` and
`B'_N`. -/
def pushDesc (hα : BandParam m α) (hC : CClosed m N α C) (hCh : Hereditary C) {W : Type}
    [TopologicalSpace W] (u : C(BalLabQ m (N + 1) α C, W)) (v : C(BLaw m N α C, W))
    (hcond : ∀ a, u (zeroStrQIncl a) = v (zeroDel hα hC hCh a)) :
    C(BLaw m (N + 1) α C, W) :=
  BLaw.lift (u.comp ⟨qmk m (N + 1) α C, continuous_qmk⟩) fun z z' hzz => by
    have hmk : BLaw.mk z = BLaw.mk z' := BLaw.mk_eq_mk_iff.mpr hzz
    simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk]
    by_cases hz : z ∈ zeroStr m (N + 1) α C
    · have hz' := mem_zeroStr_of_mk_eq hmk hz
      have h1 := hcond ⟨qmk m (N + 1) α C z, (mem_zeroStrQ_iff _).mpr hz⟩
      have h2 := hcond ⟨qmk m (N + 1) α C z', (mem_zeroStrQ_iff _).mpr hz'⟩
      change u (zeroStrQIncl ⟨qmk m (N + 1) α C z, (mem_zeroStrQ_iff _).mpr hz⟩) =
        u (zeroStrQIncl ⟨qmk m (N + 1) α C z', (mem_zeroStrQ_iff _).mpr hz'⟩)
      rw [h1, h2]
      congr 1
      apply BLaw.pad_injective hα
      rw [pad_zeroDel, pad_zeroDel]
      exact hmk
    · obtain ⟨ρ, rfl⟩ := exists_smul_eq_of_mk_eq hz hmk
      congr 1
      exact (Quotient.sound (MulAction.orbitRel_apply.mpr ⟨ρ, rfl⟩)).symm

theorem pushDesc_mk (hα : BandParam m α) (hC : CClosed m N α C) (hCh : Hereditary C) {W : Type}
    [TopologicalSpace W] (u : C(BalLabQ m (N + 1) α C, W)) (v : C(BLaw m N α C, W))
    (hcond : ∀ a, u (zeroStrQIncl a) = v (zeroDel hα hC hCh a)) (z : BalLab m (N + 1) α C) :
    pushDesc hα hC hCh u v hcond (BLaw.mk z) = u (qmk m (N + 1) α C z) := rfl

/-- **The support-filtration pushout** (proof of Proposition `prop:descent`, non-merging form):
`B'^C_{N+1} = B'^C_N ∪_{A_{N+1}/S_{N+1}} E_{N+1}/S_{N+1}`. -/
theorem isPushout_bLaw (hα : BandParam m α) (hC : CClosed m N α C) (hCh : Hereditary C) :
    IsPushout (TopCat.ofHom (zeroStrQIncl (m := m) (N := N) (α := α) (C := C)))
      (TopCat.ofHom (zeroDel hα hC hCh)) (TopCat.ofHom BLaw.ofQ)
      (TopCat.ofHom (BLaw.pad hα)) := by
  have hcomm : ∀ a : zeroStrQ m (N + 1) α C,
      BLaw.ofQ (zeroStrQIncl a) = BLaw.pad hα (zeroDel hα hC hCh a) :=
    fun a => (pad_zeroDel hα hC hCh a).symm
  have hcond : ∀ (s : Limits.PushoutCocone (TopCat.ofHom (zeroStrQIncl (m := m) (N := N)
      (α := α) (C := C))) (TopCat.ofHom (zeroDel hα hC hCh))) (a : zeroStrQ m (N + 1) α C),
      s.inl.hom (zeroStrQIncl a) = s.inr.hom (zeroDel hα hC hCh a) :=
    fun s a => ConcreteCategory.congr_hom s.condition a
  refine ⟨⟨by ext a; exact hcomm a⟩, ⟨Limits.PushoutCocone.IsColimit.mk _
    (fun s => TopCat.ofHom (pushDesc hα hC hCh s.inl.hom s.inr.hom (hcond s)))
    (fun s => ?_) (fun s => ?_) fun s mm hl hr => ?_⟩⟩
  · ext x
    induction x using Quotient.inductionOn with
    | h z => rfl
  · ext b
    induction b using BLaw.ind with
    | h z =>
      change s.inl.hom (qmk m (N + 1) α C (balLabPad hα z)) = s.inr.hom (BLaw.mk z)
      have h1 := hcond s ⟨qmk m (N + 1) α C (balLabPad hα z),
        (mem_zeroStrQ_iff _).mpr (balLabPad_mem_zeroStr hα z)⟩
      rw [zeroDel_pad] at h1
      exact h1
  · ext q
    induction q using BLaw.ind with
    | h z =>
      have := ConcreteCategory.congr_hom hl (qmk m (N + 1) α C z)
      exact this

end Square

/-! ## Naturality in the level -/

section Mono

variable {α' : ℝ}

theorem balLabMono_smul (h : α ≤ α') (ρ : Equiv.Perm (Fin N)) (z : BalLab m N α C) :
    balLabMono h (ρ • z) = ρ • balLabMono h z := rfl

/-- The level inclusion `E_N(α)/S_N → E_N(α')/S_N`. -/
def BalLabQ.mono (h : α ≤ α') : C(BalLabQ m N α C, BalLabQ m N α' C) :=
  ⟨Quotient.map (balLabMono h) fun a b hab => by
    obtain ⟨ρ, hρ⟩ := MulAction.orbitRel_apply.mp hab
    refine MulAction.orbitRel_apply.mpr ⟨ρ, ?_⟩
    simp only at hρ ⊢
    rw [← hρ]; rfl, by
    refine (MulAction.isOpenQuotientMap_quotientMk).isQuotientMap.continuous_iff.mpr ?_
    exact continuous_qmk.comp (balLabMono h).continuous⟩

theorem BalLabQ.mono_qmk (h : α ≤ α') (z : BalLab m N α C) :
    BalLabQ.mono h (qmk m N α C z) = qmk m N α' C (balLabMono h z) := rfl

theorem BalLabQ.mono_mapsTo (h : α ≤ α') :
    Set.MapsTo (BalLabQ.mono h : BalLabQ m N α C → BalLabQ m N α' C) (zeroStrQ m N α C)
      (zeroStrQ m N α' C) := by
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨balLabMono h z, hz, rfl⟩

theorem ofQ_mono (h : α ≤ α') (x : BalLabQ m N α C) :
    BLaw.ofQ (BalLabQ.mono h x) = BLaw.mono h (BLaw.ofQ x) := by
  induction x using Quotient.inductionOn with
  | h z => rfl

theorem pad_mono (hα : BandParam m α) (hα' : BandParam m α') (h : α ≤ α')
    (b : BLaw m N α C) : BLaw.pad hα' (BLaw.mono h b) = BLaw.mono h (BLaw.pad hα b) := by
  induction b using BLaw.ind with
  | h z => rfl

theorem zeroDel_mono (hα : BandParam m α) (hα' : BandParam m α') (hC : CClosed m N α C)
    (hC' : CClosed m N α' C) (hCh : Hereditary C) (h : α ≤ α')
    (a : zeroStrQ m (N + 1) α C) :
    zeroDel hα' hC' hCh ⟨BalLabQ.mono h a, BalLabQ.mono_mapsTo h a.2⟩ =
      BLaw.mono h (zeroDel hα hC hCh a) := by
  apply BLaw.pad_injective hα'
  rw [pad_zeroDel, pad_mono hα hα' h, pad_zeroDel]
  exact ofQ_mono h (a : BalLabQ m (N + 1) α C)

end Mono

end SphericalRips.Law
