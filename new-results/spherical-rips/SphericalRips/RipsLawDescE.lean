import SphericalRips.RipsLawPush
import SphericalRips.RipsLawTransport
import SphericalRips.RipsLawDescStep
import SphericalRips.RipsMWDescent

/-!
# Descent in the balanced law spaces, III: the pairs `(E_N, A_N) / S_N` at two levels

Manuscript, proof of Proposition `prop:descent`, *Weights* and the first half of *Quotients and
the support filtration*. An `S_N`-equivariant descent deformation of the labeled tuples
(`LabDescent`: a deformation of a set `K` of `N`-tuples at closed pair bound `-α'` into the pair
bound `-α`, never decreasing the pair bound `-α`) moves the weights of a point of `E_N` by the
balancing tilt (`tiltTransport` of `RipsLawTransport`). This gives explicit homotopy-equivalence
data (`HEquivData`) for the level inclusion `E_N(α) ↪ E_N(α')`, equivariant and preserving the
zero strata `A_N`; they descend to the orbit spaces (`HEquivData.quot`) and restrict to the zero
strata (`HEquivData.restrict`).

* `HEquivData`: a map with an explicit homotopy inverse and explicit homotopies; generic
  restriction to invariant subsets and descent to orbit spaces of group actions (reusable for the
  plain law spaces);
* `LabDescent.homotopyEquivQ`: `E_N(α)/S_N ↪ E_N(α')/S_N` (`BalLabQ.mono`) is a homotopy
  equivalence;
* `LabDescent.homotopyEquivZeroQ`: so is `A_N(α)/S_N ↪ A_N(α')/S_N`.

All levels here are abstract (`α ≤ α'`), which avoids kernel unfolding of `cos a` versus
`cos b`.
-/

noncomputable section

open Finset Topology

namespace SphericalRips.Law

/-! ## Homotopy-equivalence data -/

/-- A map `i : X → Y` with a homotopy inverse `r` and explicit homotopies `HX : id ≃ r ∘ i`,
`HY : id ≃ i ∘ r`. -/
structure HEquivData (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] where
  /-- The map. -/
  i : C(X, Y)
  /-- The homotopy inverse. -/
  r : C(Y, X)
  /-- The homotopy on `X`. -/
  HX : C(unitInterval × X, X)
  /-- The homotopy on `Y`. -/
  HY : C(unitInterval × Y, Y)
  HX0 : ∀ x, HX (0, x) = x
  HX1 : ∀ x, HX (1, x) = r (i x)
  HY0 : ∀ y, HY (0, y) = y
  HY1 : ∀ y, HY (1, y) = i (r y)

namespace HEquivData

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (D : HEquivData X Y)

/-- Time reversal of a map on `I × X`. -/
def rev {Z : Type*} [TopologicalSpace Z] (H : C(unitInterval × X, Z)) :
    C(unitInterval × X, Z) :=
  H.comp ⟨fun q => (unitInterval.symm q.1, q.2),
    (unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd⟩

/-- The homotopy equivalence with `toFun = i`. -/
def toHomotopyEquiv : ContinuousMap.HomotopyEquiv X Y where
  toFun := D.i
  invFun := D.r
  left_inv := homotopic_of_forall _ _ (rev D.HX)
    (fun x => by
      change D.HX (unitInterval.symm 0, x) = D.r (D.i x)
      rw [unitInterval.symm_zero, D.HX1])
    (fun x => by
      change D.HX (unitInterval.symm 1, x) = x
      rw [unitInterval.symm_one, D.HX0])
  right_inv := homotopic_of_forall _ _ (rev D.HY)
    (fun y => by
      change D.HY (unitInterval.symm 0, y) = D.i (D.r y)
      rw [unitInterval.symm_zero, D.HY1])
    (fun y => by
      change D.HY (unitInterval.symm 1, y) = y
      rw [unitInterval.symm_one, D.HY0])

theorem toHomotopyEquiv_toFun : D.toHomotopyEquiv.toFun = D.i := rfl

/-- **Restriction** of homotopy-equivalence data to subsets preserved by all maps and
homotopies. -/
def restrict (A : Set X) (B : Set Y) (hi : ∀ x ∈ A, D.i x ∈ B) (hr : ∀ y ∈ B, D.r y ∈ A)
    (hX : ∀ t, ∀ x ∈ A, D.HX (t, x) ∈ A) (hY : ∀ t, ∀ y ∈ B, D.HY (t, y) ∈ B) :
    HEquivData A B where
  i := ⟨fun x => ⟨D.i x, hi x x.2⟩, (D.i.continuous.comp continuous_subtype_val).subtype_mk _⟩
  r := ⟨fun y => ⟨D.r y, hr y y.2⟩, (D.r.continuous.comp continuous_subtype_val).subtype_mk _⟩
  HX := ⟨fun q => ⟨D.HX (q.1, q.2), hX q.1 q.2 q.2.2⟩,
    (D.HX.continuous.comp (continuous_fst.prodMk
      (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩
  HY := ⟨fun q => ⟨D.HY (q.1, q.2), hY q.1 q.2 q.2.2⟩,
    (D.HY.continuous.comp (continuous_fst.prodMk
      (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩
  HX0 x := Subtype.ext (D.HX0 x)
  HX1 x := Subtype.ext (D.HX1 x)
  HY0 y := Subtype.ext (D.HY0 y)
  HY1 y := Subtype.ext (D.HY1 y)

theorem restrict_i_coe (A : Set X) (B : Set Y) (hi : ∀ x ∈ A, D.i x ∈ B)
    (hr : ∀ y ∈ B, D.r y ∈ A) (hX : ∀ t, ∀ x ∈ A, D.HX (t, x) ∈ A)
    (hY : ∀ t, ∀ y ∈ B, D.HY (t, y) ∈ B) (x : A) :
    ((D.restrict A B hi hr hX hY).i x : Y) = D.i x := rfl

end HEquivData

/-! ## Descent to orbit spaces -/

section Orbit

variable {G X Y : Type*} [Group G] [TopologicalSpace X] [TopologicalSpace Y]
  [MulAction G X] [ContinuousConstSMul G X] [MulAction G Y] [ContinuousConstSMul G Y]

omit [TopologicalSpace X] [TopologicalSpace Y] [ContinuousConstSMul G X]
  [ContinuousConstSMul G Y] in
theorem orbitRel_map {f : X → Y} (hf : ∀ (g : G) x, f (g • x) = g • f x) {a b : X}
    (hab : MulAction.orbitRel G X a b) : MulAction.orbitRel G Y (f a) (f b) := by
  obtain ⟨g, hg⟩ := MulAction.orbitRel_apply.mp hab
  exact MulAction.orbitRel_apply.mpr ⟨g, by rw [← hg, hf]⟩

/-- An equivariant map descends to the orbit spaces. -/
def orbitMap (f : C(X, Y)) (hf : ∀ (g : G) x, f (g • x) = g • f x) :
    C(MulAction.orbitRel.Quotient G X, MulAction.orbitRel.Quotient G Y) :=
  ⟨Quotient.map f fun _ _ hab => orbitRel_map hf hab,
    (MulAction.isOpenQuotientMap_quotientMk).isQuotientMap.continuous_iff.mpr
      (continuous_quot_mk.comp f.continuous)⟩

omit [ContinuousConstSMul G Y] in
theorem orbitMap_mk (f : C(X, Y)) (hf : ∀ (g : G) x, f (g • x) = g • f x) (x : X) :
    orbitMap f hf (Quotient.mk _ x) = Quotient.mk _ (f x) := rfl

/-- An equivariant homotopy descends to the orbit spaces. -/
def orbitHom (H : C(unitInterval × X, Y)) (hH : ∀ (g : G) t x, H (t, g • x) = g • H (t, x)) :
    C(unitInterval × MulAction.orbitRel.Quotient G X, MulAction.orbitRel.Quotient G Y) :=
  ⟨fun q => Quotient.map (fun x => H (q.1, x)) (fun _ _ hab =>
    orbitRel_map (f := fun x => H (q.1, x)) (fun g x => hH g q.1 x) hab) q.2,
    (MulAction.isOpenQuotientMap_quotientMk).isQuotientMap.continuous_lift_prod_right
      (continuous_quot_mk.comp H.continuous)⟩

omit [ContinuousConstSMul G Y] in
theorem orbitHom_mk (H : C(unitInterval × X, Y))
    (hH : ∀ (g : G) t x, H (t, g • x) = g • H (t, x)) (t : unitInterval) (x : X) :
    orbitHom H hH (t, Quotient.mk _ x) = Quotient.mk _ (H (t, x)) := rfl

namespace HEquivData

variable (D : HEquivData X Y)

/-- **Descent of equivariant homotopy-equivalence data** to the orbit spaces. -/
def quot (hi : ∀ (g : G) x, D.i (g • x) = g • D.i x) (hr : ∀ (g : G) y, D.r (g • y) = g • D.r y)
    (hX : ∀ (g : G) t x, D.HX (t, g • x) = g • D.HX (t, x))
    (hY : ∀ (g : G) t y, D.HY (t, g • y) = g • D.HY (t, y)) :
    HEquivData (MulAction.orbitRel.Quotient G X) (MulAction.orbitRel.Quotient G Y) where
  i := orbitMap D.i hi
  r := orbitMap D.r hr
  HX := orbitHom D.HX hX
  HY := orbitHom D.HY hY
  HX0 q := by
    induction q using Quotient.inductionOn with
    | h x => exact congrArg (Quotient.mk _) (D.HX0 x)
  HX1 q := by
    induction q using Quotient.inductionOn with
    | h x => exact congrArg (Quotient.mk _) (D.HX1 x)
  HY0 q := by
    induction q using Quotient.inductionOn with
    | h y => exact congrArg (Quotient.mk _) (D.HY0 y)
  HY1 q := by
    induction q using Quotient.inductionOn with
    | h y => exact congrArg (Quotient.mk _) (D.HY1 y)

/-- The descended data restricted to the images of invariant subsets preserved by all maps and
homotopies. -/
def quotRestrict (hi : ∀ (g : G) x, D.i (g • x) = g • D.i x)
    (hr : ∀ (g : G) y, D.r (g • y) = g • D.r y)
    (hX : ∀ (g : G) t x, D.HX (t, g • x) = g • D.HX (t, x))
    (hY : ∀ (g : G) t y, D.HY (t, g • y) = g • D.HY (t, y)) (A : Set X) (B : Set Y)
    (hiA : ∀ x ∈ A, D.i x ∈ B) (hrB : ∀ y ∈ B, D.r y ∈ A)
    (hXA : ∀ t, ∀ x ∈ A, D.HX (t, x) ∈ A) (hYB : ∀ t, ∀ y ∈ B, D.HY (t, y) ∈ B) :
    HEquivData (Quotient.mk (MulAction.orbitRel G X) '' A)
      (Quotient.mk (MulAction.orbitRel G Y) '' B) :=
  (D.quot hi hr hX hY).restrict _ _
    (by rintro _ ⟨x, hx, rfl⟩; exact ⟨D.i x, hiA x hx, rfl⟩)
    (by rintro _ ⟨y, hy, rfl⟩; exact ⟨D.r y, hrB y hy, rfl⟩)
    (by rintro t _ ⟨x, hx, rfl⟩; exact ⟨D.HX (t, x), hXA t x hx, rfl⟩)
    (by rintro t _ ⟨y, hy, rfl⟩; exact ⟨D.HY (t, y), hYB t y hy, rfl⟩)

end HEquivData

end Orbit

/-! ## Equivariant descent of labeled tuples and the weight transport -/

/-- An `S_N`-equivariant **descent deformation of labeled tuples** from the closed pair bound
`-α'` to `-α`: a deformation `H` of a set `K` of `N`-tuples containing the tuples of every point
of `E_N(α')`, with `K` inside the band at `-α'` and satisfying `C`, starting at the identity,
ending at pair bound `-α`, never breaking the pair bound `-α`, and commuting with relabeling
(manuscript, proof of Proposition `prop:descent`, *A descending flow*; built from
`exists_descentOn` in `RipsLawDesc`). -/
structure LabDescent (m N : ℕ) (α α' : ℝ) (C : Finset (Eu m) → Prop) where
  /-- The deformed set of labeled tuples. -/
  K : Set (Fin N → Eu m)
  /-- The deformation. -/
  H : C(unitInterval × K, K)
  mem : ∀ z : BalLab m N α' C, z.1.1 ∈ K
  band : ∀ x ∈ K, x ∈ bandTup m (Fin N) α'
  cond : ∀ x ∈ K, C (univ.image x)
  zero : ∀ x, H (0, x) = x
  one : ∀ x, (H (1, x)).1 ∈ bandTup m (Fin N) α
  pairBound : ∀ s x, PairBound x.1 α → PairBound (H (s, x)).1 α
  equivariant : ∀ s x (τ : Equiv.Perm (Fin N)) (hx : (fun i => x.1 (τ i)) ∈ K),
    (H (s, ⟨_, hx⟩)).1 = fun i => (H (s, x)).1 (τ i)

namespace LabDescent

variable {m N : ℕ} {α α' : ℝ} {C : Finset (Eu m) → Prop} (D : LabDescent m N α α' C)

theorem balLabMono_refl (z : BalLab m N α C) : balLabMono (le_refl α) z = z := rfl

theorem H_smul (s : unitInterval) (z : BalLab m N α' C) (ρ : Equiv.Perm (Fin N)) :
    (D.H (s, ⟨(ρ • z).1.1, D.mem _⟩)).1 = (D.H (s, ⟨z.1.1, D.mem z⟩)).1 ∘ ρ.symm := by
  have hx : (fun i => (⟨z.1.1, D.mem z⟩ : D.K).1 (ρ.symm i)) ∈ D.K := D.mem (ρ • z)
  have e : (⟨(ρ • z).1.1, D.mem _⟩ : D.K) = ⟨_, hx⟩ := rfl
  rw [e, D.equivariant s _ ρ.symm hx]
  rfl

/-- The tuple of a point of `E_N(α')`, as a point of `K`. -/
def toK : C(BalLab m N α' C, D.K) :=
  ⟨fun z => ⟨z.1.1, D.mem z⟩, (continuous_fst.comp continuous_subtype_val).subtype_mk _⟩

/-- The tuple family at the upper level. -/
def γb : C(unitInterval × BalLab m N α' C, Fin N → Eu m) :=
  (⟨Subtype.val, continuous_subtype_val⟩ : C(D.K, Fin N → Eu m)).comp
    (D.H.comp (ContinuousMap.prodMap (ContinuousMap.id unitInterval) D.toK))

theorem γb_apply (q : unitInterval × BalLab m N α' C) :
    D.γb q = (D.H (q.1, ⟨q.2.1.1, D.mem q.2⟩)).1 := rfl

/-- The transport data at the upper level `-α'`. -/
def tdb : TransportData m N α' α' C unitInterval where
  γ := D.γb
  t₀ := 0
  base z := by rw [γb_apply, D.zero]
  band q := by rw [γb_apply]; exact D.band _ (D.H _).2
  cond q := by rw [γb_apply]; exact D.cond _ (D.H _).2

variable (h : α ≤ α')

/-- The tuple family at the lower level. -/
def γa : C(unitInterval × BalLab m N α C, Fin N → Eu m) :=
  D.γb.comp ⟨fun q => (q.1, balLabMono h q.2), continuous_fst.prodMk
    ((balLabMono h).continuous.comp continuous_snd)⟩

theorem γa_apply (q : unitInterval × BalLab m N α C) :
    D.γa h q = (D.H (q.1, ⟨q.2.1.1, D.mem (balLabMono h q.2)⟩)).1 := rfl

/-- The transport data at the lower level `-α`. -/
def tda : TransportData m N α α C unitInterval where
  γ := D.γa h
  t₀ := 0
  base z := by rw [γa_apply, D.zero]
  band q := by
    rw [γa_apply]
    exact ⟨(D.band _ (D.H _).2).1, D.pairBound q.1 ⟨q.2.1.1, D.mem (balLabMono h q.2)⟩
      q.2.2.1.2⟩
  cond q := by rw [γa_apply]; exact D.cond _ (D.H _).2

theorem tdb_γ : D.tdb.γ = D.γb := rfl

theorem ret_mem (hα' : BandParam m α') (z : BalLab m N α' C) :
    (tiltTransport D.tdb hα' (1, z)).1 ∈ balLab m N α C := by
  refine ⟨?_, (tiltTransport D.tdb hα' (1, z)).2.2⟩
  rw [transport_fst, tdb_γ, γb_apply]
  exact D.one _

/-- The time-one transport, landing at the lower level: the homotopy inverse. -/
def ret (hα' : BandParam m α') : C(BalLab m N α' C, BalLab m N α C) :=
  ⟨fun z => ⟨(tiltTransport D.tdb hα' (1, z)).1, D.ret_mem hα' z⟩,
    (continuous_subtype_val.comp ((tiltTransport D.tdb hα').continuous.comp
      (continuous_const.prodMk continuous_id))).subtype_mk _⟩

theorem ret_coe (hα' : BandParam m α') (z : BalLab m N α' C) :
    ((D.ret hα' z : BalLab m N α C) : (Fin N → Eu m) × (Fin N → ℝ)) =
      (tiltTransport D.tdb hα' (1, z)).1 := rfl

theorem mono_coe (z : BalLab m N α C) :
    ((balLabMono h z : BalLab m N α' C) : (Fin N → Eu m) × (Fin N → ℝ)) = z.1 := rfl

/-- **The equivariant homotopy-equivalence data** for `E_N(α) ↪ E_N(α')` (manuscript, proof of
Proposition `prop:descent`, *Weights*). -/
def heData (hα : BandParam m α) (hα' : BandParam m α') :
    HEquivData (BalLab m N α C) (BalLab m N α' C) where
  i := balLabMono h
  r := D.ret hα'
  HX := tiltTransport (D.tda h) hα
  HY := tiltTransport D.tdb hα'
  HX0 z := transport_base (D.tda h) hα le_rfl z
  HX1 z := Subtype.ext (by
    rw [ret_coe]
    rfl)
  HY0 z := transport_base D.tdb hα' le_rfl z
  HY1 z := Subtype.ext (by
    rw [mono_coe, ret_coe])

theorem heData_i (hα : BandParam m α) (hα' : BandParam m α') :
    (D.heData h hα hα').i = balLabMono h := rfl

theorem γb_smul (ρ : Equiv.Perm (Fin N)) (t : unitInterval) (z : BalLab m N α' C) :
    D.γb (t, ρ • z) = D.γb (t, z) ∘ ρ.symm := D.H_smul t z ρ

theorem tdb_smul (hα' : BandParam m α') (ρ : Equiv.Perm (Fin N)) (t : unitInterval)
    (z : BalLab m N α' C) :
    tiltTransport D.tdb hα' (t, ρ • z) = ρ • tiltTransport D.tdb hα' (t, z) :=
  transport_smul D.tdb hα' (fun ρ t z => D.γb_smul ρ t z) ρ t z

theorem tda_smul (hα : BandParam m α) (ρ : Equiv.Perm (Fin N)) (t : unitInterval)
    (z : BalLab m N α C) :
    tiltTransport (D.tda h) hα (t, ρ • z) = ρ • tiltTransport (D.tda h) hα (t, z) :=
  transport_smul (D.tda h) hα (fun ρ t z => D.γb_smul ρ t (balLabMono h z)) ρ t z

theorem ret_smul (hα' : BandParam m α') (ρ : Equiv.Perm (Fin N)) (z : BalLab m N α' C) :
    D.ret hα' (ρ • z) = ρ • D.ret hα' z := by
  apply Subtype.ext
  rw [ret_coe, D.tdb_smul hα' ρ 1 z, coe_smul, coe_smul, ret_coe]

theorem ret_mem_zeroStr_iff (hα' : BandParam m α') (z : BalLab m N α' C) :
    D.ret hα' z ∈ zeroStr m N α C ↔ z ∈ zeroStr m N α' C := by
  have h1 := transport_mem_zeroStr_iff D.tdb hα' (1, z)
  simp only [zeroStr, Set.mem_ofPred_eq] at h1 ⊢
  rw [← h1, ret_coe]

/-- **`E_N(α)/S_N ↪ E_N(α')/S_N` is a homotopy equivalence** (with the explicit data). -/
def heDataQ (hα : BandParam m α) (hα' : BandParam m α') :
    HEquivData (BalLabQ m N α C) (BalLabQ m N α' C) :=
  (D.heData h hα hα').quot (fun ρ z => balLabMono_smul h ρ z) (D.ret_smul hα')
    (fun ρ t z => D.tda_smul h hα ρ t z) (fun ρ t z => D.tdb_smul hα' ρ t z)

theorem heDataQ_i (hα : BandParam m α) (hα' : BandParam m α') :
    (D.heDataQ h hα hα').i = BalLabQ.mono h := rfl

/-- The data restricted to the zero strata `A_N(α)/S_N ↪ A_N(α')/S_N`. -/
def heDataZeroQ (hα : BandParam m α) (hα' : BandParam m α') :
    HEquivData (zeroStrQ m N α C) (zeroStrQ m N α' C) :=
  (D.heData h hα hα').quotRestrict (fun ρ z => balLabMono_smul h ρ z) (D.ret_smul hα')
    (fun ρ t z => D.tda_smul h hα ρ t z) (fun ρ t z => D.tdb_smul hα' ρ t z)
    (zeroStr m N α C) (zeroStr m N α' C) (fun _ hz => hz)
    (fun z hz => (D.ret_mem_zeroStr_iff hα' z).mpr hz)
    (fun t z hz => (transport_mem_zeroStr_iff (D.tda h) hα (t, z)).mpr hz)
    (fun t z hz => (transport_mem_zeroStr_iff D.tdb hα' (t, z)).mpr hz)

theorem heDataZeroQ_i (hα : BandParam m α) (hα' : BandParam m α')
    (a : zeroStrQ m N α C) :
    ((D.heDataZeroQ h hα hα').i a : BalLabQ m N α' C) = BalLabQ.mono h a := rfl

/-- **`E_N(α)/S_N ↪ E_N(α')/S_N` is a homotopy equivalence.** -/
def homotopyEquivQ (hα : BandParam m α) (hα' : BandParam m α') :
    ContinuousMap.HomotopyEquiv (BalLabQ m N α C) (BalLabQ m N α' C) :=
  (D.heDataQ h hα hα').toHomotopyEquiv

theorem homotopyEquivQ_toFun (hα : BandParam m α) (hα' : BandParam m α') :
    (D.homotopyEquivQ h hα hα').toFun = BalLabQ.mono h := rfl

/-- **`A_N(α)/S_N ↪ A_N(α')/S_N` is a homotopy equivalence.** -/
def homotopyEquivZeroQ (hα : BandParam m α) (hα' : BandParam m α') :
    ContinuousMap.HomotopyEquiv (zeroStrQ m N α C) (zeroStrQ m N α' C) :=
  (D.heDataZeroQ h hα hα').toHomotopyEquiv

theorem homotopyEquivZeroQ_toFun (hα : BandParam m α) (hα' : BandParam m α')
    (a : zeroStrQ m N α C) :
    (D.homotopyEquivZeroQ h hα hα').toFun a = ⟨BalLabQ.mono h a, BalLabQ.mono_mapsTo h a.2⟩ :=
  rfl

end LabDescent

end SphericalRips.Law
