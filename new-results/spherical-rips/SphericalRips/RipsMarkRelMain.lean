import SphericalRips.RipsMarkRelLam
import SphericalRips.RipsMarkRelStack
import SphericalRips.RipsMarkedNine
import SphericalRips.RipsAttachCrit

/-!
# Theorem `thm:marked` in relative homology: `p = 5, 7, 9`

Manuscript, Theorem `thm:marked` and its proof (Section `sec:marked`). With `N = p` circle labels
and `p + 1` sphere labels, the marked lift at `a = a_p` gives maps of pairs

* `lam5 : (M₅, M⁰₅) → (B'_6(r₅), B'⁰_6(r₅))` (pentagon-free laws, the attachment of the
  pentagonal pyramid `X^*_3`, at `r₅ = r*_2`);
* `lam7 : (M₇, M⁰₇) → (B'_8(r₇), B'^{(7)}_8(r₇))` (the condition `condSeven`);
* `lam9 : (M₉, M⁰₉) → (B'_{10}(r₉), B'^{(9)}_{10}(r₉))` (inside the laws with no pair-covering
  set of `7` points, the condition `condNine`),

and **each induces isomorphisms on relative singular homology in every degree**
(`isIso_lam5`, `isIso_lam7`, `isIso_lam9`): both pairs are obtained by attaching the same disk
bundle `SO(3) ×_{C_p} (P°_p, ∂P°_p)`.

The inputs are the matching rotation `rR` (`pyramidModel`, `critModel`: the pyramid with apex
`-e₂` goes to the marked lift of the reflected polygon, so the ring is relabeled by `i ↦ -i`), the
lifted conditions (`noPairCov_liftSet` for `p = 7, 9`, `noPairCov_seven_liftSet` for the ambient
condition at `p = 9`, and `pentFree_lift` for `p = 5`), and the scale identity
`aP_five_eq : a_5 = α*_2` (proved from the definitions, not by evaluation).
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset Real CategoryTheory
open Set (range Icc MapsTo)
open scoped RealInnerProductSpace

namespace SphericalRips.MarkRel

open SphericalRips.Law SphericalRips.Attach SphericalRips.CircLaw SphericalRips.MarkLift
  SphericalRips.Marked
open SphericalRips.ModelHom (K SO3 Bun)

/-! ## Scales -/

theorem critA_one : critA 1 = aP 5 := by
  simp [critA, aP]

/-- **`a_5 = α*_2`**: the lift parameter at `u₅` is the pair bound at `r*_2 = r₅`. -/
theorem aP_five_eq : aP 5 = αs 1 := by
  rw [αs_eq, ← critA_one, critA_eq_alphaStar]

theorem neg_cos_uP_eq {p : ℕ} : -(-cos (uP p)) = -cos (π / p) := by
  rw [neg_cos_uP]

/-- The lift parameter `a_p` is admissible from the circle bound `-cos u_p` to any `α' ≥ a_p`. -/
theorem liftParam_aP {p : ℕ} (hp3 : 3 ≤ p) {α' : ℝ} (h : aP p ≤ α') :
    LiftParam (-cos (uP p)) α' (aP p) where
  nonneg := (aP_pos (by omega)).le
  lt_one := by linarith [aP_lt_half (p := p) (by omega)]
  ring := by
    rw [neg_cos_uP]
    have := aP_rel (p := p) (by omega)
    nlinarith
  le := h

/-! ## Supports of circle laws -/

theorem suppF_unit {p : ℕ} (z : TLab 2 p (-cos (uP p))) : ∀ y ∈ suppF z.1.1 z.1.2, ‖y‖ = 1 := by
  intro y hy
  obtain ⟨i, rfl, -⟩ := mem_suppF.mp hy
  exact z.2.1.1 i

theorem suppF_pair {p : ℕ} (z : TLab 2 p (-cos (uP p))) :
    ∀ y ∈ suppF z.1.1 z.1.2, ∀ y' ∈ suppF z.1.1 z.1.2, y ≠ y' → -cos (π / p) ≤ ⟪y, y'⟫ := by
  intro y hy y' hy' hne
  obtain ⟨i, rfl, -⟩ := mem_suppF.mp hy
  obtain ⟨j, rfl, -⟩ := mem_suppF.mp hy'
  have := z.2.1.2 i j fun e => hne (by rw [e])
  rwa [neg_cos_uP_eq] at this

theorem noSmall_suppF {p : ℕ} (hp3 : 3 ≤ p) (z : TLab 2 p (-cos (uP p))) :
    NoSmall (id : Eu 2 → Eu 2) (suppF z.1.1 z.1.2) := by
  have hb := bandParam_circ hp3
  rw [neg_cos_uP] at hb
  refine noSmall_of_pairBound (fun y hy => suppF_unit z y hy) hb.1 hb.2 fun y hy y' hy' h => ?_
  exact suppF_pair z y hy y' hy' h

theorem card_suppF_le {m N : ℕ} (x : Fin N → Eu m) (q : Fin N → ℝ) : (suppF x q).card ≤ N :=
  (card_le_card (suppF_subset_image x q)).trans (card_image_le.trans (by simp))

/-- **The lifted conditions `C^{(p)} → NoPairCov (p + 1)`.** -/
theorem noPairCov_lift {p : ℕ} (hp3 : 3 ≤ p) (z : TLab 2 p (-cos (uP p))) (g : SOg 3)
    (h : NoPairCov p (suppF z.1.1 z.1.2)) :
    NoPairCov (p + 1) ((liftSet (aP p) (suppF z.1.1 z.1.2)).image (rot 3 g)) :=
  noPairCov_image (rot 3 g) (noPairCov_liftSet (aP_pos (by omega))
    (by linarith [aP_lt_half (p := p) (by omega)]) (noSmall_suppF hp3 z) (by omega) h)

/-! ## The models -/

theorem image_conj2_polyM {p : ℕ} [NeZero p] :
    univ.image (fun b => conj2 (polyM p b)) = univ.image (polyM p) := by
  ext v
  simp only [mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨b, rfl⟩; exact ⟨-b, (conj2_polyM b).symm⟩
  · rintro ⟨b, rfl⟩; exact ⟨-b, by rw [conj2_polyM, neg_neg]⟩

theorem image_poly_eq {p : ℕ} [NeZero p] : univ.image (poly p) = univ.image (polyM p) := by
  apply Finset.coe_injective
  simp only [coe_image, coe_univ, Set.image_univ, range_polyM]

theorem conj2_injective : Function.Injective conj2 := by
  intro u v h
  have h0 := congrArg (fun w : Eu 2 => w 0) h
  have h1 := congrArg (fun w : Eu 2 => w 1) h
  simp only [conj2_zero, conj2_one, neg_inj] at h0 h1
  exact eu2_ext' h0 h1

theorem conj2_poly_band {p : ℕ} (hp : Odd p) :
    (fun j => conj2 (poly p j)) ∈ bandTup 2 (Fin p) (-cos (uP p)) := by
  refine ⟨fun j => by rw [norm_conj2]; exact poly_unit j, fun i j hij => ?_⟩
  rw [inner_conj2, neg_cos_uP_eq]
  exact poly_pairBound hp i j hij

theorem conj2_poly_image {p : ℕ} [NeZero p] :
    univ.image (fun j => conj2 (poly p j)) = univ.image (polyM p) := by
  change univ.image (conj2 ∘ poly p) = _
  rw [← Finset.image_image, image_poly_eq, Finset.image_image]
  exact image_conj2_polyM

/-- **The rotation `R` matching the pyramid to the marked lift** (`p` odd): the pyramid with apex
`-e₂` and ring `poly p` goes to the marked lift of the reflected polygon `conj2 ∘ poly p`. -/
def pyramidModel {p : ℕ} [NeZero p] (hp : Odd p) : LiftModel p (aP p) (pyramid p) where
  σ := finSuccEquiv p
  R := rR
  y j := conj2 (poly p j)
  apex := by rw [finSuccEquiv_zero]; exact rot_rR_lift_none _ _
  ring j := by rw [finSuccEquiv_succ]; exact rot_rR_lift_some _ _ j
  inj := conj2_injective.comp (poly_injective (NeZero.pos p))
  band := conj2_poly_band hp
  image := conj2_poly_image

/-- The labeling of `X^*_3` (ring `ZMod 5`, apex) by `Fin 6`, apex first. -/
def critIdxFun (i : Fin 6) : ZMod 5 ⊕ Fin 1 :=
  Fin.cases (.inr 0) (fun j => .inl (show ZMod 5 from j)) i

/-- The labeling of `X^*_3` by `Fin 6`, as an equivalence. -/
def critIdx : Fin 6 ≃ ZMod 5 ⊕ Fin 1 := Equiv.ofBijective critIdxFun (by decide)

/-- **The rotation `R` matching `X^*_3` to the marked lift of the pentagon.** -/
def critModel : LiftModel 5 (aP 5) (critM 1) where
  σ := critIdx
  R := rR
  y j := conj2 (poly 5 j)
  apex := by
    show rot 3 rR (critM (0 + 1) (.inr (Fin.last 0))) = apexPt
    rw [critM_succ_last]; exact rot_rR_lift_none _ _
  ring j := by
    show rot 3 rR (lift (critA 1) (critM 0) (some (.inl (show ZMod 5 from j)))) = _
    rw [rot_rR_lift_some, critA_one]
    rfl
  inj := conj2_injective.comp (poly_injective (by norm_num))
  band := conj2_poly_band (by decide)
  image := conj2_poly_image

theorem LiftModel.image_rot {p : ℕ} [NeZero p] {a : ℝ} {ι : Type} [Fintype ι] [DecidableEq ι]
    {X : ι → Eu 3}
    (M : LiftModel p a X) :
    (univ.image X).image (rot 3 M.R) = liftSet a (univ.image (polyM p)) := by
  rw [Finset.image_image, ← M.image, ← image_liftTup]
  ext v
  simp only [mem_image, mem_univ, true_and, Function.comp]
  constructor
  · rintro ⟨e, rfl⟩
    obtain ⟨i, rfl⟩ := M.σ.surjective e
    exact ⟨i, (M.rot_apply i).symm⟩
  · rintro ⟨i, rfl⟩
    exact ⟨M.σ i, M.rot_apply i⟩

/-- The marked lift of the regular `p`-gon is pair-covering. -/
theorem pairCovering_liftSet_poly {p : ℕ} [NeZero p] (hp : Odd p) (hp3 : 3 ≤ p) :
    PairCovering (liftSet (aP p) (univ.image (polyM p))) := by
  rw [← (pyramidModel hp).image_rot]
  exact pairCovering_image (rot 3 rR) (pairCovering_pyramid hp hp3)

/-! ## `p = 5`: pentagon-free lifts -/

theorem rot_image_image (g : SOg 3) (P : Finset (Eu 3)) :
    (P.image (rot 3 g)).image (rot 3 g⁻¹) = P := by
  rw [Finset.image_image]
  conv_rhs => rw [← Finset.image_id (s := P)]
  congr 1
  funext v
  exact rot_inv_apply g v

/-- **Lifts of circle laws with property `C^{(5)}` are pentagon-free**: otherwise their six points
would form a rotated copy of `X^*_3` (Theorem `thm:pent`, `critCond`), which is pair-covering, and
the ring would contain a pair-covering pentagon. -/
theorem pentFree_lift (hD : LiftData 5 (-cos (uP 5)) (αs 1) (aP 5) (aP 5) (fun _ => True)
    fun _ => True) (z : TLab 2 5 (-cos (uP 5))) (g : SOg 3)
    (h : NoPairCov 5 (suppF z.1.1 z.1.2)) :
    PentFreePts ((liftSet (aP 5) (suppF z.1.1 z.1.2)).image (rot 3 g)) := by
  have ha0 : 0 < aP 5 := aP_pos (by norm_num)
  have ha1 : aP 5 < 1 := by linarith [aP_lt_half (p := 5) (by norm_num)]
  have hsq : aP 5 ^ 2 < 1 := by nlinarith
  by_contra hP
  obtain ⟨x, hxb, hxf, hximg⟩ := exists_tup hD (by norm_num) (bandParam_αs 1) z g
  have hN := noSmall_suppF (p := 5) (by norm_num) z
  have hS5 := card_suppF_le z.1.1 z.1.2
  generalize suppF z.1.1 z.1.2 = S at h hximg hN hP hS5
  rw [← hximg] at hP
  obtain ⟨g', hg'⟩ := ((critCond 1 le_rfl).fail x hxb hxf).mp hP
  set Y := (univ.image (critM 1)).image (rot 3 g')
  have hYP : Y ⊆ (liftSet (aP 5) S).image (rot 3 g) := by
    intro v hv
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hv
    obtain ⟨e, -, rfl⟩ := mem_image.mp hu
    obtain ⟨i, hi⟩ := hg' e
    rw [← hximg, ← hi]; exact mem_image_of_mem _ (mem_univ _)
  have hYc : Y.card = 6 := by
    rw [card_image_of_injective _ (rot 3 g').injective,
      card_image_of_injective _ (critData 1).inj]
    rfl
  have hPc : ((liftSet (aP 5) S).image (rot 3 g)).card ≤ 6 := by
    rw [card_image_of_injective _ (rot 3 g).injective, card_liftSet ha0.le ha1]
    omega
  have hYeq := eq_of_subset_of_card_le hYP (by omega)
  -- `Y` is pair-covering
  have hY : PairCovering Y := by
    have hRY : Y = (liftSet (aP 5) (univ.image (polyM 5))).image (rot 3 (g' * rR⁻¹)) := by
      rw [← critModel.image_rot, Finset.image_image]
      change (univ.image (critM 1)).image (rot 3 g') =
        (univ.image (critM 1)).image ((rot 3 (g' * rR⁻¹)) ∘ (rot 3 rR))
      congr 1
      funext v
      change rot 3 g' v = rot 3 (g' * rR⁻¹) (rot 3 rR v)
      rw [rot_mul_apply, rot_inv_apply]
    rw [hRY]
    exact pairCovering_image _ (pairCovering_liftSet_poly (p := 5) (by decide) (by norm_num))
  rw [hYeq] at hY
  have hL := pairCovering_image (rot 3 g⁻¹) hY
  rw [rot_image_image] at hL
  have hcL : (liftSet (aP 5) S).card = 6 := by
    have : ((liftSet (aP 5) S).image (rot 3 g)).card = 6 := by rw [← hYeq, hYc]
    rwa [card_image_of_injective _ (rot 3 g).injective] at this
  obtain ⟨-, hc, hpc⟩ := pairCovering_ring ha0 ha1 hN subset_rfl
    (by omega) hL
  exact h _ (filter_subset _ _) (by omega) hpc

/-! ## The lift data -/

/-- The marked lift at `a₅` into `B'_6(r₅)`. -/
theorem liftData_five :
    LiftData 5 (-cos (uP 5)) (αs 1) (aP 5) (aP 5) (fun _ => True) fun _ => True where
  param a ha := by
    rw [show a = aP 5 from le_antisymm ha.2 ha.1]
    exact liftParam_aP (by norm_num) aP_five_eq.le
  cond _ _ _ _ _ _ := trivial

/-- The marked lift at `a₇` into `B'_8(r₇)`. -/
theorem liftData_seven :
    LiftData 7 (-cos (uP 7)) α7 (aP 7) (aP 7) (fun _ => True) fun _ => True where
  param a ha := by
    rw [show a = aP 7 from le_antisymm ha.2 ha.1]
    exact liftParam_aP (by norm_num) α7_eq.symm.le
  cond _ _ _ _ _ _ := trivial

/-- The marked lift at `a₉` into `B'_{10}(r₉)` (no pair-covering set of `7` points,
`noPairCov_seven_liftSet`). -/
theorem liftData_nine :
    LiftData 9 (-cos (uP 9)) α9 (aP 9) (aP 9) (fun _ => True) (NoPairCov 7) where
  param a ha := by
    rw [show a = aP 9 from le_antisymm ha.2 ha.1]
    exact liftParam_aP (by norm_num) α9_eq.symm.le
  cond a ha x hx _ _ := by
    rw [show a = aP 9 from le_antisymm ha.2 ha.1, image_liftTup]
    refine noPairCov_seven_liftSet (fun y hy => ?_) fun y hy y' hy' hne => ?_
    · obtain ⟨i, -, rfl⟩ := mem_image.mp hy; exact hx.1 i
    · obtain ⟨i, -, rfl⟩ := mem_image.mp hy
      obtain ⟨j, -, rfl⟩ := mem_image.mp hy'
      have := hx.2 i j fun e => hne (by rw [e])
      rwa [neg_cos_uP_eq] at this

/-! ## The hypotheses on the sphere side -/

theorem relHyp_five : RelHyp 5 (αs 1) (fun _ => True) PentFreePts PentFreePts (critM 1) where
  band := bandParam_αs 1
  amb := cAdm_true (bandParam_αs 1)
  her_amb _ _ _ _ := trivial
  inn := cAdm_pentFree (bandParam_αs 1)
  her_in := hereditary_pentFree
  inj := (critData 1).inj
  cond := critCond 1 le_rfl
  in_fail _ h := h
  fail _ _ h := h
  lift := pentFree_lift liftData_five

theorem relHyp_seven : RelHyp 7 α7 (fun _ => True) condSeven condSeven (pyramid 7) where
  band := bandParam_seven
  amb := cAdm_true bandParam_seven
  her_amb _ _ _ _ := trivial
  inn := cAdm_seven
  her_in := hereditary_condSeven
  inj := attData_seven.inj
  cond := attCond_seven
  in_fail _ h := h
  fail _ _ h := h
  lift z g h := noPairCov_lift (by norm_num) z g h

theorem relHyp_nine : RelHyp 9 α9 (NoPairCov 7) condNine (NoPairCov 10) (pyramid 9) where
  band := bandParam_nine
  amb := cAdm_nine7
  her_amb := hereditary_noPairCov 7
  inn := cAdm_nine
  her_in := hereditary_and (hereditary_noPairCov 7) (hereditary_noPairCov 10)
  inj := attData_nonagon.inj
  cond := attCond_nonagon
  in_fail _ h := h.2
  fail _ h7 hn h10 := hn ⟨h7, h10⟩
  lift z g h := by
    refine ⟨noPairCov_image (rot 3 g) (noPairCov_seven_liftSet (suppF_unit z) (suppF_pair z)),
      noPairCov_lift (by norm_num) z g h⟩

/-! ## The maps of pairs and the relative isomorphisms -/

/-- `B'⁰_6(r₅)`: the pentagon-free laws. -/
abbrev B05 : Set (TLaw 3 6 (αs 1)) := range (forgetC : BLaw 3 6 (αs 1) PentFreePts → _)

/-- `B'^{(7)}_8(r₇)`: the laws with property `condSeven`. -/
abbrev B07 : Set (TLaw 3 8 α7) := range (forgetC : BLaw 3 8 α7 condSeven → _)

/-- `B'^{(9)}_{10}(r₉) ⊆ B'_{10}(r₉)`: the laws with property `condNine`. -/
abbrev B09 : Set (BLaw 3 10 α9 (NoPairCov 7)) := range (forgetRel relCond_nonagon (N := 10))

theorem forgetC_true {m N : ℕ} {α : ℝ} (μ : TLaw m N α) : (forgetC : TLaw m N α → _) μ = μ := by
  induction μ using BLaw.ind with
  | h z => rfl

theorem bzero_true {α : ℝ} {Cin : Finset (Eu 3) → Prop} {N : ℕ} :
    Bzero α (fun _ => True) Cin N = range (forgetC : BLaw 3 N α Cin → _) := by
  ext μ
  show forgetC μ ∈ range (forgetC : BLaw 3 N α Cin → TLaw 3 N α) ↔
    μ ∈ range (forgetC : BLaw 3 N α Cin → TLaw 3 N α)
  rw [forgetC_true]

theorem bzero_nine : Bzero α9 (NoPairCov 7) condNine 10 = B09 := by
  ext μ
  change forgetC μ ∈ range forgetC ↔ μ ∈ range (forgetRel relCond_nonagon)
  constructor
  · rintro ⟨ν, hν⟩
    exact ⟨ν, forgetC_injective ((forgetC_forgetRel relCond_nonagon ν).trans hν)⟩
  · rintro ⟨ν, rfl⟩
    exact ⟨ν, (forgetC_forgetRel relCond_nonagon ν).symm⟩

/-- **The marked lift `Λ₅ : M₅ → B'_6(r₅)`.** -/
def lam5 : C(Mp 5, TLaw 3 6 (αs 1)) := lamOf liftData_five

/-- **The marked lift `Λ₇ : M₇ → B'_8(r₇)`.** -/
def lam7 : C(Mp 7, TLaw 3 8 α7) := lamOf liftData_seven

/-- **The marked lift `Λ₉ : M₉ → B'_{10}(r₉)`.** -/
def lam9 : C(Mp 9, BLaw 3 10 α9 (NoPairCov 7)) := lamOf liftData_nine

theorem lam5_mapsTo : MapsTo lam5 (M0 5) B05 := by
  have := lamOf_mapsTo liftData_five (by norm_num) relHyp_five
  rwa [bzero_true] at this

theorem lam7_mapsTo : MapsTo lam7 (M0 7) B07 := by
  have := lamOf_mapsTo liftData_seven (by norm_num) relHyp_seven
  rwa [bzero_true] at this

theorem lam9_mapsTo : MapsTo lam9 (M0 9) B09 := by
  have := lamOf_mapsTo liftData_nine (by norm_num) relHyp_nine
  rwa [bzero_nine] at this

/-- **Theorem `thm:marked` for `p = 5`, relative form**: `Λ₅` induces isomorphisms
`Hₙ(M₅, M⁰₅) ≅ Hₙ(B'_6(r₅), B'⁰_6(r₅))` in every degree. -/
theorem isIso_lam5 (R : ModuleCat.{0} ℤ) (n : ℕ) :
    IsIso (TopPair.singularHomologyMap (TopPair.ofSubsetMap (Y := TopCat.of (TLaw 3 6 (αs 1)))
      (TopCat.ofHom lam5) lam5_mapsTo) R n) :=
  isIso_lamOf liftData_five (by decide) le_rfl relHyp_five critModel bzero_true lam5_mapsTo R n

/-- **Theorem `thm:marked` for `p = 7`, relative form**: `Λ₇` induces isomorphisms
`Hₙ(M₇, M⁰₇) ≅ Hₙ(B'_8(r₇), B'^{(7)}_8(r₇))` in every degree. -/
theorem isIso_lam7 (R : ModuleCat.{0} ℤ) (n : ℕ) :
    IsIso (TopPair.singularHomologyMap (TopPair.ofSubsetMap (Y := TopCat.of (TLaw 3 8 α7))
      (TopCat.ofHom lam7) lam7_mapsTo) R n) :=
  isIso_lamOf liftData_seven (by decide) (by norm_num) relHyp_seven (pyramidModel (by decide))
    bzero_true lam7_mapsTo R n

/-- **Theorem `thm:marked` for `p = 9`, relative form**: `Λ₉` induces isomorphisms
`Hₙ(M₉, M⁰₉) ≅ Hₙ(B'_{10}(r₉), B'^{(9)}_{10}(r₉))` in every degree. -/
theorem isIso_lam9 (R : ModuleCat.{0} ℤ) (n : ℕ) :
    IsIso (TopPair.singularHomologyMap (TopPair.ofSubsetMap
      (Y := TopCat.of (BLaw 3 10 α9 (NoPairCov 7))) (TopCat.ofHom lam9) lam9_mapsTo) R n) :=
  isIso_lamOf liftData_nine (by decide) (by norm_num) relHyp_nine (pyramidModel (by decide))
    bzero_nine lam9_mapsTo R n

end SphericalRips.MarkRel
