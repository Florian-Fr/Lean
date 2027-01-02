import SphericalRips.RipsMarkLadderCompB
import SphericalRips.RipsMarkLiftBun
import SphericalRips.RipsMarkRelStack

/-!
# The parameter homotopies of the marked ladders (`p = 7, 9`)

Manuscript, Section `sec:marked`, proof of Theorem `thm:marked`: the squares

```
M_{p-2} --m--> M⁰_p              (p = 7, 9)
  |Λ_{p-2}       |Λ_p
B_{p-2} --b--> B⁰_p
```

commute up to homotopy in `B⁰_p`. Both composites are marked lifts of the same ring laws (after
padding): `Λ_p ∘ m` at the parameter `a_p` and `b ∘ Λ_{p-2}` at `a_{p-2}`. The marked lift
`[g, μ] ↦ g L_a(μ)` for `a ∈ [a_{p-2}, a_p]` (`MarkLift.bunLift`) is the homotopy: the lifts of
ring laws of diameter at most `u_{p-2}` stay in `B⁰_p` for every such `a`:

* `p = 7` (`liftData_seven`): no pair-covering set of `8` points, since the ring has none of `7`
  points (`lem:firstoccur` on the circle) and pair-covering subsets of a lift contain the apex and
  lie over pair-covering subsets of the ring (`MarkRel.noPairCov_liftSet`);
* `p = 9` (`liftData_nine`): no pair-covering set of `10` points (as before) and none of `7`
  points: below `a₉` the lift lies below `r₉` (`condNine_of_lt`), and at `a₉` by `lem:stack`
  (`MarkRel.noPairCov_seven_liftSet`).

The marked lifts `Λ_p` enter only through the keys of their values (`sq_seven`, `sq_nine`).
-/

noncomputable section

set_option linter.unusedSectionVars false

open CategoryTheory Topology Real Finset Set
open scoped RealInnerProductSpace

namespace SphericalRips.MarkLadder

open SphericalRips.ModelHom SphericalRips.Law SphericalRips.Attach SphericalRips.Marked
open SphericalRips.CircLaw SphericalRips.MarkLift SphericalRips.MarkRel

/-! ### Keys -/

/-- `condNine` is invariant under rotations. -/
instance rotInv_condNine : RotInv 3 condNine :=
  ⟨fun g _ h => ⟨RotInv.inv (C := NoPairCov 7) g _ h.1, RotInv.inv (C := NoPairCov 10) g _ h.2⟩⟩

theorem key_rotB {m N : ℕ} {α : ℝ} {C : Finset (Eu m) → Prop} [RotInv m C] (g : SOg m)
    (q : BLaw m N α C) :
    (rotB g q).key = q.key.map fun b => (rot m g b.1, b.2) := by
  induction q using BLaw.ind with
  | h z => exact lawKey_rotLabC g z

theorem key_liftB {N : ℕ} {α α' a₀ a₁ : ℝ} {C : Finset (Eu 2) → Prop} {C' : Finset (Eu 3) → Prop}
    (hD : LiftData N α α' a₀ a₁ C C') (a : Icc a₀ a₁) (q : BLaw 2 N α C) :
    (liftB hD (a, q)).key = liftKey a q.key := by
  induction q using BLaw.ind with
  | h z => exact lawKey_liftLab hD a z

theorem key_forgetRel' {m N : ℕ} {α : ℝ} {X : Option (Fin 9) → Eu m} {Cin C' : Finset (Eu m) → Prop}
    {Cb : Finset (Eu m) → Prop} (hR : RelCond X Cb C' Cin) (q : BLaw m N α Cin) :
    (forgetRel hR q).key = q.key := by
  rw [← key_forgetC (forgetRel hR q), forgetC_forgetRel, key_forgetC]

theorem key_circIncl {p N : ℕ} (hp5 : 5 ≤ p) (q : BLaw 2 N (-cos (uP (p - 2))) fun _ => True) :
    (forgetC (circIncl hp5 N q)).key = q.key := by
  rw [forgetC_circIncl, BLaw.key_mono]

theorem key_fSeven (t : TP 5) : (forgetC (fSeven t)).key = t.key := by
  simp only [fSeven, ContinuousMap.comp_apply]
  rw [key_circIncl, key_padIter]

theorem key_fNine (t : TP 7) : (forgetC (fNine t)).key = t.key := by
  simp only [fNine, ContinuousMap.comp_apply]
  rw [key_circIncl, key_padIter]

theorem key_compNine {N : ℕ} (q : BLaw 3 N α7 fun _ => True) : (compNine N q).key = q.key := by
  simp only [compNine, ContinuousMap.comp_apply]
  rw [BLaw.key_mono, ContinuousMap.coe_mk]
  change (BLaw.cond _ _).key = _
  rw [key_cond, BLaw.key_mono]

/-- The key of a marked lift `g L_a(μ)`. -/
def liftKeyRot (a : ℝ) (g : SO3) (κ : Multiset (Eu 2 × ℝ)) : Multiset (Eu 3 × ℝ) :=
  (liftKey a κ).map fun b => (rot 3 (soCast g) b.1, b.2)

theorem key_bunLift {N : ℕ} {α α' a₀ a₁ : ℝ} {C : Finset (Eu 2) → Prop}
    {C' : Finset (Eu 3) → Prop} [RotInv 2 C] [RotInv 3 C'] (hD : LiftData N α α' a₀ a₁ C C')
    (a : Icc a₀ a₁) (g : SO3) (t : BLaw 2 N α C) :
    (bunLift hD (a, Bun.mk g t)).key = liftKeyRot a g t.key := by
  rw [bunLift_mk, key_rotB, key_liftB]; rfl

/-! ### Lift parameters -/

theorem liftParam_of {p : ℕ} (hp : 2 < p) {a α' : ℝ} (ha : aP p ≤ a) (ha' : a ≤ α')
    (hα' : α' < 1) : LiftParam (-cos (uP p)) α' a := by
  have h0 := aP_pos hp
  have hc := cos_pi_div_pos hp
  have hrel := aP_rel hp
  refine ⟨h0.le.trans ha, lt_of_le_of_lt ha' hα', ?_, ha'⟩
  rw [neg_cos_uP]
  nlinarith

theorem α7_lt_one : α7 < 1 := by
  rw [α7_eq]; linarith [aP_lt_half (p := 7) (by norm_num)]

theorem α9_lt_one : α9 < 1 := by
  rw [α9_eq]; linarith [aP_lt_half (p := 9) (by norm_num)]

theorem noSmall_ring {N p : ℕ} (hp : 2 < p) {x : Fin N → Eu 2}
    (hx : x ∈ bandTup 2 (Fin N) (-cos (uP p))) :
    NoSmall (id : Eu 2 → Eu 2) (Finset.univ.image x) := by
  have hc := cos_pi_div_pos hp
  have hc1 : cos (π / p) < 1 := by
    rw [← cos_zero]
    have : (0 : ℝ) < π / p := div_pos pi_pos (by exact_mod_cast (by omega : 0 < p))
    have h2 : π / p ≤ π / 2 := div_le_div_of_nonneg_left pi_pos.le two_pos
      (by exact_mod_cast (by omega : 2 ≤ p))
    exact cos_lt_cos_of_nonneg_of_le_pi_div_two le_rfl (by linarith) this
  refine noSmall_of_pairBound (fun v hv => ?_) hc.le (by push_cast; linarith) fun v hv u hu h => ?_
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hv; exact hx.1 i
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hv
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hu
    have := hx.2 i j fun e => h (by rw [e])
    rwa [neg_cos_uP] at this

theorem pair_ring {N p : ℕ} {x : Fin N → Eu 2} (hx : x ∈ bandTup 2 (Fin N) (-cos (uP p))) :
    ∀ y ∈ Finset.univ.image x, ∀ y' ∈ Finset.univ.image x, y ≠ y' → -cos (π / p) ≤ ⟪y, y'⟫ := by
  intro v hv u hu h
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hv
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hu
  have := hx.2 i j fun e => h (by rw [e])
  rwa [neg_cos_uP] at this

theorem unit_ring {N : ℕ} {α : ℝ} {x : Fin N → Eu 2} (hx : x ∈ bandTup 2 (Fin N) α) :
    ∀ y ∈ Finset.univ.image x, ‖y‖ = 1 := by
  intro v hv
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hv
  exact hx.1 i

/-- **The lift data of the heptagonal square**: lifts of ring laws of `C_7(u₅)` with parameter
`a ∈ [a₅, a₇]` lie in `B^{(7)}_8(r₇)`. -/
theorem liftData_seven :
    LiftData 7 (-cos (uP 5)) α7 (aP 5) (aP 7) (fun _ => True) condSeven where
  param a ha := liftParam_of (by norm_num) ha.1 (ha.2.trans (α7_eq ▸ le_rfl)) α7_lt_one
  cond a ha x hx _ _ := by
    have hP := liftParam_of (p := 5) (by norm_num) ha.1 (ha.2.trans (α7_eq ▸ le_rfl)) α7_lt_one
    have ha0 : 0 < a := (aP_pos (by norm_num)).trans_le ha.1
    rw [image_liftTup]
    exact noPairCov_liftSet ha0 hP.lt_one (noSmall_ring (by norm_num) hx) (k := 7) (by norm_num)
      (noPairCov_of_lt (p := 7) (by norm_num) (uP_pos (by norm_num)).le
        (uP_lt_uP (by norm_num) (by norm_num)) hx)

theorem rP_nine_eq : rP 9 = arccos (-aP 9) := rfl

/-- **The lift data of the nonagonal square**: lifts of ring laws of `C_9(u₇)` with parameter
`a ∈ [a₇, a₉]` lie in `B^{(9)}_{10}(r₉)`. -/
theorem liftData_nine :
    LiftData 9 (-cos (uP 7)) α9 (aP 7) (aP 9) (fun _ => True) condNine where
  param a ha := liftParam_of (by norm_num) ha.1 (ha.2.trans (α9_eq ▸ le_rfl)) α9_lt_one
  cond a ha x hx _ _ := by
    have hP := liftParam_of (p := 7) (by norm_num) ha.1 (ha.2.trans (α9_eq ▸ le_rfl)) α9_lt_one
    have ha0 : 0 < a := (aP_pos (by norm_num)).trans_le ha.1
    rw [image_liftTup]
    refine ⟨?_, noPairCov_liftSet ha0 hP.lt_one (noSmall_ring (by norm_num) hx) (k := 9)
      (by norm_num) (noPairCov_of_lt (p := 9) (by norm_num) (uP_pos (by norm_num)).le
        (uP_lt_uP (by norm_num) (by norm_num)) hx)⟩
    have hring : cos (π / 7) * (1 - a) ≤ a := by
      have := hP.ring; rwa [neg_cos_uP] at this
    have hunitL := norm_of_mem_liftSet ha0.le hP.lt_one (unit_ring hx)
    have hpairL := pair_liftSet hring ha0.le hP.lt_one (pair_ring hx)
    rcases ha.2.lt_or_eq with hlt | heq
    · have ha1 : a ≤ 1 := hP.lt_one.le
      refine (condNine_of_lt katzTiling hunitL (t := arccos (-a)) (arccos_nonneg _) ?_ ?_).1
      · rw [rP_nine_eq]
        have := aP_lt_half (p := 9) (by norm_num)
        exact arccos_lt_arccos (by linarith) (by linarith) (by linarith)
      · intro v hv u hu h
        rw [cos_arccos (by linarith) (by linarith)]
        exact hpairL v hv u hu h
    · subst heq
      refine noPairCov_seven_liftSet (unit_ring hx) fun y hy y' hy' h => ?_
      have h7 := pair_ring hx y hy y' hy' h
      have : cos (π / 7) ≤ cos (π / 9) :=
        cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [pi_pos])
          (div_le_div_of_nonneg_left pi_pos.le (by norm_num) (by norm_num))
      linarith

/-! ### Homotopies from parameter families -/

/-- A family `F : [a₀, a₁] × X → S` gives a homotopy between its ends. -/
theorem homotopic_of_param {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z] {S : Set Z}
    {a₀ a₁ : ℝ} (h01 : a₀ ≤ a₁) (F : C(Icc a₀ a₁ × X, Z)) (hF : ∀ q, F q ∈ S) (f g : C(X, S))
    (hf : ∀ x, (f x : Z) = F (⟨a₁, right_mem_Icc.2 h01⟩, x))
    (hg : ∀ x, (g x : Z) = F (⟨a₀, left_mem_Icc.2 h01⟩, x)) : f.Homotopic g := by
  let γ : C(unitInterval, Icc a₀ a₁) :=
    ⟨fun t => ⟨a₁ - (t : ℝ) * (a₁ - a₀), by
      have h0 := t.2.1; have h1 := t.2.2
      constructor <;> nlinarith⟩, by fun_prop⟩
  have hγ0 : γ 0 = ⟨a₁, right_mem_Icc.2 h01⟩ := Subtype.ext (by simp [γ])
  have hγ1 : γ 1 = ⟨a₀, left_mem_Icc.2 h01⟩ := Subtype.ext (by simp [γ])
  refine ⟨⟨⟨fun q => ⟨F (γ q.1, q.2), hF _⟩, ?_⟩, fun x => ?_, fun x => ?_⟩⟩
  · exact (F.continuous.comp ((γ.continuous.comp continuous_fst).prodMk
      continuous_snd)).subtype_mk _
  · exact Subtype.ext (by show F (γ 0, x) = _; rw [hγ0, hf])
  · exact Subtype.ext (by show F (γ 1, x) = _; rw [hγ1, hg])

/-! ### The squares at `p = 7` and `p = 9` -/

theorem mSeven_mk (g : SO3) (t : TP 5) :
    (mSeven (Bun.mk g t) : MP 7) = Bun.mk g (forgetC (fSeven t)) := by
  rw [mSeven, mOf, ContinuousMap.comp_apply, val_bunCorner, Bun.map_mk, Bun.map_mk]

theorem mNine_mk (g : SO3) (t : TP 7) :
    (mNine (Bun.mk g t) : MP 9) = Bun.mk g (forgetC (fNine t)) := by
  rw [mNine, mOf, ContinuousMap.comp_apply, val_bunCorner, Bun.map_mk, Bun.map_mk]

/-- **The heptagonal square commutes up to homotopy in `B⁰₇`.** Here `Λ₅`, `Λ₇` are marked lifts
at the parameters `a₅`, `a₇`, described by the keys of their values. -/
theorem sq_seven (lam5 : C(MP 5, BFive))
    (hlam5 : ∀ g t, (lam5 (Bun.mk g t)).key = liftKeyRot (aP 5) g t.key)
    (lam7 : C(MP 7, BSeven)) (hlam7 : ∀ g t, (lam7 (Bun.mk g t)).key = liftKeyRot (aP 7) g t.key)
    (h7 : Set.MapsTo lam7 (M0P 7) B0Seven) :
    ((resMap lam7 h7).comp mSeven).Homotopic (bSeven.comp lam5) := by
  have h57 : aP 5 ≤ aP 7 := (aP_lt_aP (by norm_num) (by norm_num)).le
  let P : C(MP 5, Bun (BLaw 2 7 (-cos (uP 5)) fun _ => True)) :=
    Bun.map (padIter (N := 5) (bandParam_uP (p := 5) (by norm_num)) 2) (padIter_kSmul _ 2)
  let F : C(Icc (aP 5) (aP 7) × MP 5, BSeven) :=
    (forgetC : C(BLaw 3 8 α7 condSeven, BSeven)).comp ((bunLift liftData_seven).comp
      (ContinuousMap.prodMap (ContinuousMap.id _) P))
  refine homotopic_of_param (S := B0Seven) h57 F (fun q => Set.mem_range_self _) _ _
    (fun x => ?_) (fun x => ?_)
  · induction x using Bun.ind with
    | h g t =>
      apply BLaw.eq_of_key_eq
      change (lam7 (mSeven (Bun.mk g t) : MP 7)).key =
        (forgetC (bunLift liftData_seven (_, Bun.map _ _ (Bun.mk g t)))).key
      rw [mSeven_mk, hlam7, key_fSeven, key_forgetC, Bun.map_mk, key_bunLift, key_padIter]
      rfl
  · induction x using Bun.ind with
    | h g t =>
      apply BLaw.eq_of_key_eq
      change (forgetC (compSeven 8 (padIter bandParam_αs1 2 (lam5 (Bun.mk g t))))).key =
        (forgetC (bunLift liftData_seven (_, Bun.map _ _ (Bun.mk g t)))).key
      rw [key_forgetC, key_compSeven, key_padIter, hlam5, key_forgetC, Bun.map_mk, key_bunLift,
        key_padIter]
      rfl

/-- **The nonagonal square commutes up to homotopy in `B⁰₉`.** -/
theorem sq_nine (lam7 : C(MP 7, BSeven))
    (hlam7 : ∀ g t, (lam7 (Bun.mk g t)).key = liftKeyRot (aP 7) g t.key)
    (lam9 : C(MP 9, BNine)) (hlam9 : ∀ g t, (lam9 (Bun.mk g t)).key = liftKeyRot (aP 9) g t.key)
    (h9 : Set.MapsTo lam9 (M0P 9) B0Nine) :
    ((resMap lam9 h9).comp mNine).Homotopic (bNine.comp lam7) := by
  have h79 : aP 7 ≤ aP 9 := (aP_lt_aP (by norm_num) (by norm_num)).le
  let P : C(MP 7, Bun (BLaw 2 9 (-cos (uP 7)) fun _ => True)) :=
    Bun.map (padIter (N := 7) (bandParam_uP (p := 7) (by norm_num)) 2) (padIter_kSmul _ 2)
  let F : C(Icc (aP 7) (aP 9) × MP 7, BNine) :=
    (forgetRel relCond_nonagon : C(BLaw 3 10 α9 condNine, BNine)).comp
      ((bunLift liftData_nine).comp (ContinuousMap.prodMap (ContinuousMap.id _) P))
  refine homotopic_of_param (S := B0Nine) h79 F (fun q => Set.mem_range_self _) _ _
    (fun x => ?_) (fun x => ?_)
  · induction x using Bun.ind with
    | h g t =>
      apply BLaw.eq_of_key_eq
      change (lam9 (mNine (Bun.mk g t) : MP 9)).key =
        (forgetRel relCond_nonagon (bunLift liftData_nine (_, Bun.map _ _ (Bun.mk g t)))).key
      rw [mNine_mk, hlam9, key_fNine, key_forgetRel', Bun.map_mk, key_bunLift, key_padIter]
      rfl
  · induction x using Bun.ind with
    | h g t =>
      apply BLaw.eq_of_key_eq
      change (forgetRel relCond_nonagon (compNine 10 (padIter bandParam_seven 2
        (lam7 (Bun.mk g t))))).key =
        (forgetRel relCond_nonagon (bunLift liftData_nine (_, Bun.map _ _ (Bun.mk g t)))).key
      rw [key_forgetRel', key_compNine, key_padIter, hlam7, key_forgetRel', Bun.map_mk,
        key_bunLift, key_padIter]
      rfl

end SphericalRips.MarkLadder
