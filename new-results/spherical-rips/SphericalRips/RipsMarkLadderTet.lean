import SphericalRips.RipsMarkLadderMain

/-!
# The tetrahedral square at `p = 5`: the parameter homotopy

Manuscript, Section `sec:marked`, proof of Theorem `thm:marked` (`p = 5`): the map
`Λ₅ ∘ a : A → B⁰₅` sends `[g, k C₃]` to `g k L_{a₅}(t₀)`, the marked lift of the regular triangle
law `t₀`. The lifts `L_a(t₀)`, `a ∈ [1/3, a₅]`, have four points, so they are pentagon-free
(`liftData_tri`); this gives a homotopy to the map `[g, k C₃] ↦ g k L_{1/3}(t₀)` (`stage_tri`).
A rotation `κ` about the pole is then joined to the identity in `K ≅ SO(2)` (`homotopic_rotK`), so
the square commutes up to homotopy as soon as `g k L_{1/3}(t₀)` is the regular tetrahedron of
`forget [g, κ k C₃]` (`tetraSquare_of`).
-/

noncomputable section

set_option linter.unusedSectionVars false

open CategoryTheory Topology Real Set
open TopComb.Rips.Plateau

namespace SphericalRips.MarkLadder

open SphericalRips.ModelHom SphericalRips.Law SphericalRips.Attach SphericalRips.Marked
open SphericalRips.CircLaw SphericalRips.MarkLift

/-! ### The regular triangle with at most three points -/

/-- Point sets with at most three points. -/
def AtMostThree : Finset (Eu 2) → Prop := fun P => P.card ≤ 3

instance rotInv_atMostThree : RotInv 2 AtMostThree :=
  ⟨fun _ _ h => Finset.card_image_le.trans h⟩

theorem half_le_u3 : 1 / (((1 : ℕ) : ℝ) + 1) ≤ -cos (uP 3) := half_le_neg_cos_uP le_rfl

theorem card_image_simplexTup_le {n N : ℕ} (b : LabelledSimplex n (Fin (n + 2))) :
    (Finset.univ.image (simplexTup (N := N) b).1).card ≤ n + 2 := by
  calc (Finset.univ.image (simplexTup (N := N) b).1).card
      ≤ (Finset.univ.image fun i : Fin (n + 2) => (b.vertex i : Eu (n + 1))).card := by
        apply Finset.card_le_card
        intro v hv
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hv
        obtain ⟨i, hi⟩ := exists_vertex_simplexTup b j
        exact Finset.mem_image.2 ⟨i, Finset.mem_univ _, hi.symm⟩
    _ ≤ n + 2 := Finset.card_image_le.trans (by simp)

/-- The labelled regular triangle law, with the condition `AtMostThree`. -/
def triLabC : BalLab 2 5 (-cos (uP 3)) AtMostThree :=
  ⟨(simplexLab (n := 1) (N := 5) (by norm_num) half_le_u3 (triLab (angle 1))).1,
    (simplexLab (n := 1) (N := 5) (by norm_num) half_le_u3 (triLab (angle 1))).2.1,
    card_image_simplexTup_le _,
    (simplexLab (n := 1) (N := 5) (by norm_num) half_le_u3 (triLab (angle 1))).2.2.2⟩

/-- The regular triangle law `t₀` in `C_5(u₃)` with at most three points. -/
def triC : BLaw 2 5 (-cos (uP 3)) AtMostThree := BLaw.mk triLabC

theorem forgetC_triC : forgetC triC = triBase (N := 5) (by norm_num) half_le_u3 := by
  rw [triBase, triIncl_mk]; rfl

theorem triC_fixed : ∀ c ∈ C3, c • triC = triC := fun c hc => forgetC_injective (by
  rw [forgetC_kSmul, forgetC_triC, triBase_fixed _ _ hc])

/-! ### The lifts of the regular triangle -/

theorem αs1_lt_one : αs 1 < 1 := by
  rw [← MarkRel.aP_five_eq]; linarith [aP_lt_half (p := 5) (by norm_num)]

theorem third_le_aP5 : (1 : ℝ) / 3 ≤ aP 5 := by
  rw [← aP_three]; exact (aP_lt_aP (by norm_num) (by norm_num)).le

/-- Point sets with at most four points. -/
def AtMostFour : Finset (Eu 3) → Prop := fun P => P.card ≤ 4

instance rotInv_atMostFour : RotInv 3 AtMostFour :=
  ⟨fun _ _ h => Finset.card_image_le.trans h⟩

theorem pentFree_of_atMostFour {N : ℕ} :
    ∀ x ∈ bandTup 3 (Fin N) (αs 1), AtMostFour (Finset.univ.image x) →
      PentFreePts (Finset.univ.image x) := by
  intro x _ h T hT hcard
  have := Finset.card_le_card hT
  unfold AtMostFour at h
  omega

/-- **The lifts of the regular triangle for `a ∈ [1/3, a₅]`** have four points (hence are
pentagon-free laws of `B_6(r₅)`). -/
theorem liftData_tri :
    LiftData 5 (-cos (uP 3)) (αs 1) (1 / 3) (aP 5) AtMostThree AtMostFour where
  param a ha := liftParam_of (by norm_num) (by rw [aP_three]; exact ha.1)
    (ha.2.trans (MarkRel.aP_five_eq ▸ le_rfl)) αs1_lt_one
  cond a _ x _ hC _ := by
    rw [MarkRel.image_liftTup]
    exact (Finset.card_insert_le _ _).trans (by
      have := (Finset.card_image_le (s := Finset.univ.image x) (f := MarkLift.ringPt a)).trans hC
      omega)

/-- The orbit of the regular triangle: `[k] ↦ k t₀`. -/
def orbTri : C(K ⧸ C3, BLaw 2 5 (-cos (uP 3)) AtMostThree) := orbitC3 triC triC_fixed

theorem orbTri_smul (k : K) (x : K ⧸ C3) : orbTri (k • x) = k • orbTri x :=
  orbitC3_smul triC triC_fixed k x

/-- The family `(a, [g, k C₃]) ↦ g k L_a(t₀)` in `B₅`. -/
def famTri : C(Icc (1 / 3 : ℝ) (aP 5) × Amark, BFive) :=
  (forgetC : C(BLaw 3 6 (αs 1) PentFreePts, BFive)).comp ((BLaw.cond pentFree_of_atMostFour).comp
    ((bunLift liftData_tri).comp
      (ContinuousMap.prodMap (ContinuousMap.id _) (Bun.map orbTri orbTri_smul))))

/-- The map `[g, k C₃] ↦ g k L_{1/3}(t₀)` into `B⁰₅`. -/
def tetraLift : C(Amark, B0Five) :=
  ⟨fun x => ⟨famTri (⟨1 / 3, left_mem_Icc.2 third_le_aP5⟩, x), mem_range_self _⟩,
    (famTri.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩

theorem key_kSmul {N : ℕ} {α : ℝ} {C : Finset (Eu 2) → Prop} [RotInv 2 C] (k : K)
    (q : BLaw 2 N α C) : (k • q).key = q.key.map fun b => (rot 2 (kRot k) b.1, b.2) := by
  rw [kSmul_def, key_rotB]

theorem key_triP5 : (triP 5 (by norm_num)).key = (forgetC triC).key := by
  rw [forgetC_triC, ← BLaw.key_mono (neg_cos_uP_le (q := 3) (r := 5) (by norm_num) (by norm_num)),
    mono_triBase]

/-- **The parameter homotopy** `Λ₅ ∘ a ≃ tetraLift` (lifts of the regular triangle at
`a ∈ [1/3, a₅]`). -/
theorem stage_tri : ((resMap MarkRel.lam5 lam5_mapsTo').comp aFive).Homotopic tetraLift := by
  refine homotopic_of_param (S := B0Five) third_le_aP5 famTri (fun _ => mem_range_self _) _ _
    (fun x => ?_) (fun _ => rfl)
  induction x using Bun.ind with
  | h g c =>
    induction c using QuotientGroup.induction_on with
    | H k =>
      apply BLaw.eq_of_key_eq
      change (MarkRel.lam5 (aFive (Bun.mk g (QuotientGroup.mk k)) : MP 5)).key =
        (forgetC (BLaw.cond pentFree_of_atMostFour
          (bunLift liftData_tri (_, Bun.map orbTri _ (Bun.mk g (QuotientGroup.mk k)))))).key
      rw [aFive, ContinuousMap.comp_apply, val_bunCorner, Bun.map_mk, Bun.map_mk, forgetC_orbFive,
        orbitC3_mk, show MarkRel.lam5 = MarkRel.lamOf MarkRel.liftData_five from rfl, key_lamOf,
        key_forgetC, key_cond, Bun.map_mk, key_bunLift, orbTri, orbitC3_mk,
        key_kSmul, key_kSmul, key_triP5, key_forgetC]
      rfl

/-! ### Rotations about the pole -/

theorem mul_comm_K (k k' : K) : k * k' = k' * k :=
  circleEquivK.symm.injective (by rw [map_mul, map_mul, mul_comm])

/-- Right multiplication by `κ ∈ K` on `A`: `[g, k C₃] ↦ [g, κ k C₃]`. -/
def rotK (κ : K) : C(Amark, Amark) :=
  Bun.map ⟨fun x => κ • x, continuous_smul.comp (continuous_const.prodMk continuous_id)⟩
    fun k x => by
    change κ • k • x = k • κ • x
    rw [smul_smul, smul_smul, mul_comm_K]

/-- **Right multiplication by an element of `K` is homotopic to the identity** (`K ≅ SO(2)` is
path-connected). -/
theorem homotopic_rotK (κ : K) : (ContinuousMap.id Amark).Homotopic (rotK κ) := by
  have : PathConnectedSpace Circle := hasSphereHomology_circle.pathConnected
  let γ : Path (1 : Circle) (angle κ) := PathConnectedSpace.somePath _ _
  let F : C(unitInterval × (SO3 × (K ⧸ C3)), Amark) :=
    ⟨fun q => Bun.mk q.2.1 (toK (γ q.1) • q.2.2),
      Bun.continuous_mk.comp ((continuous_fst.comp continuous_snd).prodMk
        ((continuous_toK.comp (γ.continuous.comp continuous_fst)).smul
          (continuous_snd.comp continuous_snd)))⟩
  have hF : ∀ t g (k : K) x, F (t, (g * k, x)) = F (t, (g, k • x)) := by
    intro t g k x
    change Bun.mk (g * k) (toK (γ t) • x) = Bun.mk g (toK (γ t) • k • x)
    rw [Bun.mk_smul, smul_smul, smul_smul, mul_comm_K]
  let H := MarkLift.bunDesc F hF
  refine ⟨⟨H, fun x => ?_, fun x => ?_⟩⟩
  · induction x using Bun.ind with
    | h g c =>
      change Bun.mk g (toK (γ 0) • c) = Bun.mk g c
      rw [γ.source, map_one, one_smul]
  · induction x using Bun.ind with
    | h g c =>
      rw [rotK, Bun.map_mk]
      change Bun.mk g (toK (γ 1) • c) = Bun.mk g (κ • c)
      rw [γ.target]
      congr 2
      exact circleEquivK.apply_symm_apply κ

/-- **The tetrahedral square from the identification at `a = 1/3`.** -/
theorem tetraSquare_of (κ : K)
    (h : ∀ x, tetraLift x = qFive (forgetApex (rotK κ x))) : TetraSquare := by
  refine stage_tri.trans ?_
  have e : tetraLift = ((qFive.comp forgetApex).comp (rotK κ)) := ContinuousMap.ext h
  rw [e]
  have := (ContinuousMap.Homotopic.refl (qFive.comp forgetApex)).comp (homotopic_rotK κ).symm
  rwa [ContinuousMap.comp_id] at this

end SphericalRips.MarkLadder
