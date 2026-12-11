module

public import TopComb.Homotopy.JoinSuspension
public import TopComb.Homotopy.Sphere
public import Mathlib.Topology.TietzeExtension

@[expose] public section

/-!
# The product suspension of a map into `W − 0`, and Freudenthal for it

The `r = 2` local theory suspends a map `h : V → W` that does not vanish on the unit sphere of `V`
to `Σh : ℝ × V → ℝ × W`, `(t, v) ↦ (−t, h v)` (`TopComb.FrProd.susp`), with sup norms on products.
This file compares `Σh` on the unit sphere with the radial suspension
(`TopComb.JoinSusp.radialSusp`) and transfers Freudenthal to it.

* `TopComb.FrProd.Adm h`: `h` is continuous on the closed unit ball and does not vanish on the unit
  sphere; `TopComb.FrProd.bd h : C(S(V), W − 0)` is its restriction to the sphere.
* `TopComb.FrProd.homotopic_comparison` (**the comparison**): after the fixed homeomorphism
  `Ψ : S^{a+1} ≃ S(ℝ × V)`, `bd (Σh)` is homotopic in `ℝ × W − 0` to `ι ∘ radialSusp g_h`, where
  `g_h : Sᵃ → Sᵇ` is `h` on the sphere, normalized (`TopComb.FrProd.gOf`), and `ι` is a fixed
  inclusion `S^{b+1} → ℝ × W − 0`. The homotopy is one straight line: where the suspension
  coordinate is nonzero the first components have the same sign; where it is zero the second
  components are positive multiples of each other. So the values of `h` inside the ball never
  matter, and no cone construction is needed.
* `TopComb.FrProd.homotopic_susp`: `Σ` respects homotopy of the boundary maps;
* `TopComb.FrProd.homotopic_of_homotopic_susp` (**injectivity**, `1 ≤ a ≤ 2b − 2`, `b ≥ 2`);
* `TopComb.FrProd.exists_homotopic_susp` (**surjectivity**, `a ≤ 2b − 1`, `b ≥ 2`): every map
  `S(ℝ × V) → ℝ × W − 0` is homotopic to `bd (Σh)` for an admissible `h`.

Here `dim V = a + 1` and `dim W = b + 1`.
-/

noncomputable section

namespace TopComb.FrProd

open Metric Set ContinuousMap Module TauCeti TopComb.Freudenthal TopComb.JoinSusp
open scoped unitInterval

/-! ### Punctured spaces -/

section Punct

/-- The punctured space `E − 0`. -/
abbrev Punct (E : Type*) [Zero E] : Set E := {0}ᶜ

variable {E F X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace X]

/-- A convex combination of `1` and a positive number is positive. -/
theorem one_sub_add_mul_pos {s c : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hc : 0 < c) :
    0 < 1 - s + s * c := by
  rcases eq_or_lt_of_le hs0 with h0 | h0
  · subst h0; simp
  · nlinarith [mul_pos h0 hc]

omit [NormedSpace ℝ E] in
theorem coe_ne_zero (z : Punct E) : (z : E) ≠ 0 := z.2

/-- **Straight-line homotopy in `E − 0`**: two maps into `E − 0` whose values are never joined by
a segment through `0` are homotopic. -/
theorem homotopic_of_segment (f g : C(X, Punct E))
    (h : ∀ x, ∀ s : ℝ, 0 ≤ s → s ≤ 1 → (1 - s) • (f x : E) + s • (g x : E) ≠ 0) :
    f.Homotopic g :=
  ⟨{ toFun := fun p => ⟨(1 - (p.1 : ℝ)) • (f p.2 : E) + (p.1 : ℝ) • (g p.2 : E),
        h p.2 p.1 p.1.2.1 p.1.2.2⟩
     continuous_toFun := by fun_prop
     map_zero_left := fun x => by ext; simp
     map_one_left := fun x => by ext; simp }⟩

/-- Two maps into `E − 0` that differ by a positive factor are homotopic. -/
theorem homotopic_of_pos (f g : C(X, Punct E)) (c : X → ℝ) (hc : ∀ x, 0 < c x)
    (h : ∀ x, (g x : E) = c x • (f x : E)) : f.Homotopic g :=
  homotopic_of_segment f g fun x s hs0 hs1 => by
    rw [h x, smul_smul, ← add_smul]
    exact smul_ne_zero (one_sub_add_mul_pos hs0 hs1 (hc x)).ne' (coe_ne_zero (f x))

/-- The inclusion `S(F) → E − 0`, `y ↦ L y`. -/
def incl (L : F ≃L[ℝ] E) : C(sphere (0 : F) 1, Punct E) where
  toFun y := ⟨L y, by simpa using ne_zero_of_mem_unit_sphere y⟩
  continuous_toFun := by fun_prop

/-- The normalization `E − 0 → S(F)`, `z ↦ L⁻¹ z / ‖L⁻¹ z‖`. -/
def normalize (L : F ≃L[ℝ] E) : C(Punct E, sphere (0 : F) 1) where
  toFun z := ⟨‖L.symm z‖⁻¹ • L.symm z, by
    have hz : L.symm z ≠ 0 := by simpa using coe_ne_zero z
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hz)]⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    have h : ∀ z : Punct E, ‖L.symm z‖ ≠ 0 := fun z => by simpa using coe_ne_zero z
    exact ((continuous_norm.comp (L.symm.continuous.comp continuous_subtype_val)).inv₀ h).smul
      (L.symm.continuous.comp continuous_subtype_val)

theorem coe_normalize (L : F ≃L[ℝ] E) (z : Punct E) :
    (normalize L z : F) = ‖L.symm z‖⁻¹ • L.symm z := rfl

theorem normalize_incl (L : F ≃L[ℝ] E) (y : sphere (0 : F) 1) : normalize L (incl L y) = y := by
  ext1
  simp [coe_normalize, incl, norm_eq_of_mem_sphere]

theorem normalize_comp_incl (L : F ≃L[ℝ] E) : (normalize L).comp (incl L) = ContinuousMap.id _ :=
  ContinuousMap.ext (normalize_incl L)

/-- `incl ∘ normalize` is homotopic to the identity of `E − 0`. -/
theorem incl_comp_normalize_homotopic (L : F ≃L[ℝ] E) :
    ((incl L).comp (normalize L)).Homotopic (ContinuousMap.id _) := by
  refine homotopic_of_pos _ _ (fun z => ‖L.symm z‖) (fun z => by simpa using coe_ne_zero z)
    fun z => ?_
  have hz : ‖L.symm z‖ ≠ 0 := by simpa using coe_ne_zero z
  simp [incl, coe_normalize, smul_smul, mul_inv_cancel₀ hz]

/-- Maps into `E − 0` are homotopic iff their normalizations are. -/
theorem homotopic_iff_normalize (L : F ≃L[ℝ] E) {f g : C(X, Punct E)} :
    f.Homotopic g ↔ ((normalize L).comp f).Homotopic ((normalize L).comp g) := by
  refine ⟨fun h => (Homotopic.refl _).comp h, fun h => ?_⟩
  have h' := (Homotopic.refl (incl L)).comp h
  rw [← ContinuousMap.comp_assoc, ← ContinuousMap.comp_assoc] at h'
  have hf := (incl_comp_normalize_homotopic L).comp (Homotopic.refl f)
  have hg := (incl_comp_normalize_homotopic L).comp (Homotopic.refl g)
  rw [ContinuousMap.id_comp] at hf hg
  exact hf.symm.trans (h'.trans hg)

/-- Precomposition with a homeomorphism reflects homotopy. -/
theorem homotopic_comp_homeomorph_iff {X' Y : Type*} [TopologicalSpace X'] [TopologicalSpace Y]
    (e : X' ≃ₜ X) {f g : C(X, Y)} :
    (f.comp (e : C(X', X))).Homotopic (g.comp (e : C(X', X))) ↔ f.Homotopic g := by
  refine ⟨fun h => ?_, fun h => h.comp (Homotopic.refl _)⟩
  have h' := h.comp (Homotopic.refl (e.symm : C(X, X')))
  rwa [ContinuousMap.comp_assoc, ContinuousMap.comp_assoc, ← Homeomorph.coe_trans,
    Homeomorph.symm_trans_self, Homeomorph.coe_refl, ContinuousMap.comp_id,
    ContinuousMap.comp_id] at h'

end Punct

/-! ### Admissible maps and their suspension -/

section Adm

variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W]

/-- `h : V → W` is **admissible**: continuous on the closed unit ball, nonzero on the unit
sphere. -/
structure Adm (h : V → W) : Prop where
  cont : ContinuousOn h (closedBall 0 1)
  ne_zero : ∀ v ∈ sphere (0 : V) 1, h v ≠ 0

/-- The restriction of an admissible map to the unit sphere, as a map into `W − 0`. -/
def bd (h : V → W) (hh : Adm h) : C(sphere (0 : V) 1, Punct W) where
  toFun v := ⟨h v, hh.ne_zero v v.2⟩
  continuous_toFun := Continuous.subtype_mk
    ((hh.cont.mono sphere_subset_closedBall).comp_continuous continuous_subtype_val
      fun v => v.2) _

omit [NormedSpace ℝ V] [NormedSpace ℝ W] in
@[simp]
theorem coe_bd_apply (h : V → W) (hh : Adm h) (v : sphere (0 : V) 1) : (bd h hh v : W) = h v :=
  rfl

/-- The **suspension** `Σh : (t, v) ↦ (−t, h v)` (sup norm on `ℝ × V`). -/
def susp (h : V → W) : ℝ × V → ℝ × W := fun z => (-z.1, h z.2)

omit [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] in
theorem susp_apply (h : V → W) (z : ℝ × V) : susp h z = (-z.1, h z.2) := rfl

omit [NormedSpace ℝ V] in
theorem norm_eq_one_of_fst_eq_zero {A : Type*} [NormedAddCommGroup A] {z : A × V}
    (hz : z ∈ sphere (0 : A × V) 1) (h0 : z.1 = 0) : z.2 ∈ sphere (0 : V) 1 := by
  rw [mem_sphere_zero_iff_norm, Prod.norm_def, h0, norm_zero] at hz
  rw [mem_sphere_zero_iff_norm]
  rcases max_choice 0 ‖z.2‖ with h | h <;> rw [h] at hz
  · exact absurd hz zero_ne_one
  · exact hz

omit [NormedSpace ℝ V] [NormedSpace ℝ W] in
theorem Adm.susp {h : V → W} (hh : Adm h) : Adm (susp h) where
  cont := by
    refine ContinuousOn.prodMk continuous_fst.neg.continuousOn ?_
    exact hh.cont.comp continuous_snd.continuousOn fun z hz => by
      rw [mem_closedBall_zero_iff] at hz ⊢
      exact (norm_snd_le z).trans hz
  ne_zero z hz h0 := by
    have h1 : z.1 = 0 := by
      have := congrArg Prod.fst h0
      simpa only [FrProd.susp_apply, Prod.fst_zero, neg_eq_zero] using this
    exact hh.ne_zero z.2 (norm_eq_one_of_fst_eq_zero hz h1) (congrArg Prod.snd h0)

omit [NormedSpace ℝ V] in
/-- An admissible map with prescribed boundary values (Tietze). -/
theorem exists_adm_bd_eq [FiniteDimensional ℝ W] (k : C(sphere (0 : V) 1, Punct W)) :
    ∃ (h : V → W) (hh : Adm h), bd h hh = k := by
  have : TietzeExtension.{0, 0} W := by
    let e := ContinuousLinearEquiv.ofFinrankEq (finrank_fin_fun ℝ (n := finrank ℝ W)).symm
      (𝕜 := ℝ) (E := W)
    exact TietzeExtension.of_homeo e.toHomeomorph
  obtain ⟨K, hK⟩ := ContinuousMap.exists_restrict_eq (X := V) isClosed_sphere
    ⟨fun v => (k v : W), by fun_prop⟩
  have hKv : ∀ v : sphere (0 : V) 1, K v = k v := fun v => congrArg (· v) hK
  refine ⟨K, ⟨K.continuous.continuousOn, fun v hv => ?_⟩, ?_⟩
  · rw [show K v = K (⟨v, hv⟩ : sphere (0 : V) 1) from rfl, hKv]
    exact coe_ne_zero _
  · ext v
    exact hKv v

end Adm

/-! ### Coordinates on `ℝ^{n+2}` -/

section Split

/-- `ℝ^{n+2} ≃ ℝ^{n+1} × ℝ`, `y ↦ (init y, last y)` (Euclidean norms on both `ℝ^k`). -/
def splitL (n : ℕ) :
    EuclideanSpace ℝ (Fin (n + 1 + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) × ℝ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun y := (WithLp.toLp 2 fun i => y (Fin.castSucc i), y (Fin.last _))
      invFun z := WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (fun i => z.1 i) z.2)
      map_add' y y' := by ext <;> simp
      map_smul' c y := by ext <;> simp
      left_inv y := by
        ext i
        refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
      right_inv z := by ext <;> simp }

theorem splitL_apply_fst (n : ℕ) (y : EuclideanSpace ℝ (Fin (n + 1 + 1))) (i : Fin (n + 1)) :
    (splitL n y).1 i = y (Fin.castSucc i) := rfl

theorem splitL_apply_snd (n : ℕ) (y : EuclideanSpace ℝ (Fin (n + 1 + 1))) :
    (splitL n y).2 = y (Fin.last _) := rfl

theorem norm_sq_splitL (n : ℕ) (y : EuclideanSpace ℝ (Fin (n + 1 + 1))) :
    ‖y‖ ^ 2 = ‖(splitL n y).1‖ ^ 2 + (y (Fin.last _)) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
  simp [splitL_apply_fst]

end Split

/-! ### The radial suspension in coordinates -/

section RadialCoord

variable {a b : ℕ}

/-- The last coordinate is preserved by the radial suspension. -/
theorem radialSusp_last (g : C(Sph a, Sph b)) (y : Sph (a + 1)) :
    (radialSusp g y : EuclideanSpace ℝ (Fin (b + 1 + 1))) (Fin.last _) =
      (y : EuclideanSpace ℝ (Fin (a + 1 + 1))) (Fin.last _) := by
  obtain ⟨z, rfl⟩ := (euclideanSphereUnreducedSuspensionHomeomorph a).surjective y
  induction z using UnreducedSuspension.induction with | h p => ?_
  obtain ⟨x, t⟩ := p
  rw [radialSusp_apply, euclideanSphereUnreducedSuspensionHomeomorph_apply_last,
    euclideanSphereUnreducedSuspensionHomeomorph_apply_last]

/-- On the equator `{last = 0}` the radial suspension is `g` on the first coordinates. -/
theorem radialSusp_castSucc_of_last_eq_zero (g : C(Sph a, Sph b)) (y : Sph (a + 1)) (x : Sph a)
    (hx : ∀ i, (y : EuclideanSpace ℝ (Fin (a + 1 + 1))) (Fin.castSucc i) =
      (x : EuclideanSpace ℝ (Fin (a + 1))) i)
    (hy : (y : EuclideanSpace ℝ (Fin (a + 1 + 1))) (Fin.last _) = 0) (i : Fin (b + 1)) :
    (radialSusp g y : EuclideanSpace ℝ (Fin (b + 1 + 1))) (Fin.castSucc i) =
      (g x : EuclideanSpace ℝ (Fin (b + 1))) i := by
  obtain ⟨z, rfl⟩ := (euclideanSphereUnreducedSuspensionHomeomorph a).surjective y
  induction z using UnreducedSuspension.induction with | h p => ?_
  obtain ⟨x', t⟩ := p
  rw [euclideanSphereUnreducedSuspensionHomeomorph_apply_last] at hy
  have ht : (t : ℝ) = 1 / 2 := by linarith
  have hs : 2 * √((t : ℝ) * (1 - t)) = 1 := by
    rw [ht, show (1 : ℝ) / 2 * (1 - 1 / 2) = (1 / 2) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
    norm_num
  have hxx : x' = x := by
    ext j
    rw [← hx j, euclideanSphereUnreducedSuspensionHomeomorph_apply_castSucc, hs, one_mul]
  subst hxx
  rw [radialSusp_apply, euclideanSphereUnreducedSuspensionHomeomorph_apply_castSucc, hs, one_mul]

end RadialCoord

/-! ### The comparison `Σh ≃ ι ∘ radialSusp g_h` -/

section Comparison

variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] {a b : ℕ}
  (LV : EuclideanSpace ℝ (Fin (a + 1)) ≃L[ℝ] V) (LW : EuclideanSpace ℝ (Fin (b + 1)) ≃L[ℝ] W)

/-- The sphere map `g_h : Sᵃ → Sᵇ` of an admissible `h`: `x ↦ ν(LW⁻¹ h(ν(LV x)))`. -/
def gOf (h : V → W) (hh : Adm h) : C(Sph a, Sph b) :=
  (normalize LW).comp ((bd h hh).comp (unitSphereHomeomorph LV : C(Sph a, sphere (0 : V) 1)))

/-- `ℝ^{a+2} ≃ ℝ × V`, `y ↦ (−y_last, LV (init y))`. -/
def MV : EuclideanSpace ℝ (Fin (a + 1 + 1)) ≃L[ℝ] ℝ × V :=
  (splitL a).trans ((ContinuousLinearEquiv.prodComm ℝ _ _).trans
    ((ContinuousLinearEquiv.neg ℝ).prodCongr LV))

/-- `ℝ^{b+2} ≃ ℝ × W`, `y ↦ (y_last, LW (init y))`. -/
def MW : EuclideanSpace ℝ (Fin (b + 1 + 1)) ≃L[ℝ] ℝ × W :=
  (splitL b).trans ((ContinuousLinearEquiv.prodComm ℝ _ _).trans
    ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr LW))

theorem MV_apply (y : EuclideanSpace ℝ (Fin (a + 1 + 1))) :
    MV LV y = (-y (Fin.last _), LV (splitL a y).1) := rfl

theorem MW_apply (y : EuclideanSpace ℝ (Fin (b + 1 + 1))) :
    MW LW y = (y (Fin.last _), LW (splitL b y).1) := rfl

/-- **Comparison.** On `S^{a+1}`, `Σh ∘ Ψ` is homotopic in `ℝ × W − 0` to
`ι ∘ radialSusp g_h`. -/
theorem homotopic_comparison (h : V → W) (hh : Adm h) :
    ((bd (susp h) hh.susp).comp (unitSphereHomeomorph (MV LV) : C(Sph (a + 1), _))).Homotopic
      ((incl (MW LW)).comp (radialSusp (gOf LV LW h hh))) := by
  refine homotopic_of_segment _ _ fun y s hs0 hs1 => ?_
  set N := ‖MV LV y‖ with hN
  have hNpos : 0 < N := norm_pos_iff.2 (by simpa using ne_zero_of_mem_unit_sphere y)
  -- the two values
  have h0 : ((((bd (susp h) hh.susp).comp (unitSphereHomeomorph (MV LV) : C(Sph (a + 1), _))) y :
      Punct (ℝ × W)) : ℝ × W) =
      (N⁻¹ * (y : EuclideanSpace ℝ (Fin (a + 1 + 1))) (Fin.last _), h (N⁻¹ • LV (splitL a y).1)) := by
    change susp h (N⁻¹ • MV LV y) = _
    rw [MV_apply, susp_apply]
    simp
  have h1 : ((((incl (MW LW)).comp (radialSusp (gOf LV LW h hh))) y : Punct (ℝ × W)) : ℝ × W) =
      MW LW (radialSusp (gOf LV LW h hh) y) := rfl
  rw [h0, h1, MW_apply, radialSusp_last]
  intro hzero
  by_cases hl : (y : EuclideanSpace ℝ (Fin (a + 1 + 1))) (Fin.last _) = 0
  · -- on the equator: the second components are positive multiples
    have hsq := norm_sq_splitL a y
    rw [hl, norm_eq_of_mem_sphere y] at hsq
    have hu : (splitL a y).1 ∈ sphere (0 : EuclideanSpace ℝ (Fin (a + 1))) 1 := by
      rw [mem_sphere_zero_iff_norm]
      nlinarith [norm_nonneg (splitL a y).1]
    set x : Sph a := ⟨_, hu⟩
    have hrs : (splitL b (radialSusp (gOf LV LW h hh) y)).1 = (gOf LV LW h hh x :
        EuclideanSpace ℝ (Fin (b + 1))) := by
      ext i
      exact radialSusp_castSucc_of_last_eq_zero _ y x (fun j => rfl) hl i
    have hNx : N = ‖LV x‖ := by
      rw [hN, MV_apply, hl, Prod.norm_mk, neg_zero, norm_zero]
      exact max_eq_right (norm_nonneg _)
    set w := h (N⁻¹ • LV (splitL a y).1) with hw
    have hwx : w = (bd h hh (unitSphereHomeomorph LV x) : W) := by
      rw [hw, hNx]; rfl
    have hw0 : w ≠ 0 := by rw [hwx]; exact coe_ne_zero _
    have hg : LW (gOf LV LW h hh x : EuclideanSpace ℝ (Fin (b + 1))) =
        ‖LW.symm w‖⁻¹ • w := by
      change LW (normalize LW (bd h hh (unitSphereHomeomorph LV x)) :
        EuclideanSpace ℝ (Fin (b + 1))) = _
      rw [coe_normalize, ← hwx, map_smul, ContinuousLinearEquiv.apply_symm_apply]
    have h2 := congrArg Prod.snd hzero
    simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_zero, hrs, hg, smul_smul, ← add_smul] at h2
    have hc : 0 < ‖LW.symm w‖⁻¹ := inv_pos.2 (norm_pos_iff.2 (by simpa using hw0))
    exact smul_ne_zero (one_sub_add_mul_pos hs0 hs1 hc).ne' hw0 h2
  · -- off the equator: the first components have the same sign
    have h2 := congrArg Prod.fst hzero
    simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_zero, smul_eq_mul] at h2
    have hc : 0 < N⁻¹ := inv_pos.2 hNpos
    have : ((1 - s) * N⁻¹ + s) * (y : EuclideanSpace ℝ (Fin (a + 1 + 1))) (Fin.last _) = 0 := by
      rw [← h2]; ring
    rcases mul_eq_zero.1 this with h3 | h3
    · have := one_sub_add_mul_pos (s := 1 - s) (by linarith) (by linarith) hc
      linarith
    · exact hl h3

end Comparison

/-! ### One-step Freudenthal for the product suspension -/

section OneStep

variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] {a b : ℕ}

theorem homotopic_bd_iff (LV : EuclideanSpace ℝ (Fin (a + 1)) ≃L[ℝ] V)
    (LW : EuclideanSpace ℝ (Fin (b + 1)) ≃L[ℝ] W) {h h' : V → W} (hh : Adm h) (hh' : Adm h') :
    (bd h hh).Homotopic (bd h' hh') ↔ (gOf LV LW h hh).Homotopic (gOf LV LW h' hh') := by
  rw [homotopic_iff_normalize LW, ← homotopic_comp_homeomorph_iff (unitSphereHomeomorph LV)]
  exact Iff.rfl

theorem homotopic_bd_susp_iff (LV : EuclideanSpace ℝ (Fin (a + 1)) ≃L[ℝ] V)
    (LW : EuclideanSpace ℝ (Fin (b + 1)) ≃L[ℝ] W) {h h' : V → W} (hh : Adm h) (hh' : Adm h') :
    (bd (susp h) hh.susp).Homotopic (bd (susp h') hh'.susp) ↔
      (radialSusp (gOf LV LW h hh)).Homotopic (radialSusp (gOf LV LW h' hh')) := by
  rw [← homotopic_comp_homeomorph_iff (unitSphereHomeomorph (MV LV))]
  constructor
  · intro H
    have H1 := ((homotopic_comparison LV LW h hh).symm.trans H).trans
      (homotopic_comparison LV LW h' hh')
    have H2 := (Homotopic.refl (normalize (MW LW))).comp H1
    rwa [← comp_assoc, ← comp_assoc, normalize_comp_incl, id_comp, id_comp] at H2
  · intro H
    exact (homotopic_comparison LV LW h hh).trans
      (((Homotopic.refl _).comp H).trans (homotopic_comparison LV LW h' hh').symm)

theorem nonempty_euclidean_equiv (hV : finrank ℝ V = a + 1) :
    Nonempty (EuclideanSpace ℝ (Fin (a + 1)) ≃L[ℝ] V) := by
  have : FiniteDimensional ℝ V := FiniteDimensional.of_finrank_pos (by omega)
  exact ⟨ContinuousLinearEquiv.ofFinrankEq (by simp [hV])⟩

/-- **The suspension respects homotopy** of the boundary maps. -/
theorem homotopic_susp (hV : finrank ℝ V = a + 1) (hW : finrank ℝ W = b + 1) {h h' : V → W}
    (hh : Adm h) (hh' : Adm h') (H : (bd h hh).Homotopic (bd h' hh')) :
    (bd (susp h) hh.susp).Homotopic (bd (susp h') hh'.susp) := by
  obtain ⟨LV⟩ := nonempty_euclidean_equiv hV
  obtain ⟨LW⟩ := nonempty_euclidean_equiv hW
  rw [homotopic_bd_iff LV LW hh hh'] at H
  rw [homotopic_bd_susp_iff LV LW hh hh']
  exact radialSusp_homotopic H

/-- **Freudenthal injectivity for the product suspension**: for `dim V = a + 2`,
`dim W = b + 1`, `b ≥ 2` and `a + 1 ≤ 2b − 2`, if `Σh ≃ Σh'` on the unit sphere then `h ≃ h'` on
the unit sphere. -/
theorem homotopic_of_homotopic_susp (hV : finrank ℝ V = a + 1 + 1) (hW : finrank ℝ W = b + 1)
    (hb : 2 ≤ b) (hab : a + 1 ≤ 2 * b - 2) {h h' : V → W} (hh : Adm h) (hh' : Adm h')
    (H : (bd (susp h) hh.susp).Homotopic (bd (susp h') hh'.susp)) :
    (bd h hh).Homotopic (bd h' hh') := by
  obtain ⟨LV⟩ := nonempty_euclidean_equiv hV
  obtain ⟨LW⟩ := nonempty_euclidean_equiv hW
  rw [homotopic_bd_iff LV LW hh hh']
  rw [homotopic_bd_susp_iff LV LW hh hh'] at H
  have : NeZero b := ⟨by omega⟩
  exact radialSusp_injective hb hab H

/-- **Freudenthal surjectivity for the product suspension**: for `dim V = a + 2`,
`dim W = b + 1`, `b ≥ 2` and `a + 1 ≤ 2b − 1`, every map `S(ℝ × V) → ℝ × W − 0` is homotopic to
`Σh` on the unit sphere for an admissible `h`. -/
theorem exists_homotopic_susp [FiniteDimensional ℝ W] (hV : finrank ℝ V = a + 1 + 1)
    (hW : finrank ℝ W = b + 1) (hb : 2 ≤ b) (hab : a + 1 ≤ 2 * b - 1)
    (f : C(sphere (0 : ℝ × V) 1, Punct (ℝ × W))) :
    ∃ (h : V → W) (hh : Adm h), (bd (susp h) hh.susp).Homotopic f := by
  obtain ⟨LV⟩ := nonempty_euclidean_equiv hV
  obtain ⟨LW⟩ := nonempty_euclidean_equiv hW
  have : NeZero b := ⟨by omega⟩
  set Ψ := unitSphereHomeomorph (MV LV)
  obtain ⟨g, hg⟩ := radialSusp_surjective hb hab
    ((normalize (MW LW)).comp (f.comp (Ψ : C(Sph (a + 1 + 1), _))))
  obtain ⟨h, hh, hbd⟩ := exists_adm_bd_eq
    ((incl LW).comp (g.comp ((unitSphereHomeomorph LV).symm :
      C(sphere (0 : V) 1, Sph (a + 1)))))
  have hgh : gOf LV LW h hh = g := by
    refine ContinuousMap.ext fun x => ?_
    change normalize LW (bd h hh (unitSphereHomeomorph LV x)) = g x
    rw [hbd]
    change normalize LW (incl LW (g ((unitSphereHomeomorph LV).symm
      (unitSphereHomeomorph LV x)))) = g x
    rw [normalize_incl, Homeomorph.symm_apply_apply]
  refine ⟨h, hh, ?_⟩
  rw [← homotopic_comp_homeomorph_iff Ψ]
  refine (homotopic_comparison LV LW h hh).trans ?_
  rw [hgh, homotopic_iff_normalize (MW LW), ← comp_assoc, normalize_comp_incl, id_comp]
  exact hg

end OneStep

end TopComb.FrProd
