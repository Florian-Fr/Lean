module

public import TopComb.TransformationGroups.EquivariantJoinMapsNull
public import TopComb.TransformationGroups.EquivariantJoinMapsBasic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

@[expose] public section

/-!
# Maps on `B × I` with prescribed sides

Let `B` be the closed unit ball of a real normed space `V` of finite dimension and let `y` be a
point of a space `M`.

* `TopComb.exists_ball_extension`: each map on `∂B × I` which is constant with value `y` at the time
  `1` extends to a map `H` on `B × I` which is constant with value `y` at the time `1`.
* `TopComb.nullHomotopic_bottomMap`: if the sides of `H` are constant with value `x` at the time
  `0`, then the *bottom map* `v ↦ H(v, 0)`, extended by `x` to `V`, is determined by the sides up to
  a homotopy through maps which are constant outside `B`.
* `TopComb.exists_concat_slices`: concatenation in the direction of `I`.
* `TopComb.complexCoord`, `TopComb.complexRealCoord`: the coordinates of `ℂⁿ` and of `ℂⁿ × ℝ`.
* `TopComb.smulHom`: the action of a group on the homotopy groups at a fixed point.

This is elementary obstruction theory, used for the construction of equivariant maps in G. E.
Bredon, *Introduction to Compact Transformation Groups*, Theorem VI.10.2 (p. 355).
-/

noncomputable section

open Metric Set Topology unitInterval WithLp

namespace TopComb

/-! ### Concatenation -/

/-- **Concatenation** of two maps on `X × I`. Each time slice of the concatenation is a slice of one
of the two maps. -/
theorem exists_concat_slices {X M : Type*} [TopologicalSpace X] [TopologicalSpace M]
    (Φ Ψ : C(X × I, M))
    (h : ∀ z, Φ (z, 1) = Ψ (z, 0)) : ∃ Θ : C(X × I, M), (∀ z, Θ (z, 0) = Φ (z, 0)) ∧
      (∀ z, Θ (z, 1) = Ψ (z, 1)) ∧
      ∀ t, ∃ s, (∀ z, Θ (z, t) = Φ (z, s)) ∨ ∀ z, Θ (z, t) = Ψ (z, s) := by
  let e : ∀ t : I, C(X, X × I) := fun t => ⟨fun z => (z, t), by fun_prop⟩
  let H : (Φ.comp (e 0)).Homotopy (Φ.comp (e 1)) :=
    ⟨Φ.comp ⟨fun p => (p.2, p.1), by fun_prop⟩, fun _ => rfl, fun _ => rfl⟩
  let H' : (Φ.comp (e 1)).Homotopy (Ψ.comp (e 1)) :=
    ⟨Ψ.comp ⟨fun p => (p.2, p.1), by fun_prop⟩, fun z => (h z).symm, fun _ => rfl⟩
  refine ⟨(H.trans H').toContinuousMap.comp ⟨fun p => (p.2, p.1), by fun_prop⟩,
    (H.trans H').map_zero_left, (H.trans H').map_one_left, fun t => ?_⟩
  have h0 := t.2.1
  have h1 := t.2.2
  by_cases ht : (t : ℝ) ≤ 1 / 2
  · exact ⟨⟨2 * t, by linarith, by linarith⟩, .inl fun z =>
      (H.trans_apply H' (t, z)).trans (dite_eq_left ht)⟩
  · exact ⟨⟨2 * t - 1, by linarith, by linarith⟩, .inr fun z =>
      (H.trans_apply H' (t, z)).trans (dite_eq_right ht)⟩

/-! ### Extension over the ball -/

section Extension

variable {V M : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace M]

/-- Each map on `∂B × I` which is constant at the time `1` extends to a map on `B × I` which is
constant at the time `1`. -/
theorem exists_ball_extension (E : C(sphere (0 : V) 1 × I, M)) {y : M} (h : ∀ w, E (w, 1) = y) :
    ∃ H : C(closedBall (0 : V) 1 × I, M),
      (∀ (z : closedBall (0 : V) 1) (hz : ‖(z : V)‖ = 1) t,
        H (z, t) = E (⟨z, mem_sphere_zero_iff_norm.2 hz⟩, t)) ∧ ∀ z, H (z, 1) = y := by
  obtain ⟨G, h0, h1⟩ := (TauCeti.hasHomotopyExtensionProperty_iff.1
    (TauCeti.hasHomotopyExtensionProperty_sphere_closedBall (E := V)))
    (ContinuousMap.const _ y) (E.comp ⟨fun p => (⟨p.2.1.1, p.2.2⟩, σ p.1), by fun_prop⟩)
    fun a => (congrArg (fun t => E (⟨a.1.1, a.2⟩, t)) symm_zero).trans (h _)
  refine ⟨G.comp ⟨fun p => (σ p.2, p.1), by fun_prop⟩, fun z hz t => ?_, fun z => ?_⟩
  · refine (h1 (σ t) ⟨z, mem_sphere_zero_iff_norm.2 hz⟩).trans ?_
    change E (_, σ (σ t)) = _
    rw [symm_symm]
  · exact (congrArg (fun t => G (t, z)) symm_one).trans (h0 z)

end Extension

section Bottom

variable {V M : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace M]

/-- The radial retraction of `V` onto the closed unit ball. -/
def ballRetraction (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    C(V, closedBall (0 : V) 1) where
  toFun v := ⟨(max 1 ‖v‖)⁻¹ • v, mem_closedBall_zero_iff.2 (by
    have h : 0 < max 1 ‖v‖ := zero_lt_one.trans_le (le_max_left _ _)
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos h, inv_mul_le_iff₀ h, mul_one]
    exact le_max_right _ _)⟩
  continuous_toFun := by
    refine .subtype_mk (Continuous.smul (Continuous.inv₀ (by fun_prop) fun v => ?_) (by fun_prop)) _
    exact (zero_lt_one.trans_le (le_max_left _ _)).ne'

theorem coe_ballRetraction (v : V) : (ballRetraction V v : V) = (max 1 ‖v‖)⁻¹ • v := rfl

theorem ballRetraction_of_norm_le {v : V} (hv : ‖v‖ ≤ 1) :
    ballRetraction V v = ⟨v, mem_closedBall_zero_iff.2 hv⟩ :=
  Subtype.ext (by rw [coe_ballRetraction, max_eq_left hv, inv_one, one_smul])

theorem ballRetraction_coe (z : closedBall (0 : V) 1) : ballRetraction V z = z :=
  ballRetraction_of_norm_le (mem_closedBall_zero_iff.1 z.2)

theorem norm_ballRetraction {v : V} (hv : 1 ≤ ‖v‖) : ‖(ballRetraction V v : V)‖ = 1 := by
  rw [coe_ballRetraction, max_eq_right hv, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ (zero_lt_one.trans_le hv).ne']

/-- **The bottom map** `v ↦ H(v, 0)` of a map on `B × I`, extended radially to `V`. -/
def bottomMap (H : C(closedBall (0 : V) 1 × I, M)) : C(V, M) :=
  H.comp ⟨fun v => (ballRetraction V v, 0), by fun_prop⟩

theorem bottomMap_apply (H : C(closedBall (0 : V) 1 × I, M)) (v : V) :
    bottomMap H v = H (ballRetraction V v, 0) := rfl

theorem bottomMap_coe (H : C(closedBall (0 : V) 1 × I, M)) (z : closedBall (0 : V) 1) :
    bottomMap H z = H (z, 0) := by rw [bottomMap_apply, ballRetraction_coe]

theorem nullOutside_bottomMap {H : C(closedBall (0 : V) 1 × I, M)} {x : M}
    (h0 : ∀ z : closedBall (0 : V) 1, ‖(z : V)‖ = 1 → H (z, 0) = x) : NullOutside x (bottomMap H) :=
  fun _ hv => h0 _ (norm_ballRetraction hv)

/-- **The bottom map is determined by the sides and the top**, up to a homotopy through maps which
are constant outside the unit ball. -/
theorem nullHomotopic_bottomMap {H H' : C(closedBall (0 : V) 1 × I, M)} {x : M}
    (h0 : ∀ z : closedBall (0 : V) 1, ‖(z : V)‖ = 1 → H (z, 0) = x)
    (hS : ∀ z : closedBall (0 : V) 1, ‖(z : V)‖ = 1 → ∀ t, H (z, t) = H' (z, t))
    (h1 : ∀ z, H (z, 1) = H' (z, 1)) : NullHomotopic x (bottomMap H) (bottomMap H') := by
  let c : V → I := fun v => projIcc 0 1 zero_le_one (2 - ‖v‖)
  have hc : Continuous c := continuous_projIcc.comp (by fun_prop)
  have hc1 : ∀ {v}, ‖v‖ ≤ 1 → c v = 1 := fun hv => projIcc_of_right_le _ (by linarith)
  have hc0 : ∀ {v}, 2 ≤ ‖v‖ → c v = 0 := fun hv => projIcc_of_le_left _ (by linarith)
  have hn : ∀ v : V, ‖(2 : ℝ) • v‖ = 2 * ‖v‖ := fun v => by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos two_pos]
  let E (H : C(closedBall (0 : V) 1 × I, M)) : C(V, M) :=
    ⟨fun v => H (ballRetraction V ((2 : ℝ) • v), c ((2 : ℝ) • v)), by fun_prop⟩
  have key : ∀ H : C(closedBall (0 : V) 1 × I, M),
      (∀ z : closedBall (0 : V) 1, ‖(z : V)‖ = 1 → H (z, 0) = x) →
      NullHomotopic x (bottomMap H) (E H) := fun H h0 => by
    refine ((nullOutside_bottomMap h0).nullHomotopic_scale one_le_two
      (l₁ := (bottomMap H).comp ⟨fun v => (2 : ℝ) • v, by fun_prop⟩) fun _ => rfl).trans ?_
    refine ⟨⟨fun p => H (ballRetraction V ((2 : ℝ) • p.2), p.1 * c ((2 : ℝ) • p.2)), by fun_prop⟩,
      fun v => ?_, fun v => ?_, fun t v hv => ?_⟩
    · change H (_, 0 * _) = _
      rw [zero_mul]
      rfl
    · change H (_, 1 * _) = _
      rw [one_mul]
      rfl
    · change H (_, t * c ((2 : ℝ) • v)) = x
      have h2 : 2 ≤ ‖(2 : ℝ) • v‖ := by rw [hn]; linarith
      rw [hc0 h2, mul_zero, h0 _ (norm_ballRetraction (one_le_two.trans h2))]
  have h2 : E H = E H' := by
    ext v
    change H (_, _) = H' (_, _)
    rcases le_total ‖(2 : ℝ) • v‖ 1 with hv | hv
    · rw [hc1 hv, h1]
    · exact hS _ (norm_ballRetraction hv) _
  exact (key H h0).trans (h2 ▸ (key H' fun z hz => (hS z hz 0).symm.trans (h0 z hz)).symm)

end Bottom

/-! ### Coordinates of `ℂⁿ` and of `ℂⁿ × ℝ` -/

section Coordinates

/-- The coordinates of `ℂⁿ`: the real parts and the imaginary parts. -/
def complexCoord (n : ℕ) : CubeCoord (EuclideanSpace ℂ (Fin n)) (Fin (2 * n)) where
  equiv := LinearEquiv.toContinuousLinearEquiv
    { toFun v k := if (finProdFinEquiv.symm k).1 = 0 then (v (finProdFinEquiv.symm k).2).re else
        (v (finProdFinEquiv.symm k).2).im
      map_add' v w := by
        funext k
        change (if _ then ((v + w) _).re else ((v + w) _).im) =
          (if _ then _ else _) + if _ then _ else _
        split_ifs <;> rfl
      map_smul' c v := by
        funext k
        change (if _ then ((c • v) _).re else ((c • v) _).im) = c * if _ then _ else _
        split_ifs
        · exact Complex.smul_re c _
        · exact Complex.smul_im c _
      invFun w := toLp 2 fun i => ⟨w (finProdFinEquiv (0, i)), w (finProdFinEquiv (1, i))⟩
      left_inv v := PiLp.ext fun i => Complex.ext
        (by simp only [Equiv.symm_apply_apply]; rfl) (by simp only [Equiv.symm_apply_apply]; rfl)
      right_inv w := by
        funext k
        obtain ⟨⟨a, i⟩, rfl⟩ := finProdFinEquiv.surjective k
        simp only [Equiv.symm_apply_apply]
        fin_cases a <;> rfl }
  norm_le v := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun k => by
    refine le_trans ?_ (PiLp.norm_apply_le v (finProdFinEquiv.symm k).2)
    change ‖if _ then _ else _‖ ≤ _
    split_ifs
    · exact Complex.abs_re_le_norm _
    · exact Complex.abs_im_le_norm _

theorem complexCoord_re {n : ℕ} (v : EuclideanSpace ℂ (Fin n)) (i : Fin n) :
    (complexCoord n).equiv v (finProdFinEquiv (0, i)) = (v i).re := by
  change (if (finProdFinEquiv.symm (finProdFinEquiv _)).1 = 0 then _ else _) = _
  simp only [Equiv.symm_apply_apply]
  rfl

theorem complexCoord_im {n : ℕ} (v : EuclideanSpace ℂ (Fin n)) (i : Fin n) :
    (complexCoord n).equiv v (finProdFinEquiv (1, i)) = (v i).im := by
  change (if (finProdFinEquiv.symm (finProdFinEquiv _)).1 = 0 then _ else _) = _
  simp only [Equiv.symm_apply_apply]
  rfl

/-- The coordinates of `ℂⁿ × ℝ`; the coordinate with the index `0` is the one of `ℝ`. -/
def complexRealCoord (n : ℕ) :
    CubeCoord (EuclideanSpace ℂ (Fin n) × ℝ) (Fin (2 * n + 1)) where
  equiv := LinearEquiv.toContinuousLinearEquiv
    { toFun p := Fin.cons p.2 ((complexCoord n).equiv p.1)
      map_add' p q := by
        funext k
        refine Fin.cases rfl (fun i => ?_) k
        exact congrFun (map_add (complexCoord n).equiv p.1 q.1) i
      map_smul' c p := by
        funext k
        refine Fin.cases rfl (fun i => ?_) k
        exact congrFun (map_smul (complexCoord n).equiv c p.1) i
      invFun w := ((complexCoord n).equiv.symm (Fin.tail w), w 0)
      left_inv p := Prod.ext ((complexCoord n).equiv.symm_apply_apply _) rfl
      right_inv w := by
        funext k
        refine Fin.cases rfl (fun i => ?_) k
        exact congrFun ((complexCoord n).equiv.apply_symm_apply (Fin.tail w)) i }
  norm_le p := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun k => by
    refine Fin.cases (norm_snd_le p) (fun i => ?_) k
    exact (norm_le_pi_norm ((complexCoord n).equiv p.1) i).trans
      (((complexCoord n).norm_le _).trans (norm_fst_le p))

theorem complexRealCoord_zero {n : ℕ} (p : EuclideanSpace ℂ (Fin n) × ℝ) :
    (complexRealCoord n).equiv p 0 = p.2 := rfl

theorem complexRealCoord_symm_update {n : ℕ} (w : Fin (2 * n + 1) → ℝ) (r : ℝ) :
    (complexRealCoord n).equiv.symm (Function.update w 0 r) =
      (((complexRealCoord n).equiv.symm w).1, r) := by
  refine Prod.ext ?_ ((show _ = Function.update w 0 r 0 from rfl).trans
    (Function.update_self (0 : Fin (2 * n + 1)) r w))
  exact congrArg (complexCoord n).equiv.symm (Fin.tail_update_zero w r)

theorem complexRealCoord_symm_snd {n : ℕ} (w : Fin (2 * n + 1) → ℝ) :
    ((complexRealCoord n).equiv.symm w).2 = w 0 := rfl

end Coordinates

/-! ### The action on homotopy groups and rotations -/

section Action

variable {G M ι : Type*} [Group G] [TopologicalSpace M] [MulAction G M] [ContinuousConstSMul G M]
  [Nonempty ι] [DecidableEq ι] {x : M}

/-- The action of `g ∈ G` on the homotopy groups of `M` at a point `x` which is fixed by `G`. -/
def smulHom (ι : Type*) [Nonempty ι] [DecidableEq ι] (hx : ∀ g : G, g • x = x) (g : G) :
    HomotopyGroup ι M x →* HomotopyGroup ι M x :=
  HomotopyGroup.mapHom ⟨fun z => g • z, continuous_const_smul g⟩ (hx g)

theorem smulHom_mul (hx : ∀ g : G, g • x = x) (g h : G) (a : HomotopyGroup ι M x) :
    smulHom ι hx (g * h) a = smulHom ι hx g (smulHom ι hx h a) := by
  refine Eq.trans ?_ (HomotopyGroup.map_comp_apply _ _ _ _ a).symm
  exact HomotopyGroup.map_congr (ContinuousMap.ext fun z => mul_smul g h z) _ _ a

theorem smulHom_one (hx : ∀ g : G, g • x = x) (a : HomotopyGroup ι M x) :
    smulHom ι hx (1 : G) a = a :=
  (HomotopyGroup.map_congr (ContinuousMap.ext fun z => one_smul G z) _ rfl a).trans
    (HomotopyGroup.map_id_apply a)

/-- The action of a group as an action by automorphisms on the homotopy groups at a fixed point. -/
def smulMonoidHom (ι : Type*) [Nonempty ι] [DecidableEq ι] (hx : ∀ g : G, g • x = x) :
    G →* Monoid.End (HomotopyGroup ι M x) where
  toFun := smulHom ι hx
  map_one' := MonoidHom.ext (smulHom_one hx)
  map_mul' g h := MonoidHom.ext (smulHom_mul hx g h)

/-- The path from `1` to `c` in the group of complex numbers of absolute value one. -/
def unitPath (c : UnitC) : C(I, UnitC) :=
  ⟨fun t => ⟨Complex.exp ((t * Complex.arg c : ℝ) * Complex.I),
    mem_sphere_zero_iff_norm.2 (Complex.norm_exp_ofReal_mul_I _)⟩, by fun_prop⟩

theorem unitPath_zero (c : UnitC) : unitPath c 0 = 1 :=
  Subtype.ext (by simp [unitPath])

theorem unitPath_one (c : UnitC) : unitPath c 1 = c := by
  refine Subtype.ext ?_
  have h := Complex.norm_mul_exp_arg_mul_I c
  rw [mem_sphere_zero_iff_norm.1 c.2, Complex.ofReal_one, one_mul] at h
  exact (by simp [unitPath] : ((unitPath c 1 : UnitC) : ℂ) = _).trans h

/-- Rotations of `ℂⁿ` do not change the class of a map which is constant outside the unit ball. -/
theorem NullOutside.nullHomotopic_rotate {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {l l' : C(V, M)} (hl : NullOutside x l) (c : UnitC) (h : ∀ v, l' v = l ((c : ℂ) • v)) :
    NullHomotopic x l l' := by
  refine nullHomotopic_comp l ⟨fun p => ((unitPath c p.1 : UnitC) : ℂ) • p.2, by fun_prop⟩
    (fun t v hv => hl _ ?_) (fun v => ?_) fun v => ?_
  · change 1 ≤ ‖((unitPath c t : UnitC) : ℂ) • v‖
    rwa [norm_smul, mem_sphere_zero_iff_norm.1 (unitPath c t).2, one_mul]
  · change _ = l (((unitPath c 0 : UnitC) : ℂ) • v)
    rw [unitPath_zero, Metric.unitSphere.coe_one, one_smul]
  · change _ = l (((unitPath c 1 : UnitC) : ℂ) • v)
    rw [unitPath_one, h]

/-- Rotations of the factor `ℂⁿ` of `ℂⁿ × ℝ` do not change the class of a map which is constant
outside the unit ball. -/
theorem NullOutside.nullHomotopic_rotate_fst {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {l l' : C(V × ℝ, M)} (hl : NullOutside x l) (c : UnitC)
    (h : ∀ v r, l' (v, r) = l ((c : ℂ) • v, r)) : NullHomotopic x l l' := by
  refine nullHomotopic_comp l
    ⟨fun p => (((unitPath c p.1 : UnitC) : ℂ) • p.2.1, p.2.2), by fun_prop⟩
    (fun t v hv => hl _ ?_) (fun v => ?_) fun v => ?_
  · change 1 ≤ max ‖((unitPath c t : UnitC) : ℂ) • v.1‖ ‖v.2‖
    rw [norm_smul, mem_sphere_zero_iff_norm.1 (unitPath c t).2, one_mul]
    exact hv
  · change _ = l (((unitPath c 0 : UnitC) : ℂ) • v.1, v.2)
    rw [unitPath_zero, Metric.unitSphere.coe_one, one_smul]
  · change l' (v.1, v.2) = l (((unitPath c 1 : UnitC) : ℂ) • v.1, v.2)
    rw [unitPath_one, h]

end Action

end TopComb
