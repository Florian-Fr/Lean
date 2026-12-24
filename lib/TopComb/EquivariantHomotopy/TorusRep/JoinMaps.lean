module

public import TopComb.EquivariantHomotopy.TorusRep.SphereExtension
public import TopComb.EquivariantHomotopy.HomotopyRep.PairJoin
public import TopComb.EquivariantHomotopy.HomotopyRep.GHomotopyEquivalence

/-!
# Maps out of the join with a sphere

Let `S` be the boundary of the polydisc `P` of characters `χ₁, …, χ_m`. The join `X * S` is the
image of `P × X` under the map which sends `(w, x)` to the point with the coordinates
`x`, `w / |w|` and the weight `1 - |w|` of `X`. Homotopies out of `X * S` are therefore obtained
from homotopies of `P × X` which do not depend on `x` for `|w| = 1`. The join has the coarse
topology; for this reason the construction is composed with a deformation of the join which moves
a neighborhood of `S` to `S`.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction
open scoped unitInterval

namespace TopComb.TorusRep

open PairJoin (continuous_of)

variable {T : Type*} [CommGroup T] [TopologicalSpace T] {m : ℕ} {χ : Fin m → T →ₜ* Circle}

section Scale

/-- The coordinates of a point of the polydisc. -/
def vec (w : Poly χ) : Fin m → ℂ := fun i => (show Disc from w i).1

theorem continuous_vec : Continuous (vec : Poly χ → Fin m → ℂ) :=
  continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i)

theorem vec_injective : Function.Injective (vec : Poly χ → Fin m → ℂ) := fun _ _ h =>
  funext fun i => Subtype.ext (congrFun h i)

theorem continuous_of_vec {Z : Type*} [TopologicalSpace Z] {f : Z → Poly χ}
    (hf : Continuous fun z => vec (f z)) : Continuous f :=
  continuous_pi fun i => Continuous.subtype_mk ((continuous_apply i).comp hf) _

/-- The maximum norm. -/
def mag (w : Poly χ) : I :=
  ⟨‖vec w‖, norm_nonneg _, (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => (w i).2⟩

theorem continuous_mag : Continuous (mag : Poly χ → I) := continuous_vec.norm.subtype_mk _

theorem mag_eq_one_iff {w : Poly χ} : mag w = 1 ↔ ∃ i, size w i = 1 := by
  constructor
  · intro h
    have h1 : ‖vec w‖ = 1 := congrArg Subtype.val h
    by_contra! h2
    have h3 : ‖vec w‖ < 1 := (pi_norm_lt_iff zero_lt_one).mpr fun i =>
      lt_of_le_of_ne (w i).2 (h2 i)
    exact h3.ne h1
  · rintro ⟨i, hi⟩
    exact le_antisymm unitInterval.le_one' (Subtype.coe_le_coe.mp
      ((hi.symm.le).trans (norm_le_pi_norm (vec w) i)))

theorem norm_vec_smul (g : T) (w : Poly χ) : ‖vec (g • w)‖ = ‖vec w‖ := by
  have h (i : Fin m) : ‖vec (g • w) i‖ = ‖vec w i‖ := norm_rot _ _
  rw [Pi.norm_def, Pi.norm_def]
  exact congrArg NNReal.toReal (Finset.sup_congr rfl fun i _ => NNReal.coe_injective (h i))

theorem mag_smul (g : T) (w : Poly χ) : mag (g • w) = mag w := Subtype.ext (norm_vec_smul g w)

/-- Multiplication by a number in the unit interval. -/
def scale (r : I) (w : Poly χ) : Poly χ := fun i =>
  ⟨(r : ℝ) • vec w i, by
    rw [norm_smul, Real.norm_of_nonneg r.2.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) r.2.2).trans (w i).2⟩

theorem vec_scale (r : I) (w : Poly χ) : vec (scale r w) = (r : ℝ) • vec w := rfl

theorem scale_one (w : Poly χ) : scale 1 w = w := vec_injective (one_smul ℝ (vec w))

theorem scale_zero (w : Poly χ) (i : Fin m) : scale 0 w i = zero :=
  Subtype.ext (zero_smul ℝ (vec w i))

theorem scale_smul (r : I) (g : T) (w : Poly χ) : scale r (g • w) = g • scale r w := by
  refine funext fun i => Subtype.ext ?_
  change (r : ℝ) • ((χ i g : ℂ) * vec w i) = (χ i g : ℂ) * ((r : ℝ) • vec w i)
  exact (mul_smul_comm _ _ _).symm

theorem mag_scale (r : I) (w : Poly χ) : mag (scale r w) = r * mag w := Subtype.ext (by
  change ‖vec (scale r w)‖ = r * ‖vec w‖
  rw [vec_scale, norm_smul, Real.norm_of_nonneg r.2.1])

/-- The point `w / |w|` of the sphere. -/
def dir (w : Poly χ) (h : 0 < mag w) : PolySphere χ :=
  ⟨fun i => ⟨(‖vec w‖)⁻¹ • vec w i, by
    rw [norm_smul, norm_inv, norm_norm]
    exact inv_mul_le_one_of_le₀ (norm_le_pi_norm (vec w) i) (norm_nonneg _)⟩, by
    refine mag_eq_one_iff.mp (Subtype.ext ?_)
    change ‖(‖vec w‖)⁻¹ • vec w‖ = 1
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀]
    exact (show (0 : ℝ) < ‖vec w‖ from h).ne'⟩

theorem vec_dir (w : Poly χ) (h : 0 < mag w) : vec (dir w h).1 = (‖vec w‖)⁻¹ • vec w := rfl

theorem dir_smul (g : T) (w : Poly χ) (h : 0 < mag (g • w)) (h' : 0 < mag w) :
    dir (g • w) h = g • dir w h' := by
  refine Subtype.ext (funext fun i => Subtype.ext ?_)
  change (‖vec (g • w)‖)⁻¹ • ((χ i g : ℂ) * vec w i) = (χ i g : ℂ) * ((‖vec w‖)⁻¹ • vec w i)
  rw [norm_vec_smul]
  exact (mul_smul_comm _ _ _).symm

theorem continuous_dir : Continuous fun w : {w : Poly χ // 0 < mag w} => dir w.1 w.2 := by
  refine Continuous.subtype_mk (continuous_of_vec ?_) _
  have h : Continuous fun w : {w : Poly χ // 0 < mag w} => vec w.1 :=
    continuous_vec.comp continuous_subtype_val
  exact (h.norm.inv₀ fun w => (show (0 : ℝ) < ‖vec w.1‖ from w.2).ne').smul h

theorem scale_dir (w : Poly χ) (h : 0 < mag w) : scale (mag w) (dir w h).1 = w := by
  refine vec_injective ?_
  rw [vec_scale, vec_dir]
  exact smul_inv_smul₀ (show (0 : ℝ) < ‖vec w‖ from h).ne' _

theorem mag_sphere (s : PolySphere χ) : mag s.1 = 1 := mag_eq_one_iff.mpr s.2

theorem dir_scale (r : I) (s : PolySphere χ) (h : 0 < mag (scale r s.1)) :
    dir (scale r s.1) h = s := by
  have h1 : ‖vec s.1‖ = 1 := congrArg Subtype.val (mag_sphere s)
  have h2 : ‖vec (scale r s.1)‖ = r := by
    rw [vec_scale, norm_smul, h1, mul_one, Real.norm_of_nonneg r.2.1]
  have h3 : (r : ℝ) ≠ 0 := h2 ▸ (show (0 : ℝ) < ‖vec (scale r s.1)‖ from h).ne'
  refine Subtype.ext (vec_injective ?_)
  rw [vec_dir, h2, vec_scale]
  exact inv_smul_smul₀ h3 _

end Scale

section Join

variable {X : Type*} [TopologicalSpace X]

/-- The map `P × X → X * S`. -/
def joinMap (χ : Fin m → T →ₜ* Circle) (X : Type*) [TopologicalSpace X] :
    C(Poly χ × X, PairJoin X (PolySphere χ)) where
  toFun p := ⟨σ (mag p.1), fun _ => p.2, fun h => dir p.1 (PairJoin.symm_lt_one h)⟩
  continuous_toFun := by
    refine continuous_of (unitInterval.continuous_symm.comp (continuous_mag.comp continuous_fst))
      (continuous_snd.comp continuous_subtype_val) ?_
    exact continuous_dir.comp (f := fun p : {p : Poly χ × X // σ (mag p.1) < 1} =>
      (⟨p.1.1, PairJoin.symm_lt_one p.2⟩ : {w : Poly χ // 0 < mag w}))
      ((continuous_fst.comp continuous_subtype_val).subtype_mk _)

theorem joinMap_smul [MulAction T X] (g : T) (p : Poly χ × X) :
    joinMap χ X (g • p) = g • joinMap χ X p :=
  PairJoin.ext (congrArg σ (mag_smul g p.1)) (fun _ _ => rfl) fun h h' =>
    dir_smul g p.1 (PairJoin.symm_lt_one h) (PairJoin.symm_lt_one h')

/-- The coordinate in the polydisc of a point of the join. -/
def ball (p : PairJoin X (PolySphere χ)) : Poly χ :=
  if h : p.wt < 1 then scale (σ p.wt) (p.snd h).1 else fun _ => zero

omit [TopologicalSpace X] in
theorem ball_of_lt (p : PairJoin X (PolySphere χ)) (h : p.wt < 1) :
    ball p = scale (σ p.wt) (p.snd h).1 := dite_eq_left h

omit [TopologicalSpace X] in
theorem ball_of_not_lt (p : PairJoin X (PolySphere χ)) (h : ¬ p.wt < 1) :
    ball p = fun _ => zero := dite_eq_right h

omit [TopologicalSpace X] in
theorem mag_ball (p : PairJoin X (PolySphere χ)) : mag (ball p) = σ p.wt := by
  by_cases h : p.wt < 1
  · rw [ball_of_lt p h, mag_scale, mag_sphere, mul_one]
  · have h1 : p.wt = 1 := le_antisymm unitInterval.le_one' (not_lt.mp h)
    rw [ball_of_not_lt p h, h1, unitInterval.symm_one]
    exact Subtype.ext (norm_eq_zero.mpr rfl)

theorem continuous_ball : Continuous (ball : PairJoin X (PolySphere χ) → Poly χ) := by
  refine continuous_of_vec (continuous_iff_continuousAt.mpr fun p => ?_)
  by_cases h : p.wt < 1
  · have ho : IsOpen {p : PairJoin X (PolySphere χ) | p.wt < 1} :=
      isOpen_lt PairJoin.continuous_wt continuous_const
    refine ContinuousOn.continuousAt (s := {p | p.wt < 1}) ?_ (ho.mem_nhds h)
    rw [continuousOn_iff_continuous_domRestrict]
    refine Continuous.congr (f := fun p : {p : PairJoin X (PolySphere χ) | p.wt < 1} =>
      ((σ p.1.wt : I) : ℝ) • vec (p.1.snd p.2).1) ?_ fun p => ?_
    · have h₁ : Continuous fun p : {p : PairJoin X (PolySphere χ) // p.wt < 1} =>
          (p.1.snd p.2).1 := continuous_subtype_val.comp PairJoin.continuous_snd
      have h₂ : Continuous fun p : {p : PairJoin X (PolySphere χ) // p.wt < 1} => σ p.1.wt :=
        unitInterval.continuous_symm.comp (PairJoin.continuous_wt.comp continuous_subtype_val)
      exact (continuous_subtype_val.comp h₂).smul (continuous_vec.comp h₁)
    · exact (congrArg vec (ball_of_lt p.1 p.2)).symm
  · have h0 : vec (ball p) = 0 := by rw [ball_of_not_lt p h]; rfl
    refine continuousAt_iff_punctured_nhds.mpr ?_ |>.mono_left le_rfl
    rw [h0]
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    have h1 : Continuous fun p : PairJoin X (PolySphere χ) => ((σ p.wt : I) : ℝ) :=
      continuous_subtype_val.comp (unitInterval.continuous_symm.comp PairJoin.continuous_wt)
    have h2 := h1.tendsto p
    have h3 : ((σ p.wt : I) : ℝ) = 0 := by
      rw [le_antisymm unitInterval.le_one' (not_lt.mp h), unitInterval.symm_one]; rfl
    rw [h3] at h2
    exact (h2.mono_left nhdsWithin_le_nhds).congr fun p => (congrArg Subtype.val (mag_ball p)).symm

omit [TopologicalSpace X] in
theorem ball_smul [MulAction T X] (g : T) (p : PairJoin X (PolySphere χ)) :
    ball (g • p) = g • ball p := by
  by_cases h : p.wt < 1
  · rw [ball_of_lt p h, ball_of_lt (g • p) h]
    exact scale_smul _ g _
  · rw [ball_of_not_lt p h, ball_of_not_lt (g • p) h]
    exact funext fun i => (rot_zero _).symm

theorem joinMap_ball (p : PairJoin X (PolySphere χ)) (x : X) (hx : ∀ h, p.fst h = x) :
    joinMap χ X (ball p, x) = p := by
  refine PairJoin.ext ?_ (fun _ h => (hx h).symm) fun h h' => ?_
  · change σ (mag (ball p)) = p.wt
    rw [mag_ball, unitInterval.symm_symm]
  · change dir (ball p) (PairJoin.symm_lt_one h) = p.snd h'
    have key (w : Poly χ) (hw : w = scale (σ p.wt) (p.snd h').1) (h0 : 0 < mag w) :
        dir w h0 = p.snd h' := by
      subst hw
      exact dir_scale _ _ _
    exact key _ (ball_of_lt p h') _

/-! ### The deformation of the join -/

/-- The weight function of the deformation. -/
def clampWt (t s : I) : I :=
  ⟨max 0 (s - t * (1 - s)), le_max_left _ _, max_le zero_le_one (by
    have := mul_nonneg t.2.1 (sub_nonneg.mpr s.2.2)
    linarith [s.2.2])⟩

theorem pos_of_clampWt {t s : I} (h : 0 < clampWt t s) : 0 < s := by
  refine unitInterval.pos_iff_ne_zero.mpr fun hs => ?_
  have h1 : (0 : ℝ) < max 0 ((s : ℝ) - t * (1 - s)) := h
  rw [hs] at h1
  have := t.2.1
  simp at h1
  linarith

theorem lt_one_of_clampWt {t s : I} (h : clampWt t s < 1) : s < 1 := by
  refine unitInterval.lt_one_iff_ne_one.mpr fun hs => ?_
  have h1 : max 0 ((s : ℝ) - t * (1 - s)) < 1 := h
  rw [hs] at h1
  simp at h1

/-- The deformation of the join, which moves the points of weight at most `1/2` to `S`. -/
def clamp (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] :
    C(I × PairJoin X Y, PairJoin X Y) where
  toFun p := ⟨clampWt p.1 p.2.wt, fun h => p.2.fst (pos_of_clampWt h),
    fun h => p.2.snd (lt_one_of_clampWt h)⟩
  continuous_toFun := by
    have hc {P : I × PairJoin X Y → Prop} : Continuous fun p : {p // P p} => p.1.2 :=
      continuous_snd.comp continuous_subtype_val
    have hw : Continuous fun p : I × PairJoin X Y => p.2.wt :=
      PairJoin.continuous_wt.comp continuous_snd
    refine continuous_of ?_ (PairJoin.fst_comp hc fun p => pos_of_clampWt p.2)
      (PairJoin.snd_comp hc fun p => lt_one_of_clampWt p.2)
    exact Continuous.subtype_mk (by fun_prop) _

theorem clamp_zero (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] (p : PairJoin X Y) :
    clamp X Y (0, p) = p :=
  PairJoin.ext (Subtype.ext (by
    change max 0 ((p.wt : ℝ) - ((0 : I) : ℝ) * (1 - p.wt)) = p.wt
    rw [Set.Icc.coe_zero, zero_mul, sub_zero, max_eq_right p.wt.2.1])) (fun _ _ => rfl)
    fun _ _ => rfl

omit [TopologicalSpace T] in
theorem clamp_smul (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] [MulAction T X]
    [MulAction T Y] (g : T) (t : I) (p : PairJoin X Y) :
    clamp X Y (t, g • p) = g • clamp X Y (t, p) :=
  PairJoin.ext rfl (fun _ _ => rfl) fun _ _ => rfl

omit [TopologicalSpace T] in
theorem clamp_isGHomotopic (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] [MulAction T X]
    [MulAction T Y] : IsGHomotopic T (ContinuousMap.id (PairJoin X Y))
      ((clamp X Y).comp ⟨fun p => (1, p), by fun_prop⟩) :=
  ⟨clamp X Y, clamp_smul X Y, clamp_zero X Y, fun _ => rfl⟩

/-- The end of the deformation. -/
def clampOne (p : PairJoin X (PolySphere χ)) : PairJoin X (PolySphere χ) := clamp _ _ (1, p)

theorem clampOne_wt (p : PairJoin X (PolySphere χ)) :
    ((clampOne p).wt : ℝ) = max 0 (2 * (p.wt : ℝ) - 1) := by
  change max 0 ((p.wt : ℝ) - ((1 : I) : ℝ) * (1 - p.wt)) = _
  rw [Set.Icc.coe_one]
  congr 1
  ring

/-- **Maps out of the join.** A family of maps `H t : P × X → Y` and a family `s t : S → Y` with
`H t (w, x) = s t w` for `w ∈ S` give a family of maps out of the join `X * S`. If
`H t` and `s t` come from a map `F` of the join, the new map is `F` composed with the end
of the deformation. -/
theorem exists_join_family {Y : Type*} [TopologicalSpace Y] [MulAction T X]
    [MulAction T Y] (H : C(I × (Poly χ × X), Y)) (s : C(I × PolySphere χ, Y))
    (hs : ∀ t (w : PolySphere χ) x, H (t, (w.1, x)) = s (t, w))
    (hH : ∀ (g : T) t p, H (t, g • p) = g • H (t, p))
    (hsG : ∀ (g : T) t w, s (t, g • w) = g • s (t, w)) :
    ∃ F : C(I × PairJoin X (PolySphere χ), Y), (∀ (g : T) t p, F (t, g • p) = g • F (t, p)) ∧
      (∀ t (x : X), F (t, joinMap χ X (fun _ => zero, x)) = H (t, (fun _ => zero, x))) ∧
      ∀ t (F' : PairJoin X (PolySphere χ) → Y), (∀ p, H (t, p) = F' (joinMap χ X p)) →
        (∀ w, s (t, w) = F' ⟨0, fun h => (lt_irrefl _ h).elim, fun _ => w⟩) →
        ∀ p, F (t, p) = F' (clampOne p) := by
  classical
  let J := PairJoin X (PolySphere χ)
  let h2 : I := ⟨1 / 2, by norm_num, by norm_num⟩
  have hpos (p : J) (h : h2 ≤ p.wt) : 0 < p.wt := lt_of_lt_of_le
    (show (0 : ℝ) < 1 / 2 by norm_num) h
  have hlt (p : J) (h : p.wt ≤ h2) : p.wt < 1 := lt_of_le_of_lt h
    (show (1 / 2 : ℝ) < 1 by norm_num)
  let A : Set (I × J) := {p | h2 ≤ p.2.wt}
  let B : Set (I × J) := {p | p.2.wt ≤ h2}
  have hw : Continuous fun p : I × J => p.2.wt := PairJoin.continuous_wt.comp continuous_snd
  have hA : IsClosed A := isClosed_le continuous_const hw
  have hB : IsClosed B := isClosed_le hw continuous_const
  have hcl : Continuous (clampOne : J → J) := (clamp _ _).continuous.comp (by fun_prop)
  let f : C(A, Y) := ⟨fun p => H (p.1.1, (ball (clampOne p.1.2), p.1.2.fst (hpos _ p.2))),
    H.continuous.comp ((continuous_fst.comp continuous_subtype_val).prodMk
      ((continuous_ball.comp (hcl.comp (continuous_snd.comp continuous_subtype_val))).prodMk
        (PairJoin.fst_comp (continuous_snd.comp continuous_subtype_val) fun p => hpos _ p.2)))⟩
  let g : C(B, Y) := ⟨fun p => s (p.1.1, p.1.2.snd (hlt _ p.2)),
    s.continuous.comp ((continuous_fst.comp continuous_subtype_val).prodMk
      (PairJoin.snd_comp (continuous_snd.comp continuous_subtype_val) fun p => hlt _ p.2))⟩
  -- the points of weight at most `1/2`
  have hball (p : J) (h : p.wt ≤ h2) : ball (clampOne p) = (p.snd (hlt p h)).1 := by
    have h0 : (clampOne p).wt = 0 := Subtype.ext (by
      rw [clampOne_wt]
      have : (p.wt : ℝ) ≤ 1 / 2 := h
      exact max_eq_left (by linarith))
    have h1 : (clampOne p).wt < 1 := h0 ▸ zero_lt_one
    rw [ball_of_lt _ h1, h0, unitInterval.symm_zero, scale_one]
    rfl
  obtain ⟨F, hF₁, hF₂⟩ := exists_glue hA hB (fun p => le_total h2 p.2.wt) f g (by
    rintro ⟨t, p⟩ h h'
    change H (t, (ball (clampOne p), _)) = s (t, _)
    rw [hball p h']
    exact hs t _ _)
  refine ⟨F, ?_, ?_, ?_⟩
  · intro k t p
    rcases le_total h2 p.wt with h | h
    · rw [hF₁ (t, k • p) h, hF₁ (t, p) h]
      change H (t, (ball (clampOne (k • p)), k • p.fst _)) = k • H (t, _)
      rw [show clampOne (k • p) = k • clampOne p from clamp_smul _ _ k 1 p, ball_smul]
      exact hH k t (ball (clampOne p), p.fst (hpos p h))
    · rw [hF₂ (t, k • p) h, hF₂ (t, p) h]
      exact hsG k t _
  · intro t x
    let p : J := joinMap χ X (fun _ => zero, x)
    have h0 : p.wt = 1 := by
      change σ (mag _) = 1
      rw [show mag (fun _ => zero : Poly χ) = 0 from Subtype.ext (norm_eq_zero.mpr rfl),
        unitInterval.symm_zero]
    have h1 : h2 ≤ p.wt := h0 ▸ unitInterval.le_one'
    have h3 : ¬ (clampOne p).wt < 1 := by
      have : (clampOne p).wt = 1 := Subtype.ext (by
        rw [clampOne_wt, h0]
        norm_num)
      rw [this]
      exact lt_irrefl _
    refine (hF₁ (t, p) h1).trans ?_
    change H (t, (ball (clampOne p), x)) = _
    rw [ball_of_not_lt _ h3]
  · intro t F' h₁ h₂ p
    rcases le_total h2 p.wt with h | h
    · refine (hF₁ (t, p) h).trans ((h₁ _).trans (congrArg F' ?_))
      exact joinMap_ball (clampOne p) (p.fst (hpos p h)) fun _ => rfl
    · refine (hF₂ (t, p) h).trans ((h₂ _).trans (congrArg F' ?_))
      have h0 : (clampOne p).wt = 0 := Subtype.ext (by
        rw [clampOne_wt]
        have : (p.wt : ℝ) ≤ 1 / 2 := h
        exact max_eq_left (by linarith))
      exact PairJoin.ext h0.symm (fun h => (lt_irrefl _ h).elim) fun _ _ => rfl

end Join

end TopComb.TorusRep
