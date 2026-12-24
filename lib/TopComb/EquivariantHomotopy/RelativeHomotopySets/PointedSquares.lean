module

public import TopComb.GCW.Lifting

/-!
# The relative homotopy sets of a map

Let `h : B → Y` be a map and `b ∈ B`. The elements of `π_q(h, b)`, `q ≥ 1`, are represented by the
commutative squares of pointed maps `S^{q-1} → B`, `Dᵠ → Y` (T. tom Dieck, *Transformation Groups*,
II(2.2)). The space of these squares is `TopComb.PointedSquare h b q`, and `π_q(h, b)` is its set of
path components `TopComb.SquareHomotopySet h b q`.

`TopComb.isNConnected_iff_subsingleton_squareHomotopySet`: a `0`-connected map `h` is `n`-connected
if and only if `π_q(h, b)` is trivial for `1 ≤ q ≤ n` and all `b ∈ B`.
-/

public section

noncomputable section

open Set Metric Topology unitInterval

namespace TopComb

/-! ### The cube `[-1, 1]ᵠ` and the cube `[0, 1]ᵠ` -/

/-- The homeomorphism `[-1, 1]ᵠ ≃ [0, 1]ᵠ`, `y ↦ (y + 1) / 2`. -/
def cubeDiskHomeomorph (q : ℕ) : CubeDisk q ≃ₜ (Fin q → I) where
  toFun y := fun i ↦ ⟨((y : Fin q → ℝ) i + 1) / 2, by
    have := (norm_le_pi_norm (y : Fin q → ℝ) i).trans (CubeDisk.norm_le_one y)
    rw [Real.norm_eq_abs, abs_le] at this
    constructor <;> linarith [this.1, this.2]⟩
  invFun x := ⟨fun i ↦ 2 * (x i : ℝ) - 1, mem_closedBall_zero_iff.2
    ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i ↦ by
      rw [Real.norm_eq_abs]
      exact abs_le.2 ⟨by linarith [(x i).2.1], by linarith [(x i).2.2]⟩)⟩
  left_inv y := Subtype.ext (funext fun i ↦ by
    change 2 * (((y : Fin q → ℝ) i + 1) / 2) - 1 = _
    ring)
  right_inv x := funext fun i ↦ Subtype.ext (by
    change (2 * (x i : ℝ) - 1 + 1) / 2 = _
    ring)
  continuous_toFun := continuous_pi fun i ↦ Continuous.subtype_mk
    ((((continuous_apply i).comp continuous_subtype_val).add continuous_const).div_const _) _
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_pi fun i ↦ ?_) _
    exact (continuous_const.mul (continuous_subtype_val.comp (continuous_apply i))).sub
      continuous_const

/-- The homeomorphism `[-1, 1]ᵠ ≃ [0, 1]ᵠ` identifies the boundaries of the cubes. -/
theorem cubeDiskHomeomorph_mem_boundary_iff {q : ℕ} (y : CubeDisk q) :
    cubeDiskHomeomorph q y ∈ Cube.boundary (Fin q) ↔ y ∈ CubeDisk.boundary q := by
  have hle (i : Fin q) : |(y : Fin q → ℝ) i| ≤ 1 :=
    (norm_le_pi_norm (y : Fin q → ℝ) i).trans (CubeDisk.norm_le_one y)
  have h1 (i : Fin q) : (cubeDiskHomeomorph q y i = 0 ∨ cubeDiskHomeomorph q y i = 1) ↔
      |(y : Fin q → ℝ) i| = 1 := by
    rw [Subtype.ext_iff, Subtype.ext_iff, abs_eq zero_le_one]
    change ((y : Fin q → ℝ) i + 1) / 2 = 0 ∨ ((y : Fin q → ℝ) i + 1) / 2 = 1 ↔ _
    constructor
    · rintro (h | h)
      · exact .inr (by linarith)
      · exact .inl (by linarith)
    · rintro (h | h)
      · exact .inr (by linarith)
      · exact .inl (by linarith)
  change (∃ i, cubeDiskHomeomorph q y i = 0 ∨ cubeDiskHomeomorph q y i = 1) ↔
    ‖(y : Fin q → ℝ)‖ = 1
  simp only [h1]
  constructor
  · rintro ⟨i, hi⟩
    exact le_antisymm (CubeDisk.norm_le_one y) (hi.symm.trans_le
      (norm_le_pi_norm (y : Fin q → ℝ) i))
  · intro h
    by_contra! hne
    exact absurd h ((pi_norm_lt_iff zero_lt_one).2 fun i ↦ lt_of_le_of_ne (hle i) (hne i)).ne

/-- The base point `(1, …, 1)` of the sphere `S^{q-1}`, `q ≥ 1`. -/
def CubeDisk.corner (q : ℕ) [NeZero q] : CubeDisk.boundary q :=
  ⟨⟨fun _ ↦ 1, mem_closedBall_zero_iff.2 (by simp)⟩, by
    change ‖fun _ : Fin q ↦ (1 : ℝ)‖ = 1
    simp⟩

/-! ### Pointed squares -/

variable {B Y : Type*} [TopologicalSpace B] [TopologicalSpace Y]

/-- The space of the commutative squares of pointed maps `S^{q-1} → B`, `Dᵠ → Y` over
`h : B → Y` (T. tom Dieck, *Transformation Groups*, II(2.2)); the base point of `B` is `b`. -/
abbrev PointedSquare (h : C(B, Y)) (b : B) (q : ℕ) [NeZero q] : Type _ :=
  {s : C(CubeDisk.boundary q, B) × C(CubeDisk q, Y) //
    (∀ x : CubeDisk.boundary q, s.2 x = h (s.1 x)) ∧ s.1 (CubeDisk.corner q) = b}

/-- **The homotopy set `π_q(h, b)`** of a map `h : B → Y`, `q ≥ 1`: the path components of the space
of pointed squares. -/
@[expose] def SquareHomotopySet (h : C(B, Y)) (b : B) (q : ℕ) [NeZero q] : Type _ :=
  ZerothHomotopy (PointedSquare h b q)

namespace PointedSquare

variable {h : C(B, Y)} {b : B} {q : ℕ} [NeZero q]

instance : CompactSpace (CubeDisk.boundary q) :=
  isCompact_iff_compactSpace.1 (CubeDisk.isClosed_boundary q).isCompact

/-- Two pointed squares represent the same element of `π_q(h, b)` if and only if they are joined by
a homotopy of pointed squares: homotopies `a_t : S^{q-1} → B` and `c_t : Dᵠ → Y` with
`c_t = h a_t` on `S^{q-1}` and `a_t(*) = b`. -/
theorem joined_iff (s s' : PointedSquare h b q) : Joined s s' ↔
    ∃ (a : C(I × CubeDisk.boundary q, B)) (c : C(I × CubeDisk q, Y)),
      (∀ t (x : CubeDisk.boundary q), c (t, x) = h (a (t, x))) ∧
      (∀ t, a (t, CubeDisk.corner q) = b) ∧ (∀ x, a (0, x) = s.1.1 x) ∧
      (∀ x, a (1, x) = s'.1.1 x) ∧ (∀ x, c (0, x) = s.1.2 x) ∧ ∀ x, c (1, x) = s'.1.2 x := by
  constructor
  · rintro ⟨γ⟩
    have hγ : Continuous fun t ↦ (γ t).1 := continuous_subtype_val.comp γ.continuous
    refine ⟨⟨fun z ↦ (γ z.1).1.1 z.2, (hγ.fst.comp continuous_fst).eval continuous_snd⟩,
      ⟨fun z ↦ (γ z.1).1.2 z.2, (hγ.snd.comp continuous_fst).eval continuous_snd⟩,
      fun t x ↦ (γ t).2.1 x, fun t ↦ (γ t).2.2, fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
    · exact congrArg (fun r : PointedSquare h b q ↦ r.1.1 x) γ.source
    · exact congrArg (fun r : PointedSquare h b q ↦ r.1.1 x) γ.target
    · exact congrArg (fun r : PointedSquare h b q ↦ r.1.2 x) γ.source
    · exact congrArg (fun r : PointedSquare h b q ↦ r.1.2 x) γ.target
  · rintro ⟨a, c, hac, hab, ha0, ha1, hc0, hc1⟩
    exact ⟨{
      toFun := fun t ↦ ⟨(a.curry t, c.curry t), hac t, hab t⟩
      continuous_toFun := (a.curry.continuous.prodMk c.curry.continuous).subtype_mk _
      source' := Subtype.ext (Prod.ext (ContinuousMap.ext ha0) (ContinuousMap.ext hc0))
      target' := Subtype.ext (Prod.ext (ContinuousMap.ext ha1) (ContinuousMap.ext hc1)) }⟩

end PointedSquare

/-- The segment from `x` to `y` in the cube. -/
private def segment' {q : ℕ} (t : I) (x y : CubeDisk q) : CubeDisk q :=
  ⟨(1 - (t : ℝ)) • (x : Fin q → ℝ) + (t : ℝ) • (y : Fin q → ℝ),
    convex_closedBall (0 : Fin q → ℝ) 1 x.2 y.2 (sub_nonneg.2 t.2.2) t.2.1 (by ring)⟩

private theorem continuous_segment' {q : ℕ} :
    Continuous fun z : I × CubeDisk q × CubeDisk q ↦ segment' z.1 z.2.1 z.2.2 :=
  Continuous.subtype_mk (by fun_prop) _

private theorem segment'_zero {q : ℕ} (x y : CubeDisk q) : segment' 0 x y = x :=
  Subtype.ext (by simp [segment'])

private theorem segment'_one {q : ℕ} (x y : CubeDisk q) : segment' 1 x y = y :=
  Subtype.ext (by simp [segment'])

private theorem segment'_self {q : ℕ} (t : I) (x : CubeDisk q) : segment' t x x = x :=
  Subtype.ext (by simp only [segment']; rw [← add_smul, sub_add_cancel, one_smul])

variable {h : C(B, Y)}

/-- If `h` has the disk lifting property in dimension `q`, then `π_q(h, b)` is trivial. -/
theorem HasDiskLifting.subsingleton_squareHomotopySet {q : ℕ} [NeZero q] (hq : HasDiskLifting h q)
    (b : B) : Subsingleton (SquareHomotopySet h b q) := by
  -- every square is joined to the constant one
  suffices H : ∀ s : PointedSquare h b q, Joined s
      ⟨(ContinuousMap.const _ b, ContinuousMap.const _ (h b)), fun _ ↦ rfl, rfl⟩ from
    ⟨fun u v ↦ Quotient.inductionOn₂ u v fun s s' ↦ Quotient.sound ((H s).trans (H s').symm)⟩
  rintro ⟨⟨a, c⟩, hac, hab⟩
  obtain ⟨a', ha', L, hL0, hL1, hLs⟩ := hq a c hac
  refine Joined.trans (y := (⟨(a, h.comp a'), fun x ↦ congrArg h (ha' x), hab⟩ :
    PointedSquare h b q)) ?_ ?_
  · exact (PointedSquare.joined_iff _ _).2 ⟨a.comp ContinuousMap.snd, L,
      fun t x ↦ (hLs t x).trans (hac x), fun _ ↦ hab, fun _ ↦ rfl, fun _ ↦ rfl, hL0, hL1⟩
  · let S : C(I × CubeDisk q, B) := ⟨fun z ↦ a' (segment' z.1 z.2 (CubeDisk.corner q)),
      a'.continuous.comp (continuous_segment'.comp
        (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)))⟩
    have hb : a' (CubeDisk.corner q) = b := (ha' _).trans hab
    refine (PointedSquare.joined_iff _ _).2 ⟨⟨fun z ↦ S (z.1, z.2), S.continuous.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))⟩, h.comp S,
      fun _ _ ↦ rfl, fun t ↦ ?_, fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
    · exact (congrArg a' (segment'_self _ _)).trans hb
    · exact (congrArg a' (segment'_zero _ _)).trans (ha' x)
    · exact (congrArg a' (segment'_one _ _)).trans hb
    · exact congrArg (fun y ↦ h (a' y)) (segment'_zero _ _)
    · exact congrArg h ((congrArg a' (segment'_one _ _)).trans hb)

/-- If `π_q(h, b)` is trivial for all `b ∈ B`, then `h` has the disk lifting property in
dimension `q`. -/
theorem hasDiskLifting_of_subsingleton_squareHomotopySet {q : ℕ} [NeZero q]
    (hq : ∀ b, Subsingleton (SquareHomotopySet h b q)) : HasDiskLifting h q := by
  classical
  intro a c hac
  let b := a (CubeDisk.corner q)
  have hs : Joined (⟨(a, c), hac, rfl⟩ : PointedSquare h b q)
      ⟨(ContinuousMap.const _ b, ContinuousMap.const _ (h b)), fun _ ↦ rfl, rfl⟩ :=
    Quotient.exact ((hq b).elim (Quotient.mk _ _) (Quotient.mk _ _))
  obtain ⟨A, C, hAC, -, hA0, hA1, hC0, hC1⟩ := (PointedSquare.joined_iff _ _).1 hs
  let ρ := CubeDisk.squash q
  let τ : CubeDisk q → I := fun x ↦ projIcc 0 1 zero_le_one (2 - 2 * ‖(x : Fin q → ℝ)‖)
  have hτ : Continuous τ := (continuous_projIcc (h := zero_le_one)).comp
    (continuous_const.sub (continuous_const.mul (continuous_norm.comp continuous_subtype_val)))
  have hτ1 (x : CubeDisk q) (hx : ‖(x : Fin q → ℝ)‖ ≤ 1 / 2) : τ x = 1 :=
    projIcc_of_right_le _ (by linarith)
  have hτ0 (x : CubeDisk q) (hx : x ∈ CubeDisk.boundary q) : τ x = 0 :=
    projIcc_of_le_left _ (by rw [show ‖(x : Fin q → ℝ)‖ = 1 from hx]; norm_num)
  -- the homotopy `A` on the outer shell, constant inside
  let F : CubeDisk q → B := fun x ↦ if hx : 1 / 2 ≤ ‖(x : Fin q → ℝ)‖ then
    A (τ x, ⟨ρ x, CubeDisk.norm_squash hx⟩) else b
  have hFout (x : CubeDisk q) (hx : 1 / 2 ≤ ‖(x : Fin q → ℝ)‖) :
      F x = A (τ x, ⟨ρ x, CubeDisk.norm_squash hx⟩) := dite_eq_left hx
  have hFin (x : CubeDisk q) (hx : ‖(x : Fin q → ℝ)‖ ≤ 1 / 2) : F x = b := by
    by_cases h' : 1 / 2 ≤ ‖(x : Fin q → ℝ)‖
    · rw [hFout x h', hτ1 x hx]
      exact hA1 _
    · exact dite_eq_right h'
  have hn : Continuous fun x : CubeDisk q ↦ ‖(x : Fin q → ℝ)‖ :=
    continuous_norm.comp continuous_subtype_val
  have hFc : Continuous F := by
    have hcov : {x : CubeDisk q | 1 / 2 ≤ ‖(x : Fin q → ℝ)‖} ∪
        {x | ‖(x : Fin q → ℝ)‖ ≤ 1 / 2} = univ := by
      ext x
      simp only [mem_union, mem_ofPred_eq, mem_univ, iff_true]
      exact le_total _ _
    rw [← continuousOn_univ, ← hcov]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_le continuous_const hn)
      (isClosed_le hn continuous_const)
    · rw [continuousOn_iff_continuous_domRestrict]
      refine (A.continuous.comp ((hτ.comp continuous_subtype_val).prodMk
        ((ρ.continuous.comp continuous_subtype_val).subtype_mk
          fun x ↦ CubeDisk.norm_squash (x := x.1) x.2))).congr fun x ↦ ?_
      exact (hFout x.1 x.2).symm
    · exact continuousOn_const.congr fun x hx ↦ hFin x hx
  have hhF (x : CubeDisk q) : C (τ x, ρ x) = h (F x) := by
    by_cases hx : 1 / 2 ≤ ‖(x : Fin q → ℝ)‖
    · exact (hAC _ ⟨ρ x, CubeDisk.norm_squash hx⟩).trans (congrArg h (hFout x hx).symm)
    · rw [hFin x (not_le.1 hx).le, hτ1 x (not_le.1 hx).le]
      exact hC1 _
  refine ⟨⟨F, hFc⟩, fun x ↦ ?_, ⟨fun z ↦ C (z.1 * τ z.2, segment' z.1 z.2 (ρ z.2)),
    C.continuous.comp ((continuous_fst.mul (hτ.comp continuous_snd)).prodMk
      (continuous_segment'.comp (continuous_fst.prodMk
        (continuous_snd.prodMk (ρ.continuous.comp continuous_snd)))))⟩, fun x ↦ ?_, fun x ↦ ?_,
    fun t x ↦ ?_⟩
  · have hx : 1 / 2 ≤ ‖((x : CubeDisk q) : Fin q → ℝ)‖ := by
      rw [show ‖((x : CubeDisk q) : Fin q → ℝ)‖ = 1 from x.2]
      norm_num
    refine (hFout x hx).trans ?_
    rw [hτ0 x x.2, hA0]
    exact congrArg a (Subtype.ext (a1 := ⟨ρ x, _⟩) (CubeDisk.squash_of_mem_boundary x.2))
  · change C (0 * τ x, segment' 0 x (ρ x)) = _
    rw [zero_mul, segment'_zero]
    exact hC0 x
  · change C (1 * τ x, segment' 1 x (ρ x)) = _
    rw [one_mul, segment'_one]
    exact hhF x
  · change C (t * τ x, segment' t x (ρ x)) = _
    rw [hτ0 x x.2, mul_zero, show ρ x = x from CubeDisk.squash_of_mem_boundary x.2, segment'_self]
    exact hC0 x

/-! ### The disk lifting property and connectedness -/

open GenLoop in
/-- A map with the disk lifting property in the dimensions `q ≤ n` is `n`-connected. -/
theorem isNConnected_of_forall_hasDiskLifting {n : ℕ} (hq : ∀ q ≤ n, HasDiskLifting h q) :
    h.IsNConnected n where
  exists_joined y := by
    have hb0 (x : CubeDisk.boundary 0) : False := by
      have := x.2
      simp [CubeDisk.boundary, CubeDisk.norm_eq_zero] at this
    obtain ⟨a', -, L, hL0, hL1, -⟩ := hq 0 n.zero_le ⟨fun x ↦ (hb0 x).elim,
      continuous_iff_continuousAt.2 fun x ↦ (hb0 x).elim⟩ (ContinuousMap.const _ y)
      fun x ↦ (hb0 x).elim
    exact ⟨a' (CubeDisk.center 0), ⟨Path.symm
      { toFun := fun t ↦ L (t, CubeDisk.center 0)
        continuous_toFun := by fun_prop
        source' := hL0 _
        target' := hL1 _ }⟩⟩
  injective k hk x₀ := by
    classical
    intro u v huv
    induction u using Quotient.inductionOn with | _ f
    induction v using Quotient.inductionOn with | _ g
    obtain ⟨H⟩ := Quotient.exact huv
    let e := cubeDiskHomeomorph k
    have he {y : CubeDisk k} (hy : y ∈ CubeDisk.boundary k) : e y ∈ Cube.boundary (Fin k) :=
      (cubeDiskHomeomorph_mem_boundary_iff y).2 hy
    let A : I × CubeDisk k → B := fun p ↦
      if p.1 = 0 then f.1 (e p.2) else if p.1 = 1 then g.1 (e p.2) else x₀
    have hA0 (y : CubeDisk k) : A (0, y) = f.1 (e y) := ite_eq_left rfl
    have hA1 (y : CubeDisk k) : A (1, y) = g.1 (e y) :=
      (ite_eq_right one_ne_zero).trans (ite_eq_left rfl)
    have hAs (t : I) (y : CubeDisk k) (hy : y ∈ CubeDisk.boundary k) : A (t, y) = x₀ := by
      by_cases h0 : t = 0
      · rw [h0, hA0]
        exact f.2 _ (he hy)
      by_cases h1 : t = 1
      · rw [h1, hA1]
        exact g.2 _ (he hy)
      · exact (ite_eq_right h0).trans (ite_eq_right h1)
    have hAc : ContinuousOn A (cubeSuccBoundary k) := by
      have c0 : IsClosed {p : I × CubeDisk k | p.1 = 0} := isClosed_eq continuous_fst
        continuous_const
      have c1 : IsClosed {p : I × CubeDisk k | p.1 = 1} := isClosed_eq continuous_fst
        continuous_const
      have cs : IsClosed {p : I × CubeDisk k | p.2 ∈ CubeDisk.boundary k} :=
        (CubeDisk.isClosed_boundary k).preimage continuous_snd
      refine ContinuousOn.union_of_isClosed (s := {p : I × CubeDisk k | p.1 = 0})
        (t := {p : I × CubeDisk k | p.1 = 1} ∪ {p | p.2 ∈ CubeDisk.boundary k}) ?_
        (ContinuousOn.union_of_isClosed ?_ ?_ c1 cs) c0 (c1.union cs)
      · refine (f.1.continuous.comp (e.continuous.comp continuous_snd)).continuousOn.congr ?_
        rintro ⟨t, y⟩ rfl
        exact hA0 y
      · refine (g.1.continuous.comp (e.continuous.comp continuous_snd)).continuousOn.congr ?_
        rintro ⟨t, y⟩ rfl
        exact hA1 y
      · exact continuousOn_const.congr fun (p : I × CubeDisk k) hp ↦ hAs p.1 p.2 hp
    let d := cubeSuccHomeomorph k
    have hH (p : I × CubeDisk k) (hp : p ∈ cubeSuccBoundary k) : H (p.1, e p.2) = h (A p) := by
      obtain ⟨t, y⟩ := p
      rcases hp with hp | hp | hp
      · obtain rfl : t = 0 := hp
        rw [hA0]
        exact (H.apply_zero _).trans (GenLoop.map_apply _ _ f _)
      · obtain rfl : t = 1 := hp
        rw [hA1]
        exact (H.apply_one _).trans (GenLoop.map_apply _ _ g _)
      · rw [hAs t y hp]
        exact (H.eq_fst t (he hp)).trans ((GenLoop.map_apply _ _ f _).trans
          (congrArg h (f.2 _ (he hp))))
    obtain ⟨a', ha', -⟩ := hq (k + 1) hk ⟨fun x ↦ A (d x), hAc.comp_continuous
      (d.continuous.comp continuous_subtype_val) fun x ↦ (cubeSuccHomeomorph_mem_iff _).2 x.2⟩
      ⟨fun x ↦ H ((d x).1, e (d x).2), H.continuous.comp ((continuous_fst.comp d.continuous).prodMk
        (e.continuous.comp (continuous_snd.comp d.continuous)))⟩
      fun x ↦ hH _ ((cubeSuccHomeomorph_mem_iff _).2 x.2)
    have ha (p : I × CubeDisk k) (hp : p ∈ cubeSuccBoundary k) : a' (d.symm p) = A p := by
      have hp' : d.symm p ∈ CubeDisk.boundary (k + 1) := by
        rw [← cubeSuccHomeomorph_mem_iff]
        exact (d.apply_symm_apply p).symm ▸ hp
      exact (ha' ⟨d.symm p, hp'⟩).trans (congrArg A (d.apply_symm_apply p))
    refine Quotient.sound ⟨{
      toFun := fun z ↦ a' (d.symm (z.1, e.symm z.2))
      continuous_toFun := a'.continuous.comp (d.symm.continuous.comp
        (continuous_fst.prodMk (e.symm.continuous.comp continuous_snd)))
      map_zero_left := fun x ↦ ?_
      map_one_left := fun x ↦ ?_
      prop' := fun t x hx ↦ ?_ }⟩
    · change a' (d.symm (0, e.symm x)) = f.1 x
      rw [ha _ (.inl rfl), hA0, e.apply_symm_apply]
    · change a' (d.symm (1, e.symm x)) = g.1 x
      rw [ha _ (.inr (.inl rfl)), hA1, e.apply_symm_apply]
    · have hx' : e.symm x ∈ CubeDisk.boundary k :=
        (cubeDiskHomeomorph_mem_boundary_iff _).1 ((e.apply_symm_apply x).symm ▸ hx)
      change a' (d.symm (t, e.symm x)) = f.1 x
      rw [ha _ (.inr (.inr hx')), hAs _ _ hx']
      exact (f.2 x hx).symm
  surjective k hk x₀ := by
    intro v
    induction v using Quotient.inductionOn with | _ g
    let e := cubeDiskHomeomorph k
    have he {y : CubeDisk k} (hy : y ∈ CubeDisk.boundary k) : e y ∈ Cube.boundary (Fin k) :=
      (cubeDiskHomeomorph_mem_boundary_iff y).2 hy
    have he' {x : Fin k → I} (hx : x ∈ Cube.boundary (Fin k)) :
        e.symm x ∈ CubeDisk.boundary k :=
      (cubeDiskHomeomorph_mem_boundary_iff _).1 ((e.apply_symm_apply x).symm ▸ hx)
    obtain ⟨a', ha', L, hL0, hL1, hLs⟩ := hq k hk (ContinuousMap.const _ x₀)
      ⟨fun x ↦ g.1 (e x), g.1.continuous.comp e.continuous⟩ fun x ↦ g.2 _ (he x.2)
    let δ : GenLoop (Fin k) B x₀ := ⟨⟨fun x ↦ a' (e.symm x),
      a'.continuous.comp e.symm.continuous⟩, fun x hx ↦ ha' ⟨e.symm x, he' hx⟩⟩
    refine ⟨Quotient.mk _ δ, Quotient.sound (ContinuousMap.HomotopicRel.symm ⟨{
        toFun := fun z ↦ L (z.1, e.symm z.2)
        continuous_toFun := L.continuous.comp
          (continuous_fst.prodMk (e.symm.continuous.comp continuous_snd))
        map_zero_left := fun x ↦ (hL0 _).trans (congrArg g.1 (e.apply_symm_apply x))
        map_one_left := fun x ↦ (hL1 _).trans (GenLoop.map_apply h rfl δ x).symm
        prop' := fun t x hx ↦ (hLs t ⟨e.symm x, he' hx⟩).trans
          (congrArg g.1 (e.apply_symm_apply x)) }⟩)⟩

/-- **Connectedness and relative homotopy sets** (T. tom Dieck, *Transformation Groups*, p. 105). A
`0`-connected map `h : B → Y` is `n`-connected if and only if `π_q(h, b)` is trivial for
`1 ≤ q ≤ n` and all `b ∈ B`. -/
theorem isNConnected_iff_subsingleton_squareHomotopySet (h0 : h.IsNConnected 0) {n : ℕ} :
    h.IsNConnected n ↔
      ∀ (q : ℕ) [NeZero q], q ≤ n → ∀ b, Subsingleton (SquareHomotopySet h b q) := by
  refine ⟨fun hn q _ hq b ↦ (hn.hasDiskLifting hq).subsingleton_squareHomotopySet b, fun H ↦
    isNConnected_of_forall_hasDiskLifting fun q hq ↦ ?_⟩
  rcases Nat.eq_zero_or_pos q with rfl | hpos
  · exact h0.hasDiskLifting le_rfl
  · have : NeZero q := ⟨hpos.ne'⟩
    exact hasDiskLifting_of_subsingleton_squareHomotopySet (H q hq)

end TopComb
