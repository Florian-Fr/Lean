module

public import TopComb.GCW.Compression
public import TauCeti.Topology.Homotopy.Extension.Ball
public import TauCeti.AlgebraicTopology.Homotopy.Relative.Disk
public import TauCeti.AlgebraicTopology.Homotopy.Whitehead

/-!
# Lifting maps of disks through `n`-connected maps

The non-equivariant step of T. tom Dieck, *Transformation Groups*, II(2.5) (Exercise II.2.11.1):
lifting maps of disks through a map `f : Y → Z`, up to homotopy relative to the boundary.

* `TopComb.HasDiskLifting f q`: every square `(S^{q-1} → Y, Dᵠ → Z)` commuting through `f` has a
  lift `Dᵠ → Y` extending the map on `S^{q-1}`, whose composite with `f` is homotopic relative to
  `S^{q-1}` to the given map `Dᵠ → Z`. This is the vanishing of `π_q(f)` in the form of the
  diagrams (2.2) of the book.
* `ContinuousMap.IsNConnected.hasDiskLifting`: an `n`-connected map (TauCeti's
  `ContinuousMap.IsNConnected`, the characterization by homotopy groups on p. 104) has the disk
  lifting property in dimensions `q ≤ n`, by the compression lemma in its mapping cylinder.
* `TopComb.IsNConnectedPair.hasDiskLifting`: for an `n`-connected pair `(T, S)`, the inclusion
  `S → T` has the disk lifting property in dimensions `q ≤ n`.
* `TopComb.HasDiskLifting.exists_lift`: the relative lifting problem of II(2.5) for one cell:
  given a homotopy `Dᵠ × 0 ∪ S^{q-1} × I → Z` and a lift `S^{q-1} × 1 → Y` of its end, extend the
  homotopy over `Dᵠ × I` and the lift over `Dᵠ × 1`. The homotopy is extended over `Dᵠ × I` (the
  boundary sphere has the homotopy extension property), the end is lifted up to homotopy, and
  the homotopy is corrected by the homotopy extension property of the boundary of the cube
  `Dᵠ × I = D^{q+1}` (`TopComb.cubeSuccHomeomorph`).
-/

@[expose] public section

noncomputable section

open Set Topology Metric unitInterval

namespace TopComb

universe u v w

/-! ### The cube `D^{q+1} = I × Dᵠ` -/

theorem CubeDisk.isClosed_boundary (q : ℕ) : IsClosed (CubeDisk.boundary q) :=
  isClosed_eq (continuous_norm.comp continuous_subtype_val) continuous_const

/-- The sup norm of `y : Fin (q + 1) → ℝ` is the maximum of `|y 0|` and the norm of its tail. -/
theorem norm_eq_max_norm_zero_norm_tail {q : ℕ} (y : Fin (q + 1) → ℝ) :
    ‖y‖ = max ‖y 0‖ ‖Fin.tail y‖ := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (le_max_of_le_left (norm_nonneg _))).2
    fun i ↦ ?_) (max_le (norm_le_pi_norm y 0) ?_)
  · refine Fin.cases ?_ (fun k ↦ ?_) i
    · exact le_max_left _ _
    · exact le_max_of_le_right (norm_le_pi_norm (Fin.tail y) k)
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun k ↦ norm_le_pi_norm y k.succ

/-- The boundary of the cube `I × Dᵠ`: `{0, 1} × Dᵠ ∪ I × S^{q-1}`. -/
def cubeSuccBoundary (q : ℕ) : Set (I × CubeDisk q) :=
  {p | p.1 = 0 ∨ p.1 = 1 ∨ p.2 ∈ CubeDisk.boundary q}

theorem isClosed_cubeSuccBoundary (q : ℕ) : IsClosed (cubeSuccBoundary q) :=
  ((isClosed_singleton.preimage continuous_fst).union
    ((isClosed_singleton.preimage continuous_fst).union
      ((CubeDisk.isClosed_boundary q).preimage continuous_snd)))

/-- The cube `D^{q+1}` is `I × Dᵠ`: `y ↦ ((y₀ + 1) / 2, (y₁, …, y_q))`. -/
def cubeSuccHomeomorph (q : ℕ) : CubeDisk (q + 1) ≃ₜ I × CubeDisk q where
  toFun y := (⟨((y : Fin (q + 1) → ℝ) 0 + 1) / 2, by
      have := (norm_le_pi_norm (y : Fin (q + 1) → ℝ) 0).trans (CubeDisk.norm_le_one y)
      rw [Real.norm_eq_abs, abs_le] at this
      constructor <;> linarith [this.1, this.2]⟩,
    ⟨Fin.tail (y : Fin (q + 1) → ℝ), mem_closedBall_zero_iff.2
      ((norm_eq_max_norm_zero_norm_tail (y : Fin (q + 1) → ℝ) ▸ le_max_right _ _).trans
        (CubeDisk.norm_le_one y))⟩)
  invFun p := ⟨Fin.cons (2 * (p.1 : ℝ) - 1) (p.2 : Fin q → ℝ), mem_closedBall_zero_iff.2 (by
    rw [norm_eq_max_norm_zero_norm_tail, Fin.cons_zero, Fin.tail_cons, Real.norm_eq_abs]
    refine max_le (abs_le.2 ⟨by linarith [p.1.2.1], by linarith [p.1.2.2]⟩)
      (CubeDisk.norm_le_one p.2))⟩
  left_inv y := by
    refine Subtype.ext ?_
    change Fin.cons (2 * ((((y : Fin (q + 1) → ℝ) 0 + 1) / 2)) - 1)
      (Fin.tail (y : Fin (q + 1) → ℝ)) = (y : Fin (q + 1) → ℝ)
    conv_rhs => rw [← Fin.cons_self_tail (y : Fin (q + 1) → ℝ)]
    congr 1
    ring
  right_inv p := by
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · change ((Fin.cons (2 * (p.1 : ℝ) - 1) (p.2 : Fin q → ℝ) : Fin (q + 1) → ℝ) 0 + 1) / 2 = p.1
      rw [Fin.cons_zero]
      ring
    · change Fin.tail (Fin.cons (2 * (p.1 : ℝ) - 1) (p.2 : Fin q → ℝ) : Fin (q + 1) → ℝ) =
        (p.2 : Fin q → ℝ)
      exact Fin.tail_cons _ _
  continuous_toFun := by
    refine Continuous.prodMk (Continuous.subtype_mk ?_ _) (Continuous.subtype_mk ?_ _)
    · exact ((continuous_apply 0).comp continuous_subtype_val).add continuous_const |>.div_const _
    · exact (continuous_pi fun k : Fin q ↦ (continuous_apply k.succ)).comp
        continuous_subtype_val
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_pi fun i ↦ Fin.cases ?_ (fun k ↦ ?_) i
    · simp only [Fin.cons_zero]
      exact (continuous_const.mul (continuous_subtype_val.comp continuous_fst)).sub
        continuous_const
    · simp only [Fin.cons_succ]
      exact (continuous_apply k).comp (continuous_subtype_val.comp continuous_snd)

theorem cubeSuccHomeomorph_mem_iff {q : ℕ} (y : CubeDisk (q + 1)) :
    cubeSuccHomeomorph q y ∈ cubeSuccBoundary q ↔ y ∈ CubeDisk.boundary (q + 1) := by
  have h0 := (norm_le_pi_norm (y : Fin (q + 1) → ℝ) 0).trans (CubeDisk.norm_le_one y)
  have ht : ‖Fin.tail (y : Fin (q + 1) → ℝ)‖ ≤ 1 :=
    (norm_eq_max_norm_zero_norm_tail (y : Fin (q + 1) → ℝ) ▸ le_max_right _ _).trans
      (CubeDisk.norm_le_one y)
  have e1 : ((cubeSuccHomeomorph q y).1 : ℝ) = ((y : Fin (q + 1) → ℝ) 0 + 1) / 2 := rfl
  have e2 : ((cubeSuccHomeomorph q y).2 : Fin q → ℝ) = Fin.tail (y : Fin (q + 1) → ℝ) := rfl
  change ((cubeSuccHomeomorph q y).1 = 0 ∨ (cubeSuccHomeomorph q y).1 = 1 ∨
    ‖((cubeSuccHomeomorph q y).2 : Fin q → ℝ)‖ = 1) ↔ ‖(y : Fin (q + 1) → ℝ)‖ = 1
  rw [Subtype.ext_iff, Subtype.ext_iff, e1, e2, norm_eq_max_norm_zero_norm_tail,
    Real.norm_eq_abs]
  simp only [Set.Icc.coe_zero, Set.Icc.coe_one]
  rw [Real.norm_eq_abs, abs_le] at h0
  constructor
  · rintro (h | h | h)
    · rw [show (y : Fin (q + 1) → ℝ) 0 = -1 by linarith, abs_neg, abs_one, max_eq_left ht]
    · rw [show (y : Fin (q + 1) → ℝ) 0 = 1 by linarith, abs_one, max_eq_left ht]
    · rw [h, max_eq_right (abs_le.2 h0)]
  · intro h
    rcases max_choice |(y : Fin (q + 1) → ℝ) 0| ‖Fin.tail (y : Fin (q + 1) → ℝ)‖ with h' | h'
    · rw [h'] at h
      rcases (abs_eq zero_le_one).1 h with h'' | h''
      · exact .inr (.inl (by rw [h'']; norm_num))
      · exact .inl (by rw [h'']; norm_num)
    · rw [h'] at h
      exact .inr (.inr h)

/-- The boundary of the cube `I × Dᵠ` has the homotopy extension property. -/
theorem hasHomotopyExtensionProperty_cubeSuccBoundary (q : ℕ) :
    TauCeti.HasHomotopyExtensionProperty (cubeSuccBoundary q) := by
  have h := (TauCeti.hasHomotopyExtensionProperty_sphere_closedBall
    (E := Fin (q + 1) → ℝ)).image (cubeSuccHomeomorph q)
  convert h using 1
  rw [Homeomorph.image_eq_preimage_symm]
  ext p
  simp only [mem_preimage, mem_sphere_zero_iff_norm]
  have := cubeSuccHomeomorph_mem_iff ((cubeSuccHomeomorph q).symm p)
  rwa [Homeomorph.apply_symm_apply] at this

/-- The boundary sphere of `Dᵠ` has the homotopy extension property. -/
theorem hasHomotopyExtensionProperty_cubeDisk_boundary (q : ℕ) :
    TauCeti.HasHomotopyExtensionProperty (CubeDisk.boundary q) := by
  convert TauCeti.hasHomotopyExtensionProperty_sphere_closedBall (E := Fin q → ℝ) using 1
  ext x
  simp [CubeDisk.boundary]

/-! ### The disk lifting property -/

/-- **The disk lifting property** of `f : Y → Z` in dimension `q`: for every map
`a : S^{q-1} → Y` and every `b : Dᵠ → Z` with `b = f ∘ a` on `S^{q-1}`, there is a map
`a' : Dᵠ → Y` extending `a` and a homotopy from `b` to `f ∘ a'` relative to `S^{q-1}`. This is
the vanishing of the relative homotopy set `π_q(f)`, whose elements are the diagrams (2.2) of
tom Dieck. -/
def HasDiskLifting {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] (f : C(Y, Z))
    (q : ℕ) : Prop :=
  ∀ (a : C(CubeDisk.boundary q, Y)) (b : C(CubeDisk q, Z)),
    (∀ x : CubeDisk.boundary q, b x = f (a x)) →
    ∃ a' : C(CubeDisk q, Y), (∀ x : CubeDisk.boundary q, a' x = a x) ∧
      ∃ L : C(I × CubeDisk q, Z), (∀ x, L (0, x) = b x) ∧ (∀ x, L (1, x) = f (a' x)) ∧
        ∀ t (x : CubeDisk.boundary q), L (t, x) = b x

section DiskLifting

variable {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]

/-- **The relative lifting problem for one disk** (the step of tom Dieck II(2.5) for one cell).
Given a homotopy on `Dᵠ × 0 ∪ S^{q-1} × I` with values in `Z` (`h₀` on `Dᵠ × 0`, `hs` on
`S^{q-1} × I`) and a lift `k` of its end on `S^{q-1} × 1` through `f`, the homotopy extends over
`Dᵠ × I` and the lift over `Dᵠ × 1`, compatibly. -/
theorem HasDiskLifting.exists_lift {f : C(Y, Z)} {q : ℕ} (hf : HasDiskLifting f q)
    (h₀ : C(CubeDisk q, Z)) (hs : C(I × CubeDisk.boundary q, Z)) (hs₀ : ∀ x, hs (0, x) = h₀ x)
    (k : C(CubeDisk.boundary q, Y)) (hk : ∀ x, f (k x) = hs (1, x)) :
    ∃ H : C(I × CubeDisk q, Z), ∃ K : C(CubeDisk q, Y), (∀ x, H (0, x) = h₀ x) ∧
      (∀ t (x : CubeDisk.boundary q), H (t, x) = hs (t, x)) ∧
      (∀ x : CubeDisk.boundary q, K x = k x) ∧ ∀ x, f (K x) = H (1, x) := by
  classical
  -- Extend the homotopy over `Dᵠ × I`.
  obtain ⟨H', hH'0, hH's⟩ := (hasHomotopyExtensionProperty_cubeDisk_boundary q
    ).exists_extension_of_isClosed (CubeDisk.isClosed_boundary q) h₀ hs hs₀
  -- Lift its end up to homotopy relative to the boundary.
  obtain ⟨a', ha', L, hL0, hL1, hLs⟩ := hf k ⟨fun x ↦ H' (1, x), by fun_prop⟩
    fun x ↦ by simp [hH's, hk]
  -- Correct the homotopy on `Dᵠ × 1` by `L`, relative to the rest of the boundary of `Dᵠ × I`.
  let Gfun : I × (I × CubeDisk q) → Z := fun r ↦ if r.2.1 = 1 then L (r.1, r.2.2) else H' r.2
  have hGcont : ContinuousOn Gfun (univ ×ˢ cubeSuccBoundary q) := by
    have hcov : (univ : Set I) ×ˢ cubeSuccBoundary q =
        {r : I × (I × CubeDisk q) | r.2.1 = 1} ∪
          {r | r.2.1 = 0 ∨ r.2.2 ∈ CubeDisk.boundary q} := by
      ext r
      simp only [mem_prod, mem_univ, true_and, cubeSuccBoundary, mem_ofPred_eq, mem_union]
      tauto
    rw [hcov]
    refine ContinuousOn.union_of_isClosed ?_ ?_
      (isClosed_eq (by fun_prop) continuous_const)
      ((isClosed_eq (by fun_prop) continuous_const).union
        ((CubeDisk.isClosed_boundary q).preimage (by fun_prop)))
    · refine (L.continuous.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
        ).continuousOn.congr fun r hr ↦ ?_
      simp only [Gfun, mem_ofPred_eq] at hr ⊢
      simp [hr]
    · refine (H'.continuous.comp continuous_snd).continuousOn.congr fun r hr ↦ ?_
      simp only [Gfun]
      split_ifs with h1
      · rcases hr with h0 | hb
        · rw [h1] at h0
          exact absurd h0 one_ne_zero
        · obtain ⟨s, t, x⟩ := r
          simp only at h1 hb ⊢
          subst h1
          rw [hLs s ⟨x, hb⟩]
          rfl
      · rfl
  let Gs : C(I × cubeSuccBoundary q, Z) := ⟨fun r ↦ Gfun (r.1, r.2), hGcont.comp_continuous
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
    fun r ↦ ⟨mem_univ _, r.2.2⟩⟩
  have hGs0 : ∀ p : cubeSuccBoundary q, Gs (0, p) = H' p := by
    rintro ⟨⟨t, x⟩, hp⟩
    change Gfun (0, (t, x)) = H' (t, x)
    simp only [Gfun]
    split_ifs with h1
    · subst h1
      rw [hL0]
      rfl
    · rfl
  obtain ⟨Ĝ, -, hĜs⟩ := (hasHomotopyExtensionProperty_cubeSuccBoundary q
    ).exists_extension_of_isClosed (isClosed_cubeSuccBoundary q) H' Gs hGs0
  have hĜ : ∀ (p : I × CubeDisk q), p ∈ cubeSuccBoundary q → Ĝ (1, p) = Gfun (1, p) :=
    fun p hp ↦ hĜs 1 ⟨p, hp⟩
  refine ⟨⟨fun p ↦ Ĝ (1, p), by fun_prop⟩, a', fun x ↦ ?_, fun t x ↦ ?_, ha', fun x ↦ ?_⟩
  · change Ĝ (1, (0, x)) = h₀ x
    rw [hĜ _ (.inl rfl)]
    simp [Gfun, hH'0]
  · change Ĝ (1, (t, (x : CubeDisk q))) = hs (t, x)
    rw [hĜ _ (.inr (.inr x.2))]
    simp only [Gfun]
    split_ifs with h1
    · subst h1
      rw [hL1, ha', hk]
    · exact hH's t x
  · change f (a' x) = Ĝ (1, (1, x))
    rw [hĜ _ (.inr (.inl rfl))]
    simp [Gfun, hL1]

/-- For an `n`-connected pair `(T, S)`, the inclusion `S → T` has the disk lifting property in
dimensions `q ≤ n`. -/
theorem IsNConnectedPair.hasDiskLifting {X : Type*} [TopologicalSpace X] {T S : Set X}
    (hST : S ⊆ T) {n : ℕ} (h : IsNConnectedPair T S n) {q : ℕ} (hq : q ≤ n) :
    HasDiskLifting (⟨Set.inclusion hST, continuous_inclusion hST⟩ : C(S, T)) q := by
  intro a b hab
  obtain ⟨f', F, hFT, hFrel, hf'S⟩ := h q hq ((ContinuousMap.subtypeVal T).comp b)
    (fun x ↦ (b x).2) (fun x hx ↦ by
      have := congrArg Subtype.val (hab ⟨x, hx⟩)
      change (b x : X) ∈ S
      rw [this]
      exact (a ⟨x, hx⟩).2)
  refine ⟨⟨fun x ↦ ⟨f' x, hf'S x⟩, by fun_prop⟩, fun x ↦ Subtype.ext ?_,
    ⟨fun p ↦ ⟨F p, hFT p.1 p.2⟩, by fun_prop⟩, fun x ↦ Subtype.ext ?_, fun x ↦ Subtype.ext ?_,
    fun t x ↦ Subtype.ext ?_⟩
  · change f' x = (a x : X)
    rw [← F.apply_one, hFrel 1 x x.2]
    exact congrArg Subtype.val (hab x)
  · exact F.apply_zero x
  · exact F.apply_one x
  · exact hFrel t x x.2

/-- The radial squash `x ↦ x / max(|x|, 1/2)` of the cube: `2x` on the inner half, and the
radial projection to the boundary outside it. -/
def CubeDisk.squash (q : ℕ) : C(CubeDisk q, CubeDisk q) :=
  ⟨fun x ↦ ⟨(max ‖(x : Fin q → ℝ)‖ (1 / 2))⁻¹ • (x : Fin q → ℝ), mem_closedBall_zero_iff.2 (by
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos (by positivity), inv_mul_le_iff₀
      (by positivity), mul_one]
    exact le_max_left _ _)⟩, by
    refine Continuous.subtype_mk ?_ _
    refine Continuous.smul (f := fun x : CubeDisk q ↦ (max ‖(x : Fin q → ℝ)‖ (1 / 2))⁻¹) ?_
      continuous_subtype_val
    exact ((continuous_norm.comp continuous_subtype_val).max continuous_const).inv₀
      fun x ↦ by positivity⟩

theorem CubeDisk.norm_squash {q : ℕ} {x : CubeDisk q} (hx : 1 / 2 ≤ ‖(x : Fin q → ℝ)‖) :
    ‖((CubeDisk.squash q x : CubeDisk q) : Fin q → ℝ)‖ = 1 := by
  change ‖(max ‖(x : Fin q → ℝ)‖ (1 / 2))⁻¹ • (x : Fin q → ℝ)‖ = 1
  rw [max_eq_left hx, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (by positivity)]

theorem CubeDisk.squash_of_mem_boundary {q : ℕ} {x : CubeDisk q}
    (hx : x ∈ CubeDisk.boundary q) : CubeDisk.squash q x = x := by
  refine Subtype.ext ?_
  change (max ‖(x : Fin q → ℝ)‖ (1 / 2))⁻¹ • (x : Fin q → ℝ) = x
  rw [show ‖(x : Fin q → ℝ)‖ = 1 from hx, max_eq_left (by norm_num), inv_one, one_smul]

open TauCeti TauCeti.MappingCylinder in
/-- **An `n`-connected map has the disk lifting property in dimensions `q ≤ n`** (the
non-equivariant form of tom Dieck II(2.5), Exercise II.2.11.1): the map of the disk into the
mapping cylinder `M_f` given by the square is compressed into the bottom face `Y` relative to the
boundary, since `π_q(M_f, Y) = 0`. -/
theorem _root_.ContinuousMap.IsNConnected.hasDiskLifting {f : C(Y, Z)} {n : ℕ}
    (hf : f.IsNConnected n) {q : ℕ} (hq : q ≤ n) : HasDiskLifting f q := by
  classical
  intro a b hab
  rcases q with _ | k
  · have hb0 : ∀ x : CubeDisk.boundary 0, False := fun x ↦ by
      have := x.2
      simp [CubeDisk.boundary, CubeDisk.norm_eq_zero] at this
    obtain ⟨y, ⟨γ⟩⟩ := hf.exists_joined (b (CubeDisk.center 0))
    refine ⟨ContinuousMap.const _ y, fun x ↦ (hb0 x).elim, ⟨fun p ↦ γ.symm p.1, by fun_prop⟩,
      fun x ↦ ?_, fun x ↦ ?_, fun t x ↦ (hb0 x).elim⟩
    · change γ.symm 0 = b x
      rw [Path.symm_apply, Function.comp_apply, unitInterval.symm_zero, γ.target]
      exact congrArg b (Subsingleton.elim _ _)
    · simp
  -- The map `Ψ : D^{k+1} → M_f`: `b (2x)` in the base inside, the cylinder lines from `f (a x)` to
  -- `a x` outside.
  let ρ := CubeDisk.squash (k + 1)
  let τ : CubeDisk (k + 1) → I := fun x ↦ projIcc 0 1 zero_le_one (2 - 2 * ‖(x : Fin (k + 1) → ℝ)‖)
  have hτ : Continuous τ := continuous_projIcc.comp (continuous_const.sub (continuous_const.mul
    (continuous_norm.comp continuous_subtype_val)))
  have hτ1 : ∀ x : CubeDisk (k + 1), ‖(x : Fin (k + 1) → ℝ)‖ ≤ 1 / 2 → τ x = 1 := fun x hx ↦
    projIcc_of_right_le _ (by linarith)
  have hτ0 : ∀ x : CubeDisk (k + 1), x ∈ CubeDisk.boundary (k + 1) → τ x = 0 := fun x hx ↦
    projIcc_of_le_left _ (by rw [show ‖(x : Fin (k + 1) → ℝ)‖ = 1 from hx]; norm_num)
  let Ψfun : CubeDisk (k + 1) → MappingCylinder f := fun x ↦
    if hx : 1 / 2 ≤ ‖(x : Fin (k + 1) → ℝ)‖ then mkCyl f (τ x, a ⟨ρ x, CubeDisk.norm_squash hx⟩)
    else mkBase f (b (ρ x))
  have hΨin : ∀ x : CubeDisk (k + 1), ‖(x : Fin (k + 1) → ℝ)‖ ≤ 1 / 2 →
      Ψfun x = mkBase f (b (ρ x)) := by
    intro x hx
    simp only [Ψfun]
    split_ifs with h
    · rw [hτ1 x hx, mkCyl_one, ← hab]
    · rfl
  have hΨcont : Continuous Ψfun := by
    have hcov : {x : CubeDisk (k + 1) | 1 / 2 ≤ ‖(x : Fin (k + 1) → ℝ)‖} ∪
        {x | ‖(x : Fin (k + 1) → ℝ)‖ ≤ 1 / 2} = univ := by
      ext x
      simp only [mem_union, mem_ofPred_eq, mem_univ, iff_true]
      exact le_total _ _
    rw [← continuousOn_univ, ← hcov]
    refine ContinuousOn.union_of_isClosed ?_ ?_
      (isClosed_le continuous_const (continuous_norm.comp continuous_subtype_val))
      (isClosed_le (continuous_norm.comp continuous_subtype_val) continuous_const)
    · rw [continuousOn_iff_continuous_domRestrict]
      refine ((mkCyl f).continuous.comp ((hτ.comp continuous_subtype_val).prodMk
        (a.continuous.comp ((ρ.continuous.comp continuous_subtype_val).subtype_mk
          fun x ↦ CubeDisk.norm_squash (x := x.1) x.2)))).congr fun x ↦ ?_
      change _ = Ψfun x
      simp only [Ψfun]
      rw [dite_eq_left (show (1 : ℝ) / 2 ≤ ‖((x : CubeDisk (k + 1)) : Fin (k + 1) → ℝ)‖
        from x.2)]
      rfl
    · exact ((mkBase f).continuous.comp (b.continuous.comp ρ.continuous)).continuousOn.congr
        fun x hx ↦ hΨin x hx
  let Ψ : C(closedBall (0 : Fin (k + 1) → ℝ) 1, TopCat.of (MappingCylinder f)) := ⟨Ψfun, hΨcont⟩
  have hΨs : ∀ (x : CubeDisk (k + 1)) (hx : x ∈ CubeDisk.boundary (k + 1)),
      Ψ x = incl f (a ⟨x, hx⟩) := by
    intro x hx
    have h12 : 1 / 2 ≤ ‖(x : Fin (k + 1) → ℝ)‖ := by
      rw [show ‖(x : Fin (k + 1) → ℝ)‖ = 1 from hx]
      norm_num
    change Ψfun x = _
    simp only [Ψfun, dite_eq_left h12, hτ0 x hx, incl_apply]
    exact congrArg (fun z ↦ mkCyl f (0, a z)) (Subtype.ext (CubeDisk.squash_of_mem_boundary hx))
  have hsph : ∀ x : CubeDisk (k + 1), (x : Fin (k + 1) → ℝ) ∈ sphere 0 1 →
      x ∈ CubeDisk.boundary (k + 1) := fun x hx ↦ mem_sphere_zero_iff_norm.1 hx
  -- Compress `Ψ` into the bottom face relative to the boundary.
  obtain ⟨Ψ', ⟨HΨ⟩, hrange⟩ := exists_homotopicRel_range_subset_of_subsingleton
    (Y := TopCat.of (MappingCylinder f)) (B := range (incl f))
    (fun y ↦ hf.subsingleton_relHomotopyGroup_mappingCylinder (Fin k) (by simp; omega) y)
    Ψ fun x hx ↦ ⟨a ⟨x, hsph x hx⟩, (hΨs x (hsph x hx)).symm⟩
  let ψ := inclHomeomorph f
  let a' : C(CubeDisk (k + 1), Y) := ⟨fun x ↦ ψ.symm ⟨Ψ' x, hrange ⟨x, rfl⟩⟩,
    ψ.symm.continuous.comp (Ψ'.continuous.subtype_mk _)⟩
  have hΨ' : ∀ x, Ψ' x = incl f (a' x) := by
    intro x
    rw [← inclHomeomorph_apply_coe]
    change Ψ' x = ((ψ (ψ.symm ⟨Ψ' x, hrange ⟨x, rfl⟩⟩) : range (incl f)) : MappingCylinder f)
    rw [Homeomorph.apply_symm_apply]
  have hprojΨ : ∀ x, proj f (Ψ x) = b (ρ x) := by
    intro x
    change proj f (Ψfun x) = b (ρ x)
    by_cases hx : 1 / 2 ≤ ‖(x : Fin (k + 1) → ℝ)‖
    · simp only [Ψfun, dite_eq_left hx, proj_mkCyl]
      exact (hab ⟨ρ x, CubeDisk.norm_squash hx⟩).symm
    · simp only [Ψfun, dite_eq_right hx, proj_mkBase]
  refine ⟨a', fun x ↦ ?_, ?_⟩
  · have h1 : Ψ' x = incl f (a x) := by
      rw [← HΨ.fst_eq_snd (show ((x : CubeDisk (k + 1)) : Fin (k + 1) → ℝ) ∈ sphere 0 1 from
        mem_sphere_zero_iff_norm.2 x.2), hΨs x x.2]
    change ψ.symm ⟨Ψ' x, hrange ⟨x, rfl⟩⟩ = a x
    rw [ψ.symm_apply_eq]
    exact Subtype.ext (h1.trans (inclHomeomorph_apply_coe (a x)).symm)
  let L₁ : b.Homotopy (b.comp ρ) :=
    { toFun := fun p ↦ b ⟨(1 - (p.1 : ℝ)) • (p.2 : Fin (k + 1) → ℝ) +
          (p.1 : ℝ) • ((ρ p.2 : CubeDisk (k + 1)) : Fin (k + 1) → ℝ),
        convex_closedBall (0 : Fin (k + 1) → ℝ) 1 p.2.2 (ρ p.2).2 (sub_nonneg.2 p.1.2.2) p.1.2.1
          (by ring)⟩
      continuous_toFun := b.continuous.comp (Continuous.subtype_mk (by fun_prop) _)
      map_zero_left := fun x ↦ by simp
      map_one_left := fun x ↦ by simp }
  let L₂ : (b.comp ρ).Homotopy (f.comp a') :=
    { toFun := fun p ↦ proj f (HΨ p)
      continuous_toFun := (proj f).continuous.comp HΨ.continuous
      map_zero_left := fun x ↦ by simp [hprojΨ]
      map_one_left := fun x ↦ by
        simp only [ContinuousMap.HomotopyWith.apply_one, ContinuousMap.comp_apply]
        rw [hΨ' x, incl_apply, proj_mkCyl] }
  refine ⟨(L₁.trans L₂).toContinuousMap, fun x ↦ (L₁.trans L₂).apply_zero x,
    fun x ↦ (L₁.trans L₂).apply_one x, fun t x ↦ ?_⟩
  refine ContinuousMap.Homotopy.trans_mem L₁ L₂
    (P := fun x y ↦ x ∈ CubeDisk.boundary (k + 1) → y = b x) (fun t x hx ↦ ?_)
    (fun t x hx ↦ ?_) t x x.2
  · change b _ = b x
    congr 1
    refine Subtype.ext ?_
    simp only
    rw [CubeDisk.squash_of_mem_boundary hx]
    module
  · change proj f (HΨ (t, x)) = b x
    rw [HΨ.eq_fst t (show (x : Fin (k + 1) → ℝ) ∈ sphere 0 1 from mem_sphere_zero_iff_norm.2 hx),
      hprojΨ, CubeDisk.squash_of_mem_boundary hx]

end DiskLifting

end TopComb
