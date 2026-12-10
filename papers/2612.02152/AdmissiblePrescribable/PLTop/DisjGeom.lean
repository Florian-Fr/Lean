module

public import AdmissiblePrescribable.PLTop.DisjThin
public import AdmissiblePrescribable.PLTop.SurgeryInputs

@[expose] public section

/-!
# The geometric set-up of a step (Thm 6.1)

Let `g` satisfy the invariants `StepInv D i g` with the ball `δ : I^q → ℝ^d` (`q = qᵢ`), and let
`σ' = σ_{i+1}` be the next face. `StepPre D i hi g δ wX wY AX AY` collects what the step needs
before the regular neighbourhood is chosen:
* the disk `D` (`disk`), an embedded PL 2-ball through `X` and `Y`: the cone from a generic apex
  over the closed curve `λ₊ ∪ λ₋`, `λ₊ = g(θ₊)` for a path `θ₊` from `x_{i+1}` to `y_{i+1}` in
  `relint σ'`, `λ₋ = δ(γ)` for a path `γ` from `w_X` to `w_Y` in `int I^q`;
* the tube `Tp` around `θ₊` in `relint σ'` (frame `edgeMap σ'`), on which `g` is injective, and the
  tube `Tm` around `γ` in `int I^q` (frame `id`); the disk pulls back to arcs in both;
* small balls `ball l` around the finitely many points of `|K|` mapped into the disk off the
  curve, each in an open face of dimension `d - 2`, with one-point fibres;
* a PL cut function `cut` whose sublevel set `{cut ≤ 0}` is a thin region over `Tp(I)` inside
  `upCone σ'`, missing the balls (the extension region of the step is
  `|K| ∩ {max (h ∘ g) cut ≤ 0}` for the regular neighbourhood `{h ≤ 0}`);
* the thinness properties of the neighbourhoods `U` of the disk, as eventual properties along
  `(𝓝ˢ disk).smallSets`; they are monotone in `U` and combine;
* the disk meets the plane `X + L` (`L = range J^X_{i+1} ⊓ range A_X`) only in `X`, near `X`.

`exists_stepPre` assembles it from the paths (`DisjPaths.lean`, `DisjLoop.lean`), the disk
(`DisjDisk.lean`), the tubes (`DisjTubes.lean`), the balls and the cut function
(`DisjBalls.lean`) and the thinness properties (`DisjThin.lean`).
-/

noncomputable section

open Set Filter Topology Module Finset

namespace AdmissiblePrescribable

namespace DisjData

variable {r d : ℕ} (D : DisjData r d)

/-- A nonzero multiple of a vector off a subspace is off it. -/
private theorem smul_notMem_of_ne {F : Type*} [AddCommGroup F] [Module ℝ F]
    {V : Submodule ℝ F} {x : F} (hx : x ∉ V) {s : ℝ} (hs : s ≠ 0) : s • x ∉ V := fun h =>
  hx (by simpa [smul_smul, inv_mul_cancel₀ hs] using V.smul_mem s⁻¹ h)

/-- Swapping the ends of a two-segment path keeps its directions independent. -/
private theorem indep_swap {F : Type*} [AddCommGroup F] [Module ℝ F] {a b c : F}
    (h : LinearIndependent ℝ ![c - a, b - c]) : LinearIndependent ℝ ![c - b, a - c] := by
  rw [LinearIndependent.pair_iff] at h ⊢
  intro s t hst
  have := h (-t) (-s) (by rw [← hst]; module)
  constructor <;> linarith [this.1, this.2]

/-- The ends of a two-segment path with independent directions differ. -/
private theorem ne_of_indep {F : Type*} [AddCommGroup F] [Module ℝ F] {a b c : F}
    (h : LinearIndependent ℝ ![c - a, b - c]) : a ≠ b := by
  rintro rfl
  have := LinearIndependent.pair_iff.1 h 1 1 (by module)
  norm_num at this

/-- A linear endomorphism with positive determinant is injective. -/
private theorem injective_of_det_pos' {n : ℕ} {R : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)}
    (hR : 0 < LinearMap.det R) : Function.Injective R :=
  ((Module.End.isUnit_iff R).1 ((LinearMap.isUnit_iff_isUnit_det R).2
    (isUnit_iff_ne_zero.2 hR.ne'))).1

/-- **The axis direction of a tube**, as a nonzero multiple of the first direction of the
path. -/
private theorem exists_dir_ne_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    {T : (Fin n → ℝ) → E} {a b c : E} (hind : LinearIndependent ℝ ![c - a, b - c])
    {uA uB : Fin n → ℝ} {L : (Fin n → ℝ) →ₗ[ℝ] E} (hL : Function.Injective L)
    (hT : ∀ᶠ u in 𝓝 uA, T u = a + L (u - uA)) (hTA : T uA = a) (hTB : T uB = b)
    (hseg : T '' segment ℝ uA uB ⊆ segment ℝ a c ∪ segment ℝ c b) :
    ∃ s : ℝ, s ≠ 0 ∧ L (uB - uA) = s • (c - a) := by
  obtain ⟨s, -, hs⟩ := exists_dir_eq_smul_of_tube hind hT hseg
  refine ⟨s, fun h0 => ne_of_indep hind ?_, hs⟩
  rw [h0, zero_smul, ← map_zero L] at hs
  rw [← hTA, ← hTB, sub_eq_zero.1 (hL hs)]

/-- `exists_dir_ne_zero` at the far end of the tube. -/
private theorem exists_dir_ne_zero' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    {T : (Fin n → ℝ) → E} {a b c : E} (hind : LinearIndependent ℝ ![c - a, b - c])
    {uA uB : Fin n → ℝ} {L : (Fin n → ℝ) →ₗ[ℝ] E} (hL : Function.Injective L)
    (hT : ∀ᶠ u in 𝓝 uB, T u = b + L (u - uB)) (hTA : T uA = a) (hTB : T uB = b)
    (hseg : T '' segment ℝ uA uB ⊆ segment ℝ a c ∪ segment ℝ c b) :
    ∃ s : ℝ, s ≠ 0 ∧ L (uB - uA) = s • (c - b) := by
  obtain ⟨s, hs0, hs⟩ := exists_dir_ne_zero (indep_swap hind) hL hT hTB hTA (by
    rw [segment_symm ℝ uB uA, union_comm, segment_symm ℝ c a, segment_symm ℝ b c]
    exact hseg)
  refine ⟨-s, neg_ne_zero.2 hs0, ?_⟩
  rw [← neg_sub uA uB, map_neg, hs, neg_smul]

/-- The data of a step before the regular neighbourhood is chosen (see the module docstring).
The step goes from level `i` to level `i + 1`; the new face is `σ ⟨i + 1, hi⟩`. -/
structure StepPre (i : ℕ) (hi : i + 1 < r) (g : (Fin (D.N + 1) → ℝ) → Fin d → ℝ)
    (δ : (Fin (D.qq i) → ℝ) → Fin d → ℝ) (wX wY : Fin (D.qq i) → ℝ)
    (AX AY : (Fin (D.qq i) → ℝ) →ᵃ[ℝ] Fin d → ℝ) where
  /-- The disk. -/
  disk : Set (Fin d → ℝ)
  disk_ball : IsPLBallIn 2 disk
  disk_cone : IsConeDisk disk
  X_mem : D.X ∈ disk
  Y_mem : D.Y ∈ disk
  /-- The tube in `relint σ_{i+1}`. -/
  Tp : (Fin (#(D.σ ⟨i + 1, hi⟩) - 1) → ℝ) → Fin (D.N + 1) → ℝ
  Tpinv : (Fin (D.N + 1) → ℝ) → Fin (#(D.σ ⟨i + 1, hi⟩) - 1) → ℝ
  uXp : Fin (#(D.σ ⟨i + 1, hi⟩) - 1) → ℝ
  uYp : Fin (#(D.σ ⟨i + 1, hi⟩) - 1) → ℝ
  RXp : (Fin (#(D.σ ⟨i + 1, hi⟩) - 1) → ℝ) →ₗ[ℝ] (Fin (#(D.σ ⟨i + 1, hi⟩) - 1) → ℝ)
  RYp : (Fin (#(D.σ ⟨i + 1, hi⟩) - 1) → ℝ) →ₗ[ℝ] (Fin (#(D.σ ⟨i + 1, hi⟩) - 1) → ℝ)
  Tp_pl : TauCeti.IsPiecewiseAffineOn Tp univ
  Tpinv_pl : TauCeti.IsPiecewiseAffineOn Tpinv univ
  Tp_sub_aff : ∀ u, Tp u - D.x ⟨i + 1, hi⟩ ∈ LinearMap.range (edgeMap (D.σ ⟨i + 1, hi⟩))
  Tpinv_Tp : ∀ u, Tpinv (Tp u) = u
  Tp_Tpinv : ∀ z, z - D.x ⟨i + 1, hi⟩ ∈ LinearMap.range (edgeMap (D.σ ⟨i + 1, hi⟩)) →
    Tp (Tpinv z) = z
  Tp_sub : Tp '' unitCube _ ⊆ openFace (D.σ ⟨i + 1, hi⟩)
  uXp_mem : uXp ∈ interior (unitCube _)
  uYp_mem : uYp ∈ interior (unitCube _)
  Tp_uXp : Tp uXp = D.x ⟨i + 1, hi⟩
  Tp_uYp : Tp uYp = D.y ⟨i + 1, hi⟩
  Tp_affX : ∀ᶠ u in 𝓝 uXp, Tp u = D.x ⟨i + 1, hi⟩ + edgeMap (D.σ ⟨i + 1, hi⟩) (RXp (u - uXp))
  Tp_affY : ∀ᶠ u in 𝓝 uYp, Tp u = D.y ⟨i + 1, hi⟩ + edgeMap (D.σ ⟨i + 1, hi⟩) (RYp (u - uYp))
  det_RXp : 0 < LinearMap.det RXp
  det_RYp : 0 < LinearMap.det RYp
  g_injOn : InjOn g (Tp '' unitCube _)
  arc_p : IsPLBallIn 1 ((fun u => g (Tp u)) ⁻¹' disk ∩ unitCube _)
  arc_p_sub : (fun u => g (Tp u)) ⁻¹' disk ∩ unitCube _ ⊆ interior (unitCube _)
  /-- The tube in `int I^q`. -/
  Tm : (Fin (D.qq i) → ℝ) → Fin (D.qq i) → ℝ
  Tminv : (Fin (D.qq i) → ℝ) → Fin (D.qq i) → ℝ
  uXm : Fin (D.qq i) → ℝ
  uYm : Fin (D.qq i) → ℝ
  RXm : (Fin (D.qq i) → ℝ) →ₗ[ℝ] (Fin (D.qq i) → ℝ)
  RYm : (Fin (D.qq i) → ℝ) →ₗ[ℝ] (Fin (D.qq i) → ℝ)
  Tm_pl : TauCeti.IsPiecewiseAffineOn Tm univ
  Tminv_pl : TauCeti.IsPiecewiseAffineOn Tminv univ
  Tminv_Tm : ∀ v, Tminv (Tm v) = v
  Tm_Tminv : ∀ w, Tm (Tminv w) = w
  Tm_sub : Tm '' unitCube (D.qq i) ⊆ interior (unitCube (D.qq i))
  uXm_mem : uXm ∈ interior (unitCube (D.qq i))
  uYm_mem : uYm ∈ interior (unitCube (D.qq i))
  Tm_uXm : Tm uXm = wX
  Tm_uYm : Tm uYm = wY
  Tm_affX : ∀ᶠ v in 𝓝 uXm, Tm v = wX + RXm (v - uXm)
  Tm_affY : ∀ᶠ v in 𝓝 uYm, Tm v = wY + RYm (v - uYm)
  det_RXm : 0 < LinearMap.det RXm
  det_RYm : 0 < LinearMap.det RYm
  arc_m : IsPLBallIn 1 ((fun v => δ (Tm v)) ⁻¹' disk ∩ unitCube (D.qq i))
  arc_m_sub : (fun v => δ (Tm v)) ⁻¹' disk ∩ unitCube (D.qq i) ⊆ interior (unitCube (D.qq i))
  /-- The Whitney circle: the images of the axis segments of the tubes span a cone inside the
  disk. -/
  circle_cone : ∃ c, coneOver c ((fun u => g (Tp u)) '' segment ℝ uXp uYp ∪
    (fun v => δ (Tm v)) '' segment ℝ uXm uYm) ⊆ disk
  /-- The cone over the Whitney circle lies in the disk, and the rays from the circle to the apex
  (without their start) miss the tube `δ(Tm(I))`. -/
  circle_meet : ∃ c, coneOver c ((fun u => g (Tp u)) '' segment ℝ uXp uYp ∪
      (fun v => δ (Tm v)) '' segment ℝ uXm uYm) ⊆ disk ∧
    ∀ x ∈ (fun u => g (Tp u)) '' segment ℝ uXp uYp ∪ (fun v => δ (Tm v)) '' segment ℝ uXm uYm,
      ∀ r ∈ Ioc (0 : ℝ) 1, x + r • (c - x) ∉ (fun v => δ (Tm v)) '' unitCube (D.qq i)
  /-- `circle_meet`, and moreover the apex lies on no affine piece of `δ ∘ Tm` (for C1♭ with
  `q = d - 2`). -/
  circle_apex : ∃ c, coneOver c ((fun u => g (Tp u)) '' segment ℝ uXp uYp ∪
      (fun v => δ (Tm v)) '' segment ℝ uXm uYm) ⊆ disk ∧
    (∀ x ∈ (fun u => g (Tp u)) '' segment ℝ uXp uYp ∪ (fun v => δ (Tm v)) '' segment ℝ uXm uYm,
      ∀ r ∈ Ioc (0 : ℝ) 1, x + r • (c - x) ∉ (fun v => δ (Tm v)) '' unitCube (D.qq i)) ∧
    ∀ (A : (Fin (D.qq i) → ℝ) →ᵃ[ℝ] Fin d → ℝ) (U : Set (Fin (D.qq i) → ℝ)), IsOpen U →
      U.Nonempty → U ⊆ unitCube (D.qq i) → EqOn (fun v => δ (Tm v)) A U → c ∉ Set.range A
  /-- `δ ∘ Tm` is two-piece along the axis `[uXm, uYm]`, across hyperplanes transverse to it
  (the two-piece hypothesis of C1♭). -/
  axis_two : ∀ v ∈ segment ℝ uXm uYm, TwoPieceAt (fun v => δ (Tm v)) v (uYm - uXm)
  /-- The axis directions of the tubes at `X` and `Y` lie off the other sheet. -/
  dir_pX : (D.JX ⟨i + 1, hi⟩).2 (RXp (uYp - uXp)) ∉ LinearMap.range AX.linear
  dir_pY : (D.JY ⟨i + 1, hi⟩).2 (RYp (uYp - uXp)) ∉ LinearMap.range AY.linear
  dir_mX : AX.linear (RXm (uYm - uXm)) ∉ LinearMap.range (D.JX ⟨i + 1, hi⟩).2
  dir_mY : AY.linear (RYm (uYm - uXm)) ∉ LinearMap.range (D.JY ⟨i + 1, hi⟩).2
  /-- For a middle step, the axis directions at `X`, `Y` lie off `V_X(i+1)`, `V_Y(i+1)`
  (a hypothesis of C1♭ on the planes of `Q`). -/
  dirV_mX : i + 2 < r →
    AX.linear (RXm (uYm - uXm)) ∉ ⨅ (l : Fin r) (_ : l ≠ ⟨i + 1, hi⟩), LinearMap.range (D.JX l).2
  dirV_mY : i + 2 < r →
    AY.linear (RYm (uYm - uXm)) ∉ ⨅ (l : Fin r) (_ : l ≠ ⟨i + 1, hi⟩), LinearMap.range (D.JY l).2
  /-- The balls around the points of `|K|` mapped into the disk off the curve. -/
  ι : Type
  ι_finite : Finite ι
  ρ : ι → Finset (Fin (D.N + 1))
  ball : ι → Set (Fin (D.N + 1) → ℝ)
  ρ_mem : ∀ l, ρ l ∈ D.K.faces ∧ #(ρ l) + 1 = d
  ball_sub : ∀ l, ball l ⊆ openFace (ρ l)
  ball_inj : ∀ l, ∀ p ∈ ball l, ∀ p' ∈ D.K.space, g p' = g p → p' = p
  ball_far : ∃ κ > 0, ∀ l, ∀ p ∈ ball l, ∀ v ∈ unitCube (D.qq i), κ ≤ dist (g p) (δ (Tm v))
  /-- The cut function. -/
  cut : (Fin (D.N + 1) → ℝ) → ℝ
  cut_pl : TauCeti.IsPiecewiseAffineOn cut univ
  cut_upCone : ∀ p ∈ D.K.space, cut p ≤ 0 → p ∈ upCone (D.σ ⟨i + 1, hi⟩)
  cut_face_le : ∀ p ∈ face (D.σ ⟨i + 1, hi⟩), cut p ≤ 0 ↔ p ∈ Tp '' unitCube _
  cut_face_lt : ∀ p ∈ face (D.σ ⟨i + 1, hi⟩), cut p < 0 ↔ p ∈ Tp '' interior (unitCube _)
  ball_cut : ∀ l, ∀ p ∈ ball l, 0 < cut p
  /-- Thinness: points mapped into `U` lie in a cone `upCone σⱼ`, `j ≤ i + 1`, in a ball, or are
  mapped near `X` or `Y`. -/
  thin_space : ∀ ρ₁ > 0, ∀ᶠ U in (𝓝ˢ disk).smallSets, ∀ p ∈ D.K.space, g p ∈ U →
    (∃ j : Fin r, (j : ℕ) ≤ i + 1 ∧ p ∈ upCone (D.σ j)) ∨ (∃ l, p ∈ ball l) ∨
      dist (g p) D.X < ρ₁ ∨ dist (g p) D.Y < ρ₁
  /-- Thinness: points of `σ_{i+1}` mapped into `U` lie in the tube or in a ball. -/
  thin_face : ∀ᶠ U in (𝓝ˢ disk).smallSets, ∀ p ∈ face (D.σ ⟨i + 1, hi⟩), g p ∈ U →
    p ∈ Tp '' interior (unitCube _) ∨ ∃ l, p ∈ ball l
  /-- Thinness: the only images of top-cell coincidences of `g` in `U` are `X` and `Y`. -/
  thin_coin : ∀ᶠ U in (𝓝ˢ disk).smallSets, ∀ ν, IsCell D.K D.dd ((r - 1) * d) ν →
    ∀ x ∈ interPts g ν, ∀ k, g (x k) ∈ U → g (x k) = D.X ∨ g (x k) = D.Y
  /-- Thinness: the two tubes meet over `U` only near `X` and `Y`. -/
  thin_meet : ∀ ρ₁ > 0, ∀ᶠ U in (𝓝ˢ disk).smallSets, ∀ u ∈ unitCube _,
    ∀ v ∈ unitCube (D.qq i), g (Tp u) = δ (Tm v) → g (Tp u) ∈ U →
      dist (g (Tp u)) D.X < ρ₁ ∨ dist (g (Tp u)) D.Y < ρ₁
  /-- Thinness, for the last step: over `U`, the intersection of the images of the open faces
  `σⱼ`, `j ≤ i`, lies in the tube `δ(Tm(I))`. -/
  thin_last : i + 2 = r → ∀ᶠ U in (𝓝ˢ disk).smallSets, ∀ z ∈ U,
    (∀ j : Fin r, (j : ℕ) ≤ i → ∃ p ∈ openFace (D.σ j), g p = z) →
      ∃ v ∈ unitCube (D.qq i), δ (Tm v) = z
  /-- Near `X`, the disk meets `X + (range J^X_{i+1} ⊓ range A_X)` only in `X`. -/
  plane_X : ∃ ρ > 0, ∀ z ∈ disk,
    z ∈ AffineSubspace.mk' D.X
      (LinearMap.range (D.JX ⟨i + 1, hi⟩).2 ⊓ LinearMap.range AX.linear) →
    dist z D.X < ρ → z = D.X
  plane_Y : ∃ ρ > 0, ∀ z ∈ disk,
    z ∈ AffineSubspace.mk' D.Y
      (LinearMap.range (D.JY ⟨i + 1, hi⟩).2 ⊓ LinearMap.range AY.linear) →
    dist z D.Y < ρ → z = D.Y

variable {D}

/-- **The geometric set-up of a step.** -/
theorem exists_stepPre {i : ℕ} (hi : i + 1 < r) {g : (Fin (D.N + 1) → ℝ) → Fin d → ℝ}
    (hg : D.StepInv i g) {δ : (Fin (D.qq i) → ℝ) → Fin d → ℝ} {wX wY : Fin (D.qq i) → ℝ}
    {AX AY : (Fin (D.qq i) → ℝ) →ᵃ[ℝ] Fin d → ℝ} (hδ : D.BallInv i g δ wX wY AX AY) :
    Nonempty (D.StepPre i hi g δ wX wY AX AY) := by
  obtain ⟨P⟩ := exists_paths hi hg hδ
  obtain ⟨Q⟩ := Paths.exists_disk hg hδ P
  obtain ⟨T⟩ := Paths.Disk.exists_tubes hg hδ Q
  obtain ⟨B⟩ := Paths.Disk.Tubes.exists_balls hg hδ T
  obtain ⟨κ, hκ, hfar⟩ := B.ball_far
  -- the axis directions at the ends of the tubes
  have hLp : ∀ R : (Fin (#(D.σ ⟨i + 1, hi⟩) - 1) → ℝ) →ₗ[ℝ] (Fin (#(D.σ ⟨i + 1, hi⟩) - 1) → ℝ),
      0 < LinearMap.det R → Function.Injective (edgeMap (D.σ ⟨i + 1, hi⟩) ∘ₗ R) :=
    fun R hR => (edgeMap_injective _).comp (injective_of_det_pos' hR)
  obtain ⟨sXp, hsXp, hdXp⟩ := exists_dir_ne_zero P.cp_indep (hLp _ T.det_RXp) T.Tp_affX
    T.Tp_uXp T.Tp_uYp T.seg_p
  obtain ⟨sYp, hsYp, hdYp⟩ := exists_dir_ne_zero' P.cp_indep (hLp _ T.det_RYp) T.Tp_affY
    T.Tp_uXp T.Tp_uYp T.seg_p
  obtain ⟨sXm, hsXm, hdXm⟩ := exists_dir_ne_zero (T := T.Tm) P.cm_indep
    (injective_of_det_pos' T.det_RXm) T.Tm_affX T.Tm_uXm T.Tm_uYm T.seg_m
  obtain ⟨sYm, hsYm, hdYm⟩ := exists_dir_ne_zero' (T := T.Tm) P.cm_indep
    (injective_of_det_pos' T.det_RYm) T.Tm_affY T.Tm_uXm T.Tm_uYm T.seg_m
  have hcirc : coneOver Q.apex ((fun u => g (T.Tp u)) '' segment ℝ T.uXp T.uYp ∪
      (fun v => δ (T.Tm v)) '' segment ℝ T.uXm T.uYm) ⊆ Q.disk :=
    coneOver_mono _ (union_subset
      (fun _ ⟨u, hu, he⟩ => .inl ⟨T.Tp u, T.seg_p ⟨u, hu, rfl⟩, he⟩)
      (fun _ ⟨v, hv, he⟩ => .inr ⟨T.Tm v, T.seg_m ⟨v, hv, rfl⟩, he⟩))
  have hmeet : ∀ x ∈ (fun u => g (T.Tp u)) '' segment ℝ T.uXp T.uYp ∪
      (fun v => δ (T.Tm v)) '' segment ℝ T.uXm T.uYm, ∀ r ∈ Ioc (0 : ℝ) 1,
      x + r • (Q.apex - x) ∉ (fun v => δ (T.Tm v)) '' unitCube (D.qq i) := by
    rintro x hx r ⟨hr0, hr1⟩ ⟨v, hv, hvx⟩
    have hxΛ : x ∈ P.Λ := by
      rcases hx with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
      · exact .inl ⟨T.Tp u, T.seg_p ⟨u, hu, rfl⟩, rfl⟩
      · exact .inr ⟨T.Tm u, T.seg_m ⟨u, hu, rfl⟩, rfl⟩
    -- the point of the ray lies on the cone, hence in the disk
    have hz : x + r • (Q.apex - x) ∈ coneOver Q.apex ((fun u => g (T.Tp u)) ''
        segment ℝ T.uXp T.uYp ∪ (fun v => δ (T.Tm v)) '' segment ℝ T.uXm T.uYm) :=
      ⟨x, hx, 1 - r, ⟨by linarith, by linarith⟩, by
        rw [AffineMap.lineMap_apply_module']; module⟩
    have hdisk : δ (T.Tm v) ∈ Q.disk := by
      have := hcirc hz
      rwa [← hvx] at this
    -- so it is on the axis `δ(γ) ⊆ λ`
    have hwΛ : x + r • (Q.apex - x) ∈ P.Λ := by
      rcases Q.cases_δ hg hδ (interior_subset (T.Tm_sub ⟨v, hv, rfl⟩)) hdisk with h | ⟨l, hl⟩
      · rw [← hvx]
        exact .inr ⟨T.Tm v, h, rfl⟩
      · exact absurd hl (T.pt_far l v hv)
    -- and the apex is on the line through `x` and that point
    refine Q.apex_line _ hwΛ x hxΛ r⁻¹ ?_
    rw [AffineMap.lineMap_apply_module', add_sub_cancel_left, smul_smul,
      inv_mul_cancel₀ hr0.ne', one_smul, sub_add_cancel]
  have haxis : ∀ v ∈ segment ℝ T.uXm T.uYm, TwoPieceAt (fun v => δ (T.Tm v)) v (T.uYm - T.uXm) := by
    obtain ⟨φ, T₁, T₂, hφe, hT₁, hT₂, hφt, hTt₁, hTt₂⟩ := T.Tm_two
    exact twoPieceAt_axis (continuousOn_univ.1 T.Tm_pl.continuousOn) φ T₁ T₂ hφe hT₁ hT₂ hφt
      hTt₁ hTt₂ ⟨AX, hδ.aff_wX⟩ ⟨AY, hδ.aff_wY⟩ P.cm_aff P.leg1_two P.leg2_two
  exact ⟨{
    disk := Q.disk
    disk_ball := Q.disk_ball
    disk_cone := Q.disk_cone
    X_mem := Q.X_mem hg
    Y_mem := Q.Y_mem hg
    Tp := T.Tp
    Tpinv := T.Tpinv
    uXp := T.uXp
    uYp := T.uYp
    RXp := T.RXp
    RYp := T.RYp
    Tp_pl := T.Tp_pl
    Tpinv_pl := T.Tpinv_pl
    Tp_sub_aff := T.Tp_sub_aff
    Tpinv_Tp := T.Tpinv_Tp
    Tp_Tpinv := T.Tp_Tpinv
    Tp_sub := T.Tp_sub
    uXp_mem := T.uXp_mem
    uYp_mem := T.uYp_mem
    Tp_uXp := T.Tp_uXp
    Tp_uYp := T.Tp_uYp
    Tp_affX := T.Tp_affX
    Tp_affY := T.Tp_affY
    det_RXp := T.det_RXp
    det_RYp := T.det_RYp
    g_injOn := T.g_injOn
    arc_p := T.arc_p
    arc_p_sub := T.arc_p_sub
    Tm := T.Tm
    Tminv := T.Tminv
    uXm := T.uXm
    uYm := T.uYm
    RXm := T.RXm
    RYm := T.RYm
    Tm_pl := T.Tm_pl
    Tminv_pl := T.Tminv_pl
    Tminv_Tm := T.Tminv_Tm
    Tm_Tminv := T.Tm_Tminv
    Tm_sub := T.Tm_sub
    uXm_mem := T.uXm_mem
    uYm_mem := T.uYm_mem
    Tm_uXm := T.Tm_uXm
    Tm_uYm := T.Tm_uYm
    Tm_affX := T.Tm_affX
    Tm_affY := T.Tm_affY
    det_RXm := T.det_RXm
    det_RYm := T.det_RYm
    arc_m := T.arc_m
    arc_m_sub := T.arc_m_sub
    circle_cone := ⟨Q.apex, coneOver_mono _ (union_subset
      (fun _ ⟨u, hu, he⟩ => .inl ⟨T.Tp u, T.seg_p ⟨u, hu, rfl⟩, he⟩)
      (fun _ ⟨v, hv, he⟩ => .inr ⟨T.Tm v, T.seg_m ⟨v, hv, rfl⟩, he⟩))⟩
    circle_meet := ⟨Q.apex, hcirc, hmeet⟩
    circle_apex := ⟨Q.apex, hcirc, hmeet, fun A U hU hne hUI hA =>
      not_mem_range_of_comp T.Tm_pl (Function.LeftInverse.injective T.Tminv_Tm)
        (T.Tm_sub.trans interior_subset) Q.apex_piece A U hU hne hUI hA⟩
    axis_two := haxis
    dir_pX := by
      change (D.AX ⟨i + 1, hi⟩).linear ((edgeMap (D.σ ⟨i + 1, hi⟩) ∘ₗ T.RXp) (T.uYp - T.uXp)) ∉ _
      rw [hdXp, map_smul]
      exact smul_notMem_of_ne P.dir_pX hsXp
    dir_pY := by
      change (D.AY ⟨i + 1, hi⟩).linear ((edgeMap (D.σ ⟨i + 1, hi⟩) ∘ₗ T.RYp) (T.uYp - T.uXp)) ∉ _
      rw [hdYp, map_smul]
      exact smul_notMem_of_ne P.dir_pY hsYp
    dir_mX := by
      rw [hdXm, map_smul]
      exact smul_notMem_of_ne P.dir_mX hsXm
    dir_mY := by
      rw [hdYm, map_smul]
      exact smul_notMem_of_ne P.dir_mY hsYm
    dirV_mX := fun h2 => by
      rw [hdXm, map_smul]
      exact smul_notMem_of_ne (P.dirV_mX h2) hsXm
    dirV_mY := fun h2 => by
      rw [hdYm, map_smul]
      exact smul_notMem_of_ne (P.dirV_mY h2) hsYm
    ι := Q.ι
    ι_finite := Q.ι_finite
    ρ := Q.ρ
    ball := B.ball
    ρ_mem := Q.ρ_mem
    ball_sub := fun l p hp => B.ball_sub l p hp.1 hp.2
    ball_inj := fun l p hp => B.ball_inj l p hp.1 hp.2
    ball_far := ⟨κ, hκ, fun l p hp => hfar l p hp.1 hp.2⟩
    cut := B.cut
    cut_pl := B.cut_pl
    cut_upCone := B.cut_upCone
    cut_face_le := B.cut_face_le
    cut_face_lt := B.cut_face_lt
    ball_cut := fun l p hp => B.ball_cut l p hp.1 hp.2
    thin_space := B.thin_space hg hδ
    thin_face := B.thin_face hg hδ
    thin_coin := Paths.Disk.thin_coin hg hδ Q
    thin_meet := Paths.Disk.Tubes.thin_meet hg hδ T
    thin_last := fun hi2 => Paths.Disk.Tubes.thin_last hg hδ T hi2
    plane_X := Q.plane_X
    plane_Y := Q.plane_Y }⟩

end DisjData

end AdmissiblePrescribable
