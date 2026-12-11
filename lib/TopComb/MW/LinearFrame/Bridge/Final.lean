module

public import TopComb.MW.LinearFrame.Bridge.NewConfig
public import TopComb.MW.LinearFrame.Bridge.SwapModel
public import TopComb.MW.LinearFrame.Bridge.PushOff
public import TopComb.MW.LinearFrame.Bridge.ConeExt
public import TopComb.MW.LinearFrame.Ordering
public import TopComb.MW.PLB.SliceManifold
public import TopComb.MW.PLB.CutDown.Bridge

@[expose] public section

/-!
# The bridge `SurgStepStmt k ⇐ LML-F / LML(k)` (final assembly)

`surgStepStmt_of_lml_clauses`: the surgery step in killing form from
* `hL`: LML(k) (`TopComb.MW.LMLInput k`, proved for every `k`): the local model in
  `LMLFConclusion` form, whose tube carries the end collar of a given push-off annulus as a fibre
  ray (R1) and misses the rest of it (R2);
* `PushOffStmt k` (push-off of `u` off the obstacle).

The model swap is `swapStmt`. The killing annulus is `Final.killAnnulus_of_clauses`, from
(R1)/(R2); it supplies the annulus that `KillAnnulusStmt` asks for.

The route: push `u` off `Ξ ∪ ⋃ⱼ Mⱼ` to `ũ`; build `SurgeryData` for `ũ` (`exists_surgeryData`);
take the local model `Θ`; swap (`exists_newConfig`); the tube `τ(x, y) = Θ_Q(x, y, 0)`; the annulus
`A′` from `u` to `τ(·, y₁)` (`killAnnulus_of_clauses`); the killing disc (`exists_killDisc`), untwisted by the cone extension
of `ρ⁻¹` (`exists_cubeExt`).

## Main results

* `TopComb.MW.LinearFrame.Final.killAnnulus_of_clauses`.
* `TopComb.MW.LinearFrame.surgStepStmt_of_lml_clauses`.
-/

noncomputable section

open Set Metric Module TauCeti TopComb.MW.L4 TopComb

namespace TopComb.MW.LinearFrame

open Model

namespace Final

/-! ### Numerics -/

/-- The two numeric hypotheses of `hL` (`LMLInput`), from `SurgStepStmt`'s numerics. -/
theorem numerics {q s c w k : ℕ} {n : Fin q → ℕ} (hq : 2 ≤ q) (hH : ∀ j, n j + w + 3 ≤ s + c)
    (hc : w + 3 ≤ c) (hns : ∀ j, n j ≤ s) (hsum : ∑ j, n j + s = q * (s + c) + w) (hk : k ≤ w)
    (i : Fin q) :
    2 * k + 3 ≤ n i + s - (s + c) ∧ s + c - s ≤ n i + s - (s + c) - k := by
  have hni := le_n_of_level hq hH hsum i
  refine ⟨by omega, ?_⟩
  set n' : Fin (q + 1) → ℕ := Fin.snoc (α := fun _ => ℕ) n s with hn'
  have hsum' : ∑ j, n' j = (q + 1 - 1) * (s + c) + w := by
    rw [Fin.sum_univ_castSucc]
    simp only [hn', Fin.snoc_castSucc, Fin.snoc_last]
    rw [Nat.add_sub_cancel]
    exact hsum
  have hH' : ∀ j, n' j + w + 3 ≤ s + c := by
    intro j
    induction j using Fin.lastCases with
    | last => simp only [hn', Fin.snoc_last]; omega
    | cast j => simp only [hn', Fin.snoc_castSucc]; exact hH j
  have hmax : ∀ j, n' j ≤ n' (Fin.last q) := by
    intro j
    induction j using Fin.lastCases with
    | last => exact le_rfl
    | cast j => simp only [hn', Fin.snoc_castSucc, Fin.snoc_last]; exact hns j
  have := ambient_max_rank n' (by omega) hsum' hH' hk (Fin.last q) hmax (Fin.castSucc i)
    (Fin.castSucc_ne_last i)
  simpa only [hn', Fin.snoc_castSucc, Fin.snoc_last] using this

/-! ### The slice -/

variable {q s c : ℕ} {n : Fin q → ℕ}

/-- The slice is a PL `(nᵢ − c)`-manifold; its points in the open ball are interior points. -/
theorem slice_facts (S : SlicedConfig q s c n) (i : Fin q) :
    IsPLManifold (n i - c) (S.M i) ∧
      ∀ x ∈ S.M i, ‖x‖ < 1 → IsPLInteriorPoint (n i - c) (S.M i) x := by
  set σ := S.F i '' Cube (n i)
  have hvert : ∀ x, ∀ u ∈ ball S.b S.δ, ((x, u) ∈ σ ↔ (x, S.b) ∈ σ) := by
    intro x u hu
    constructor
    · intro h
      exact (S.vert i x (mem_closedBall_of_mem_sheet S i h) u (ball_subset_closedBall hu)).1 h
    · intro h
      exact (S.vert i x (mem_closedBall_of_mem_sheet S i h) u (ball_subset_closedBall hu)).2 h
  obtain ⟨hMman, hMint⟩ := sliceManifoldStmt s c (n i) σ S.b S.δ S.δ_pos
    (CutDown.sheet_isPLBall S i).isPLManifold hvert
  have hbb : ‖S.b‖ < 1 := mem_ball_zero_iff.1 (S.ball_sub (mem_closedBall_self S.δ_pos.le))
  refine ⟨hMman, fun x hx hx1 => (hMint x hx).2 ?_⟩
  obtain ⟨y, hy, hyx⟩ := hx
  rw [← hyx]
  refine CutDown.isPLInteriorPoint_sheet S i hy ?_
  rw [hyx]
  exact CutDown.norm_pair_lt hx1 hbb

/-- The other slices meet `Mᵢ` inside the open ball in dimension `≤ (nᵢ − c) − k − 3`. -/
theorem dimLE_others {w k : ℕ} (S : SlicedConfig q s c n) (hgen : S.GenPos w)
    (hH : ∀ j, n j + w + 3 ≤ s + c) (hk : k ≤ w) (i : Fin q) (hci : c ≤ n i) :
    DimLE ((MoOf S i ∩ ball 0 1) ∩ S.M i) (((n i - c : ℕ) : ℤ) - k - 3) := by
  refine (DimLE.biUnion (s := {j | j ≠ i}) (toFinite _) fun j hj =>
    (hgen.2.1 j i hj).mono subset_rfl ?_).mono ?_ le_rfl
  · have := hH j
    push_cast [Nat.cast_sub hci]
    omega
  · rintro x ⟨⟨hx, hb⟩, hxi⟩
    obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 hx
    exact mem_iUnion₂.2 ⟨j, hj, ⟨hxj, hxi⟩, hb⟩

/-! ### The tube of the local model -/

section Tube

variable {d ni nr k : ℕ} {D : SurgeryData d ni nr k}
  {Θ : D.ModelPt → (Fin nr → ℝ) × (Fin (d - nr) → ℝ)}
  {ΘQ : (Fin (k + 1) → ℝ) × (Fin D.q' → ℝ) × (Fin D.β → ℝ) → Fin nr → ℝ}
  {ψ : ℝ × (Fin D.ca → ℝ) →ₗ[ℝ] Fin (d - nr) → ℝ}
  {ρ : PLEquiv (CubeBd (k + 1)) (CubeBd (k + 1))}

/-- The tube `τ(x, y) = Θ_Q(x, y, 0)` of the local model in the fixed sheet. -/
def tube (ΘQ : (Fin (k + 1) → ℝ) × (Fin D.q' → ℝ) × (Fin D.β → ℝ) → Fin nr → ℝ)
    (p : (Fin (k + 1) → ℝ) × (Fin D.q' → ℝ)) : Fin nr → ℝ :=
  ΘQ (p.1, p.2, 0)

/-- The model point `(0, x, y, 0, 0)`. -/
def mpt (D : SurgeryData d ni nr k) (x : Fin (k + 1) → ℝ) (y : Fin D.q' → ℝ) : D.ModelPt :=
  (0, x, y, 0, 0)

theorem mpt_mem_slab {x : Fin (k + 1) → ℝ} {y : Fin D.q' → ℝ} (hx : ‖x‖ ≤ 2) (hy : ‖y‖ ≤ 2) :
    mpt D x y ∈ modelSlab k D.q' D.ca D.β :=
  ⟨⟨by norm_num [mpt], by norm_num [mpt], hx, hy,
    by show ‖(0 : Fin D.ca → ℝ)‖ ≤ 2; simp, by show ‖(0 : Fin D.β → ℝ)‖ ≤ 1; simp⟩,
    by show (0 : ℝ) ≤ 1 / 2; norm_num⟩

theorem Θ_mpt (hLM : LMLFConclusion D Θ ΘQ ψ ρ) {x : Fin (k + 1) → ℝ} {y : Fin D.q' → ℝ}
    (hx : ‖x‖ ≤ 2) (hy : ‖y‖ ≤ 2) : Θ (mpt D x y) = (tube ΘQ (x, y), 0) := by
  obtain ⟨-, -, -, -, -, -, -, -, hΘ3, -⟩ := hLM
  rw [(hΘ3 _ (mpt_mem_slab hx hy)).2.2]
  have hψ : ψ (SurgeryData.uPart (mpt D x y)) = 0 := by
    show ψ (0, 0) = 0
    rw [show ((0 : ℝ), (0 : Fin D.ca → ℝ)) = 0 from rfl, map_zero]
  rw [hψ]
  rfl

theorem mpt_mem_box {x : Fin (k + 1) → ℝ} {y : Fin D.q' → ℝ} (hx : ‖x‖ ≤ 2) (hy : ‖y‖ ≤ 2) :
    mpt D x y ∈ modelBox k D.q' D.ca D.β :=
  (mpt_mem_slab hx hy).1

/-- The tube is PL. -/
theorem tube_pl (hLM : LMLFConclusion D Θ ΘQ ψ ρ) :
    IsPiecewiseAffineOn (tube ΘQ) (closedBall 0 2 ×ˢ closedBall 0 2) := by
  obtain ⟨-, -, -, -, -, -, -, hpl, -, -⟩ := hLM
  set L : (Fin (k + 1) → ℝ) × (Fin D.q' → ℝ) →ᴬ[ℝ]
      (Fin (k + 1) → ℝ) × (Fin D.q' → ℝ) × (Fin D.β → ℝ) :=
    ((ContinuousLinearMap.fst ℝ _ _).prod ((ContinuousLinearMap.snd ℝ _ _).prod 0)
      ).toContinuousAffineMap
  refine (hpl.comp (isPiecewiseAffineOn_continuousAffineMap L _) ?_).congr fun p _ => ?_
  · rintro p ⟨hx, hy⟩
    refine ⟨?_, ?_, ?_⟩ <;> simp [L] <;> first
      | exact mem_closedBall_zero_iff.1 hx | exact mem_closedBall_zero_iff.1 hy
  · simp [L, tube]

/-- The tube is injective. -/
theorem tube_inj (hLM : LMLFConclusion D Θ ΘQ ψ ρ) :
    InjOn (tube ΘQ) (closedBall 0 2 ×ˢ closedBall 0 2) := by
  rintro ⟨x, y⟩ ⟨hx, hy⟩ ⟨x', y'⟩ ⟨hx', hy'⟩ he
  rw [mem_closedBall_zero_iff] at hx hy hx' hy'
  have h1 : Θ (mpt D x y) = Θ (mpt D x' y') := by
    rw [Θ_mpt hLM hx hy, Θ_mpt hLM hx' hy', he]
  have := hLM.2.1 (mpt_mem_box hx hy) (mpt_mem_box hx' hy') h1
  simp only [mpt, Prod.mk.injEq] at this
  rw [this.2.1, this.2.2.1]

/-- The model image of `mpt`. -/
theorem tube_mem_image (hLM : LMLFConclusion D Θ ΘQ ψ ρ) {x : Fin (k + 1) → ℝ}
    {y : Fin D.q' → ℝ} (hx : ‖x‖ ≤ 2) (hy : ‖y‖ ≤ 2) :
    (tube ΘQ (x, y), (0 : Fin (d - nr) → ℝ)) ∈ Θ '' modelBox k D.q' D.ca D.β :=
  ⟨_, mpt_mem_box hx hy, Θ_mpt hLM hx hy⟩

theorem tube_ball (hLM : LMLFConclusion D Θ ΘQ ψ ρ) {x : Fin (k + 1) → ℝ}
    {y : Fin D.q' → ℝ} (hx : ‖x‖ ≤ 2) (hy : ‖y‖ ≤ 2) : tube ΘQ (x, y) ∈ ball 0 1 := by
  have h := hLM.2.2.1 (tube_mem_image hLM hx hy)
  rw [mem_ball_zero_iff, Prod.norm_def, norm_zero] at h
  rw [mem_ball_zero_iff]
  exact lt_of_le_of_lt (le_max_left _ _) h

theorem tube_not_Ξ (hLM : LMLFConclusion D Θ ΘQ ψ ρ) {x : Fin (k + 1) → ℝ}
    {y : Fin D.q' → ℝ} (hx : ‖x‖ ≤ 2) (hy : ‖y‖ ≤ 2) :
    (tube ΘQ (x, y), (0 : Fin (d - nr) → ℝ)) ∉ D.Ξ := fun h =>
  (disjoint_left.1 hLM.2.2.2.2.2.1 (tube_mem_image hLM hx hy)) (Or.inr h)

/-- `(τ(x, y), 0)` lies on the moving sheet iff `|x| = 1`. -/
theorem tube_mem_fi_iff (hLM : LMLFConclusion D Θ ΘQ ψ ρ) {x : Fin (k + 1) → ℝ}
    {y : Fin D.q' → ℝ} (hx : ‖x‖ ≤ 2) (hy : ‖y‖ ≤ 2) :
    (tube ΘQ (x, y), (0 : Fin (d - nr) → ℝ)) ∈ D.fi '' Cube ni ↔ ‖x‖ = 1 := by
  rw [← Θ_mpt hLM hx hy, hLM.2.2.2.1 _ (mpt_mem_box hx hy),
    mem_P0_iff_of_abs_s_le (by show |(0 : ℝ)| ≤ 1 / 2; norm_num)]
  simp [mpt]

/-- `τ(x, y)` lies on the slice `M` iff `|x| = 1`. -/
theorem tube_mem_M_iff (hLM : LMLFConclusion D Θ ΘQ ψ ρ) {x : Fin (k + 1) → ℝ}
    {y : Fin D.q' → ℝ} (hx : ‖x‖ ≤ 2) (hy : ‖y‖ ≤ 2) :
    tube ΘQ (x, y) ∈ D.M ↔ ‖x‖ = 1 := by
  rw [← tube_mem_fi_iff hLM hx hy, D.vert _ (ball_subset_closedBall (tube_ball hLM hx hy)) 0
    (mem_of_mem_nhds D.U_nhds)]

/-- The killing set of the tube is in the surgered model. -/
theorem mpt_mem_Pstar {x : Fin (k + 1) → ℝ} {y : Fin D.q' → ℝ}
    (h : (‖x‖ = 1 ∧ 1 ≤ ‖y‖) ∨ (‖x‖ ≤ 1 ∧ ‖y‖ = 1)) :
    mpt D x y ∈ Pstar k D.q' D.ca D.β (-1 / 4) := by
  rw [mem_Pstar_iff (by norm_num) (by norm_num [mpt]) (by norm_num [mpt])
    (by show ‖(0 : Fin D.ca → ℝ)‖ < 1; simp)]
  exact ⟨rfl, h⟩

/-- The core of the tube is `ũ ∘ ρ` ((Θ2)). -/
theorem tube_core (hLM : LMLFConclusion D Θ ΘQ ψ ρ) {x : Fin (k + 1) → ℝ}
    (hx : x ∈ CubeBd (k + 1)) :
    tube ΘQ (x, 0) = D.u (ρ.toHomeomorph ⟨x, hx⟩ : Fin (k + 1) → ℝ) := by
  have hx1 : ‖x‖ ≤ 2 := by rw [mem_sphere_zero_iff_norm.1 hx]; norm_num
  have h := hLM.2.2.2.2.2.2.1 ⟨x, hx⟩
  rw [show ((0 : ℝ), x, (0 : Fin D.q' → ℝ), (0 : Fin D.ca → ℝ), (0 : Fin D.β → ℝ)) =
    mpt D x 0 from rfl, Θ_mpt hLM hx1 (by simp)] at h
  exact (Prod.mk.inj h).1

/-- **Points of `M` off the inner tube are on the new sheet.** A point `p` of the slice, not of
the form `τ(x, y)` with `|x| = 1`, `|y| < 3/2`, has `(p, 0)` on the surgered sheet. -/
theorem mem_new_of_M (hLM : LMLFConclusion D Θ ΘQ ψ ρ) {p : Fin nr → ℝ} (hp : p ∈ D.M)
    (hpc : p ∈ Cube nr)
    (havoid : ∀ x ∈ CubeBd (k + 1), ∀ y ∈ ball (0 : Fin D.q' → ℝ) (3 / 2), p ≠ tube ΘQ (x, y)) :
    (p, (0 : Fin (d - nr) → ℝ)) ∈ Θ '' (Pstar k D.q' D.ca D.β (-1 / 4) ∩
      modelBox k D.q' D.ca D.β) ∪ (D.fi '' Cube ni \ Θ '' modelBox k D.q' D.ca D.β) := by
  have hfi : (p, (0 : Fin (d - nr) → ℝ)) ∈ D.fi '' Cube ni :=
    (D.vert p hpc 0 (mem_of_mem_nhds D.U_nhds)).2 hp
  by_cases hV : (p, (0 : Fin (d - nr) → ℝ)) ∈ Θ '' modelBox k D.q' D.ca D.β
  · obtain ⟨z, hz, hzp⟩ := hV
    have hQ : z ∈ Q0 k D.q' D.ca D.β := (hLM.2.2.2.2.1 z hz).1 (by rw [hzp]; exact ⟨hpc, rfl⟩)
    obtain ⟨hs, ha⟩ := hQ
    have hb : z.b = 0 := ((hLM.2.2.2.1 z hz).1 (by rw [hzp]; exact hfi)).1
    have hzm : z = mpt D z.x z.y := by
      obtain ⟨s', x', y', a', b'⟩ := z
      simp only [Pt.s, Pt.a, Pt.b] at hb hs ha
      simp [mpt, hs, ha, hb]
    have hx2 : ‖z.x‖ ≤ 2 := hz.2.2.1
    have hy2 : ‖z.y‖ ≤ 2 := hz.2.2.2.1
    have hpt : p = tube ΘQ (z.x, z.y) := by
      have := hzp
      rw [hzm, Θ_mpt hLM hx2 hy2] at this
      exact (Prod.mk.inj this).1.symm
    have hx1 : ‖z.x‖ = 1 := by
      rw [← tube_mem_fi_iff hLM hx2 hy2, ← hpt]; exact hfi
    refine Or.inl ⟨z, ⟨?_, hz⟩, hzp⟩
    by_cases hy : ‖z.y‖ < 3 / 2
    · exact absurd hpt (havoid _ (mem_sphere_zero_iff_norm.2 hx1) _ (mem_ball_zero_iff.2 hy))
    · rw [hzm]
      exact mpt_mem_Pstar (Or.inl ⟨hx1, by linarith [not_lt.1 hy]⟩)
  · exact Or.inr ⟨hfi, hV⟩

end Tube

/-! ### The killing annulus from the tube clauses (R1)/(R2) -/

section Clauses

variable {d ni nr k : ℕ} {D : SurgeryData d ni nr k}
  {Θ : D.ModelPt → (Fin nr → ℝ) × (Fin (d - nr) → ℝ)}
  {ΘQ : (Fin (k + 1) → ℝ) × (Fin D.q' → ℝ) × (Fin D.β → ℝ) → Fin nr → ℝ}
  {ψ : ℝ × (Fin D.ca → ℝ) →ₗ[ℝ] Fin (d - nr) → ℝ}
  {ρ : PLEquiv (CubeBd (k + 1)) (CubeBd (k + 1))}

/-- **The killing annulus from the tube clauses.** If the end collar of the push-off annulus `A` is
the ray of `ŷ₁ = (1, …, 1)` in the tube (R1) and the model misses the rest of `A` (R2), then
`A′(x, t) = A(x, (1 − (3/2)ε) t)` runs from `A(·, 0)` to the parallel copy `τ(ρ⁻¹ ·, (3/2) ŷ₁)`,
inside the image of `A`, and misses `τ(∂I × {|y| < 3/2})`. -/
theorem killAnnulus_of_clauses [Nonempty (Fin D.q')] (hLM : LMLFConclusion D Θ ΘQ ψ ρ)
    {A : (Fin (k + 1) → ℝ) × ℝ → Fin nr → ℝ}
    (hA_pl : IsPiecewiseAffineOn A (CubeBd (k + 1) ×ˢ Icc 0 1))
    (hA_inj : InjOn A (CubeBd (k + 1) ×ˢ Icc 0 1)) {ε : ℝ} (hε0 : 0 < ε) (hε4 : ε ≤ 1 / 4)
    (hR1 : ∀ x : CubeBd (k + 1), ∀ t ∈ Icc (0 : ℝ) 2,
      ΘQ ((x : Fin (k + 1) → ℝ), t • (fun _ => (1 : ℝ)), 0) =
        A ((ρ.toHomeomorph x : Fin (k + 1) → ℝ), 1 - ε * t))
    (hR2 : Disjoint (Θ '' modelBox k D.q' D.ca D.β)
      ((fun p => (A p, (0 : Fin (d - nr) → ℝ))) '' (CubeBd (k + 1) ×ˢ Ico 0 (1 - 2 * ε))))
    {ρf ρg : (Fin (k + 1) → ℝ) → Fin (k + 1) → ℝ}
    (hρgm : MapsTo ρg (CubeBd (k + 1)) (CubeBd (k + 1)))
    (hρfe : ∀ x (hx : x ∈ CubeBd (k + 1)), ρf x = ρ.toHomeomorph ⟨x, hx⟩)
    (hfg : ∀ y ∈ CubeBd (k + 1), ρf (ρg y) = y) :
    ∃ A' : (Fin (k + 1) → ℝ) × ℝ → Fin nr → ℝ,
      IsPiecewiseAffineOn A' (CubeBd (k + 1) ×ˢ Icc 0 1) ∧
      InjOn A' (CubeBd (k + 1) ×ˢ Icc 0 1) ∧
      (∀ x ∈ CubeBd (k + 1), A' (x, 0) = A (x, 0)) ∧
      (∀ x ∈ CubeBd (k + 1), A' (x, 1) = tube ΘQ (ρg x, fun _ => 3 / 2)) ∧
      (∀ p ∈ CubeBd (k + 1) ×ˢ Icc (0 : ℝ) 1,
        ∃ p' ∈ CubeBd (k + 1) ×ˢ Icc (0 : ℝ) 1, A' p = A p') ∧
      ∀ p ∈ CubeBd (k + 1) ×ˢ Icc (0 : ℝ) 1, ∀ x ∈ CubeBd (k + 1),
        ∀ y ∈ ball (0 : Fin D.q' → ℝ) (3 / 2), A' p ≠ tube ΘQ (x, y) := by
  set c : ℝ := 1 - 3 / 2 * ε with hc
  have hc0 : 0 < c := by rw [hc]; linarith
  have hc1 : c ≤ 1 := by rw [hc]; linarith
  have hdom : ∀ p ∈ CubeBd (k + 1) ×ˢ Icc (0 : ℝ) 1,
      (p.1, c * p.2) ∈ CubeBd (k + 1) ×ˢ Icc (0 : ℝ) 1 := fun p hp =>
    ⟨hp.1, mul_nonneg hc0.le hp.2.1, by nlinarith [hp.2.1, hp.2.2]⟩
  have hnorm1 : ∀ x ∈ CubeBd (k + 1), ‖x‖ ≤ 2 := fun x hx => by
    rw [mem_sphere_zero_iff_norm.1 hx]; norm_num
  have hray : ∀ t : ℝ, 0 ≤ t → ‖t • (fun _ => (1 : ℝ) : Fin D.q' → ℝ)‖ = t := fun t ht => by
    rw [norm_smul, pi_norm_const, Real.norm_eq_abs, Real.norm_eq_abs, abs_one, mul_one,
      abs_of_nonneg ht]
  -- (R1) read at `ρg x`
  have hR1' : ∀ x ∈ CubeBd (k + 1), ∀ t ∈ Icc (0 : ℝ) 2,
      tube ΘQ (ρg x, t • (fun _ => (1 : ℝ))) = A (x, 1 - ε * t) := fun x hx t ht => by
    have := hR1 ⟨ρg x, hρgm hx⟩ t ht
    rw [← hρfe _ (hρgm hx), hfg x hx] at this
    exact this
  refine ⟨fun p => A (p.1, c * p.2), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · set L : (Fin (k + 1) → ℝ) × ℝ →ᴬ[ℝ] (Fin (k + 1) → ℝ) × ℝ :=
      ((ContinuousLinearMap.fst ℝ (Fin (k + 1) → ℝ) ℝ).prod
        (c • ContinuousLinearMap.snd ℝ (Fin (k + 1) → ℝ) ℝ)).toContinuousAffineMap
    refine (hA_pl.comp (isPiecewiseAffineOn_continuousAffineMap L _) fun p hp => ?_).congr
      fun p _ => ?_
    · have : L p = (p.1, c * p.2) := by simp [L]
      rw [this]; exact hdom p hp
    · simp [L]
  · intro p hp p' hp' he
    have := hA_inj (hdom p hp) (hdom p' hp') he
    simp only [Prod.mk.injEq] at this
    exact Prod.ext this.1 (mul_left_cancel₀ hc0.ne' this.2)
  · intro x _
    simp
  · intro x hx
    have := hR1' x hx (3 / 2) ⟨by norm_num, by norm_num⟩
    have h32 : ((3 / 2 : ℝ) • (fun _ => (1 : ℝ)) : Fin D.q' → ℝ) = fun _ => 3 / 2 := by
      funext; simp
    rw [h32] at this
    rw [this]
    show A (x, c * 1) = A (x, 1 - ε * (3 / 2))
    congr 2
    rw [hc]; ring
  · intro p hp
    exact ⟨_, hdom p hp, rfl⟩
  · rintro ⟨x₀, t⟩ hp x hx y hy he
    have hy2 : ‖y‖ ≤ 2 := by linarith [mem_ball_zero_iff.1 hy]
    simp only at he
    by_cases hs : c * t < 1 - 2 * ε
    · refine disjoint_left.1 hR2 (tube_mem_image hLM (hnorm1 x hx) hy2) ⟨(x₀, c * t),
        ⟨hp.1, mul_nonneg hc0.le hp.2.1, hs⟩, ?_⟩
      simp only [he]
    · set t' : ℝ := (1 - c * t) / ε with ht'
      have hct : c * t ≤ c := by nlinarith [hp.2.2]
      have ht'1 : 3 / 2 ≤ t' := by
        rw [ht', le_div_iff₀ hε0]; rw [hc] at hct ⊢; linarith
      have ht'2 : t' ≤ 2 := by
        rw [ht', div_le_iff₀ hε0]; linarith [not_lt.1 hs]
      have hst : 1 - ε * t' = c * t := by rw [ht']; field_simp; ring
      have h1 := hR1' x₀ hp.1 t' ⟨by linarith, ht'2⟩
      rw [hst, he] at h1
      have hm1 : (ρg x₀, t' • (fun _ => (1 : ℝ) : Fin D.q' → ℝ)) ∈
          closedBall (0 : Fin (k + 1) → ℝ) 2 ×ˢ closedBall (0 : Fin D.q' → ℝ) 2 :=
        ⟨mem_closedBall_zero_iff.2 (hnorm1 _ (hρgm hp.1)),
          mem_closedBall_zero_iff.2 (by rw [hray t' (by linarith)]; exact ht'2)⟩
      have hm2 : (x, y) ∈ closedBall (0 : Fin (k + 1) → ℝ) 2 ×ˢ
          closedBall (0 : Fin D.q' → ℝ) 2 :=
        ⟨mem_closedBall_zero_iff.2 (hnorm1 x hx), mem_closedBall_zero_iff.2 hy2⟩
      have := tube_inj hLM hm1 hm2 h1
      simp only [Prod.mk.injEq] at this
      have hy' := mem_ball_zero_iff.1 hy
      rw [← this.2, hray t' (by linarith)] at hy'
      linarith

end Clauses

end Final

/-- **The bridge**: the surgery step in killing form from LML(k) with the tube
clauses (R1)/(R2) (`hL`, the body of `TopComb.MW.LMLInput k`) and the push-off. -/
theorem surgStepStmt_of_lml_clauses {k : ℕ}
    (hL : ∀ {d ni nr : ℕ} (D : SurgeryData d ni nr k),
      2 * k + 3 ≤ ni + nr - d → d - nr ≤ D.q' →
    ∀ A : (Fin (k + 1) → ℝ) × ℝ → Fin nr → ℝ,
      TauCeti.IsPiecewiseAffineOn A (CubeBd (k + 1) ×ˢ Icc 0 1) →
      InjOn A (CubeBd (k + 1) ×ˢ Icc 0 1) →
      (∀ x ∈ CubeBd (k + 1), A (x, 1) = D.u x) →
      MapsTo A (CubeBd (k + 1) ×ˢ Icc 0 1) (D.M ∩ ball 0 1) →
      (∀ p ∈ CubeBd (k + 1) ×ˢ Ioc (0 : ℝ) 1, (A p, (0 : Fin (d - nr) → ℝ)) ∉ D.Ξ) →
      ∃ Θ ΘQ ψ ρ, LMLFConclusion D Θ ΘQ ψ ρ ∧
        ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 4 ∧
          (∀ x : CubeBd (k + 1), ∀ t ∈ Icc (0 : ℝ) 2,
            ΘQ ((x : Fin (k + 1) → ℝ), t • (fun _ => (1 : ℝ)), 0) =
              A ((ρ.toHomeomorph x : Fin (k + 1) → ℝ), 1 - ε * t)) ∧
          Disjoint (Θ '' modelBox k D.q' D.ca D.β)
            ((fun p => (A p, (0 : Fin (d - nr) → ℝ))) '' (CubeBd (k + 1) ×ˢ Ico 0 (1 - 2 * ε))))
    (hPush : PushOffStmt k) : SurgStepStmt k := by
  classical
  intro q s c w n hq hH hc hns hsum hk S hgen i Ξ hΞc hΞd hΞM hΞb hΞZ u hu_pl hu_inj hu_mem
  have hni := le_n_of_level hq hH hsum i
  have hc0 : 0 < c := by omega
  have hb : ‖S.b‖ < 1 := mem_ball_zero_iff.1 (S.ball_sub (mem_closedBall_self S.δ_pos.le))
  obtain ⟨hMman, hMint⟩ := Final.slice_facts S i
  set O := MoOf S i ∩ ball 0 1 with hO
  have hOdim := Final.dimLE_others S hgen hH hk i (by omega)
  have hΞint : ∀ x ∈ Ξ, IsPLInteriorPoint (n i - c) (S.M i) x := fun x hx =>
    hMint x (hΞM hx) (mem_ball_zero_iff.1 (hΞb hx))
  -- (E2) the push-off
  obtain ⟨A, hA_pl, hA_inj, hA0, hA_maps, hA_off⟩ := hPush s (n i - c) w (S.M i) Ξ O hMman hk
    (by omega) hΞc hΞd hΞM hΞb hΞint hOdim u hu_pl hu_inj hu_mem
  have hdom0 : ∀ x ∈ CubeBd (k + 1), (x, (0 : ℝ)) ∈ CubeBd (k + 1) ×ˢ Icc (0 : ℝ) 1 :=
    fun x hx => ⟨hx, left_mem_Icc.2 zero_le_one⟩
  have hdom1 : ∀ x ∈ CubeBd (k + 1), (x, (1 : ℝ)) ∈ CubeBd (k + 1) ×ˢ Icc (0 : ℝ) 1 :=
    fun x hx => ⟨hx, right_mem_Icc.2 zero_le_one⟩
  set ũ : (Fin (k + 1) → ℝ) → Fin s → ℝ := fun x => A (x, 1) with hũ
  have hũ_pl : TauCeti.IsPiecewiseAffineOn ũ (CubeBd (k + 1)) := by
    set L : (Fin (k + 1) → ℝ) →ᴬ[ℝ] (Fin (k + 1) → ℝ) × ℝ :=
      (ContinuousLinearMap.inl ℝ (Fin (k + 1) → ℝ) ℝ).toContinuousAffineMap +
        ContinuousAffineMap.const ℝ _ ((0 : Fin (k + 1) → ℝ), (1 : ℝ))
    refine (hA_pl.comp (isPiecewiseAffineOn_continuousAffineMap L _) fun x hx => ?_).congr
      fun x _ => ?_
    · have : L x = (x, 1) := by simp [L]
      rw [this]; exact hdom1 x hx
    · simp [L, hũ]
  have hũ_inj : InjOn ũ (CubeBd (k + 1)) := fun x hx x' hx' he =>
    (Prod.mk.inj (hA_inj (hdom1 x hx) (hdom1 x' hx') he)).1
  have hũ_mem : MapsTo ũ (CubeBd (k + 1)) (S.M i ∩ ball 0 1) := fun x hx => hA_maps (hdom1 x hx)
  have hũ_end : ∀ x ∈ CubeBd (k + 1), ũ x ∉ Ξ ∪ O := by
    intro x hx hmem
    obtain ⟨x', hx', hx'e⟩ := hA_off ⟨mem_image_of_mem _ (hdom1 x hx), hmem⟩
    rw [← hA0 x' hx'] at hx'e
    have := hA_inj (hdom0 x' hx') (hdom1 x hx) hx'e
    exact absurd (Prod.mk.inj this).2 (by norm_num)
  have hũ_off : ∀ x ∈ CubeBd (k + 1), ũ x ∉ Ξ ∧ ũ x ∉ MoOf S i := fun x hx =>
    ⟨fun h => hũ_end x hx (Or.inl h), fun h => hũ_end x hx (Or.inr ⟨h, (hũ_mem hx).2⟩)⟩
  -- (E5) the surgery data of `ũ`, and the local model
  obtain ⟨D, hDfi, hDM, hDu, hDothers, hDΞ, -, -⟩ := exists_surgeryData hq hH hc hns hsum hk S i
    hΞc.isCompact hΞd hΞM hgen hũ_pl hũ_inj hũ_mem hũ_off
  obtain ⟨hn1, hn2⟩ := Final.numerics hq hH hc hns hsum hk i
  have hA_D1 : ∀ x ∈ CubeBd (k + 1), A (x, 1) = D.u x := fun x _ => by rw [hDu]
  have hA_DM : MapsTo A (CubeBd (k + 1) ×ˢ Icc 0 1) (D.M ∩ ball 0 1) := by
    rw [hDM]; exact hA_maps
  have hA_DΞ : ∀ p ∈ CubeBd (k + 1) ×ˢ Ioc (0 : ℝ) 1, (A p, (0 : Fin (s + c - s) → ℝ)) ∉ D.Ξ := by
    rintro p ⟨hp1, hp2⟩ h
    rw [hDΞ] at h
    have hpd : p ∈ CubeBd (k + 1) ×ˢ Icc (0 : ℝ) 1 := ⟨hp1, hp2.1.le, hp2.2⟩
    have hmem : A p ∈ Ξ ∪ O := by
      rcases h.1 with h' | h'
      · exact Or.inl h'
      · exact Or.inr ⟨h', (hA_maps hpd).2⟩
    obtain ⟨x', hx', hx'e⟩ := hA_off ⟨mem_image_of_mem _ hpd, hmem⟩
    rw [← hA0 x' hx'] at hx'e
    have := hA_inj (hdom0 x' hx') hpd hx'e
    have h0 := congrArg Prod.snd this
    simp only at h0
    linarith [hp2.1]
  obtain ⟨Θ, ΘQ, ψ, ρ, hLM, ε, hε0, hε4, hR1, hR2⟩ := hL D hn1 hn2 A hA_pl hA_inj hA_D1 hA_DM hA_DΞ
  -- (E3) the new configuration
  obtain ⟨S', hb', hδ', hFj, hEq, hpairs, hΞ', hS'F⟩ :=
    exists_newConfig S i hc0 D hDfi hDothers hDΞ hΞM hLM (swapStmt _ _ _ _)
  -- membership in the new slices
  have hS'M : ∀ p : Fin s → ℝ, p ∈ S'.M i ↔ (p, (0 : Fin (s + c - s) → ℝ)) ∈
      Θ '' (Pstar k D.q' D.ca D.β (-1 / 4) ∩ modelBox k D.q' D.ca D.β) ∪
        (D.fi '' Cube (n i) \ Θ '' modelBox k D.q' D.ca D.β) := fun p => by
    show (p, S'.b) ∈ S'.F i '' Cube (n i) ↔ _
    rw [hS'F, hb', mem_T'_image_iff hb hc0, T_level hb hc0]
  have hS'Mj : ∀ j, j ≠ i → S'.M j = S.M j := fun j hj => by
    show {x | (x, S'.b) ∈ S'.F j '' Cube (n j)} = {x | (x, S.b) ∈ S.F j '' Cube (n j)}
    rw [hb', hFj j hj]
  -- the tube, untwisted
  obtain ⟨ρf, ρg, hρf, hρg, hρfm, hρgm, hgf, hfg, hρfe, -⟩ := UKCollar.exists_maps' ρ
  have hnorm1 : ∀ x ∈ CubeBd (k + 1), ‖x‖ ≤ 2 := fun x hx => by
    rw [mem_sphere_zero_iff_norm.1 hx]; norm_num
  set τ := Final.tube ΘQ with hτ
  set τ₁ : (Fin (k + 1) → ℝ) × (Fin D.q' → ℝ) → Fin s → ℝ := fun p => τ (ρg p.1, p.2) with hτ₁
  have hτ₁pl : TauCeti.IsPiecewiseAffineOn τ₁ (CubeBd (k + 1) ×ˢ closedBall 0 2) := by
    refine TauCeti.IsPLOn.isPiecewiseAffineOn_of_isCompact_of_finiteDimensional ?_
      ((isCompact_sphere _ _).prod (isCompact_closedBall _ _))
    refine ((Final.tube_pl hLM).isPLOn.comp (hρg.prodMap (isPLOn_id _)) ?_).congr fun p _ => rfl
    rintro p ⟨hx, hy⟩
    exact ⟨mem_closedBall_zero_iff.2 (hnorm1 _ (hρgm hx)), hy⟩
  have hτ₁inj : InjOn τ₁ (CubeBd (k + 1) ×ˢ closedBall 0 2) := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩ ⟨x', y'⟩ ⟨hx', hy'⟩ he
    have he' : Final.tube ΘQ (ρg x, y) = Final.tube ΘQ (ρg x', y') := he
    have hm1 : (ρg x, y) ∈ closedBall (0 : Fin (k + 1) → ℝ) 2 ×ˢ closedBall (0 : Fin D.q' → ℝ) 2 :=
      ⟨mem_closedBall_zero_iff.2 (hnorm1 (ρg x) (hρgm hx)), hy⟩
    have hm2 : (ρg x', y') ∈ closedBall (0 : Fin (k + 1) → ℝ) 2 ×ˢ
        closedBall (0 : Fin D.q' → ℝ) 2 :=
      ⟨mem_closedBall_zero_iff.2 (hnorm1 (ρg x') (hρgm hx')), hy'⟩
    have := Final.tube_inj hLM hm1 hm2 he'
    simp only [Prod.mk.injEq] at this
    rw [← hfg x hx, ← hfg x' hx', this.1, this.2]
  have hτ_M : ∀ x : Fin (k + 1) → ℝ, ∀ y : Fin D.q' → ℝ, ‖x‖ ≤ 2 → ‖y‖ ≤ 2 →
      (τ (x, y) ∈ S.M i ↔ ‖x‖ = 1) := fun x y hx hy => by
    rw [← hDM]; exact Final.tube_mem_M_iff hLM hx hy
  have hτ_off : ∀ x : Fin (k + 1) → ℝ, ∀ y : Fin D.q' → ℝ, ‖x‖ ≤ 2 → ‖y‖ ≤ 2 →
      τ (x, y) ∉ Ξ ∪ MoOf S i := fun x y hx hy h => by
    have := Final.tube_not_Ξ hLM hx hy
    rw [hDΞ] at this
    exact this ⟨h, rfl⟩
  have hτ₁maps : MapsTo τ₁ (CubeBd (k + 1) ×ˢ closedBall 0 2) (S.M i ∩ ball 0 1) := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    have hy2 := mem_closedBall_zero_iff.1 hy
    exact ⟨(hτ_M _ _ (hnorm1 _ (hρgm hx)) hy2).2 (mem_sphere_zero_iff_norm.1 (hρgm hx)),
      Final.tube_ball hLM (hnorm1 _ (hρgm hx)) hy2⟩
  have hτ₁disj : Disjoint (τ₁ '' (CubeBd (k + 1) ×ˢ closedBall 0 2)) (Ξ ∪ O) := by
    rw [disjoint_left]
    rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩ h
    refine hτ_off _ _ (hnorm1 _ (hρgm hx)) (mem_closedBall_zero_iff.1 hy) ?_
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr h.1
  have hA1 : ∀ x ∈ CubeBd (k + 1), A (x, 1) = τ₁ (x, 0) := fun x hx => by
    show ũ x = τ (ρg x, 0)
    rw [hτ, Final.tube_core hLM (hρgm hx), hDu, ← hρfe _ (hρgm hx), hfg x hx]
  -- (E4) the killing annulus
  have hq'0 : 0 < D.q' := by
    show 0 < n i + s - (s + c) - k
    omega
  have : Nonempty (Fin D.q') := ⟨⟨0, hq'0⟩⟩
  set y₁ : Fin D.q' → ℝ := fun _ => 3 / 2 with hy₁def
  have hy₁ : ‖y₁‖ = 3 / 2 := by
    rw [hy₁def, pi_norm_const, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  obtain ⟨A', hA'_pl, hA'_inj, hA'0', hA'1', hA'img, hA'av⟩ :=
    Final.killAnnulus_of_clauses hLM hA_pl hA_inj hε0 hε4 hR1 hR2 hρgm hρfe hfg
  have hA'0 : ∀ x ∈ CubeBd (k + 1), A' (x, 0) = u x := fun x hx => by
    rw [hA'0' x hx, hA0 x hx]
  have hA'1 : ∀ x ∈ CubeBd (k + 1), A' (x, 1) = τ₁ (x, y₁) := fun x hx => hA'1' x hx
  have hA'maps : MapsTo A' (CubeBd (k + 1) ×ˢ Icc 0 1) (S.M i ∩ ball 0 1) := fun p hp => by
    obtain ⟨p', hp', he⟩ := hA'img p hp
    rw [he]; exact hA_maps hp'
  have hA'disj : Disjoint (A' '' (CubeBd (k + 1) ×ˢ Icc 0 1))
      (τ₁ '' (CubeBd (k + 1) ×ˢ ball 0 (3 / 2))) := by
    rw [disjoint_left]
    rintro _ ⟨p, hp, rfl⟩ ⟨⟨x, y⟩, ⟨hx, hy⟩, he⟩
    exact hA'av p hp (ρg x) (hρgm hx) y hy he.symm
  have hA'off : A' '' (CubeBd (k + 1) ×ˢ Icc 0 1) ∩ (Ξ ∪ O) ⊆ u '' CubeBd (k + 1) := by
    rintro _ ⟨⟨p, hp, rfl⟩, h⟩
    obtain ⟨p', hp', he⟩ := hA'img p hp
    rw [he] at h ⊢
    exact hA_off ⟨mem_image_of_mem _ hp', h⟩
  -- the twisted annulus and the killing disc
  set A₂ : (Fin (k + 1) → ℝ) × ℝ → Fin s → ℝ := fun p => A' (ρf p.1, p.2) with hA₂
  have hA₂dom : MapsTo (Prod.map ρf id) (CubeBd (k + 1) ×ˢ Icc (0 : ℝ) 1)
      (CubeBd (k + 1) ×ˢ Icc (0 : ℝ) 1) := fun p hp => ⟨hρfm hp.1, hp.2⟩
  have hA'M : ∀ p ∈ CubeBd (k + 1) ×ˢ Icc (0 : ℝ) 1, A' p ∈ S.M i ∩ ball 0 1 := fun p hp =>
    hA'maps hp
  have hA'avoid : ∀ p ∈ CubeBd (k + 1) ×ˢ Icc (0 : ℝ) 1, ∀ x ∈ CubeBd (k + 1),
      ∀ y ∈ ball (0 : Fin D.q' → ℝ) (3 / 2), A' p ≠ τ (x, y) := by
    intro p hp x hx y hy he
    have hτx : τ (x, y) = τ₁ (ρf x, y) := by
      show τ (x, y) = τ (ρg (ρf x), y)
      rw [hgf x hx]
    rw [hτx] at he
    exact disjoint_left.1 hA'disj (mem_image_of_mem _ hp)
      ⟨(ρf x, y), ⟨hρfm hx, hy⟩, he.symm⟩
  have H : KillDisc.Hyp (u ∘ ρf) τ A₂ y₁ := by
    refine ⟨hy₁, (Final.tube_pl hLM).mono (prod_mono (closedBall_subset_closedBall
      (by norm_num)) subset_rfl), (Final.tube_inj hLM).mono (prod_mono
      (closedBall_subset_closedBall (by norm_num)) subset_rfl), ?_, ?_, ?_, ?_, ?_⟩
    · refine TauCeti.IsPLOn.isPiecewiseAffineOn_of_isCompact_of_finiteDimensional ?_
        ((isCompact_sphere _ _).prod isCompact_Icc)
      exact (hA'_pl.isPLOn.comp (hρf.prodMap (isPLOn_id _)) hA₂dom).congr fun p _ => rfl
    · rintro ⟨x, t⟩ hp ⟨x', t'⟩ hp' he
      have := hA'_inj (hA₂dom hp) (hA₂dom hp') he
      simp only [Prod.map, id, Prod.mk.injEq] at this
      rw [← hgf x hp.1, ← hgf x' hp'.1, this.1, this.2]
    · intro x hx
      show A' (ρf x, 0) = u (ρf x)
      exact hA'0 _ (hρfm hx)
    · intro x hx
      show A' (ρf x, 1) = τ (x, y₁)
      rw [hA'1 _ (hρfm hx)]
      show τ (ρg (ρf x), y₁) = τ (x, y₁)
      rw [hgf x hx]
    · intro p hp x hx y hy he
      have hp' := hA₂dom hp
      by_cases hx1 : ‖x‖ = 1
      · exact hA'avoid _ hp' x (mem_sphere_zero_iff_norm.2 hx1) y (mem_ball_zero_iff.2 hy) he
      · have hM := (hA'M _ hp').1
        have he' : A' (Prod.map ρf id p) = τ (x, y) := he
        rw [he', hτ_M _ _ (by linarith [mem_closedBall_zero_iff.1 hx]) (by linarith)] at hM
        exact hx1 hM
  obtain ⟨Dk, hDk_pl, hDk_inj, hDk_bd, hDk_mem⟩ := KillDisc.exists_killDisc H
  obtain ⟨R, hR_pl, hR_inj, hR_maps, hR_eq⟩ := KillDisc.exists_cubeExt hρg
    (fun x hx x' hx' he => by rw [← hfg x hx, ← hfg x' hx', he]) hρgm
  -- the points of the disc
  have hpts : ∀ x ∈ Cube (k + 1),
      (∃ p ∈ CubeBd (k + 1) ×ˢ Icc (0 : ℝ) 1, Dk (R x) = A' p) ∨
      ∃ x' : Fin (k + 1) → ℝ, ∃ y : Fin D.q' → ℝ, ‖x'‖ ≤ 1 ∧ ‖y‖ ≤ 2 ∧
        ((‖x'‖ = 1 ∧ 1 ≤ ‖y‖) ∨ (‖x'‖ ≤ 1 ∧ ‖y‖ = 1)) ∧ Dk (R x) = τ (x', y) := by
    intro x hx
    rcases hDk_mem _ (hR_maps hx) with ⟨p, hp, he⟩ | ⟨x', hx', y, hy, hc', he⟩
    · exact Or.inl ⟨_, hA₂dom hp, he⟩
    · have hx'1 := mem_closedBall_zero_iff.1 hx'
      refine Or.inr ⟨x', y, hx'1, hy, ?_, he⟩
      rcases hc' with h | h
      · exact Or.inl h
      · exact Or.inr ⟨hx'1, h⟩
  refine ⟨S', Dk ∘ R, hb', hδ', hFj, hEq, hpairs, hΞ', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (hDk_pl.isPLOn.comp hR_pl hR_maps).isPiecewiseAffineOn_of_isCompact
      (isCompact_closedBall _ _)
  · exact hDk_inj.comp hR_inj hR_maps
  · intro x hx
    simp only [Function.comp_apply]
    rw [hR_eq hx, hDk_bd (hρgm hx), Function.comp_apply, hfg x hx]
  · intro x hx
    rcases hpts x hx with ⟨p, hp, he⟩ | ⟨x', y, hx', hy, hc', he⟩
    · simp only [Function.comp_apply]
      rw [he]
      refine ⟨(hS'M _).2 ?_, (hA'M p hp).2⟩
      rw [← hDM] at hA'M
      exact Final.mem_new_of_M hLM (hA'M p hp).1 (ball_subset_closedBall (hA'M p hp).2)
        fun x hx y hy h => hA'avoid p hp x hx y hy h
    · simp only [Function.comp_apply]
      rw [he]
      refine ⟨(hS'M _).2 (Or.inl ⟨_, ⟨Final.mpt_mem_Pstar hc', Final.mpt_mem_box
        (by linarith) hy⟩, Final.Θ_mpt hLM (by linarith) hy⟩), Final.tube_ball hLM
          (by linarith) hy⟩
  · ext q
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hqΞ⟩
      rcases hpts x hx with ⟨p, hp, he⟩ | ⟨x', y, hx', hy, -, he⟩
      · simp only [Function.comp_apply] at hqΞ ⊢
        rw [he] at hqΞ ⊢
        exact hA'off ⟨mem_image_of_mem _ hp, Or.inl hqΞ⟩
      · simp only [Function.comp_apply] at hqΞ
        rw [he] at hqΞ
        exact absurd (Or.inl hqΞ) (hτ_off _ _ (by linarith) hy)
    · rintro ⟨x, hx, rfl⟩
      refine ⟨⟨x, sphere_subset_closedBall hx, ?_⟩, hu_mem hx⟩
      simp only [Function.comp_apply]
      rw [hR_eq hx, hDk_bd (hρgm hx), Function.comp_apply, hfg x hx]
  · intro j hj q ⟨⟨x, hx, hxq⟩, hqj⟩
    rw [hS'Mj j hj] at hqj
    rcases hpts x hx with ⟨p, hp, he⟩ | ⟨x', y, hx', hy, -, he⟩
    · simp only [Function.comp_apply] at hxq
      rw [he] at hxq
      subst hxq
      have hO' : A' p ∈ O := ⟨mem_iUnion₂.2 ⟨j, hj, hqj⟩, (hA'M p hp).2⟩
      obtain ⟨x'', hx'', hx''e⟩ := hA'off ⟨mem_image_of_mem _ hp, Or.inr hO'⟩
      have hqΞ : A' p ∈ Ξ := by rw [← hx''e]; exact hu_mem hx''
      exact hΞZ j hj ⟨hqΞ, hqj⟩
    · simp only [Function.comp_apply] at hxq
      rw [he] at hxq
      subst hxq
      exact absurd (Or.inr (mem_iUnion₂.2 ⟨j, hj, hqj⟩)) (hτ_off _ _ (by linarith) hy)

end TopComb.MW.LinearFrame
