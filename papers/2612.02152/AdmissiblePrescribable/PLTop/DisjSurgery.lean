module

public import AdmissiblePrescribable.PLTop.DisjLocal
public import AdmissiblePrescribable.PLTop.DisjNbhd
public import AdmissiblePrescribable.PLTop.GPRefine
public import AdmissiblePrescribable.PLTop.Surgery.Statement
public import AdmissiblePrescribable.PLGen.C5

@[expose] public section

/-!
# The surgery of a middle step (Thm 6.1, steps `1 ≤ i ≤ r - 2`)

For a step set-up `S` with radii `L` and probes, `exists_surg` chooses the regular neighbourhood
`U = {h ≤ 0}` of the disk (C3(b), `exists_regNbhd`; the probes are used only there) inside the thin
neighbourhoods of `S` for the radius `ρ₁`, and applies the surgery lemma C1♭ (`SurgeryCone`) to
* `F = g ∘ Tp` on `b_F = {u ∈ I | h (F u) ≤ 0}` and `G = δ ∘ Tm` on `b_G`: affine on the
  `ρ₂`-balls around `X`, `Y` (`Loc`), meeting over `U` only within `ρ₁ < ρ₂` of them
  (`thin_meet`), with the Whitney circle of the axis segments spanning the cone
  `StepPre.circle_meet` and leaving `X`, `Y` off the other sheet (`StepPre.dir_pX`, …);
* the background: the faces of `K`, `Z = g`, `W = |K| \ Tp(b_F)` (`gpRel_of_gpOn`);
* `Q = ((X + V_X) ∩ B̄(X, ρ₁) ∩ U) ∪ ((Y + V_Y) ∩ B̄(Y, ρ₁) ∩ U)`.

C1♭ gives general position only on a polyhedron `P` (clause 3♭). The use-site adapter `exists_adapt`
perturbs the new map by C5 (`gpApproxRelInput`) off the points it maps into `G(b_G) ∪ Q`, which
gives general position relative to the faces of `K` on the fixed part `{max (h ∘ g) cut ≥ 0}` of the
extension (`Surg.F'_rel`), as `DisjExtend` needs.

The result `Surg S ρ₁` records `h`, the thinness at `U`, the new map `F'` on `b_F`, and the new
ball `δ'` with its sheets and signs (the signs by `exists_sheetSign_merge`, `sheetSign_comp`,
`intOr_eq_one_or` and clause 4 of C1♭).
-/

noncomputable section

open Set Filter Topology Module Finset

namespace AdmissiblePrescribable

namespace DisjData

namespace StepPre

variable {r d : ℕ} {D : DisjData r d} {i : ℕ} {hi : i + 1 < r}
  {g : (Fin (D.N + 1) → ℝ) → Fin d → ℝ} {δ : (Fin (D.qq i) → ℝ) → Fin d → ℝ}
  {wX wY : Fin (D.qq i) → ℝ} {AX AY : (Fin (D.qq i) → ℝ) →ᵃ[ℝ] Fin d → ℝ}
  (S : D.StepPre i hi g δ wX wY AX AY)

/-- The output of the surgery of a middle step (see the module docstring). -/
structure Surg (ρ₁ : ℝ) where
  /-- The regular neighbourhood `U = {h ≤ 0}`. -/
  h : (Fin d → ℝ) → ℝ
  h_pl : TauCeti.IsPiecewiseAffineOn h univ
  U_ball : IsPLBall d {z | h z ≤ 0}
  U_int : interior {z | h z ≤ 0} = {z | h z < 0}
  disk_sub : S.disk ⊆ {z | h z < 0}
  bF : IsSubBall h S.F
  bG : IsSubBall h S.G
  /-- Thinness at `U`. -/
  thin_space : ∀ p ∈ D.K.space, h (g p) ≤ 0 →
    (∃ j : Fin r, (j : ℕ) ≤ i + 1 ∧ p ∈ upCone (D.σ j)) ∨ (∃ l, p ∈ S.ball l) ∨
      dist (g p) D.X < ρ₁ ∨ dist (g p) D.Y < ρ₁
  thin_face : ∀ p ∈ face (D.σ ⟨i + 1, hi⟩), h (g p) ≤ 0 →
    p ∈ S.Tp '' interior (unitCube _) ∨ ∃ l, p ∈ S.ball l
  thin_coin : ∀ ν, IsCell D.K D.dd ((r - 1) * d) ν → ∀ x ∈ interPts g ν, ∀ k,
    h (g (x k)) ≤ 0 → g (x k) = D.X ∨ g (x k) = D.Y
  /-- The new map on `b_F` (C1♭ clauses 1, 3♭ with C5, 6). -/
  F' : (Fin (#(D.σ ⟨i + 1, hi⟩) - 1) → ℝ) → Fin d → ℝ
  F'_pl : TauCeti.IsPiecewiseAffineOn F' {u | u ∈ unitCube _ ∧ h (S.F u) ≤ 0}
  F'_frontier : ∀ u ∈ unitCube _, h (S.F u) = 0 → F' u = S.F u
  F'_X : ∀ᶠ u in 𝓝 S.uXp, F' u = S.F u
  F'_Y : ∀ᶠ u in 𝓝 S.uYp, F' u = S.F u
  F'_proper : IsProperInto F' {u | u ∈ unitCube _ ∧ h (S.F u) ≤ 0} {z | h z ≤ 0}
  /-- Relative general position on the fixed part `{max (h ∘ g) cut ≥ 0}` of the extension
  (C1♭ clause 3♭ and C5, `exists_adapt`). -/
  F'_rel : GPRel {u | u ∈ unitCube _ ∧ h (S.F u) ≤ 0} F'
    (fun ρ : D.K.faces => face (ρ : Finset (Fin (D.N + 1))))
    (fun ρ => #(ρ : Finset (Fin (D.N + 1))) - 1) g
    ((D.K.space \ S.Tp '' {u | u ∈ unitCube _ ∧ h (S.F u) ≤ 0}) ∩
      {p | 0 ≤ max (h (g p)) (S.cut p)})
  F'_Q_X : ∀ u ∈ unitCube _, h (S.F u) ≤ 0 →
    F' u ∈ AffineSubspace.mk' D.X (D.VX ⟨i + 1, hi⟩) → dist (F' u) D.X ≤ ρ₁ → F' u = D.X
  F'_Q_Y : ∀ u ∈ unitCube _, h (S.F u) ≤ 0 →
    F' u ∈ AffineSubspace.mk' D.Y (D.VY ⟨i + 1, hi⟩) → dist (F' u) D.Y ≤ ρ₁ → F' u = D.Y
  /-- The new ball (C1♭ clauses 2, 4, 5). -/
  δ' : (Fin (D.qq (i + 1)) → ℝ) → Fin d → ℝ
  wX' : Fin (D.qq (i + 1)) → ℝ
  wY' : Fin (D.qq (i + 1)) → ℝ
  AX' : (Fin (D.qq (i + 1)) → ℝ) →ᵃ[ℝ] Fin d → ℝ
  AY' : (Fin (D.qq (i + 1)) → ℝ) →ᵃ[ℝ] Fin d → ℝ
  δ'_pl : TauCeti.IsPiecewiseAffineOn δ' (unitCube (D.qq (i + 1)))
  δ'_inj : InjOn δ' (unitCube (D.qq (i + 1)))
  δ'_sub : δ' '' unitCube (D.qq (i + 1)) ⊆
    F' '' {u | u ∈ unitCube _ ∧ h (S.F u) ≤ 0} ∩ S.G '' {v | v ∈ unitCube _ ∧ h (S.G v) ≤ 0}
  δ'_int : δ' '' unitCube (D.qq (i + 1)) ⊆ {z | h z < 0}
  wX'_mem : wX' ∈ interior (unitCube (D.qq (i + 1)))
  wY'_mem : wY' ∈ interior (unitCube (D.qq (i + 1)))
  δ'_wX' : δ' wX' = D.X
  δ'_wY' : δ' wY' = D.Y
  aff_wX' : ∀ᶠ w in 𝓝 wX', δ' w = AX' w
  aff_wY' : ∀ᶠ w in 𝓝 wY', δ' w = AY' w
  clean : ∀ z ∈ δ' '' interior (unitCube (D.qq (i + 1))) \
      F' '' selfIntPts F' {u | u ∈ unitCube _ ∧ h (S.F u) ≤ 0},
    ∀ᶠ w in 𝓝 z, w ∈ F' '' {u | u ∈ unitCube _ ∧ h (S.F u) ≤ 0} ∩
      S.G '' {v | v ∈ unitCube _ ∧ h (S.G v) ≤ 0} → w ∈ δ' '' unitCube (D.qq (i + 1))
  sign_eq : D.sigX (i + 1) AX' = -D.sigY (i + 1) AY'
  sign_ne : D.sigX (i + 1) AX' ≠ 0

/-- A closed ball of `ℝ^n` for the sup metric is a convex polyhedron (a box). -/
private theorem isConvexPolyhedron_closedBall {n : ℕ} (x : Fin n → ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    TauCeti.IsConvexPolyhedron (Metric.closedBall x ρ) := by
  let e : Fin n ⊕ Fin n → (Fin n → ℝ) →ᴬ[ℝ] ℝ := Sum.elim
    (fun j => (ContinuousLinearMap.proj j).toContinuousAffineMap -
      ContinuousAffineMap.const ℝ (Fin n → ℝ) (x j + ρ))
    (fun j => ContinuousAffineMap.const ℝ (Fin n → ℝ) (x j - ρ) -
      (ContinuousLinearMap.proj j).toContinuousAffineMap)
  convert TauCeti.isConvexPolyhedron_setOf_forall e using 1
  ext z
  simp only [Metric.mem_closedBall, dist_pi_le_iff hρ, Real.dist_eq, abs_le,
    neg_le_sub_iff_le_add, tsub_le_iff_right, Sum.forall, Sum.elim_inl,
    ContinuousAffineMap.coe_sub, ContinuousLinearMap.coe_toContinuousAffineMap,
    ContinuousAffineMap.coe_const, Pi.sub_apply, ContinuousLinearMap.proj_apply,
    Function.const_apply, zero_add, Sum.elim_inr, mem_ofPred_eq, e]
  exact ⟨fun h => ⟨fun j => by linarith [(h j).2], fun j => (h j).1⟩,
    fun h j => ⟨h.2 j, by linarith [h.1 j]⟩⟩

/-- An affine subspace of `ℝ^d` is a convex polyhedron: a fibre of a linear map whose kernel is
its direction. -/
private theorem isConvexPolyhedron_mk' (X : Fin d → ℝ) (V : Submodule ℝ (Fin d → ℝ)) :
    TauCeti.IsConvexPolyhedron (AffineSubspace.mk' X V : Set (Fin d → ℝ)) := by
  let T : (Fin d → ℝ) →ₗ[ℝ] Fin (finrank ℝ ((Fin d → ℝ) ⧸ V)) → ℝ :=
    (Module.finBasis ℝ ((Fin d → ℝ) ⧸ V)).equivFun.toLinearMap ∘ₗ V.mkQ
  have hker : LinearMap.ker T = V := by
    rw [LinearEquiv.ker_comp, Submodule.ker_mkQ]
  convert (isConvexPolyhedron_closedBall (T X) le_rfl).preimage
    (LinearMap.toContinuousLinearMap T).toContinuousAffineMap using 1
  ext z
  rw [SetLike.mem_coe, AffineSubspace.mem_mk', Metric.closedBall_zero, Set.mem_preimage,
    mem_singleton_iff]
  change z -ᵥ X ∈ V ↔ T z = T X
  rw [← sub_eq_zero, ← map_sub, ← LinearMap.mem_ker, hker, vsub_eq_sub]

/-- A linear endomorphism with positive determinant is bijective. -/
private theorem bijective_of_det_pos {n : ℕ} {T : (Fin n → ℝ) →ₗ[ℝ] Fin n → ℝ}
    (hT : 0 < LinearMap.det T) : Function.Bijective T :=
  (Module.End.isUnit_iff T).1 ((LinearMap.isUnit_iff_isUnit_det T).2 (isUnit_iff_ne_zero.2 hT.ne'))

/-- The sign of a positive determinant is `1`. -/
private theorem sdet_eq_one {n : ℕ} {T : (Fin n → ℝ) →ₗ[ℝ] Fin n → ℝ}
    (hT : 0 < LinearMap.det T) : sdet T = 1 := by
  rw [sdet, sign_pos hT]
  rfl

/-- An affine map that agrees, near an interior point of the cube, with a map injective on the
cube has injective linear part. -/
private theorem injective_linear_of_injOn {k : ℕ} {f : (Fin k → ℝ) → Fin d → ℝ}
    {A : (Fin k → ℝ) →ᵃ[ℝ] Fin d → ℝ} {w : Fin k → ℝ} (hf : InjOn f (unitCube k))
    (hw : w ∈ interior (unitCube k)) (hA : ∀ᶠ v in 𝓝 w, f v = A v) :
    Function.Injective A.linear := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  have hlim : Tendsto (fun t : ℝ => t • v + w) (𝓝 0) (𝓝 w) :=
    ((continuous_id.smul continuous_const).add continuous_const).tendsto' _ _ (by simp)
  have hI : ∀ᶠ v in 𝓝 w, v ∈ unitCube k := mem_interior_iff_mem_nhds.1 hw
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (hlim.eventually (hI.and hA))
  have ht : dist (ε / 2) 0 < ε := by
    rw [Real.dist_0_eq_abs, abs_of_pos (half_pos hε)]
    linarith
  obtain ⟨hmem, heq⟩ := hball ht
  have h1 : f ((ε / 2) • v + w) = f w := by
    rw [heq, hA.self_of_nhds, ← vadd_eq_add, AffineMap.map_vadd, map_smul, hv, smul_zero,
      zero_vadd]
  have h2 := hf hmem (interior_subset hw) h1
  rw [add_eq_right, smul_eq_zero] at h2
  exact h2.resolve_left (half_pos hε).ne'

/-- `drop (i + 1)` of the list of the `r` sheets starts with sheet `i + 1`. -/
private theorem drop_ofFn {α : Type*} (F : Fin r → α) (hi : i + 1 < r) :
    (List.ofFn F).drop (i + 1) = F ⟨i + 1, hi⟩ :: (List.ofFn F).drop (i + 1 + 1) := by
  rw [List.drop_eq_getElem_cons (by simpa using hi), List.getElem_ofFn]

section Sheets

variable {S}

/-- The sheet `A_F^X = J^X_{i+1} ∘ R⁺_X` has the range of `J^X_{i+1}`. -/
private theorem Loc.range_AFX (L : S.Loc) :
    LinearMap.range L.AFX.linear = LinearMap.range (D.JX ⟨i + 1, hi⟩).2 := by
  rw [L.AFX_lin]
  exact LinearMap.range_comp_of_range_eq_top _
    (LinearMap.range_eq_top.2 (bijective_of_det_pos S.det_RXp).2)

private theorem Loc.range_AFY (L : S.Loc) :
    LinearMap.range L.AFY.linear = LinearMap.range (D.JY ⟨i + 1, hi⟩).2 := by
  rw [L.AFY_lin]
  exact LinearMap.range_comp_of_range_eq_top _
    (LinearMap.range_eq_top.2 (bijective_of_det_pos S.det_RYp).2)

/-- The two sheets at `X` are transverse. -/
private theorem Loc.sup_X (L : S.Loc) (hδ : D.BallInv i g δ wX wY AX AY) :
    LinearMap.range L.AFX.linear ⊔ LinearMap.range L.AGX.linear = ⊤ := by
  rw [L.range_AFX, L.AGX_lin, LinearMap.range_comp_of_range_eq_top _
    (LinearMap.range_eq_top.2 (bijective_of_det_pos S.det_RXm).2), sup_comm]
  exact hδ.sup_X hi

private theorem Loc.sup_Y (L : S.Loc) (hδ : D.BallInv i g δ wX wY AX AY) :
    LinearMap.range L.AFY.linear ⊔ LinearMap.range L.AGY.linear = ⊤ := by
  rw [L.range_AFY, L.AGY_lin, LinearMap.range_comp_of_range_eq_top _
    (LinearMap.range_eq_top.2 (bijective_of_det_pos S.det_RYm).2), sup_comm]
  exact hδ.sup_Y hi

/-- The sign of the sheets `A_G^X, A_F^X, J^X_{i+2}, …` is the old sign at `X`. -/
theorem Loc.sheetSign_X (L : S.Loc) :
    sheetSign ((⟨D.qq i, L.AGX.linear⟩ : Block d) :: ⟨_, L.AFX.linear⟩ ::
      (List.ofFn D.JX).drop (i + 1 + 1)) = D.sigX i AX := by
  rw [L.AGX_lin, L.AFX_lin]
  refine (sheetSign_comp [] _ AX.linear S.RXm).trans ?_
  rw [sdet_eq_one S.det_RXm, one_mul]
  refine (sheetSign_comp (n := #(D.σ ⟨i + 1, hi⟩) - 1) [⟨D.qq i, AX.linear⟩] _
    (D.JX ⟨i + 1, hi⟩).2 S.RXp).trans ?_
  rw [sdet_eq_one S.det_RXp, one_mul, sigX, drop_ofFn D.JX hi]
  rfl

theorem Loc.sheetSign_Y (L : S.Loc) :
    sheetSign ((⟨D.qq i, L.AGY.linear⟩ : Block d) :: ⟨_, L.AFY.linear⟩ ::
      (List.ofFn D.JY).drop (i + 1 + 1)) = D.sigY i AY := by
  rw [L.AGY_lin, L.AFY_lin]
  refine (sheetSign_comp [] _ AY.linear S.RYm).trans ?_
  rw [sdet_eq_one S.det_RYm, one_mul]
  refine (sheetSign_comp (n := #(D.σ ⟨i + 1, hi⟩) - 1) [⟨D.qq i, AY.linear⟩] _
    (D.JY ⟨i + 1, hi⟩).2 S.RYp).trans ?_
  rw [sdet_eq_one S.det_RYp, one_mul, sigY, drop_ofFn D.JY hi]
  rfl

/-- **The signs of the new ball** (invariant 7), from clause 4 of C1♭: merging the sheets at `X`
(`exists_sheetSign_merge`) multiplies the old sign by `intOr`, the same factor at `X` and `Y`. -/
private theorem Loc.sign_new (L : S.Loc) (hδ : D.BallInv i g δ wX wY AX AY)
    {AX' AY' : (Fin (D.qq (i + 1)) → ℝ) →ᵃ[ℝ] Fin d → ℝ}
    {αX αY : (Fin (D.qq (i + 1)) → ℝ) →ₗ[ℝ] Fin (#(D.σ ⟨i + 1, hi⟩) - 1) → ℝ}
    {βX βY : (Fin (D.qq (i + 1)) → ℝ) →ₗ[ℝ] Fin (D.qq i) → ℝ}
    (hXα : AX'.linear = L.AFX.linear ∘ₗ αX) (hXβ : AX'.linear = L.AGX.linear ∘ₗ βX)
    (hYα : AY'.linear = L.AFY.linear ∘ₗ αY) (hYβ : AY'.linear = L.AGY.linear ∘ₗ βY)
    (hor : intOr L.AFX.linear L.AGX.linear αX βX = intOr L.AFY.linear L.AGY.linear αY βY)
    (hinj : Function.Injective AX'.linear) :
    D.sigX (i + 1) AX' = -D.sigY (i + 1) AY' ∧ D.sigX (i + 1) AX' ≠ 0 := by
  have hk : D.qq (i + 1) + d = D.qq i + (#(D.σ ⟨i + 1, hi⟩) - 1) := by
    have h1 := D.qq_succ i hi
    have h2 := D.card_σ ⟨i + 1, hi⟩
    omega
  obtain ⟨c, hc, hm⟩ := exists_sheetSign_merge (d := d) (#(D.σ ⟨i + 1, hi⟩) - 1) (D.qq i)
    (D.qq (i + 1)) (((List.ofFn D.JX).drop (i + 1 + 1)).map Sigma.fst)
  have hns : ((List.ofFn D.JY).drop (i + 1 + 1)).map Sigma.fst =
      ((List.ofFn D.JX).drop (i + 1 + 1)).map Sigma.fst := by
    rw [List.map_drop, List.map_drop, List.map_ofFn, List.map_ofFn]
    rfl
  have eX := hm L.AFX.linear L.AGX.linear αX βX _ rfl (hXα.symm.trans hXβ) (L.sup_X hδ) hk
  have eY := hm L.AFY.linear L.AGY.linear αY βY _ hns (hYα.symm.trans hYβ) (L.sup_Y hδ) hk
  rw [← hXα, L.sheetSign_X] at eX
  rw [← hYα, L.sheetSign_Y, ← hor] at eY
  change D.sigX i AX * _ = c * D.sigX (i + 1) AX' at eX
  change D.sigY i AY * _ = c * D.sigY (i + 1) AY' at eY
  have hι := intOr_eq_one_or (hXα.symm.trans hXβ) (L.sup_X hδ) hk (hXα ▸ hinj)
  have h1 := hδ.sign_eq
  have h2 := hδ.sign_ne
  rcases hc with rfl | rfl <;> rcases hι with h | h <;> rw [h] at eX eY <;> constructor <;> omega

/-- Two subspaces of `ℝ^d` meet in dimension at least `dim A + dim B - d`. -/
private theorem finrank_inf_add_ge (A B : Submodule ℝ (Fin d → ℝ)) :
    (finrank ℝ A : ℤ) + finrank ℝ B ≤ finrank ℝ ↥(A ⊓ B) + d := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq A B
  have h2 := Submodule.finrank_le (A ⊔ B)
  rw [Module.finrank_fin_fun] at h2
  omega

/-- An intersection of `n ≥ 1` subspaces of `ℝ^d` has dimension at least
`∑ dim - (n - 1) d`. -/
private theorem finrank_inf_ge {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (V : ι → Submodule ℝ (Fin d → ℝ)) :
    ∑ l ∈ s, (finrank ℝ (V l) : ℤ) ≤ finrank ℝ ↥(s.inf V) + ((#s : ℤ) - 1) * d := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => rw [Finset.sum_singleton, Finset.inf_singleton, Finset.card_singleton]; simp
  | cons a s ha hs ih =>
    rw [Finset.sum_cons, Finset.inf_cons, Finset.card_cons]
    have := finrank_inf_add_ge (V a) (s.inf V)
    push_cast
    linarith

/-- An affine map whose values near `w₀` differ from its value at `w₀` by vectors of `V` has
its linear part in `V`. -/
private theorem linear_mem_of_eventually {k : ℕ} {A : (Fin k → ℝ) →ᵃ[ℝ] Fin d → ℝ}
    {w₀ : Fin k → ℝ} {V : Submodule ℝ (Fin d → ℝ)} (h : ∀ᶠ w in 𝓝 w₀, A w - A w₀ ∈ V)
    (v : Fin k → ℝ) : A.linear v ∈ V := by
  have hlim : Tendsto (fun t : ℝ => t • v + w₀) (𝓝[≠] 0) (𝓝 w₀) :=
    (((continuous_id.smul continuous_const).add continuous_const).tendsto' 0 w₀
      (by simp)).mono_left nhdsWithin_le_nhds
  obtain ⟨t, ht, ht0⟩ := ((hlim.eventually h).and self_mem_nhdsWithin).exists
  have he : A (t • v + w₀) - A w₀ = t • A.linear v := by
    rw [← vadd_eq_add, AffineMap.map_vadd, vadd_eq_add, add_sub_cancel_right, map_smul]
  rw [he] at ht
  simpa [smul_smul, inv_mul_cancel₀ (show t ≠ 0 from ht0)] using V.smul_mem t⁻¹ ht

/-- **The plane `V_X` of the next face lies in the ball's sheet at `X`**: `V_X(i+1) ≤ range A_X`.
The sheet `range A_X` lies in `range J^X_l` for `l ≤ i` (`Loc.sheet_X`), and both have dimension
`qᵢ`, since the `r` sheets are transverse with `∑ dᵢ = (r - 1) d`. -/
theorem Loc.VX_le (L : S.Loc) (hδ : D.BallInv i g δ wX wY AX AY) :
    D.VX ⟨i + 1, hi⟩ ≤ LinearMap.range AX.linear := by
  classical
  obtain ⟨c₀, hc₀, hcX, -⟩ := D.exists_sheetSign
  have hJ : ∀ j, Function.Injective (D.JX j).2 := fun j => sheetSign_ne_zero_injective
    (by rw [hcX]; rcases hc₀ with rfl | rfl <;> norm_num) (List.mem_ofFn.2 ⟨j, rfl⟩)
  have hJd : ∀ j, finrank ℝ (LinearMap.range (D.JX j).2) = D.dd j := fun j => by
    rw [LinearMap.finrank_range_of_inj (hJ j), Module.finrank_fin_fun]
    change #(D.σ j) - 1 = D.dd j
    rw [D.card_σ j, Nat.add_sub_cancel]
  set lo := univ.filter (fun j : Fin r => (j : ℕ) ≤ i)
  set hi' := univ.filter (fun j : Fin r => ¬ (j : ℕ) ≤ i)
  set V : Fin r → Submodule ℝ (Fin d → ℝ) := fun j => LinearMap.range (D.JX j).2
  -- the ball's sheet lies in the sheets `l ≤ i`
  have hAX0 : AX wX = D.X := hδ.aff_wX.self_of_nhds.symm.trans hδ.δ_wX
  have hsub : LinearMap.range AX.linear ≤ lo.inf V := by
    refine Finset.le_inf fun l hl => ?_
    rintro _ ⟨v, rfl⟩
    refine linear_mem_of_eventually (w₀ := wX) ?_ v
    have hc : ∀ᶠ w in 𝓝 wX, dist (AX w) D.X < L.ρ₂ := by
      have := (AX.continuous_of_finiteDimensional.tendsto wX).eventually
        (Metric.ball_mem_nhds (AX wX) (L.ρ₁_pos.trans L.ρ₁_lt))
      filter_upwards [this] with w hw
      rwa [hAX0] at hw
    filter_upwards [hδ.aff_wX, hc, mem_interior_iff_mem_nhds.1 hδ.wX_mem] with w hw hd hwI
    obtain ⟨p, hp, hgp⟩ := hδ.sub l (Finset.mem_filter.1 hl).2 ⟨w, hwI, rfl⟩
    have hs := L.sheet_X l p (openFace_subset_face _ hp) (by rw [hgp, hw]; exact hd)
    rw [AffineSubspace.mem_mk', hgp, hw, vsub_eq_sub] at hs
    rwa [hAX0]
  -- dimensions
  have hlo_hi : lo.inf V ⊓ hi'.inf V = ⊥ := by
    rw [eq_bot_iff]
    intro v hv
    rw [Submodule.mem_bot]
    refine D.range_JX_inter fun j => ?_
    by_cases hj : (j : ℕ) ≤ i
    · exact (Finset.inf_le (Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩) :
        lo.inf V ≤ V j) (Submodule.mem_inf.1 hv).1
    · exact (Finset.inf_le (Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩) :
        hi'.inf V ≤ V j) (Submodule.mem_inf.1 hv).2
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (lo.inf V) (hi'.inf V)
  rw [hlo_hi, finrank_bot, add_zero] at h1
  have h2 := Submodule.finrank_le (lo.inf V ⊔ hi'.inf V)
  rw [Module.finrank_fin_fun] at h2
  have hne : hi'.Nonempty := ⟨⟨i + 1, hi⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp⟩⟩
  have h3 := finrank_inf_ge hi' hne V
  simp only [V, hJd] at h3
  have hcard : #hi' = r - 1 - i := by
    have : hi' = Finset.Ioi ⟨i, by omega⟩ := by
      ext j
      simp [hi', Fin.lt_def]
    rw [this, Fin.card_Ioi]
  have hsplit : ∑ j ∈ lo, D.dd j + ∑ j ∈ hi', D.dd j = (r - 1) * d := by
    rw [Finset.sum_filter_add_sum_filter_not, D.sum_eq]
  have hA : finrank ℝ (LinearMap.range AX.linear) = D.qq i := by
    rw [LinearMap.finrank_range_of_inj hδ.injective_X, Module.finrank_fin_fun]
  have hqq : D.qq i = ∑ j ∈ lo, D.dd j - i * d := rfl
  have hle : finrank ℝ ↥(lo.inf V) ≤ finrank ℝ (LinearMap.range AX.linear) := by
    rw [hA, hqq]
    rw [hcard, ← Nat.cast_sum] at h3
    have hc' : ((r - 1 - i : ℕ) : ℤ) = (r : ℤ) - 1 - i := by omega
    have hr1 : ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 := by omega
    rw [hc'] at h3
    have hs' : ((∑ j ∈ lo, D.dd j : ℕ) : ℤ) + ((∑ j ∈ hi', D.dd j : ℕ) : ℤ) =
        ((r : ℤ) - 1) * d := by
      rw [← hr1]
      exact_mod_cast hsplit
    have hFF : (finrank ℝ ↥(lo.inf V) : ℤ) + finrank ℝ ↥(hi'.inf V) ≤ d := by
      exact_mod_cast h1 ▸ h2
    have hfin : (finrank ℝ ↥(lo.inf V) : ℤ) + i * d ≤ ((∑ j ∈ lo, D.dd j : ℕ) : ℤ) := by
      simp only [V] at hFF
      nlinarith
    have : finrank ℝ ↥(lo.inf V) + i * d ≤ ∑ j ∈ lo, D.dd j := by exact_mod_cast hfin
    omega
  have heq := Submodule.eq_of_le_of_finrank_le hsub hle
  -- `V_X(i+1)` lies in the sheets `l ≤ i`
  refine le_trans (Finset.le_inf fun l hl => ?_) heq.ge
  refine (iInf₂_le l fun h => ?_ : D.VX ⟨i + 1, hi⟩ ≤ LinearMap.range (D.JX l).2)
  rw [h] at hl
  simp [lo] at hl

/-- `Loc.VX_le` at `Y`: `V_Y(i+1) ≤ range A_Y`. -/
theorem Loc.VY_le (L : S.Loc) (hδ : D.BallInv i g δ wX wY AX AY) :
    D.VY ⟨i + 1, hi⟩ ≤ LinearMap.range AY.linear := by
  classical
  obtain ⟨c₀, hc₀, -, hcY⟩ := D.exists_sheetSign
  have hJ : ∀ j, Function.Injective (D.JY j).2 := fun j => sheetSign_ne_zero_injective
    (by rw [hcY]; rcases hc₀ with rfl | rfl <;> norm_num) (List.mem_ofFn.2 ⟨j, rfl⟩)
  have hJd : ∀ j, finrank ℝ (LinearMap.range (D.JY j).2) = D.dd j := fun j => by
    rw [LinearMap.finrank_range_of_inj (hJ j), Module.finrank_fin_fun]
    change #(D.σ j) - 1 = D.dd j
    rw [D.card_σ j, Nat.add_sub_cancel]
  set lo := univ.filter (fun j : Fin r => (j : ℕ) ≤ i)
  set hi' := univ.filter (fun j : Fin r => ¬ (j : ℕ) ≤ i)
  set V : Fin r → Submodule ℝ (Fin d → ℝ) := fun j => LinearMap.range (D.JY j).2
  -- the ball's sheet lies in the sheets `l ≤ i`
  have hAY0 : AY wY = D.Y := hδ.aff_wY.self_of_nhds.symm.trans hδ.δ_wY
  have hsub : LinearMap.range AY.linear ≤ lo.inf V := by
    refine Finset.le_inf fun l hl => ?_
    rintro _ ⟨v, rfl⟩
    refine linear_mem_of_eventually (w₀ := wY) ?_ v
    have hc : ∀ᶠ w in 𝓝 wY, dist (AY w) D.Y < L.ρ₂ := by
      have := (AY.continuous_of_finiteDimensional.tendsto wY).eventually
        (Metric.ball_mem_nhds (AY wY) (L.ρ₁_pos.trans L.ρ₁_lt))
      filter_upwards [this] with w hw
      rwa [hAY0] at hw
    filter_upwards [hδ.aff_wY, hc, mem_interior_iff_mem_nhds.1 hδ.wY_mem] with w hw hd hwI
    obtain ⟨p, hp, hgp⟩ := hδ.sub l (Finset.mem_filter.1 hl).2 ⟨w, hwI, rfl⟩
    have hs := L.sheet_Y l p (openFace_subset_face _ hp) (by rw [hgp, hw]; exact hd)
    rw [AffineSubspace.mem_mk', hgp, hw, vsub_eq_sub] at hs
    rwa [hAY0]
  -- dimensions
  have hlo_hi : lo.inf V ⊓ hi'.inf V = ⊥ := by
    rw [eq_bot_iff]
    intro v hv
    rw [Submodule.mem_bot]
    refine D.range_JY_inter fun j => ?_
    by_cases hj : (j : ℕ) ≤ i
    · exact (Finset.inf_le (Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩) :
        lo.inf V ≤ V j) (Submodule.mem_inf.1 hv).1
    · exact (Finset.inf_le (Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩) :
        hi'.inf V ≤ V j) (Submodule.mem_inf.1 hv).2
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (lo.inf V) (hi'.inf V)
  rw [hlo_hi, finrank_bot, add_zero] at h1
  have h2 := Submodule.finrank_le (lo.inf V ⊔ hi'.inf V)
  rw [Module.finrank_fin_fun] at h2
  have hne : hi'.Nonempty := ⟨⟨i + 1, hi⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp⟩⟩
  have h3 := finrank_inf_ge hi' hne V
  simp only [V, hJd] at h3
  have hcard : #hi' = r - 1 - i := by
    have : hi' = Finset.Ioi ⟨i, by omega⟩ := by
      ext j
      simp [hi', Fin.lt_def]
    rw [this, Fin.card_Ioi]
  have hsplit : ∑ j ∈ lo, D.dd j + ∑ j ∈ hi', D.dd j = (r - 1) * d := by
    rw [Finset.sum_filter_add_sum_filter_not, D.sum_eq]
  have hA : finrank ℝ (LinearMap.range AY.linear) = D.qq i := by
    rw [LinearMap.finrank_range_of_inj hδ.injective_Y, Module.finrank_fin_fun]
  have hqq : D.qq i = ∑ j ∈ lo, D.dd j - i * d := rfl
  have hle : finrank ℝ ↥(lo.inf V) ≤ finrank ℝ (LinearMap.range AY.linear) := by
    rw [hA, hqq]
    rw [hcard, ← Nat.cast_sum] at h3
    have hc' : ((r - 1 - i : ℕ) : ℤ) = (r : ℤ) - 1 - i := by omega
    have hr1 : ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 := by omega
    rw [hc'] at h3
    have hs' : ((∑ j ∈ lo, D.dd j : ℕ) : ℤ) + ((∑ j ∈ hi', D.dd j : ℕ) : ℤ) =
        ((r : ℤ) - 1) * d := by
      rw [← hr1]
      exact_mod_cast hsplit
    have hFF : (finrank ℝ ↥(lo.inf V) : ℤ) + finrank ℝ ↥(hi'.inf V) ≤ d := by
      exact_mod_cast h1 ▸ h2
    have hfin : (finrank ℝ ↥(lo.inf V) : ℤ) + i * d ≤ ((∑ j ∈ lo, D.dd j : ℕ) : ℤ) := by
      simp only [V] at hFF
      nlinarith
    have : finrank ℝ ↥(lo.inf V) + i * d ≤ ∑ j ∈ lo, D.dd j := by exact_mod_cast hfin
    omega
  have heq := Submodule.eq_of_le_of_finrank_le hsub hle
  -- `V_X(i+1)` lies in the sheets `l ≤ i`
  refine le_trans (Finset.le_inf fun l hl => ?_) heq.ge
  refine (iInf₂_le l fun h => ?_ : D.VY ⟨i + 1, hi⟩ ≤ LinearMap.range (D.JY l).2)
  rw [h] at hl
  simp [lo] at hl

end Sheets

/-- **The use-site adapter of C1♭**: C5 before C4′.

Let `F'` on `b_F = {u ∈ I | h (F u) ≤ 0}` satisfy clause 1 (sublevel form) and clause 3♭ of
`SurgeryCone`: `F'` is in general position relative to the faces of `K` on `P`, and
`b_F ⊆ P ∪ K_O` for a compact `K_O ⊆ {h ∘ F < 0}` whose image misses a closed set `Ω`. Then a
C5-perturbation `F''` of `F'` (`gpApproxRelInput`, on cells refining the faces of `K` on the fixed
part `{φ ≥ 0}`, `φ = max (h ∘ g) cut`):
* is PL on `b_F`, and equals `F'` where `F'` hits `Ω`, on the frontier of `b_F`, and near the
  points of `int b_F` that `F'` maps into `Ω`;
* where it differs from `F'`, it maps off `Ω` and into `{h < 0}`;
* is in general position relative to the faces of `K` on the fixed part
  `(|K| \ Tp(b_F)) ∩ {φ ≥ 0}` (all that `DisjExtend` uses). -/
theorem exists_adapt (hg : D.StepInv i g) {h : (Fin d → ℝ) → ℝ}
    (hPL : TauCeti.IsPiecewiseAffineOn h univ) (hbF : IsSubBall h S.F)
    {F' : (Fin (#(D.σ ⟨i + 1, hi⟩) - 1) → ℝ) → Fin d → ℝ}
    (hF'pl : TauCeti.IsPiecewiseAffineOn F' {u | u ∈ unitCube _ ∧ h (S.F u) ≤ 0})
    (hF'fr : ∀ u ∈ unitCube _, h (S.F u) = 0 → F' u = S.F u)
    (hF'lt : ∀ u ∈ unitCube _, h (S.F u) ≤ 0 → h (F' u) ≤ 0 ∧ (h (F' u) < 0 ↔ h (S.F u) < 0))
    {P KO : Set (Fin (#(D.σ ⟨i + 1, hi⟩) - 1) → ℝ)} (hKO : IsCompact KO)
    (hKOsub : KO ⊆ {u | u ∈ interior (unitCube _) ∧ h (S.F u) < 0})
    (hPKO : ∀ u ∈ unitCube _, h (S.F u) ≤ 0 → u ∈ P ∨ u ∈ KO)
    (hrel : GPRel P F' (fun ρ : D.K.faces => face (ρ : Finset (Fin (D.N + 1))))
      (fun ρ => #(ρ : Finset (Fin (D.N + 1))) - 1) g
      (D.K.space \ S.Tp '' {u | u ∈ unitCube _ ∧ h (S.F u) ≤ 0}))
    {Ω : Set (Fin d → ℝ)} (hΩ : IsClosed Ω) (hKOΩ : ∀ u ∈ KO, F' u ∉ Ω) :
    ∃ F'' : (Fin (#(D.σ ⟨i + 1, hi⟩) - 1) → ℝ) → Fin d → ℝ,
      TauCeti.IsPiecewiseAffineOn F'' {u | u ∈ unitCube _ ∧ h (S.F u) ≤ 0} ∧
      (∀ u ∈ unitCube _, h (S.F u) ≤ 0 → (F' u ∈ Ω ∨ h (S.F u) = 0) → F'' u = F' u) ∧
      (∀ u ∈ unitCube _, h (S.F u) ≤ 0 → F'' u ≠ F' u →
        F'' u ∉ Ω ∧ h (F'' u) < 0 ∧ h (S.F u) < 0) ∧
      (∀ u₀ ∈ unitCube _, h (S.F u₀) < 0 → F' u₀ ∈ Ω → ∀ᶠ u in 𝓝 u₀, F'' u = F' u) ∧
      GPRel {u | u ∈ unitCube _ ∧ h (S.F u) ≤ 0} F''
        (fun ρ : D.K.faces => face (ρ : Finset (Fin (D.N + 1))))
        (fun ρ => #(ρ : Finset (Fin (D.N + 1))) - 1) g
        ((D.K.space \ S.Tp '' {u | u ∈ unitCube _ ∧ h (S.F u) ≤ 0}) ∩
          {p | 0 ≤ max (h (g p)) (S.cut p)}) := by
  classical
  set bF : Set (Fin (#(D.σ ⟨i + 1, hi⟩) - 1) → ℝ) := {u | u ∈ unitCube _ ∧ h (S.F u) ≤ 0}
    with hbF_def
  have hσK : D.σ ⟨i + 1, hi⟩ ∈ D.K.faces := D.exact.1 _
  have hKpoly := isPolyhedron_space D.K
  have hgpl : TauCeti.IsPiecewiseAffineOn g D.K.space := hg.gp.1.isPiecewiseAffineOn
  have hTpinj : Function.Injective S.Tp := Function.LeftInverse.injective S.Tpinv_Tp
  have hTp_face : ∀ u ∈ unitCube _, S.Tp u ∈ face (D.σ ⟨i + 1, hi⟩) := fun u hu =>
    openFace_subset_face _ (S.Tp_sub ⟨u, hu, rfl⟩)
  have hTp_K : ∀ u ∈ unitCube _, S.Tp u ∈ D.K.space := fun u hu =>
    face_subset_space hσK (hTp_face u hu)
  have hhc : Continuous h := continuousOn_univ.1 hPL.continuousOn
  have hF'c : ContinuousOn F' bF := hF'pl.continuousOn
  have hKObF : KO ⊆ bF := fun u hu => ⟨interior_subset (hKOsub hu).1, (hKOsub hu).2.le⟩
  -- the margin: a closed `η₂`-neighbourhood of `F'(K_O)` inside `{h < 0} \ Ω`
  have hKOc : IsCompact (F' '' KO) := hKO.image_of_continuousOn (hF'c.mono hKObF)
  have hO₀ : IsOpen ({z | h z < 0} ∩ Ωᶜ) :=
    (isOpen_lt hhc continuous_const).inter hΩ.isOpen_compl
  have hKOO₀ : F' '' KO ⊆ {z | h z < 0} ∩ Ωᶜ := by
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨(hF'lt u (hKObF hu).1 (hKObF hu).2).2.2 (hKOsub hu).2, hKOΩ u hu⟩
  obtain ⟨η₂, hη₂, hthick⟩ := hKOc.exists_cthickening_subset_open hO₀ hKOO₀
  have hη : 0 < η₂ / 2 := half_pos hη₂
  have hOsafe : ∀ z ∈ Metric.thickening (η₂ / 2) (F' '' KO), ∀ z',
      dist z' z < η₂ / 2 → z' ∉ Ω ∧ h z' < 0 := by
    intro z hz z' hz'
    obtain ⟨w, hw, hzw⟩ := Metric.mem_thickening_iff.1 hz
    have : z' ∈ Metric.cthickening η₂ (F' '' KO) :=
      Metric.mem_cthickening_of_dist_le z' w η₂ _ hw (by
        linarith [dist_triangle z' z w])
    exact ⟨(hthick this).2, (hthick this).1⟩
  have hOsafe' : ∀ z ∈ Metric.thickening (η₂ / 2) (F' '' KO), z ∉ Ω ∧ h z < 0 :=
    fun z hz => hOsafe z hz z (by rw [dist_self]; exact hη)
  -- finitely many balls around `K_O` on which `F'` maps into the `η₂/2`-neighbourhood
  have hball : ∀ u ∈ KO, ∃ r > 0, ∀ v ∈ bF, v ∈ Metric.ball u r →
      F' v ∈ Metric.thickening (η₂ / 2) (F' '' KO) := by
    intro u hu
    have hFu : F' u ∈ Metric.thickening (η₂ / 2) (F' '' KO) :=
      Metric.self_subset_thickening hη _ ⟨u, hu, rfl⟩
    obtain ⟨r, hr, hsub⟩ := Metric.mem_nhdsWithin_iff.1
      ((hF'c u (hKObF hu)).preimage_mem_nhdsWithin (Metric.isOpen_thickening.mem_nhds hFu))
    exact ⟨r, hr, fun v hv hvb => hsub ⟨hvb, hv⟩⟩
  choose r hr hrO using hball
  obtain ⟨t, ht⟩ := hKO.elim_nhds_subcover' (fun u hu => Metric.ball u (r u hu))
    (fun u hu => Metric.ball_mem_nhds u (hr u hu))
  -- the part `A'` of `b_F` where `F''` will equal `F'`
  set A' : Set (Fin (#(D.σ ⟨i + 1, hi⟩) - 1) → ℝ) :=
    bF ∩ ⋂ x ∈ t, (Metric.ball (x : Fin (#(D.σ ⟨i + 1, hi⟩) - 1) → ℝ) (r x x.2))ᶜ with hA'_def
  have hA'b : A' ⊆ bF := inter_subset_left
  have hA'KO : ∀ u ∈ A', u ∉ KO := fun u hu hKu => by
    obtain ⟨x, hx, hux⟩ := mem_iUnion₂.1 (ht hKu)
    exact (mem_iInter₂.1 hu.2 x hx) hux
  have hnotA' : ∀ u ∈ bF, u ∉ A' → F' u ∈ Metric.thickening (η₂ / 2) (F' '' KO) := by
    intro u hu hA
    have : ∃ x ∈ t, u ∈ Metric.ball (x : Fin (#(D.σ ⟨i + 1, hi⟩) - 1) → ℝ) (r x x.2) := by
      by_contra hc
      exact hA ⟨hu, mem_iInter₂.2 fun x hx hux => hc ⟨x, hx, hux⟩⟩
    obtain ⟨x, -, hux⟩ := this
    exact hrO x x.2 u hu hux
  have hA'P : A' ⊆ P := fun u hu =>
    (hPKO u (hA'b hu).1 (hA'b hu).2).resolve_right (hA'KO u hu)
  have hbFpoly : IsPolyhedron bF := by
    have hcube : TauCeti.IsConvexPolyhedron (unitCube (#(D.σ ⟨i + 1, hi⟩) - 1)) := by
      rw [unitCube, ← pi_univ_Icc]
      exact TauCeti.isConvexPolyhedron_pi_Icc 0 1
    exact (isPolyhedron_of_isConvexPolyhedron hcube).inter_sublevel
      (hPL.comp (S.F_pl hg) (mapsTo_univ _ _)) 0
  have hA'poly : IsPolyhedron A' :=
    hbFpoly.inter (isPolyhedron_biInter t fun x _ => isPolyhedron_compl_ball _ (hr x x.2))
  have hA'fr : ∀ u ∈ bF, h (S.F u) = 0 → u ∈ A' := by
    intro u hu h0
    by_contra hA
    have h1 := (hOsafe' _ (hnotA' u hu hA)).2
    rw [hF'fr u hu.1 h0, h0] at h1
    exact lt_irrefl _ h1
  have hA'Ω : ∀ u ∈ bF, F' u ∈ Ω → u ∈ A' := by
    intro u hu hΩu
    by_contra hA
    exact (hOsafe' _ (hnotA' u hu hA)).1 hΩu
  -- the function `φ = max (h ∘ g) cut` and the map `h_ext`
  set φ : (Fin (D.N + 1) → ℝ) → ℝ := fun p => max (h (g p)) (S.cut p) with hφ_def
  have hφpl : TauCeti.IsPiecewiseAffineOn φ D.K.space :=
    (hPL.comp hgpl (mapsTo_univ _ _)).max (S.cut_pl.mono (subset_univ _))
  have hcut_lt : ∀ u ∈ bF, S.cut (S.Tp u) < 0 := fun u hu =>
    (S.cut_face_lt _ (hTp_face u hu.1)).2 ⟨u, hbF.2.1 hu, rfl⟩
  have hTeq : S.Tp '' bF = face (D.σ ⟨i + 1, hi⟩) ∩ {p | φ p ≤ 0} := by
    ext p
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨hTp_face u hu.1, max_le hu.2 (hcut_lt u hu).le⟩
    · rintro ⟨hp, hφp⟩
      have hφp' : max (h (g p)) (S.cut p) ≤ 0 := hφp
      obtain ⟨u, hu, rfl⟩ := (S.cut_face_le p hp).1 (le_of_max_le_right hφp')
      exact ⟨u, ⟨hu, le_of_max_le_left hφp'⟩, rfl⟩
  have hF'eq : ∀ u ∈ bF, 0 ≤ φ (S.Tp u) → F' u = g (S.Tp u) := by
    intro u hu h0
    have h1 : 0 ≤ h (S.F u) := (le_max_iff.1 h0).resolve_right (not_le.2 (hcut_lt u hu))
    exact hF'fr u hu.1 (le_antisymm hu.2 h1)
  have hTpoly : IsPolyhedron (S.Tp '' bF) := by
    rw [hTeq]
    exact (isPolyhedron_of_isConvexPolyhedron (isConvexPolyhedron_face _)).inter_sublevel
      (hφpl.mono (face_subset_space hσK)) 0
  set hext : (Fin (D.N + 1) → ℝ) → Fin d → ℝ :=
    (S.Tp '' bF).piecewise (fun p => F' (S.Tpinv p)) g with hhext
  have hext_T : ∀ u ∈ bF, hext (S.Tp u) = F' u := fun u hu => by
    rw [hhext, Set.piecewise_eq_of_mem _ _ _ (mem_image_of_mem _ hu), S.Tpinv_Tp]
  have hext_g : ∀ p, p ∉ S.Tp '' bF → hext p = g p := fun p hp => by
    rw [hhext, Set.piecewise_eq_of_notMem _ _ _ hp]
  have hext_eq0 : ∀ p, 0 ≤ φ p → hext p = g p := by
    intro p h0
    by_cases hp : p ∈ S.Tp '' bF
    · obtain ⟨u, hu, rfl⟩ := hp
      rw [hext_T u hu]
      exact hF'eq u hu h0
    · exact hext_g p hp
  have hextpl : TauCeti.IsPiecewiseAffineOn hext (S.Tp '' bF ∪ D.K.space ∩ {p | 0 ≤ φ p}) := by
    have hF'T : TauCeti.IsPiecewiseAffineOn (fun p => F' (S.Tpinv p)) (S.Tp '' bF) :=
      hF'pl.comp (S.Tpinv_pl.mono (subset_univ _)) (by
        rintro _ ⟨u, hu, rfl⟩
        rw [S.Tpinv_Tp]
        exact hu)
    refine TauCeti.IsPiecewiseAffineOn.piecewise hTpoly (hKpoly.inter_superlevel hφpl 0) hF'T
      (hgpl.mono inter_subset_left) ?_
    rintro _ ⟨⟨u, hu, rfl⟩, -, h0⟩
    simp only [S.Tpinv_Tp]
    exact hF'eq u hu h0
  -- the cells: `σ_{i+1}`, and convex pieces of `ρ ∩ {φ ≥ 0}` for every face `ρ`
  have hdec : ∀ ρ : D.K.faces,
      IsPolyhedron (face (ρ : Finset (Fin (D.N + 1))) ∩ {p | 0 ≤ φ p}) := fun ρ =>
    (isPolyhedron_of_isConvexPolyhedron (isConvexPolyhedron_face _)).inter_superlevel
      (hφpl.mono (face_subset_space ρ.2)) 0
  choose m Cρ hCρ hCρeq using hdec
  let C₅ : Option (Σ ρ : D.K.faces, Fin (m ρ)) → Set (Fin (D.N + 1) → ℝ) := fun k =>
    Option.elim k (face (D.σ ⟨i + 1, hi⟩))
      (fun q => face (q.1 : Finset (Fin (D.N + 1))) ∩ Cρ q.1 q.2)
  let ρ₅ : Option (Σ ρ : D.K.faces, Fin (m ρ)) → D.K.faces := fun k =>
    Option.elim k ⟨D.σ ⟨i + 1, hi⟩, hσK⟩ (fun q => q.1)
  let n₅ : Option (Σ ρ : D.K.faces, Fin (m ρ)) → ℕ := fun k =>
    #((ρ₅ k : D.K.faces) : Finset (Fin (D.N + 1))) - 1
  have hC₅ρ : ∀ k, C₅ k ⊆ face ((ρ₅ k : D.K.faces) : Finset (Fin (D.N + 1))) := by
    rintro (_ | q)
    · exact subset_rfl
    · exact inter_subset_left
  have hcells : ∀ k, IsPolytopeLE (C₅ k) (n₅ k) := by
    rintro (_ | q)
    · exact isPolytopeLE_face (D.K.nonempty_of_mem _ hσK)
    · have hf := isPolytopeLE_face (D.K.nonempty_of_mem _ q.1.2)
      exact ⟨(isConvexPolyhedron_face _).inter (hCρ _ _),
        hf.2.1.inter_right (hCρ _ _).isClosed,
        (Submodule.finrank_mono (vectorSpan_mono ℝ inter_subset_left)).trans hf.2.2⟩
  have hU₅ : (⋃ k, C₅ k) ⊆ S.Tp '' bF ∪ D.K.space ∩ {p | 0 ≤ φ p} := by
    intro p hp
    obtain ⟨k, hk⟩ := mem_iUnion.1 hp
    rcases k with _ | q
    · by_cases h0 : φ p ≤ 0
      · exact Or.inl (hTeq ▸ ⟨hk, h0⟩)
      · exact Or.inr ⟨face_subset_space hσK hk, (not_le.1 h0).le⟩
    · have : p ∈ face (q.1 : Finset (Fin (D.N + 1))) ∩ {p | 0 ≤ φ p} := by
        rw [hCρeq q.1]
        exact mem_iUnion.2 ⟨q.2, hk.2⟩
      exact Or.inr ⟨face_subset_space q.1.2 this.1, this.2⟩
  -- the fixed set of C5: `|K| ∩ {φ ≥ 0}` and `Tp(A')`
  have hslice : IsPolyhedron
      ((AffineSubspace.mk' (D.x ⟨i + 1, hi⟩)
        (LinearMap.range (edgeMap (D.σ ⟨i + 1, hi⟩))) : Set (Fin (D.N + 1) → ℝ))) :=
    isPolyhedron_of_isConvexPolyhedron (isConvexPolyhedron_mk' _ _)
  have hTA'poly : IsPolyhedron (S.Tp '' A') := by
    have : S.Tp '' A' = (AffineSubspace.mk' (D.x ⟨i + 1, hi⟩)
        (LinearMap.range (edgeMap (D.σ ⟨i + 1, hi⟩))) : Set (Fin (D.N + 1) → ℝ)) ∩
        S.Tpinv ⁻¹' A' := by
      ext z
      constructor
      · rintro ⟨u, hu, rfl⟩
        refine ⟨?_, by rw [Set.mem_preimage, S.Tpinv_Tp]; exact hu⟩
        rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub]
        exact S.Tp_sub_aff u
      · rintro ⟨hz, hz'⟩
        rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub] at hz
        exact ⟨_, hz', S.Tp_Tpinv z hz⟩
    rw [this]
    exact hslice.inter_preimage (S.Tpinv_pl.mono (subset_univ _)) hA'poly
  set A₅ := D.K.space ∩ {p | 0 ≤ φ p} ∪ S.Tp '' A' with hA₅_def
  have hA₅poly : IsPolyhedron A₅ := (hKpoly.inter_superlevel hφpl 0).union hTA'poly
  have hn₅ : ∀ k, ∀ u ∈ A', S.Tp u ∈ C₅ k → #(D.σ ⟨i + 1, hi⟩) - 1 ≤ n₅ k := by
    intro k u hu hk
    have h1 := (hC₅ρ k hk).2
    rw [(S.Tp_sub ⟨u, (hA'b hu).1, rfl⟩).2] at h1
    exact Nat.sub_le_sub_right (Finset.card_le_card h1) 1
  -- general position of `h_ext` on `A₅`
  have hsgp := (isStrongGP_iff_gpOn D.K g).1 hg.sgp
  have hgpA₅ : GPOn C₅ n₅ hext A₅ := by
    refine (gpOn_union_of_gpRel (W := (D.K.space ∩ {p | 0 ≤ φ p}) \ S.Tp '' bF) S.Tp_pl hTpinj
      (fun p hp => hext_g p hp.2) (fun u hu => hext_T u (hA'b hu)) hn₅
      (hsgp.of_sub ρ₅ hC₅ρ (fun _ => le_rfl) (subset_univ _))
      (hrel.of_sub hA'P ρ₅ hC₅ρ (fun _ => le_rfl)
        (fun p hp => ⟨hp.1.1, hp.2⟩))).mono ?_
    rintro p (hp | hp)
    · by_cases hpT : p ∈ S.Tp '' bF
      · obtain ⟨u, hu, rfl⟩ := hpT
        refine Or.inr ⟨u, hA'fr u hu ?_, rfl⟩
        have h0 := hp.2
        exact le_antisymm hu.2 ((le_max_iff.1 h0).resolve_right (not_le.2 (hcut_lt u hu)))
      · exact Or.inl ⟨hp, hpT⟩
    · exact Or.inr hp
  -- non-degeneracy of `h_ext` on `A₅`
  have hF'inj : IsPieceInjOn F' A' := by
    have hcl : bF \ KO ⊆ closure (interior (bF \ KO)) := by
      intro u hu
      have hsub : interior bF ∩ KOᶜ ⊆ interior (bF \ KO) :=
        (isOpen_interior.inter hKO.isClosed.isOpen_compl).subset_interior_iff.2
          fun v hv => ⟨interior_subset hv.1, hv.2⟩
      refine closure_mono hsub (mem_closure_iff_nhds.2 fun N hN => ?_)
      obtain ⟨v, hv, hv'⟩ := mem_closure_iff_nhds.1 (hbF.1.subset_closure_interior hu.1) _
        (inter_mem hN (hKO.isClosed.isOpen_compl.mem_nhds hu.2))
      exact ⟨v, hv.1, hv', hv.2⟩
    have hp2 : #(D.σ ⟨i + 1, hi⟩) - 1 ≤ d := by
      have := D.card_faces _ hσK
      omega
    exact (GPRel.isPieceInjOn_of_closure hcl (hF'pl.mono sdiff_subset) hp2
      (hrel.of_sub (fun u hu => (hPKO u hu.1.1 hu.1.2).resolve_right hu.2) id
        (fun _ => subset_rfl) (fun _ => le_rfl) subset_rfl)).mono
      fun u hu => ⟨hA'b hu, hA'KO u hu⟩
  have hinjA₅ : IsPieceInjOn hext A₅ := by
    refine IsPieceInjOn.union ?_ ?_ (hKpoly.inter_superlevel hφpl 0) hTA'poly
    · refine ((hg.sgp.isPieceInjOn hg.gp.1 fun ρ hρ => ?_).mono
        fun p (hp : p ∈ D.K.space ∩ {p | 0 ≤ φ p}) => hp.1).congr
        fun p hp => (hext_eq0 p hp.2).symm
      have := D.card_faces ρ hρ
      omega
    · refine (hF'inj.comp (S.Tpinv_pl.mono (subset_univ _)) ?_ ?_).congr ?_
      · rintro _ ⟨u, -, rfl⟩ _ ⟨v, -, rfl⟩ huv
        simp only [S.Tpinv_Tp] at huv
        rw [huv]
      · rintro _ ⟨u, hu, rfl⟩
        rw [S.Tpinv_Tp]
        exact hu
      · rintro _ ⟨u, hu, rfl⟩
        rw [hext_T u (hA'b hu), Function.comp_apply, S.Tpinv_Tp]
  -- C5
  obtain ⟨g₅, hg₅pl, hg₅eq, hg₅near, hg₅gp⟩ := PLGen.gpApproxRelInput d (D.N + 1) _ C₅ n₅
    hcells hext (hextpl.mono hU₅) A₅ hA₅poly hgpA₅ hinjA₅ (η₂ / 2) hη
  have hfix : ∀ u ∈ A', g₅ (S.Tp u) = F' u := fun u hu => by
    rw [hg₅eq (Or.inr ⟨u, hu, rfl⟩), hext_T u (hA'b hu)]
  refine ⟨fun u => g₅ (S.Tp u), ?_, ?_, ?_, ?_, ?_⟩
  · -- PL
    exact hg₅pl.comp (S.Tp_pl.mono (subset_univ _)) fun u hu =>
      mem_iUnion.2 ⟨none, hTp_face u hu.1⟩
  · -- equal to `F'` where `F'` hits `Ω`, and on the frontier
    rintro u hu hhu (hΩu | h0)
    · exact hfix u (hA'Ω u ⟨hu, hhu⟩ hΩu)
    · exact hfix u (hA'fr u ⟨hu, hhu⟩ h0)
  · -- where it moved, off `Ω` and inside `{h < 0}`
    intro u hu hhu hne
    have hA : u ∉ A' := fun hA => hne (hfix u hA)
    have hO := hnotA' u ⟨hu, hhu⟩ hA
    have hd : dist (g₅ (S.Tp u)) (F' u) < η₂ / 2 := by
      have := hg₅near (S.Tp u) (mem_iUnion.2 ⟨none, hTp_face u hu⟩)
      rwa [hext_T u ⟨hu, hhu⟩] at this
    obtain ⟨h1, h2⟩ := hOsafe _ hO _ hd
    exact ⟨h1, h2, (hF'lt u hu hhu).2.1 (hOsafe' _ hO).2⟩
  · -- near points of `int b_F` mapped into `Ω`
    intro u₀ hu₀ hh₀ hΩ₀
    have hint : u₀ ∈ interior bF := by
      rw [hbF.2.2]
      exact ⟨hu₀, hh₀⟩
    have hcl : F' u₀ ∉ Metric.cthickening (η₂ / 2) (F' '' KO) := fun hc =>
      (hthick (Metric.cthickening_mono (by linarith) _ hc)).2 hΩ₀
    have hev : ∀ᶠ u in 𝓝 u₀, F' u ∉ Metric.cthickening (η₂ / 2) (F' '' KO) :=
      ((hF'c.continuousAt (mem_interior_iff_mem_nhds.1 hint)).eventually
        (Metric.isClosed_cthickening.isOpen_compl.mem_nhds hcl))
    filter_upwards [hev, mem_interior_iff_mem_nhds.1 hint] with u hu hub
    refine hfix u (by_contra fun hA => hu ?_)
    exact Metric.thickening_subset_cthickening _ _ (hnotA' u hub hA)
  · -- relative general position on the fixed part
    have hW : Disjoint ((D.K.space \ S.Tp '' bF) ∩ {p | 0 ≤ φ p}) (S.Tp '' bF) :=
      disjoint_sdiff_left.mono_left inter_subset_left
    have h1 := gpRel_of_gpOn S.Tp_pl hTpinj hW (hg₅gp.mono (subset_univ _)) none
      (fun _ ⟨u, hu, he⟩ => he ▸ hTp_face u hu.1) rfl
    refine h1.of_cover (fun ρ x hx hxW => ?_) (fun x hx => ?_)
    · have : x ∈ face (ρ : Finset (Fin (D.N + 1))) ∩ {p | 0 ≤ φ p} := ⟨hx, hxW.2⟩
      rw [hCρeq ρ] at this
      obtain ⟨j, hj⟩ := mem_iUnion.1 this
      exact ⟨some ⟨ρ, j⟩, ⟨hx, hj⟩, le_rfl⟩
    · rw [hg₅eq (Or.inl ⟨hx.1.1, hx.2⟩), hext_eq0 x hx.2]

/-- **The surgery of a middle step**: C3(b), C1♭ (`SurgeryCone`) and the use-site adapter
`exists_adapt` (C5). -/
theorem exists_surg (hC1 : SurgeryCone d) (hg : D.StepInv i g)
    (hδ : D.BallInv i g δ wX wY AX AY) (hi2 : i + 2 < r) (L : S.Loc) (Pr : S.Probe L) :
    Nonempty (S.Surg L.ρ₁) := by
  -- the dimensions `p = d_{i+1}`, `q = qᵢ`, `k = q_{i+1}`
  have hσ := D.card_σ ⟨i + 1, hi⟩
  have hqs := D.qq_succ i hi
  have hp2 : #(D.σ ⟨i + 1, hi⟩) - 1 + 2 ≤ d := by have := D.le_sub_two ⟨i + 1, hi⟩; omega
  have hq2 : D.qq i + 2 ≤ d := D.qq_add_two_le i (by omega)
  have hk2 : 2 ≤ D.qq (i + 1) := D.two_le_qq (i + 1) (by omega)
  -- C3(b): the regular neighbourhood `U = {h ≤ 0}`, inside the thin neighbourhoods for `ρ₁`
  obtain ⟨h, hPL, hball, hint, hdisk, ⟨⟨hTs, hTf⟩, hTc, hTm⟩, hbF, hbG, -⟩ :=
    exists_regNbhd S.disk_cone (S.F_pl hg) (S.G_pl hδ) ⟨1, le_rfl, S.arc_p⟩
      ⟨1, le_rfl, S.arc_m⟩ S.arc_p_sub S.arc_m_sub (m := fun _ : Bool => D.qq (i + 1))
      (pr := fun b w => cond b (Pr.gX w) (Pr.gY w))
      (fun b => by cases b <;> exact isPiecewiseAffineOn_affineMap _ _)
      (fun b => by
        cases b
        exacts [⟨0, zero_le_one, Pr.gY_disk.2⟩, ⟨0, zero_le_one, Pr.gX_disk.2⟩])
      (fun b => by cases b; exacts [Pr.gY_disk.1, Pr.gX_disk.1])
      (((S.thin_space L.ρ₁ L.ρ₁_pos).and S.thin_face).and
        (S.thin_coin.and (S.thin_meet L.ρ₁ L.ρ₁_pos)))
  have hhc : Continuous h := continuousOn_univ.1 hPL.continuousOn
  have hX0 : h D.X < 0 := hdisk S.X_mem
  have hY0 : h D.Y < 0 := hdisk S.Y_mem
  have hbG' : IsPLBall _ {v | v ∈ unitCube (D.qq i) ∧ h (S.G v) ≤ 0} := hbG.1
  have hGc : IsCompact (S.G '' {v | v ∈ unitCube (D.qq i) ∧ h (S.G v) ≤ 0}) :=
    hbG'.isCompact.image_of_continuousOn ((S.G_pl hδ).continuousOn.mono fun _ hv => hv.1)
  have hXG : D.X ∈ S.G '' {v | v ∈ unitCube (D.qq i) ∧ h (S.G v) ≤ 0} :=
    ⟨S.uXm, ⟨interior_subset S.uXm_mem, by rw [S.G_uXm hδ]; exact hX0.le⟩, S.G_uXm hδ⟩
  have hYG : D.Y ∈ S.G '' {v | v ∈ unitCube (D.qq i) ∧ h (S.G v) ≤ 0} :=
    ⟨S.uYm, ⟨interior_subset S.uYm_mem, by rw [S.G_uYm hδ]; exact hY0.le⟩, S.G_uYm hδ⟩
  -- the affine sheets along the two components
  obtain ⟨c₀, hc₀, hcX, hcY⟩ := D.exists_sheetSign
  have hJX : Function.Injective (D.JX ⟨i + 1, hi⟩).2 := sheetSign_ne_zero_injective
    (by rw [hcX]; rcases hc₀ with rfl | rfl <;> norm_num) (List.mem_ofFn.2 ⟨_, rfl⟩)
  have hJY : Function.Injective (D.JY ⟨i + 1, hi⟩).2 := sheetSign_ne_zero_injective
    (by rw [hcY]; rcases hc₀ with rfl | rfl <;> norm_num) (List.mem_ofFn.2 ⟨_, rfl⟩)
  have hAFX : Function.Injective L.AFX.linear := by
    rw [L.AFX_lin]
    exact hJX.comp (bijective_of_det_pos S.det_RXp).1
  have hAFY : Function.Injective L.AFY.linear := by
    rw [L.AFY_lin]
    exact hJY.comp (bijective_of_det_pos S.det_RYp).1
  have hAGX : Function.Injective L.AGX.linear := by
    rw [L.AGX_lin]
    exact hδ.injective_X.comp (bijective_of_det_pos S.det_RXm).1
  have hAGY : Function.Injective L.AGY.linear := by
    rw [L.AGY_lin]
    exact hδ.injective_Y.comp (bijective_of_det_pos S.det_RYm).1
  -- the Whitney circle: its cone, and its directions at `X` and `Y`
  have hrangeGX : LinearMap.range L.AGX.linear = LinearMap.range AX.linear := by
    rw [L.AGX_lin]
    exact LinearMap.range_comp_of_range_eq_top _
      (LinearMap.range_eq_top.2 (bijective_of_det_pos S.det_RXm).2)
  have hrangeGY : LinearMap.range L.AGY.linear = LinearMap.range AY.linear := by
    rw [L.AGY_lin]
    exact LinearMap.range_comp_of_range_eq_top _
      (LinearMap.range_eq_top.2 (bijective_of_det_pos S.det_RYm).2)
  have hdirpX : L.AFX.linear (S.uYp - S.uXp) ∉ LinearMap.range L.AGX.linear := by
    rw [hrangeGX, L.AFX_lin]
    exact S.dir_pX
  have hdirpY : L.AFY.linear (S.uYp - S.uXp) ∉ LinearMap.range L.AGY.linear := by
    rw [hrangeGY, L.AFY_lin]
    exact S.dir_pY
  have hdirmX : L.AGX.linear (S.uYm - S.uXm) ∉ LinearMap.range L.AFX.linear := by
    rw [L.range_AFX, L.AGX_lin]
    exact S.dir_mX
  have hdirmY : L.AGY.linear (S.uYm - S.uXm) ∉ LinearMap.range L.AFY.linear := by
    rw [L.range_AFY, L.AGY_lin]
    exact S.dir_mY
  obtain ⟨c, hcd, hcG, hpc⟩ := S.circle_apex
  have hcone : coneOver c (S.F '' segment ℝ S.uXp S.uYp ∪ S.G '' segment ℝ S.uXm S.uYm) ⊆
      {z | h z < 0} := hcd.trans hdisk
  have hcone' : ∀ x ∈ S.F '' segment ℝ S.uXp S.uYp ∪ S.G '' segment ℝ S.uXm S.uYm,
      ∀ r ∈ Ioc (0 : ℝ) 1, x + r • (c - x) ∉ S.G '' {v | v ∈ unitCube (D.qq i) ∧ h (S.G v) ≤ 0} :=
    fun x hx r hr ⟨v, hv, he⟩ => hcG x hx r hr ⟨v, hv.1, he⟩
  -- the background: the faces of `K`, `Z = g`, `W = |K| \ Tp(b_F)`
  have hgp := (isStrongGP_iff_gpOn D.K g).1 hg.sgp
  have hrel : GPRel {u | u ∈ unitCube _ ∧ h (S.F u) ≤ 0} S.F
      (fun ρ : D.K.faces => face (ρ : Finset (Fin (D.N + 1))))
      (fun ρ => #(ρ : Finset (Fin (D.N + 1))) - 1) g
      (D.K.space \ S.Tp '' {u | u ∈ unitCube _ ∧ h (S.F u) ≤ 0}) :=
    gpRel_of_gpOn S.Tp_pl (Function.LeftInverse.injective S.Tpinv_Tp) disjoint_sdiff_left
      (hgp.mono (subset_univ _)) ⟨D.σ ⟨i + 1, hi⟩, D.exact.1 _⟩
      (fun _ ⟨u, hu, hTu⟩ => hTu ▸ openFace_subset_face _ (S.Tp_sub ⟨u, hu.1, rfl⟩)) rfl
  -- the polyhedron `Q`
  obtain ⟨Q, hQ⟩ : ∃ Q : Set (Fin d → ℝ), Q =
      ((AffineSubspace.mk' D.X (D.VX ⟨i + 1, hi⟩) : Set (Fin d → ℝ)) ∩
        Metric.closedBall D.X L.ρ₁ ∩ {z | h z ≤ 0}) ∪
      ((AffineSubspace.mk' D.Y (D.VY ⟨i + 1, hi⟩) : Set (Fin d → ℝ)) ∩
        Metric.closedBall D.Y L.ρ₁ ∩ {z | h z ≤ 0}) := ⟨_, rfl⟩
  have hQpoly : IsPolyhedron Q := by
    rw [hQ]
    refine IsPolyhedron.union ?_ ?_ <;>
      exact (isPolyhedron_of_isConvexPolyhedron ((isConvexPolyhedron_mk' _ _).inter
        (isConvexPolyhedron_closedBall _ L.ρ₁_pos.le))).inter_sublevel
        (hPL.mono (subset_univ _)) 0
  have hQcpt : IsCompact Q := by
    refine ((isCompact_closedBall D.X L.ρ₁).union
      (isCompact_closedBall D.Y L.ρ₁)).of_isClosed_subset hQpoly.isClosed ?_
    rw [hQ]
    exact union_subset_union (inter_subset_left.trans inter_subset_right)
      (inter_subset_left.trans inter_subset_right)
  have hQU : Q ⊆ {z | h z ≤ 0} := by
    rw [hQ]
    exact union_subset (fun _ hz => hz.2) (fun _ hz => hz.2)
  have hQdim : DimLE Q ((d : ℤ) - (#(D.σ ⟨i + 1, hi⟩) - 1 : ℕ)) := by
    rw [hQ]
    apply DimLE.union
    · refine dimLE_of_subset (inter_subset_left.trans inter_subset_left) ?_
      have := D.finrank_VX ⟨i + 1, hi⟩
      rw [AffineSubspace.direction_mk']
      omega
    · refine dimLE_of_subset (inter_subset_left.trans inter_subset_left) ?_
      have := D.finrank_VY ⟨i + 1, hi⟩
      rw [AffineSubspace.direction_mk']
      omega
  have hFQ : S.F '' {u | u ∈ unitCube _ ∧ h (S.F u) ≤ 0} ∩ Q ⊆ {D.X, D.Y} := by
    rw [hQ]
    rintro _ ⟨⟨u, hu, rfl⟩, (⟨⟨hzV, hzB⟩, -⟩ | ⟨⟨hzV, hzB⟩, -⟩)⟩
    · have hs := L.sheet_X ⟨i + 1, hi⟩ (S.Tp u)
        (openFace_subset_face _ (S.Tp_sub ⟨u, hu.1, rfl⟩))
        ((Metric.mem_closedBall.1 hzB).trans_lt L.ρ₁_lt)
      rw [SetLike.mem_coe, AffineSubspace.mem_mk'] at hzV
      rw [AffineSubspace.mem_mk'] at hs
      have h0 := Submodule.mem_inf.2 ⟨hzV, hs⟩
      rw [VX_inf, Submodule.mem_bot, vsub_eq_zero_iff_eq] at h0
      exact Or.inl h0
    · have hs := L.sheet_Y ⟨i + 1, hi⟩ (S.Tp u)
        (openFace_subset_face _ (S.Tp_sub ⟨u, hu.1, rfl⟩))
        ((Metric.mem_closedBall.1 hzB).trans_lt L.ρ₁_lt)
      rw [SetLike.mem_coe, AffineSubspace.mem_mk'] at hzV
      rw [AffineSubspace.mem_mk'] at hs
      have h0 := Submodule.mem_inf.2 ⟨hzV, hs⟩
      rw [VY_inf, Submodule.mem_bot, vsub_eq_zero_iff_eq] at h0
      exact Or.inr h0
  -- near `X` and `Y`, `Q` lies in the affine `G`-sheet
  have hQX : ∀ z ∈ Q, dist z D.X < L.ρ₂ → z - D.X ∈ LinearMap.range L.AGX.linear := by
    intro z hz hd
    rw [hQ] at hz
    rcases hz with ⟨⟨hzV, -⟩, -⟩ | ⟨⟨-, hzB⟩, -⟩
    · rw [hrangeGX]
      rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub] at hzV
      exact L.VX_le hδ hzV
    · have h1 := Metric.mem_closedBall.1 hzB
      have := dist_triangle_right D.X D.Y z
      rw [dist_comm D.X z, dist_comm D.Y z] at this
      linarith [L.ρ₁_lt, L.ρ₂_lt]
  have hQY : ∀ z ∈ Q, dist z D.Y < L.ρ₂ → z - D.Y ∈ LinearMap.range L.AGY.linear := by
    intro z hz hd
    rw [hQ] at hz
    rcases hz with ⟨⟨-, hzB⟩, -⟩ | ⟨⟨hzV, -⟩, -⟩
    · have h1 := Metric.mem_closedBall.1 hzB
      have := dist_triangle_right D.X D.Y z
      rw [dist_comm D.X z, dist_comm D.Y z] at this
      linarith [L.ρ₁_lt, L.ρ₂_lt]
    · rw [hrangeGY]
      rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub] at hzV
      exact L.VY_le hδ hzV
  -- `Q` lies in `G(b_G)` (for C1♭)
  have hQG : Q ⊆ S.G '' {v | v ∈ unitCube (D.qq i) ∧ h (S.G v) ≤ 0} := by
    intro z hz
    rw [hQ] at hz
    rcases hz with ⟨⟨hzV, hzB⟩, hzh⟩ | ⟨⟨hzV, hzB⟩, hzh⟩
    · rw [SetLike.mem_coe, AffineSubspace.mem_mk'] at hzV
      obtain ⟨v, hv, hGv⟩ := Pr.G_cover_X z
        (AffineSubspace.mem_mk'.2 (L.VX_le hδ hzV)) (Metric.mem_closedBall.1 hzB)
      exact ⟨v, ⟨hv, hGv ▸ hzh⟩, hGv⟩
    · rw [SetLike.mem_coe, AffineSubspace.mem_mk'] at hzV
      obtain ⟨v, hv, hGv⟩ := Pr.G_cover_Y z
        (AffineSubspace.mem_mk'.2 (L.VY_le hδ hzV)) (Metric.mem_closedBall.1 hzB)
      exact ⟨v, ⟨hv, hGv ▸ hzh⟩, hGv⟩
  -- near `X` and `Y`, `Q` lies in a plane of the `G`-sheet that misses the axis direction
  have hQX' : ∃ V : Submodule ℝ (Fin d → ℝ), V ≤ LinearMap.range L.AGX.linear ∧
      V ⊓ LinearMap.range L.AFX.linear = ⊥ ∧
      (∀ z ∈ Q, dist z D.X < L.ρ₂ → z - D.X ∈ V) ∧ L.AGX.linear (S.uYm - S.uXm) ∉ V := by
    refine ⟨D.VX ⟨i + 1, hi⟩, hrangeGX ▸ L.VX_le hδ,
      by rw [L.range_AFX]; exact VX_inf _, fun z hz hd => ?_, ?_⟩
    · rw [hQ] at hz
      rcases hz with ⟨⟨hzV, -⟩, -⟩ | ⟨⟨-, hzB⟩, -⟩
      · rwa [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub] at hzV
      · have h1 := Metric.mem_closedBall.1 hzB
        have := dist_triangle_right D.X D.Y z
        rw [dist_comm D.X z, dist_comm D.Y z] at this
        linarith [L.ρ₁_lt, L.ρ₂_lt]
    · rw [L.AGX_lin]
      exact S.dirV_mX hi2
  have hQY' : ∃ V : Submodule ℝ (Fin d → ℝ), V ≤ LinearMap.range L.AGY.linear ∧
      V ⊓ LinearMap.range L.AFY.linear = ⊥ ∧
      (∀ z ∈ Q, dist z D.Y < L.ρ₂ → z - D.Y ∈ V) ∧ L.AGY.linear (S.uYm - S.uXm) ∉ V := by
    refine ⟨D.VY ⟨i + 1, hi⟩, hrangeGY ▸ L.VY_le hδ,
      by rw [L.range_AFY]; exact VY_inf _, fun z hz hd => ?_, ?_⟩
    · rw [hQ] at hz
      rcases hz with ⟨⟨-, hzB⟩, -⟩ | ⟨⟨hzV, -⟩, -⟩
      · have h1 := Metric.mem_closedBall.1 hzB
        have := dist_triangle_right D.X D.Y z
        rw [dist_comm D.X z, dist_comm D.Y z] at this
        linarith [L.ρ₁_lt, L.ρ₂_lt]
      · rwa [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub] at hzV
    · rw [L.AGY_lin]
      exact S.dirV_mY hi2
  -- the open axis of `G` misses `Q`
  have hP2 : S.G '' openSegment ℝ S.uXm S.uYm ∩ Q = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro _ ⟨⟨v, hv, rfl⟩, hvQ⟩
    rw [openSegment_eq_image_lineMap] at hv
    obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hv
    have hvc : AffineMap.lineMap S.uXm S.uYm t ∈ unitCube (D.qq i) :=
      interior_subset ((convex_unitCube (D.qq i)).interior.segment_subset S.uXm_mem S.uYm_mem
        (segment_eq_image_lineMap ℝ S.uXm S.uYm ▸ ⟨t, ⟨ht0.le, ht1.le⟩, rfl⟩))
    have hQ2 := hvQ
    rw [hQ] at hQ2
    rcases hQ2 with ⟨⟨hzV, hzB⟩, -⟩ | ⟨⟨hzV, hzB⟩, -⟩
    · have hd := (Metric.mem_closedBall.1 hzB).trans_lt L.ρ₁_lt
      have he := (L.G_affX _ hvc hd).self_of_nhds
      rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub, he, ← L.AGX_uXm,
        ← vsub_eq_sub, ← AffineMap.linear_apply_vsub, AffineMap.lineMap_vsub_left, map_smul,
        vsub_eq_sub] at hzV
      refine S.dirV_mX hi2 ?_
      have := (D.VX ⟨i + 1, hi⟩).smul_mem t⁻¹ hzV
      rwa [inv_smul_smul₀ ht0.ne', L.AGX_lin] at this
    · have hd := (Metric.mem_closedBall.1 hzB).trans_lt L.ρ₁_lt
      have he := (L.G_affY _ hvc hd).self_of_nhds
      rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub, he, ← L.AGY_uYm,
        ← vsub_eq_sub, ← AffineMap.linear_apply_vsub, AffineMap.lineMap_vsub_right, map_smul,
        vsub_eq_sub] at hzV
      refine S.dirV_mY hi2 ?_
      have := (D.VY ⟨i + 1, hi⟩).smul_mem (-(1 - t)⁻¹) hzV
      rwa [smul_smul, neg_mul, inv_mul_cancel₀ (sub_ne_zero.2 ht1.ne'), neg_one_smul,
        ← map_neg, neg_sub, L.AGY_lin] at this
  -- C1♭
  obtain ⟨F', δ', ⟨hF'pl, hF'fr, hF'X, hF'Y, hF'lt⟩, ⟨hδ'pl, hδ'inj, hδ'sub, hδ'int⟩,
      ⟨P, KO, -, -, hKOc, hKOsub, hPKO, hKOG, hrelP⟩,
      ⟨wX', wY', AX', AY', αX, αY, βX, βY, hwX', hwY', hδwX', hδwY', haffX', haffY',
        hXα, hXβ, hYα, hYβ, hor⟩, hclean, hQ'⟩ :=
    hC1 (#(D.σ ⟨i + 1, hi⟩) - 1) (D.qq i) (D.qq (i + 1)) hp2 hq2 (by omega) hk2
      h hPL S.F S.G (S.F_pl hg) S.F_injOn (S.G_pl hδ) ((S.G_injOn hδ).mono fun _ hv => hv.1)
      D.X D.Y S.uXp S.uYp S.uXm S.uYm S.uXp_mem S.uYp_mem S.uXm_mem S.uYm_mem
      (S.F_uXp hg) (S.F_uYp hg) (S.G_uXm hδ) (S.G_uYm hδ) L.ρ₂ L.AFX L.AFY L.AGX L.AGY
      (L.ρ₁_pos.trans L.ρ₁_lt) L.ρ₂_lt hAFX hAFY hAGX hAGY L.F_affX L.F_affY L.G_affX L.G_affY
      (L.sup_X hδ) (L.sup_Y hδ)
      (fun u hu hhu v hv _ huv => (hTm u hu v hv huv hhu).imp (·.trans L.ρ₁_lt) (·.trans L.ρ₁_lt))
      hdirpX hdirpY hdirmX hdirmY c hcone hcone' hpc S.axis_two (D.N + 1) D.K.faces
      (fun ρ => face (ρ : Finset (Fin (D.N + 1)))) (fun ρ => #(ρ : Finset (Fin (D.N + 1))) - 1)
      g (D.K.space \ S.Tp '' {u | u ∈ unitCube _ ∧ h (S.F u) ≤ 0})
      (fun ρ => isPolytopeLE_face (D.K.nonempty_of_mem _ ρ.2))
      (fun ρ => hg.gp.1.isPiecewiseAffineOn.mono (face_subset_space ρ.2))
      (hgp.mono (subset_univ _)) hrel Q hQpoly hQcpt (hQdim.mono subset_rfl (by omega))
      (hQdim.mono inter_subset_left (by omega)) hFQ hQG hQX' hQY' hP2 hQX hQY
  -- the adapter (C5): `F''`, equal to `F'` wherever `F'` meets `G(b_G) ∪ Q`
  have hΩ : IsClosed (S.G '' {v | v ∈ unitCube (D.qq i) ∧ h (S.G v) ≤ 0} ∪ Q) :=
    hGc.isClosed.union hQcpt.isClosed
  have hKOΩ : ∀ u ∈ KO,
      F' u ∉ S.G '' {v | v ∈ unitCube (D.qq i) ∧ h (S.G v) ≤ 0} ∪ Q := by
    intro u hu hmem
    have hub : u ∈ {u | u ∈ unitCube _ ∧ h (S.F u) ≤ 0} :=
      ⟨interior_subset (hKOsub hu).1, (hKOsub hu).2.le⟩
    rcases hmem with hG | hQu
    · exact Set.disjoint_left.1 hKOG ⟨u, hu, rfl⟩ hG
    · rcases hQ' ⟨⟨u, hub, rfl⟩, hQu⟩ with hX | hY
      · exact Set.disjoint_left.1 hKOG ⟨u, hu, rfl⟩ (hX ▸ hXG)
      · exact Set.disjoint_left.1 hKOG ⟨u, hu, rfl⟩ (hY ▸ hYG)
  obtain ⟨F'', hF''pl, hF''eq, hF''ne, hF''near, hF''rel⟩ :=
    S.exists_adapt hg hPL hbF hF'pl hF'fr hF'lt hKOc hKOsub hPKO hrelP hΩ hKOΩ
  have hF''lt : ∀ u ∈ unitCube _, h (S.F u) ≤ 0 →
      h (F'' u) ≤ 0 ∧ (h (F'' u) < 0 ↔ h (S.F u) < 0) := by
    intro u hu hhu
    by_cases he : F'' u = F' u
    · rw [he]
      exact hF'lt u hu hhu
    · obtain ⟨-, h1, h2⟩ := hF''ne u hu hhu he
      exact ⟨h1.le, iff_of_true h1 h2⟩
  have hF''G : ∀ u ∈ unitCube _, h (S.F u) ≤ 0 →
      F'' u ∈ S.G '' {v | v ∈ unitCube (D.qq i) ∧ h (S.G v) ≤ 0} ∪ Q → F'' u = F' u := by
    intro u hu hhu hmem
    by_contra he
    exact (hF''ne u hu hhu he).1 hmem
  have hF'G : ∀ u ∈ unitCube _, h (S.F u) ≤ 0 →
      F' u ∈ S.G '' {v | v ∈ unitCube (D.qq i) ∧ h (S.G v) ≤ 0} → F'' u = F' u :=
    fun u hu hhu hmem => hF''eq u hu hhu (Or.inl (Or.inl hmem))
  have hF''Q : ∀ u ∈ unitCube _, h (S.F u) ≤ 0 → F'' u ∈ Q → F'' u = D.X ∨ F'' u = D.Y := by
    intro u hu hhu hQu
    have he := hF''G u hu hhu (Or.inr hQu)
    rw [he] at hQu ⊢
    exact hQ' ⟨⟨u, ⟨hu, hhu⟩, rfl⟩, hQu⟩
  have hδ'G : ∀ z ∈ δ' '' unitCube (D.qq (i + 1)),
      z ∈ S.G '' {v | v ∈ unitCube (D.qq i) ∧ h (S.G v) ≤ 0} := fun z hz => (hδ'sub hz).2
  -- reading off the new map and the new ball
  have hfr := hbF.frontier_eq hhc (S.F_pl hg).continuousOn
  have hρ := L.ρ₂_lt
  have hρ' := L.ρ₁_lt
  have hρ'' := L.ρ₁_pos
  have hsign := L.sign_new hδ hXα hXβ hYα hYβ hor (injective_linear_of_injOn hδ'inj hwX' haffX')
  have hF''X : ∀ᶠ u in 𝓝 S.uXp, F'' u = S.F u := by
    have hX' : F' S.uXp = D.X := hF'X.self_of_nhds.trans (S.F_uXp hg)
    filter_upwards [hF''near S.uXp (interior_subset S.uXp_mem)
      (by rw [S.F_uXp hg]; exact hX0) (Or.inl (hX' ▸ hXG)), hF'X] with u h1 h2
    rw [h1, h2]
  have hF''Y : ∀ᶠ u in 𝓝 S.uYp, F'' u = S.F u := by
    have hY' : F' S.uYp = D.Y := hF'Y.self_of_nhds.trans (S.F_uYp hg)
    filter_upwards [hF''near S.uYp (interior_subset S.uYp_mem)
      (by rw [S.F_uYp hg]; exact hY0) (Or.inl (hY' ▸ hYG)), hF'Y] with u h1 h2
    rw [h1, h2]
  refine ⟨{
    h := h
    h_pl := hPL
    U_ball := hball
    U_int := hint
    disk_sub := hdisk
    bF := hbF
    bG := hbG
    thin_space := hTs
    thin_face := hTf
    thin_coin := hTc
    F' := F''
    F'_pl := hF''pl
    F'_frontier := fun u hu h0 =>
      (hF''eq u hu h0.le (Or.inr h0)).trans (hF'fr u hu h0)
    F'_X := hF''X
    F'_Y := hF''Y
    F'_proper := ⟨fun u hu => (hF''lt u hu.1 hu.2).1, fun u hu => by
      rw [frontier_sublevel hhc hint, hfr]
      obtain ⟨h1, h2⟩ := hF''lt u hu.1 hu.2
      simp only [mem_ofPred_eq]
      constructor
      · intro he
        exact ⟨hu.1, le_antisymm hu.2 (not_lt.1 fun hlt => (h2.2 hlt).ne he)⟩
      · rintro ⟨-, he⟩
        exact le_antisymm h1 (not_lt.1 fun hlt => (h2.1 hlt).ne he)⟩
    F'_rel := hF''rel
    F'_Q_X := fun u hu hhu hV hd => by
      have hQu : F'' u ∈ Q := by
        rw [hQ]
        exact Or.inl ⟨⟨hV, Metric.mem_closedBall.2 hd⟩, (hF''lt u hu hhu).1⟩
      rcases hF''Q u hu hhu hQu with h1 | h1
      · exact h1
      · rw [h1, dist_comm] at hd
        linarith
    F'_Q_Y := fun u hu hhu hV hd => by
      have hQu : F'' u ∈ Q := by
        rw [hQ]
        exact Or.inr ⟨⟨hV, Metric.mem_closedBall.2 hd⟩, (hF''lt u hu hhu).1⟩
      rcases hF''Q u hu hhu hQu with h1 | h1
      · rw [h1] at hd
        linarith
      · exact h1
    δ' := δ'
    wX' := wX'
    wY' := wY'
    AX' := AX'
    AY' := AY'
    δ'_pl := hδ'pl
    δ'_inj := hδ'inj
    δ'_sub := by
      intro z hz
      obtain ⟨⟨u, hu, rfl⟩, hzG⟩ := hδ'sub hz
      exact ⟨⟨u, hu, hF'G u hu.1 hu.2 hzG⟩, hzG⟩
    δ'_int := hδ'int
    wX'_mem := hwX'
    wY'_mem := hwY'
    δ'_wX' := hδwX'
    δ'_wY' := hδwY'
    aff_wX' := haffX'
    aff_wY' := haffY'
    clean := by
      rintro z ⟨hz, hzSI⟩
      have hzG := hδ'G z (image_mono interior_subset hz)
      have hz' : z ∉ F' '' selfIntPts F' {u | u ∈ unitCube _ ∧ h (S.F u) ≤ 0} := by
        rintro ⟨u, ⟨hu, u', hu', hne, he⟩, rfl⟩
        refine hzSI ⟨u, ⟨hu, u', hu', hne, ?_⟩, hF'G u hu.1 hu.2 hzG⟩
        rw [hF'G u hu.1 hu.2 hzG, hF'G u' hu'.1 hu'.2 (by rw [he]; exact hzG), he]
      filter_upwards [hclean z ⟨hz, hz'⟩] with w hw hw'
      obtain ⟨⟨u, hu, rfl⟩, hwG⟩ := hw'
      have he := hF''G u hu.1 hu.2 (Or.inl hwG)
      exact hw ⟨⟨u, hu, he.symm⟩, hwG⟩
    sign_eq := hsign.1
    sign_ne := hsign.2 }⟩

end StepPre

end DisjData

end AdmissiblePrescribable
