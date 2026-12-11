module

public import TopComb.Unknot.BallComplement
public import TopComb.Unknot.CubeForms
public import TopComb.MW.PLB.Statements

@[expose] public section

/-!
# The PL annulus theorem, parametrized

`TopComb.UKCollar.annulusStmt : TopComb.MW.L4.AnnulusStmt`.

## Route

Let `Q = [-1,1]^n`, `ψ : Q → int Q` PL and injective, `B = ψ(Q)`, `p = ψ 0`, and `B' = ρ·Q` a
cube with `‖p‖ < ρ < 1`. Both balls have charts from the cross-polytope centred at `p`, hence
gauges with the common zero `p`.
* **Comparison** (`exists_annulus_equiv`): the sublevel comparison relates small sublevel sets of
  the two gauges ambiently in `Q`, and shrinking (`exists_shrink_data`) identifies their complements
  with `cl(Q − B)` and `cl(Q − B')`. The composite `Θ` maps `∂B` onto `∂B'`, and, by invariance of
  domain, `∂Q` onto `∂Q`.
* **Assembly** (`annulusStmt`): `A = ψ(2 ·)` on `½Q`. On the standard annulus `½ ≤ ‖x‖ ≤ 1`,
  `A = Θ⁻¹ ∘ T`, where `T` is the radial extension (`radialExt`) of `Θ ∘ ψ` on the unit sphere,
  rescaled to the annulus `ρ ≤ ‖x‖ ≤ 1`. `A` is a homeomorphism, not PL, as the statement allows.
-/

noncomputable section

open Set Metric Topology TauCeti Geometry TopComb

namespace TopComb
open TopComb.MW
namespace UKCollar

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem zero_mem_crossBall' (q : ℕ) : (0 : Fin q → ℝ) ∈ crossBall q := by
  simp [mem_crossBall, l1Norm_zero]

omit [FiniteDimensional ℝ E] in
/-- **A chart of a ball centred at an interior point.** -/
theorem exists_chart_at {q : ℕ} (hq : 0 < q) {B : Set E} (e₀ : PLEquiv (crossBall q) B) {p : E}
    (hpB : p ∈ B) (hp : p ∉ plBoundary q B) :
    ∃ e : PLEquiv (crossBall q) B, (e.toHomeomorph ⟨0, zero_mem_crossBall' q⟩ : E) = p := by
  set c : crossBall q := e₀.toHomeomorph.symm ⟨p, hpB⟩
  have hcS : (c : Fin q → ℝ) ∉ crossSphere q := fun h => by
    have := (PLEquiv.mapsPair_crossSphere_plBoundary e₀ c).2 h
    simp only [c, Homeomorph.apply_symm_apply] at this
    exact hp this
  have hc : l1Norm (c : Fin q → ℝ) < 1 :=
    lt_of_le_of_ne (mem_crossBall.1 c.2) fun h => hcS (mem_crossSphere.2 h)
  obtain ⟨Ψ, hΨ⟩ := exists_plEquiv_crossBall_apex hq hc
  refine ⟨Ψ.trans e₀, ?_⟩
  have h1 : Ψ.toHomeomorph ⟨0, zero_mem_crossBall' q⟩ = c := Subtype.ext hΨ
  show (e₀.toHomeomorph (Ψ.toHomeomorph ⟨0, zero_mem_crossBall' q⟩) : E) = p
  rw [h1]; simp [c]

/-- **Shrinking, with its gauge** (the input of the comparison): for a PL ball `B = e(crossBall)`
in a PL manifold `M`, off `∂M`, the gauge `ψ` of `e` and, for `0 < ε < 1`, a homeomorphism `Gf`
(inverse `Gg`) from `cl(M − B)` onto the superlevel set `U = {ε ≤ ψ}`, carrying `∂B` onto the
level `ψ = ε`. -/
theorem exists_shrink_data {m : ℕ} (hBC : BallComplementIn m) {M B : Set E}
    (hM : IsPLManifold (m + 1) M) (e : PLEquiv (crossBall (m + 1)) B) (hBM : B ⊆ M)
    (hint : B ∩ plManifoldBoundary m M = ∅) :
    ∃ ψ : E → ℝ, TauCeti.IsPLOn ψ M ∧ (∀ x ∈ M, 0 ≤ ψ x) ∧
      (∀ x ∈ M, ψ x = 0 ↔ x = e.toHomeomorph ⟨0, zero_mem_crossBall' (m + 1)⟩) ∧
      ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ Gf Gg : E → E, ContinuousOn Gf (closure (M \ B)) ∧
        ContinuousOn Gg {x | x ∈ M ∧ ε ≤ ψ x} ∧
        MapsTo Gf (closure (M \ B)) {x | x ∈ M ∧ ε ≤ ψ x} ∧
        MapsTo Gg {x | x ∈ M ∧ ε ≤ ψ x} (closure (M \ B)) ∧
        LeftInvOn Gg Gf (closure (M \ B)) ∧ LeftInvOn Gf Gg {x | x ∈ M ∧ ε ≤ ψ x} ∧
        (∀ y ∈ plBoundary (m + 1) B, ψ (Gf y) = ε) ∧
        ∀ z ∈ {x | x ∈ M ∧ ε ≤ ψ x}, ψ z = ε → Gg z ∈ plBoundary (m + 1) B := by
  classical
  have hB : IsPLBallE (m + 1) B := (isPLBall_crossBall (m + 1)).of_plEquiv e
  have hBC' := inter_closure_sdiff_eq hM hB hBM hint
  obtain ⟨ψ, hψ, hψ0, hψz, hψs, hψe, hψ1⟩ := exists_gauge hM.1 e hBM hBC'
  refine ⟨ψ, hψ, hψ0, hψz, fun ε hε0 hε1 => ?_⟩
  obtain ⟨αf, -, himg, ⟨G, hG⟩, hsph⟩ := exists_shell_absorb hBC hM e hBM hint hε0 hε1
  have hU : closure (M \ B) ∪ αf '' (plBoundary (m + 1) B ×ˢ Icc 0 1) =
      {x | x ∈ M ∧ ε ≤ ψ x} := by
    rw [himg, hψs ε hε0 hε1.le]
  obtain ⟨Gf, Gg, hGf, hGg, hGfM, hGgM, hgf, hfg, hGfe, -⟩ := exists_maps' (G.cast rfl hU)
  have hLC : plBoundary (m + 1) B ⊆ closure (M \ B) := fun y hy => (hBC' ▸ hy : y ∈ B ∩ closure (M \ B)).2
  have hGL : ∀ y ∈ plBoundary (m + 1) B, Gf y = αf (y, 1) := fun y hy => by
    rw [hGfe y (hLC hy), PLEquiv.cast_apply]; exact hG y hy
  refine ⟨Gf, Gg, hGf.continuousOn, hGg.continuousOn, hGfM, hGgM, hgf, hfg,
    fun y hy => ?_, fun z hz hzε => ?_⟩
  · -- `∂B` goes to the level `ε`
    have hyB : y ∈ B := plBoundary_subset _ _ hy
    set x : crossBall (m + 1) := e.toHomeomorph.symm ⟨y, hyB⟩
    have hxy : (e.toHomeomorph x : E) = y := by simp [x]
    have hxS : (x : Fin (m + 1) → ℝ) ∈ crossSphere (m + 1) :=
      (PLEquiv.mapsPair_crossSphere_plBoundary e x).1 (hxy ▸ hy)
    obtain ⟨-, h, hα⟩ := hsph x hxS
    have hx' : (⟨x, crossSphere_subset_crossBall hxS⟩ : crossBall (m + 1)) = x := rfl
    rw [hGL y hy, ← hxy, ← hx', hα, hψe, l1Norm_smul, abs_of_pos hε0,
      mem_crossSphere.1 hxS, mul_one]
  · -- the level `ε` comes from `∂B`
    have hzB : z ∈ B := by
      by_contra hzB
      rw [hψ1 z hzB] at hzε; linarith
    set x : crossBall (m + 1) := e.toHomeomorph.symm ⟨z, hzB⟩
    have hxz : (e.toHomeomorph x : E) = z := by simp [x]
    have hxε : l1Norm (x : Fin (m + 1) → ℝ) = ε := by
      have := hψe x x.2
      rw [show (⟨(x : Fin (m + 1) → ℝ), x.2⟩ : crossBall (m + 1)) = x from rfl, hxz, hzε] at this
      exact this.symm
    set x' : Fin (m + 1) → ℝ := ε⁻¹ • (x : Fin (m + 1) → ℝ)
    have hx'S : x' ∈ crossSphere (m + 1) := by
      rw [mem_crossSphere, l1Norm_smul, hxε, abs_of_pos (inv_pos.2 hε0), inv_mul_cancel₀ hε0.ne']
    obtain ⟨hL, h, hα⟩ := hsph x' hx'S
    have hεx' : ε • x' = x := by simp only [x', smul_smul, mul_inv_cancel₀ hε0.ne', one_smul]
    have hz' : (e.toHomeomorph ⟨ε • x', h⟩ : E) = z := by
      rw [← hxz]; congr 2; exact Subtype.ext hεx'
    rw [← hz', ← hα, ← hGL _ hL, hgf _ (hLC hL)]
    exact hL

/-- **The comparison of the two annuli.** For `ψ` PL and injective from the cube `Q` into its
interior, and `‖ψ 0‖ < ρ < 1`, there is a homeomorphism `Θf` (inverse `Θg`) from `cl(Q − ψ(Q))`
onto `cl(Q − ρQ)` carrying `ψ(∂Q)` onto `∂(ρQ)` and `∂Q` onto `∂Q`. -/
theorem exists_annulus_equiv {m : ℕ} {ψ : (Fin (m + 1) → ℝ) → Fin (m + 1) → ℝ}
    (hψ : TauCeti.IsPLOn ψ (closedBall 0 1)) (hinj : InjOn ψ (closedBall 0 1))
    (hmap : MapsTo ψ (closedBall 0 1) (ball 0 1)) {ρ : ℝ} (hρ0 : ‖ψ 0‖ < ρ) (hρ1 : ρ < 1) :
    ∃ Θf Θg : (Fin (m + 1) → ℝ) → Fin (m + 1) → ℝ,
      ContinuousOn Θf (closure (closedBall 0 1 \ ψ '' closedBall 0 1)) ∧
      ContinuousOn Θg (closure (closedBall (0 : Fin (m + 1) → ℝ) 1 \ closedBall 0 ρ)) ∧
      MapsTo Θf (closure (closedBall 0 1 \ ψ '' closedBall 0 1))
        (closure (closedBall 0 1 \ closedBall 0 ρ)) ∧
      MapsTo Θg (closure (closedBall 0 1 \ closedBall 0 ρ))
        (closure (closedBall 0 1 \ ψ '' closedBall 0 1)) ∧
      LeftInvOn Θg Θf (closure (closedBall 0 1 \ ψ '' closedBall 0 1)) ∧
      LeftInvOn Θf Θg (closure (closedBall (0 : Fin (m + 1) → ℝ) 1 \ closedBall 0 ρ)) ∧
      (∀ u ∈ sphere (0 : Fin (m + 1) → ℝ) 1, Θf (ψ u) ∈ sphere 0 ρ) ∧
      (∀ v ∈ sphere (0 : Fin (m + 1) → ℝ) ρ, ∃ u ∈ sphere (0 : Fin (m + 1) → ℝ) 1, Θg v = ψ u) ∧
      (∀ x ∈ closure (closedBall 0 1 \ ψ '' closedBall 0 1),
        x ∈ sphere (0 : Fin (m + 1) → ℝ) 1 → Θf x ∈ sphere 0 1) ∧
      (∀ y ∈ closure (closedBall (0 : Fin (m + 1) → ℝ) 1 \ closedBall 0 ρ),
        y ∈ sphere (0 : Fin (m + 1) → ℝ) 1 → Θg y ∈ sphere 0 1) ∧
      (∀ u ∈ sphere (0 : Fin (m + 1) → ℝ) 1, ψ u ∈ closure (closedBall 0 1 \ ψ '' closedBall 0 1)) ∧
      (∀ u ∈ closedBall (0 : Fin (m + 1) → ℝ) 1,
        ψ u ∈ closure (closedBall 0 1 \ ψ '' closedBall 0 1) → u ∈ sphere 0 1) ∧
      sphere (0 : Fin (m + 1) → ℝ) ρ ⊆ closure (closedBall 0 1 \ closedBall 0 ρ) ∧
      ∀ y ∈ closure (closedBall (0 : Fin (m + 1) → ℝ) 1 \ closedBall 0 ρ), ρ ≤ ‖y‖ := by
  classical
  set Q : Set (Fin (m + 1) → ℝ) := closedBall 0 1 with hQdef
  set B := ψ '' Q with hBdef
  set B' : Set (Fin (m + 1) → ℝ) := closedBall 0 ρ with hB'def
  have hρpos : 0 < ρ := lt_of_le_of_lt (norm_nonneg _) hρ0
  have hQ : IsPLBallE (m + 1) Q := isPLBall_closedBall (m + 1)
  have hQM : IsPLManifold (m + 1) Q := hQ.isPLManifold
  have hQpoly : IsCompactPolyhedron Q := hQM.1
  have hQb : plManifoldBoundary m Q = sphere 0 1 :=
    hQ.plManifoldBoundary_eq.trans (plBoundary_closedBall _)
  have hint : ∀ S ⊆ ball (0 : Fin (m + 1) → ℝ) 1, S ∩ plManifoldBoundary m Q = ∅ := fun S hS => by
    rw [hQb]
    refine eq_empty_iff_forall_notMem.2 fun x hx => ?_
    have h1 := mem_ball_zero_iff.1 (hS hx.1)
    have h2 := mem_sphere_zero_iff_norm.1 hx.2
    linarith
  have hball : ball (0 : Fin (m + 1) → ℝ) 1 ⊆ Q := ball_subset_closedBall
  have hBb1 : B ⊆ ball 0 1 := image_subset_iff.2 hmap
  have hB'b1 : B' ⊆ ball 0 1 := closedBall_subset_ball hρ1
  -- the chart of `B`, centred at `ψ 0`
  have h0Q : (0 : Fin (m + 1) → ℝ) ∉ plBoundary (m + 1) Q := by
    rw [plBoundary_closedBall]; simp
  obtain ⟨κ, hκ⟩ := exists_chart_at (Nat.succ_pos m)
    ((isPLBall_crossBall (m + 1)).some.symm.trans hQ.some) (mem_closedBall_self zero_le_one) h0Q
  set eψ : PLEquiv Q B := PLEquiv.ofInjOn' hQpoly hψ hinj rfl
  have heψ : ∀ x : Q, (eψ.toHomeomorph x : Fin (m + 1) → ℝ) = ψ x := fun x => by
    simp [eψ]
  set e : PLEquiv (crossBall (m + 1)) B := κ.trans eψ
  have he0 : (e.toHomeomorph ⟨0, zero_mem_crossBall' (m + 1)⟩ : Fin (m + 1) → ℝ) = ψ 0 := by
    show (eψ.toHomeomorph (κ.toHomeomorph ⟨0, _⟩) : Fin (m + 1) → ℝ) = ψ 0
    rw [heψ, hκ]
  have hBball : IsPLBallE (m + 1) B := (isPLBall_crossBall (m + 1)).of_plEquiv e
  have hBb : ∀ u ∈ Q, ψ u ∈ plBoundary (m + 1) B ↔ u ∈ sphere (0 : Fin (m + 1) → ℝ) 1 :=
    fun u hu => by
      have := PLEquiv.image_plBoundary hQ eψ ⟨u, hu⟩
      rwa [heψ, plBoundary_closedBall] at this
  -- the chart of `B'`, centred at `ψ 0`
  have hB' : IsPLBallE (m + 1) B' := by
    obtain ⟨φ, hφ, hinj', him, -⟩ := isPLBall_of_zero_mem_interior
      (isCell_closedBall_zero (q := m + 1) ρ)
      (by rw [interior_closedBall _ hρpos.ne']; exact mem_ball_self hρpos)
    exact isPLBall_iff_isPLBallIn.2 ⟨φ, hφ, hinj', him⟩
  have hB'b : plBoundary (m + 1) B' = sphere 0 ρ := by
    rw [plBoundary_eq_frontier hB' isClosed_closedBall, frontier_closedBall _ hρpos.ne']
  have hpB' : ψ 0 ∈ B' := mem_closedBall_zero_iff.2 hρ0.le
  have hpB'b : ψ 0 ∉ plBoundary (m + 1) B' := by
    rw [hB'b]; intro h; rw [mem_sphere_zero_iff_norm] at h; linarith
  obtain ⟨e', he'0⟩ := exists_chart_at (Nat.succ_pos m)
    ((isPLBall_crossBall (m + 1)).some.symm.trans hB'.some) hpB' hpB'b
  -- gauges, shrinking and C1
  have hBC : BallComplementIn m := ballComplementStmt_iff.1 ballComplementStmt m
  have hBQ : B ⊆ Q := hBb1.trans hball
  have hB'Q : B' ⊆ Q := hB'b1.trans hball
  have hLX : plBoundary (m + 1) B ⊆ closure (Q \ B) := fun y hy =>
    (inter_closure_sdiff_eq hQM hBball hBQ (hint B hBb1) ▸ hy : y ∈ B ∩ closure (Q \ B)).2
  have hLY : plBoundary (m + 1) B' ⊆ closure (Q \ B') := fun y hy =>
    (inter_closure_sdiff_eq hQM hB' hB'Q (hint B' hB'b1) ▸ hy : y ∈ B' ∩ closure (Q \ B')).2
  have hBX : B ∩ closure (Q \ B) = plBoundary (m + 1) B :=
    inter_closure_sdiff_eq hQM hBball hBQ (hint B hBb1)
  obtain ⟨ψ₁, hψ₁, hψ₁0, hψ₁z, hS₁⟩ := exists_shrink_data hBC hQM e hBQ (hint B hBb1)
  obtain ⟨ψ₂, hψ₂, hψ₂0, hψ₂z, hS₂⟩ := exists_shrink_data hBC hQM e' hB'Q (hint B' hB'b1)
  have hZ : ∀ x ∈ Q, ψ₁ x = 0 ↔ ψ₂ x = 0 := fun x hx => by
    rw [hψ₁z x hx, hψ₂z x hx, he0, he'0]
  have hev := eventually_exists_sublevel_equiv_rel hQpoly hψ₁ hψ₂ hψ₁0 hψ₂0 hZ (ι := Empty)
    (V := Empty.elim) (fun i => i.elim) (fun i => i.elim)
  obtain ⟨ε, ⟨Φ, Ψ, hΦ, hΨ, hΦQ, hΨQ, hΨΦ, hΦΨ, hlev, -⟩, hε⟩ :=
    (hev.and (Ioo_mem_nhdsGT (zero_lt_one' ℝ))).exists
  obtain ⟨G₁f, G₁g, hG₁f, hG₁g, hG₁fM, hG₁gM, hG₁gf, hG₁fg, hG₁L, hG₁ε⟩ := hS₁ ε hε.1 hε.2
  obtain ⟨G₂f, G₂g, hG₂f, hG₂g, hG₂fM, hG₂gM, hG₂gf, hG₂fg, hG₂L, hG₂ε⟩ := hS₂ ε hε.1 hε.2
  set U₁ := {x | x ∈ Q ∧ ε ≤ ψ₁ x}
  set U₂ := {x | x ∈ Q ∧ ε ≤ ψ₂ x}
  have hΦU : MapsTo Φ U₁ U₂ := fun x hx =>
    ⟨hΦQ hx.1, not_lt.1 fun h => (not_lt.2 hx.2) ((hlev x hx.1).2.2 h)⟩
  have hΨU : MapsTo Ψ U₂ U₁ := fun y hy => ⟨hΨQ hy.1, not_lt.1 fun h => (not_lt.2 hy.2) (by
    have := (hlev (Ψ y) (hΨQ hy.1)).2.1 h
    rwa [hΦΨ hy.1] at this)⟩
  have hlevΦ : ∀ x ∈ Q, ψ₁ x = ε → ψ₂ (Φ x) = ε := fun x hx h => by
    refine le_antisymm ((hlev x hx).1.1 h.le) (not_lt.1 fun h' => ?_)
    have := (hlev x hx).2.2 h'
    linarith
  have hlevΨ : ∀ y ∈ Q, ψ₂ y = ε → ψ₁ (Ψ y) = ε := fun y hy h => by
    have h1 := hlev (Ψ y) (hΨQ hy)
    rw [hΦΨ hy] at h1
    refine le_antisymm (h1.1.2 h.le) (not_lt.1 fun h' => ?_)
    have := h1.2.1 h'
    linarith
  -- the composite
  set X := closure (Q \ B) with hXdef
  set Y := closure (Q \ B') with hYdef
  set Θf : (Fin (m + 1) → ℝ) → Fin (m + 1) → ℝ := fun x => G₂g (Φ (G₁f x)) with hΘfdef
  set Θg : (Fin (m + 1) → ℝ) → Fin (m + 1) → ℝ := fun y => G₁g (Ψ (G₂f y)) with hΘgdef
  have hΘf : ContinuousOn Θf X :=
    (hG₂g.comp (hΦ.continuousOn.mono fun x (hx : x ∈ U₁) => hx.1) hΦU).comp hG₁f hG₁fM
  have hΘg : ContinuousOn Θg Y :=
    (hG₁g.comp (hΨ.continuousOn.mono fun x (hx : x ∈ U₂) => hx.1) hΨU).comp hG₂f hG₂fM
  have hΘfM : MapsTo Θf X Y := fun x hx => hG₂gM (hΦU (hG₁fM hx))
  have hΘgM : MapsTo Θg Y X := fun y hy => hG₁gM (hΨU (hG₂fM hy))
  have hΘgf : LeftInvOn Θg Θf X := fun x hx => by
    simp only [hΘfdef, hΘgdef]
    rw [hG₂fg (hΦU (hG₁fM hx)), hΨΦ (hG₁fM hx).1, hG₁gf hx]
  have hΘfg : LeftInvOn Θf Θg Y := fun y hy => by
    simp only [hΘfdef, hΘgdef]
    rw [hG₁fg (hΨU (hG₂fM hy)), hΦΨ (hG₂fM hy).1, hG₂gf hy]
  -- the inner spheres
  have hin₁ : ∀ u ∈ sphere (0 : Fin (m + 1) → ℝ) 1, Θf (ψ u) ∈ sphere 0 ρ := fun u hu => by
    have huQ : u ∈ Q := sphere_subset_closedBall hu
    have hL := (hBb u huQ).2 hu
    have h1 := hG₁L _ hL
    have hw := hG₁fM (hLX hL)
    rw [← hB'b]
    exact hG₂ε _ (hΦU hw) (hlevΦ _ hw.1 h1)
  have hin₂ : ∀ v ∈ sphere (0 : Fin (m + 1) → ℝ) ρ, ∃ u ∈ sphere (0 : Fin (m + 1) → ℝ) 1,
      Θg v = ψ u := fun v hv => by
    rw [← hB'b] at hv
    have h1 := hG₂L _ hv
    have hw := hG₂fM (hLY hv)
    have hL := hG₁ε _ (hΨU hw) (hlevΨ _ hw.1 h1)
    obtain ⟨u, hu, hue⟩ := plBoundary_subset _ _ hL
    refine ⟨u, (hBb u hu).1 (hue ▸ hL), hue.symm⟩
  -- the outer spheres, by invariance of domain
  have hXQ : X ⊆ Q := closure_minimal sdiff_subset isClosed_closedBall
  have hYQ : Y ⊆ Q := closure_minimal sdiff_subset isClosed_closedBall
  have hYρ : ∀ y ∈ Y, ρ ≤ ‖y‖ := fun y hy => by
    refine closure_minimal (s := Q \ B') (t := {y | ρ ≤ ‖y‖}) (fun z hz => ?_)
      (isClosed_le continuous_const continuous_norm) hy
    have := hz.2
    rw [hB'def, mem_closedBall_zero_iff, not_le] at this
    exact this.le
  have hintQ : ∀ x, x ∈ sphere (0 : Fin (m + 1) → ℝ) 1 → ∀ W, IsOpen W → x ∈ W → W ⊆ Q →
      False := fun x hx W hW hxW hWQ => by
    have := interior_mono hWQ (hW.interior_eq.symm ▸ hxW)
    rw [interior_closedBall _ one_ne_zero, mem_ball_zero_iff] at this
    rw [mem_sphere_zero_iff_norm] at hx
    linarith
  have hout₁ : ∀ x ∈ X, x ∈ sphere (0 : Fin (m + 1) → ℝ) 1 → Θf x ∈ sphere 0 1 := by
    intro x hx hxs
    by_contra hne
    have h1 : ‖Θf x‖ ≤ 1 := mem_closedBall_zero_iff.1 (hYQ (hΘfM hx))
    have h2 : ρ ≤ ‖Θf x‖ := hYρ _ (hΘfM hx)
    have h3 : ‖Θf x‖ ≠ 1 := fun h => hne (mem_sphere_zero_iff_norm.2 h)
    have h4 : ‖Θf x‖ ≠ ρ := fun h => by
      obtain ⟨u, hu, hue⟩ := hin₂ (Θf x) (mem_sphere_zero_iff_norm.2 h)
      rw [hΘgf hx] at hue
      have := mem_ball_zero_iff.1 (hmap (sphere_subset_closedBall hu))
      rw [← hue] at this
      rw [mem_sphere_zero_iff_norm] at hxs
      linarith
    set W : Set (Fin (m + 1) → ℝ) := {y | ρ < ‖y‖ ∧ ‖y‖ < 1}
    have hWo : IsOpen W :=
      (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
    have hWY : W ⊆ Y := fun y hy => subset_closure ⟨mem_closedBall_zero_iff.2 hy.2.le, fun h => by
      rw [hB'def, mem_closedBall_zero_iff] at h; linarith [hy.1]⟩
    have hopen : IsOpen (Θg '' W) :=
      hWo.image_of_continuousOn_of_injOn (E := Fin (m + 1) → ℝ) (F := Fin (m + 1) → ℝ)
        (hΘg.mono hWY) (hΘfg.injOn.mono hWY) rfl
    refine hintQ x hxs _ hopen ⟨Θf x, ⟨lt_of_le_of_ne h2 (Ne.symm h4), lt_of_le_of_ne h1 h3⟩,
      hΘgf hx⟩ ?_
    rintro _ ⟨y, hy, rfl⟩; exact hXQ (hΘgM (hWY hy))
  have hBc : IsClosed B :=
    ((isCompact_closedBall (0 : Fin (m + 1) → ℝ) 1).image_of_continuousOn hψ.continuousOn).isClosed
  have hout₂ : ∀ y ∈ Y, y ∈ sphere (0 : Fin (m + 1) → ℝ) 1 → Θg y ∈ sphere 0 1 := by
    intro y hy hys
    by_contra hne
    have h1 : ‖Θg y‖ ≤ 1 := mem_closedBall_zero_iff.1 (hXQ (hΘgM hy))
    have h3 : ‖Θg y‖ ≠ 1 := fun h => hne (mem_sphere_zero_iff_norm.2 h)
    have h4 : Θg y ∉ B := fun hB => by
      have hL : Θg y ∈ plBoundary (m + 1) B := hBX ▸ ⟨hB, hΘgM hy⟩
      obtain ⟨u, hu, hue⟩ := plBoundary_subset _ _ hL
      have := hin₁ u ((hBb u hu).1 (hue ▸ hL))
      rw [hue, hΘfg hy] at this
      rw [mem_sphere_zero_iff_norm] at this hys
      linarith
    set W : Set (Fin (m + 1) → ℝ) := ball 0 1 \ B
    have hWo : IsOpen W := isOpen_ball.sdiff hBc
    have hWX : W ⊆ X := fun w hw => subset_closure ⟨ball_subset_closedBall hw.1, hw.2⟩
    have hopen : IsOpen (Θf '' W) :=
      hWo.image_of_continuousOn_of_injOn (E := Fin (m + 1) → ℝ) (F := Fin (m + 1) → ℝ)
        (hΘf.mono hWX) (hΘgf.injOn.mono hWX) rfl
    refine hintQ y hys _ hopen ⟨Θg y, ⟨mem_ball_zero_iff.2 (lt_of_le_of_ne h1 h3), h4⟩,
      hΘfg hy⟩ ?_
    rintro _ ⟨w, hw, rfl⟩; exact hYQ (hΘfM (hWX hw))
  refine ⟨Θf, Θg, hΘf, hΘg, hΘfM, hΘgM, hΘgf, hΘfg, hin₁, hin₂, hout₁, hout₂,
    fun u hu => hLX ((hBb u (sphere_subset_closedBall hu)).2 hu), fun u hu hX => ?_,
    hB'b ▸ hLY, hYρ⟩
  exact (hBb u hu).1 (hBX ▸ ⟨mem_image_of_mem _ hu, hX⟩)

/-- **The PL annulus theorem, parametrized** (`TopComb.MW.L4.AnnulusStmt`). -/
theorem annulusStmt : TopComb.MW.L4.AnnulusStmt := by
  intro n ψ hψpa hinj0 hmap0
  rcases n with _ | m
  · exact ⟨id, id, continuousOn_id, continuousOn_id, mapsTo_id _, mapsTo_id _, fun _ _ => rfl,
      fun _ _ => rfl, fun _ _ => Iff.rfl, fun _ _ => Subsingleton.elim _ _⟩
  classical
  have hψ : TauCeti.IsPLOn ψ (closedBall (0 : Fin (m + 1) → ℝ) 1) := hψpa.isPLOn
  have hinj : InjOn ψ (closedBall (0 : Fin (m + 1) → ℝ) 1) := hinj0
  have hmap : MapsTo ψ (closedBall (0 : Fin (m + 1) → ℝ) 1) (ball 0 1) := hmap0
  have hp1 : ‖ψ 0‖ < 1 := mem_ball_zero_iff.1 (hmap (mem_closedBall_self zero_le_one))
  set ρ : ℝ := (1 + ‖ψ 0‖) / 2 with hρdef
  have hρ0 : ‖ψ 0‖ < ρ := by rw [hρdef]; linarith
  have hρ1 : ρ < 1 := by rw [hρdef]; linarith
  have hρpos : 0 < ρ := lt_of_le_of_lt (norm_nonneg _) hρ0
  obtain ⟨Θf, Θg, hΘf, hΘg, hΘfM, hΘgM, hΘgf, hΘfg, hin₁, hin₂, hout₁, hout₂, hψX, hψX', hρY,
    hYρ⟩ := exists_annulus_equiv hψ hinj hmap hρ0 hρ1
  have hQpoly : IsCompactPolyhedron (closedBall (0 : Fin (m + 1) → ℝ) 1) :=
    (isPLBall_closedBall (m + 1)).isPLManifold.1
  obtain ⟨ψf, ψg, -, hψg, -, hψgM, hψgf, hψfg, hψfe, -⟩ :=
    exists_maps' (PLEquiv.ofInjOn' hQpoly hψ hinj rfl)
  set Q : Set (Fin (m + 1) → ℝ) := closedBall 0 1 with hQdef
  set B := ψ '' Q with hBdef
  set X := closure (Q \ B) with hXdef
  set Y := closure (Q \ closedBall (0 : Fin (m + 1) → ℝ) ρ) with hYdef
  have hψf : ∀ x ∈ Q, ψf x = ψ x := fun x hx => by rw [hψfe x hx]; simp
  have hgψ : ∀ x ∈ Q, ψg (ψ x) = x := fun x hx => by rw [← hψf x hx]; exact hψgf x hx
  have hψg' : ∀ y ∈ B, ψ (ψg y) = y := fun y hy => by rw [← hψf _ (hψgM hy)]; exact hψfg y hy
  have hBc : IsClosed B :=
    ((isCompact_closedBall (0 : Fin (m + 1) → ℝ) 1).image_of_continuousOn hψ.continuousOn).isClosed
  have hXQ : X ⊆ Q := closure_minimal sdiff_subset isClosed_closedBall
  have hYQ : Y ⊆ Q := closure_minimal sdiff_subset isClosed_closedBall
  have hQBX : ∀ y ∈ Q, y ∉ B → y ∈ X := fun y hy hyB => subset_closure ⟨hy, hyB⟩
  -- the boundary maps on the unit sphere
  have hsρ : ∀ v ∈ sphere (0 : Fin (m + 1) → ℝ) 1, ρ • v ∈ sphere (0 : Fin (m + 1) → ℝ) ρ :=
    fun v hv => by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_pos hρpos,
        mem_sphere_zero_iff_norm.1 hv, mul_one]
  set k : (Fin (m + 1) → ℝ) → Fin (m + 1) → ℝ := fun u => ρ⁻¹ • Θf (ψ u) with hkdef
  set k' : (Fin (m + 1) → ℝ) → Fin (m + 1) → ℝ := fun v => ψg (Θg (ρ • v)) with hk'def
  have hkS : MapsTo k (sphere 0 1) (sphere 0 1) := fun u hu => by
    have h := mem_sphere_zero_iff_norm.1 (hin₁ u hu)
    show ρ⁻¹ • Θf (ψ u) ∈ _
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hρpos, h,
      inv_mul_cancel₀ hρpos.ne']
  have hk'k : LeftInvOn k' k (sphere 0 1) := fun u hu => by
    show ψg (Θg (ρ • ρ⁻¹ • Θf (ψ u))) = u
    rw [smul_smul, mul_inv_cancel₀ hρpos.ne', one_smul, hΘgf (hψX u hu),
      hgψ u (sphere_subset_closedBall hu)]
  have hkk' : LeftInvOn k k' (sphere 0 1) := fun v hv => by
    obtain ⟨u, hu, hue⟩ := hin₂ _ (hsρ v hv)
    show ρ⁻¹ • Θf (ψ (ψg (Θg (ρ • v)))) = v
    rw [hue, hgψ u (sphere_subset_closedBall hu), ← hue, hΘfg (hρY (hsρ v hv)), smul_smul,
      inv_mul_cancel₀ hρpos.ne', one_smul]
  have hk'S : MapsTo k' (sphere 0 1) (sphere 0 1) := fun v hv => by
    obtain ⟨u, hu, hue⟩ := hin₂ _ (hsρ v hv)
    show ψg (Θg (ρ • v)) ∈ _
    rw [hue, hgψ u (sphere_subset_closedBall hu)]; exact hu
  have hkc : ContinuousOn k (sphere 0 1) :=
    (hΘf.comp (hψ.continuousOn.mono sphere_subset_closedBall) fun u hu => hψX u hu).const_smul ρ⁻¹
  have hk'c : ContinuousOn k' (sphere 0 1) := by
    refine hψg.continuousOn.comp (hΘg.comp (continuous_const_smul ρ).continuousOn
      fun v hv => hρY (hsρ v hv)) fun v hv => ?_
    obtain ⟨u, hu, hue⟩ := hin₂ _ (hsρ v hv)
    show Θg (ρ • v) ∈ B
    rw [hue]; exact mem_image_of_mem _ (sphere_subset_closedBall hu)
  -- the radial maps between the annuli `½ ≤ ‖x‖ ≤ 1` and `ρ ≤ ‖x‖ ≤ 1`
  set a : ℝ := 2 * (1 - ρ) with hadef
  set b : ℝ := 2 * ρ - 1 with hbdef
  have ha : 0 < a := by rw [hadef]; linarith
  set R₁ : Set (Fin (m + 1) → ℝ) := {x | 1 / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 1} with hR₁def
  set R₂ : Set (Fin (m + 1) → ℝ) := {y | ρ ≤ ‖y‖ ∧ ‖y‖ ≤ 1} with hR₂def
  have hunit : ∀ x : Fin (m + 1) → ℝ, x ≠ 0 → ‖x‖⁻¹ • x ∈ sphere (0 : Fin (m + 1) → ℝ) 1 :=
    fun x hx => by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)]
  have hne₁ : ∀ x ∈ R₁, x ≠ 0 := fun x hx h => by
    have := hx.1; rw [h, norm_zero] at this; linarith
  have hne₂ : ∀ y ∈ R₂, y ≠ 0 := fun y hy h => by
    have := hy.1; rw [h, norm_zero] at this; linarith
  have hsc : ∀ x : Fin (m + 1) → ℝ, x ≠ 0 → ‖x‖ • ‖x‖⁻¹ • x = x := fun x hx => by
    rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hx), one_smul]
  set T : (Fin (m + 1) → ℝ) → Fin (m + 1) → ℝ := fun x => (a * ‖x‖ + b) • k (‖x‖⁻¹ • x)
    with hTdef
  set T' : (Fin (m + 1) → ℝ) → Fin (m + 1) → ℝ := fun y => ((‖y‖ - b) / a) • k' (‖y‖⁻¹ • y)
    with hT'def
  have hTpos : ∀ x ∈ R₁, 0 < a * ‖x‖ + b := fun x hx => by
    linarith [mul_le_mul_of_nonneg_left hx.1 ha.le]
  have hT'pos : ∀ y ∈ R₂, 0 < (‖y‖ - b) / a := fun y hy => div_pos (by linarith [hy.1]) ha
  have hTn : ∀ x ∈ R₁, ‖T x‖ = a * ‖x‖ + b := fun x hx => by
    show ‖(a * ‖x‖ + b) • k (‖x‖⁻¹ • x)‖ = _
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hTpos x hx),
      mem_sphere_zero_iff_norm.1 (hkS (hunit x (hne₁ x hx))), mul_one]
  have hT'n : ∀ y ∈ R₂, ‖T' y‖ = (‖y‖ - b) / a := fun y hy => by
    show ‖((‖y‖ - b) / a) • k' (‖y‖⁻¹ • y)‖ = _
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hT'pos y hy),
      mem_sphere_zero_iff_norm.1 (hk'S (hunit y (hne₂ y hy))), mul_one]
  have hTR : MapsTo T R₁ R₂ := fun x hx => by
    show ρ ≤ ‖T x‖ ∧ ‖T x‖ ≤ 1
    rw [hTn x hx]
    constructor
    · linarith [mul_le_mul_of_nonneg_left hx.1 ha.le]
    · linarith [mul_le_mul_of_nonneg_left hx.2 ha.le]
  have hT'R : MapsTo T' R₂ R₁ := fun y hy => by
    show 1 / 2 ≤ ‖T' y‖ ∧ ‖T' y‖ ≤ 1
    rw [hT'n y hy, le_div_iff₀ ha, div_le_iff₀ ha]
    constructor <;> linarith [hy.1, hy.2]
  have hT'T : ∀ x ∈ R₁, T' (T x) = x := fun x hx => by
    have hu : ‖T x‖⁻¹ • T x = k (‖x‖⁻¹ • x) := by
      rw [hTn x hx]
      show (a * ‖x‖ + b)⁻¹ • (a * ‖x‖ + b) • k (‖x‖⁻¹ • x) = _
      rw [smul_smul, inv_mul_cancel₀ (hTpos x hx).ne', one_smul]
    show ((‖T x‖ - b) / a) • k' (‖T x‖⁻¹ • T x) = x
    rw [hu, hk'k (hunit x (hne₁ x hx)), hTn x hx, add_sub_cancel_right,
      mul_div_cancel_left₀ _ ha.ne', hsc x (hne₁ x hx)]
  have hTT' : ∀ y ∈ R₂, T (T' y) = y := fun y hy => by
    have hu : ‖T' y‖⁻¹ • T' y = k' (‖y‖⁻¹ • y) := by
      rw [hT'n y hy]
      show ((‖y‖ - b) / a)⁻¹ • ((‖y‖ - b) / a) • k' (‖y‖⁻¹ • y) = _
      rw [smul_smul, inv_mul_cancel₀ (hT'pos y hy).ne', one_smul]
    show (a * ‖T' y‖ + b) • k (‖T' y‖⁻¹ • T' y) = y
    have hab : a * ((‖y‖ - b) / a) + b = ‖y‖ := by field_simp; ring
    rw [hu, hkk' (hunit y (hne₂ y hy)), hT'n y hy, hab, hsc y (hne₂ y hy)]
  have hnormc : ∀ S : Set (Fin (m + 1) → ℝ), (∀ x ∈ S, x ≠ 0) →
      ContinuousOn (fun x : Fin (m + 1) → ℝ => ‖x‖⁻¹ • x) S := fun S hS =>
    (continuous_norm.continuousOn.inv₀ fun x hx => norm_ne_zero_iff.2 (hS x hx)).smul
      continuousOn_id
  have hTc : ContinuousOn T R₁ :=
    (((continuous_const.mul continuous_norm).add continuous_const).continuousOn).smul
      (hkc.comp (hnormc R₁ hne₁) fun x hx => hunit x (hne₁ x hx))
  have hT'c : ContinuousOn T' R₂ :=
    (((continuous_norm.sub continuous_const).div_const a).continuousOn).smul
      (hk'c.comp (hnormc R₂ hne₂) fun y hy => hunit y (hne₂ y hy))
  have hR₂Y : R₂ ⊆ Y := fun y hy => by
    rcases eq_or_lt_of_le hy.1 with h | h
    · exact hρY (mem_sphere_zero_iff_norm.2 h.symm)
    · exact subset_closure ⟨mem_closedBall_zero_iff.2 hy.2,
        fun h' => by rw [mem_closedBall_zero_iff] at h'; linarith⟩
  have hYR₂ : Y ⊆ R₂ := fun y hy => ⟨hYρ y hy, mem_closedBall_zero_iff.1 (hYQ hy)⟩
  -- the two pieces agree on the seams
  have hS1 : ∀ x : Fin (m + 1) → ℝ, ‖x‖ = 1 / 2 → Θg (T x) = ψ ((2 : ℝ) • x) := fun x hx => by
    have h2 : (2 : ℝ) • x ∈ sphere (0 : Fin (m + 1) → ℝ) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, hx]; norm_num
    have hc : a * (1 / 2) + b = ρ := by rw [hadef, hbdef]; ring
    show Θg ((a * ‖x‖ + b) • (ρ⁻¹ • Θf (ψ (‖x‖⁻¹ • x)))) = _
    rw [hx, hc, show (1 / 2 : ℝ)⁻¹ = 2 by norm_num, smul_smul, mul_inv_cancel₀ hρpos.ne',
      one_smul, hΘgf (hψX _ h2)]
  have hS2 : ∀ y ∈ B, y ∈ X → (1 / 2 : ℝ) • ψg y = T' (Θf y) := by
    rintro _ ⟨u, hu, rfl⟩ hX
    have hus := hψX' u hu hX
    have hn := mem_sphere_zero_iff_norm.1 (hin₁ u hus)
    have hc : (ρ - b) / a = 1 / 2 := by
      rw [div_eq_iff ha.ne', hadef, hbdef]; ring
    show _ = ((‖Θf (ψ u)‖ - b) / a) • ψg (Θg (ρ • ‖Θf (ψ u)‖⁻¹ • Θf (ψ u)))
    rw [hn, hc, smul_smul, mul_inv_cancel₀ hρpos.ne', one_smul, hΘgf (hψX u hus)]
  -- the homeomorphism and its inverse
  set A : (Fin (m + 1) → ℝ) → Fin (m + 1) → ℝ :=
    fun x => if ‖x‖ ≤ 1 / 2 then ψ ((2 : ℝ) • x) else Θg (T x) with hAdef
  set A' : (Fin (m + 1) → ℝ) → Fin (m + 1) → ℝ :=
    fun y => if y ∈ B then (1 / 2 : ℝ) • ψg y else T' (Θf y) with hA'def
  have hA1 : ∀ x : Fin (m + 1) → ℝ, ‖x‖ ≤ 1 / 2 → A x = ψ ((2 : ℝ) • x) := fun x hx => by
    show (if ‖x‖ ≤ 1 / 2 then ψ ((2 : ℝ) • x) else Θg (T x)) = _
    simp only [hx, ↓reduceIte]
  have hA2 : ∀ x : Fin (m + 1) → ℝ, 1 / 2 ≤ ‖x‖ → A x = Θg (T x) := fun x hx => by
    show (if ‖x‖ ≤ 1 / 2 then ψ ((2 : ℝ) • x) else Θg (T x)) = _
    by_cases h : ‖x‖ ≤ 1 / 2
    · simp only [h, ↓reduceIte]; exact (hS1 x (le_antisymm h hx)).symm
    · simp only [h, ↓reduceIte]
  have hA'1 : ∀ y ∈ B, A' y = (1 / 2 : ℝ) • ψg y := fun y hy => by
    show (if y ∈ B then (1 / 2 : ℝ) • ψg y else T' (Θf y)) = _
    simp only [hy, ↓reduceIte]
  have hA'2 : ∀ y ∈ X, A' y = T' (Θf y) := fun y hy => by
    show (if y ∈ B then (1 / 2 : ℝ) • ψg y else T' (Θf y)) = _
    by_cases h : y ∈ B
    · simp only [h, ↓reduceIte]; exact hS2 y h hy
    · simp only [h, ↓reduceIte]
  have h2x : ∀ x : Fin (m + 1) → ℝ, ‖x‖ ≤ 1 / 2 → (2 : ℝ) • x ∈ Q := fun x hx => by
    rw [hQdef, mem_closedBall_zero_iff, norm_smul]; norm_num; linarith
  have hR₁c : IsClosed R₁ :=
    (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)
  have hQR : ∀ x ∈ Q, ¬ ‖x‖ ≤ 1 / 2 → x ∈ R₁ := fun x hx h =>
    ⟨(not_le.1 h).le, mem_closedBall_zero_iff.1 hx⟩
  have hAc : ContinuousOn A Q := by
    have c1 : ContinuousOn A (closedBall 0 (1 / 2)) :=
      (hψ.continuousOn.comp (continuous_const_smul (2 : ℝ)).continuousOn fun x hx =>
        h2x x (mem_closedBall_zero_iff.1 hx)).congr fun x hx => hA1 x (mem_closedBall_zero_iff.1 hx)
    have c2 : ContinuousOn A R₁ :=
      (hΘg.comp hTc fun x hx => hR₂Y (hTR hx)).congr fun x hx => hA2 x hx.1
    refine (c1.union_of_isClosed c2 isClosed_closedBall hR₁c).mono fun x hx => ?_
    by_cases h : ‖x‖ ≤ 1 / 2
    · exact Or.inl (mem_closedBall_zero_iff.2 h)
    · exact Or.inr (hQR x hx h)
  have hA'c : ContinuousOn A' Q := by
    have c1 : ContinuousOn A' B :=
      (hψg.continuousOn.const_smul (1 / 2 : ℝ)).congr fun y hy => hA'1 y hy
    have c2 : ContinuousOn A' X :=
      (hT'c.comp hΘf fun y hy => hYR₂ (hΘfM hy)).congr fun y hy => hA'2 y hy
    refine (c1.union_of_isClosed c2 hBc isClosed_closure).mono fun y hy => ?_
    by_cases h : y ∈ B
    · exact Or.inl h
    · exact Or.inr (hQBX y hy h)
  have hAM : MapsTo A Q Q := fun x hx => by
    by_cases h : ‖x‖ ≤ 1 / 2
    · rw [hA1 x h]; exact ball_subset_closedBall (hmap (h2x x h))
    · rw [hA2 x (not_le.1 h).le]; exact hXQ (hΘgM (hR₂Y (hTR (hQR x hx h))))
  have hA'M : MapsTo A' Q Q := fun y hy => by
    by_cases h : y ∈ B
    · rw [hA'1 y h, hQdef, mem_closedBall_zero_iff, norm_smul]
      have := mem_closedBall_zero_iff.1 (hψgM h)
      norm_num; linarith
    · rw [hA'2 y (hQBX y hy h)]
      exact mem_closedBall_zero_iff.2 (hT'R (hYR₂ (hΘfM (hQBX y hy h)))).2
  have hA'A : LeftInvOn A' A Q := fun x hx => by
    by_cases h : ‖x‖ ≤ 1 / 2
    · rw [hA1 x h, hA'1 _ (mem_image_of_mem _ (h2x x h)), hgψ _ (h2x x h), smul_smul]
      norm_num
    · have hxR := hQR x hx h
      have hTY := hR₂Y (hTR hxR)
      rw [hA2 x hxR.1, hA'2 _ (hΘgM hTY), hΘfg hTY, hT'T x hxR]
  have hAA' : LeftInvOn A A' Q := fun y hy => by
    by_cases h : y ∈ B
    · have hn : ‖(1 / 2 : ℝ) • ψg y‖ ≤ 1 / 2 := by
        rw [norm_smul]
        have := mem_closedBall_zero_iff.1 (hψgM h)
        norm_num; linarith
      rw [hA'1 y h, hA1 _ hn, smul_smul]
      norm_num
      exact hψg' y h
    · have hyX := hQBX y hy h
      have hR := hT'R (hYR₂ (hΘfM hyX))
      rw [hA'2 y hyX, hA2 _ hR.1, hTT' _ (hYR₂ (hΘfM hyX)), hΘgf hyX]
  have hAbd : ∀ x ∈ Q, A x ∈ sphere (0 : Fin (m + 1) → ℝ) 1 ↔ x ∈ sphere (0 : Fin (m + 1) → ℝ) 1 :=
    fun x hx => by
      by_cases h : ‖x‖ ≤ 1 / 2
      · rw [hA1 x h, mem_sphere_zero_iff_norm, mem_sphere_zero_iff_norm]
        have := mem_ball_zero_iff.1 (hmap (h2x x h))
        constructor <;> intro h' <;> linarith
      · have hxR := hQR x hx h
        have hTY := hR₂Y (hTR hxR)
        rw [hA2 x hxR.1]
        constructor
        · intro hs
          have h1 := hout₁ _ (hΘgM hTY) hs
          rw [hΘfg hTY, mem_sphere_zero_iff_norm, hTn x hxR] at h1
          have h2 : a * ‖x‖ = a * 1 := by linarith
          exact mem_sphere_zero_iff_norm.2 (mul_left_cancel₀ ha.ne' h2)
        · intro hs
          refine hout₂ _ hTY (mem_sphere_zero_iff_norm.2 ?_)
          rw [hTn x hxR, mem_sphere_zero_iff_norm.1 hs]
          linarith
  exact ⟨A, A', hAc, hA'c, hAM, hA'M, hA'A, hAA', hAbd, fun x hx =>
    hA1 x (mem_closedBall_zero_iff.1 hx)⟩

end UKCollar
end TopComb
