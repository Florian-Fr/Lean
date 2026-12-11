module

public import TopComb.Homotopy.Sphere
public import TopComb.Homotopy.OffDiag
public import TopComb.Homotopy.Cube

@[expose] public section

/-!
# Low connectivity of `(ℝᵈ)ʳ − δ_r`

`LowConnStmt r d` is the homotopy-theoretic interface of the globalization: two maps
`[-1,1]^n → (ℝᵈ)ʳ − δ_r` that agree on `∂[-1,1]^n` are homotopic rel `∂` when `n + 1 < (r − 1) d`.
It is used in [Sk17 §4] for the cells of `Π` below the realization range. This file proves it:
`TopComb.lowConnStmt`.

## Proof

Write `Y = (ℝᵈ)ʳ − δ_r`.
* `n = 0`: the cube is a point and `Y` is path-connected (`isPathConnected_offDiag`).
* `n ≥ 1`: glue `Ψ₀` (bottom) and `Ψ₁` (top) to a map `g` on the unit sphere of
  `ℝ × (Fin n → ℝ)` (sup norm), the boundary of `[-1,1] × [-1,1]^n`. Its composite with the
  retraction `Y → S(W)` is a map `Sⁿ → S^{(r−1)d−1}`, null-homotopic since `n < (r−1)d − 1`
  (`nullhomotopic_sphere_of_lt`). The straight-line deformation of `Y` onto `S(W)`
  (`offDiagHomotopy`) makes `g` itself null-homotopic, so it extends over the ball (TauCeti's
  `nullhomotopic_iff_exists_extension_closedBall`). The extension, reparametrized by
  `t ↦ 2t − 1`, is the homotopy.
-/

namespace TopComb

open Set Metric Module

/-- **Low connectivity**: two maps `[-1,1]^n → (ℝᵈ)ʳ − δ_r ≃ S^{(r−1)d−1}` that agree on `∂` are
homotopic rel `∂` when `n + 1 < (r − 1) d`. Proved: `TopComb.lowConnStmt`. -/
def LowConnStmt (r d : ℕ) : Prop :=
  ∀ n : ℕ, n + 1 < (r - 1) * d →
  ∀ Ψ₀ Ψ₁ : (Fin n → ℝ) → Fin r → Fin d → ℝ, ContinuousOn Ψ₀ (Cube n) → ContinuousOn Ψ₁ (Cube n) →
    MapsTo Ψ₀ (Cube n) (OffDiag r d univ) → MapsTo Ψ₁ (Cube n) (OffDiag r d univ) →
    EqOn Ψ₀ Ψ₁ (CubeBd n) →
    ∃ G : ℝ → (Fin n → ℝ) → Fin r → Fin d → ℝ,
      ContinuousOn (fun p : ℝ × (Fin n → ℝ) => G p.1 p.2) (Icc 0 1 ×ˢ Cube n) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, MapsTo (G t) (Cube n) (OffDiag r d univ) ∧ EqOn (G t) Ψ₀ (CubeBd n)) ∧
      EqOn (G 0) Ψ₀ (Cube n) ∧ EqOn (G 1) Ψ₁ (Cube n)

section

variable {n : ℕ}

theorem norm_snd_le_of_mem_closedBall {p : ℝ × (Fin n → ℝ)} (hp : p ∈ closedBall (0 : ℝ × (Fin n → ℝ)) 1) :
    ‖p.2‖ ≤ 1 := by
  rw [mem_closedBall_zero_iff, Prod.norm_def] at hp
  exact (le_max_right _ _).trans hp

theorem abs_fst_le_of_mem_closedBall {p : ℝ × (Fin n → ℝ)} (hp : p ∈ closedBall (0 : ℝ × (Fin n → ℝ)) 1) :
    |p.1| ≤ 1 := by
  rw [mem_closedBall_zero_iff, Prod.norm_def] at hp
  exact (le_max_left _ _).trans hp

/-- A point of the sphere of `ℝ × (Fin n → ℝ)` with `|s| < 1` has `‖u‖ = 1`. -/
theorem norm_snd_eq_one_of_mem_sphere {p : ℝ × (Fin n → ℝ)}
    (hp : p ∈ sphere (0 : ℝ × (Fin n → ℝ)) 1) (h : |p.1| < 1) : ‖p.2‖ = 1 := by
  rw [mem_sphere_zero_iff_norm, Prod.norm_def, Real.norm_eq_abs] at hp
  rcases max_choice |p.1| ‖p.2‖ with h' | h'
  · rw [h'] at hp
    exact absurd hp h.ne
  · rwa [h'] at hp

theorem mem_sphere_of_abs_eq_one {s : ℝ} {u : Fin n → ℝ} (hs : |s| = 1) (hu : ‖u‖ ≤ 1) :
    (s, u) ∈ sphere (0 : ℝ × (Fin n → ℝ)) 1 := by
  rw [mem_sphere_zero_iff_norm, Prod.norm_def, Real.norm_eq_abs, hs]
  exact max_eq_left hu

theorem mem_sphere_of_norm_eq_one {s : ℝ} {u : Fin n → ℝ} (hs : |s| ≤ 1) (hu : ‖u‖ = 1) :
    (s, u) ∈ sphere (0 : ℝ × (Fin n → ℝ)) 1 := by
  rw [mem_sphere_zero_iff_norm, Prod.norm_def, Real.norm_eq_abs, hu]
  exact max_eq_right hs

end

/-- **`LowConnStmt` holds.** -/
theorem lowConnStmt (r d : ℕ) : LowConnStmt r d := by
  intro n hn Ψ₀ Ψ₁ hc₀ hc₁ hm₀ hm₁ heq
  have hr : 1 ≤ r := by
    by_contra h
    have : r - 1 = 0 := by omega
    rw [this, zero_mul] at hn
    omega
  rcases Nat.eq_zero_or_pos n with rfl | hn1
  · -- `n = 0`: a path in `Y`.
    have : PathConnectedSpace (OffDiag r d univ) := isPathConnected_offDiag hr (by omega)
    let o : Fin 0 → ℝ := 0
    have ho : o ∈ Cube 0 := by simp [o]
    let γ := PathConnectedSpace.somePath (⟨Ψ₀ o, hm₀ ho⟩ : OffDiag r d univ) ⟨Ψ₁ o, hm₁ ho⟩
    have hsub : ∀ x : Fin 0 → ℝ, x = o := fun x => Subsingleton.elim _ _
    refine ⟨fun t _ => (γ.extend t : Fin r → Fin d → ℝ), ?_, fun t _ => ⟨fun x _ => (γ.extend t).2,
      fun x hx => ?_⟩, fun x _ => ?_, fun x _ => ?_⟩
    · exact (continuous_subtype_val.comp (γ.continuous_extend.comp continuous_fst)).continuousOn
    · exfalso
      have h0 : x = 0 := Subsingleton.elim _ _
      rw [CubeBd, mem_sphere_zero_iff_norm, h0, norm_zero] at hx
      exact zero_ne_one hx
    · simp [hsub x]
    · simp [hsub x]
  · -- `n ≥ 1`.
    set Y := OffDiag r d univ
    set S := sphere (0 : ℝ × (Fin n → ℝ)) 1
    let gfun : ℝ × (Fin n → ℝ) → Fin r → Fin d → ℝ := fun p => if p.1 ≤ 0 then Ψ₀ p.2 else Ψ₁ p.2
    have hS2 : ∀ p ∈ S, p.2 ∈ Cube n := fun p hp =>
      mem_closedBall_zero_iff.2 (norm_snd_le_of_mem_closedBall (sphere_subset_closedBall hp))
    have hgS : ∀ p ∈ S, gfun p ∈ Y := fun p hp => by
      simp only [gfun]
      split_ifs
      · exact hm₀ (hS2 p hp)
      · exact hm₁ (hS2 p hp)
    have hgcont : ContinuousOn gfun S := by
      have h₁ : ContinuousOn gfun (S ∩ {p | p.1 ≤ 0}) := by
        refine ContinuousOn.congr (f := fun p => Ψ₀ p.2) ?_ fun p hp => ?_
        · exact hc₀.comp continuous_snd.continuousOn fun p hp => hS2 p hp.1
        · exact ite_eq_left (show p.1 ≤ 0 from hp.2)
      have h₂ : ContinuousOn gfun (S ∩ {p | 0 ≤ p.1}) := by
        refine ContinuousOn.congr (f := fun p => Ψ₁ p.2) ?_ fun p hp => ?_
        · exact hc₁.comp continuous_snd.continuousOn fun p hp => hS2 p hp.1
        · simp only [gfun]
          split_ifs with h
          · have h0 : p.1 = 0 := le_antisymm h hp.2
            have hu : ‖p.2‖ = 1 := norm_snd_eq_one_of_mem_sphere hp.1 (by rw [h0]; norm_num)
            exact heq (mem_sphere_zero_iff_norm.2 hu)
          · rfl
      have hcl₁ : IsClosed (S ∩ {p : ℝ × (Fin n → ℝ) | p.1 ≤ 0}) :=
        isClosed_sphere.inter (isClosed_le continuous_fst continuous_const)
      have hcl₂ : IsClosed (S ∩ {p : ℝ × (Fin n → ℝ) | 0 ≤ p.1}) :=
        isClosed_sphere.inter (isClosed_le continuous_const continuous_fst)
      have hu : S = (S ∩ {p | p.1 ≤ 0}) ∪ (S ∩ {p | 0 ≤ p.1}) := by
        rw [← inter_union_distrib_left]
        ext p
        simp [le_total]
      rw [hu]
      exact h₁.union_of_isClosed h₂ hcl₁ hcl₂
    let g : C(S, Y) := ⟨fun p => ⟨gfun p, hgS p p.2⟩,
      (continuousOn_iff_continuous_domRestrict.1 hgcont).subtype_mk _⟩
    -- `g` is null-homotopic.
    have hm : (r - 1) * d - 1 + 1 = (r - 1) * d := by omega
    have hnull' : ((offDiagRetraction hr).comp g).Nullhomotopic :=
      nullhomotopic_sphere_of_lt (m := (r - 1) * d - 1) hn1 (by omega)
        (by rw [Module.finrank_prod]; simp; omega) (by rw [finrank_Wmod hr, hm])
        ((offDiagRetraction hr).comp g)
    have hnull : g.Nullhomotopic := by
      obtain ⟨c, hc⟩ := hnull'.comp_right (sphereIncl hr)
      refine ⟨c, ?_⟩
      have h1 : g.Homotopic (((sphereIncl hr).comp (offDiagRetraction hr)).comp g) :=
        ⟨(((offDiagHomotopy hr).compContinuousMap g).symm.cast
          (ContinuousMap.id_comp g) rfl)⟩
      refine h1.trans ?_
      have h2 : (((sphereIncl hr).comp (offDiagRetraction hr)).comp g) =
          (sphereIncl hr).comp ((offDiagRetraction hr).comp g) := rfl
      rw [h2]
      exact hc
    obtain ⟨G₀, hG₀⟩ := (ContinuousMap.nullhomotopic_iff_exists_extension_closedBall g).1 hnull
    -- Reparametrize.
    have hball : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ Cube n,
        ((2 * t - 1, x) : ℝ × (Fin n → ℝ)) ∈ closedBall (0 : ℝ × (Fin n → ℝ)) 1 := by
      intro t ht x hx
      rw [mem_closedBall_zero_iff, Prod.norm_def, Real.norm_eq_abs]
      refine max_le (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩) ?_
      exact mem_closedBall_zero_iff.1 hx
    classical
    let G : ℝ → (Fin n → ℝ) → Fin r → Fin d → ℝ := fun t x =>
      if h : ((2 * t - 1, x) : ℝ × (Fin n → ℝ)) ∈ closedBall (0 : ℝ × (Fin n → ℝ)) 1
      then (G₀ ⟨_, h⟩ : Fin r → Fin d → ℝ) else Ψ₀ x
    have hGS : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, ((2 * t - 1, x) : ℝ × (Fin n → ℝ)) ∈ S →
        G t x = gfun (2 * t - 1, x) := by
      intro t _ x hx
      change (if h : _ then _ else _) = _
      split_ifs with h
      · exact congrArg Subtype.val (hG₀ ⟨_, hx⟩)
      · exact absurd (sphere_subset_closedBall hx) h
    refine ⟨G, ?_, fun t ht => ⟨fun x hx => ?_, fun x hx => ?_⟩, fun x hx => ?_, fun x hx => ?_⟩
    · rw [continuousOn_iff_continuous_domRestrict]
      have : (Icc 0 1 ×ˢ Cube n).domRestrict (fun p : ℝ × (Fin n → ℝ) => G p.1 p.2) =
          fun p : (Icc 0 1 ×ˢ Cube n : Set (ℝ × (Fin n → ℝ))) =>
            (G₀ ⟨(2 * p.1.1 - 1, p.1.2), hball _ p.2.1 _ p.2.2⟩ : Fin r → Fin d → ℝ) := by
        funext p
        change (if h : _ then _ else _) = _
        split_ifs with h
        · rfl
        · exact absurd (hball _ p.2.1 _ p.2.2) h
      rw [this]
      exact continuous_subtype_val.comp (G₀.continuous.comp (by fun_prop))
    · change (if h : _ then _ else _) ∈ _
      split_ifs with h
      · exact (G₀ _).2
      · exact absurd (hball t ht x hx) h
    · have hxS : ((2 * t - 1, x) : ℝ × (Fin n → ℝ)) ∈ S :=
        mem_sphere_of_norm_eq_one (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)
          (mem_sphere_zero_iff_norm.1 hx)
      rw [hGS t ht x hxS]
      simp only [gfun]
      split_ifs
      · rfl
      · exact (heq hx).symm
    · have hxS : ((2 * 0 - 1, x) : ℝ × (Fin n → ℝ)) ∈ S :=
        mem_sphere_of_abs_eq_one (by norm_num) (mem_closedBall_zero_iff.1 hx)
      rw [hGS 0 (by simp) x hxS]
      simp [gfun]
    · have hxS : ((2 * 1 - 1, x) : ℝ × (Fin n → ℝ)) ∈ S :=
        mem_sphere_of_abs_eq_one (by norm_num) (mem_closedBall_zero_iff.1 hx)
      rw [hGS 1 (by simp) x hxS]
      simp [gfun]

end TopComb
