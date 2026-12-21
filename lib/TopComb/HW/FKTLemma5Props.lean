module

public import TopComb.HW.FKTLemma5Pairs
public import TopComb.HW.FKTLemma6Main
public import TopComb.HW.FKTL6JoinBd

@[expose] public section

/-!
# Step B of Weber's theorem: a), d), e), f) of Lemma 5 for the collar ball (W4)

The ball `J` of Weber's Lemma 5 ([We67, §6]) is taken to be
`J = E ∪ κ ((Δ * B) × [0, η])`: the relative sublevel ball `E` of `C₄`
(`exists_weberE`) together with a thin collar over the ball `J' = Δ * B ⊆ ∂N`, where
`Δ = Φ.base λ` and `B` is a ball around `C₃` in the link sphere (`TubeFrame.exists_weberB`).
This file proves:

* `TubeFrame.joinSet_base_ball`: `Δ * B` is a PL `(d-1)`-ball with boundary `Δ * ∂B` (also when
  `Δ = ∅`, i.e. the common face is a vertex).
* `eventually_weberLemma5Props`: **a), d), e), f) of Lemma 5** for `J`, `J' = Δ * B` and `B`.
  For all small `ε` (with `E` chosen inside the complement of the closure of `∂N ∖ Δ * B`, so that
  `E ∩ ∂N ⊆ Δ * B`) and all `0 < η < 1/2`, `J` satisfies `WeberLemma5Props` as soon as it
  satisfies b) and c). The faces `Tⱼ` of d) are faces whose images miss `C₄` and the shell
  `{G ≤ (1-θ)⁻¹}` (in the situation of Lemma 6 the faces disjoint from `σ`); then `J` misses them.
  The same theorem gives `double` and `star` of `WeberLemma5Extra`: the double points on `∂J`
  lie in `∂N` (`C₄ ∩ ∂E ⊆ ∂N`, `notMem_plBoundary_of_subset`), and the images of the faces of
  the star of `σ` not containing `σ`, when they miss `C₄` and meet the collar over `Δ * B` only
  over `Δ`, meet `J` only in `∂J` off the interior of `Δ * B`
  (`mem_plBoundary_union_collar_side`, `TubeFrame.base_subset_closure_compl`).

## References

* [We67] C. Weber, *Plongements de polyèdres dans le domaine métastable*, Comment. Math. Helv. 42
  (1967) 1–27, §6.
-/

noncomputable section

open Set Filter Topology Finset Metric

namespace TopComb.HW

variable {d : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι] {a : ι → Fin d → ℝ}

namespace TubeFrame

/-- **`Δ * B` is a PL `(d-1)`-ball with boundary `Δ * ∂B`** for a PL `(m₀-1)`-ball `B` in the
link sphere (`Δ = Φ.base λ`; when the frame has one vertex, `Δ = ∅` and `Δ * B = B`). -/
theorem joinSet_base_ball {m₀ : ℕ} (Φ : TubeFrame a m₀) (hm₀ : 0 < m₀) {lam δ : ℝ}
    (hlam : 0 < lam) (hδ : 0 < δ) {B : Set (Fin d → ℝ)} (hB : IsPLBallE (m₀ - 1) B)
    (hBS : B ⊆ Φ.link δ) :
    IsPLBallE (d - 1) (joinSet (Φ.base lam) B) ∧
      plBoundary (d - 1) (joinSet (Φ.base lam) B) =
        joinSet (Φ.base lam) (plBoundary (m₀ - 1) B) := by
  have hcard := Φ.card_eq
  have hpos := Fintype.card_pos (α := ι)
  rcases (by omega : Fintype.card ι = 1 ∨ 2 ≤ Fintype.card ι) with h1 | h2
  · have hΔ := Φ.base_eq_empty h1 lam
    have hd : d - 1 = m₀ - 1 := by omega
    rw [hΔ, joinSet_empty_left, joinSet_empty_left, hd]
    exact ⟨hB, rfl⟩
  · obtain ⟨k, hk⟩ : ∃ k, Fintype.card ι = k + 2 := ⟨Fintype.card ι - 2, by omega⟩
    have hΔs := Φ.isPLSphere_base hk hlam
    have hinj := Φ.isJoinInj_base (lam := lam) hδ hBS
    have hd : d - 1 = k + (m₀ - 1) + 1 := by omega
    rw [hd]
    exact ⟨IsPLSphere.joinInt_ball hΔs hB hinj, plBoundary_joinSet_sphere hΔs hB hinj⟩

/-- **`Δ` lies in the closure of `∂N ∖ Δ * B`** when `B` is not the whole link sphere: the
segments from a point of `Δ` to a point `z₀` of the link sphere off `B` lie in `∂N`, and off `Δ`
they miss `Δ * B` (unique join coordinates). -/
theorem base_subset_closure_compl {m₀ : ℕ} (Φ : TubeFrame a m₀) {lam δ : ℝ} (hlam : 0 < lam)
    (hδ : 0 < δ) {B : Set (Fin d → ℝ)} (hBS : B ⊆ Φ.link δ) {z₀ : Fin d → ℝ}
    (hz₀ : z₀ ∈ Φ.link δ) (hz₀B : z₀ ∉ B) :
    Φ.base lam ⊆ closure ({y | Φ.gauge lam δ y = 1} \ joinSet (Φ.base lam) B) := by
  intro y hy
  have hlim : Tendsto (fun s : ℝ => AffineMap.lineMap y z₀ s) (𝓝[>] 0) (𝓝 y) := by
    have hc : Continuous (fun s : ℝ => (1 - s) • y + s • z₀) := by fun_prop
    have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simp only [sub_zero, one_smul, zero_smul, add_zero] at this
    refine this.congr fun s => ?_
    rw [AffineMap.lineMap_apply_module]
  refine mem_closure_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with s hs
  have hz₀S : ({z₀} : Set (Fin d → ℝ)) ⊆ Φ.link δ := singleton_subset_iff.2 hz₀
  have hseg : AffineMap.lineMap y z₀ s ∈ joinSet (Φ.base lam) {z₀} :=
    Or.inr (mem_iUnion₂.2 ⟨y, hy, mem_iUnion₂.2 ⟨z₀, rfl, by
      rw [segment_eq_image_lineMap]; exact ⟨s, ⟨hs.1.le, hs.2.le⟩, rfl⟩⟩⟩)
  refine ⟨(Φ.gauge_eq_one_iff hlam hδ _).2 (joinSet_mono_right hz₀S hseg), fun hD => ?_⟩
  have h := Φ.inter_joinSet_base hδ hBS hz₀S ⟨hD, hseg⟩
  have hω : Φ.ω (AffineMap.lineMap y z₀ s) = 0 := by
    rcases h with (h | h) | h
    · exact h.1
    · exact absurd (h.2 ▸ h.1) hz₀B
    · obtain ⟨x, -, h⟩ := mem_iUnion₂.1 h
      obtain ⟨z, ⟨hzB, hz⟩, -⟩ := mem_iUnion₂.1 h
      exact absurd (hz ▸ hzB) hz₀B
  rw [Φ.ω.apply_lineMap, hy.1, AffineMap.lineMap_apply_module] at hω
  simp only [smul_zero, zero_add] at hω
  have := congrArg norm hω
  rw [norm_smul, hz₀.2, norm_zero, Real.norm_eq_abs, abs_of_pos hs.1] at this
  exact (mul_pos hs.1 hδ).ne' this

end TubeFrame

/-- **A full-dimensional PL ball inside another keeps its interior points interior**: a point of
`E` off `∂E` is off `∂J` when `E ⊆ J` (boundaries of full-dimensional balls are frontiers). -/
theorem notMem_plBoundary_of_subset {s : ℕ} {E J : Set (Fin s → ℝ)} (hE : IsPLBallE s E)
    (hJ : IsPLBallE s J) (hEJ : E ⊆ J) {x : Fin s → ℝ} (hxE : x ∈ E)
    (hx : x ∉ plBoundary s E) : x ∉ plBoundary s J := by
  have hEc : IsClosed E := hE.isCompactPolyhedron'.isCompact.isClosed
  have hJc : IsClosed J := hJ.isCompactPolyhedron'.isCompact.isClosed
  rw [plBoundary_eq_frontier hE hEc, frontier] at hx
  rw [plBoundary_eq_frontier hJ hJc, frontier]
  have hint : x ∈ interior E := by
    by_contra h
    exact hx ⟨subset_closure hxE, h⟩
  exact fun h => h.2 (interior_mono hEJ hint)

section CollarSide

variable {m : ℕ} {Q L : Set (Fin (m + 2) → ℝ)} {κ : (Fin (m + 2) → ℝ) × ℝ → Fin (m + 2) → ℝ}
  {ρ : (Fin (m + 2) → ℝ) → (Fin (m + 2) → ℝ) × ℝ} {g : (Fin (m + 2) → ℝ) → ℝ}

/-- **The side of the collar ball**: in `J = E ∪ κ (D × [0, η])` (`E` a product along the half
collar with `E ∩ L ⊆ D`), the points `κ (y, t)`, `0 ≤ t ≤ η`, over a point `y ∈ D` in the closure
of `L ∖ D` lie in `∂J` (they are limits of the points `κ (z, t)`, `z ∈ L ∖ D`, which miss `J`). -/
theorem mem_plBoundary_union_collar_side (hc : RelRegNbhd.IsTwoSidedCollar Q L κ ρ g)
    {E D : Set (Fin (m + 2) → ℝ)}
    (hEprod : ∀ y ∈ L, ∀ t ∈ Icc (0 : ℝ) (1 / 2), (κ (y, t) ∈ E ↔ y ∈ E))
    (hED : E ∩ L ⊆ D) (hDL : D ⊆ L) {η : ℝ} (hη2 : η < 1 / 2)
    (hJ : IsPLBallE (m + 2) (E ∪ κ '' (D ×ˢ Icc 0 η))) {y : Fin (m + 2) → ℝ} (hyD : y ∈ D)
    (hy : y ∈ closure (L \ D)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) η) :
    κ (y, t) ∈ plBoundary (m + 2) (E ∪ κ '' (D ×ˢ Icc 0 η)) := by
  have hJc : IsClosed (E ∪ κ '' (D ×ˢ Icc 0 η)) := hJ.isCompactPolyhedron'.isCompact.isClosed
  rw [plBoundary_eq_frontier hJ hJc, frontier]
  have htI : t ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hyL := hDL hyD
  refine ⟨subset_closure (Or.inr ⟨(y, t), ⟨hyD, ht⟩, rfl⟩), fun hint => ?_⟩
  have hκc : ContinuousOn (fun z => κ (z, t)) L :=
    hc.plκ.continuousOn.comp (continuousOn_id.prodMk continuousOn_const) fun z hz => ⟨hz, htI⟩
  obtain ⟨u, hu, hyu, hus⟩ := mem_nhdsWithin.1
    ((hκc y hyL).preimage_mem_nhdsWithin (isOpen_interior.mem_nhds hint))
  obtain ⟨z, hzu, hzL, hzD⟩ := mem_closure_iff.1 hy u hu hyu
  have hzJ : κ (z, t) ∈ E ∪ κ '' (D ×ˢ Icc 0 η) := interior_subset (hus ⟨hzu, hzL⟩)
  rcases hzJ with hzE | ⟨⟨z', t'⟩, ⟨hz'D, ht'⟩, he⟩
  · exact hzD (hED ⟨(hEprod z hzL t ⟨ht.1, by linarith [ht.2]⟩).1 hzE, hzL⟩)
  · have h1 := hc.ρκ (z', t') ⟨hDL hz'D, by linarith [ht'.1], by linarith [ht'.2]⟩
    have h2 := hc.ρκ (z, t) ⟨hzL, htI⟩
    rw [he] at h1
    rw [h1] at h2
    obtain ⟨h3, -⟩ := Prod.mk.inj h2
    rw [h3] at hz'D
    exact hzD hz'D

end CollarSide

/-- **a), d), e), f) of Weber's Lemma 5 for the collar ball** ([We67, §6]). Let `κ` be a
two-sided collar of `∂N = {G = 1}` in the cube
`closedBall 0 R` with outer side `{g ≥ 0} = {G ≥ 1}` and `{g ≤ 1} = {G ≤ (1-θ)⁻¹}`; let `C`
(Weber's `C₄`) meet `∂N` in a collapsible `A` (Weber's `C₃`), with the relative sublevel balls
`E = weberE G R ψ ε` of `exists_weberE`; let `B` be a PL ball of the link sphere with `A` in its
interior, the link double set `f(Λ_σ) ∩ f(Λ_τ)` in `A`, and `B ∩ f(Λ_σ)`, `B ∩ f(Λ_τ)` proper
balls (as `TubeFrame.exists_weberB` gives); let the double set `f(B₂ᵖ) ∩ f(τ₂)` lie in `C`, and the
images of the faces `Tⱼ` be closed and miss `C` and the shell `{G ≤ (1-θ)⁻¹}` of the cube. Then
for all small `ε` and all `0 < η < 1/2`, `J = E ∪ κ ((Δ * B) × [0, η])`, `J' = Δ * B` and `B`
satisfy a), d), e), f); with b) and c) they satisfy `WeberLemma5Props`. -/
theorem eventually_weberLemma5Props {N m₀ : ℕ} (Φ : TubeFrame a m₀) (hm₀ : 0 < m₀)
    (hd2 : 2 ≤ d) {lam δ θ R : ℝ} (hlam : 0 < lam) (hδ : 0 < δ)
    {κ : (Fin d → ℝ) × ℝ → Fin d → ℝ} {ρ' : (Fin d → ℝ) → (Fin d → ℝ) × ℝ}
    {g : (Fin d → ℝ) → ℝ}
    (hc : RelRegNbhd.IsTwoSidedCollar (closedBall 0 R) {z | Φ.gauge lam δ z = 1} κ ρ' g)
    (hg0 : ∀ x ∈ closedBall (0 : Fin d → ℝ) R, (0 ≤ g x ↔ 1 ≤ Φ.gauge lam δ x))
    (hg1 : ∀ x ∈ closedBall (0 : Fin d → ℝ) R, (g x ≤ 1 ↔ Φ.gauge lam δ x ≤ (1 - θ)⁻¹))
    (f : (Fin (N + 1) → ℝ) → Fin d → ℝ) (b : Fin (N + 1) → ℝ) (σ τ : Finset (Fin (N + 1)))
    {r : ℕ} (T : Fin r → Finset (Fin (N + 1))) {C A B : Set (Fin d → ℝ)}
    (hcolA : ∃ z, Collapses A {z}) (hCA : C ∩ {z | Φ.gauge lam δ z = 1} = A)
    {ψ : (Fin d → ℝ) → ℝ} (hψpl : TauCeti.IsPiecewiseAffineOn ψ (closedBall 0 R))
    (hψ0 : ∀ x ∈ closedBall (0 : Fin d → ℝ) R, 0 ≤ ψ x)
    (hψZ : ∀ x ∈ closedBall (0 : Fin d → ℝ) R, 1 ≤ Φ.gauge lam δ x → (ψ x = 0 ↔ x ∈ C))
    (hE : ∀ U : Set (Fin d → ℝ), IsOpen U → C ⊆ U → ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      IsPLBallE d (weberE (Φ.gauge lam δ) R ψ ε) ∧
      weberE (Φ.gauge lam δ) R ψ ε ⊆ U ∧ C ⊆ weberE (Φ.gauge lam δ) R ψ ε ∧
      C ∩ plBoundary d (weberE (Φ.gauge lam δ) R ψ ε) ⊆ {z | Φ.gauge lam δ z = 1} ∧
      ∀ y ∈ {z | Φ.gauge lam δ z = 1}, ∀ t ∈ Icc (0 : ℝ) (1 / 2),
        (κ (y, t) ∈ weberE (Φ.gauge lam δ) R ψ ε ↔ y ∈ weberE (Φ.gauge lam δ) R ψ ε))
    (hB : IsPLBallE (m₀ - 1) B) (hBS : B ⊆ Φ.link δ) (hAB : A ⊆ B \ plBoundary (m₀ - 1) B)
    (hY : f '' {x | x ∈ face σ ∧ f x ∈ Φ.link δ} ∩ f '' {x | x ∈ face τ ∧ f x ∈ Φ.link δ} ⊆ A)
    (hBσ : IsProperBallPair (m₀ - 1) (#σ - #(σ ∩ τ) - 1) B
      (B ∩ f '' {x | x ∈ face σ ∧ f x ∈ Φ.link δ}))
    (hBτ : IsProperBallPair (m₀ - 1) (#τ - #(σ ∩ τ) - 1) B
      (B ∩ f '' {x | x ∈ face τ ∧ f x ∈ Φ.link δ}))
    (hX : f '' (face σ ∩ {x | 1 ≤ Φ.gauge lam δ (f x)}) ∩
      f '' outerSlice (face τ) b {x | x ∈ face τ ∧ f x ∈ Φ.link δ}
        (fun x => Φ.gauge lam δ (f x)) ⊆ C)
    (hTc : ∀ j, IsClosed (f '' face (T j))) (hTC : ∀ j, Disjoint C (f '' face (T j)))
    (hTN : ∀ j, Disjoint (f '' face (T j))
      {z | z ∈ closedBall (0 : Fin d → ℝ) R ∧ Φ.gauge lam δ z ≤ (1 - θ)⁻¹})
    (K : Cx N) (hstar : ∀ T ∈ K.faces, ¬ σ ⊆ T → (∃ T' ∈ K.faces, σ ⊆ T' ∧ T ⊆ T') →
      IsClosed (f '' face T) ∧ Disjoint C (f '' face T) ∧
      ∀ y ∈ joinSet (Φ.base lam) B, ∀ t ∈ Icc (0 : ℝ) (1 / 2), κ (y, t) ∈ f '' face T →
        y ∈ Φ.base lam)
    (hz₀ : ∃ z ∈ Φ.link δ, z ∉ B) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ η : ℝ, 0 < η → η < 1 / 2 →
      f '' (face σ ∩ {x | 1 ≤ Φ.gauge lam δ (f x)}) ∩
          f '' outerSlice (face τ) b {x | x ∈ face τ ∧ f x ∈ Φ.link δ}
            (fun x => Φ.gauge lam δ (f x)) ∩
          plBoundary d (weberE (Φ.gauge lam δ) R ψ ε ∪
            κ '' (joinSet (Φ.base lam) B ×ˢ Icc 0 η)) ⊆ {y | Φ.gauge lam δ y = 1} ∧
      (∀ T ∈ K.faces, ¬ σ ⊆ T → (∃ T' ∈ K.faces, σ ⊆ T' ∧ T ⊆ T') →
        (weberE (Φ.gauge lam δ) R ψ ε ∪ κ '' (joinSet (Φ.base lam) B ×ˢ Icc 0 η)) ∩
            f '' face T ⊆
          plBoundary d (weberE (Φ.gauge lam δ) R ψ ε ∪
              κ '' (joinSet (Φ.base lam) B ×ˢ Icc 0 η)) \
            (joinSet (Φ.base lam) B \ plBoundary (d - 1) (joinSet (Φ.base lam) B))) ∧
      (IsProperBallPair d (#τ - #(σ ∩ τ))
        (weberE (Φ.gauge lam δ) R ψ ε ∪ κ '' (joinSet (Φ.base lam) B ×ˢ Icc 0 η))
        ((weberE (Φ.gauge lam δ) R ψ ε ∪ κ '' (joinSet (Φ.base lam) B ×ˢ Icc 0 η)) ∩
          f '' outerSlice (face τ) b {x | x ∈ face τ ∧ f x ∈ Φ.link δ}
            (fun x => Φ.gauge lam δ (f x))) →
      IsProperBallPair d (#σ - 1)
        (weberE (Φ.gauge lam δ) R ψ ε ∪ κ '' (joinSet (Φ.base lam) B ×ˢ Icc 0 η))
        ((weberE (Φ.gauge lam δ) R ψ ε ∪ κ '' (joinSet (Φ.base lam) B ×ˢ Icc 0 η)) ∩
          f '' (face σ ∩ {x | 1 ≤ Φ.gauge lam δ (f x)})) →
      WeberLemma5Props Φ lam δ f b σ τ T
        (weberE (Φ.gauge lam δ) R ψ ε ∪ κ '' (joinSet (Φ.base lam) B ×ˢ Icc 0 η))
        (joinSet (Φ.base lam) B) B) := by
  classical
  obtain ⟨n, rfl⟩ : ∃ n, m₀ = n + 1 := ⟨m₀ - 1, by omega⟩
  obtain ⟨r', hr'⟩ : ∃ r', Fintype.card ι = r' + 1 :=
    ⟨Fintype.card ι - 1, by have := Fintype.card_pos (α := ι); omega⟩
  have hcard := Φ.card_eq
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 2 := ⟨d - 2, by omega⟩
  have hrn : r' + n = m + 1 := by omega
  have hB' : IsPLBallE n B := by simpa using hB
  set G := Φ.gauge lam δ with hGdef
  set L := {z | G z = 1} with hLdef
  set D := joinSet (Φ.base lam) B with hDdef
  have hDb := Φ.joinSet_base_ball (Nat.succ_pos n) hlam hδ hB hBS
  have hDball : IsPLBallE (m + 1) D := by simpa using hDb.1
  have hDbd : plBoundary (m + 1) D = joinSet (Φ.base lam) (plBoundary n B) := by
    simpa using hDb.2
  have hDL : D ⊆ L := fun y hy =>
    (Φ.gauge_eq_one_iff hlam hδ y).2 (joinSet_mono_right hBS hy)
  have hLc : IsClosed L := hc.polyL.isCompact.isClosed
  have hM : IsPLManifold (m + 1) L := by
    have := Φ.isPLSphere_level hr' hlam hδ
    rw [hrn] at this
    exact this.isPLManifold
  have hAL : A ⊆ L := by rw [← hCA]; exact inter_subset_right
  -- the points of `A` are interior points of `D` in `∂N`
  have hAint : ∀ x ∈ A, x ∉ closure (L \ D) := by
    intro x hxA hcl
    have hxB := hAB hxA
    have hxD : x ∈ D := Or.inl (Or.inr hxB.1)
    have hxbd : x ∉ plBoundary (m + 1) D := by
      rw [hDbd]
      intro h
      exact hxB.2 (Φ.link_inter_joinSet_base hδ
        (fun z hz => hBS (plBoundary_subset _ _ hz)) ⟨hBS hxB.1, h⟩)
    have hnb := UKCollar.mem_nhdsWithin_of_not_mem_plBoundary hM hDball hDL hxD hxbd
    obtain ⟨u, hu, hxu, huD⟩ := mem_nhdsWithin.1 hnb
    obtain ⟨z, hzu, hzL, hzD⟩ := mem_closure_iff.1 hcl u hu hxu
    exact hzD (huD ⟨hzu, hzL⟩)
  -- the open set in which `E` is chosen
  set SF := {T | T ∈ K.faces ∧ ¬ σ ⊆ T ∧ ∃ T' ∈ K.faces, σ ⊆ T' ∧ T ⊆ T'} with hSFdef
  set U := (closure (L \ D))ᶜ ∩ (⋃ j, f '' face (T j))ᶜ ∩ (⋃ T ∈ SF, f '' face T)ᶜ
    with hUdef
  have hUo : IsOpen U :=
    (isClosed_closure.isOpen_compl.inter (isClosed_iUnion_of_finite hTc).isOpen_compl).inter
      ((Set.toFinite SF).isClosed_biUnion
        fun T hT => (hstar T hT.1 hT.2.1 hT.2.2).1).isOpen_compl
  have hCU : C ⊆ U := by
    intro x hxC
    refine ⟨⟨fun hcl => ?_, ?_⟩, ?_⟩
    · have hxL : x ∈ L := closure_minimal sdiff_subset hLc hcl
      exact hAint x (by rw [← hCA]; exact ⟨hxC, hxL⟩) hcl
    · simp only [mem_compl_iff, mem_iUnion, not_exists]
      exact fun j hj => Set.disjoint_left.1 (hTC j) hxC hj
    · intro h
      obtain ⟨T, hT, hxT⟩ := mem_iUnion₂.1 h
      exact Set.disjoint_left.1 (hstar T hT.1 hT.2.1 hT.2.2).2.1 hxC hxT
  have hψA : ∀ y, G y = 1 → (ψ y = 0 ↔ y ∈ A) := by
    intro y hy
    rw [hψZ y (hc.subset hy) hy.ge, ← hCA]
    exact ⟨fun h => ⟨h, hy⟩, fun h => h.1⟩
  have hbot := Φ.eventually_bottom_ball hr' (by omega) hlam hδ hψpl hc.subset
    (fun y hy => hψ0 y (hc.subset hy)) hAL hψA hcolA isOpen_univ (subset_univ _)
  filter_upwards [hE U hUo hCU, hbot] with ε hε1 hε2
  obtain ⟨hEb, hEU, hCE, hCbd, hEprod⟩ := hε1
  obtain ⟨hE'b, -, -, -⟩ := hε2
  intro η hη hη2
  set E := weberE G R ψ ε with hEdef
  have hEL : E ∩ L = {y | y ∈ L ∧ ψ y ≤ ε} := by
    ext y
    exact ⟨fun h => ⟨h.2, h.1.2.2⟩, fun h => ⟨⟨hc.subset h.1, h.1.ge, h.2⟩, h.1⟩⟩
  have hE' : IsPLBallE (m + 1) (E ∩ L) := by rw [hEL, ← hrn]; exact hE'b
  have hED : E ∩ L ⊆ D := by
    rintro y ⟨hyE, hyL⟩
    by_contra hyD
    exact (hEU hyE).1.1 (subset_closure ⟨hyL, hyD⟩)
  have hEQ : E ⊆ closedBall 0 R := fun x hx => hx.1
  have hEg : ∀ x ∈ E, 0 ≤ g x := fun x hx => (hg0 x hx.1).2 hx.2.1
  obtain ⟨hJb, hJL, hDJ⟩ :=
    isPLBallE_union_collar hc hEb hEQ hEg hEprod hE' hDball hDL hED hη hη2
  -- the slab lies in the cube, in `{0 ≤ g ≤ η}`
  have hslab : ∀ p ∈ D ×ˢ Icc (0 : ℝ) η, κ p ∈ closedBall (0 : Fin (m + 2) → ℝ) R ∧
      0 ≤ g (κ p) ∧ g (κ p) ≤ η := by
    rintro ⟨z, t⟩ ⟨hzD, ht⟩
    have hp : (z, t) ∈ L ×ˢ Icc (-1 : ℝ) 1 :=
      ⟨hDL hzD, (by linarith [ht.1]), (by linarith [ht.2])⟩
    rw [hc.gκ _ hp]
    exact ⟨hc.mapsTo hp, ht.1, ht.2⟩
  obtain ⟨z₀, hz₀S, hz₀B⟩ := hz₀
  have hcl := Φ.base_subset_closure_compl hlam hδ hBS hz₀S hz₀B
  refine ⟨?_, ?_, fun hbτ hbσ => ?_⟩
  · -- the double points on `∂J` lie in `∂N`
    rintro y ⟨⟨hy1, hy2⟩, hyJ⟩
    by_contra hyL
    have hyC := hX ⟨hy1, hy2⟩
    exact notMem_plBoundary_of_subset hEb hJb subset_union_left (hCE hyC)
      (fun h => hyL (hCbd ⟨hyC, h⟩)) hyJ
  · -- the images of the star faces not containing `σ` meet `J` only on the side of the collar
    rintro T hTK hσT hT' y ⟨hyJ, hyT⟩
    obtain ⟨-, -, hTD⟩ := hstar T hTK hσT hT'
    rcases hyJ with hyE | ⟨⟨z, t⟩, ⟨hzD, ht⟩, rfl⟩
    · exact absurd (mem_iUnion₂.2 ⟨T, ⟨hTK, hσT, hT'⟩, hyT⟩) (hEU hyE).2
    · have hzΔ := hTD z hzD t ⟨ht.1, by linarith [ht.2]⟩ hyT
      refine ⟨mem_plBoundary_union_collar_side hc hEprod hED hDL hη2 hJb hzD (hcl hzΔ) ht, ?_⟩
      rintro ⟨hD1, hD2⟩
      rw [show m + 2 - 1 = m + 1 from rfl, hDbd] at hD2
      have hp : (z, t) ∈ L ×ˢ Icc (-1 : ℝ) 1 :=
        ⟨hDL hzD, (by linarith [ht.1]), (by linarith [ht.2])⟩
      rcases ht.1.eq_or_lt with h0 | h0
      · subst h0
        rw [hc.zero z (hDL hzD)] at hD2
        exact hD2 (Or.inl (Or.inl hzΔ))
      · have hg := hc.g_eq_zero (hDL hD1)
        rw [hc.gκ _ hp] at hg
        exact h0.ne' hg
  unfold WeberLemma5Props
  dsimp only
  refine ⟨?_, hJb, hJL.symm, by simpa using hDball, hDJ, hbτ, hbσ, ?_, ?_, ?_, by simpa using hB,
    subset_rfl, hY.trans hAB, hBσ, hBτ⟩
  · -- a) `J ⊆ {G ≥ 1}`
    rintro y (hyE | ⟨p, hp, rfl⟩)
    · exact hyE.2.1
    · obtain ⟨hQ, hg, -⟩ := hslab p hp
      exact (hg0 _ hQ).1 hg
  · -- d) `J` misses the images of the faces `Tⱼ`
    rintro j y ⟨hyJ, hyT⟩
    exfalso
    rcases hyJ with hyE | ⟨p, hp, rfl⟩
    · exact (hEU hyE).1.2 (mem_iUnion.2 ⟨j, hyT⟩)
    · obtain ⟨hQ, -, hg⟩ := hslab p hp
      exact Set.disjoint_left.1 (hTN j) hyT ⟨hQ, (hg1 _ hQ).1 (by linarith)⟩
  · -- e) the double set lies in `C₄ ⊆ E ⊆ J`
    exact fun y hy => Or.inl (hCE (hX hy))
  · -- f) `B ⊆ J' ∩ S`
    exact fun y hy => ⟨Or.inl (Or.inr hy), hBS hy⟩

end TopComb.HW
