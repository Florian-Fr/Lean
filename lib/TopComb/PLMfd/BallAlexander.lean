module

public import TopComb.Unknot.BallComplement
public import TopComb.Unknot.CubeChart
public import TopComb.Unknot.CubeBridge
public import TopComb.PLMfd.Cone

@[expose] public section

/-!
# Alexander's trick rel boundary; a cube times a ball

* `TopComb.exists_plEquiv_rel_plBoundary`: **Alexander's trick rel boundary**. Two PL `(n+1)`-balls
  with the same boundary are PL homeomorphic by a map fixing the boundary pointwise (cone the
  boundary map in the cross-polytope model, `TopComb.PLEquiv.exists_coneExtension`).
* `TopComb.IsPLBallE.unitCube_prod`: `[0,1]^m × B` is a PL `(m+p)`-ball when `B` is a PL `p`-ball.
-/

noncomputable section

open Set Metric TauCeti TopComb

namespace TopComb

/-! ### Alexander's trick rel boundary -/

section Alexander

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The cross-polytope chart of a PL ball, carrying the cross-polytope sphere onto the boundary. -/
theorem exists_crossChart {n : ℕ} {B : Set E} (hB : IsPLBallE n B) :
    ∃ e : PLEquiv (crossBall n) B, ∀ z : crossBall n,
      (e.toHomeomorph z : E) ∈ plBoundary n B ↔ (z : Fin n → ℝ) ∈ crossSphere n := by
  obtain ⟨e₀⟩ := hB
  obtain ⟨c, -, -⟩ := exists_plEquiv_crossBall_cube n
  let e := c.trans ((plEquivCubeBall n).symm.trans e₀)
  refine ⟨e, fun z => ?_⟩
  rw [e.image_plBoundary (isPLBall_crossBall n) z, plBoundary_crossBall]

/-- **Alexander's trick rel boundary.** Two PL `(n+1)`-balls with the same boundary are PL
homeomorphic by a map that fixes the boundary pointwise. -/
theorem exists_plEquiv_rel_plBoundary {n : ℕ} {B₁ B₂ : Set E} (h₁ : IsPLBallE (n + 1) B₁)
    (h₂ : IsPLBallE (n + 1) B₂) (hb : plBoundary (n + 1) B₁ = plBoundary (n + 1) B₂) :
    ∃ Φ : PLEquiv B₁ B₂, ∀ y (hy : y ∈ B₁), y ∈ plBoundary (n + 1) B₁ →
      (Φ.toHomeomorph ⟨y, hy⟩ : E) = y := by
  obtain ⟨e₁, he₁⟩ := exists_crossChart h₁
  obtain ⟨e₂, he₂⟩ := exists_crossChart h₂
  obtain ⟨f₁, g₁, hf₁, hg₁, hf₁m, hg₁m, hgf₁, hfg₁, hf₁e, hg₁e⟩ := UKCollar.exists_maps' e₁
  obtain ⟨f₂, g₂, hf₂, hg₂, hf₂m, hg₂m, hgf₂, hfg₂, hf₂e, hg₂e⟩ := UKCollar.exists_maps' e₂
  have hS := crossSphere_subset_crossBall (q := n + 1)
  -- boundary behaviour of the charts
  have hb₁ : ∀ z ∈ crossBall (n + 1), f₁ z ∈ plBoundary (n + 1) B₁ ↔ z ∈ crossSphere (n + 1) :=
    fun z hz => by rw [hf₁e z hz]; exact he₁ ⟨z, hz⟩
  have hb₂ : ∀ y ∈ B₂, g₂ y ∈ crossSphere (n + 1) ↔ y ∈ plBoundary (n + 1) B₂ := fun y hy => by
    have := he₂ ⟨g₂ y, hg₂m hy⟩
    rw [← hf₂e _ (hg₂m hy), hfg₂ y hy] at this
    exact this.symm
  have hb₁' : ∀ y ∈ B₁, g₁ y ∈ crossSphere (n + 1) ↔ y ∈ plBoundary (n + 1) B₁ := fun y hy => by
    have := he₁ ⟨g₁ y, hg₁m hy⟩
    rw [← hf₁e _ (hg₁m hy), hfg₁ y hy] at this
    exact this.symm
  have hb₂' : ∀ z ∈ crossBall (n + 1), f₂ z ∈ plBoundary (n + 1) B₂ ↔ z ∈ crossSphere (n + 1) :=
    fun z hz => by rw [hf₂e z hz]; exact he₂ ⟨z, hz⟩
  -- the boundary map `g₂ ∘ f₁` of the cross-polytope sphere
  have hu : MapsTo (g₂ ∘ f₁) (crossSphere (n + 1)) (crossSphere (n + 1)) := fun z hz => by
    have h1 := (hb₁ z (hS hz)).2 hz
    rw [hb] at h1
    exact (hb₂ _ (plBoundary_subset _ _ h1)).2 h1
  have hv : MapsTo (g₁ ∘ f₂) (crossSphere (n + 1)) (crossSphere (n + 1)) := fun z hz => by
    have h1 := (hb₂' z (hS hz)).2 hz
    rw [← hb] at h1
    exact (hb₁' _ (plBoundary_subset _ _ h1)).2 h1
  have hfB : ∀ z ∈ crossSphere (n + 1), f₁ z ∈ B₂ := fun z hz => by
    have h1 := (hb₁ z (hS hz)).2 hz
    rw [hb] at h1
    exact plBoundary_subset _ _ h1
  have hfB' : ∀ z ∈ crossSphere (n + 1), f₂ z ∈ B₁ := fun z hz => by
    have h1 := (hb₂' z (hS hz)).2 hz
    rw [← hb] at h1
    exact plBoundary_subset _ _ h1
  let g : PLEquiv (crossSphere (n + 1)) (crossSphere (n + 1)) :=
    PLEquiv.ofInverse (g₂ ∘ f₁) (g₁ ∘ f₂)
      (hg₂.comp (hf₁.mono hS) fun z hz => hfB z hz)
      (hg₁.comp (hf₂.mono hS) fun z hz => hfB' z hz) hu hv
      (fun z hz => by
        simp only [Function.comp_apply]
        rw [hfg₂ _ (hfB z hz), hgf₁ z (hS hz)])
      (fun z hz => by
        simp only [Function.comp_apply]
        rw [hfg₁ _ (hfB' z hz), hgf₂ z (hS hz)])
  obtain ⟨Φ₀, hΦ₀⟩ := g.exists_coneExtension (isPLSphere_crossSphere n)
    (isConeInjective_zero_crossSphere (n + 1)) (isConeInjective_zero_crossSphere (n + 1))
  have hcone := coneSet_zero_crossSphere (Nat.succ_pos n)
  let Φ₁ := Φ₀.cast hcone hcone
  refine ⟨e₁.symm.trans (Φ₁.trans e₂), fun y hy hyb => ?_⟩
  set z := e₁.toHomeomorph.symm ⟨y, hy⟩ with hzdef
  have hzy : f₁ z = y := by
    rw [hf₁e _ z.2]
    simp [hzdef]
  have hzS : (z : Fin (n + 1) → ℝ) ∈ crossSphere (n + 1) := (hb₁ z z.2).1 (hzy ▸ hyb)
  have hz1 : (1 : ℝ) • (z : Fin (n + 1) → ℝ) + ((1 : ℝ) - 1) • (0 : Fin (n + 1) → ℝ) = z := by
    simp
  have hx : (1 : ℝ) • (z : Fin (n + 1) → ℝ) + ((1 : ℝ) - 1) • (0 : Fin (n + 1) → ℝ) ∈
      coneSet 0 (crossSphere (n + 1)) := by
    rw [hz1, hcone]
    exact z.2
  have h1 := hΦ₀ z hzS 1 ⟨zero_le_one, le_rfl⟩ hx
  have h2 : (Φ₁.toHomeomorph z : Fin (n + 1) → ℝ) = g₂ y := by
    rw [PLEquiv.cast_apply]
    have e1 : ∀ h, (⟨(z : Fin (n + 1) → ℝ), h⟩ : coneSet 0 (crossSphere (n + 1))) =
        ⟨_, hx⟩ := fun h => Subtype.ext hz1.symm
    rw [e1, h1]
    simp only [one_smul, sub_self, zero_smul, add_zero]
    show g₂ (f₁ z) = g₂ y
    rw [hzy]
  change (e₂.toHomeomorph (Φ₁.toHomeomorph z) : E) = y
  rw [← hf₂e _ (Φ₁.toHomeomorph z).2, h2, hfg₂ y (plBoundary_subset _ _ (hb ▸ hyb))]

end Alexander

/-! ### A PL ball times a cube -/

section Prod

/-- `[0,1]^m × B` inside `ℝ^{m+a}`. -/
def cubeProd (m a : ℕ) (B : Set (Fin a → ℝ)) : Set (Fin (m + a) → ℝ) :=
  {z | (splitCLM m a z).1 ∈ unitCube m ∧ (splitCLM m a z).2 ∈ B}

theorem mem_unitCube_split {m p : ℕ} (z : Fin (m + p) → ℝ) :
    z ∈ unitCube (m + p) ↔ (splitCLM m p z).1 ∈ unitCube m ∧ (splitCLM m p z).2 ∈ unitCube p := by
  simp only [mem_unitCube_iff, splitCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
    AddHom.coe_mk]
  constructor
  · intro h
    exact ⟨fun i => h _, fun j => h _⟩
  · rintro ⟨h1, h2⟩ i
    cases i using Fin.addCases with
    | left i => exact h1 i
    | right j => exact h2 j

theorem isPLOn_clm {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
    [NormedSpace ℝ G] (L : F →L[ℝ] G) (s : Set F) : TauCeti.IsPLOn L s :=
  (isPLOn_continuousAffineMap L.toContinuousAffineMap s).congr fun _ _ => rfl

/-- **A cube times a PL ball is a PL ball.** -/
theorem IsPLBallE.unitCube_prod {m a p : ℕ} {B : Set (Fin a → ℝ)} (hB : IsPLBallE p B) :
    IsPLBallE (m + p) (cubeProd m a B) := by
  obtain ⟨e⟩ := hB
  obtain ⟨f, g, hf, hg, hfm, hgm, hgf, hfg, -, -⟩ := UKCollar.exists_maps' e
  let F : (Fin (m + p) → ℝ) → Fin (m + a) → ℝ :=
    fun z => appendCLM m a ((splitCLM m p z).1, f (splitCLM m p z).2)
  let G : (Fin (m + a) → ℝ) → Fin (m + p) → ℝ :=
    fun w => appendCLM m p ((splitCLM m a w).1, g (splitCLM m a w).2)
  have hF : TauCeti.IsPLOn F (unitCube (m + p)) := by
    have h1 : TauCeti.IsPLOn (fun z => (splitCLM m p z).1) (unitCube (m + p)) :=
      isPLOn_clm ((ContinuousLinearMap.fst ℝ _ _).comp (splitCLM m p)) _
    have h2 : TauCeti.IsPLOn (fun z => f (splitCLM m p z).2) (unitCube (m + p)) :=
      hf.comp (isPLOn_clm ((ContinuousLinearMap.snd ℝ _ _).comp (splitCLM m p)) _)
        fun z hz => ((mem_unitCube_split z).1 hz).2
    exact (isPLOn_clm (appendCLM m a) univ).comp (h1.prodMk h2) fun _ _ => mem_univ _
  have hG : TauCeti.IsPLOn G (cubeProd m a B) := by
    have h1 : TauCeti.IsPLOn (fun w => (splitCLM m a w).1) (cubeProd m a B) :=
      isPLOn_clm ((ContinuousLinearMap.fst ℝ _ _).comp (splitCLM m a)) _
    have h2 : TauCeti.IsPLOn (fun w => g (splitCLM m a w).2) (cubeProd m a B) :=
      hg.comp (isPLOn_clm ((ContinuousLinearMap.snd ℝ _ _).comp (splitCLM m a)) _)
        fun w hw => hw.2
    exact (isPLOn_clm (appendCLM m p) univ).comp (h1.prodMk h2) fun _ _ => mem_univ _
  refine ⟨PLEquiv.ofInverse F G hF hG ?_ ?_ ?_ ?_⟩
  · intro z hz
    have := (mem_unitCube_split z).1 hz
    refine ⟨?_, ?_⟩ <;> simp only [F, splitCLM_appendCLM]
    · exact this.1
    · exact hfm this.2
  · intro w hw
    rw [mem_unitCube_split]
    simp only [G, splitCLM_appendCLM]
    exact ⟨hw.1, hgm hw.2⟩
  · intro z hz
    have := (mem_unitCube_split z).1 hz
    simp only [F, G, splitCLM_appendCLM]
    rw [hgf _ this.2]
    exact appendCLM_splitCLM z
  · intro w hw
    simp only [F, G, splitCLM_appendCLM]
    rw [hfg _ hw.2]
    exact appendCLM_splitCLM w

end Prod

end TopComb
