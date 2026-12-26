module

public import TopComb.LowestHandles.Slides

/-!
# A critical point whose attaching sphere represents a given class

Let `f` be a Morse function on a strip `W = f⁻¹[a, b]` with the simply connected lower end
`A = f⁻¹(a)`, let all critical points have an index `≥ ℓ`, and let `x ≠ 0` be a class in `H_ℓ(A)`
that vanishes in `H_ℓ(W)`. In the sublevel set above the points of index `ℓ` the class `x` is an
integral combination of the classes of the attaching spheres of the points of index `ℓ + 1`. Handle
slides simplify the coefficients by the Euclidean algorithm, until only one point `q` remains. The
point `q` can then be separated from the points of index `ℓ`.

* `TopComb.LowestHandles.exists_multiple`: after handle slides the class is a multiple of the class
  of one attaching sphere;
* `TopComb.LowestHandles.exists_lowering_class`: a point of index `ℓ + 1` is lowered, so that the
  class of its attaching sphere vanishes below the next level;
* `TopComb.LowestHandles.exists_single_handle`: there are a modification `g` and a level `d` such
  that `g` has only one critical point below `d`, and `x` is the boundary of a class of `g⁻¹[a, d]`.
-/

@[expose] public section

noncomputable section

open Set Filter CategoryTheory Limits DifferentialGeometry.Topology
  DifferentialGeometry.Topology.Homology DifferentialGeometry.Topology.Morse
  DifferentialGeometry.Topology.Morse.Handle.Middle.Homology

open scoped Manifold ContDiff

namespace TopComb.LowestHandles

/-- **The Euclidean step** for an integral combination: if `d' q₁ = d q₁ + δ d q₂`, and `d'` agrees
with `d` elsewhere, then a combination of the `d q` is a combination of the `d' q` whose coefficient
at `q₂` is diminished by `δ` times the coefficient at `q₁`. -/
theorem sum_slide {G : Type*} [AddCommGroup G] {ι : Type*} [DecidableEq ι] {Q : Finset ι}
    {q₁ q₂ : ι}    (h₁ : q₁ ∈ Q) (h₂ : q₂ ∈ Q) (hne : q₁ ≠ q₂) (v : ι → ℤ) (d d' : ι → G) (δ : ℤ)
    (hd₁ : d' q₁ = d q₁ + δ • d q₂) (hd : ∀ q ∈ Q, q ≠ q₁ → d' q = d q) :
    ∑ q ∈ Q, v q • d q = ∑ q ∈ Q, Function.update v q₂ (v q₂ - δ * v q₁) q • d' q := by
  have h₂' : q₂ ∈ Q.erase q₁ := Finset.mem_erase.2 ⟨hne.symm, h₂⟩
  rw [← Finset.add_sum_erase _ _ h₁, ← Finset.add_sum_erase _ _ h₂', ← Finset.add_sum_erase _ _ h₁,
    ← Finset.add_sum_erase _ _ h₂']
  have h3 : ∑ q ∈ (Q.erase q₁).erase q₂, Function.update v q₂ (v q₂ - δ * v q₁) q • d' q =
      ∑ q ∈ (Q.erase q₁).erase q₂, v q • d q := by
    refine Finset.sum_congr rfl fun q hq => ?_
    obtain ⟨h4, h5⟩ := Finset.mem_erase.1 hq
    obtain ⟨h6, h7⟩ := Finset.mem_erase.1 h5
    rw [Function.update_of_ne h4, hd q h7 h6]
  rw [h3, Function.update_of_ne hne, Function.update_self, hd q₂ h₂ hne.symm, hd₁, smul_add,
    sub_smul, smul_smul, mul_comm δ]
  abel

/-- The Euclidean step diminishes the sum of the absolute values of the coefficients. -/
theorem sum_natAbs_slide_lt {ι : Type*} [DecidableEq ι] {Q : Finset ι} {q₁ q₂ : ι} (h₂ : q₂ ∈ Q)
    (v : ι → ℤ) (h0 : v q₁ ≠ 0) (hle : (v q₁).natAbs ≤ (v q₂).natAbs) :
    ∃ δ : ℤ, (δ = 1 ∨ δ = -1) ∧
      ∑ q ∈ Q, (Function.update v q₂ (v q₂ - δ * v q₁) q).natAbs < ∑ q ∈ Q, (v q).natAbs := by
  obtain ⟨δ, hδ, hlt⟩ : ∃ δ : ℤ, (δ = 1 ∨ δ = -1) ∧ (v q₂ - δ * v q₁).natAbs < (v q₂).natAbs := by
    by_cases h : 0 < v q₁ ↔ 0 < v q₂
    · exact ⟨1, Or.inl rfl, by omega⟩
    · exact ⟨-1, Or.inr rfl, by omega⟩
  refine ⟨δ, hδ, Finset.sum_lt_sum (fun q _ => ?_) ⟨q₂, h₂, by rwa [Function.update_self]⟩⟩
  by_cases hq : q = q₂
  · rw [hq, Function.update_self]
    exact hlt.le
  · rw [Function.update_of_ne hq]

variable {n : ℕ} {H : Type*} [TopologicalSpace H] {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {I : ModelWithCorners ℝ (Fin n → ℝ) H} [IsManifold I ∞ M]
  [T2Space M] [I.Boundaryless] [SigmaCompactSpace M] {f g : M → ℝ} {a b d : ℝ} {ℓ : ℕ}

/-- **Handle slides reduce a combination to a multiple of one sphere.** Let `x ≠ 0` be an integral
combination of the classes of the attaching spheres of the points of index `ℓ + 1` in
`H_ℓ(f⁻¹[a, c], A)`. After a modification above the middle level `c` the class `x` is a multiple of
the class of one attaching sphere. -/
theorem exists_multiple (A : Set M) {Wc : Set M} (hℓ : 2 ≤ ℓ) (hℓn : ℓ + 3 ≤ n) {c : ℝ}
    (gD : relativeHomology integerCoefficients (TopCat.of (ULift (Disk (ℓ + 1))))
      (ULift.down ⁻¹' diskSphere (ℓ + 1)) (ℓ + 1)) (hgD : isGen gD)
    {x : relativeHomologyPair Wc A ℓ} (hx : x ≠ 0) (hf : MorseStrip I f a b)
    (hV : PathConnectedSpace (f ⁻¹' {a})) (B : BlockConfig I f a b ℓ) (hc : B.c = c)
    (hW : f ⁻¹' Icc a c = Wc) (v : M → ℤ)
    (hv : x = ∑ q ∈ B.upperIndexCriticalPoints,
      v q • sphereClass Wc A (B.D.leftSphereMap q (ℓ + 1) B.ε c) (boundaryGen gD)) :
    ∃ g : M → ℝ, ModifiedWithin f a b g ∧ ModifiedWithin f c b g ∧ MorseStrip I g a b ∧
      sameCritIn I f g a b ∧ g ⁻¹' Icc a c = Wc ∧
      ∃ B' : BlockConfig I g a b ℓ, B'.crit = B.crit ∧ B'.c = c ∧
        ∃ q ∈ B'.upperIndexCriticalPoints, ∃ m : ℤ,
          x = m • sphereClass Wc A (B'.D.leftSphereMap q (ℓ + 1) B'.ε c) (boundaryGen gD) := by
  classical
  obtain ⟨N, hN⟩ : ∃ N, ∑ q ∈ B.upperIndexCriticalPoints, (v q).natAbs = N := ⟨_, rfl⟩
  induction N using Nat.strong_induction_on generalizing f v with
  | _ N ih =>
  by_cases htwo : ∃ q₁ ∈ B.upperIndexCriticalPoints, ∃ q₂ ∈ B.upperIndexCriticalPoints, q₁ ≠ q₂ ∧
      v q₁ ≠ 0 ∧ (v q₁).natAbs ≤ (v q₂).natAbs
  · obtain ⟨q₁, hq₁, q₂, hq₂, hne, h0, hle⟩ := htwo
    obtain ⟨δ, hδ, hlt⟩ := sum_natAbs_slide_lt hq₂ v h0 hle
    subst hc hW
    obtain ⟨f₁, hmod, hf₁, hsame, hmodc, B₁, hcrit₁, hc₁, -, -, -, -, h1, h2⟩ :=
      exists_slide_classes A hf B hℓ hℓn hV hq₁ hq₂ hne hδ gD hgD
    have hac : a ≤ B.c := by linarith [B.haα, B.hαc, B.hε]
    have hW₁ : f₁ ⁻¹' Icc a B.c = f ⁻¹' Icc a B.c := by
      rw [← Ici_inter_Iic, preimage_inter, preimage_inter, hmodc.preimage_Iic_left]
      ext y
      refine and_congr_left fun hy => ?_
      have := hmodc.eqOn (show y ∈ (f ⁻¹' Ioo B.c b)ᶜ from fun h => absurd h.1 (not_lt.2 hy))
      simp only [mem_preimage, this]
    have hQ₁ : B₁.upperIndexCriticalPoints = B.upperIndexCriticalPoints := by
      ext y
      rw [B₁.mem_upperIndexCriticalPoints, B.mem_upperIndexCriticalPoints, hcrit₁]
      refine and_congr_right fun hy => ?_
      rw [hsame.2 y ((B.hcrit y).1 hy).1 ((B.hcrit y).1 hy).2]
    obtain ⟨g, k1, k2, k3, k4, k0, B', k5, k6, q, k7, m, k8⟩ := ih _ (hN ▸ hlt) hf₁
      (by rw [hmod.preimage_singleton_left]; exact hV) B₁ hc₁ hW₁ _
      (by rw [hQ₁]; exact hv.trans (sum_slide hq₁ hq₂ hne v _ _ δ h1 h2)) (by rw [hQ₁])
    exact ⟨g, hmod.trans k1, hmodc.trans k2, k3, hsame.trans hmod k4, k0, B', k5.trans hcrit₁,
      k6, q, k7, m, k8⟩
  · -- At most one coefficient is different from zero.
    have hex : ∃ q ∈ B.upperIndexCriticalPoints, v q ≠ 0 := by
      by_contra hcon
      push Not at hcon
      refine hx (hv.trans (Finset.sum_eq_zero fun q hq => ?_))
      rw [hcon q hq, zero_smul]
    obtain ⟨q, hq, hq0⟩ := hex
    have hone : ∀ y ∈ B.upperIndexCriticalPoints, y ≠ q → v y = 0 := by
      intro y hy hyq
      by_contra hy0
      rcases le_total (v y).natAbs (v q).natAbs with h | h
      · exact htwo ⟨y, hy, q, hq, hyq, hy0, h⟩
      · exact htwo ⟨q, hq, y, hy, hyq.symm, hq0, h⟩
    refine ⟨f, ModifiedWithin.refl f a b, ModifiedWithin.refl f c b, hf, sameCritIn.refl I f a b,
      hW, B, rfl, hc, q, hq, v q, hv.trans (Finset.sum_eq_single_of_mem q hq fun y hy hyq => ?_)⟩
    rw [hone y hy hyq, zero_smul]

/-- **Lowering a point of index `ℓ + 1` to the only place above the middle level.** The point `q` of
a block configuration can be lowered to a level between the middle level `c` and the other critical
points of index `≥ ℓ + 1`. Below a level `d` above the point the class of its attaching sphere
vanishes. -/
theorem exists_lowering_class (hf : MorseStrip I f a b) (B : BlockConfig I f a b ℓ) (hℓ : 1 ≤ ℓ)
    {c : ℝ} (hc : B.c = c) {Wc : Set M} (hWc : f ⁻¹' Icc a c = Wc) {q : M}
    (hq : q ∈ B.upperIndexCriticalPoints) :
    ∃ g : M → ℝ, ∃ d, ModifiedWithin f a b g ∧ MorseStrip I g a b ∧ sameCritIn I f g a b ∧
      d ∈ Ioo a b ∧ (∀ x, g x = d → ¬ IsCriticalPointAt I g x) ∧ g q < d ∧
      (∀ x ∈ B.crit, x ≠ q → g x < d → morseIndex I f x = ℓ) ∧
      ∃ h : Wc ⊆ g ⁻¹' Icc a d, ∀ (A : Set M)
        (gD : relativeHomology integerCoefficients (TopCat.of (ULift (Disk (ℓ + 1))))
          (ULift.down ⁻¹' diskSphere (ℓ + 1)) (ℓ + 1)),
        inclPair h (subset_refl A) ℓ (sphereClass Wc A
          (B.D.leftSphereMap q (ℓ + 1) B.ε c) (boundaryGen gD)) = 0 := by
  subst hc hWc
  obtain ⟨hqc, hqi⟩ := B.mem_upperIndexCriticalPoints.1 hq
  have hfq : f q = B.β := B.hQ q hqc hqi
  have h0 := B.haα
  have h1 := B.hαc
  have h2 := B.hcβ
  have h3 := B.hε
  have h4 := B.hβb
  have hlev : ∀ x ∈ B.crit, (morseIndex I f x = ℓ ∧ f x = B.α) ∨ B.β ≤ f x := by
    intro x hx
    rcases levels B hx with h | h | h
    · exact Or.inl h
    · exact Or.inr h.2.ge
    · exact Or.inr h.2.le
  obtain ⟨g, d, hmod, hg, hsame, hcq, hqd, hdq, hgn, hreg, D, hresc, hch, ε, hε, -, hεr⟩ :=
    exists_lowering hf B.hcrit B.D B.hε (scale B) hqc (c := B.c) (by linarith)
      (by rw [hfq]; linarith) fun x hx => by
        rw [hfq]
        rcases hlev x hx with h | h
        · exact Or.inl (by linarith [h.2])
        · exact Or.inr h
  rw [hfq] at hdq
  have hac : a < B.c := by linarith
  -- A field of a smaller scale.
  set ε₁ := min ε (min ((g q - B.c) / 2) (min ((d - g q) / 2) (min (B.c - B.α) (B.β - d))))
    with hε₁
  have e0 : 0 < ε₁ := lt_min hε (lt_min (by linarith) (lt_min (by linarith)
    (lt_min (by linarith) (by linarith))))
  have e1 : ε₁ ≤ ε := min_le_left _ _
  have e2 : ε₁ ≤ (g q - B.c) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have e3 : ε₁ ≤ (d - g q) / 2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have e4 : ε₁ ≤ B.c - B.α := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))
  have e5 : ε₁ ≤ B.β - d := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨D', hresc', hch', hr', -⟩ := GradientLikeStrip.exists_shrink_field hg.smooth D e0
    (ρ := 8 * ε₁ + 1) (by linarith) (by nlinarith)
  have hεr' : ∀ x hx, (D'.chart x hx).r₀ ^ 2 < 2 * ε₁ ∧ 8 * ε₁ < D'.rm x hx ^ 2 := by
    intro x hx
    refine ⟨(hr' x hx).1, ?_⟩
    rw [(hr' x hx).2]
    rcases min_choice (8 * ε₁ + 1) (D.rm x hx) with h | h <;> rw [h]
    · nlinarith
    · linarith [(hεr x hx).2]
  have hglev : ∀ x ∈ B.crit, x ≠ q → (morseIndex I f x = ℓ ∧ g x = B.α) ∨ B.β ≤ g x := by
    intro x hx hxq
    rw [hgn x hx hxq]
    exact hlev x hx
  have hslab : ∀ x ∈ B.crit, g x ∈ Icc B.c d → g x = g q := by
    intro x hx hx'
    by_cases hxq : x = q
    · rw [hxq]
    · rcases hglev x hx hxq with h | h
      · linarith [h.2, hx'.1]
      · linarith [hx'.2]
  have hU : ∀ y, g y ∈ Icc B.c (g q - ε₁) ∪ Icc (g q + ε₁) d → ∀ w hw, y ∉ D'.smallBall w hw := by
    intro y hy w hw hmem
    have h5 := abs_lt.1 (abs_sub_lt_of_mem_smallBall D' hεr' hw hmem)
    by_cases hwq : w = q
    · rw [hwq] at h5
      rcases hy with hy | hy <;> linarith [hy.1, hy.2]
    · rcases hglev w hw hwq with h | h
      · rcases hy with hy | hy <;> linarith [hy.1, h.2]
      · rcases hy with hy | hy <;> linarith [hy.2]
  have hk : ∀ x (hx : x ∈ B.crit), g x = g q → (D'.chart x hx).k = ℓ + 1 := by
    intro x hx hxq
    have hxq' : x = q := by
      by_contra hne
      rcases hglev x hx hne with h | h <;> linarith
    subst hxq'
    rw [(hch' x hx).2.1, (hch x hx).2.1, ← (B.D.chart x hx).hkidx, hqi]
  obtain ⟨hF, hFY, hFS⟩ := leftDisc_spec hg.smooth D' e0 hεr' hac.le (by linarith) (by linarith)
    (by linarith) hslab hU hk (by omega) hqc rfl
  have hle : ∀ y, f y ≤ B.c → g y = f y := fun y hy =>
    hmod.eqOn (show y ∈ (f ⁻¹' Ioo B.c b)ᶜ from fun h => absurd h.1 (not_lt.2 hy))
  have hIcc : g ⁻¹' Icc a B.c = f ⁻¹' Icc a B.c := by
    ext y
    constructor
    · intro hy
      have hy' : f y ≤ B.c := by
        have : y ∈ g ⁻¹' Iic B.c := hy.2
        rwa [hmod.preimage_Iic_left] at this
      exact ⟨hle y hy' ▸ hy.1, hy'⟩
    · intro hy
      rw [mem_preimage, hle y hy.2]
      exact hy
  have hsub : f ⁻¹' Icc a B.c ⊆ g ⁻¹' Icc a d := by
    rw [← hIcc]
    exact preimage_mono (Icc_subset_Icc_right (by linarith))
  rw [hIcc] at hFS
  refine ⟨g, d, hmod.mono hac.le le_rfl, hg, hsame, ⟨by linarith, by linarith⟩, hreg, hqd,
    fun x hx hxq hxd => ?_, hsub, fun A gD => ?_⟩
  · rcases hglev x hx hxq with h | h
    · exact h.1
    · linarith
  · have hbd := tripleBoundary_discClass A _ _ hF hFY hFS
      (leftDiscMap_eq_leftSphereMap D' q ε₁ B.c) gD
    have hcongr : sphereClass (f ⁻¹' Icc a B.c) A (B.D.leftSphereMap q (ℓ + 1) B.ε B.c)
        (boundaryGen gD) = sphereClass (f ⁻¹' Icc a B.c) A (D'.leftSphereMap q (ℓ + 1) ε₁ B.c)
          (boundaryGen gD) := by
      refine sphereClass_congr _ _ (fun z hz => ?_) _
      refine (GradientLikeStrip.leftSphereMap_eq_of_rescale hf.smooth hg.smooth B.D D'
        (isRescaleOf_trans hresc hresc')
        (fun x hx => ⟨(hch' x hx).1.trans (hch x hx).1, (hch' x hx).2.1.trans (hch x hx).2.1⟩)
        hqc (by rw [← (B.D.chart q hqc).hkidx, hqi]) B.hε e0 (by linarith [B.hrm q hqc])
        (by linarith [(hεr' q hqc).2]) hac.le (by rw [hfq]; exact h2) (by linarith)
        (fun y hy => B.hlev y ⟨h1.le.trans hy.1, by rw [hfq] at hy; exact hy.2⟩)
        (fun y hy => hU y (Or.inl hy)) (fun y => ?_) z ?_).symm
      · exact (Set.ext_iff.1 hmod.preimage_singleton_left y).symm
      · rintro rfl
        simp [Spheres.unitSphere] at hz
    rw [hcongr, ← hbd, inclPair_tripleBoundary]

/-- **One handle for a given class.** Let `W = f⁻¹[a, b]` be a strip of dimension `n ≥ 6` whose
lower end `A = f⁻¹(a)` is simply connected and whose critical points have an index `≥ ℓ`, where
`2 ≤ ℓ` and `ℓ + 4 ≤ n`. Let `x ≠ 0` be a class in `H_ℓ(A)` that vanishes in `H_ℓ(W)`. Then there
are a modification `g` of `f` inside the strip, with the same critical points, and a regular level
`d` such that `g` has exactly one critical point between `a` and `d`, of index `ℓ + 1`, and `x` is
the boundary of a class in `H_{ℓ+1}(g⁻¹[a, d], A)`. -/
theorem exists_single_handle (h6 : 6 ≤ n) (hf : MorseStrip I f a b) (hℓ : 2 ≤ ℓ) (hℓn : ℓ + 4 ≤ n)
    (hmin : ∀ x, f x ∈ Ioo a b → IsCriticalPointAt I f x → ℓ ≤ morseIndex I f x) {W A : Set M}
    (hW : f ⁻¹' Icc a b = W) (hA : f ⁻¹' {a} = A) (hV : SimplyConnectedSpace A) (hAW : A ⊆ W)
    {x : relativeHomologyPair A ∅ ℓ} (hx : x ≠ 0) (hxW : inclPair hAW (subset_refl ∅) ℓ x = 0) :
    ∃ g : M → ℝ, ∃ d, ∃ q, ModifiedWithin f a b g ∧ MorseStrip I g a b ∧ sameCritIn I f g a b ∧
      d ∈ Ioo a b ∧ (∀ x, g x = d → ¬ IsCriticalPointAt I g x) ∧
      (∀ x, g x ∈ Ioo a d ∧ IsCriticalPointAt I g x ↔ x = q) ∧ morseIndex I g q = ℓ + 1 ∧
      ∃ z : relativeHomologyPair (g ⁻¹' Icc a d) A (ℓ + 1),
        tripleBoundary ∅ A (g ⁻¹' Icc a d) ℓ z = x := by
  classical
  obtain ⟨f₁, hmod₁, hf₁, hsame₁, ⟨B₀⟩⟩ := exists_blockConfig I hf hmin
  have hW₁ : f₁ ⁻¹' Icc a b = W := hmod₁.preimage_Icc.trans hW
  have hA₁ : f₁ ⁻¹' {a} = A := hmod₁.preimage_singleton_left.trans hA
  obtain ⟨B, t, -, -, -, ht, htb, hhigh, htop, -⟩ := exists_top_level hf₁ B₀ (by omega)
  have hB1 := B.haα
  have hB2 := B.hαc
  have hB3 := B.hcβ
  have hB4 := B.hε
  have hct : B.c < t := by linarith
  have hac : a < B.c := by linarith
  have hAc : A ⊆ f₁ ⁻¹' Icc a B.c := by
    rw [← hA₁]; rintro y rfl; exact ⟨le_rfl, hac.le⟩
  have hct' : f₁ ⁻¹' Icc a B.c ⊆ f₁ ⁻¹' Icc a t := preimage_mono (Icc_subset_Icc_right hct.le)
  have htW : f₁ ⁻¹' Icc a t ⊆ W := by
    rw [← hW₁]; exact preimage_mono (Icc_subset_Icc_right htb.le)
  -- `x` is the boundary of a class below the level `t`.
  obtain ⟨w, hw⟩ := tripleBoundary_exact (empty_subset A) hAW ℓ x hxW
  rw [hW₁] at htop
  obtain ⟨w₁, hw₁⟩ := exists_inclPair_of_isZero (hAc.trans hct') htW htop w
  have hw₁' : tripleBoundary ∅ A (f₁ ⁻¹' Icc a t) ℓ w₁ = x := by
    rw [← hw, ← hw₁, ← inclPair_tripleBoundary_eq (subset_refl ∅) (subset_refl A) htW,
      inclPair_self]
  -- The image of `x` in the middle sublevel set is a combination of attaching spheres.
  obtain ⟨gD, hgD, -⟩ := exists_disc_generator ℓ (by omega)
  obtain ⟨v, hv⟩ := (upper_basis hf₁ B (by linarith) htb.le hhigh gD hgD).1
    (inclPair (subset_refl _) hAc (ℓ + 1) w₁)
  set x' := inclPair hAc (subset_refl ∅) ℓ x with hx'
  have hx'v : x' = ∑ q ∈ B.upperIndexCriticalPoints,
      v q • sphereClass (f₁ ⁻¹' Icc a B.c) ∅ (B.D.leftSphereMap q (ℓ + 1) B.ε B.c)
        (boundaryGen gD) := by
    rw [hx', ← hw₁', inclPair_tripleBoundary_eq (subset_refl ∅) hAc (subset_refl _), hv, map_sum]
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [map_zsmul, tripleBoundary_upper hf₁ B ∅ (by omega) (by linarith) htb.le hhigh hq gD]
  have hx'0 : x' ≠ 0 := by
    intro h
    obtain ⟨y, hy⟩ := tripleBoundary_exact (empty_subset A) hAc ℓ x h
    have hz := isZero_lower hf₁ B (by omega)
    rw [hA₁] at hz
    exact hx (by rw [← hy, (ModuleCat.subsingleton_of_isZero hz).elim y 0, map_zero])
  have hV₁ : SimplyConnectedSpace (f₁ ⁻¹' {a}) := hA₁ ▸ hV
  -- Slides.
  obtain ⟨f₂, hmod₂, -, hf₂, hsame₂, hW₂, B₂, hcrit₂, hc₂, q, hq, m, hm⟩ :=
    exists_multiple ∅ hℓ (by omega) gD hgD hx'0 hf₁ inferInstance B rfl rfl v hx'v
  -- Lower `q`.
  obtain ⟨f₃, d, hmod₃, hf₃, hsame₃, hd, hreg, hqd, hidx, hsub, hkill⟩ :=
    exists_lowering_class hf₂ B₂ (by omega) hc₂ hW₂ hq
  have hmod := (hmod₁.trans hmod₂).trans hmod₃
  have hsame := (hsame₁.trans hmod₁ hsame₂).trans (hmod₁.trans hmod₂) hsame₃
  have hA₃ : f₃ ⁻¹' {a} = A := hmod.preimage_singleton_left.trans hA
  have hxd : inclPair (hAc.trans hsub) (subset_refl ∅) ℓ x = 0 := by
    rw [← inclPair_inclPair hAc (subset_refl ∅) hsub (subset_refl ∅), ← hx', hm, map_zsmul,
      hkill ∅ gD]
    exact zsmul_zero m
  obtain ⟨z, hz⟩ := tripleBoundary_exact (empty_subset A) (hAc.trans hsub) ℓ x hxd
  have hz0 : z ≠ 0 := by
    rintro rfl
    exact hx (by rw [← hz, map_zero])
  have hf₃' : MorseStrip I f₃ a d := hf₃.substrip le_rfl hd.1 hd.2.le fun y hy => by
    rcases hy with h | h
    · exact hf₃.regular y (Or.inl h)
    · exact hreg y h
  have hcrit₃ : ∀ y, y ∈ B₂.crit ↔ f₃ y ∈ Ioo a b ∧ IsCriticalPointAt I f₃ y := fun y => by
    rw [B₂.hcrit, crit_iff_of_modified hmod₃ hsame₃]
  obtain ⟨hqc, hqi⟩ := B₂.mem_upperIndexCriticalPoints.1 hq
  have hidx₃ : ∀ y ∈ B₂.crit, morseIndex I f₃ y = morseIndex I f₂ y := fun y hy =>
    hsame₃.2 y ((B₂.hcrit y).1 hy).1 ((B₂.hcrit y).1 hy).2
  obtain ⟨g, d', k1, k2, k3, k4, k5, k6, k7, k8⟩ := exists_separation h6 hf₃' hℓ hℓn rfl hA₃ hV
    (q := q) ⟨((hcrit₃ q).1 hqc).1.1, hqd⟩ ((hcrit₃ q).1 hqc).2 ((hidx₃ q hqc).trans hqi)
    (fun y hy hyc hyq => by
      have hyB : y ∈ B₂.crit := (hcrit₃ y).2 ⟨⟨hy.1, hy.2.trans hd.2⟩, hyc⟩
      rw [hidx₃ y hyB]
      exact hidx y hyB hyq hy.2) hz0
  obtain ⟨j1, j2, j3⟩ := morseStrip_extend hf₃ hd hreg k1 k2 k3
  obtain ⟨z', hz'⟩ := k8 z
  refine ⟨g, d', q, hmod.trans j1, j2, hsame.trans hmod j3, ⟨k4.1, k4.2.trans hd.2⟩, k5, k6, ?_, z',
    ?_⟩
  · rw [j3.2 q ((hcrit₃ q).1 hqc).1 ((hcrit₃ q).1 hqc).2, hidx₃ q hqc, hqi]
  · rw [← hz, ← hz', ← inclPair_tripleBoundary_eq (subset_refl ∅) (subset_refl A) k7, inclPair_self]

end TopComb.LowestHandles
