module

public import TopComb.HW.FKTProduct

@[expose] public section

/-!
# Weber's `C₄` as a product along the collar of `∂N` (W4)

The ball `J` of Weber's Lemma 5 is a regular neighbourhood of the trace `C₄` in `ℝ^m − N̊`
([We67, §6], (v), (vii) of the proof of Lemma 5). The relative sublevel balls of
`PLTop/RelRegNbhd.lean` (`eventually_relSublevel_ball_of_product`) need the zero set to be a
product along the lines of a two-sided collar of `∂N` and to lie in the interior of a fixed
compact PL manifold `Q` (a large cube). As for `C₁`, `C₂` (`HW/FKTProduct.lean`), `C₄` is built
as a collar cylinder over its base on `∂N` (Weber's `C₃`; `C₄` is taken with
`C₄ ∩ ∂N = C₃`) with a cap beyond the top `{G = (1-θ)⁻¹}` of the collar: the exterior trace
(Lemma 4 in `ℝ^m − N̊`, `exists_trace_exterior_bdd`) of the part of `C₁ ∪ C₂ ∪ C₃` beyond the
collar together with the top of the cylinder, for the rescaled gauge. The bound of
`exists_trace_exterior_bdd` puts the cap into `Q`, chosen before the collar.

* `exists_trace_exterior_product`: **Weber's `C₄` in product form.**

## References

* [We67] C. Weber, *Plongements de polyèdres dans le domaine métastable*, Comment. Math. Helv. 42
  (1967) 1–27, §6.
-/

noncomputable section

open Set Finset Metric

namespace TopComb.HW

variable {d : ℕ}

/-- **Weber's `C₄` in product form** ([We67, §6], (v), (vii) of the proof of Lemma 5, with the
product structure along the collar needed for the ball `J`). Let `G = Φ.gauge λ δ` (Weber's
neighbourhood `N = {G ≤ 1}`), `0 < θ < 1`, `B = (1-θ)⁻¹`, and `(κ, ρ', g)` a two-sided collar of
`∂N = {G = 1}` in `Q` with outer side `{G ≥ 1}` and top `{G = B}` (as given by
`eventually_weberCollar`). Let `X` (Weber's `C₁ ∪ C₂ ∪ C₃`) and `A ⊆ ∂N` (Weber's `C₃`) be
compact polyhedra of dimension `≤ k`, `2k + 3 ≤ d`, with `X ∩ {G ≤ B} ⊆ κ (A × [0,1])`, and
`Zⱼ` sets of dimension `≤ mⱼ`, `k + mⱼ + 2 ≤ d` (the images of faces of `K`). If `X`, `{G ≤ B}`
and the `Zⱼ` lie in the ball of radius `r₁` about `0`, and `Q` contains the ball of radius
`5 |r₁| + 2`, then some collapsible compact polyhedron `C ⊇ X ∪ A` in `Q ∩ {G ≥ 1}`, of
dimension `≤ k + 1`, is a product along the collar with base `A`
(`κ (y, t) ∈ C ↔ y ∈ A` for `t ∈ [0,1]`), meets `∂N` in `A`, meets each `Zⱼ` only in
`X ∪ κ (A × [0,1])`, and lies in the ball of radius `5 |r₁| + 2`. -/
theorem exists_trace_exterior_product {ι : Type*} [Fintype ι] [Nonempty ι] {a : ι → Fin d → ℝ}
    {m : ℕ} (Φ : TubeFrame a m) {lam δ θ : ℝ} (hlam0 : 0 < lam) (hδ : 0 < δ) (hθ0 : 0 < θ)
    (hθ1 : θ < 1) {Q : Set (Fin d → ℝ)} {κ : (Fin d → ℝ) × ℝ → Fin d → ℝ}
    {ρ' : (Fin d → ℝ) → (Fin d → ℝ) × ℝ} {g : (Fin d → ℝ) → ℝ}
    (hc : RelRegNbhd.IsTwoSidedCollar Q {z | Φ.gauge lam δ z = 1} κ ρ' g)
    (hg0 : ∀ x ∈ Q, (0 ≤ g x ↔ 1 ≤ Φ.gauge lam δ x))
    (hg1 : ∀ x ∈ Q, (1 ≤ g x ↔ (1 - θ)⁻¹ ≤ Φ.gauge lam δ x) ∧
      (g x ≤ 1 ↔ Φ.gauge lam δ x ≤ (1 - θ)⁻¹))
    {k : ℤ} {X A : Set (Fin d → ℝ)} (hXp : IsCompactPolyhedron X) (hXne : X.Nonempty)
    (hXk : DimLE X k) (hAp : IsCompactPolyhedron A) (hAk : DimLE A k) (hk : 2 * k + 3 ≤ d)
    (hAL : A ⊆ {z | Φ.gauge lam δ z = 1})
    (hXA : ∀ x ∈ X, Φ.gauge lam δ x ≤ (1 - θ)⁻¹ → x ∈ κ '' (A ×ˢ Icc (0 : ℝ) 1))
    {r : ℕ} (Z : Fin r → Set (Fin d → ℝ)) (mZ : Fin r → ℤ) (hZ : ∀ j, DimLE (Z j) (mZ j))
    (hZk : ∀ j, k + mZ j + 2 ≤ d) {r₁ : ℝ}
    (hr₁ : X ∪ {z | Φ.gauge lam δ z ≤ (1 - θ)⁻¹} ∪ ⋃ j, Z j ⊆ closedBall 0 r₁)
    (hQ : closedBall 0 (5 * |r₁| + 2) ⊆ Q) :
    ∃ C : Set (Fin d → ℝ), (∃ z, Collapses C {z}) ∧ IsCompactPolyhedron C ∧
      DimLE C (k + 1) ∧ X ⊆ C ∧ A ⊆ C ∧ C ⊆ Q ∧ (∀ x ∈ C, 1 ≤ Φ.gauge lam δ x) ∧
      (∀ y ∈ {z | Φ.gauge lam δ z = 1}, ∀ t ∈ Icc (0 : ℝ) 1, (κ (y, t) ∈ C ↔ y ∈ A)) ∧
      C ∩ {z | Φ.gauge lam δ z = 1} = A ∧
      (∀ j, C ∩ Z j ⊆ X ∪ κ '' (A ×ˢ Icc (0 : ℝ) 1)) ∧
      C ⊆ closedBall 0 (5 * |r₁| + 2) := by
  classical
  set B : ℝ := (1 - θ)⁻¹ with hB
  have hB1 : 1 < B := (one_lt_inv₀ (by linarith)).2 (by linarith)
  have hB0 : 0 < B := by linarith
  set G := Φ.gauge lam δ with hG_def
  set G' := Φ.gauge (lam * B) (δ * B) with hG'_def
  have hGG' : ∀ z, G' z = G z / B := fun z => (Φ.gauge_div lam δ B z).symm
  have hG'1 : ∀ z, 1 ≤ G' z ↔ B ≤ G z := fun z => by rw [hGG', le_div_iff₀ hB0, one_mul]
  have hG'le : ∀ z, G' z ≤ 1 ↔ G z ≤ B := fun z => by rw [hGG', div_le_iff₀ hB0, one_mul]
  have hG'at : IsGaugeAt (vcentre a) G' := Φ.isGaugeAt (mul_pos hlam0 hB0) (mul_pos hδ hB0)
  have hκQ : ∀ y ∈ A, ∀ t ∈ Icc (-1 : ℝ) 1, κ (y, t) ∈ Q ∧ g (κ (y, t)) = t := fun y hy t ht =>
    ⟨hc.mapsTo ⟨hAL hy, ht⟩, hc.gκ _ ⟨hAL hy, ht⟩⟩
  have hAone : A ×ˢ {(1 : ℝ)} ⊆ {z | G z = 1} ×ˢ Icc (-1 : ℝ) 1 := fun p hp =>
    ⟨hAL hp.1, by rw [show p.2 = 1 from hp.2]; norm_num, by rw [show p.2 = 1 from hp.2]⟩
  have htopG : ∀ y ∈ A, G (κ (y, 1)) = B := fun y hy => by
    obtain ⟨hQ1, hg1'⟩ := hκQ y hy 1 ⟨by norm_num, le_rfl⟩
    exact le_antisymm (((hg1 _ hQ1).2).1 hg1'.le) (((hg1 _ hQ1).1).1 hg1'.ge)
  -- the part beyond the collar, with the top of the cylinder
  set X₂ := (X ∩ {z | B ≤ G z}) ∪ κ '' (A ×ˢ {(1 : ℝ)}) with hX₂
  have hX₂p : IsCompactPolyhedron X₂ :=
    (isCompactPolyhedron_inter_le hXp ((Φ.isPiecewiseAffineOn_gauge lam δ univ).mono
      (subset_univ _)) B).union
      ((UKCollar.isCompactPolyhedron_prod hAp (isCompactPolyhedron_singleton_real 1)).image
        (hc.plκ.mono hAone).isPLOn)
  have hX₂k : DimLE X₂ k := (hXk.mono inter_subset_left le_rfl).union
    (DimLE.image_of_isPiecewiseAffineOn hc.plκ (dimLE_prod_singleton hAk 1) hAone)
  have hX₂ne : X₂.Nonempty := by
    obtain ⟨x, hx⟩ := hXne
    by_cases hxB : G x ≤ B
    · obtain ⟨⟨y, t⟩, ⟨hy, -⟩, -⟩ := hXA x hx hxB
      exact ⟨κ (y, 1), Or.inr ⟨(y, 1), ⟨hy, rfl⟩, rfl⟩⟩
    · exact ⟨x, Or.inl ⟨hx, (not_le.1 hxB).le⟩⟩
  have hX₂G : ∀ x ∈ X₂, B ≤ G x := by
    rintro x (⟨-, hxB⟩ | ⟨⟨y, t⟩, ⟨hy, ht⟩, rfl⟩)
    · exact hxB
    · rw [mem_singleton_iff] at ht
      subst ht
      exact (htopG y hy).ge
  have hX₂N : X₂ ∩ interior {z | G' z ≤ 1} = ∅ :=
    hG'at.inter_interior_eq_empty fun x hx => (hG'1 x).2 (hX₂G x hx)
  have hX₂r : X₂ ∪ {z | G' z ≤ 1} ∪ ⋃ j, Z j ⊆ closedBall 0 r₁ := by
    rintro x (((⟨hx, -⟩ | ⟨⟨y, t⟩, ⟨hy, ht⟩, rfl⟩) | hx) | hx)
    · exact hr₁ (Or.inl (Or.inl hx))
    · rw [mem_singleton_iff] at ht
      subst ht
      exact hr₁ (Or.inl (Or.inr (htopG y hy).le))
    · exact hr₁ (Or.inl (Or.inr ((hG'le x).1 hx)))
    · exact hr₁ (Or.inr hx)
  obtain ⟨C', ⟨z, hcol⟩, hC'p, hC'k, hXC', hC'N, hC'Z, hC'b⟩ := exists_trace_exterior_bdd
    (Φ.convex_gauge_le (mul_pos hlam0 hB0) (mul_pos hδ hB0) 1) ⟨_, hG'at.centre_mem_interior⟩
    hX₂p hX₂ne hX₂k hk hX₂N Z mZ hZ hZk hX₂r
  -- the cap lies beyond the top of the collar
  have hC'Q : C' ⊆ Q := hC'b.trans hQ
  have hC'G : ∀ x ∈ C', B ≤ G x := by
    intro x hx
    by_contra hlt
    exact hlt (hX₂G x (hC'N ⟨hx, (hG'le x).2 (not_le.1 hlt).le⟩))
  have hC'g : ∀ x ∈ C', 1 ≤ g x := fun x hx => ((hg1 x (hC'Q hx)).1).2 (hC'G x hx)
  have hC'top : ∀ x ∈ C', g x = 1 → x ∈ κ '' (A ×ˢ {(1 : ℝ)}) := by
    intro x hx hgx
    have hGx : G x = B := le_antisymm (((hg1 x (hC'Q hx)).2).1 hgx.le) (hC'G x hx)
    rcases hC'N ⟨hx, (hG'le x).2 hGx.le⟩ with ⟨hxX, -⟩ | hxt
    · obtain ⟨⟨y, t⟩, ⟨hy, ht⟩, rfl⟩ := hXA x hxX hGx.le
      have ht1 : t = 1 := by rw [← (hκQ y hy t ⟨by linarith [ht.1], ht.2⟩).2]; exact hgx
      subst ht1
      exact ⟨(y, 1), ⟨hy, rfl⟩, rfl⟩
    · exact hxt
  obtain ⟨hcolC, hpC, hCQ, hCg, hprod, hCL⟩ := cylCap_props hc hAp hAL hC'Q hC'g hC'top
    (subset_union_right.trans hXC')
  refine ⟨cylCap κ A C', ⟨z, hcolC z hcol⟩, hpC hC'p, dimLE_cylCap hc hAL hAk hC'k,
    fun x hx => ?_, fun y hy => ?_, hCQ, fun x hx => (hg0 x (hCQ hx)).1 (hCg x hx), hprod, hCL,
    fun j => ?_, ?_⟩
  · by_cases hxB : G x ≤ B
    · exact Or.inl (hXA x hx hxB)
    · exact Or.inr (hXC' (Or.inl ⟨hx, (not_le.1 hxB).le⟩))
  · have := (hprod y (hAL hy) 0 ⟨le_rfl, zero_le_one⟩).2 hy
    rwa [hc.zero y (hAL hy)] at this
  · rintro x ⟨hxC | hxC, hxZ⟩
    · exact Or.inr hxC
    · rcases hC'Z j ⟨hxC, hxZ⟩ with ⟨hxX, -⟩ | ⟨⟨y, t⟩, ⟨hy, ht⟩, rfl⟩
      · exact Or.inl hxX
      · rw [mem_singleton_iff] at ht
        subst ht
        exact Or.inr ⟨(y, 1), ⟨hy, zero_le_one, le_rfl⟩, rfl⟩
  · have hr : r₁ ≤ 5 * |r₁| + 2 := by linarith [le_abs_self r₁, abs_nonneg r₁]
    rintro x (⟨⟨y, t⟩, ⟨hy, ht⟩, rfl⟩ | hx)
    · obtain ⟨hQ1, hgt⟩ := hκQ y hy t ⟨by linarith [ht.1], ht.2⟩
      have hGB : G (κ (y, t)) ≤ B := ((hg1 _ hQ1).2).1 (by rw [hgt]; exact ht.2)
      exact closedBall_subset_closedBall hr (hr₁ (Or.inl (Or.inr hGB)))
    · exact hC'b hx

end TopComb.HW
