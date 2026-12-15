module

public import ColorfulBU.CyclicLabels
public import TopComb.FairDivision.ClosedCover

@[expose] public section

/-!
# Closed covers of `ℤ/p`-spheres

Theorem 6.2 of arXiv:2309.14539 and the second claim of Remark 6.3 (also for `n ≥ (p − 1)d`).
The sphere is any space homeomorphic to `Sⁿ`, `n = (p − 1)d − 1`, with a continuous
`ℤ/p`-action. Bumps near the
translates of the closed sets `A_i`, cut off at a uniform scale, are equivariant weights on the
vertices of the join sphere `(∂Δ_{p−1})^{*d}` (lib `exists_weights_eq_facet`); a point in the
open facet for `s` is close to every `c • A_i` with `c ≠ s i`, and compactness passes to the
limit. The paper's free action is not needed.
-/

noncomputable section

open Finset Metric TopComb TopComb.Examples TopComb.JoinSphere TopComb.FairDivision
open scoped Pointwise Classical

attribute [local instance] Classical.decEq

namespace ColorfulBU

variable {p d n : ℕ} [Fact p.Prime] {X : Type*} [TopologicalSpace X] [MulAction (Cyc p) X]

/-- Distance, measured on the sphere, from `(−u) • x` to `A`; zero exactly on `u • A`. -/
def orbitDist (e : X ≃ₜ Sphere n) (A : Set X) (u : ZMod p) (x : X) : ℝ :=
  infDist (e (Multiplicative.ofAdd (-u) • x)) (e '' A)

theorem orbitDist_nonneg (e : X ≃ₜ Sphere n) (A : Set X) (u : ZMod p) (x : X) :
    0 ≤ orbitDist e A u x :=
  infDist_nonneg

theorem continuous_orbitDist [ContinuousConstSMul (Cyc p) X] (e : X ≃ₜ Sphere n) (A : Set X)
    (u : ZMod p) : Continuous (orbitDist e A u) :=
  (continuous_infDist_pt _).comp (e.continuous.comp (continuous_const_smul _))

theorem orbitDist_eq_zero_iff (e : X ≃ₜ Sphere n) {A : Set X} (hA : IsClosed A)
    (hne : A.Nonempty) (u : ZMod p) (x : X) :
    orbitDist e A u x = 0 ↔ x ∈ Multiplicative.ofAdd u • A := by
  have hcl : IsClosed (e '' A) := e.isClosedMap A hA
  rw [orbitDist, ← hcl.mem_iff_infDist_zero (hne.image e), e.injective.mem_set_image,
    Set.mem_smul_set_iff_inv_smul_mem, ofAdd_neg]

theorem orbitDist_smul (e : X ≃ₜ Sphere n) (A : Set X) (c u : ZMod p) (x : X) :
    orbitDist e A u (Multiplicative.ofAdd c • x) = orbitDist e A (-c + u) x := by
  simp only [orbitDist, smul_smul, ← ofAdd_add]
  congr 4
  abel

theorem orbitDist_pos (e : X ≃ₜ Sphere n) {A : Set X} (hA : IsClosed A) (hne : A.Nonempty)
    {u : ZMod p} {x : X} (hx : x ∉ Multiplicative.ofAdd u • A) : 0 < orbitDist e A u x :=
  (orbitDist_nonneg e A u x).lt_of_ne fun h => hx ((orbitDist_eq_zero_iff e hA hne u x).mp h.symm)

omit [TopologicalSpace X] in
theorem mem_of_mem_smul {A : Set X} {u : ZMod p} {x : X} (hx : x ∈ Multiplicative.ofAdd u • A) :
    A.Nonempty := by
  obtain ⟨y, hy, -⟩ := hx
  exact ⟨y, hy⟩

/-- A positive continuous function on a compact nonempty space has a positive lower bound. -/
theorem exists_pos_le {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [Nonempty Y]
    {g : Y → ℝ} (hg : Continuous g) (hpos : ∀ y, 0 < g y) : ∃ δ > 0, ∀ y, δ ≤ g y := by
  obtain ⟨y₀, -, hy₀⟩ :=
    isCompact_univ.exists_isMinOn Set.univ_nonempty hg.continuousOn
  exact ⟨g y₀, hpos y₀, fun y => hy₀ (Set.mem_univ y)⟩

variable [ContinuousConstSMul (Cyc p) X] [NeZero d]

/-- The bumps of size `ε` near the translates of the `A_i`, as weights on the join sphere. -/
def coverWeight (e : X ≃ₜ Sphere n) (A : Fin d → Set X) (ε : ℝ) (x : X) (v : Vert p d) : ℝ :=
  preferenceWeight (e '' A v.1) ε (e (Multiplicative.ofAdd (-v.2) • x))

omit [ContinuousConstSMul (Cyc p) X] [NeZero d] in
theorem coverWeight_pos_iff (e : X ≃ₜ Sphere n) (A : Fin d → Set X) (ε : ℝ) (x : X)
    (v : Vert p d) :
    0 < coverWeight e A ε x v ↔ (A v.1).Nonempty ∧ orbitDist e (A v.1) v.2 x < ε := by
  rw [coverWeight, preferenceWeight_pos_iff, Set.image_nonempty]
  rfl

/-- For a cover by closed sets with empty orbit intersections, bumps below a uniform scale are
weights as in `exists_weights_eq_facet`. -/
theorem exists_scale (e : X ≃ₜ Sphere n) (A : Fin d → Set X) (hA : ∀ i, IsClosed (A i))
    (hcov : ∀ x, ∃ (i : Fin d) (c : ZMod p), x ∈ Multiplicative.ofAdd c • A i)
    (hempty : ∀ i, ⋂ c : ZMod p, Multiplicative.ofAdd c • A i = ∅) :
    ∃ δ > 0, ∀ ε, 0 < ε → ε ≤ δ →
      (∀ v : Vert p d, Continuous fun x => coverWeight e A ε x v) ∧
      (∀ x (v : Vert p d), 0 ≤ coverWeight e A ε x v) ∧
      (∀ x, ∃ v : Vert p d, 0 < coverWeight e A ε x v) ∧
      (∀ x j, ∃ u : ZMod p, coverWeight e A ε x ⟨j, u⟩ = 0) ∧
      (∀ (c : ZMod p) x v, coverWeight e A ε (Multiplicative.ofAdd c • x) v =
        coverWeight e A ε x ⟨v.1, -c + v.2⟩) := by
  have : CompactSpace X := e.symm.compactSpace
  have hX : Nonempty X := by
    obtain ⟨x, hx⟩ := (NormedSpace.sphere_nonempty (x := (0 : EuclideanSpace ℝ (Fin (n + 1))))
      (r := 1)).mpr zero_le_one
    exact ⟨e.symm ⟨x, hx⟩⟩
  let h : Fin d → ZMod p → X → ℝ := fun i u x =>
    if (A i).Nonempty then orbitDist e (A i) u x else 1
  let g : X → ℝ := fun x =>
    Finset.univ.inf' Finset.univ_nonempty fun i =>
      Finset.univ.sup' Finset.univ_nonempty fun u => h i u x
  have hhc : ∀ i u, Continuous (h i u) := fun i u => by
    simp only [h]
    split_ifs
    · exact continuous_orbitDist e _ u
    · exact continuous_const
  have hgc : Continuous g :=
    Continuous.finset_inf'_apply _ fun i _ =>
      Continuous.finset_sup'_apply _ fun u _ => hhc i u
  have hgpos : ∀ x, 0 < g x := by
    intro x
    rw [Finset.lt_inf'_iff]
    intro i _
    rw [Finset.lt_sup'_iff]
    by_cases hne : (A i).Nonempty
    · have hx : x ∉ ⋂ c : ZMod p, Multiplicative.ofAdd c • A i := by rw [hempty i]; simp
      obtain ⟨u, hu⟩ := not_forall.mp (fun h' => hx (Set.mem_iInter.mpr h'))
      exact ⟨u, mem_univ _, by simpa [h, hne] using orbitDist_pos e (hA i) hne hu⟩
    · exact ⟨0, mem_univ _, by simp [h, hne]⟩
  obtain ⟨δ, hδ, hδg⟩ := exists_pos_le hgc hgpos
  refine ⟨δ, hδ, fun ε hε hεδ => ⟨fun v => ?_, fun x v => preferenceWeight_nonneg _ _ _,
    fun x => ?_, fun x j => ?_, fun c x v => ?_⟩⟩
  · exact (continuous_preferenceWeight _ _).comp (e.continuous.comp (continuous_const_smul _))
  · obtain ⟨i, c, hx⟩ := hcov x
    have hne := mem_of_mem_smul hx
    refine ⟨⟨i, c⟩, (coverWeight_pos_iff e A ε x _).mpr ⟨hne, ?_⟩⟩
    rw [(orbitDist_eq_zero_iff e (hA i) hne c x).mpr hx]
    exact hε
  · by_cases hne : (A j).Nonempty
    · have hle : δ ≤ Finset.univ.sup' Finset.univ_nonempty fun u => h j u x :=
        (hδg x).trans (Finset.inf'_le _ (mem_univ j))
      obtain ⟨u, -, hu⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty fun u => h j u x
      refine ⟨u, le_antisymm ?_ (preferenceWeight_nonneg _ _ _)⟩
      by_contra hlt
      have := ((coverWeight_pos_iff e A ε x ⟨j, u⟩).mp (lt_of_not_ge hlt)).2
      have hu' : h j u x = orbitDist e (A j) u x := by simp [h, hne]
      linarith
    · refine ⟨0, le_antisymm ?_ (preferenceWeight_nonneg _ _ _)⟩
      by_contra hlt
      exact hne ((coverWeight_pos_iff e A ε x ⟨j, 0⟩).mp (lt_of_not_ge hlt)).1
  · simp only [coverWeight, smul_smul, ← ofAdd_add]
    congr 4
    abel

/-- **Theorem 6.2** of arXiv:2309.14539. Let `X ≅ Sⁿ`, `n = (p − 1)d − 1`, carry a continuous
`ℤ/p`-action, and let `A_1, …, A_d ⊆ X` be closed with `⋃_{i,c} c • A_i = X` and
`⋂_c c • A_i = ∅` for every `i`. Then for every `s : [d] → ℤ/p` some point lies in `c • A_i`
for all `i` and all `c ≠ s i`. -/
theorem theorem_6_2 (e : X ≃ₜ Sphere ((p - 1) * d - 1)) (A : Fin d → Set X)
    (hA : ∀ i, IsClosed (A i))
    (hcov : ∀ x, ∃ (i : Fin d) (c : ZMod p), x ∈ Multiplicative.ofAdd c • A i)
    (hempty : ∀ i, ⋂ c : ZMod p, Multiplicative.ofAdd c • A i = ∅) (s : Fin d → ZMod p) :
    ∃ x, ∀ i c, c ≠ s i → x ∈ Multiplicative.ofAdd c • A i := by
  have : CompactSpace X := e.symm.compactSpace
  have hconn : TopologicalSpace.IsConnBelow (d * (p - 1) - 1) X := by
    rw [mul_comm]
    exact isConnBelow_of_homeomorph_sphere e
  obtain ⟨δ, hδ, hw⟩ := exists_scale e A hA hcov hempty
  have hfac : ∀ ε, 0 < ε → ε ≤ δ → ∃ x, ∀ v : Vert p d, v.2 ≠ s v.1 →
      (A v.1).Nonempty ∧ orbitDist e (A v.1) v.2 x < ε := by
    intro ε hε hεδ
    obtain ⟨hc, hnn, hpos, hblk, hwe⟩ := hw ε hε hεδ
    obtain ⟨x, hx⟩ := exists_weights_eq_facet hconn _ hc hnn hpos hblk hwe s
    refine ⟨x, fun v hv => (coverWeight_pos_iff e A ε x v).mp ?_⟩
    exact (hnn x v).lt_of_ne ((hx v).mpr hv).symm
  have hne : ∀ i, (A i).Nonempty := by
    intro i
    obtain ⟨x, hx⟩ := hfac δ hδ le_rfl
    exact (hx ⟨i, s i + 1⟩ (by simp)).1
  let T : Finset (Vert p d) := Finset.univ.filter fun v => v.2 ≠ s v.1
  have hT : T.Nonempty := ⟨⟨0, s 0 + 1⟩, by simp [T]⟩
  let φ : X → ℝ := fun x => T.sup' hT fun v => orbitDist e (A v.1) v.2 x
  have hφc : Continuous φ :=
    Continuous.finset_sup'_apply _ fun v _ => continuous_orbitDist e _ _
  by_contra hno
  push Not at hno
  have hφpos : ∀ x, 0 < φ x := by
    intro x
    obtain ⟨i, c, hc, hx⟩ := hno x
    rw [Finset.lt_sup'_iff]
    exact ⟨⟨i, c⟩, by simpa [T] using hc, orbitDist_pos e (hA i) (hne i) hx⟩
  have : Nonempty X := ⟨e.symm ⟨_, ((NormedSpace.sphere_nonempty (x := (0 : EuclideanSpace ℝ
    (Fin ((p - 1) * d - 1 + 1)))) (r := 1)).mpr zero_le_one).some_mem⟩⟩
  obtain ⟨δ₁, hδ₁, hφ⟩ := exists_pos_le hφc hφpos
  obtain ⟨x, hx⟩ := hfac (min δ δ₁) (lt_min hδ hδ₁) (min_le_left _ _)
  obtain ⟨v, hvT, hv⟩ := Finset.exists_mem_eq_sup' hT fun v => orbitDist e (A v.1) v.2 x
  have := (hx v (Finset.mem_filter.mp hvT).2).2
  have := hφ x
  have := min_le_right δ δ₁
  simp only [φ] at *
  linarith

/-- **Remark 6.3**, second claim, for `X ≅ Sⁿ` with `n ≥ (p − 1)d` and a continuous
`ℤ/p`-action: a cover `⋃_{i,c} c • A_i = X` by translates of closed sets `A_1, …, A_d` has some
`A_i` with `⋂_c c • A_i ≠ ∅`. -/
theorem remark_6_3_covers_of_le (hn : (p - 1) * d ≤ n) (e : X ≃ₜ Sphere n) (A : Fin d → Set X)
    (hA : ∀ i, IsClosed (A i))
    (hcov : ∀ x, ∃ (i : Fin d) (c : ZMod p), x ∈ Multiplicative.ofAdd c • A i) :
    ∃ i, (⋂ c : ZMod p, Multiplicative.ofAdd c • A i).Nonempty := by
  by_contra hno
  push Not at hno
  have hempty : ∀ i, ⋂ c : ZMod p, Multiplicative.ofAdd c • A i = ∅ := hno
  obtain ⟨δ, hδ, hw⟩ := exists_scale e A hA hcov hempty
  obtain ⟨hc, hnn, hpos, hblk, hwe⟩ := hw δ hδ le_rfl
  have hconn : TopologicalSpace.IsConnBelow (d * (p - 1)) X :=
    (isConnBelow_of_homeomorph_sphere e).mono (by rw [mul_comm]; exact hn)
  exact not_exists_weights hconn _ hc hnn hpos hblk hwe

/-- **Remark 6.3**, second claim: on `X ≅ S^{(p − 1)d}` with a continuous `ℤ/p`-action, a cover
`⋃_{i,c} c • A_i = X` by translates of closed sets `A_1, …, A_d` has some `A_i` with
`⋂_c c • A_i ≠ ∅`. -/
theorem remark_6_3_covers (e : X ≃ₜ Sphere ((p - 1) * d)) (A : Fin d → Set X)
    (hA : ∀ i, IsClosed (A i))
    (hcov : ∀ x, ∃ (i : Fin d) (c : ZMod p), x ∈ Multiplicative.ofAdd c • A i) :
    ∃ i, (⋂ c : ZMod p, Multiplicative.ofAdd c • A i).Nonempty :=
  remark_6_3_covers_of_le le_rfl e A hA hcov

end ColorfulBU
