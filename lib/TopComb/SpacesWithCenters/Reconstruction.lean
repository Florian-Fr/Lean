module

public import TopComb.SpacesWithCenters.RipsInclusion
public import PaperLib.AlgebraicTopology.SimplicialComplex.ContiguityRealization
public import PaperLib.Topology.MetricSpace.Correspondence

/-!
# Vietoris–Rips reconstruction from a correspondence

Let `X` be a metric space with `λ`-centers below `D₀` such that `ℛ_{t₀}(X) ≃ X` for some
`0 < t₀ < D₀`. Statement numbers refer to R. Komendarczyk, *Homotopy stability and Vietoris–Rips
reconstruction for spaces with centers*, arXiv:2612.46767.

* `HasCenters.nonempty_homotopyEquiv_of_correspondence` (Theorem 6.1): if a correspondence between
  `X` and a metric space `S` turns distances `≤ a` into distances `≤ β` and distances `≤ β` into
  distances `≤ b`, where `λ b ≤ a` and `b < D₀`, then `ℛ_β(S) ≃ X`.
* `HasCenters.nonempty_homotopyEquiv_of_subset` (Theorem 9.1): if every point of `X` is within `η`
  of a point of `A ⊆ X`, `0 < 2η ≤ (1 - λ) β` and `β + 2η < D₀`, then `ℛ_β(A) ≃ X`.
* `AreClose η R X S` (Definition 6.3): `X` and `S` are `(η, R)`-close.
* `HasCenters.nonempty_homotopyEquiv_of_areClose` (Corollary 6.4): `ℛ_β(S) ≃ X` for `S` that is
  `(η, R)`-close to `X`, if `β ≤ R`, `β + 2η < D₀` and `2 (1 + λ) η ≤ (1 - λ) β`.
* `HasCenters.nonempty_homotopyEquiv_of_areClose_of_lt` (Corollary 6.5, first statement): two
  spaces of this kind that are `(η, R)`-close are homotopy equivalent if `0 < η < (1 - λ) D₀ / 4`
  and `R ≥ 2 (1 + λ) η / (1 - λ)`.

All of them follow from `CenterMap.isHomotopyEquiv_of_maps`: the map `|Φ| : |ℛ_a(X)| → |ℛ_β(S)|`
induced by the correspondence has a left homotopy inverse, by contiguity and Proposition 5.1, and
the right homotopy inverse `σ ↦ c(Ψ(σ))`, by Lemma 4.1. The triangle inequality in `S` is used
nowhere.
-/

@[expose] public section

noncomputable section

open AbstractSimplicialComplex TauCeti.SetLike Metric
open PreAbstractSimplicialComplex (SimplicialMap AreContiguous)

namespace TopComb.SpacesWithCenters

universe u v

attribute [local instance] Classical.decEq

variable {X : Type u} [MetricSpace X] {S : Type v} [MetricSpace S] {lam D₀ : ℝ}

/-- A map that turns distances `≤ a` into distances `≤ β`, as a simplicial map
`ℛ_a(X) → ℛ_β(S)`. -/
def ripsMap (φ : X → S) {a β : ℝ} (ha : 0 < a) (hβ : 0 < β)
    (h : ∀ x x', dist x x' ≤ a → dist (φ x) (φ x') ≤ β) :
    SimplicialMap (ripsComplex X ha).toPreAbstractSimplicialComplex
      (ripsComplex S hβ).toPreAbstractSimplicialComplex where
  toFun := φ
  map_face' σ hσ := by
    refine ⟨hσ.1.image _, ?_⟩
    simp only [Finset.forall_mem_image]
    exact fun x hx y hy => h x y (hσ.2 x hx y hy)

@[simp]
theorem coe_ripsMap (φ : X → S) {a β : ℝ} (ha : 0 < a) (hβ : 0 < β)
    (h : ∀ x x', dist x x' ≤ a → dist (φ x) (φ x') ≤ β) : ⇑(ripsMap φ ha hβ h) = φ := rfl

/-- **The common form of Theorems 6.1 and 9.1 of arXiv:2612.46767.** Let `Φ : X → S` and
`Ψ : S → X` be maps such that `Φ` turns distances `≤ a` into distances `≤ β`, `Ψ` turns distances
`≤ β` into distances `≤ b'`, where `λ b' ≤ a ≤ b` and `b' ≤ b < D₀`, `d(x, ΨΦ(x')) ≤ b` if
`d(x, x') ≤ a`, and `d(Φ(p), s) ≤ β` if `d(p, Ψ(s)) ≤ λ b'`. Then `|Φ| : |ℛ_a(X)| → |ℛ_β(S)|` is
a homotopy equivalence. -/
theorem CenterMap.isHomotopyEquiv_of_maps (c : CenterMap X lam D₀) {Φ : X → S} {Ψ : S → X}
    {a b b' β : ℝ} (ha : 0 < a) (hβ : 0 < β) (hab : a ≤ b) (hbD : b < D₀) (hb' : b' ≤ b)
    (hl : lam * b' ≤ a) (h1 : ∀ x x', dist x x' ≤ a → dist (Φ x) (Φ x') ≤ β)
    (h2 : ∀ s s', dist s s' ≤ β → dist (Ψ s) (Ψ s') ≤ b')
    (h3 : ∀ x x', dist x x' ≤ a → dist x (Ψ (Φ x')) ≤ b)
    (h4 : ∀ p s, dist p (Ψ s) ≤ lam * b' → dist (Φ p) s ≤ β) :
    IsHomotopyEquiv (ripsMap Φ ha hβ h1).realizationMap := by
  have hb : 0 < b := ha.trans_le hab
  have hbD' : b' < D₀ := hb'.trans_lt hbD
  let u := ripsMap Ψ hβ hb fun s s' h => (h2 s s' h).trans hb'
  have hF : ∀ σ ∈ ripsComplex S hβ, ∀ s ∈ σ, ∀ s' ∈ σ, dist (Ψ s) (Ψ s') ≤ b' :=
    fun σ hσ s hs s' hs' => h2 s s' (hσ.2 s hs s' hs')
  let F := c.simplicialMap (ripsComplex S hβ) Ψ ha hbD' hl hF
  refine IsHomotopyEquiv.of_comp_left (u := u.realizationMap)
    (HasCenters.isHomotopyEquiv_ripsInclusion ⟨c⟩ ha hb hab hbD)
    (r := F.realizationMap.comp (toSdMap _)) ?_ ?_
  · -- `Ψ ∘ Φ` is contiguous to the inclusion
    rw [← SimplicialMap.realizationMap_comp]
    refine AreContiguous.homotopic_realizationMap fun σ hσ => ?_
    rw [SimplicialMap.coe_comp, SimplicialMap.coe_inclusion, Finset.image_id]
    have hσ' : σ ∈ ripsComplex X ha := hσ
    refine ⟨hσ'.1.image _ |>.mono Finset.subset_union_left, fun x hx y hy => ?_⟩
    rcases Finset.mem_union.1 hx with hx | hx <;> rcases Finset.mem_union.1 hy with hy | hy
    · obtain ⟨x, hx', rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨y, hy', rfl⟩ := Finset.mem_image.1 hy
      exact (h2 _ _ (h1 _ _ (hσ'.2 x hx' y hy'))).trans hb'
    · obtain ⟨x, hx', rfl⟩ := Finset.mem_image.1 hx
      rw [dist_comm]
      exact h3 _ _ (hσ'.2 y hy x hx')
    · obtain ⟨y, hy', rfl⟩ := Finset.mem_image.1 hy
      exact h3 _ _ (hσ'.2 x hx y hy')
    · exact (hσ'.2 x hx y hy).trans hab
  · -- the centers of the simplices `Ψ(σ)` give a right inverse
    have h := realizationMap_homotopic_of_barycentricSubdivision (isFlagComplex_ripsComplex hβ)
      (SimplicialMap.id (ripsComplex S hβ).toPreAbstractSimplicialComplex)
      ((ripsMap Φ ha hβ h1).comp F) fun σ => by
        rw [SimplicialMap.coe_id, Finset.image_id, SimplicialMap.coe_comp]
        have h5 : ∀ s ∈ σ.1, dist (Φ (F σ)) s ≤ β := fun s hs =>
          h4 _ _ (c.dist_subdivide_le hbD' (hF σ.1 σ.2) hs)
        have hσ : σ.1 ∈ ripsComplex S hβ := σ.2
        refine ⟨Finset.insert_nonempty _ _, fun x hx y hy => ?_⟩
        rcases Finset.mem_insert.1 hx with rfl | hx <;> rcases Finset.mem_insert.1 hy with rfl | hy
        · simpa using hβ.le
        · exact h5 y hy
        · rw [dist_comm]
          exact h5 x hx
        · exact hσ.2 x hx y hy
    rw [SimplicialMap.realizationMap_id, SimplicialMap.realizationMap_comp] at h
    exact h.symm

namespace HasCenters

/-- If `ℛ_{t₀}(X) ≃ X` for some `0 < t₀ < D₀`, then `ℛ_a(X) ≃ X` for every `0 < a < D₀`. -/
theorem nonempty_homotopyEquiv_self (h : HasCenters X lam D₀) (hX : HasRipsModelBelow X D₀)
    {a : ℝ} (ha : 0 < a) (haD : a < D₀) :
    Nonempty (ContinuousMap.HomotopyEquiv (Realization (ripsComplex X ha)) X) := by
  obtain ⟨t₀, ht₀, htD, ⟨e⟩⟩ := hX
  obtain ⟨e'⟩ := h.nonempty_homotopyEquiv_ripsComplex ha ht₀ haD htD
  exact ⟨e'.trans e⟩

/-- **Theorem 6.1 of arXiv:2612.46767.** Let `X` be a metric space with `λ`-centers below `D₀` such
that `ℛ_{t₀}(X) ≃ X` for some `0 < t₀ < D₀`. Let `S` be a metric space, `C ⊆ X × S` a
correspondence, and `a, b, β > 0` with `λ b ≤ a` and `b < D₀`. Suppose that for all
`(x, s), (x', s') ∈ C`, `d_X(x, x') ≤ a` implies `d_S(s, s') ≤ β`, and `d_S(s, s') ≤ β` implies
`d_X(x, x') ≤ b`. Then `ℛ_β(S) ≃ X`. -/
theorem nonempty_homotopyEquiv_of_correspondence (h : HasCenters X lam D₀)
    (hX : HasRipsModelBelow X D₀) {C : Set (X × S)} (hC : IsCorrespondence C) {a b β : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hβ : 0 < β) (hab : lam * b ≤ a) (hbD : b < D₀)
    (h1 : ∀ p ∈ C, ∀ q ∈ C, dist p.1 q.1 ≤ a → dist p.2 q.2 ≤ β)
    (h2 : ∀ p ∈ C, ∀ q ∈ C, dist p.2 q.2 ≤ β → dist p.1 q.1 ≤ b) :
    Nonempty (ContinuousMap.HomotopyEquiv (Realization (ripsComplex S hβ)) X) := by
  obtain ⟨c⟩ := id h
  -- replace `a` by `min a b`
  wlog hle : a ≤ b generalizing a with H
  · refine H hb (by nlinarith [c.lt_one]) (fun p hp q hq hpq => h1 p hp q hq ?_) le_rfl
    exact hpq.trans (le_of_not_ge hle)
  choose Φ hΦ using hC.1
  choose Ψ hΨ using hC.2
  have hmain := c.isHomotopyEquiv_of_maps (Φ := Φ) (Ψ := Ψ) ha hβ hle hbD le_rfl hab
    (fun x x' hx => h1 _ (hΦ x) _ (hΦ x') hx) (fun s s' hs => h2 _ (hΨ s) _ (hΨ s') hs)
    (fun x x' hx => by
      have hΦΦ : dist (Φ x) (Φ x') ≤ β := h1 _ (hΦ x) _ (hΦ x') hx
      exact h2 _ (hΦ x) _ (hΨ (Φ x')) hΦΦ)
    (fun p s hp => h1 _ (hΦ p) _ (hΨ s) (hp.trans hab))
  obtain ⟨e⟩ := hmain.nonempty_homotopyEquiv
  obtain ⟨e'⟩ := h.nonempty_homotopyEquiv_self hX ha (hle.trans_lt hbD)
  exact ⟨e.symm.trans e'⟩

/-- **Theorem 9.1 of arXiv:2612.46767 (samples inside the space).** Let `X` be as in Theorem 6.1
and let `A ⊆ X` carry the restricted metric. Suppose that every point of `X` is within `η` of a
point of `A`, where `η > 0`, `2η ≤ (1 - λ) β` and `β + 2η < D₀`. Then `ℛ_β(A) ≃ X`. -/
theorem nonempty_homotopyEquiv_of_subset (h : HasCenters X lam D₀) (hX : HasRipsModelBelow X D₀)
    {A : Set X} {η β : ℝ} (hη : 0 < η) (hA : ∀ x, ∃ a ∈ A, dist x a ≤ η) (hβ : 0 < β)
    (hηβ : 2 * η ≤ (1 - lam) * β) (hD : β + 2 * η < D₀) :
    Nonempty (ContinuousMap.HomotopyEquiv (Realization (ripsComplex A hβ)) X) := by
  obtain ⟨c⟩ := id h
  choose φ hφA hφ using hA
  have hlβ := mul_pos c.lam_pos hβ
  have ha : 0 < β - 2 * η := by nlinarith
  have hmain := c.isHomotopyEquiv_of_maps (Φ := fun x => (⟨φ x, hφA x⟩ : A)) (Ψ := Subtype.val)
    (a := β - 2 * η) (b := β + 2 * η) (b' := β) ha hβ (by linarith) hD (by linarith)
    (by nlinarith)
    (fun x x' hx => by
      have h1 := dist_triangle4 (φ x) x x' (φ x')
      have h2 := hφ x
      rw [dist_comm] at h2
      have h3 := hφ x'
      change dist (φ x) (φ x') ≤ β
      linarith)
    (fun s s' hs => hs)
    (fun x x' hx => by
      have h1 := dist_triangle x x' (φ x')
      have h3 := hφ x'
      change dist x (φ x') ≤ β + 2 * η
      linarith)
    (fun p s hp => by
      have h1 := dist_triangle_left (φ p) (s : X) p
      have h2 := hφ p
      change dist (φ p) (s : X) ≤ β
      nlinarith)
  obtain ⟨e⟩ := hmain.nonempty_homotopyEquiv
  obtain ⟨e'⟩ := h.nonempty_homotopyEquiv_self hX ha (by linarith)
  exact ⟨e.symm.trans e'⟩

end HasCenters

/-! ### Closeness -/

/-- Metric spaces `X` and `S` are **`(η, R)`-close** if there is a correspondence `C ⊆ X × S` such
that `|d_X(x, x') - d_S(s, s')| ≤ 2η` for all `(x, s), (x', s') ∈ C` with
`min (d_X(x, x')) (d_S(s, s')) ≤ R` (Definition 6.3 of arXiv:2612.46767; there `η ≥ 0` and
`R > 0`). -/
def AreClose (η R : ℝ) (X : Type u) [MetricSpace X] (S : Type v) [MetricSpace S] : Prop :=
  ∃ C : Set (X × S), IsCorrespondence C ∧ ∀ p ∈ C, ∀ q ∈ C,
    min (dist p.1 q.1) (dist p.2 q.2) ≤ R → |dist p.1 q.1 - dist p.2 q.2| ≤ 2 * η

/-- Closeness is symmetric. -/
theorem AreClose.symm {η R : ℝ} (h : AreClose η R X S) : AreClose η R S X := by
  obtain ⟨C, hC, h⟩ := h
  refine ⟨Prod.swap ⁻¹' C, ⟨hC.2, hC.1⟩, fun p hp q hq hpq => ?_⟩
  rw [abs_sub_comm]
  exact h _ hp _ hq (by rwa [min_comm] at hpq)

/-- Compact spaces with `d_GH(X, S) < η` are `(η, R)`-close for every `R` (Definition 6.3 of
arXiv:2612.46767). -/
theorem areClose_of_ghDist_lt [CompactSpace X] [Nonempty X] [CompactSpace S] [Nonempty S] {η : ℝ}
    (h : GromovHausdorff.ghDist X S < η) (R : ℝ) : AreClose η R X S := by
  refine ⟨GromovHausdorff.optimalCorrespondence X S,
    GromovHausdorff.isCorrespondence_optimalCorrespondence X S, fun p hp q hq _ => ?_⟩
  refine (abs_dist_sub_le_distortion (edistortion_ne_top_of_compactSpace _) hp hq).trans ?_
  rw [GromovHausdorff.distortion_optimalCorrespondence]
  linarith

namespace HasCenters

/-- **Corollary 6.4 of arXiv:2612.46767.** Let `X` be as in Theorem 6.1, and let `S` be
`(η, R)`-close to `X`. If `β ≤ R`, `β + 2η < D₀` and `2 (1 + λ) η ≤ (1 - λ) β`, then
`ℛ_β(S) ≃ X`. -/
theorem nonempty_homotopyEquiv_of_areClose (h : HasCenters X lam D₀) (hX : HasRipsModelBelow X D₀)
    {η R β : ℝ} (hη : 0 ≤ η) (hS : AreClose η R X S) (hβ : 0 < β) (hβR : β ≤ R)
    (hD : β + 2 * η < D₀) (hηβ : 2 * (1 + lam) * η ≤ (1 - lam) * β) :
    Nonempty (ContinuousMap.HomotopyEquiv (Realization (ripsComplex S hβ)) X) := by
  obtain ⟨c⟩ := id h
  obtain ⟨C, hC, hclose⟩ := hS
  have hl := mul_nonneg c.lam_nonneg hη
  have hlβ := mul_pos c.lam_pos hβ
  refine h.nonempty_homotopyEquiv_of_correspondence hX hC (a := β - 2 * η) (b := β + 2 * η)
    (by nlinarith) (by linarith) hβ (by nlinarith) hD (fun p hp q hq hpq => ?_)
    fun p hp q hq hpq => ?_
  · have h1 := (abs_le.1 (hclose p hp q hq ((min_le_left _ _).trans (by linarith)))).1
    linarith
  · have h1 := (abs_le.1 (hclose p hp q hq ((min_le_right _ _).trans (by linarith)))).2
    linarith

/-- **Corollary 6.5 of arXiv:2612.46767 (stability).** Let `X` and `X'` both satisfy the hypotheses
of Theorem 6.1, with the same `λ` and `D₀`. If `X` and `X'` are `(η, R)`-close with
`0 < η < (1 - λ) D₀ / 4` and `R ≥ 2 (1 + λ) η / (1 - λ)`, then `X ≃ X'`. -/
theorem nonempty_homotopyEquiv_of_areClose_of_lt {X' : Type v} [MetricSpace X']
    (h : HasCenters X lam D₀) (hX : HasRipsModelBelow X D₀) (h' : HasCenters X' lam D₀)
    (hX' : HasRipsModelBelow X' D₀) {η R : ℝ} (hclose : AreClose η R X X') (hη : 0 < η)
    (hηD : η < (1 - lam) / 4 * D₀) (hR : 2 * (1 + lam) / (1 - lam) * η ≤ R) :
    Nonempty (ContinuousMap.HomotopyEquiv X X') := by
  obtain ⟨c⟩ := id h
  have h1 := c.one_sub_pos
  have h2 := c.lam_pos
  have hβ : 0 < 2 * (1 + lam) / (1 - lam) * η := by positivity
  have hD : 2 * (1 + lam) / (1 - lam) * η + 2 * η < D₀ := by
    have : 2 * (1 + lam) / (1 - lam) * η + 2 * η = 4 * η / (1 - lam) := by
      field_simp
      ring
    rw [this, div_lt_iff₀ h1]
    linarith
  obtain ⟨e⟩ := h.nonempty_homotopyEquiv_of_areClose hX hη.le hclose hβ hR hD
    (le_of_eq (by field_simp))
  obtain ⟨e'⟩ := h'.nonempty_homotopyEquiv_self hX' hβ (by linarith)
  exact ⟨e.symm.trans e'⟩

end HasCenters

end TopComb.SpacesWithCenters
