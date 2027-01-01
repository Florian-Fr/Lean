module

public import TopComb.SpacesWithCenters.Approximation
public import TopComb.SpacesWithCenters.Reconstruction

/-!
# Hausmann's theorem for complete spaces with centers

If `X` is a complete metric space with `λ`-centers below `D₀`, then `ℛ_β(X) ≃ X` for every
`0 < β < D₀` (`TopComb.SpacesWithCenters.HasCenters.nonempty_homotopyEquiv_ripsComplex_self`,
Theorem 5.5 of R. Komendarczyk, *Homotopy stability and Vietoris–Rips reconstruction for spaces
with centers*, arXiv:2612.46767). No compactness is assumed.

One homotopy equivalence `ρ : |ℛ_β(X)| → X`, for a small `β`, is the extension of the identity on
vertices given by Proposition 2.9 of arXiv:2612.46767; a homotopy inverse `φ : X → |ℛ_β(X)|` comes
from a partition of unity (`TopComb.SpacesWithCenters.partitionMap`). Consequently
`HasRipsModelBelow X D₀` holds for complete spaces with centers
(`HasCenters.hasRipsModelBelow`), the remark in Theorem 6.1 of arXiv:2612.46767.

* `TopComb.SpacesWithCenters.homotopic_of_common_simplex`: two continuous maps between realizations
  of arbitrary simplicial complexes such that the two values at every point lie in a common closed
  simplex are homotopic, by the straight-line homotopy.
-/

@[expose] public section

noncomputable section

open Metric AbstractSimplicialComplex Filter Topology TauCeti.SetLike
open PreAbstractSimplicialComplex (SimplicialMap)

namespace TopComb.SpacesWithCenters

universe u

attribute [local instance] Classical.decEq

/-! ### Straight-line homotopies between realizations -/

section StraightLine

variable {V W : Type*} {K : AbstractSimplicialComplex V} {L : AbstractSimplicialComplex W}

/-- Two continuous maps `|K| → |L|` such that the two values at every point lie in a common closed
simplex of `L` are homotopic, by the straight-line homotopy. No finiteness is assumed. -/
theorem homotopic_of_common_simplex (f₀ f₁ : C(Realization K, Realization L))
    (h : ∀ p, ∃ s ∈ L, (f₀ p).1.support ⊆ s ∧ (f₁ p).1.support ⊆ s) : f₀.Homotopic f₁ := by
  refine ⟨⟨⟨fun q => Simplicial.realizationSegment q.1 (f₀ q.2) (f₁ q.2) (h q.2), ?_⟩,
    fun p => Simplicial.realizationSegment_zero _ _ (h p),
    fun p => Simplicial.realizationSegment_one _ _ (h p)⟩⟩
  rw [continuous_prod_iff_faceInclusion]
  intro σ
  let j : C(StandardSimplex σ.1, Realization K) :=
    ⟨faceInclusion K σ, continuous_faceInclusion K σ⟩
  refine (Simplicial.straightLineHomotopy (f₀.comp j) (f₁.comp j) (fun x => h (j x)) (fun x => ?_)
    ∅ (fun _ hx => hx.elim)).continuous
  obtain ⟨τ₀, h₀⟩ := Simplicial.eventually_support_subset_of_continuous (f₀.comp j) x
  obtain ⟨τ₁, h₁⟩ := Simplicial.eventually_support_subset_of_continuous (f₁.comp j) x
  exact ⟨τ₀ ∪ τ₁, (h₀.and h₁).mono fun y hy =>
    ⟨hy.1.trans Finset.subset_union_left, hy.2.trans Finset.subset_union_right⟩⟩

end StraightLine

/-! ### Maps into the Vietoris–Rips complex from a partition of unity -/

section PartitionMap

variable {X : Type u} [MetricSpace X]

/-- For a partition of unity `(ψ_x)` on `X`, indexed by the points of `X`, with
`supp ψ_x ⊆ B(x, r)`, and `2r ≤ β`, the map `y ↦ ∑ ψ_x(y) · x` from `X` to `|ℛ_β(X)|`. -/
def partitionMap (ρ : PartitionOfUnity X X) {r β : ℝ} (hρ : ρ.IsSubordinate fun x => ball x r)
    (hβ : 0 < β) (h : 2 * r ≤ β) : C(X, Realization (ripsComplex X hβ)) :=
  (SimplicialMap.realizationMap (K := Nerve.partitionNerve ρ) (L := ripsComplex X hβ)
    { toFun := id
      map_face' := fun σ hσ => by
        rw [Finset.image_id]
        rcases hσ.2 with ⟨a, -, ha⟩ | ⟨i, rfl⟩
        · refine ⟨hσ.1, fun x hx y hy => ?_⟩
          have h1 : dist a x < r :=
            Nerve.mem_of_isSubordinate ρ hρ ((ρ.mem_finsupport a).1 (ha hx))
          have h2 : dist a y < r :=
            Nerve.mem_of_isSubordinate ρ hρ ((ρ.mem_finsupport a).1 (ha hy))
          linarith [dist_triangle_left x y a]
        · exact (ripsComplex X hβ).singleton_mem i }).comp (Nerve.partitionNerveMap ρ)

/-- The value of `partitionMap` at `y` is carried by points at distance `< r` from `y`. -/
theorem dist_lt_of_mem_support_partitionMap {ρ : PartitionOfUnity X X} {r β : ℝ}
    {hρ : ρ.IsSubordinate fun x => ball x r} {hβ : 0 < β} {h : 2 * r ≤ β} {y x : X}
    (hx : x ∈ (partitionMap ρ hρ hβ h y).1.support) : dist y x < r := by
  rw [partitionMap, ContinuousMap.comp_apply,
    TauCeti.PreAbstractSimplicialComplex.SimplicialMap.support_realizationMap,
    Nerve.support_partitionNerveMap, SimplicialMap.coe_mk, Finset.image_id] at hx
  exact Nerve.mem_of_isSubordinate ρ hρ ((ρ.mem_finsupport y).1 hx)

end PartitionMap

/-! ### Theorem 5.5 -/

variable {X : Type u} [MetricSpace X] [CompleteSpace X] {lam D₀ : ℝ}

/-- Theorem 5.5 of arXiv:2612.46767 for one small scale: with `β = 2r` and `r = (1 - λ) D₀ / 8`, the
extension `ρ : |ℛ_β(X)| → X` of the identity on vertices is a homotopy equivalence. -/
theorem CenterMap.exists_isHomotopyEquiv_ripsComplex (c : CenterMap X lam D₀) :
    ∃ (β : ℝ) (hβ : 0 < β), β < D₀ ∧
      ∃ f : C(Realization (ripsComplex X hβ), X), IsHomotopyEquiv f := by
  have hl := c.lam_pos
  have hl1 := c.one_sub_pos
  have hD := c.pos
  have hlD := mul_pos hl hD
  set r := (1 - lam) * D₀ / 8 with hr
  have hr0 : 0 < r := by positivity
  have hβ : 0 < 2 * r := by positivity
  have hrD : 8 * r = D₀ - lam * D₀ := by rw [hr]; ring
  have hβD : 2 * r < D₀ := by linarith
  -- `λ/(1 - λ) · 2r = λ D₀ / 4`
  have hbound : lam / (1 - lam) * (2 * r) = lam * D₀ / 4 := by
    rw [hr]
    field_simp
    ring
  have hlD' : lam * D₀ < D₀ := by nlinarith [c.lt_one]
  have hadm : CenterMap.IsAdmissible D₀ (ripsComplex X hβ) id := fun σ hσ => by
    rw [Set.image_id]
    exact (mem_ripsComplex_iff_diam_le.1 hσ).2.trans_lt hβD
  let F := c.realize (ripsComplex X hβ) id hadm
  have hF : ∀ (p : Realization (ripsComplex X hβ)), ∀ v ∈ p.1.support,
      dist (F p) v ≤ lam * D₀ / 4 := fun p v hv => by
    rw [← hbound]
    exact c.dist_realize_le hadm p hβD (support_mem _ p).2 hv
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate (X := X) isClosed_univ
    (fun x : X => ball x r) (fun _ => isOpen_ball)
    fun x _ => Set.mem_iUnion.2 ⟨x, mem_ball_self hr0⟩
  let φ := partitionMap ρ hρ hβ le_rfl
  have hφ : ∀ y, ∀ x ∈ (φ y).1.support, dist y x < r := fun y x hx =>
    dist_lt_of_mem_support_partitionMap hx
  refine ⟨2 * r, hβ, hβD, F, φ, ?_, ?_⟩
  · -- `φ ∘ F` and the identity are homotopic in a larger complex
    set β' := max (2 * r) (lam * D₀ / 4 + r) with hβ'
    have hβ'0 : 0 < β' := lt_max_of_lt_left hβ
    have hβ'D : β' < D₀ := max_lt hβD (by linarith)
    refine IsHomotopyEquiv.homotopic_of_comp_left
      (HasCenters.isHomotopyEquiv_ripsInclusion ⟨c⟩ hβ hβ'0 (le_max_left _ _) hβ'D)
      (homotopic_of_common_simplex _ _ fun p => ⟨(φ (F p)).1.support ∪ p.1.support, ?_, ?_, ?_⟩)
    · have h1 : ∀ x ∈ (φ (F p)).1.support, ∀ v ∈ p.1.support, dist x v ≤ β' := fun x hx v hv => by
        have h2 := dist_triangle_left x v (F p)
        have h3 := hF p v hv
        have h4 := hφ _ x hx
        exact le_trans (by linarith) (le_max_right _ _)
      refine ⟨(support_nonempty _ p).mono Finset.subset_union_right, fun x hx y hy => ?_⟩
      rcases Finset.mem_union.1 hx with hx | hx <;> rcases Finset.mem_union.1 hy with hy | hy
      · exact ((support_mem _ (φ (F p))).2 x hx y hy).trans (le_max_left _ _)
      · exact h1 x hx y hy
      · rw [dist_comm]
        exact h1 y hy x hx
      · exact ((support_mem _ p).2 x hx y hy).trans (le_max_left _ _)
    · rw [ContinuousMap.comp_apply, ripsInclusion_val]
      exact Finset.subset_union_left
    · rw [ContinuousMap.comp_apply, ripsInclusion_val]
      exact Finset.subset_union_right
  · -- `F ∘ φ` is close to the identity
    refine HasCenters.homotopic_of_dist_le ⟨c⟩ (η := r + lam * D₀ / 4) (fun y => ?_) (by linarith)
    obtain ⟨x, hx⟩ := support_nonempty _ (φ y)
    have h1 := hF (φ y) x hx
    have h2 := hφ y x hx
    have h3 := dist_triangle_right (F (φ y)) y x
    change dist (F (φ y)) y ≤ _
    linarith

namespace HasCenters

/-- A complete space with `λ`-centers below `D₀` satisfies the second hypothesis of Theorem 6.1 of
arXiv:2612.46767. -/
theorem hasRipsModelBelow (h : HasCenters X lam D₀) : HasRipsModelBelow X D₀ := by
  obtain ⟨c⟩ := h
  obtain ⟨β, hβ, hβD, f, hf⟩ := c.exists_isHomotopyEquiv_ripsComplex
  exact ⟨β, hβ, hβD, hf.nonempty_homotopyEquiv⟩

/-- **Theorem 5.5 of arXiv:2612.46767 (Hausmann's theorem from centers).** Let `X` be a complete
metric space with `λ`-centers below `D₀`. Then `ℛ_β(X) ≃ X` for every `0 < β < D₀`. -/
theorem nonempty_homotopyEquiv_ripsComplex_self (h : HasCenters X lam D₀) {β : ℝ} (hβ : 0 < β)
    (hβD : β < D₀) :
    Nonempty (ContinuousMap.HomotopyEquiv (Realization (ripsComplex X hβ)) X) :=
  h.nonempty_homotopyEquiv_self h.hasRipsModelBelow hβ hβD

end HasCenters

end TopComb.SpacesWithCenters
