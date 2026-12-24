module

public import TopComb.SerreGeneralGroups.SimplexCharts

/-!
# Cochains of a simplicially locally trivial map

Let `π : E → B` be a map of simplicial sets and `Z ⊆ E` a subcomplex, such that the pullback of
`(E, Z)` along every simplex `σ : Δ[p] → B` is isomorphic to `Δ[p] × (Y, D)`
(`TopComb.TrivialSystem`). The filtration `F^p` of the cochains of `(E, Z)` by the skeleta of `B`
has the classical first page: `H^{p + q}(F^p / F^{p + 1})` is the group of all functions on the
non-degenerate `p`-simplices of `B` with values in `H^q(Y, D)`.

* `TopComb.TrivialSystem.exists_valueClass_eq`: every function is the function of values of some
  `x ∈ F^p` with `d x ∈ F^{p + 1}`;
* `TopComb.TrivialSystem.exists_of_valueClass_eq_zero`: if the values of `x` are zero, then
  `x = d w + y` with `w ∈ F^p` and `y ∈ F^{p + 1}`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Opposite Simplicial MonoidalCategory SSet TauCeti HomologicalComplex

namespace TopComb

variable {k : Type} [CommRing k] {P Q : SSetPair.{0}} {B : SSet.{0}} {π : P.right ⟶ B}

/-- The chart is an isomorphism onto the pullback along the simplex. -/
structure SimplexChart.IsPullback {p : ℕ} {σ : B _⦋p⦌} (T : SimplexChart Q π σ) : Prop where
  mem_iff : ∀ (n : ℕ) (z : (Δ[p] ⊗ Q.right : SSet.{0}) _⦋n⦌),
    T.toHom.app _ z ∈ (pairSub P).obj (op ⦋n⦌) → z.2 ∈ (pairSub Q).obj (op ⦋n⦌)
  injective : ∀ (n : ℕ) (α : (Δ[p] : SSet.{0}) _⦋n⦌) (f f' : Q.right _⦋n⦌),
    T.toHom.app (op ⦋n⦌) (α, f) = T.toHom.app (op ⦋n⦌) (α, f') → f = f'
  surjective : ∀ (n : ℕ) (α : (Δ[p] : SSet.{0}) _⦋n⦌) (ρ : P.right _⦋n⦌),
    π.app _ ρ = (SSet.yonedaEquiv.symm σ).app _ α → ∃ f, T.toHom.app (op ⦋n⦌) (α, f) = ρ

variable (Q π) in
/-- A choice of charts that are isomorphisms onto the pullbacks over all simplices of the base. -/
structure TrivialSystem where
  /-- The charts. -/
  chart : ∀ {p : ℕ} (σ : B _⦋p⦌), SimplexChart Q π σ
  isPullback : ∀ {p : ℕ} (σ : B _⦋p⦌), (chart σ).IsPullback

namespace TrivialSystem

variable (T : TrivialSystem Q π)

/-- A simplex over a non-degenerate `p`-simplex `σ`, which does not lie over the boundary, comes
from a unique `σ` and a unique simplex of `Δ[p] × Y`. -/
theorem unique_chart {p n : ℕ} {σ σ' : B.nonDegenerate p}
    {z z' : (Δ[p] ⊗ Q.right : SSet.{0}) _⦋n⦌} (hz : z.1 ∉ (boundary p).obj (op ⦋n⦌))
    (h : (T.chart σ.1).toHom.app _ z = (T.chart σ'.1).toHom.app _ z') : σ = σ' ∧ z = z' := by
  have h₁ : B.map (stdSimplex.objEquiv z.1).op σ.1 = B.map (stdSimplex.objEquiv z'.1).op σ'.1 := by
    have h₂ := congrArg (π.app _) h
    rwa [(T.chart σ.1).over, (T.chart σ'.1).over] at h₂
  have := epi_of_notMem_boundary hz
  have h₂ := B.unique_nonDegenerate_simplex _ (m := p) (stdSimplex.objEquiv z.1) σ rfl
    (stdSimplex.objEquiv z'.1) σ' h₁
  have h₃ := B.unique_nonDegenerate_map _ (m := p) (stdSimplex.objEquiv z.1) σ rfl
    (stdSimplex.objEquiv z'.1) σ' h₁
  subst h₂
  obtain ⟨α, f⟩ := z
  obtain ⟨α', f'⟩ := z'
  obtain rfl : α = α' := stdSimplex.objEquiv.injective h₃
  exact ⟨rfl, Prod.ext rfl ((T.isPullback σ.1).injective n α f f' h)⟩

theorem over_notMem_skeleton {p n : ℕ} {σ : B.nonDegenerate p}
    {z : (Δ[p] ⊗ Q.right : SSet.{0}) _⦋n⦌} (hz : z.1 ∉ (boundary p).obj (op ⦋n⦌)) :
    π.app _ ((T.chart σ.1).toHom.app _ z) ∉ (B.skeleton p).obj (op ⦋n⦌) := by
  have := epi_of_notMem_boundary hz
  rw [(T.chart σ.1).over]
  exact notMem_skeleton_of_epi σ.2 (show ⦋n⦌ ⟶ ⦋p⦌ from stdSimplex.objEquiv z.1)

/-- **Gluing.** Cochains of `Δ[p] × Y` that vanish on `∂Δ[p] × Y ∪ Δ[p] × D`, one for every
non-degenerate `p`-simplex `σ`, are the pullbacks of an element of `F^p`. -/
theorem exists_glue {p n : ℕ} (w : B.nonDegenerate p → (Δ[p] ⊗ Q.right : SSet.{0}) _⦋n⦌ → k)
    (hw : ∀ σ, VanishesOn (boxSub (pairSub Q) p) (w σ)) : ∃ x : P.right _⦋n⦌ → k,
      VanishesOn (stageSub π p) x ∧ ∀ σ : B.nonDegenerate p, (T.chart σ.1).pull x = w σ := by
  classical
  let I (ρ : P.right _⦋n⦌) : Prop := ∃ s : B.nonDegenerate p × (Δ[p] ⊗ Q.right : SSet.{0}) _⦋n⦌,
    s.2.1 ∉ (boundary p).obj (op ⦋n⦌) ∧ (T.chart s.1.1).toHom.app _ s.2 = ρ
  let x : P.right _⦋n⦌ → k := fun ρ ↦ if h : I ρ then w h.choose.1 h.choose.2 else 0
  have hx (σ : B.nonDegenerate p) (z : (Δ[p] ⊗ Q.right : SSet.{0}) _⦋n⦌)
      (hz : z.1 ∉ (boundary p).obj (op ⦋n⦌)) : x ((T.chart σ.1).toHom.app _ z) = w σ z := by
    have h : I ((T.chart σ.1).toHom.app _ z) := ⟨(σ, z), hz, rfl⟩
    refine (dite_eq_left h).trans ?_
    obtain ⟨h₁, h₂⟩ := T.unique_chart hz h.choose_spec.2.symm
    rw [← h₁, ← h₂]
  have hx₀ (ρ : P.right _⦋n⦌) (h : ρ ∈ (stageSub π p).obj (op ⦋n⦌)) : x ρ = 0 := by
    by_cases hI : I ρ
    · obtain ⟨⟨σ, z⟩, hz, rfl⟩ := hI
      refine (hx σ z hz).trans ?_
      rcases mem_stageSub.1 h with h | h
      · exact absurd h (T.over_notMem_skeleton hz)
      · exact hw σ z (mem_boxSub.2 (Or.inr ((T.isPullback σ.1).mem_iff n z h)))
    · exact dite_eq_right hI
  refine ⟨x, hx₀, fun σ ↦ funext fun z ↦ ?_⟩
  by_cases hz : z.1 ∈ (boundary p).obj (op ⦋n⦌)
  · rw [hw σ z (mem_boxSub.2 (Or.inl hz))]
    exact (T.chart σ.1).vanishesOn_pull hx₀ z (mem_boxSub.2 (Or.inl hz))
  · exact hx σ z hz

/-- An element of `F^p` whose pullbacks under the charts over the non-degenerate `p`-simplices are
zero is an element of `F^{p + 1}`. -/
theorem vanishesOn_succ {p n : ℕ} {x : P.right _⦋n⦌ → k} (hx : VanishesOn (stageSub π p) x)
    (h : ∀ σ : B.nonDegenerate p, (T.chart σ.1).pull x = 0) :
    VanishesOn (stageSub π (p + 1)) x := by
  intro ρ hρ
  by_cases h₀ : ρ ∈ (stageSub π p).obj (op ⦋n⦌)
  · exact hx ρ h₀
  have h₁ : π.app _ ρ ∉ (B.skeleton p).obj (op ⦋n⦌) := fun h' ↦ h₀ (mem_stageSub.2 (Or.inl h'))
  have h₂ := (mem_stageSub.1 hρ).resolve_right fun h' ↦ h₀ (mem_stageSub.2 (Or.inr h'))
  obtain ⟨f, _, σ, hf⟩ := exists_nonDegenerate_of_mem_skeleton h₂ h₁
  obtain ⟨g, rfl⟩ := (T.isPullback σ.1).surjective n (stdSimplex.objEquiv.symm f) ρ (by
    rw [hf, yonedaEquiv_symm_app_eq, Equiv.apply_symm_apply])
  exact congrFun (h σ) (stdSimplex.objEquiv.symm f, g)

/-- **The first page, surjectivity.** Every function on the non-degenerate `p`-simplices with values
in `H^q(Y, D)` is the function of classes of an element of `F^p` with coboundary in `F^{p + 1}`. -/
theorem exists_valueClass_eq {p q n : ℕ} (h : p + q = n)
    (u : B.nonDegenerate p → (relCochains k Q).homology q) :
    ∃ x : filteredCochains k π 1 p n, ∀ σ : B.nonDegenerate p,
      (T.chart σ.1).valueClass h x = u σ := by
  choose z hz using fun σ ↦ surjective_relClass (u σ)
  choose w hw hdw hv using fun σ ↦ exists_shuffleValue p h (z σ).2.1 (z σ).2.2
  obtain ⟨x, hx, hxw⟩ := T.exists_glue w hw
  refine ⟨⟨x, hx, T.vanishesOn_succ hx.cobd fun σ ↦ ?_⟩, fun σ ↦ ?_⟩
  · rw [SimplexChart.pull_cobd, hxw, hdw]
  · rw [SimplexChart.valueClass_apply, ← hz σ, relClass_eq_iff]
    change IsRelCobd _ (shuffleValue p q n h ((T.chart σ.1).pull x) - (z σ).1)
    rw [hxw]
    exact hv σ

/-- **The first page, injectivity.** If the classes of `x ∈ F^p` with coboundary in `F^{p + 1}` are
zero, then `x = d w + y` with `w ∈ F^p` and `y ∈ F^{p + 1}`. -/
theorem exists_of_valueClass_eq_zero {p q n : ℕ} (h : p + q = n) (x : filteredCochains k π 1 p n)
    (hx : ∀ σ : B.nonDegenerate p, (T.chart σ.1).valueClass h x = 0) :
    ∃ y : P.right _⦋n⦌ → k, VanishesOn (stageSub π (p + 1)) y ∧
      IsRelCobd (stageSub π p) (x.1 - y) := by
  have h₁ (σ : B.nonDegenerate p) :
      IsRelCobd (boxSub (pairSub Q) p) ((T.chart σ.1).pull x.1) := by
    refine isRelCobd_of_shuffleValue p h ((T.chart σ.1).vanishesOn_pull x.2.1) ?_
      ((SimplexChart.valueClass_eq_zero_iff _ h x).1 (hx σ))
    rw [← SimplexChart.pull_cobd, SimplexChart.pull_eq_zero _ x.2.2]
  cases n with
  | zero => exact ⟨x.1, T.vanishesOn_succ x.2.1 h₁, by rw [sub_self]; exact isRelCobd_zero _⟩
  | succ n =>
    choose w hw hwx using h₁
    obtain ⟨u, hu, huw⟩ := T.exists_glue w hw
    refine ⟨x.1 - simplexCobd _ n u, T.vanishesOn_succ (x.2.1.sub hu.cobd) fun σ ↦ ?_,
      u, hu, (sub_sub_cancel _ _).symm⟩
    have h₂ : (T.chart σ.1).pull (x.1 - simplexCobd _ n u) =
      (T.chart σ.1).pull x.1 - (T.chart σ.1).pull (simplexCobd _ n u) := rfl
    rw [h₂, SimplexChart.pull_cobd, huw, hwx, sub_self]

end TrivialSystem

end TopComb
