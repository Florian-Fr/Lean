module

public import TopComb.StageLocalization.Formula

/-!
# The localization formula for an invariant submanifold

Let the circle act on `Y` with the fixed point components `F_j`, and let `N` be an invariant
subspace with an equivariant tube `σ` in `Y` that contains some of the `F_j` and is disjoint from
the others, for example a union of components of the fixed set of a finite cyclic subgroup. Let `s`
be a class of the tube of `N`, with the Euler class `e_N`, let `e_j` be the Euler class of the class
`t_j` of the tube of `F_j` in `Y`, and let `e'_j`, `F_j ⊆ N`, be classes, for example the Euler
classes of the normal bundles of `F_j` in `N`, with

`e_j = η_j e'_j ⌣ e_N|_{F_j}`, `η_j = ±1`.

The sign `η_j` compares the orientation of the normal bundle of `F_j` in `Y` with the sum of the
orientations of the normal bundle of `F_j` in `N` and of the normal bundle of `N` in `Y`, in this
order. All integrals are those of `Y`, so `N` needs no orientation.

* `TopComb.StageLocalization.exists_sum_submanifold_eq`: if `b_j ⌣ e'_j = β|_{F_j}`, then
  `∑_{F_j ⊆ N} η_j ∫_{F_j} b_j = ∫_N β`;
* `TopComb.StageLocalization.exists_sum_submanifold_eq_zero`: the sum is zero if
  `b_j ⌣ e'_j = (β ⌣ w)|_{F_j}` for a class `w` of positive degree of `BS¹`.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction

namespace TopComb.StageLocalization

variable {Y : Type} [TopologicalSpace Y] [MulAction Circle Y] [ContinuousSMul Circle Y]
  [CompactSpace Y] [T2Space Y] {J : Type} [Fintype J] {F : J → Type} [∀ j, TopologicalSpace (F j)]
  [∀ j, MulAction Circle (F j)] (τ : ∀ j, EquivariantTube Y (F j))
  (hd : Pairwise (Function.onFun Disjoint fun j ↦ range (τ j).embed))
  (hfix : fixedPoints Circle Y ⊆ ⋃ j, range (τ j).embed)
  {N : Type} [TopologicalSpace N] [MulAction Circle N] (σ : EquivariantTube Y N)
  (P : J → Prop) [DecidablePred P] (ι : ∀ j : {j // P j}, C(F j, N))
  (hι : ∀ j (g : Circle) x, ι j (g • x) = g • ι j x)
  (hσ : ∀ j x, σ.core (ι j x) = (τ j).core x)
  (hP : ∀ j, ¬ P j → ∀ x, (τ j).core x ∉ range σ.core)

include hd hfix hσ hP

/-- **The localization formula for an invariant submanifold.** Let the circle act continuously on
the compact Hausdorff space `Y`, let `τ_j` be finitely many equivariant tubes of circle spaces
`F_j` in `Y` with disjoint images that cover the fixed points, let `σ` be an equivariant tube of `N`
in `Y`, such that `N` contains the `F_j` with `j ∈ P` and is disjoint from the others, and let
`d` be a natural number. There is an `N₀` such that for every field `K` of characteristic zero
with `H^n(Y; K) = 0` for `n > d`, every `n ≥ N₀`, every linear form `ε` on `H^d(Y; K)`, all
classes `s` of the tube of `N` and `t_j` of the tubes of `F_j`, and all classes `e'_j` and signs
`η_j`, `j ∈ P`, with `e(t_j) = η_j e'_j ⌣ e(s)|_{F_j}`: if `β` is a class of `N` and
`b_j ⌣ e'_j = β|_{F_j}` for `j ∈ P`, then `∑_{j ∈ P} η_j ∫_{F_j} b_j = ∫_N β`. -/
theorem exists_sum_submanifold_eq (d : ℕ) :
    ∃ N₀ : ℕ, ∀ (K : Type) [Field K] [CharZero K],
      (∀ n, d < n → ∀ a : CohomologyGroup K (TopCat.of Y) n, a = 0) → ∀ n, N₀ ≤ n →
      ∀ {r r' p : {j // P j} → ℕ} {k m : ℕ} (ε : CohomologyGroup K (TopCat.of Y) d →ₗ[K] K)
        (z : ScalarSphere n) (s : (σ.stage (ScalarSphere n)).ThomGroup K k)
        (t : ∀ j : {j // P j}, ((τ j).stage (ScalarSphere n)).ThomGroup K (r j))
        (e' : ∀ j : {j // P j}, CohomologyGroup K (TopCat.of (Stage (ScalarSphere n) (F j))) (r' j))
        (η : {j // P j} → K) (_ : ∀ j, η j * η j = 1) (hr : ∀ j, r' j + k = r j)
        (_ : ∀ j, Tube.euler (t j) = η j • cohomologyCup (hr j) (e' j)
          (pull (stageMap (ScalarSphere n) (ι j) (hι j)) k (Tube.euler s)))
        (hm : m + k = d) (hp : ∀ j, p j + r' j = m) (h : ∀ j, p j + r j = d)
        (β : CohomologyGroup K (TopCat.of (Stage (ScalarSphere n) N)) m)
        (b : ∀ j : {j // P j}, CohomologyGroup K (TopCat.of (Stage (ScalarSphere n) (F j))) (p j)),
        (∀ j, cohomologyCup (hp j) (b j) (e' j) =
          pull (stageMap (ScalarSphere n) (ι j) (hι j)) m β) →
        ∑ j : {j // P j}, η j * (τ j).integral ε z (t j) (h j) (b j) = σ.integral ε z s hm β := by
  obtain ⟨M, hM⟩ := exists_eq_zero_of_pull_core τ hd hfix
  refine ⟨d + M, fun K _ _ hY n hn r r' p k m ε z s t e' η hη hr he hm hp h β b hb ↦ ?_⟩
  have hdis (i j : J) (hij : i ≠ j) (w) :
      ((τ j).stage (ScalarSphere n)).core w ∉ range ((τ i).stage (ScalarSphere n)).core := by
    induction w using Quotient.inductionOn with | _ z
    intro hz
    have h₁ : (τ j).core z.2 ∈ range (τ i).core := (τ i).stageMk_mem_range_core.1 hz
    obtain ⟨x, hx⟩ := h₁
    exact disjoint_left.1 (hd hij) ⟨(τ i).zero x, hx⟩ ⟨(τ j).zero z.2, rfl⟩
  have key : Tube.push s hm β = ∑ j : {j // P j}, Tube.push (t j) (h j) (η j • b j) := by
    refine sub_eq_zero.1 (hM K (ScalarSphere n) (ScalarSphere.toJoin n) (ScalarSphere.toJoin_smul n)
      d (fun q hq hq' ↦ eq_zero_of_sphere_prod K (by omega) (hY q hq)) _ fun l ↦ ?_)
    by_cases hl : P l
    · have e₁ := pull_core_sum_push (τ := fun j : {j // P j} ↦ (τ j).stage (ScalarSphere n))
        (fun i j hij ↦ hdis i j fun e ↦ hij (Subtype.ext e)) t h (fun j ↦ η j • b j) ⟨l, hl⟩
      have e₂ : ((τ l).stage (ScalarSphere n)).core =
          (σ.stage (ScalarSphere n)).core.comp
            (stageMap (ScalarSphere n) (ι ⟨l, hl⟩) (hι ⟨l, hl⟩)) := by
        rw [EquivariantTube.stage_core, EquivariantTube.stage_core]
        exact ContinuousMap.ext fun w ↦ Quotient.inductionOn w fun x ↦
          congrArg (fun y ↦ stageMk (x.1, y)) (hσ ⟨l, hl⟩ x.2).symm
      rw [map_sub, e₁, he, e₂, pull_comp, Tube.pull_core_push, pull_cup, ← hb, map_smul, map_smul,
        LinearMap.smul_apply, smul_smul, hη, one_smul, sub_eq_zero]
      exact cohomologyCup_assoc _ _ _ _ _ _ _
    · rw [map_sub, map_sum, Finset.sum_eq_zero fun (j : {j // P j}) _ ↦ Tube.pull_push_eq_zero _
        (hdis j l fun e ↦ hl (e ▸ j.2)) _ _ _, sub_zero]
      refine Tube.pull_push_eq_zero _ (fun w hw ↦ ?_) _ _ _
      induction w using Quotient.inductionOn with | _ x
      exact hP l hl x.2 (σ.stageMk_mem_range_core.1 hw)
  rw [σ.integral_eq, key, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← (τ j).integral_eq, map_smul, smul_eq_mul]

/-- **The localization formula for an invariant submanifold in lower degrees.** In the situation of
`exists_sum_submanifold_eq` let `β ∈ H^i(S ×_{S¹} N)` and let `w ∈ H^q(BS¹)`, `q > 0`, for example
the power `u^{q/2}` of a generator, with `i + q = dim N`. If `b_j ⌣ e'_j = (β ⌣ w)|_{F_j}` for the
`F_j` in `N`, then `∑_{F_j ⊆ N} η_j ∫_{F_j} b_j = 0`. -/
theorem exists_sum_submanifold_eq_zero (d : ℕ) :
    ∃ N₀ : ℕ, ∀ (K : Type) [Field K] [CharZero K],
      (∀ n, d < n → ∀ a : CohomologyGroup K (TopCat.of Y) n, a = 0) → ∀ n, N₀ ≤ n →
      ∀ {r r' p : {j // P j} → ℕ} {k m : ℕ} (ε : CohomologyGroup K (TopCat.of Y) d →ₗ[K] K)
        (z : ScalarSphere n) (s : (σ.stage (ScalarSphere n)).ThomGroup K k)
        (t : ∀ j : {j // P j}, ((τ j).stage (ScalarSphere n)).ThomGroup K (r j))
        (e' : ∀ j : {j // P j}, CohomologyGroup K (TopCat.of (Stage (ScalarSphere n) (F j))) (r' j))
        (η : {j // P j} → K) (_ : ∀ j, η j * η j = 1) (hr : ∀ j, r' j + k = r j)
        (_ : ∀ j, Tube.euler (t j) = η j • cohomologyCup (hr j) (e' j)
          (pull (stageMap (ScalarSphere n) (ι j) (hι j)) k (Tube.euler s)))
        (_ : m + k = d) (hp : ∀ j, p j + r' j = m) (h : ∀ j, p j + r j = d)
        {i q : ℕ} (_ : q ≠ 0) (hiq : i + q = m)
        (β : CohomologyGroup K (TopCat.of (Stage (ScalarSphere n) N)) i)
        (w : CohomologyGroup K (TopCat.of (MilnorJoin.Base Circle)) q)
        (b : ∀ j : {j // P j}, CohomologyGroup K (TopCat.of (Stage (ScalarSphere n) (F j))) (p j)),
        (∀ j, cohomologyCup (hp j) (b j) (e' j) =
          pull (stageMap (ScalarSphere n) (ι j) (hι j)) m (cohomologyCup hiq β
            (pull (stageProj (ScalarSphere.toJoin n) (ScalarSphere.toJoin_smul n) N) q w))) →
        ∑ j : {j // P j}, η j * (τ j).integral ε z (t j) (h j) (b j) = 0 := by
  obtain ⟨N₀, hN₀⟩ := exists_sum_submanifold_eq τ hd hfix σ P ι hι hσ hP d
  refine ⟨N₀, fun K _ _ hY n hn r r' p k m ε z s t e' η hη hr he hm hp h i q hq hiq β w b hb ↦ ?_⟩
  rw [hN₀ K hY n hn ε z s t e' η hη hr he hm hp h _ b hb, EquivariantTube.integral,
    LinearMap.comp_apply, LinearMap.comp_apply, pull_cup, pull_fiberIncl_pull_stageProj _ _ z hq,
    map_zero, map_zero, map_zero]

end TopComb.StageLocalization
