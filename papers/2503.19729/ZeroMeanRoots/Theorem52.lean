module

public import ZeroMeanRoots.TorusGrid
public import TopComb.Volovikov.Representation
public import TopComb.Polytope.Connectivity
public import TopComb.Polytope.Simplex

@[expose] public section

/-!
# Theorem 5.2: equivariant maps from the torus

Let `p` be a prime, let `(ℤ/p)^n` act on the torus `(S¹)^n` by the translations `translate g` and
linearly on a real vector space `W` without nonzero fixed vectors, with `dim W ≤ p^n − 2`, and let
`γ : (S¹)^n → W` be continuous and equivariant. Then there is a closed ball of radius
`r = √((n − 1)/4 + ((p − 2)/(2p))²)` on which every `ℓ ∘ γ`, `ℓ` linear, has a zero
(`exists_closedBall_forall_eq_zero`). Theorem 5.2 is the case `W = ℝ^d`, `d = p^n − 3`
(`theorem_5_2`); `theorem_5_2_le` is the same statement for every `d ≤ p^n − 2`.

The proof is the one of the paper, with the composite map written out. Number the `p^n` points of
the grid `L` of Lemma 5.1 by `Fin (N + 1)`, `N + 1 = p^n`. The `(N − 1)`-skeleton of the simplex
`Δ_N` is the boundary of the simplex on `L`; it is `(N − 2)`-connected
(`Polytope.isNConnected_skeleton`) and `(ℤ/p)^n` acts on it by permuting coordinates. The map
`x ↦ Σ_{y ∈ L} x_y γ(y)` is continuous and equivariant, so it has a zero by Volovikov's theorem
(`TopComb.exists_eq_zero_of_representation`). The support of the zero misses a grid point, so it
lies in a closed ball of radius `r` (Lemma 5.1); every `ℓ ∘ γ` changes sign on that ball, and
closed balls of the torus are preconnected.
-/

noncomputable section

namespace ZeroMeanRoots

open Metric Module TopComb TopComb.Polytope

/-- The group `(ℤ/p)^n`, written multiplicatively, acting on the torus by `translate`. -/
abbrev GridGroup (n p : ℕ) := Multiplicative (Fin n → ZMod p)

/-- `(ℤ/p)^n` has exponent `p`. -/
theorem gridGroup_pow_eq_one {n p : ℕ} (g : GridGroup n p) : g ^ p = 1 := by
  apply Multiplicative.toAdd.injective
  funext i
  simp [toAdd_pow, nsmul_eq_mul]

/-- **Sign changes give zeros.** If `Σ_{i ∈ s} w_i γ(x_i) = 0` for weights `w ≥ 0` of sum `1`, and
the points `x_i` of positive weight lie in a preconnected set `A` on which `ℓ ∘ γ` is continuous,
then `ℓ ∘ γ` has a zero in `A`. -/
theorem exists_eq_zero_of_sum_smul_eq_zero {ι X W : Type*} [TopologicalSpace X] [AddCommGroup W]
    [Module ℝ W] (ℓ : W →ₗ[ℝ] ℝ) (γ : X → W) {s : Finset ι} {w : ι → ℝ} {x : ι → X}
    (hw0 : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i = 1) (h : ∑ i ∈ s, w i • γ (x i) = 0)
    {A : Set X} (hA : IsPreconnected A) (hxA : ∀ i ∈ s, w i ≠ 0 → x i ∈ A)
    (hγ : ContinuousOn (fun t => ℓ (γ t)) A) : ∃ t ∈ A, ℓ (γ t) = 0 := by
  have hsum : ∑ i ∈ s, w i * ℓ (γ (x i)) = 0 := by
    simpa [map_sum] using congrArg ℓ h
  obtain ⟨i₁, hi₁, hw₁⟩ : ∃ i ∈ s, w i ≠ 0 :=
    Finset.exists_ne_zero_of_sum_ne_zero (by rw [hw1]; exact one_ne_zero)
  -- some point of positive weight has `f ≥ 0`, for `f = ℓ ∘ γ` and for `f = -ℓ ∘ γ`
  have key : ∀ f : X → ℝ, ∑ i ∈ s, w i * f (x i) = 0 → ∃ i ∈ s, w i ≠ 0 ∧ 0 ≤ f (x i) := by
    intro f hf
    by_contra hne
    simp only [not_exists, not_and, not_le] at hne
    have hpos : 0 < ∑ i ∈ s, -(w i * f (x i)) := by
      refine Finset.sum_pos' (fun i hi => ?_) ⟨i₁, hi₁, ?_⟩
      · by_cases hwi : w i = 0
        · simp [hwi]
        · exact neg_nonneg.2 (mul_nonpos_of_nonneg_of_nonpos (hw0 i hi) (hne i hi hwi).le)
      · exact neg_pos.2 (mul_neg_of_pos_of_neg ((hw0 i₁ hi₁).lt_of_ne' hw₁) (hne i₁ hi₁ hw₁))
    rw [Finset.sum_neg_distrib, hf, neg_zero] at hpos
    exact lt_irrefl _ hpos
  obtain ⟨a, has, hwa, ha⟩ := key (fun t => ℓ (γ t)) hsum
  obtain ⟨b, hbs, hwb, hb⟩ := key (fun t => -ℓ (γ t)) (by simp [hsum])
  obtain ⟨t, ht, h0⟩ := hA.intermediate_value (hxA b hbs hwb) (hxA a has hwa) hγ
    ⟨by simpa using hb, ha⟩
  exact ⟨t, ht, h0⟩

/-- Precomposition with a permutation of coordinates preserves the skeleta of `Δ_N`. -/
theorem comp_perm_mem_skeleton_simplex {N m : ℕ} (τ : Equiv.Perm (Fin (N + 1)))
    {x : Fin (N + 1) → ℝ} (hx : x ∈ skeleton (Simplex N) m) : x ∘ τ ∈ skeleton (Simplex N) m := by
  have hxS := skeleton_subset _ _ hx
  have hτS : x ∘ τ ∈ Simplex N :=
    ⟨fun v => hxS.1 (τ v), by rw [← hxS.2]; exact Equiv.sum_comp τ x⟩
  rw [mem_skeleton_simplex_iff hτS]
  rw [mem_skeleton_simplex_iff hxS] at hx
  have : supp (x ∘ τ) = (supp x).map τ.symm.toEmbedding := by
    ext j
    simp [supp, Finset.mem_map_equiv]
  rw [this, Finset.card_map]
  exact hx

/-- **Theorem 5.2 for a representation on any finite-dimensional real vector space `W` with
`dim W ≤ p^n − 2`**: some closed ball of radius `r` in `(S¹)^n` on which every composition of the
equivariant map `γ` with a linear functional has a zero. -/
theorem exists_closedBall_forall_eq_zero {n p : ℕ} [Fact p.Prime] {W : Type*} [AddCommGroup W]
    [Module ℝ W] [TopologicalSpace W] [IsTopologicalAddGroup W] [ContinuousSMul ℝ W] [T2Space W]
    [FiniteDimensional ℝ W] (hW : finrank ℝ W ≤ p ^ n - 2) (ρ : Representation ℝ (GridGroup n p) W)
    (hfix : ∀ v, (∀ g, ρ g v = v) → v = 0) {γ : Torus n → W} (hγc : Continuous γ)
    (hγ : ∀ (g : Fin n → ZMod p) (t : Torus n), γ (translate g t) = ρ (.ofAdd g) (γ t)) :
    ∃ c : Torus n, ∀ ℓ : W →ₗ[ℝ] ℝ, ∃ t ∈ closedBall c (radius n p), ℓ (γ t) = 0 := by
  classical
  -- the trivial case `W = 0`
  rcases Nat.eq_zero_or_pos (finrank ℝ W) with hW0 | hW0
  · have : Subsingleton W := Module.finrank_zero_iff.1 hW0
    refine ⟨0, fun ℓ => ⟨0, mem_closedBall_self (Real.sqrt_nonneg _), ?_⟩⟩
    rw [Subsingleton.elim (γ 0) 0, map_zero]
  -- the grid, numbered by `Fin (N + 1)`
  set N := p ^ n - 1 with hNdef
  have hpn : 1 ≤ p ^ n := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
  have hN2 : 2 ≤ N := by omega
  let e : Fin (N + 1) ≃ (Fin n → ZMod p) :=
    Fintype.equivOfCardEq (by simp [ZMod.card]; omega)
  -- the boundary of the simplex on the grid, with the permutation action of `(ℤ/p)^n`
  let Y := skeleton (Simplex N) (N - 1)
  let τ : (Fin n → ZMod p) → Equiv.Perm (Fin (N + 1)) := fun g =>
    (e.trans (Equiv.subRight g)).trans e.symm
  have hτ : ∀ g j, τ g j = e.symm (e j - g) := fun _ _ => rfl
  let act : MulAction (GridGroup n p) Y :=
    { smul := fun g y => ⟨y.1 ∘ τ g.toAdd, comp_perm_mem_skeleton_simplex _ y.2⟩
      one_smul := fun y => Subtype.ext <| funext fun j => by
        change y.1 (τ (Multiplicative.toAdd 1) j) = y.1 j
        simp [hτ]
      mul_smul := fun g h y => Subtype.ext <| funext fun j => by
        change y.1 (τ (Multiplicative.toAdd (g * h)) j) =
          y.1 (τ h.toAdd (τ g.toAdd j))
        simp only [hτ, toAdd_mul, Equiv.apply_symm_apply, sub_sub] }
  have hsmul : ∀ (g : GridGroup n p) (y : Y), (g • y : Y).1 = y.1 ∘ τ g.toAdd := fun _ _ => rfl
  have : ContinuousConstSMul (GridGroup n p) Y := ⟨fun g => by
    have hc : Continuous fun y : Y => y.1 ∘ τ g.toAdd :=
      continuous_pi fun j => (continuous_apply _).comp continuous_subtype_val
    exact hc.subtype_mk fun y => comp_perm_mem_skeleton_simplex _ y.2⟩
  -- the test map `x ↦ Σ_y x_y γ(y)`
  let Φ : Y → W := fun y => ∑ j, y.1 j • γ (gridPt n p (e j))
  have hΦc : Continuous Φ := continuous_finsetSum _ fun j _ =>
    ((continuous_apply j).comp continuous_subtype_val).smul continuous_const
  have hΦe : ∀ (g : GridGroup n p) (y : Y), Φ (g • y) = ρ g (Φ y) := by
    intro g y
    simp only [Φ, hsmul, map_sum, map_smul]
    let σ : Equiv.Perm (Fin (N + 1)) := (e.trans (Equiv.addRight g.toAdd)).trans e.symm
    rw [← Equiv.sum_comp σ]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hσ : e (σ i) = e i + g.toAdd := by simp [σ]
    have h1 : τ g.toAdd (σ i) = i := by simp [hτ, hσ]
    rw [Function.comp_apply, h1, hσ, map_add]
    congr 1
    simpa [translate] using hγ g.toAdd (gridPt n p (e i))
  -- Volovikov's theorem
  have hcomm : ∀ g h : GridGroup n p, g * h = h * g := mul_comm
  have hexp : ∀ g : GridGroup n p, g ^ p = 1 := gridGroup_pow_eq_one
  have hY : TopologicalSpace.IsNConnected (N - 2) Y := by
    have := isNConnected_skeleton (isPolytope_simplex N) ⟨_, single_mem_simplex 0⟩ (N - 2)
    rwa [show N - 2 + 1 = N - 1 by omega] at this
  obtain ⟨y, hy⟩ := exists_eq_zero_of_representation hcomm hexp ρ hfix
    (hY.mono (by omega)) hΦc hΦe
  -- the support of the zero misses a grid point
  have hyS := skeleton_subset _ _ y.2
  have hcard := (mem_skeleton_simplex_iff hyS).1 y.2
  obtain ⟨j₀, hj₀⟩ : ∃ j₀, y.1 j₀ = 0 := by
    by_contra hall
    simp only [not_exists] at hall
    have : supp y.1 = Finset.univ := Finset.eq_univ_of_forall fun j => by simp [supp, hall j]
    rw [this, Finset.card_univ, Fintype.card_fin] at hcard
    omega
  refine ⟨gridPt n p (e j₀) + toTorus fun _ => 1 / 2, fun ℓ => ?_⟩
  refine exists_eq_zero_of_sum_smul_eq_zero ℓ γ (s := Finset.univ) (fun j _ => hyS.1 j) hyS.2 hy
    (isPreconnected_closedBall_torus _ _) (fun j _ hj => ?_)
    ((LinearMap.continuous_of_finiteDimensional ℓ).comp hγc).continuousOn
  refine gridPt_mem_closedBall fun h => hj ?_
  rw [e.injective h, hj₀]

/-- **Theorem 5.2** of arXiv:2503.19729 for every `d ≤ p^n − 2`. -/
theorem theorem_5_2_le {n p d : ℕ} [Fact p.Prime] (hd : d ≤ p ^ n - 2)
    (ρ : Representation ℝ (GridGroup n p) (V d)) (hfix : ∀ v, (∀ g, ρ g v = v) → v = 0)
    (γ : C(Torus n, V d))
    (hγ : ∀ (g : Fin n → ZMod p) (t : Torus n), γ (translate g t) = ρ (.ofAdd g) (γ t)) :
    ∃ c : Torus n, ∀ a : V d, ∃ t ∈ closedBall c (radius n p), inner ℝ a (γ t) = 0 := by
  obtain ⟨c, hc⟩ := exists_closedBall_forall_eq_zero (by simpa using hd) ρ hfix γ.continuous hγ
  exact ⟨c, fun a => by simpa using hc (innerₛₗ ℝ a)⟩

/-- **Theorem 5.2** of arXiv:2503.19729. Let `p ≥ 3` be a prime,
`r = √((n − 1)/4 + ((p − 2)/(2p))²)` and `d = p^n − 3`. Let `γ : (S¹)^n → ℝ^d` be
`(ℤ/p)^n`-equivariant, where `(ℤ/p)^n` acts on the torus by the translations by `(k₁/p, …, kₙ/p)`
and linearly on `ℝ^d` without nonzero fixed vectors. Then there is a closed ball `B` of radius `r`
in `(S¹)^n` such that every `f_a = ⟨a, γ(·)⟩` has a zero on `B`. -/
theorem theorem_5_2 {n p : ℕ} [Fact p.Prime] (_hp : 3 ≤ p)
    (ρ : Representation ℝ (GridGroup n p) (V (p ^ n - 3)))
    (hfix : ∀ v, (∀ g, ρ g v = v) → v = 0) (γ : C(Torus n, V (p ^ n - 3)))
    (hγ : ∀ (g : Fin n → ZMod p) (t : Torus n), γ (translate g t) = ρ (.ofAdd g) (γ t)) :
    ∃ c : Torus n, ∀ a : V (p ^ n - 3), ∃ t ∈ closedBall c (radius n p), inner ℝ a (γ t) = 0 :=
  theorem_5_2_le (by omega) ρ hfix γ hγ

end ZeroMeanRoots
