module

public import TopComb.Index.Relations
public import TopComb.Index.Crosspolytope
public import TopComb.Index.Products.Hopf
public import TopComb.Index.Use
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Analysis.Convex.GaugeRescale
public import TauCeti.Topology.Grassmannian.StiefelFibration.ForgetLast

@[expose] public section

/-!
# Index and coindex of standard ℤ/2-spaces

Spaces of topological combinatorics whose ℤ/2-index, coindex and Stiefel–Whitney height agree,
each with an odd map to a sphere and an odd map from a sphere of the same dimension:

* `Z2.ind_eq_of_indexLE_of_coindexGE`, `Z2.coind_eq_of_indexLE_of_coindexGE`,
  `Z2.ht_eq_of_indexLE_of_coindexGE`: an odd map to `S^d` and one from `S^d` give
  `ind X = coind X = ht X = d`.
* `momentMap m k x = (∑ᵢ xᵢ iʲ)_{j ≤ k}`: a linear map `ℝ^m → ℝ^{k+1}` that does not vanish on
  nonzero vectors with at most `k + 1` nonzero coordinates (`momentMap_ne_zero`, by Lagrange
  interpolation).
* `crossSkeleton N k`: the `k`-skeleton of the boundary of the cross-polytope
  `◇^{N+1} = conv {±e₀, …, ±e_N}`, the points with `∑ |xᵢ| = 1` and at most `k + 1` nonzero
  coordinates, with `x ↦ -x`. For `k ≤ N`, `ind = coind = ht = k`: the moment map is an odd map to
  `ℝ^{k+1} ∖ 0`, and the boundary of the cross-polytope in the first `k + 1` coordinates is a
  `k`-sphere inside it.
* `SimplexDeletedJoin N`: the deleted join `(Δ_N)^{*2}_Δ = J 2 N` with the exchange of the two
  factors; `ind = coind = ht = N` (it is the boundary of the cross-polytope `◇^{N+1}`).
* `skeletonDeletedJoin_indexLE`: the deleted join of the `n`-skeleton of `Δ_{2n+2}` has index at
  most `2n + 1`, by the moment map of `z₀ - z₁`.
-/

noncomputable section
open Set Finset Polynomial Topology

namespace TopComb.Z2

open Examples

/-! ### Equal index and coindex -/

section Equal

variable {X : Type*} [TopologicalSpace X] [MulAction ℤˣ X] [ContinuousConstSMul ℤˣ X]

/-- An odd map to `S^d` and one from `S^d` give `ind X = d`. -/
theorem ind_eq_of_indexLE_of_coindexGE {d : ℕ} (h₁ : IndexLE X d) (h₂ : CoindexGE X d) :
    ind X = d :=
  le_antisymm (ind_le_iff.mpr h₁) ((le_coind_iff.mpr h₂).trans coind_le_ind)

/-- An odd map to `S^d` and one from `S^d` give `coind X = d`. -/
theorem coind_eq_of_indexLE_of_coindexGE {d : ℕ} (h₁ : IndexLE X d) (h₂ : CoindexGE X d) :
    coind X = d :=
  le_antisymm (coind_le_ind.trans (ind_le_iff.mpr h₁)) (le_coind_iff.mpr h₂)

/-- An odd map to `S^d` and one from `S^d` give `ht X = d`, for a free action on a Hausdorff
space. -/
theorem ht_eq_of_indexLE_of_coindexGE {X : Type} [TopologicalSpace X] [MulAction ℤˣ X]
    [ContinuousConstSMul ℤˣ X] [T2Space X] [IsCancelSMul ℤˣ X] {d : ℕ} (h₁ : IndexLE X d)
    (h₂ : CoindexGE X d) : ht X = d :=
  le_antisymm (ht_le_ind.trans (ind_le_iff.mpr h₁)) ((le_coind_iff.mpr h₂).trans coind_le_ht)

end Equal

/-! ### The moment map -/

/-- The moment map `x ↦ (∑ᵢ xᵢ iʲ)_{j ≤ k}` of `ℝ^m` to `ℝ^{k+1}`. -/
def momentMap (m k : ℕ) (x : Fin m → ℝ) : Fin (k + 1) → ℝ :=
  fun j => ∑ i, x i * ((i : ℕ) : ℝ) ^ (j : ℕ)

theorem continuous_momentMap (m k : ℕ) : Continuous (momentMap m k) := by
  unfold momentMap
  fun_prop

theorem momentMap_neg {m k : ℕ} (x : Fin m → ℝ) : momentMap m k (-x) = -momentMap m k x := by
  ext j
  simp [momentMap, Finset.sum_neg_distrib]

/-- **The moment map does not vanish on sparse vectors**: if `x ≠ 0` has at most `k + 1` nonzero
coordinates, then `momentMap m k x ≠ 0`. For `i₀` in the support of `x`, the polynomial
`p = ∏_{i ∈ supp x, i ≠ i₀} (X - i)` has degree at most `k`, so `∑ᵢ xᵢ p(i) = 0`; but this sum is
`x_{i₀} p(i₀)`. -/
theorem momentMap_ne_zero {m k : ℕ} {x : Fin m → ℝ} (hx : x ≠ 0) (hs : (supp x).card ≤ k + 1) :
    momentMap m k x ≠ 0 := by
  classical
  intro h0
  obtain ⟨i₀, hi₀⟩ : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  have hmem : i₀ ∈ supp x := by simp [supp, hi₀]
  set S := (supp x).erase i₀
  set p : ℝ[X] := ∏ i ∈ S, (Polynomial.X - C ((i : ℕ) : ℝ))
  have hdeg : p.natDegree < k + 1 := by
    have h1 : p.natDegree ≤ S.card := by
      refine (natDegree_prod_le _ _).trans ?_
      rw [Finset.sum_congr rfl fun i _ => natDegree_X_sub_C _]
      simp
    have h2 : S.card + 1 = (supp x).card := Finset.card_erase_add_one hmem
    omega
  have hsum : ∑ i, x i * p.eval ((i : ℕ) : ℝ) = 0 := by
    simp_rw [eval_eq_sum_range' hdeg, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hj' := congrFun h0 ⟨j, Finset.mem_range.mp hj⟩
    simp only [momentMap, Pi.zero_apply] at hj'
    calc ∑ i, x i * (p.coeff j * ((i : ℕ) : ℝ) ^ j)
        = p.coeff j * ∑ i, x i * ((i : ℕ) : ℝ) ^ j := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ = 0 := by rw [hj', mul_zero]
  have hother (i : Fin m) (hi : i ≠ i₀) : x i * p.eval ((i : ℕ) : ℝ) = 0 := by
    by_cases hxi : x i = 0
    · simp [hxi]
    · have hS : i ∈ S := Finset.mem_erase.mpr ⟨hi, by simp [supp, hxi]⟩
      rw [eval_prod, Finset.prod_eq_zero hS (by simp), mul_zero]
  rw [Finset.sum_eq_single i₀ (fun i _ hi => hother i hi) (by simp)] at hsum
  have hp : p.eval ((i₀ : ℕ) : ℝ) ≠ 0 := by
    rw [eval_prod, Finset.prod_ne_zero_iff]
    intro i hi
    simp only [eval_sub, eval_X, eval_C, sub_ne_zero]
    intro heq
    exact (Finset.mem_erase.mp hi).1 (Fin.ext (by exact_mod_cast heq.symm))
  exact hi₀ ((mul_eq_zero.mp hsum).resolve_right hp)

/-! ### Skeleta of the cross-polytope -/

theorem supp_neg {ι : Type*} [Fintype ι] (x : ι → ℝ) : supp (-x) = supp x := by
  ext i
  simp [supp]

theorem units_smul_eq {ι : Type*} (u : ℤˣ) (x : ι → ℝ) : u • x = x ∨ u • x = -x := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

/-- The `k`-skeleton of the boundary of the cross-polytope `◇^{N+1} = conv {±e₀, …, ±e_N}`: the
points of `ℝ^{N+1}` with `∑ |xᵢ| = 1` and at most `k + 1` nonzero coordinates, with the action of
`-1` by `x ↦ -x`. -/
def crossSkeleton (N k : ℕ) : SubMulAction ℤˣ (Fin (N + 1) → ℝ) where
  carrier := {x | ∑ i, |x i| = 1 ∧ (supp x).card ≤ k + 1}
  smul_mem' u x hx := by
    rcases units_smul_eq u x with h | h <;> rw [h]
    · exact hx
    · refine ⟨by simpa using hx.1, by rw [supp_neg]; exact hx.2⟩

theorem mem_crossSkeleton {N k : ℕ} {x : Fin (N + 1) → ℝ} :
    x ∈ crossSkeleton N k ↔ ∑ i, |x i| = 1 ∧ (supp x).card ≤ k + 1 :=
  Iff.rfl

theorem crossSkeleton_ne_zero {N k : ℕ} (x : crossSkeleton N k) : x.val ≠ 0 := fun h => by
  have := x.property.1
  rw [h] at this
  simp at this

theorem neg_one_smul_crossSkeleton {N k : ℕ} (x : crossSkeleton N k) :
    ((-1 : ℤˣ) • x).val = -x.val := by
  simp

instance (N k : ℕ) : IsCancelSMul ℤˣ (crossSkeleton N k) :=
  isCancelSMul_of_ne fun x h => crossSkeleton_ne_zero x (by
    have h' := congrArg Subtype.val h
    rw [neg_one_smul_crossSkeleton] at h'
    have : (2 : ℝ) • x.val = 0 := by rw [two_smul]; nth_rw 1 [← h']; simp
    exact (smul_eq_zero.mp this).resolve_left two_ne_zero)

/-- **The `k`-skeleton of the cross-polytope has index at most `k`**: the moment map is an odd map
to `ℝ^{k+1} ∖ 0`. -/
theorem indexLE_crossSkeleton (N k : ℕ) : IndexLE (crossSkeleton N k) k :=
  indexLE_of_forall_ne_zero (f := fun x => momentMap (N + 1) k x.val)
    ((continuous_momentMap _ _).comp continuous_subtype_val)
    (fun x => by simp only [neg_one_smul_crossSkeleton, momentMap_neg])
    (fun x => momentMap_ne_zero (crossSkeleton_ne_zero x) x.property.2)

/-- The extension of a vector of `ℝ^{k+1}` by zeros to `ℝ^{N+1}`. -/
def extendZero {k N : ℕ} (y : Fin (k + 1) → ℝ) : Fin (N + 1) → ℝ :=
  fun i => if h : i.val < k + 1 then y ⟨i.val, h⟩ else 0

theorem continuous_extendZero (k N : ℕ) :
    Continuous (extendZero (k := k) (N := N)) := by
  refine continuous_pi fun i => ?_
  unfold extendZero
  split_ifs
  exacts [continuous_apply _, continuous_const]

theorem extendZero_neg {k N : ℕ} (y : Fin (k + 1) → ℝ) :
    extendZero (N := N) (-y) = -extendZero y := by
  ext i
  simp only [extendZero, Pi.neg_apply]
  split_ifs <;> simp

theorem extendZero_ne_zero {k N : ℕ} (hk : k ≤ N) {y : Fin (k + 1) → ℝ} (hy : y ≠ 0) :
    extendZero (N := N) y ≠ 0 := by
  obtain ⟨j, hj⟩ : ∃ j, y j ≠ 0 := by
    by_contra! h
    exact hy (funext h)
  intro h
  have := congrFun h ⟨j.val, by omega⟩
  simp only [extendZero, j.isLt, dite_true, Pi.zero_apply] at this
  exact hj this

theorem supp_extendZero_card {k N : ℕ} (y : Fin (k + 1) → ℝ) :
    (supp (extendZero (N := N) y)).card ≤ k + 1 := by
  classical
  have hsub : supp (extendZero (N := N) y) ⊆
      Finset.univ.filter fun i : Fin (N + 1) => i.val < k + 1 := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_contra h
    exact mem_supp.1 hi (by simp [extendZero, h])
  refine (Finset.card_le_card hsub).trans ?_
  calc (Finset.univ.filter fun i : Fin (N + 1) => i.val < k + 1).card
      ≤ (Finset.range (k + 1)).card :=
        Finset.card_le_card_of_injOn (fun i => i.val) (fun i hi => by simpa using hi)
          (fun _ _ _ _ h => Fin.ext h)
    _ = k + 1 := Finset.card_range _

/-- **The `k`-skeleton of the cross-polytope has coindex at least `k`**, for `k ≤ N`: it contains
the boundary of the cross-polytope in the first `k + 1` coordinates, a `k`-sphere. -/
theorem coindexGE_crossSkeleton {N k : ℕ} (hk : k ≤ N) : CoindexGE (crossSkeleton N k) k := by
  let g : Sphere k → Fin (N + 1) → ℝ := fun y => extendZero fun i => y.val i
  have hg : Continuous g := (continuous_extendZero k N).comp (by fun_prop)
  have hg0 (y : Sphere k) : g y ≠ 0 := extendZero_ne_zero hk (sphere_coords_ne_zero y)
  have hgc : Continuous fun y => crossNormalize (g y) :=
    continuousOn_crossNormalize.comp_continuous hg hg0
  have hmem (y : Sphere k) : crossNormalize (g y) ∈ crossSkeleton N k := by
    refine ⟨sum_abs_crossNormalize (hg0 y), ?_⟩
    have : supp (crossNormalize (g y)) = supp (g y) := by
      ext i
      have hp := sum_abs_pos (hg0 y)
      simp [supp, crossNormalize, hp.ne']
    rw [this]
    exact supp_extendZero_card _
  refine ⟨⟨fun y => ⟨crossNormalize (g y), hmem y⟩, hgc.subtype_mk _⟩, fun y => ?_⟩
  apply Subtype.ext
  change crossNormalize (g (-y)) = ((-1 : ℤˣ) • (⟨crossNormalize (g y), hmem y⟩ :
    crossSkeleton N k)).val
  rw [neg_one_smul_crossSkeleton, ← crossNormalize_neg]
  congr 1
  simp only [g]
  rw [← extendZero_neg]
  rfl

/-- **The `k`-skeleton of the cross-polytope `◇^{N+1}` has index `k`**, for `k ≤ N`. -/
theorem ind_crossSkeleton {N k : ℕ} (hk : k ≤ N) : ind (crossSkeleton N k) = k :=
  ind_eq_of_indexLE_of_coindexGE (indexLE_crossSkeleton N k) (coindexGE_crossSkeleton hk)

/-- **The `k`-skeleton of the cross-polytope `◇^{N+1}` has coindex `k`**, for `k ≤ N`. -/
theorem coind_crossSkeleton {N k : ℕ} (hk : k ≤ N) : coind (crossSkeleton N k) = k :=
  coind_eq_of_indexLE_of_coindexGE (indexLE_crossSkeleton N k) (coindexGE_crossSkeleton hk)

/-- **The `k`-skeleton of the cross-polytope `◇^{N+1}` has height `k`**, for `k ≤ N`. -/
theorem ht_crossSkeleton {N k : ℕ} (hk : k ≤ N) : ht (crossSkeleton N k) = k :=
  ht_eq_of_indexLE_of_coindexGE (indexLE_crossSkeleton N k) (coindexGE_crossSkeleton hk)

/-! ### The deleted join of a simplex -/

theorem tupAct_mem_J {r N : ℕ} (π : Equiv.Perm (Fin r)) {z : Fin r → Fin (N + 1) → ℝ}
    (hz : z ∈ J r N) : tupAct π z ∈ J r N := by
  obtain ⟨h0, h1, h2⟩ := hz
  refine ⟨fun i v => h0 _ v, ?_, fun i j hij => h2 _ _ fun h => hij (π.symm.injective h)⟩
  rw [← h1]
  exact Fintype.sum_equiv π.symm _ _ fun _ => rfl

/-- The exchange of the two factors of the deleted join `(Δ_N)^{*2}_Δ`. -/
def joinSwap (N : ℕ) (z : J 2 N) : J 2 N :=
  ⟨tupAct (Equiv.swap 0 1) z.val, tupAct_mem_J _ z.property⟩

theorem joinSwap_involutive (N : ℕ) : Function.Involutive (joinSwap N) := fun z =>
  Subtype.ext (by ext i v; fin_cases i <;> simp [joinSwap])

theorem continuous_joinSwap (N : ℕ) : Continuous (joinSwap N) := by
  have h : Continuous fun z : J 2 N => tupAct (Equiv.swap (0 : Fin 2) 1) z.val :=
    continuous_pi fun i => (continuous_apply _).comp continuous_subtype_val
  exact h.subtype_mk _

/-- The deleted join `(Δ_N)^{*2}_Δ = TopComb.J 2 N` as a ℤ/2-space: `-1` exchanges the two
factors. -/
def SimplexDeletedJoin (N : ℕ) : Type := J 2 N

instance (N : ℕ) : TopologicalSpace (SimplexDeletedJoin N) :=
  inferInstanceAs (TopologicalSpace (J 2 N))

instance (N : ℕ) : T2Space (SimplexDeletedJoin N) := inferInstanceAs (T2Space (J 2 N))

instance (N : ℕ) : MulAction ℤˣ (SimplexDeletedJoin N) :=
  ofInvolution (joinSwap N) (joinSwap_involutive N)

theorem neg_one_smul_simplexDeletedJoin {N : ℕ} (z : SimplexDeletedJoin N) :
    (-1 : ℤˣ) • z = joinSwap N z :=
  ofInvolution_neg_one_smul (joinSwap_involutive N) z

/-- A point of `J 2 N` as a point of the ℤ/2-space. -/
def SimplexDeletedJoin.mk {N : ℕ} (z : J 2 N) : SimplexDeletedJoin N := z

theorem SimplexDeletedJoin.continuous_mk (N : ℕ) :
    Continuous (SimplexDeletedJoin.mk (N := N)) :=
  continuous_id

/-- The coordinates `(z₀, z₁)` of a point of the deleted join. -/
def SimplexDeletedJoin.pt {N : ℕ} (z : SimplexDeletedJoin N) : Fin 2 → Fin (N + 1) → ℝ :=
  Subtype.val (p := (· ∈ J 2 N)) z

theorem SimplexDeletedJoin.pt_mem {N : ℕ} (z : SimplexDeletedJoin N) : z.pt ∈ J 2 N :=
  Subtype.property (p := (· ∈ J 2 N)) z

theorem SimplexDeletedJoin.continuous_pt (N : ℕ) :
    Continuous (SimplexDeletedJoin.pt (N := N)) :=
  continuous_subtype_val

theorem SimplexDeletedJoin.pt_neg_one_smul {N : ℕ} (z : SimplexDeletedJoin N) (i : Fin 2) :
    ((-1 : ℤˣ) • z).pt i = z.pt (Equiv.swap 0 1 i) := by
  rw [neg_one_smul_simplexDeletedJoin]
  rfl

instance (N : ℕ) : ContinuousConstSMul ℤˣ (SimplexDeletedJoin N) :=
  continuousConstSMul_ofInvolution (joinSwap_involutive N) (continuous_joinSwap N)

theorem sum_sub_abs_of_mem_J {N : ℕ} {z : Fin 2 → Fin (N + 1) → ℝ} (hz : z ∈ J 2 N) :
    ∑ v, |z 0 v - z 1 v| = 1 := by
  obtain ⟨h0, h1, h2⟩ := hz
  have hd := h2 0 1 (by decide)
  rw [Fin.sum_univ_two, ← Finset.sum_add_distrib] at h1
  rw [← h1]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases ha : z 0 v = 0
  · rw [ha, zero_sub, abs_neg, abs_of_nonneg (h0 1 v), zero_add]
  · have hb : z 1 v = 0 := by
      by_contra hb
      exact Finset.disjoint_left.mp hd (mem_supp.2 ha) (mem_supp.2 hb)
    rw [hb, sub_zero, abs_of_nonneg (h0 0 v), add_zero]

instance (N : ℕ) : IsCancelSMul ℤˣ (SimplexDeletedJoin N) :=
  isCancelSMul_of_ne fun z h => by
    have hs := sum_sub_abs_of_mem_J z.pt_mem
    have h01 : z.pt 0 = z.pt 1 := by
      have := z.pt_neg_one_smul 0
      rw [h] at this
      simpa using this
    simp [h01] at hs

/-- **The deleted join `(Δ_N)^{*2}_Δ` has index at most `N`**: `z ↦ z₀ - z₁` is an odd map to
`ℝ^{N+1} ∖ 0`. -/
theorem indexLE_simplexDeletedJoin (N : ℕ) : IndexLE (SimplexDeletedJoin N) N := by
  refine indexLE_of_forall_ne_zero (f := fun z : SimplexDeletedJoin N => z.pt 0 - z.pt 1)
    (((continuous_apply 0).comp (SimplexDeletedJoin.continuous_pt N)).sub
      ((continuous_apply 1).comp (SimplexDeletedJoin.continuous_pt N))) (fun z => ?_)
    (fun z h => ?_)
  · rw [z.pt_neg_one_smul, z.pt_neg_one_smul, Equiv.swap_apply_left, Equiv.swap_apply_right,
      neg_sub]
  · have hs := sum_sub_abs_of_mem_J z.pt_mem
    have hv (v : Fin (N + 1)) : z.pt 0 v - z.pt 1 v = 0 := congrFun h v
    simp [hv] at hs

/-- **The deleted join `(Δ_N)^{*2}_Δ` has coindex at least `N`**: the positive and negative parts
of `x / ∑ |xᵢ|` give an odd map from `S^N` (`TopComb.sphereToDeletedJoin`). -/
theorem coindexGE_simplexDeletedJoin (N : ℕ) : CoindexGE (SimplexDeletedJoin N) N :=
  ⟨⟨fun x => SimplexDeletedJoin.mk (sphereToDeletedJoin N x),
    (SimplexDeletedJoin.continuous_mk N).comp (sphereToDeletedJoin N).continuous⟩, fun x => by
    change SimplexDeletedJoin.mk (sphereToDeletedJoin N (-x)) =
      (-1 : ℤˣ) • SimplexDeletedJoin.mk (sphereToDeletedJoin N x)
    rw [neg_one_smul_simplexDeletedJoin]
    exact Subtype.ext (sphereToDeletedJoin_neg N x)⟩

theorem ind_simplexDeletedJoin (N : ℕ) : ind (SimplexDeletedJoin N) = N :=
  ind_eq_of_indexLE_of_coindexGE (indexLE_simplexDeletedJoin N) (coindexGE_simplexDeletedJoin N)

theorem coind_simplexDeletedJoin (N : ℕ) : coind (SimplexDeletedJoin N) = N :=
  coind_eq_of_indexLE_of_coindexGE (indexLE_simplexDeletedJoin N)
    (coindexGE_simplexDeletedJoin N)

theorem ht_simplexDeletedJoin (N : ℕ) : ht (SimplexDeletedJoin N) = N :=
  ht_eq_of_indexLE_of_coindexGE (indexLE_simplexDeletedJoin N) (coindexGE_simplexDeletedJoin N)

/-! ### The deleted join of a skeleton -/

/-- The deleted join `(Δ_N^{(n)})^{*2}_Δ` of the `n`-skeleton of `Δ_N`: the points of
`(Δ_N)^{*2}_Δ` whose two factors have at most `n + 1` nonzero coordinates each. It is invariant
under the exchange of the factors. -/
def skeletonDeletedJoin (N n : ℕ) : SubMulAction ℤˣ (SimplexDeletedJoin N) where
  carrier := {z | (supp (z.pt 0)).card ≤ n + 1 ∧ (supp (z.pt 1)).card ≤ n + 1}
  smul_mem' u z hz := by
    rcases Int.units_eq_one_or u with rfl | rfl
    · simpa using hz
    · change (supp (((-1 : ℤˣ) • z).pt 0)).card ≤ n + 1 ∧
        (supp (((-1 : ℤˣ) • z).pt 1)).card ≤ n + 1
      rw [z.pt_neg_one_smul, z.pt_neg_one_smul]
      exact ⟨by simpa using hz.2, by simpa using hz.1⟩

/-- **The deleted join of the `n`-skeleton of `Δ_{2n+2}` has index at most `2n + 1`**: `z₀ - z₁`
has at most `2n + 2` nonzero coordinates, so its moment map is an odd map to `ℝ^{2n+2} ∖ 0`. With
the Bier sphere `(Δ_{2n+2}^{(n)})^{*2}_Δ ≅ S^{2n+1}` the index is `2n + 1`. -/
theorem indexLE_skeletonDeletedJoin (n : ℕ) :
    IndexLE (skeletonDeletedJoin (2 * n + 2) n) (2 * n + 1) := by
  let w (z : skeletonDeletedJoin (2 * n + 2) n) : SimplexDeletedJoin (2 * n + 2) := z
  refine indexLE_of_forall_ne_zero (f := fun z =>
    momentMap _ (2 * n + 1) ((w z).pt 0 - (w z).pt 1)) ?_ (fun z => ?_) (fun z => ?_)
  · exact (continuous_momentMap _ _).comp
      ((((continuous_apply 0).comp (SimplexDeletedJoin.continuous_pt _)).sub
        ((continuous_apply 1).comp (SimplexDeletedJoin.continuous_pt _))).comp
        continuous_subtype_val)
  · rw [← momentMap_neg]
    congr 1
    change (((-1 : ℤˣ) • w z).pt 0 - ((-1 : ℤˣ) • w z).pt 1) = _
    rw [(w z).pt_neg_one_smul, (w z).pt_neg_one_smul, Equiv.swap_apply_left,
      Equiv.swap_apply_right, neg_sub]
  · have hne : (w z).pt 0 - (w z).pt 1 ≠ 0 := fun h => by
      have hs := sum_sub_abs_of_mem_J (w z).pt_mem
      have hv (v : Fin (2 * n + 2 + 1)) : (w z).pt 0 v - (w z).pt 1 v = 0 := congrFun h v
      simp [hv] at hs
    refine momentMap_ne_zero hne ?_
    have hsub : supp ((w z).pt 0 - (w z).pt 1) ⊆ supp ((w z).pt 0) ∪ supp ((w z).pt 1) := by
      intro v hv
      rw [Finset.mem_union, mem_supp, mem_supp]
      by_contra! h
      exact mem_supp.1 hv (by simp [h.1, h.2])
    have := Finset.card_union_le (supp ((w z).pt 0)) (supp ((w z).pt 1))
    have h0 : (supp ((w z).pt 0)).card ≤ n + 1 := z.property.1
    have h1 : (supp ((w z).pt 1)).card ≤ n + 1 := z.property.2
    have := Finset.card_le_card hsub
    omega

/-! ### Products with the diagonal action -/

instance {X Y : Type*} [MulAction ℤˣ X] [MulAction ℤˣ Y] [IsCancelSMul ℤˣ X] :
    IsCancelSMul ℤˣ (X × Y) :=
  isCancelSMul_of_ne fun p h => neg_one_smul_ne p.1 (congrArg Prod.fst h)

/-- **Products of two antipodal spheres with the diagonal action**: `S^m × S^n` has an odd map to
`S^{min(m,n)}` and one from it. -/
theorem indexLE_sphere_prod (m n : ℕ) : IndexLE (Sphere m × Sphere n) (min m n) := by
  rcases le_total m n with h | h
  · rw [min_eq_left h]
    exact (indexLE_sphere m).prod_left
  · rw [min_eq_right h]
    exact (indexLE_sphere n).prod_right

theorem coindexGE_sphere_prod (m n : ℕ) : CoindexGE (Sphere m × Sphere n) (min m n) :=
  (coindexGE_sphere m).prod_min (coindexGE_sphere n)

/-! ### The configuration space of two points -/

/-- The ordered configuration space `Conf₂(ℝ^d)` of two distinct points of `ℝ^d`, with the
exchange of the two points. -/
def ConfTwo (d : ℕ) : Type := Conf₂ (EuclideanSpace ℝ (Fin d))

instance (d : ℕ) : TopologicalSpace (ConfTwo d) :=
  inferInstanceAs (TopologicalSpace (Conf₂ (EuclideanSpace ℝ (Fin d))))

instance (d : ℕ) : T2Space (ConfTwo d) :=
  inferInstanceAs (T2Space (Conf₂ (EuclideanSpace ℝ (Fin d))))

theorem conf₂_swap_involutive (X : Type*) : Function.Involutive (Conf₂.swap (X := X)) :=
  fun _ => rfl

theorem continuous_conf₂_swap (X : Type*) [TopologicalSpace X] :
    Continuous (Conf₂.swap (X := X)) := by
  have h : Continuous fun p : Conf₂ X => p.val.swap := continuous_swap.comp continuous_subtype_val
  exact h.subtype_mk _

/-- The exchange of the two points. -/
def ConfTwo.swap {d : ℕ} : ConfTwo d → ConfTwo d := Conf₂.swap

instance (d : ℕ) : MulAction ℤˣ (ConfTwo d) :=
  ofInvolution ConfTwo.swap (conf₂_swap_involutive _)

instance (d : ℕ) : ContinuousConstSMul ℤˣ (ConfTwo d) :=
  continuousConstSMul_ofInvolution (conf₂_swap_involutive _) (continuous_conf₂_swap _)

theorem ConfTwo.neg_one_smul {d : ℕ} (p : ConfTwo d) : (-1 : ℤˣ) • p = ConfTwo.swap p :=
  ofInvolution_neg_one_smul (conf₂_swap_involutive _) p

/-- The two points `(x, y)` of a configuration. -/
def ConfTwo.pt {d : ℕ} (p : ConfTwo d) : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
  Subtype.val (p := fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) => q.1 ≠ q.2) p

theorem ConfTwo.pt_ne {d : ℕ} (p : ConfTwo d) : p.pt.1 ≠ p.pt.2 :=
  Subtype.property (p := fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
    q.1 ≠ q.2) p

theorem ConfTwo.pt_neg_one_smul {d : ℕ} (p : ConfTwo d) :
    ((-1 : ℤˣ) • p).pt = p.pt.swap := by
  rw [ConfTwo.neg_one_smul]
  rfl

instance (d : ℕ) : IsCancelSMul ℤˣ (ConfTwo d) :=
  isCancelSMul_of_ne fun p h => p.pt_ne (by
    have := congrArg Prod.fst (p.pt_neg_one_smul.symm.trans (congrArg ConfTwo.pt h))
    exact this.symm)

/-- **`Conf₂(ℝ^{k+1})` has index at most `k`**: `(x, y) ↦ y - x` is an odd map to
`ℝ^{k+1} ∖ 0`. -/
theorem indexLE_confTwo (k : ℕ) : IndexLE (ConfTwo (k + 1)) k := by
  have hc : Continuous (ConfTwo.pt (d := k + 1)) := continuous_subtype_val
  refine indexLE_of_forall_ne_zero (f := fun p => fun i => p.pt.2 i - p.pt.1 i)
    (continuous_pi fun i => ((PiLp.continuous_apply 2 _ i).comp (continuous_snd.comp hc)).sub
      ((PiLp.continuous_apply 2 _ i).comp (continuous_fst.comp hc))) (fun p => ?_) (fun p h => ?_)
  · rw [p.pt_neg_one_smul]
    ext i
    simp
  · refine p.pt_ne (PiLp.ext fun i => ?_)
    have := congrFun h i
    simp only [Pi.zero_apply, sub_eq_zero] at this
    exact this.symm

/-- **`Conf₂(ℝ^{k+1})` has coindex at least `k`**: `u ↦ (-u, u)` is an odd map from `S^k`. -/
theorem coindexGE_confTwo (k : ℕ) : CoindexGE (ConfTwo (k + 1)) k := by
  have hne (u : Sphere k) : -(u : EuclideanSpace ℝ (Fin (k + 1))) ≠ u := fun h => by
    have h2 : (2 : ℝ) • (u : EuclideanSpace ℝ (Fin (k + 1))) = 0 := by
      rw [two_smul]; nth_rw 1 [← h]; simp
    have := (smul_eq_zero.mp h2).resolve_left two_ne_zero
    have hn := norm_eq_of_mem_sphere u
    rw [this, norm_zero] at hn
    exact zero_ne_one hn
  let g : Sphere k → ConfTwo (k + 1) := fun u =>
    (⟨(-(u : EuclideanSpace ℝ (Fin (k + 1))), u), hne u⟩ : Conf₂ (EuclideanSpace ℝ (Fin (k + 1))))
  have hg : Continuous g := by
    have h : Continuous fun u : Sphere k =>
        (-(u : EuclideanSpace ℝ (Fin (k + 1))), (u : EuclideanSpace ℝ (Fin (k + 1)))) := by
      fun_prop
    exact h.subtype_mk _
  refine ⟨⟨g, hg⟩, fun u => ?_⟩
  change g (-u) = (-1 : ℤˣ) • g u
  rw [ConfTwo.neg_one_smul]
  apply Subtype.ext
  simp [g, ConfTwo.swap, Conf₂.swap]

/-! ### Stiefel manifolds -/

/-- The Stiefel manifold `V_k(ℝ^n)` of orthonormal `k`-frames in `ℝ^n`
(`TauCeti.finiteOrthonormalFrame ℝ k n`), with the action of `-1` by `(v_i) ↦ (-v_i)`. -/
def Stiefel (k n : ℕ) : Type := TauCeti.finiteOrthonormalFrame ℝ k n

instance (k n : ℕ) : TopologicalSpace (Stiefel k n) :=
  inferInstanceAs (TopologicalSpace (TauCeti.finiteOrthonormalFrame ℝ k n))

instance (k n : ℕ) : T2Space (Stiefel k n) :=
  inferInstanceAs (T2Space (TauCeti.finiteOrthonormalFrame ℝ k n))

/-- The vectors of a frame. -/
def Stiefel.vec {k n : ℕ} (f : Stiefel k n) : Fin k → Fin n → ℝ :=
  Subtype.val (p := fun f : Fin k → Fin n → ℝ =>
    Orthonormal ℝ fun i => (WithLp.toLp 2 (f i) : EuclideanSpace ℝ (Fin n))) f

theorem Stiefel.orthonormal {k n : ℕ} (f : Stiefel k n) :
    Orthonormal ℝ fun i => (WithLp.toLp 2 (f.vec i) : EuclideanSpace ℝ (Fin n)) :=
  Subtype.property (p := fun f : Fin k → Fin n → ℝ =>
    Orthonormal ℝ fun i => (WithLp.toLp 2 (f i) : EuclideanSpace ℝ (Fin n))) f

theorem Stiefel.continuous_vec (k n : ℕ) : Continuous (Stiefel.vec (k := k) (n := n)) :=
  continuous_subtype_val

/-- The frame `(-v_i)`. -/
def Stiefel.neg {k n : ℕ} (f : Stiefel k n) : Stiefel k n :=
  (⟨-f.vec, by
    have := f.orthonormal.comp_linearIsometryEquiv (LinearIsometryEquiv.neg ℝ)
    convert this using 1
    funext i
    rfl⟩ : TauCeti.finiteOrthonormalFrame ℝ k n)

theorem Stiefel.vec_neg {k n : ℕ} (f : Stiefel k n) : f.neg.vec = -f.vec := rfl

theorem Stiefel.neg_involutive (k n : ℕ) : Function.Involutive (Stiefel.neg (k := k) (n := n)) :=
  fun f => Subtype.ext (neg_neg f.vec)

theorem Stiefel.continuous_neg (k n : ℕ) : Continuous (Stiefel.neg (k := k) (n := n)) :=
  (Stiefel.continuous_vec k n).neg.subtype_mk _

instance (k n : ℕ) : MulAction ℤˣ (Stiefel k n) :=
  ofInvolution Stiefel.neg (Stiefel.neg_involutive k n)

instance (k n : ℕ) : ContinuousConstSMul ℤˣ (Stiefel k n) :=
  continuousConstSMul_ofInvolution (Stiefel.neg_involutive k n) (Stiefel.continuous_neg k n)

theorem Stiefel.vec_neg_one_smul {k n : ℕ} (f : Stiefel k n) :
    ((-1 : ℤˣ) • f).vec = -f.vec := by
  rw [show (-1 : ℤˣ) • f = f.neg from ofInvolution_neg_one_smul (Stiefel.neg_involutive k n) f]
  rfl

theorem Stiefel.vec_ne_zero {k n : ℕ} (f : Stiefel k n) (i : Fin k) : f.vec i ≠ 0 := fun h => by
  have := f.orthonormal.1 i
  simp [h] at this

instance (k n : ℕ) [NeZero k] : IsCancelSMul ℤˣ (Stiefel k n) :=
  isCancelSMul_of_ne fun f h => f.vec_ne_zero 0 (by
    have h' := congrFun (congrArg Stiefel.vec h) 0
    rw [Stiefel.vec_neg_one_smul] at h'
    have : (2 : ℝ) • f.vec 0 = 0 := by rw [two_smul]; nth_rw 1 [← h']; simp
    exact (smul_eq_zero.mp this).resolve_left two_ne_zero)

/-- **The Stiefel manifold `V_k(ℝ^n)` is `(n - k - 1)`-connected**, for `k ≤ n`
(`TauCeti.finiteOrthonormalFrame.subsingleton_homotopyGroup`). -/
theorem connGE_stiefel {k n : ℕ} (hk : k ≤ n) : ConnGE (Stiefel k n) (((n - k : ℕ) : ℤ) - 1) :=
  connGE_sub_one_iff.mpr ⟨⟨TauCeti.finiteOrthonormalFrame.standard ℝ hk⟩, fun f j hj =>
    TauCeti.finiteOrthonormalFrame.subsingleton_homotopyGroup (M := Fin j)
      (by simp only [Nat.card_eq_fintype_card, Fintype.card_fin]; omega) f⟩

/-- **`coind V_k(ℝ^n) ≥ n - k`**: the Stiefel manifold is `(n - k - 1)`-connected. -/
theorem coindexGE_stiefel {k n : ℕ} (hk : k ≤ n) : CoindexGE (Stiefel k n) (n - k) :=
  (connGE_stiefel hk).coindexGE

/-- **`ind V_k(ℝ^{m+1}) ≤ m`** for `k ≥ 1`: the first vector is an odd map to `S^m`. -/
theorem indexLE_stiefel (k m : ℕ) [NeZero k] : IndexLE (Stiefel k (m + 1)) m :=
  indexLE_of_forall_ne_zero (f := fun f => f.vec 0)
    ((continuous_apply 0).comp (Stiefel.continuous_vec _ _))
    (fun f => by rw [Stiefel.vec_neg_one_smul]; rfl) (fun f => f.vec_ne_zero 0)

/-! ### Boundaries of centrally symmetric convex bodies -/

section ConvexBody

variable {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin (d + 1)))}

theorem neg_mem_frontier (hK : ∀ x ∈ K, -x ∈ K) {x : EuclideanSpace ℝ (Fin (d + 1))}
    (hx : x ∈ frontier K) : -x ∈ frontier K := by
  have himg : (fun y => -y) '' K = K := Set.ext fun y =>
    ⟨fun ⟨z, hz, e⟩ => e ▸ hK z hz, fun hy => ⟨-y, hK y hy, neg_neg y⟩⟩
  have h := (Homeomorph.neg (EuclideanSpace ℝ (Fin (d + 1)))).image_frontier K
  rw [show ⇑(Homeomorph.neg (EuclideanSpace ℝ (Fin (d + 1)))) = fun y => -y from rfl, himg] at h
  rw [← h]
  exact ⟨x, hx, rfl⟩

/-- The boundary of a centrally symmetric set `K ⊆ ℝ^{d+1}`, with `x ↦ -x`. -/
def symmFrontier (K : Set (EuclideanSpace ℝ (Fin (d + 1)))) (hK : ∀ x ∈ K, -x ∈ K) :
    SubMulAction ℤˣ (EuclideanSpace ℝ (Fin (d + 1))) where
  carrier := frontier K
  smul_mem' u x hx := by
    rcases Int.units_eq_one_or u with rfl | rfl
    · simpa using hx
    · simpa using neg_mem_frontier hK hx

variable (hc : Convex ℝ K) (hb : Bornology.IsBounded K) (hK : ∀ x ∈ K, -x ∈ K)
  (h0 : (0 : EuclideanSpace ℝ (Fin (d + 1))) ∈ interior K)

include hc hb h0 in
/-- The radial homeomorphism `x ↦ (gauge K x / ‖x‖) • x` of `ℝ^{d+1}` (`gaugeRescaleHomeomorph`):
it maps the boundary of `K` onto the unit sphere. -/
theorem image_frontier_gaugeRescale :
    gaugeRescaleHomeomorph K (Metric.ball 0 1) hc (mem_interior_iff_mem_nhds.mp h0)
      (NormedSpace.isVonNBounded_of_isBounded _ hb) (convex_ball 0 1) (Metric.ball_mem_nhds 0
        one_pos) (NormedSpace.isVonNBounded_ball _ _ _) '' frontier K = Metric.sphere 0 1 := by
  rw [← frontier_ball (0 : EuclideanSpace ℝ (Fin (d + 1))) one_ne_zero,
    ← closure_sdiff_interior, ← closure_sdiff_interior, image_sdiff (Homeomorph.injective _),
    image_gaugeRescaleHomeomorph_closure, image_gaugeRescaleHomeomorph_interior]

include hK in
theorem gaugeRescale_neg (x : EuclideanSpace ℝ (Fin (d + 1))) :
    gaugeRescale K (Metric.ball 0 1) (-x) = -gaugeRescale K (Metric.ball 0 1) x := by
  have hb : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
      -y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 := fun y hy => by
    rw [mem_ball_zero_iff, norm_neg] at *
    exact hy
  simp only [gaugeRescale, gauge_neg hK, gauge_neg hb, smul_neg]

include hc hb hK h0 in
/-- **The boundary of a centrally symmetric convex body is an antipodal sphere**: for a bounded
convex `K ⊆ ℝ^{d+1}` with `-K = K` and `0` in its interior, the radial map is an equivariant map
from `∂K` to `S^d`, with an equivariant inverse. -/
theorem exists_equivariantMaps_symmFrontier :
    Nonempty (EquivariantMap ℤˣ (symmFrontier K hK) (Sphere d)) ∧
      Nonempty (EquivariantMap ℤˣ (Sphere d) (symmFrontier K hK)) := by
  set e := gaugeRescaleHomeomorph K (Metric.ball 0 1) hc (mem_interior_iff_mem_nhds.mp h0)
      (NormedSpace.isVonNBounded_of_isBounded _ hb) (convex_ball 0 1) (Metric.ball_mem_nhds 0
        one_pos) (NormedSpace.isVonNBounded_ball _ _ _)
  have himg := image_frontier_gaugeRescale hc hb h0
  have hodd (x : EuclideanSpace ℝ (Fin (d + 1))) : e (-x) = -e x :=
    gaugeRescale_neg hK x
  have hto (x : EuclideanSpace ℝ (Fin (d + 1))) (hx : x ∈ frontier K) :
      e x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 :=
    himg ▸ mem_image_of_mem _ hx
  have hfrom (y : EuclideanSpace ℝ (Fin (d + 1))) (hy : y ∈ Metric.sphere 0 1) :
      e.symm y ∈ frontier K := by
    rw [← himg] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    convert hx
    exact e.symm_apply_apply x
  have hoddsymm (y : EuclideanSpace ℝ (Fin (d + 1))) : e.symm (-y) = -e.symm y := by
    apply e.injective
    rw [hodd, Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]
  refine ⟨⟨⟨⟨fun x => ⟨e x.val, hto x.val x.property⟩,
    (e.continuous.comp continuous_subtype_val).subtype_mk _⟩, fun u x => ?_⟩⟩,
    ⟨⟨⟨fun y => ⟨e.symm y.val, hfrom y.val y.property⟩,
    (e.symm.continuous.comp continuous_subtype_val).subtype_mk _⟩, fun u y => ?_⟩⟩⟩
  · apply Subtype.ext
    rcases Int.units_eq_one_or u with rfl | rfl
    · simp
    · change e ((-1 : ℤˣ) • x).val = ((-1 : ℤˣ) • (⟨e x.val, _⟩ : Sphere d)).val
      rw [TauCeti.Sphere.neg_one_smul]
      simp [hodd]
  · apply Subtype.ext
    rcases Int.units_eq_one_or u with rfl | rfl
    · simp
    · change e.symm ((-1 : ℤˣ) • y).val = ((-1 : ℤˣ) • (⟨e.symm y.val, _⟩ :
        symmFrontier K hK)).val
      rw [TauCeti.Sphere.neg_one_smul]
      simp [hoddsymm]

include h0 in
theorem symmFrontier_ne_zero (x : symmFrontier K hK) : x.val ≠ 0 := fun h => by
  have hx : x.val ∈ frontier K := x.property
  rw [h] at hx
  exact (disjoint_left.mp disjoint_interior_frontier h0) hx

include h0 in
theorem isCancelSMul_symmFrontier : IsCancelSMul ℤˣ (symmFrontier K hK) :=
  isCancelSMul_of_ne fun x h => symmFrontier_ne_zero hK h0 x (by
    have h' := congrArg Subtype.val h
    have : (2 : ℝ) • x.val = 0 := by
      rw [two_smul]; nth_rw 1 [← h']; simp
    exact (smul_eq_zero.mp this).resolve_left two_ne_zero)

include hc hb h0 in
/-- **The boundary of a centrally symmetric convex body in `ℝ^{d+1}` has index at most `d`.** -/
theorem indexLE_symmFrontier : IndexLE (symmFrontier K hK) d :=
  (indexLE_sphere d).pullback (exists_equivariantMaps_symmFrontier hc hb hK h0).1.some

include hc hb h0 in
/-- **The boundary of a centrally symmetric convex body in `ℝ^{d+1}` has coindex at least `d`.** -/
theorem coindexGE_symmFrontier : CoindexGE (symmFrontier K hK) d :=
  (coindexGE_sphere d).map (exists_equivariantMaps_symmFrontier hc hb hK h0).2.some

end ConvexBody

end TopComb.Z2
