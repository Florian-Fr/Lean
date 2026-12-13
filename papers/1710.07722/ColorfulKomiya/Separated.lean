module

public import ColorfulKomiya.ProductSimplex

@[expose] public section

/-!
# Theorem 1.3(2) and the separated half of Theorem 1.2

* `theorem_1_3_2`: `kd + 1` hypergraphs `F_i` of separated `d`-intervals, `d ≥ 2`, each with
  `τ(F_i) > kd`, contain pairwise disjoint members `h_1, …, h_m` from pairwise distinct families,
  `m ≥ (k + 1)/(d − 1)`.
* `theorem_1_2_sep`: `τ(F) ≤ (d² − d) ν(F)` for a hypergraph `F` of separated `d`-intervals,
  `d ≥ 2`, as the case of equal families.

The proof follows the paper. The colorful polytopal KKMS theorem for open sets
(`TopComb.Polytope.colorful_komiya_isOpen`) on `(Δ_k)^d` (dimension `≤ kd`, so `kd + 1` colors),
with the sets `A_T` (`faceSet`), the points `y_σ ∈ σ` (`facePoint`) and the center as target, gives
`d`-tuples `T_i` and a common point `X ∈ ⋂ A^i_{T_i}` with the center in the convex hull of the
vertices `v(T_i)`. The weights of that convex combination form a perfect fractional matching of a
`d`-partite hypergraph (`exists_large_matching_of_balanced_prod`, via Lemma 4.2 and the partite
half of Theorem 4.1), and the witnesses of `X ∈ A^i_{T_i}` for the indices of a maximum matching
are pairwise disjoint.
-/

noncomputable section

open Set Finset

namespace ColorfulKomiya

/-- **Theorem 1.3(2) of arXiv:1710.07722.** Let `F_0, …, F_{kd}` be `kd + 1` finite hypergraphs of
separated `d`-intervals, `d ≥ 2`, with `τ(F_i) > kd` for every `i`. Then there are
`m ≥ (k + 1)/(d − 1)` pairwise disjoint sets `h_0, …, h_{m-1}` with `h_j ∈ F_{c(j)}` for pairwise
distinct indices `c(j)`. -/
theorem theorem_1_3_2 {k d : ℕ} (hd : 2 ≤ d) (F : Fin (k * d + 1) → Finset (Set ℝ))
    (hF : ∀ i, ∀ h ∈ F i, IsSepDInterval d h) (hτ : ∀ i, ¬ Pierces (k * d) (F i)) :
    ∃ (m : ℕ) (c : Fin m → Fin (k * d + 1)) (h : Fin m → Set ℝ), Function.Injective c ∧
      (∀ j, h j ∈ F (c j)) ∧ Pairwise (Function.onFun Disjoint h) ∧
        (k + 1 : ℝ) / (d - 1) ≤ m := by
  classical
  -- the colorful polytopal KKMS theorem on `(Δ_k)^d`
  obtain ⟨σ, hconv, X, hX⟩ := TopComb.Polytope.colorful_komiya_isOpen
    isPolytope_prodSimplex affineDim_prodSimplex_le
    (fun _ σ => facePoint σ) (fun _ σ => facePoint_mem σ)
    (fun i σ => faceSet (F i) σ) (fun i σ => isOpen_faceSet (hF i) σ)
    (fun i σ => cov_faceSet (hF i) (hτ i) σ) center_mem_prodSimplex
  rw [mem_iInter] at hX
  choose T hTσ hXP hXT using fun i => exists_of_mem_faceSet (hX i)
  -- the center is a convex combination of the vertices `v(T_i)`
  have hrange : (range fun i => facePoint (σ i)) = range fun i => vtx (T i) := by
    simp only [facePoint_of_eq (hTσ _)]
  rw [hrange, convexHull_range_eq_exists_affineCombination] at hconv
  obtain ⟨s, w, hw0, hw1, hcomb⟩ := hconv
  set lam : Fin (k * d + 1) → ℝ := fun i => if i ∈ s then w i else 0
  have hlam : ∀ i, 0 ≤ lam i := fun i => by
    simp only [lam]; split_ifs with hi; exacts [hw0 i hi, le_rfl]
  have hsum : ∑ i, lam i • vtx (T i) = center d k := by
    rw [← hcomb, Finset.affineCombination_eq_linear_combination _ _ _ hw1]
    simp only [lam, ite_smul, zero_smul]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  have hbal : ∑ i, lam i • prodVertex (T i) = fun _ _ => 1 / (k + 1 : ℝ) := by
    rw [← rows_center, ← hsum, rows_sum]
    simp only [rows_smul, rows_vtx]
  -- a large matching of the `d`-partite hypergraph of the `T_i`
  obtain ⟨m, c, hc, hdisj, hm⟩ := exists_large_matching_of_balanced_prod hd T hlam hbal
  -- the witnesses
  have hwit : ∀ a : Fin m, ∃ f ∈ F (c a), ProdWitness (rows X) (T (c a)) f := fun a => hXT (c a)
  choose h hhF hhw using hwit
  have hX0 : ∀ t j, 0 ≤ rows X t j := fun t j => (hXP 0 t).1 j
  refine ⟨m, c, h, hc, hhF, fun a b hab => ?_, hm⟩
  exact disjoint_of_prodWitness hX0 (hdisj hab) (hF _ _ (hhF a)) (hhw a) (hhw b)

/-- **Theorem 1.2 of arXiv:1710.07722, separated half (Tardos, Kaiser).** For a finite hypergraph
`F` of separated `d`-intervals, `d ≥ 2`: if every family of pairwise disjoint members of `F` has at
most `ν` members, then `F` can be pierced by `(d² − d) ν` points, i.e. `τ(F) ≤ (d² − d) ν(F)`. -/
theorem theorem_1_2_sep {d : ℕ} (hd : 2 ≤ d) (F : Finset (Set ℝ))
    (hF : ∀ h ∈ F, IsSepDInterval d h) (ν : ℕ)
    (hν : ∀ M ⊆ F, (M : Set (Set ℝ)).PairwiseDisjoint id → M.card ≤ ν) :
    Pierces ((d ^ 2 - d) * ν) F := by
  classical
  by_contra hτ
  set k := (d - 1) * ν with hk
  have hkd : k * d = (d ^ 2 - d) * ν := by
    simp only [hk]
    rw [mul_right_comm, Nat.sub_mul, one_mul, ← sq]
  obtain ⟨m, c, h, -, hhF, hdisj, hm⟩ :=
    theorem_1_3_2 (k := k) hd (fun _ => F) (fun _ => hF) (fun _ => hkd ▸ hτ)
  -- the `h j` are pairwise disjoint and nonempty, hence pairwise distinct
  have hne : ∀ j, (h j).Nonempty := fun j =>
    ((hF _ (hhF j)).isDInterval (by omega)).nonempty
  have hinj : Function.Injective h := fun a b hab => by
    by_contra hne'
    have := hdisj hne'
    rw [Function.onFun, hab, disjoint_self, Set.bot_eq_empty] at this
    exact (hne b).ne_empty this
  have hcard := hν (Finset.univ.image h) (by
    intro x hx; obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hx; exact hhF j) (by
    intro x hx y hy hxy
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
    exact hdisj fun hab => hxy (congrArg h hab))
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] at hcard
  -- `m ≥ (k + 1)/(d − 1) > ν`
  have hd1 : (0 : ℝ) < d - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hk' : (k : ℝ) = (d - 1) * ν := by
    simp only [hk, Nat.cast_mul]; rw [Nat.cast_sub (by omega)]; simp
  rw [div_le_iff₀ hd1] at hm
  rw [hk'] at hm
  have : (m : ℝ) ≤ ν := by exact_mod_cast hcard
  nlinarith

end ColorfulKomiya
