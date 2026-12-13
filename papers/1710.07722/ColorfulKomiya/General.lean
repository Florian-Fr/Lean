module

public import ColorfulKomiya.SimplexFaces
public import TopComb.Combinatorics.Furedi

@[expose] public section

/-!
# Theorem 1.3(1), the first half of Theorem 1.2, and the rank half of Theorem 4.1

* `theorem_4_1`: Füredi's bound `ν ≥ ν*/(d − 1 + 1/d)` for hypergraphs of rank `d ≥ 2`
  (`TopComb.fracMatchingWeight_le_of_rank_le`, which holds for every rank `r ≥ 1`).
* `theorem_1_3_1`: `k + 1` hypergraphs `F_i` of `d`-intervals, each with `τ(F_i) > k`,
  contain pairwise disjoint members `h_1, …, h_m` from pairwise distinct families,
  `m ≥ (k + 1)/(d² − d + 1)`.
* `theorem_1_2`: `τ(F) ≤ (d² − d + 1) ν(F)` for a hypergraph `F` of `d`-intervals, as the case of
  equal families.

The proof follows the paper. The members are first moved into `(0, 1)` by an increasing affine
map. The colorful KKMS step `exists_balanced_simplex` gives sets `T_i ⊆ [k+1]` with
`1 ≤ |T_i| ≤ d`, a common point `x ∈ ⋂ A^i_{T_i}` and weights with the barycenter of `Δ_k` a
convex combination of the barycenters of the faces `Δ^{T_i}`. These weights give a perfect
fractional matching of the hypergraph `([k+1], {T_i})`
(`isPerfectFracMatching_of_balanced_simplex`), so `ν* ≥ (k + 1)/d` by Lemma 4.2, and
`ν ≥ ν*/(d − 1 + 1/d)` by Füredi's bound. The witnesses of `x ∈ A^i_{T_i}` for the indices of a
maximum matching are pairwise disjoint.
-/

noncomputable section

open Set Finset Hypergraph

namespace ColorfulKomiya

/-! ## Theorem 4.1, rank half -/

/-- **Theorem 4.1 of arXiv:1710.07722, rank half (Füredi).** If the edges of `H` are nonempty and
have at most `d ≥ 2` vertices, then `ν(H) ≥ ν*(H)/(d − 1 + 1/d)`: every fractional matching has
weight at most `(d − 1 + 1/d) ν(H)`. -/
theorem theorem_4_1 {V : Type*} [Fintype V] {d : ℕ} (hd : 2 ≤ d) {H : Hypergraph V}
    (hne : H.HasNonemptyEdges) (hrank : ∀ e ∈ E(H), e.ncard ≤ d) {w : Set V → ℝ}
    (hw : H.IsFracMatching' w) :
    H.fracMatchingWeight w / (d - 1 + 1 / d) ≤ H.matchingNum.toNat := by
  have h := TopComb.fracMatchingWeight_le_of_rank_le (by omega) hne hrank hw
  have hpos : (0 : ℝ) < d - 1 + 1 / d := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    have : (0 : ℝ) < 1 / d := by positivity
    linarith
  rw [div_le_iff₀ hpos, mul_comm]
  exact h

variable {k : ℕ}

/-! ## Theorem 1.3(1) -/

/-- Theorem 1.3(1) of arXiv:1710.07722 for hypergraphs of `d`-intervals in `(0, 1)`. -/
theorem theorem_1_3_1_of_subset_Ioo {d : ℕ} (F : Fin (k + 1) → Finset (Set ℝ))
    (hF : ∀ i, ∀ h ∈ F i, IsDInterval d h) (hF01 : ∀ i, ∀ h ∈ F i, h ⊆ Set.Ioo 0 1)
    (hτ : ∀ i, ¬ Pierces k (F i)) :
    ∃ (m : ℕ) (c : Fin m → Fin (k + 1)) (h : Fin m → Set ℝ), Function.Injective c ∧
      (∀ j, h j ∈ F (c j)) ∧ Pairwise (Function.onFun Disjoint h) ∧
        (k + 1 : ℝ) / (d ^ 2 - d + 1) ≤ m := by
  classical
  -- there is no `0`-interval, and `F_0` has a member
  have hd : 1 ≤ d := by
    obtain ⟨f, hf⟩ := exists_mem_of_not_pierces (hτ 0)
    exact (hF 0 f hf).one_le
  -- the colorful KKMS step: a balanced collection `T_i` and a common point `x ∈ ⋂ A^i_{T_i}`
  obtain ⟨T, x, lam, hTd, hx, hxT, hlam, hbal⟩ :=
    exists_balanced_simplex (d := d) F (fun i f hf => ⟨hF i f hf, hF01 i f hf⟩) hτ
  -- the perfect fractional matching of `([k+1], {T_i})`
  have hw := isPerfectFracMatching_of_balanced_simplex T hlam hbal
  set H := familyHypergraph fun i => (T i : Set (Fin (k + 1)))
  have hx0 : ∀ j, 0 ≤ x j := hx.1
  have hrank : ∀ e ∈ E(H), e.ncard ≤ d := by
    rintro e ⟨i, rfl⟩
    rw [Set.ncard_coe_finset]
    exact (hTd i).2
  have hne : H.HasNonemptyEdges := by
    rw [hasNonemptyEdges_def]
    rintro e ⟨i, rfl⟩
    exact Finset.coe_nonempty.2 (hTd i).1
  -- Lemma 4.2: `ν* ≥ (k + 1)/d`, and Füredi's bound: `ν* ≤ (d − 1 + 1/d) ν`
  have h42 := lemma_4_2 (d := d) H hrank hw
  have hV : (V(H).ncard : ℝ) = k + 1 := by
    simp [H, familyHypergraph, Set.ncard_univ, Nat.card_eq_fintype_card]
  have hFu := TopComb.fracMatchingWeight_le_of_rank_le hd hne hrank hw.1
  -- a maximum matching and its witnesses
  obtain ⟨M, hM, hMcard⟩ := exists_isMatching_encard_eq_matchingNum H
  obtain ⟨c, hc, hdisj⟩ := exists_indices_of_isMatching hM
  have hwit : ∀ a, ∃ f ∈ F (c a), SimplexWitness x (T (c a)) f := fun a => hxT (c a)
  choose h hhF hhw using hwit
  refine ⟨_, c, h, hc, hhF, fun a b hab => ?_, ?_⟩
  · exact disjoint_of_simplexWitness hx0 (Finset.disjoint_coe.1 (hdisj hab)) (hhw a) (hhw b)
  have hm : ((Set.toFinite M).toFinset.card : ℕ∞) = H.matchingNum := by
    rw [← hMcard, (Set.toFinite M).encard_eq_coe_toFinset_card]
  have hm' : H.matchingNum.toNat = (Set.toFinite M).toFinset.card := by
    rw [← hm, ENat.toNat_natCast]
  rw [hm'] at hFu
  set m := (Set.toFinite M).toFinset.card
  have hD1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hD0 : (0 : ℝ) < d := by linarith
  have hDD : (0 : ℝ) < (d : ℝ) ^ 2 - d + 1 := by nlinarith
  have hkm : (k + 1 : ℝ) / d ≤ ((d : ℝ) - 1 + 1 / d) * m := by
    rw [hV] at h42; exact h42.trans hFu
  rw [div_le_iff₀ hD0] at hkm
  rw [div_le_iff₀ hDD]
  calc (k + 1 : ℝ) ≤ ((d : ℝ) - 1 + 1 / d) * m * d := hkm
    _ = m * ((d : ℝ) ^ 2 - d + 1) := by field_simp

/-- **Theorem 1.3(1) of arXiv:1710.07722.** Let `F_0, …, F_k` be `k + 1` finite hypergraphs of
`d`-intervals with `τ(F_i) > k` for every `i`. Then there are `m ≥ (k + 1)/(d² − d + 1)`
pairwise disjoint sets `h_0, …, h_{m-1}` with `h_j ∈ F_{c(j)}` for pairwise distinct indices
`c(j)`. -/
theorem theorem_1_3_1 {k d : ℕ} (F : Fin (k + 1) → Finset (Set ℝ))
    (hF : ∀ i, ∀ h ∈ F i, IsDInterval d h) (hτ : ∀ i, ¬ Pierces k (F i)) :
    ∃ (m : ℕ) (c : Fin m → Fin (k + 1)) (h : Fin m → Set ℝ), Function.Injective c ∧
      (∀ j, h j ∈ F (c j)) ∧ Pairwise (Function.onFun Disjoint h) ∧
        (k + 1 : ℝ) / (d ^ 2 - d + 1) ≤ m := by
  classical
  -- move all members into `(0, 1)`
  obtain ⟨α, β, hα, hαβ⟩ := exists_affine_image_subset_Ioo (Finset.univ.biUnion F) (by
    intro h hh
    obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 hh
    exact hF i h hi)
  have hφ : Function.Bijective fun y : ℝ => α * y + β := by
    refine ⟨fun y z hyz => by simpa [hα.ne'] using hyz, fun z => ⟨(z - β) / α, ?_⟩⟩
    field_simp
    ring
  obtain ⟨m, c, h', hc, hh'F, hdisj, hm⟩ := theorem_1_3_1_of_subset_Ioo
    (fun i => (F i).image fun h => (fun y : ℝ => α * y + β) '' h)
    (fun i h hh => by
      obtain ⟨h₀, hh₀, rfl⟩ := Finset.mem_image.1 hh
      exact (hF i h₀ hh₀).image_affine hα)
    (fun i h hh => by
      obtain ⟨h₀, hh₀, rfl⟩ := Finset.mem_image.1 hh
      exact hαβ h₀ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hh₀⟩))
    (fun i => (pierces_image_iff hφ).not.2 (hτ i))
  choose h hhF hhe using fun j => Finset.mem_image.1 (hh'F j)
  refine ⟨m, c, h, hc, hhF, fun a b hab => ?_, hm⟩
  have hd' := hdisj hab
  simp only [Function.onFun, ← hhe a, ← hhe b] at hd'
  exact (Set.disjoint_image_iff hφ.1).1 hd'

/-- **Theorem 1.2 of arXiv:1710.07722, first half (Tardos, Kaiser).** For a finite hypergraph `F`
of `d`-intervals: if every family of pairwise disjoint members of `F` has at most `ν`
members, then `F` can be pierced by `(d² − d + 1) ν` points, i.e. `τ(F) ≤ (d² − d + 1) ν(F)`. -/
theorem theorem_1_2 {d : ℕ} (F : Finset (Set ℝ))
    (hF : ∀ h ∈ F, IsDInterval d h) (ν : ℕ)
    (hν : ∀ M ⊆ F, (M : Set (Set ℝ)).PairwiseDisjoint id → M.card ≤ ν) :
    Pierces ((d ^ 2 - d + 1) * ν) F := by
  classical
  by_contra hτ
  set k := (d ^ 2 - d + 1) * ν with hk
  -- there is no `0`-interval, and `F` has a member
  have hd : 1 ≤ d := by
    obtain ⟨f, hf⟩ := exists_mem_of_not_pierces hτ
    exact (hF f hf).one_le
  obtain ⟨m, c, h, -, hhF, hdisj, hm⟩ :=
    theorem_1_3_1 (k := k) (fun _ => F) (fun _ => hF) (fun _ => hτ)
  -- the `h j` are pairwise disjoint and nonempty, hence pairwise distinct
  have hne : ∀ j, (h j).Nonempty := fun j => (hF _ (hhF j)).nonempty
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
  -- `m ≥ (k + 1)/(d² − d + 1) > ν`
  have hD1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hDD : (0 : ℝ) < (d : ℝ) ^ 2 - d + 1 := by nlinarith
  have hk' : (k : ℝ) = ((d : ℝ) ^ 2 - d + 1) * ν := by
    simp only [hk, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    rw [Nat.cast_sub (Nat.le_self_pow (by norm_num) d)]
    push_cast
    ring
  rw [div_le_iff₀ hDD, hk'] at hm
  have : (m : ℝ) ≤ ν := by exact_mod_cast hcard
  nlinarith

end ColorfulKomiya
