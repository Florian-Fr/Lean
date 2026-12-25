module

public import ColorfulKomiya.General
public import TopComb.Combinatorics.FurediProjectivePlanes

@[expose] public section

/-!
# Piercing numbers of d-intervals without a projective plane of order d − 1

Theorem 1.2 of T. Kaiser, *Transversals of d-intervals*, Discrete Comput. Geom. **18** (1997),
195–203, contains two bounds for a finite hypergraph `F` of `d`-intervals. The bound
`τ(F) ≤ (d² − d + 1) ν(F)` is `ColorfulKomiya.theorem_1_2`. This file contains the second bound: if
`d ≥ 3` and there is no projective plane of order `d − 1`, then `τ(F) ≤ (d² − d) ν(F)`.

* `exists_disjoint_of_fractional_bound`: the argument of Theorem 1.3(1) of arXiv:1710.07722 with an
  arbitrary bound `c` for the quotient of fractional and integral matching number.
* `exists_disjoint_of_no_projectivePlane`: the colorful form, `m ≥ (k + 1)/(d² − d)` pairwise
  disjoint members of pairwise distinct families.
* `pierces_of_no_projectivePlane`: the bound of Kaiser.

The bound for the matching numbers is the theorem of Z. Füredi for hypergraphs without projective
planes, `TopComb.fracMatchingWeight_le_of_no_projectivePlane`.
-/

noncomputable section

open Set Finset Hypergraph

namespace ColorfulKomiya

private theorem exists_disjoint_of_fractional_bound_of_subset_Ioo {k d : ℕ} {c : ℝ}
    (hbound : ∀ H : Hypergraph (Fin (k + 1)), H.HasNonemptyEdges → (∀ e ∈ E(H), e.ncard ≤ d) →
      ∀ w, H.IsFracMatching' w → H.fracMatchingWeight w ≤ c * H.matchingNum.toNat)
    (F : Fin (k + 1) → Finset (Set ℝ)) (hF : ∀ i, ∀ h ∈ F i, IsDInterval d h)
    (hF01 : ∀ i, ∀ h ∈ F i, h ⊆ Set.Ioo 0 1) (hτ : ∀ i, ¬ Pierces k (F i)) :
    ∃ (m : ℕ) (φ : Fin m → Fin (k + 1)) (h : Fin m → Set ℝ), Function.Injective φ ∧
      (∀ j, h j ∈ F (φ j)) ∧ Pairwise (Function.onFun Disjoint h) ∧ (k + 1 : ℝ) ≤ c * d * m := by
  classical
  have hd : 1 ≤ d := by
    obtain ⟨f, hf⟩ := exists_mem_of_not_pierces (hτ 0)
    exact (hF 0 f hf).one_le
  obtain ⟨T, x, lam, hTd, hx, hxT, hlam, hbal⟩ :=
    exists_balanced_simplex (d := d) F (fun i f hf => ⟨hF i f hf, hF01 i f hf⟩) hτ
  have hw := isPerfectFracMatching_of_balanced_simplex T hlam hbal
  set H := familyHypergraph fun i => (T i : Set (Fin (k + 1)))
  have hrank : ∀ e ∈ E(H), e.ncard ≤ d := by
    rintro e ⟨i, rfl⟩
    rw [Set.ncard_coe_finset]
    exact (hTd i).2
  have hne : H.HasNonemptyEdges := by
    rw [hasNonemptyEdges_def]
    rintro e ⟨i, rfl⟩
    exact Finset.coe_nonempty.2 (hTd i).1
  have h42 := lemma_4_2 (d := d) H hrank hw
  have hV : (V(H).ncard : ℝ) = k + 1 := by
    simp [H, familyHypergraph, Set.ncard_univ, Nat.card_eq_fintype_card]
  have hFu := hbound H hne hrank _ hw.1
  -- a maximum matching and its witnesses
  obtain ⟨M, hM, hMcard⟩ := exists_isMatching_encard_eq_matchingNum H
  obtain ⟨φ, hφ, hdisj⟩ := exists_indices_of_isMatching hM
  have hwit : ∀ a, ∃ f ∈ F (φ a), SimplexWitness x (T (φ a)) f := fun a => hxT (φ a)
  choose h hhF hhw using hwit
  refine ⟨_, φ, h, hφ, hhF, fun a b hab => ?_, ?_⟩
  · exact disjoint_of_simplexWitness hx.1 (Finset.disjoint_coe.1 (hdisj hab)) (hhw a) (hhw b)
  have hm : H.matchingNum.toNat = (Set.toFinite M).toFinset.card := by
    rw [← hMcard, (Set.toFinite M).encard_eq_coe_toFinset_card, ENat.toNat_natCast]
  have hD0 : (0 : ℝ) < d := by exact_mod_cast hd
  rw [hV, div_le_iff₀ hD0] at h42
  rw [hm] at hFu
  calc (k + 1 : ℝ) ≤ _ := h42
    _ ≤ c * (Set.toFinite M).toFinset.card * d := mul_le_mul_of_nonneg_right hFu hD0.le
    _ = _ := by ring

/-- **Disjoint members of families of `d`-intervals from a bound for matching numbers.** Suppose
that every fractional matching of a hypergraph with nonempty hyperedges of at most `d` vertices
in `{0, …, k}` has weight at most `c` times the matching number. If `F_0, …, F_k` are finite
hypergraphs of `d`-intervals with `τ(F_i) > k`, there are `m` pairwise disjoint members of
pairwise distinct families, where `k + 1 ≤ c d m`. This is the argument for Theorem 1.3(1) of
arXiv:1710.07722. -/
theorem exists_disjoint_of_fractional_bound {k d : ℕ} {c : ℝ}
    (hbound : ∀ H : Hypergraph (Fin (k + 1)), H.HasNonemptyEdges → (∀ e ∈ E(H), e.ncard ≤ d) →
      ∀ w, H.IsFracMatching' w → H.fracMatchingWeight w ≤ c * H.matchingNum.toNat)
    (F : Fin (k + 1) → Finset (Set ℝ)) (hF : ∀ i, ∀ h ∈ F i, IsDInterval d h)
    (hτ : ∀ i, ¬ Pierces k (F i)) :
    ∃ (m : ℕ) (φ : Fin m → Fin (k + 1)) (h : Fin m → Set ℝ), Function.Injective φ ∧
      (∀ j, h j ∈ F (φ j)) ∧ Pairwise (Function.onFun Disjoint h) ∧ (k + 1 : ℝ) ≤ c * d * m := by
  classical
  -- move all members into `(0, 1)`
  obtain ⟨α, β, hα, hαβ⟩ := exists_affine_image_subset_Ioo (Finset.univ.biUnion F) (by
    intro h hh
    obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 hh
    exact hF i h hi)
  have hbij : Function.Bijective fun y : ℝ => α * y + β := by
    refine ⟨fun y z hyz => by simpa [hα.ne'] using hyz, fun z => ⟨(z - β) / α, ?_⟩⟩
    field_simp
    ring
  obtain ⟨m, φ, h', hφ, hh'F, hdisj, hm⟩ := exists_disjoint_of_fractional_bound_of_subset_Ioo
    hbound (fun i => (F i).image fun h => (fun y : ℝ => α * y + β) '' h)
    (fun i h hh => by
      obtain ⟨h₀, hh₀, rfl⟩ := Finset.mem_image.1 hh
      exact (hF i h₀ hh₀).image_affine hα)
    (fun i h hh => by
      obtain ⟨h₀, hh₀, rfl⟩ := Finset.mem_image.1 hh
      exact hαβ h₀ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hh₀⟩))
    (fun i => (pierces_image_iff hbij).not.2 (hτ i))
  choose h hhF hhe using fun j => Finset.mem_image.1 (hh'F j)
  refine ⟨m, φ, h, hφ, hhF, fun a b hab => ?_, hm⟩
  have hd' := hdisj hab
  simp only [Function.onFun, ← hhe a, ← hhe b] at hd'
  exact (Set.disjoint_image_iff hbij.1).1 hd'

/-- **Colorful families of `d`-intervals without a projective plane of order `d − 1`.** Let `d ≥ 3`,
and suppose that there is no projective plane of order `d − 1`. If `F_0, …, F_k` are finite
hypergraphs of `d`-intervals with `τ(F_i) > k` for every `i`, there are `m ≥ (k + 1)/(d² − d)`
pairwise disjoint sets that belong to pairwise distinct families. -/
theorem exists_disjoint_of_no_projectivePlane {k d : ℕ} (hd : 3 ≤ d)
    (hno : ∀ (n : ℕ) (P : Set (Set (Fin n))), ¬ TopComb.IsProjectivePlaneFamily d P)
    (F : Fin (k + 1) → Finset (Set ℝ)) (hF : ∀ i, ∀ h ∈ F i, IsDInterval d h)
    (hτ : ∀ i, ¬ Pierces k (F i)) :
    ∃ (m : ℕ) (φ : Fin m → Fin (k + 1)) (h : Fin m → Set ℝ), Function.Injective φ ∧
      (∀ j, h j ∈ F (φ j)) ∧ Pairwise (Function.onFun Disjoint h) ∧
        (k + 1 : ℝ) / (d ^ 2 - d) ≤ m := by
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨m, φ, h, h1, h2, h3, h4⟩ := exists_disjoint_of_fractional_bound (c := (d : ℝ) - 1)
    (fun H hne hrank w hw => TopComb.fracMatchingWeight_le_of_no_projectivePlane hd
      hne hrank (fun P _ => hno (k + 1) P) hw) F hF hτ
  refine ⟨m, φ, h, h1, h2, h3, ?_⟩
  rw [div_le_iff₀ (by nlinarith)]
  linarith

/-- **Kaiser's theorem without a projective plane of order `d − 1`**, Theorem 1.2 of T. Kaiser,
*Transversals of d-intervals* (1997), second bound. Let `d ≥ 3`, and suppose that there is no
projective plane of order `d − 1`. If every family of pairwise disjoint members of a finite
hypergraph `F` of `d`-intervals has at most `ν` members, then `F` can be pierced by `(d² − d) ν`
points. -/
theorem pierces_of_no_projectivePlane {d : ℕ} (hd : 3 ≤ d)
    (hno : ∀ (n : ℕ) (P : Set (Set (Fin n))), ¬ TopComb.IsProjectivePlaneFamily d P)
    (F : Finset (Set ℝ)) (hF : ∀ h ∈ F, IsDInterval d h) (ν : ℕ)
    (hν : ∀ M ⊆ F, (M : Set (Set ℝ)).PairwiseDisjoint id → M.card ≤ ν) :
    Pierces ((d ^ 2 - d) * ν) F := by
  classical
  by_contra hτ
  obtain ⟨m, φ, h, -, hhF, hdisj, hm⟩ :=
    exists_disjoint_of_no_projectivePlane hd hno (fun _ => F) (fun _ => hF) (fun _ => hτ)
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
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hDD : (0 : ℝ) < (d : ℝ) ^ 2 - d := by nlinarith
  rw [div_le_iff₀ hDD, Nat.cast_mul, Nat.cast_sub (Nat.le_self_pow (by norm_num) d),
    Nat.cast_pow] at hm
  have : (m : ℝ) ≤ ν := by exact_mod_cast hcard
  nlinarith

end ColorfulKomiya
