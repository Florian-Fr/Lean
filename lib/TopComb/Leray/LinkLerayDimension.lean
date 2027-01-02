module

public import TopComb.Leray.FractionField

/-!
# The link-Leray dimension of a set of vertices

Let `X` be a simplicial complex on a finite set of vertices. The *link-Leray dimension* `δ_X(W)` of
a set `W` of vertices is the Leray number of the link of `W` if `W` is a face, and `-1` otherwise.
For the nerve of a finite family of convex sets it is at most the dimension of the intersection of
the subfamily `W`, and it takes the place of this dimension in theorems on `d`-Leray complexes.

* `linkLerayDim R X W`: the link-Leray dimension, an integer.
* `homologyBound R X σ`: the least `j ≥ -1` such that the reduced homology of the link of `σ`
  vanishes in all degrees at least `j`.
* `linkLerayDim_anti`: larger faces have smaller link-Leray dimension.
* `homologyBound_le_linkLerayDim`: a nonzero homology group of the link gives a lower bound.
* `isGreatest_homologyBound`: the Leray number is the maximum of `homologyBound` over all faces.
* `linkLerayDim_le_of_isFractionRing`: the value over a domain is at least the value over its field
  of fractions.
-/

@[expose] public section

noncomputable section

open Finset TopComb.SetChain

namespace TopComb.Leray

variable {α : Type*} [LinearOrder α] (R : Type*) [CommRing R]

/-- The **link-Leray dimension** of a set `W` of vertices in the complex `X`: the Leray number of
the link of `W` if `W` is a face, and `-1` otherwise. -/
def linkLerayDim (X : Set (Finset α)) (W : Finset α) : ℤ :=
  open Classical in if W ∈ X then ((lerayNumber R (link X W)).toNat : ℤ) else -1

/-- The least integer `j ≥ -1` such that the reduced homology of the link of `σ` in `X` vanishes in
all degrees at least `j`. Here `SetChain.Acyc R S n` is the vanishing in the degree `n - 1`. -/
def homologyBound (X : Set (Finset α)) (σ : Finset α) : ℤ :=
  (sInf {n : ℕ | ∀ j, n ≤ j → Acyc R (link X σ) j} : ℕ) - 1

variable {R} {X : Set (Finset α)} {W σ τ : Finset α} {d n : ℕ}

theorem linkLerayDim_of_mem (h : W ∈ X) :
    linkLerayDim R X W = ((lerayNumber R (link X W)).toNat : ℤ) := ite_eq_left h

theorem linkLerayDim_of_notMem (h : W ∉ X) : linkLerayDim R X W = -1 := ite_eq_right h

theorem linkLerayDim_nonneg (h : W ∈ X) : 0 ≤ linkLerayDim R X W := by
  rw [linkLerayDim_of_mem h]; exact Int.natCast_nonneg _

theorem neg_one_le_linkLerayDim : -1 ≤ linkLerayDim R X W := by
  by_cases h : W ∈ X
  · exact (by norm_num : (-1 : ℤ) ≤ 0).trans (linkLerayDim_nonneg h)
  · exact (linkLerayDim_of_notMem h).ge

theorem linkLerayDim_nonneg_iff : 0 ≤ linkLerayDim R X W ↔ W ∈ X := by
  refine ⟨fun h => ?_, linkLerayDim_nonneg⟩
  by_contra hW
  rw [linkLerayDim_of_notMem hW] at h
  norm_num at h

variable [Finite α]

theorem isLeray_toNat (S : Set (Finset α)) : IsLeray R (lerayNumber R S).toNat S :=
  lerayNumber_le_iff.1 (ENat.natCast_toNat lerayNumber_ne_top).ge

theorem toNat_lerayNumber_le_iff {S : Set (Finset α)} :
    (lerayNumber R S).toNat ≤ n ↔ IsLeray R n S := by
  refine ⟨fun h => (isLeray_toNat S).mono h, fun h => ?_⟩
  have h1 := h.lerayNumber_le
  rw [← ENat.natCast_toNat (lerayNumber_ne_top (R := R) (S := S))] at h1
  exact_mod_cast h1

theorem linkLerayDim_le_iff (h : W ∈ X) : linkLerayDim R X W ≤ n ↔ IsLeray R n (link X W) := by
  rw [linkLerayDim_of_mem h, Int.ofNat_le, toNat_lerayNumber_le_iff]

/-- In a `d`-Leray complex all link-Leray dimensions are at most `d`. -/
theorem IsLeray.linkLerayDim_le (hX : IsLowerSet X) (h : IsLeray R d X) (W : Finset α) :
    linkLerayDim R X W ≤ d := by
  by_cases hW : W ∈ X
  · exact (linkLerayDim_le_iff hW).2 (h.link hX W)
  · rw [linkLerayDim_of_notMem hW]; omega

omit [Finite α] in
/-- The link of a face `τ` is the link of `τ ∖ σ` in the link of a subset `σ` of `τ`. -/
theorem link_link_sdiff (X : Set (Finset α)) (h : σ ⊆ τ) : link (link X σ) (τ \ σ) = link X τ := by
  ext s
  simp only [mem_link]
  constructor
  · rintro ⟨h1, h2, h3⟩
    rw [union_assoc, sdiff_union_of_subset h] at h3
    refine ⟨?_, h3⟩
    rw [← sdiff_union_of_subset h, disjoint_union_right]
    exact ⟨h1, h2.mono_left subset_union_left⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1.mono_right sdiff_subset, ?_, ?_⟩
    · rw [disjoint_union_left]; exact ⟨h1.mono_right h, sdiff_disjoint⟩
    · rwa [union_assoc, sdiff_union_of_subset h]

/-- **Larger faces have smaller link-Leray dimension.** -/
theorem linkLerayDim_anti (hX : IsLowerSet X) (h : σ ⊆ τ) (hτ : τ ∈ X) :
    linkLerayDim R X τ ≤ linkLerayDim R X σ := by
  rw [linkLerayDim_of_mem (hX h hτ), linkLerayDim_le_iff hτ, ← link_link_sdiff X h]
  exact (isLeray_toNat (link X σ)).link (isLowerSet_link hX σ) _

theorem acyc_link_of_lt (h : (lerayNumber R (link X σ)).toNat < n) : Acyc R (link X σ) n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact (isLeray_toNat (link X σ)).hZero (by omega : _ ≤ m)

/-- If the link of the face `τ` has a cycle with `n` vertices that does not bound, then the
link-Leray dimension of `τ` is at least `n`. -/
theorem le_linkLerayDim_of_not_acyc (hτ : τ ∈ X) (h : ¬ Acyc R (link X τ) n) :
    (n : ℤ) ≤ linkLerayDim R X τ := by
  rw [linkLerayDim_of_mem hτ, Int.ofNat_le]
  by_contra! hlt
  exact h (acyc_link_of_lt hlt)

/-- The reduced homology of the link of `σ` vanishes in all degrees at least `homologyBound R X σ`.
-/
theorem acyc_of_homologyBound_lt (h : homologyBound R X σ < n) : Acyc R (link X σ) n := by
  have hne : {n : ℕ | ∀ j, n ≤ j → Acyc R (link X σ) j}.Nonempty :=
    ⟨(lerayNumber R (link X σ)).toNat + 1, fun j hj => acyc_link_of_lt hj⟩
  exact Nat.sInf_mem hne n (by unfold homologyBound at h; omega)

theorem homologyBound_lt_iff : homologyBound R X σ < n ↔ ∀ j, n ≤ j → Acyc R (link X σ) j := by
  constructor
  · intro h j hj
    exact acyc_of_homologyBound_lt (h.trans_le (by exact_mod_cast hj))
  · intro h
    have := Nat.sInf_le (s := {n : ℕ | ∀ j, n ≤ j → Acyc R (link X σ) j}) h
    unfold homologyBound
    omega

/-- The link-Leray dimension of a face is at least `homologyBound`. -/
theorem homologyBound_le_linkLerayDim (hσ : σ ∈ X) :
    homologyBound R X σ ≤ linkLerayDim R X σ := by
  have h : homologyBound R X σ < ((lerayNumber R (link X σ)).toNat + 1 : ℕ) :=
    homologyBound_lt_iff.2 fun j hj => acyc_link_of_lt hj
  rw [linkLerayDim_of_mem hσ]
  push_cast at h
  omega

omit [Finite α] in
/-- The only face of the link of a maximal face is the empty set. -/
theorem eq_empty_of_mem_link_of_maximal (h : ∀ τ ∈ X, σ ⊆ τ → τ = σ) {s : Finset α}
    (hs : s ∈ link X σ) : s = ∅ := by
  have h1 : s ⊆ σ := by
    have := h _ hs.2 subset_union_right
    rw [← this]; exact subset_union_left
  exact disjoint_self_iff_empty s |>.1 (hs.1.mono_right h1)

/-- The link-Leray dimension of a maximal face is `0`. -/
theorem linkLerayDim_eq_zero_of_maximal (hσ : σ ∈ X) (h : ∀ τ ∈ X, σ ⊆ τ → τ = σ) :
    linkLerayDim R X σ = 0 := by
  refine le_antisymm ((linkLerayDim_le_iff (n := 0) hσ).2 (isLeray_of_card_le fun s hs => ?_))
    (linkLerayDim_nonneg hσ)
  rw [eq_empty_of_mem_link_of_maximal h hs, card_empty]

/-- The link of a maximal face has nonzero homology in the degree `-1`. -/
theorem homologyBound_nonneg_of_maximal [Nontrivial R] (hσ : σ ∈ X)
    (h : ∀ τ ∈ X, σ ⊆ τ → τ = σ) : 0 ≤ homologyBound R X σ := by
  by_contra! hlt
  have hac : Acyc R (link X σ) 0 := acyc_of_homologyBound_lt (by exact_mod_cast hlt)
  obtain ⟨y, hy, hyz⟩ := hac (Finsupp.single ∅ 1) ((supp_iff R).2 fun s hs => by
    have hs : s = ∅ := by
      by_contra hne
      exact hs (Finsupp.single_eq_of_ne hne)
    subst hs
    exact ⟨⟨disjoint_empty_left _, by simpa using hσ⟩, rfl⟩) (by simp [bd_single, bdFace])
  have hy0 : y = 0 := by
    ext s
    by_contra hs
    obtain ⟨h1, h2⟩ := (supp_iff R).1 hy s hs
    rw [eq_empty_of_mem_link_of_maximal h h1] at h2
    simp at h2
  rw [hy0, map_zero] at hyz
  have := DFunLike.congr_fun hyz ∅
  simp at this

/-- **The Leray number and links.** The Leray number of a nonempty complex is the maximum of
`homologyBound` over all faces (G. Kalai, R. Meshulam). -/
theorem isGreatest_homologyBound [Nontrivial R] (hX : IsLowerSet X) (hne : X.Nonempty) :
    IsGreatest (homologyBound R X '' X) ((lerayNumber R X).toNat : ℤ) := by
  have hle : ∀ σ ∈ X, homologyBound R X σ ≤ ((lerayNumber R X).toNat : ℤ) := fun σ hσ =>
    (homologyBound_le_linkLerayDim hσ).trans ((isLeray_toNat X).linkLerayDim_le hX σ)
  refine ⟨?_, by rintro _ ⟨σ, hσ, rfl⟩; exact hle σ hσ⟩
  suffices h : ∃ σ ∈ X, ((lerayNumber R X).toNat : ℤ) ≤ homologyBound R X σ by
    obtain ⟨σ, hσ, h⟩ := h
    exact ⟨σ, hσ, le_antisymm (hle σ hσ) h⟩
  have hfin : X.Finite := Set.toFinite X
  rcases Nat.eq_zero_or_pos (lerayNumber R X).toNat with h0 | h0
  · obtain ⟨σ, hσ⟩ := hfin.exists_maximal hne
    refine ⟨σ, hσ.1, ?_⟩
    rw [h0]
    exact homologyBound_nonneg_of_maximal hσ.1 fun τ hτ h => (hσ.2 hτ h).antisymm h
  · by_contra! hlt
    have hlow : IsLeray R ((lerayNumber R X).toNat - 1) X := by
      refine (isLeray_iff_link hX hfin).2 fun σ hσ i hi => ?_
      exact acyc_of_homologyBound_lt (n := i + 1) (by have := hlt σ hσ; push_cast; omega)
    have h1 := toNat_lerayNumber_le_iff.2 hlow
    omega

variable (R) in
/-- The link-Leray dimension over a domain is at least the one over its field of fractions. -/
theorem linkLerayDim_le_of_isFractionRing [IsDomain R] (K : Type*) [Field K] [Algebra R K]
    [IsFractionRing R K] (X : Set (Finset α)) (W : Finset α) :
    linkLerayDim K X W ≤ linkLerayDim R X W := by
  by_cases h : W ∈ X
  · rw [linkLerayDim_of_mem (R := R) h, linkLerayDim_le_iff h]
    exact (isLeray_toNat (link X W)).of_isFractionRing K
  · rw [linkLerayDim_of_notMem h, linkLerayDim_of_notMem h]

variable (R) in
/-- The vanishing of the homology of a link over a domain implies it over the field of fractions. -/
theorem homologyBound_le_of_isFractionRing [IsDomain R] (K : Type*) [Field K] [Algebra R K]
    [IsFractionRing R K] (X : Set (Finset α)) (σ : Finset α) :
    homologyBound K X σ ≤ homologyBound R X σ := by
  have h : homologyBound K X σ < ((homologyBound R X σ + 1).toNat : ℕ) := by
    refine homologyBound_lt_iff.2 fun j hj => acyc_of_isFractionRing (R := R) ?_
    exact acyc_of_homologyBound_lt (by omega)
  have : -1 ≤ homologyBound R X σ := by unfold homologyBound; omega
  omega

end TopComb.Leray
