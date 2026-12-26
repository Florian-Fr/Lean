module

public import Mathlib.Analysis.Convex.Contractible
public import TopComb.Arrangement.Salvetti.FacePoset

/-!
# Complements of affine subspace arrangements and their strata by leading signs

Let `A i`, for `i` in a finite set, be affine subspaces of a real vector space `V`, given as the
sets of common zeros of families of affine forms `F k i`, where `k` runs through a finite linearly
ordered set `κ`. At a point `x` of the complement `M` of the subspaces, for every `i` there is a
first index `k` with `F k i x ≠ 0`. The *leading signs* of `x` are these indices with the signs of
the numbers `F k i x`. The points with the same leading signs form a stratum of `M`.

The strata are partially ordered: a stratum gets larger if the first index is replaced by a smaller
one, with an arbitrary sign. This is the stratification of A. Björner and G. M. Ziegler. The main
result is that **the order complex of the poset of the strata is homotopy equivalent to the
complement** (`AffineArrangement.nonempty_homotopyEquiv_leadingStratum`).

For the proof consider the hyperplane arrangement of all forms `F k i`. Its faces in `M` form an
upper set `T` in the poset of all faces, and `Δ(T) ≃ M` by
`TopComb.AffineArrangement.nonempty_homotopyEquiv_of_isUpperSet`. The map from the faces to the
strata has contractible fibers, since the union of the strata above a given one is star-shaped.

## Main definitions

* `AffineArrangement.subspaceComplement F`: the complement `M`;
* `AffineArrangement.leadingSigns F x`: the leading signs of a point;
* `AffineArrangement.LeadingStratum F`: the poset of the strata of `M`.

## References

* A. Björner, G. M. Ziegler, *Combinatorial stratification of complex arrangements*, J. Amer. Math.
  Soc. 5 (1992), 105–149.
* M. Salvetti, *Topology of the complement of real hyperplanes in ℂ^N*, Invent. Math. 88 (1987),
  603–618.
-/

@[expose] public section

open Module Set TauCeti.AbstractSimplicialComplex
open scoped ContinuousMap TopComb.SignVector

namespace TopComb.AffineArrangement

section Leading

variable {κ : Type*} [LinearOrder κ]

open scoped Classical in
/-- The leading term of a family of signs: the first sign that is not zero remains, and all other
signs are replaced by zero. -/
noncomputable def leading (s : κ → SignType) : κ → SignType :=
  fun k => if ∃ j < k, s j ≠ 0 then 0 else s k

/-- The order of the leading terms: `s` is below `t` if they are equal, or if the first nonzero
entry of `t` comes before the first nonzero entry of `s`. The definition makes sense for all
families of signs. -/
def LeadingLE (s t : κ → SignType) : Prop := ∀ k, s k ≠ 0 → t k = s k ∨ ∃ j < k, t j ≠ 0

variable {s t r : κ → SignType} {k : κ}

theorem leading_of_forall (h : ∀ j < k, s j = 0) : leading s k = s k :=
  ite_eq_right fun ⟨j, hj, h'⟩ => h' (h j hj)

theorem leading_ne_zero_iff : leading s k ≠ 0 ↔ s k ≠ 0 ∧ ∀ j < k, s j = 0 := by
  unfold leading
  split_ifs with h
  · obtain ⟨j, hj, h⟩ := h
    simpa using fun _ => ⟨j, hj, h⟩
  · push Not at h
    exact ⟨fun h' => ⟨h', h⟩, fun h' => h'.1⟩

variable [Finite κ]

theorem exists_leading_ne_zero (h : s k ≠ 0) : ∃ j ≤ k, leading s j ≠ 0 := by
  obtain ⟨j, hj, hmin⟩ := (Set.toFinite {j | s j ≠ 0}).exists_le_minimal h
  refine ⟨j, hj, leading_ne_zero_iff.2 ⟨hmin.1, fun l hl => ?_⟩⟩
  by_contra h'
  exact hl.not_ge (hmin.2 h' hl.le)

omit [Finite κ] in
theorem leadingLE_refl (s : κ → SignType) : LeadingLE s s := fun _ _ => Or.inl rfl

omit [Finite κ] in
theorem LeadingLE.trans (h : LeadingLE s t) (h' : LeadingLE t r) : LeadingLE s r := by
  intro k hk
  rcases h k hk with h1 | ⟨j, hj, h1⟩
  · rcases h' k (h1 ▸ hk) with h2 | h2
    exacts [Or.inl (h2.trans h1), Or.inr h2]
  · rcases h' j h1 with h2 | ⟨l, hl, h2⟩
    exacts [Or.inr ⟨j, hj, h2 ▸ h1⟩, Or.inr ⟨l, hl.trans hj, h2⟩]

omit [Finite κ] in
/-- Leading terms with the same place in the order are equal. -/
theorem LeadingLE.antisymm (h : LeadingLE (leading s) (leading t))
    (h' : LeadingLE (leading t) (leading s)) : leading s = leading t := by
  have key : ∀ {s t : κ → SignType}, LeadingLE (leading s) (leading t) →
      LeadingLE (leading t) (leading s) → ∀ k, leading s k ≠ 0 → leading t k = leading s k := by
    intro s t h h' k hk
    refine (h k hk).resolve_right ?_
    rintro ⟨j, hj, h1⟩
    have h2 := (leading_ne_zero_iff.1 hk).2
    rcases h' j h1 with h3 | ⟨l, hl, h3⟩
    · exact (leading_ne_zero_iff.1 (h3 ▸ h1 : leading s j ≠ 0)).1 (h2 j hj)
    · exact (leading_ne_zero_iff.1 h3).1 (h2 l (hl.trans hj))
  funext k
  by_cases hk : leading s k = 0
  · by_contra h1
    exact h1 (key h' h k fun h2 => h1 (hk.trans h2.symm))
  · exact (key h h' k hk).symm

theorem leadingLE_leading_right : LeadingLE s (leading t) ↔ LeadingLE s t := by
  refine forall₂_congr fun k _ => ?_
  constructor
  · rintro (h | ⟨j, hj, h⟩)
    · by_cases h1 : ∃ j < k, t j ≠ 0
      · exact Or.inr h1
      · exact Or.inl ((leading_of_forall (by simpa using h1)).symm.trans h)
    · exact Or.inr ⟨j, hj, (leading_ne_zero_iff.1 h).1⟩
  · rintro (h | ⟨j, hj, h⟩)
    · by_cases h1 : ∃ j < k, t j ≠ 0
      · obtain ⟨j, hj, h1⟩ := h1
        obtain ⟨l, hl, h2⟩ := exists_leading_ne_zero h1
        exact Or.inr ⟨l, hl.trans_lt hj, h2⟩
      · exact Or.inl ((leading_of_forall (by simpa using h1)).trans h)
    · obtain ⟨l, hl, h2⟩ := exists_leading_ne_zero h
      exact Or.inr ⟨l, hl.trans_lt hj, h2⟩

omit [Finite κ] in
/-- Families of signs in the conformal order have leading terms in the same order. -/
theorem leadingLE_leading_of_conforms (h : ∀ k, s k ≠ 0 → s k = t k) : LeadingLE (leading s) t :=
  fun k hk => Or.inl ((h k (leading_ne_zero_iff.1 hk).1).symm.trans
    (leading_of_forall (leading_ne_zero_iff.1 hk).2).symm)

end Leading

section Strata

variable {ι κ K V : Type*} [LinearOrder κ] [Field K] [AddCommGroup V] [Module K V]

/-- **The complement of an affine subspace arrangement.** The subspaces are given by the common
zeros of the forms `F k i` for fixed `i`. -/
def subspaceComplement (F : κ → ι → V →ᵃ[K] K) : Set V := {x | ∀ i, ∃ k, F k i x ≠ 0}

variable [LinearOrder K]

/-- **The leading signs** of a point: for every `i` the sign of the first form `F k i` that does not
vanish, at the place `k`, and zeros at all other places. -/
noncomputable def leadingSigns (F : κ → ι → V →ᵃ[K] K) (x : V) (i : ι) : κ → SignType :=
  leading fun k => SignType.sign (F k i x)

/-- **The poset of the strata** of the complement of an affine subspace arrangement, by leading
signs. -/
structure LeadingStratum (F : κ → ι → V →ᵃ[K] K) where
  /-- The leading signs of the points of the stratum. -/
  signs : ι → κ → SignType
  /-- The stratum has a point. -/
  mem : ∃ x ∈ subspaceComplement F, leadingSigns F x = signs

variable {F : κ → ι → V →ᵃ[K] K}

@[ext] theorem LeadingStratum.ext {p q : LeadingStratum F} (h : p.signs = q.signs) : p = q := by
  cases p
  cases q
  congr

/-- The stratum of a point of the complement. -/
noncomputable def LeadingStratum.of (x : V) (hx : x ∈ subspaceComplement F) : LeadingStratum F :=
  ⟨leadingSigns F x, x, hx, rfl⟩

variable [Finite κ]

instance : PartialOrder (LeadingStratum F) where
  le p q := ∀ i, LeadingLE (p.signs i) (q.signs i)
  le_refl p i := leadingLE_refl _
  le_trans _ _ _ h h' i := (h i).trans (h' i)
  le_antisymm p q h h' := LeadingStratum.ext <| funext fun i => by
    obtain ⟨x, -, hx⟩ := p.mem
    obtain ⟨y, -, hy⟩ := q.mem
    have h1 := h i
    have h2 := h' i
    rw [← hx, ← hy] at h1 h2 ⊢
    exact h1.antisymm h2

omit [Finite κ] in
theorem LeadingStratum.le_iff {p q : LeadingStratum F} :
    p ≤ q ↔ ∀ i, LeadingLE (p.signs i) (q.signs i) := Iff.rfl

instance [Finite ι] : Finite (LeadingStratum F) :=
  Finite.of_injective LeadingStratum.signs fun _ _ => LeadingStratum.ext

end Strata

section Topology

variable {ι κ V : Type*} [LinearOrder κ] [Finite κ] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {F : κ → ι → V →ᵃ[ℝ] ℝ}

/-- The union of the strata above the stratum of `x₀` is star-shaped with respect to `x₀`. -/
theorem starConvex_leadingLE (x₀ : V) :
    StarConvex ℝ x₀
      {x | ∀ i, LeadingLE (leadingSigns F x₀ i) fun k => SignType.sign (F k i x)} := by
  rw [starConvex_iff_forall_pos]
  · intro x hx a b ha hb hab i k hk
    obtain ⟨h1, h2⟩ := leading_ne_zero_iff.1 hk
    have hval : ∀ j, F j i (a • x₀ + b • x) = F j i x₀ + b * (F j i x - F j i x₀) := fun j => by
      rw [← linear_sub, ← map_add_smul]
      congr 1
      rw [eq_sub_of_add_eq hab]
      module
    rcases hx i k hk with h3 | ⟨j, hj, h3⟩
    · left
      have h4 : leadingSigns F x₀ i k = SignType.sign (F k i x₀) := leading_of_forall h2
      rw [h4] at h3 ⊢
      beta_reduce at h3 ⊢
      rw [hval]
      exact sign_add_mul_sub h3.symm hb.le (by linarith)
    · right
      refine ⟨j, hj, ?_⟩
      have h4 : F j i x₀ = 0 := sign_eq_zero_iff.1 (h2 j hj)
      beta_reduce at h3 ⊢
      rw [hval, h4, zero_add, sub_zero, sign_mul, sign_pos hb, one_mul]
      exact h3
  · intro i
    exact (leadingLE_leading_right (s := leadingSigns F x₀ i)).1 (leadingLE_refl _)

variable [Finite ι] [FiniteDimensional ℝ V]

/-- **The complement of an affine subspace arrangement is homotopy equivalent to the order complex
of the poset of its strata by leading signs** (A. Björner and G. M. Ziegler, *Combinatorial
stratification of complex arrangements*, 1992, for the strata that are defined by flags). The
subspaces `A i` are given by finite families of affine forms `F k i`, and for every `i` the order of
the forms gives a flag of subspaces above `A i`. -/
theorem nonempty_homotopyEquiv_leadingStratum (F : κ → ι → V →ᵃ[ℝ] ℝ) :
    Nonempty ((orderComplex (LeadingStratum F)).Realization ≃ₕ subspaceComplement F) := by
  classical
  -- The arrangement of all forms, and its faces in the complement.
  let Φ : κ × ι → V →ᵃ[ℝ] ℝ := fun p => F p.1 p.2
  let T : Set (Face Φ) := {σ | ∀ i, ∃ k, σ.signs (k, i) ≠ 0}
  have hT : IsUpperSet T := fun σ τ h hσ i => by
    obtain ⟨k, hk⟩ := hσ i
    exact ⟨k, h (k, i) hk ▸ hk⟩
  have hTM : ∀ x, faceOf Φ x ∈ T ↔ x ∈ subspaceComplement F := fun x =>
    forall_congr' fun i => exists_congr fun k => not_congr sign_eq_zero_iff
  obtain ⟨e⟩ := nonempty_homotopyEquiv_of_isUpperSet hT
  -- The map to the strata.
  let g : T →o LeadingStratum F :=
    { toFun := fun σ => ⟨fun i => leading fun k => σ.1.signs (k, i), by
        obtain ⟨⟨_, x, rfl⟩, hσ⟩ := σ
        exact ⟨x, (hTM x).1 hσ, rfl⟩⟩
      monotone' := fun σ τ h i => leadingLE_leading_right.2
        (leadingLE_leading_of_conforms fun k hk => h (k, i) hk) }
  obtain ⟨e', -⟩ := Nerve.exists_homotopyEquiv_orderComplexMap_of_ge g fun p => by
    obtain ⟨_, x₀, hx₀, rfl⟩ := p
    let T' : Set (Face Φ) :=
      {σ | ∀ i, LeadingLE (leadingSigns F x₀ i) fun k => σ.signs (k, i)}
    have hT' : IsUpperSet T' := fun σ τ h hσ i k hk => by
      rcases hσ i k hk with h1 | ⟨j, hj, h1⟩
      · exact Or.inl ((h (k, i) (h1.trans_ne hk)).symm.trans h1)
      · exact Or.inr ⟨j, hj, (h (j, i) h1).symm.trans_ne h1⟩
    have hsub : T' ⊆ T := fun σ hσ i => by
      obtain ⟨k, hk⟩ := hx₀ i
      obtain ⟨j, -, hj⟩ := exists_leading_ne_zero (s := fun k => SignType.sign (F k i x₀))
        (fun h => hk (sign_eq_zero_iff.1 h))
      rcases hσ i j hj with h1 | ⟨l, -, h1⟩
      exacts [⟨j, h1.trans_ne hj⟩, ⟨l, h1⟩]
    have hc := contractibleSpace_orderComplex_of_isUpperSet hT'
      ((starConvex_leadingLE (F := F) x₀).contractibleSpace ⟨x₀, fun i =>
        (leadingLE_leading_right (s := leadingSigns F x₀ i)).1 (leadingLE_refl _)⟩)
    have hle : ∀ σ : T, ⟨leadingSigns F x₀, x₀, hx₀, rfl⟩ ≤ g σ ↔ σ.1 ∈ T' := fun σ =>
      forall_congr' fun i => leadingLE_leading_right
    let i : T' ≃o {σ : T // ⟨leadingSigns F x₀, x₀, hx₀, rfl⟩ ≤ g σ} :=
      { toFun := fun σ => ⟨⟨σ.1, hsub σ.2⟩, (hle _).2 σ.2⟩
        invFun := fun σ => ⟨σ.1.1, (hle _).1 σ.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_rel_iff' := Iff.rfl }
    exact (Nerve.orderComplexHomeomorphOfOrderIso i).symm.contractibleSpace
  have h : {x | faceOf Φ x ∈ T} = subspaceComplement F := Set.ext hTM
  exact ⟨e'.symm.trans (e.trans (Homeomorph.setCongr h).toHomotopyEquiv)⟩

end Topology

end TopComb.AffineArrangement
