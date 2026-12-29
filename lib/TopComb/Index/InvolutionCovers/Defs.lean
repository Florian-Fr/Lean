module

public import Mathlib.Order.Fin.Basic
public import Mathlib.Topology.Separation.Regular
public import TopComb.Index.Basic

/-!
# Covers of a space with an involution: definitions

Let `X` be a space with a continuous involution `τ`, which may have fixed points. For an integer
`n ≥ 0` this module defines fifteen properties of `(X, τ)`, following P. Bacon, *Equivalent
formulations of the Borsuk–Ulam theorem*, Canad. J. Math. 18 (1966), 492–502. For the antipodal map
of the sphere `S^n` each of them is a theorem: the theorems of Borsuk and Ulam and of Lusternik and
Schnirelmann, and results of Fan, Hadwiger, Tucker and Yang. The module
`TopComb.Index.InvolutionCovers.Equivalences` shows that they are equivalent for every normal
space `X`.

The letters are those of the paper.

* Numbers of severed sets that cover `X`: `ClosedSeveredBound` (`C_n`), `OpenSeveredBound` (`O_n`).
  A set `S` is severed (`IsSevered`) if `S = H ∪ τ H` for a set `H`, closed in `S`, that is disjoint
  from `τ H`.
* Points in the intersection of severed sets: `ClosedSeveredIntersection` (`H_n`),
  `OpenSeveredIntersection` (`J_n`).
* Covers by closed sets without antipodal pairs: `NoSmallCover` (`L_n`), `ComplementaryPoint`
  (`A_n`), `AlternatingCover` (`F_n`).
* Closed sets that cover `X` together with their translates: `AlternatingHalfCover` (`P_n`),
  `AlternatingPairs` (`R_n`), `HalfCoverPoint` (`V_n`), `SignedCoverPoint` (`T_n`).
* Iterated halving: `HasHalvings` (`Y_n`).
* Maps: `NoMapToSphere` (`Z_n`), `OddMapsVanish` (`E_n`), `AntipodesIdentified` (`B_n`).

The image of a set `A` under the involution is written as the preimage `τ ⁻¹' A`; the two sets
agree. An antipodal pair is a pair `(x, τ x)`, so `A` contains no antipodal pair if and only if `A`
and `τ ⁻¹' A` are disjoint.
-/

@[expose] public section

open Set

namespace TopComb.InvolutionCovers

variable {X : Type*} [TopologicalSpace X] (τ : X → X) (n : ℕ)

/-! ### Severed sets -/

/-- A set `S` is **severed** if it is the union of a subset `H`, closed in `S`, and its translate `τ
H`, and `H` and `τ H` are disjoint. -/
def IsSevered (S : Set X) : Prop :=
  ∃ H ⊆ S, IsClosed ((↑) ⁻¹' H : Set S) ∧ S = H ∪ τ ⁻¹' H ∧ Disjoint H (τ ⁻¹' H)

/-- `C_n`: `X` cannot be covered by fewer than `n + 1` closed severed sets. -/
def ClosedSeveredBound : Prop :=
  ∀ (r : ℕ) (S : Fin r → Set X), (∀ i, IsClosed (S i) ∧ IsSevered τ (S i)) → ⋃ i, S i = univ →
    n + 1 ≤ r

/-- `O_n`: `X` cannot be covered by fewer than `n + 1` open severed sets. -/
def OpenSeveredBound : Prop :=
  ∀ (r : ℕ) (S : Fin r → Set X), (∀ i, IsOpen (S i) ∧ IsSevered τ (S i)) → ⋃ i, S i = univ →
    n + 1 ≤ r

/-- `H_n`: if a finite collection of closed severed sets covers `X`, then some `n + 1` members of
the collection have a point in common. -/
def ClosedSeveredIntersection : Prop :=
  ∀ 𝒮 : Finset (Set X), (∀ S ∈ 𝒮, IsClosed S ∧ IsSevered τ S) → ⋃₀ (𝒮 : Set (Set X)) = univ →
    ∃ 𝒯 ⊆ 𝒮, 𝒯.card = n + 1 ∧ (⋂₀ (𝒯 : Set (Set X))).Nonempty

/-- `J_n`: if a finite collection of open severed sets covers `X`, then some `n + 1` members of the
collection have a point in common. -/
def OpenSeveredIntersection : Prop :=
  ∀ 𝒮 : Finset (Set X), (∀ S ∈ 𝒮, IsOpen S ∧ IsSevered τ S) → ⋃₀ (𝒮 : Set (Set X)) = univ →
    ∃ 𝒯 ⊆ 𝒮, 𝒯.card = n + 1 ∧ (⋂₀ (𝒯 : Set (Set X))).Nonempty

/-! ### Iterated halving -/

/-- `Y_n` for a subset `A` of `X`, by recursion: `Y_0` says that `A` is nonempty, and `Y_{n+1}` says
that `F ∩ τ F` satisfies `Y_n` for every closed set `F` with `F ∪ τ F = A`. For a closed set `A`
with `τ A = A` this is the property `Y_n` of the subspace `A` (`hasHalvings_image_iff`). -/
def HasHalvings : ℕ → Set X → Prop
  | 0, A => A.Nonempty
  | n + 1, A => ∀ F, IsClosed F → F ∪ τ ⁻¹' F = A → HasHalvings n (F ∩ τ ⁻¹' F)

/-! ### Closed sets without antipodal pairs -/

/-- `L_n`: `X` is not covered by `n + 1` closed sets without antipodal pairs. -/
def NoSmallCover : Prop :=
  ∀ S : Fin (n + 1) → Set X, (∀ i, IsClosed (S i)) → (∀ i, Disjoint (S i) (τ ⁻¹' S i)) →
    ⋃ i, S i ≠ univ

/-- `A_n`: if `X` is covered by `n + 2` closed sets without antipodal pairs, then for every `j`
there is a point `p` in the first `j` sets such that `τ p` lies in the other sets. -/
def ComplementaryPoint : Prop :=
  ∀ S : Fin (n + 2) → Set X, (∀ i, IsClosed (S i)) → ⋃ i, S i = univ →
    (∀ i, Disjoint (S i) (τ ⁻¹' S i)) →
      ∀ j : Fin (n + 1), ∃ p, (∀ i ≤ j.castSucc, p ∈ S i) ∧ ∀ i, j.castSucc < i → τ p ∈ S i

/-- `F_n`: if `X` is covered by closed sets `S_1, …, S_m` without antipodal pairs, then `m ≥ n + 2`
and there are indices `k_0 < … < k_{n+1}` such that the sets `S_{k_0}, τ S_{k_1}, S_{k_2}, …` have a
point in common. -/
def AlternatingCover : Prop :=
  ∀ (m : ℕ) (S : Fin m → Set X), (∀ i, IsClosed (S i)) → ⋃ i, S i = univ →
    (∀ i, Disjoint (S i) (τ ⁻¹' S i)) →
      n + 2 ≤ m ∧ ∃ k : Fin (n + 2) → Fin m, StrictMono k ∧ ∃ x, ∀ i, τ^[i] x ∈ S (k i)

/-- `P_n`: if `S_1, …, S_m` are closed sets without antipodal pairs that cover `X` together with
their translates, then `m ≥ n + 1` and there are indices `k_0 < … < k_n` such that the sets
`S_{k_0}, τ S_{k_1}, S_{k_2}, …` have a point in common. -/
def AlternatingHalfCover : Prop :=
  ∀ (m : ℕ) (S : Fin m → Set X), (∀ i, IsClosed (S i)) → (∀ i, Disjoint (S i) (τ ⁻¹' S i)) →
    ⋃ i, (S i ∪ τ ⁻¹' S i) = univ →
      n + 1 ≤ m ∧ ∃ k : Fin (n + 1) → Fin m, StrictMono k ∧ ∃ x, ∀ i, τ^[i] x ∈ S (k i)

/-- `R_n`: let `S_1, S_{-1}, …, S_m, S_{-m}` be closed sets such that `S_i` and `S_{-i}` are
disjoint and for every point `p` there is an index `i`, positive or negative, with `p ∈ S_i` and `τ
p ∈ S_{-i}`. Then `m ≥ n + 1` and there are indices `k_0 < … < k_n` such that the sets `S_{k_0},
S_{-k_1}, S_{k_2}, …` have a point in common. The sets `S_{-i}` are denoted by `S' i`. -/
def AlternatingPairs : Prop :=
  ∀ (m : ℕ) (S S' : Fin m → Set X), (∀ i, IsClosed (S i)) → (∀ i, IsClosed (S' i)) →
    (∀ i, Disjoint (S i) (S' i)) → (∀ p, ∃ i, p ∈ S i ∧ τ p ∈ S' i ∨ p ∈ S' i ∧ τ p ∈ S i) →
      n + 1 ≤ m ∧ ∃ k : Fin (n + 1) → Fin m, StrictMono k ∧
        ∃ x, ∀ i : Fin (n + 1), (Even (i : ℕ) → x ∈ S (k i)) ∧ (Odd (i : ℕ) → x ∈ S' (k i))

/-- `V_n`: if `n + 1` closed sets without antipodal pairs cover `X` together with their translates,
then they have a point in common. -/
def HalfCoverPoint : Prop :=
  ∀ S : Fin (n + 1) → Set X, (∀ i, IsClosed (S i)) → (∀ i, Disjoint (S i) (τ ⁻¹' S i)) →
    ⋃ i, (S i ∪ τ ⁻¹' S i) = univ → (⋂ i, S i).Nonempty

/-- `T_n`: if `S_1, S_{-1}, …, S_{n+1}, S_{-n-1}` are closed sets without antipodal pairs that cover
`X`, and `S_i` and `S_{-i}` are disjoint, then `S_1, …, S_{n+1}` have a point in common. The sets
`S_{-i}` are denoted by `S' i`. -/
def SignedCoverPoint : Prop :=
  ∀ S S' : Fin (n + 1) → Set X, (∀ i, IsClosed (S i)) → (∀ i, IsClosed (S' i)) →
    (∀ i, Disjoint (S i) (τ ⁻¹' S i)) → (∀ i, Disjoint (S' i) (τ ⁻¹' S' i)) →
      (∀ i, Disjoint (S i) (S' i)) → ⋃ i, (S i ∪ S' i) = univ → (⋂ i, S i).Nonempty

/-! ### Maps -/

/-- `Z_n`: for `n = 0` the space `X` is nonempty, and for `n > 0` there is no continuous map `f`
from `X` to the sphere `S^{n-1}` with `f (τ x) = -f x`. -/
def NoMapToSphere : ℕ → Prop
  | 0 => Nonempty X
  | n + 1 => ¬ IndexLE τ n

/-- `E_n`: every continuous map `f : X → ℝ^n` with `f (τ x) = -f x` has a zero. -/
def OddMapsVanish : Prop :=
  ∀ f : X → EuclideanSpace ℝ (Fin n), Continuous f → (∀ x, f (τ x) = -f x) → ∃ x, f x = 0

/-- `B_n`: for every continuous map `f : X → ℝ^n` there is a point `x` with `f x = f (τ x)`. -/
def AntipodesIdentified : Prop :=
  ∀ f : X → EuclideanSpace ℝ (Fin n), Continuous f → ∃ x, f x = f (τ x)

/-! ### Severed sets that are closed or open -/

variable {τ}

/-- The two parts of a set with a decomposition `S = H ∪ τ H`. -/
theorem IsSevered.preimage_eq (hi : Function.Involutive τ) {S : Set X} (h : IsSevered τ S) :
    τ ⁻¹' S = S := by
  obtain ⟨H, -, -, rfl, -⟩ := h
  rw [preimage_union, ← preimage_comp, hi.comp_self, preimage_id, union_comm]

/-- A closed set is severed if and only if it is the union of two disjoint closed sets that are
exchanged by the involution. -/
theorem isSevered_iff_of_isClosed {S : Set X} (hS : IsClosed S) :
    IsSevered τ S ↔ ∃ H, IsClosed H ∧ S = H ∪ τ ⁻¹' H ∧ Disjoint H (τ ⁻¹' H) := by
  constructor
  · rintro ⟨H, hHS, hH, h, hd⟩
    refine ⟨H, ?_, h, hd⟩
    have h1 := hS.isClosedMap_subtype_val _ hH
    rwa [Subtype.image_preimage_coe, inter_eq_right.2 hHS] at h1
  · rintro ⟨H, hH, rfl, hd⟩
    exact ⟨H, subset_union_left, hH.preimage continuous_subtype_val, rfl, hd⟩

/-- An open set is severed if and only if it is the union of two disjoint open sets that are
exchanged by the involution. -/
theorem isSevered_iff_of_isOpen (hτ : Continuous τ) (hi : Function.Involutive τ) {S : Set X}
    (hS : IsOpen S) :
    IsSevered τ S ↔ ∃ H, IsOpen H ∧ S = H ∪ τ ⁻¹' H ∧ Disjoint H (τ ⁻¹' H) := by
  have hH' (H : Set X) (h : S = H ∪ τ ⁻¹' H) (hd : Disjoint H (τ ⁻¹' H)) :
      ((↑) ⁻¹' H : Set S)ᶜ = (↑) ⁻¹' (τ ⁻¹' H) := by
    ext ⟨x, hx⟩
    simp only [mem_compl_iff, mem_preimage]
    rw [h] at hx
    exact ⟨fun h1 => hx.resolve_left h1, fun h1 h2 => disjoint_left.1 hd h2 h1⟩
  constructor
  · rintro ⟨H, hHS, hH, h, hd⟩
    have h1 : IsOpen (τ ⁻¹' H) := by
      have h2 := hS.isOpenMap_subtype_val _ hH.isOpen_compl
      rwa [hH' H h hd, Subtype.image_preimage_coe,
        inter_eq_right.2 (h ▸ subset_union_right : τ ⁻¹' H ⊆ S)] at h2
    refine ⟨H, ?_, h, hd⟩
    have h2 := h1.preimage hτ
    rwa [← preimage_comp, hi.comp_self, preimage_id] at h2
  · rintro ⟨H, hH, rfl, hd⟩
    refine ⟨H, subset_union_left, ?_, rfl, hd⟩
    rw [← isOpen_compl_iff, hH' H rfl hd]
    exact (hH.preimage hτ).preimage continuous_subtype_val

/-! ### Halvings of subspaces -/

/-- **Iterated halvings of a subspace**: for a closed embedding `j` that commutes with the
involutions, a set `A` and its image have the same halvings. -/
theorem hasHalvings_image_iff {Z : Type*} [TopologicalSpace Z] {σ : Z → Z} {j : Z → X}
    (hi : Function.Involutive τ) (hj : Topology.IsClosedEmbedding j)
    (hjσ : ∀ z, j (σ z) = τ (j z)) {n : ℕ} {A : Set Z} :
    HasHalvings τ n (j '' A) ↔ HasHalvings σ n A := by
  have himg (B : Set Z) : τ ⁻¹' (j '' B) = j '' (σ ⁻¹' B) := by
    ext x
    constructor
    · rintro ⟨b, hb, hbx⟩
      refine ⟨σ b, ?_, by rw [hjσ, hbx, hi]⟩
      have h1 : σ (σ b) = b := hj.injective (by rw [hjσ, hjσ, hi])
      rwa [mem_preimage, h1]
    · rintro ⟨b, hb, rfl⟩
      exact ⟨σ b, hb, hjσ b⟩
  have hinter (F : Set Z) : j '' F ∩ τ ⁻¹' (j '' F) = j '' (F ∩ σ ⁻¹' F) := by
    rw [himg, image_inter hj.injective]
  have hunion (F : Set Z) : j '' F ∪ τ ⁻¹' (j '' F) = j '' (F ∪ σ ⁻¹' F) := by
    rw [himg, image_union]
  induction n generalizing A with
  | zero => exact image_nonempty
  | succ n ih =>
    constructor
    · intro h F hF hFA
      refine ih.1 ?_
      rw [← hinter]
      exact h _ (hj.isClosedMap F hF) (by rw [hunion, hFA])
    · intro h G hG hGA
      have h1 : j '' (j ⁻¹' G) = G := image_preimage_eq_of_subset
        ((subset_union_left.trans hGA.subset).trans (image_subset_range _ _))
      rw [← h1, hinter]
      refine ih.2 (h _ (hG.preimage hj.continuous) (image_injective.2 hj.injective ?_))
      rw [← hunion, h1, hGA]

end TopComb.InvolutionCovers
