module

public import TopComb.CohenMacaulay.Basic
public import TopComb.Evasive.Decomposable

/-!
# Recursive and local definitions in terms of the dimension

The classes of constructible and of Cohen–Macaulay complexes are often defined with the dimension of
complexes, where the complex without vertices has dimension `-1`. This module describes the
predicates `TopComb.IsConstructible`, `TopComb.IsCohenMacaulay` and
`TopComb.IsHomotopyCohenMacaulay` in these terms, as in 11.2 and 11.5 of A. Björner, *Topological
methods*, Handbook of Combinatorics (1995).

* `TopComb.ComplexClasses.HasDimension`: the dimension as an integer, the greatest dimension of a
  face, where the empty face has dimension `-1`;
* `TopComb.ComplexClasses.exists_isConstructible_iff`: the constructible complexes form the least
  class that contains all simplices and is closed under unions `Y ∪ Z` with
  `dim Y = dim Z = 1 + dim (Y ∩ Z)`;
* `TopComb.ComplexClasses.isCohenMacaulay_iff_hasDimension`,
  `TopComb.ComplexClasses.isHomotopyCohenMacaulay_iff_hasDimension`: the conditions on the links.
-/

@[expose] public section

open Finset PreAbstractSimplicialComplex TauCeti TopologicalSpace

namespace TopComb.ComplexClasses

variable {ι : Type*} {K : PreAbstractSimplicialComplex ι} {d e : ℤ}

/-- `K` has dimension `d`: this is the greatest dimension of a face of `K`, where the empty face is
counted and has dimension `-1`. -/
def HasDimension (K : PreAbstractSimplicialComplex ι) (d : ℤ) : Prop :=
  IsGreatest {m : ℤ | ∃ σ ∈ augFaces K, m = σ.card - 1} d

theorem HasDimension.unique (h : HasDimension K d) (h' : HasDimension K e) : d = e :=
  IsGreatest.unique h h'

/-- The complexes of dimension `-1` are the complexes without vertices. -/
theorem hasDimension_neg_one_iff : HasDimension K (-1) ↔ K = ⊥ := by
  constructor
  · refine fun h => eq_bot_iff.2 fun σ hσ => ?_
    have h₁ := h.2 ⟨σ, .inr hσ, rfl⟩
    have h₂ := card_pos.2 (K.isRelLowerSet_faces hσ).1
    omega
  · rintro rfl
    refine ⟨⟨∅, empty_mem_augFaces, by simp⟩, ?_⟩
    rintro m ⟨σ, hσ, rfl⟩
    rcases mem_augFaces.1 hσ with rfl | hσ
    · simp
    · exact absurd hσ notMem_bot

/-- For natural numbers `HasDimension` agrees with the dimension of simplicial complexes. -/
theorem hasDimension_natCast_iff {n : ℕ} : HasDimension K n ↔ dimension K = n := by
  constructor
  · rintro ⟨⟨σ, hσ, hn⟩, h⟩
    have hσK : σ ∈ K := (mem_augFaces.1 hσ).resolve_left (by rintro rfl; simp at hn)
    refine le_antisymm (dimension_le_iff.2 fun τ hτ => ?_) ?_
    · have := h ⟨τ, .inr hτ, rfl⟩
      exact_mod_cast (by omega : τ.card - 1 ≤ n)
    · have := le_dimension hσK
      rwa [show σ.card - 1 = n by omega] at this
  · intro h
    obtain ⟨σ, hσ, hcard⟩ := exists_face_card_eq_of_dimension_eq h
    refine ⟨⟨σ, .inr hσ, by omega⟩, ?_⟩
    rintro m ⟨τ, hτ, rfl⟩
    rcases mem_augFaces.1 hτ with rfl | hτ
    · simp
    · have := le_dimension hτ
      rw [h] at this
      have : τ.card - 1 ≤ n := by exact_mod_cast this
      omega

/-- Every complex whose faces have bounded cardinality has a dimension, which is at least `-1`. -/
theorem exists_hasDimension {n : ℕ} (hn : ∀ σ ∈ K, σ.card ≤ n) :
    ∃ m : ℕ, HasDimension K (m - 1) := by
  classical
  have hP : ∃ m, ∀ σ ∈ augFaces K, σ.card ≤ m := ⟨n, fun σ hσ => by
    rcases mem_augFaces.1 hσ with rfl | hσ
    · simp
    · exact hn σ hσ⟩
  refine ⟨Nat.find hP, ?_, ?_⟩
  · by_contra hcon
    have h0 : Nat.find hP ≠ 0 := fun h0 => hcon ⟨∅, empty_mem_augFaces, by simp [h0]⟩
    refine Nat.find_min hP (Nat.sub_one_lt h0) fun σ hσ => ?_
    have h₁ := Nat.find_spec hP σ hσ
    have h₂ : σ.card ≠ Nat.find hP := fun h => hcon ⟨σ, hσ, by rw [h]⟩
    omega
  · rintro m ⟨σ, hσ, rfl⟩
    have := Nat.find_spec hP σ hσ
    omega

/-! ### Constructible complexes -/

/-- A constructible complex with the parameter `n` has dimension `n - 1`. -/
theorem _root_.TopComb.IsConstructible.hasDimension {n : ℕ} (h : IsConstructible K n) :
    HasDimension K (n - 1) := by
  refine ⟨?_, ?_⟩
  · rcases n with _ | n
    · exact ⟨∅, empty_mem_augFaces, by simp⟩
    · obtain ⟨σ, hσ, -⟩ := IsConcreteLE.exists_of_lt (bot_lt_iff_ne_bot.2 h.ne_bot)
      obtain ⟨τ, hτ, -, hcard⟩ := h.exists_card_eq σ hσ
      exact ⟨τ, .inr hτ, by rw [hcard]⟩
  · rintro m ⟨σ, hσ, rfl⟩
    rcases mem_augFaces.1 hσ with rfl | hσ
    · simp; omega
    · obtain ⟨τ, -, hsub, hτ⟩ := h.exists_card_eq σ hσ
      have := card_le_card hsub
      omega

/-- **The recursive definition of constructible complexes.** The constructible complexes form the
least class of complexes that contains all simplices, including the complex without vertices, and
that contains `Y ∪ Z` whenever it contains `Y`, `Z` and `Y ∩ Z` and
`dim Y = dim Z = 1 + dim (Y ∩ Z)`. -/
theorem exists_isConstructible_iff : (∃ n, IsConstructible K n) ↔
    ∀ P : PreAbstractSimplicialComplex ι → Prop, (∀ V : Finset ι, P (simplex V)) →
      (∀ Y Z d, P Y → P Z → P (Y ⊓ Z) → HasDimension Y (1 + d) → HasDimension Z (1 + d) →
        HasDimension (Y ⊓ Z) d → P (Y ⊔ Z)) → P K := by
  constructor
  · rintro ⟨n, h⟩ P h₁ h₂
    induction h with
    | simplex V => exact h₁ V
    | @sup Y Z n hY hZ hYZ ihY ihZ ihYZ =>
      refine h₂ Y Z (n - 1) ihY ihZ ihYZ ?_ ?_ hYZ.hasDimension
      · convert hY.hasDimension using 1
        push_cast
        ring
      · convert hZ.hasDimension using 1
        push_cast
        ring
  · refine fun h => h (fun K => ∃ n, IsConstructible K n) (fun V => ⟨_, .simplex V⟩) ?_
    rintro Y Z d ⟨a, hY⟩ ⟨b, hZ⟩ ⟨c, hYZ⟩ hYd hZd hd
    have ha := hY.hasDimension.unique hYd
    have hb := hZ.hasDimension.unique hZd
    have hc := hYZ.hasDimension.unique hd
    obtain rfl : a = c + 1 := by omega
    obtain rfl : b = c + 1 := by omega
    exact ⟨_, hY.sup hZ hYZ⟩

/-! ### Cohen–Macaulay complexes -/

variable [DecidableEq ι] {R : Type*} [CommRing R]

/-- **Cohen–Macaulay complexes in terms of the dimension.** A complex `K` of finite dimension is
Cohen–Macaulay over `R` if and only if for every face `σ`, including the empty face, the reduced
homology of `link K σ` over `R` vanishes in all degrees `i < dim (link K σ)`. -/
theorem isCohenMacaulay_iff_hasDimension {m : ℕ} (hm : ∀ σ ∈ K, σ.card ≤ m) :
    IsCohenMacaulay R K ↔ ∀ σ ∈ augFaces K, ∀ n : ℕ, HasDimension (link K σ) (n - 1) →
      IsAcyclicBelow R (link K σ) n := by
  refine forall₂_congr fun σ hσ => ⟨fun h n hn => ?_, fun h τ hτ => ?_⟩
  · obtain ⟨τ, hτ, hcard⟩ := hn.1
    obtain rfl : n = τ.card := by omega
    rcases mem_augFaces.1 hτ with rfl | hτ
    · exact fun _ j hj => absurd hj (Nat.not_lt_zero j)
    · exact h τ hτ
  · obtain ⟨n, hn⟩ := exists_hasDimension fun ρ hρ => hm ρ (mem_link.1 hρ).1
    have := hn.2 ⟨τ, .inr hτ, rfl⟩
    exact (h n hn).mono (by omega)

/-- **Homotopy Cohen–Macaulay complexes in terms of the dimension.** A complex `K` of finite
dimension is homotopy Cohen–Macaulay if and only if for every face `σ`, including the empty face,
`link K σ` is `(d - 1)`-connected, where `d` is the dimension of `link K σ`; for links without
vertices there is no condition. -/
theorem isHomotopyCohenMacaulay_iff_hasDimension {m : ℕ} (hm : ∀ σ ∈ K, σ.card ≤ m) :
    IsHomotopyCohenMacaulay K ↔ ∀ σ ∈ augFaces K, ∀ d : ℕ, HasDimension (link K σ) d →
      IsConnBelow d (Nerve.Poly (link K σ)) := by
  refine forall₂_congr fun σ hσ => ⟨fun h d hd => ?_, fun h τ hτ => ?_⟩
  · obtain ⟨τ, hτ, hcard⟩ := hd.1
    have hτ' : τ ∈ link K σ :=
      (mem_augFaces.1 hτ).resolve_left (by rintro rfl; simp at hcard)
    have := h τ hτ'
    rwa [show τ.card - 1 = d by omega] at this
  · obtain ⟨n, hn⟩ := exists_hasDimension fun ρ hρ => hm ρ (mem_link.1 hρ).1
    have h₁ := hn.2 ⟨τ, .inr hτ, rfl⟩
    have h₂ := card_pos.2 ((link K σ).isRelLowerSet_faces hτ).1
    refine (h (n - 1) ?_).mono (by omega)
    rwa [Nat.cast_sub (by omega)]

end TopComb.ComplexClasses
