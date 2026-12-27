module

public import TopComb.AbstractConvexity.Helly

/-!
# Helly numbers with respect to a hereditary property

Let `P` be a property of finite families of subsets of `X`, for instance "the members have a common
point", "some `m` points meet all members" or "the intersection of the members contains a ray". The
property is hereditary if it passes to subfamilies. A family `𝓑` of sets has Helly number at most
`h` with respect to `P` if a finite subfamily of `𝓑` has property `P` as soon as all its subfamilies
with at most `h` members have it.

* `TopComb.AbstractConvexity.IsHereditary`, `TopComb.AbstractConvexity.HellyBoundFor`,
  `TopComb.AbstractConvexity.hellyNumberFor`: the definitions.
* `TopComb.AbstractConvexity.hellyBoundFor_iff_exists`: the absence of `P` is witnessed by at most
  `h` sets.
* `TopComb.AbstractConvexity.HellyBoundFor.of_card_eq`: for families with at least `h` members it is
  enough to consider the subfamilies with exactly `h` members.
* `TopComb.AbstractConvexity.hellyBoundFor_nonempty_sInter_iff`,
  `TopComb.AbstractConvexity.hellyNumberFor_nonempty_sInter`: for the property "the members have a
  common point" and the convex sets of a convexity space this is the usual Helly number.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Section 1.3.
-/

@[expose] public section

open Finset

namespace TopComb.AbstractConvexity

variable {X : Type*} {P : Finset (Set X) → Prop} {𝓑 : Set (Set X)} {h h' : ℕ}

/-- A property of finite families of sets is hereditary if it passes to subfamilies. -/
def IsHereditary (P : Finset (Set X) → Prop) : Prop := ∀ F G, G ⊆ F → P F → P G

/-- `HellyBoundFor P 𝓑 h`: the Helly number of the family `𝓑` with respect to the property `P` is at
most `h`. If all subfamilies with at most `h` members of a finite subfamily `F` of `𝓑` have the
property `P`, then `F` has it. -/
def HellyBoundFor (P : Finset (Set X) → Prop) (𝓑 : Set (Set X)) (h : ℕ) : Prop :=
  ∀ F : Finset (Set X), (F : Set (Set X)) ⊆ 𝓑 → (∀ G ⊆ F, #G ≤ h → P G) → P F

/-- The Helly number of the family `𝓑` with respect to the property `P`; it is `⊤` if there is no
bound. -/
noncomputable def hellyNumberFor (P : Finset (Set X) → Prop) (𝓑 : Set (Set X)) : ℕ∞ :=
  ⨅ (h : ℕ) (_ : HellyBoundFor P 𝓑 h), (h : ℕ∞)

/-- If the Helly number with respect to `P` is at most `h`, then the absence of `P` for a finite
family is witnessed by at most `h` of its members, and conversely. -/
theorem hellyBoundFor_iff_exists : HellyBoundFor P 𝓑 h ↔
    ∀ F : Finset (Set X), (F : Set (Set X)) ⊆ 𝓑 → ¬ P F → ∃ G ⊆ F, #G ≤ h ∧ ¬ P G := by
  refine forall₂_congr fun F _ => ?_
  rw [← not_imp_not]
  simp only [not_forall, exists_prop]

theorem HellyBoundFor.mono (hB : HellyBoundFor P 𝓑 h) (hle : h ≤ h') : HellyBoundFor P 𝓑 h' :=
  fun F hF H => hB F hF fun G hG hGh => H G hG (hGh.trans hle)

/-- A subfamily of `𝓑` has at most the Helly number of `𝓑`. -/
theorem HellyBoundFor.anti {𝓑' : Set (Set X)} (hB : HellyBoundFor P 𝓑 h) (hle : 𝓑' ⊆ 𝓑) :
    HellyBoundFor P 𝓑' h :=
  fun F hF => hB F (hF.trans hle)

/-- `hellyNumberFor P 𝓑 ≤ h` means that `h` has the Helly property with respect to `P`. -/
theorem hellyNumberFor_le_iff : hellyNumberFor P 𝓑 ≤ h ↔ HellyBoundFor P 𝓑 h := by
  refine ⟨fun hh => ?_, fun hh => iInf₂_le h hh⟩
  by_contra hn
  have h1 : ((h + 1 : ℕ) : ℕ∞) ≤ hellyNumberFor P 𝓑 := le_iInf₂ fun m hm => by
    rw [Nat.cast_le]
    by_contra! hlt
    exact hn (hm.mono (by omega))
  have h2 := h1.trans hh
  rw [Nat.cast_le] at h2
  omega

/-- For a hereditary property and a family with at least `h` members it is enough that the
subfamilies with exactly `h` members have the property. -/
theorem HellyBoundFor.of_card_eq (hB : HellyBoundFor P 𝓑 h) (hP : IsHereditary P)
    {F : Finset (Set X)} (hF : (F : Set (Set X)) ⊆ 𝓑) (hh : h ≤ #F)
    (H : ∀ G ⊆ F, #G = h → P G) : P F := by
  refine hB F hF fun G hG hGh => ?_
  obtain ⟨G', hGG', hG'F, hc⟩ := exists_subsuperset_card_eq hG hGh hh
  exact hP G' G hGG' (H G' hG'F hc)

/-- The property that the members have a common point is hereditary. -/
theorem isHereditary_nonempty_sInter :
    IsHereditary fun F : Finset (Set X) => (⋂₀ (F : Set (Set X))).Nonempty :=
  fun _ _ hGF hF => hF.mono (Set.sInter_subset_sInter (coe_subset.2 hGF))

/-- For the property that the members have a common point and the convex sets of a convexity space,
`HellyBoundFor` is the usual bound for the Helly number. -/
theorem hellyBoundFor_nonempty_sInter_iff {C : Convex.ClosureSpace X} :
    HellyBoundFor (fun F => (⋂₀ (F : Set (Set X))).Nonempty) {A | A ∈ C.sets} h ↔
      HellyBound C h :=
  Iff.rfl

/-- For the property that the members have a common point, the Helly number of the convex sets of a
convexity space is the usual one. -/
theorem hellyNumberFor_nonempty_sInter {C : Convex.ClosureSpace X} :
    hellyNumberFor (fun F => (⋂₀ (F : Set (Set X))).Nonempty) {A | A ∈ C.sets} = hellyNumber C :=
  rfl

end TopComb.AbstractConvexity
