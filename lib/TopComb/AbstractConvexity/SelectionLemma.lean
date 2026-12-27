module

public import Mathlib.Data.Fintype.Sum
public import TopComb.AbstractConvexity.PartitionNumber
public import TopComb.Piercing.FractionalHellyProperty
public import TopComb.Piercing.SelectionToNets

/-!
# A selection lemma for convexity spaces

Let `C` be a convexity space whose convex sets have a fractional Helly property for `m`-tuples, and
let any `a` points be divisible into `m` parts whose hulls have a common point. Then for every
family of `n ≥ a` points some point lies in a fixed fraction of the hulls of `a` of the points.

* `TopComb.AbstractConvexity.exists_eq_and_card_fiber_eq`: a map from a set of at most `a` elements
  to `Fin m` extends to a set of `m a` elements such that all fibers have `a` elements.
* `TopComb.AbstractConvexity.PartitionBound.exists_disjoint_family`: any `m a` points can be divided
  into `m` sets of `a` points whose hulls have a common point.
* `TopComb.AbstractConvexity.PartitionBound.hasSelection`: **the selection lemma**.

Every set of `m a` of the points gives `m` of the sets of `a` points with intersecting hulls, and it
is their union. So a fraction of at least `(m a)^(-m a)` of the `m`-tuples of hulls have a common
point, and the fractional Helly property gives a point in a fixed fraction of the hulls.

## References

* A. F. Holmsen, D.-G. Lee, *Radon numbers and the fractional Helly theorem*, arXiv:1903.01068.
* N. Alon, G. Kalai, J. Matoušek, R. Meshulam, *Transversal numbers for hypergraphs arising in
  geometry*, Adv. in Appl. Math. 29 (2002), 79–101.
-/

@[expose] public section

open Finset
open TopComb.Piercing

namespace TopComb.AbstractConvexity

variable {X ι : Type*} {C : Convex.ClosureSpace X} {m a : ℕ}

/-- A map from a set `t` of at most `a` elements to `Fin m` extends to a superset `U` of `m a`
elements such that all fibers have exactly `a` elements. -/
theorem exists_eq_and_card_fiber_eq [DecidableEq ι] {t U : Finset ι} (htU : t ⊆ U) (ht : #t ≤ a)
    (hU : #U = m * a) (π : ι → Fin m) :
    ∃ ρ : ι → Fin m, (∀ i ∈ t, ρ i = π i) ∧ ∀ j, #{i ∈ U | ρ i = j} = a := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · obtain rfl : U = ∅ := card_eq_zero.1 hU
    exact ⟨π, fun _ _ => rfl, fun j => by simp⟩
  let e := t.equivFin
  -- the elements of `t` go to different places of the second coordinate
  let f : U → Fin m × Fin a := fun i =>
    (π i, if hi : (i : ι) ∈ t then ⟨e ⟨i, hi⟩, (e ⟨i, hi⟩).2.trans_le ht⟩ else ⟨0, ha⟩)
  obtain ⟨g, hg⟩ := Finset.exists_equiv_extend_of_card_eq (α := U)
    (t := (univ : Finset (Fin m × Fin a))) (by simp [hU]) (s := {i : U | (i : ι) ∈ t}) (f := f)
    (subset_univ _) (by
      intro i hi i' hi' h
      have h1 := congrArg (fun p => (p.2 : ℕ)) h
      have hi : (i : ι) ∈ t := by simpa using hi
      have hi' : (i' : ι) ∈ t := by simpa using hi'
      simp only [f, dite_eq_left hi, dite_eq_left hi'] at h1
      have h2 := e.injective (Fin.ext h1)
      exact Subtype.ext (congrArg (fun p : t => (p : ι)) h2))
  refine ⟨fun i => if hi : i ∈ U then (g ⟨i, hi⟩).1.1 else π i, fun i hi => ?_, fun j => ?_⟩
  · simp only [dite_eq_left (htU hi)]
    rw [hg ⟨i, htU hi⟩ (by simpa using hi)]
  · refine Eq.trans (card_bij (fun k _ => ((g.symm ⟨(j, k), mem_univ _⟩ : U) : ι)) (fun k _ => ?_)
      (fun k _ k' _ h => ?_) fun i hi => ?_).symm (card_fin a)
    · simp
    · simpa using g.symm.injective (Subtype.ext h)
    · obtain ⟨hiU, hij⟩ := mem_filter.1 hi
      simp only [dite_eq_left hiU] at hij
      refine ⟨(g ⟨i, hiU⟩).1.2, mem_univ _, ?_⟩
      have h1 : (⟨(j, (g ⟨i, hiU⟩).1.2), mem_univ _⟩ : (univ : Finset (Fin m × Fin a))) =
          g ⟨i, hiU⟩ := Subtype.ext (Prod.ext hij.symm rfl)
      rw [h1, Equiv.symm_apply_apply]

/-- If any `a` points can be divided into `m ≥ 1` parts whose hulls have a common point, then any
`m a` points can be divided into `m` sets of `a` points whose hulls have a common point. -/
theorem PartitionBound.exists_disjoint_family [DecidableEq ι] (h : PartitionBound C m a)
    (hm : 0 < m) (v : ι → X) {U : Finset ι} (hU : #U = m * a) :
    ∃ s : Finset (Finset ι), #s = m ∧ (∀ S ∈ s, #S = a) ∧ s.biUnion id = U ∧
      (⋂ S ∈ s, C.hull (v '' (S : Set ι))).Nonempty := by
  have ha : 0 < a := h.pos hm
  obtain ⟨t, htU, ht⟩ := exists_subset_card_eq (s := U) (n := a)
    (by rw [hU]; exact Nat.le_mul_of_pos_left a hm)
  obtain ⟨π, z, hz⟩ := h.exists_of_le_card hm ht.ge v
  obtain ⟨ρ, hρπ, hρ⟩ := exists_eq_and_card_fiber_eq htU ht.le hU π
  have hinj : Function.Injective fun j => ({i ∈ U | ρ i = j} : Finset ι) := by
    intro j j' hjj
    obtain ⟨i, hi⟩ := card_pos.1 ((hρ j).symm ▸ ha)
    have hi' := hi
    rw [show ({i ∈ U | ρ i = j} : Finset ι) = {i ∈ U | ρ i = j'} from hjj] at hi'
    exact (mem_filter.1 hi).2.symm.trans (mem_filter.1 hi').2
  refine ⟨univ.image fun j => {i ∈ U | ρ i = j}, ?_, ?_, ?_, z, ?_⟩
  · rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
  · intro S hS
    obtain ⟨j, -, rfl⟩ := mem_image.1 hS
    exact hρ j
  · ext i
    simp
  · refine Set.mem_iInter₂.2 fun S hS => ?_
    obtain ⟨j, -, rfl⟩ := mem_image.1 hS
    refine C.hull_mono (Set.image_mono fun i hi => ?_) (hz j)
    have hi : i ∈ t ∧ π i = j := hi
    simp [htU hi.1, hρπ i hi.1, hi.2]

/-- **The selection lemma for convexity spaces.** Suppose that any `a` points can be divided into
`m ≥ 1` parts whose hulls have a common point, and that the convex sets have the fractional Helly
property `FH(m, (m a)^(-m a), β)`. Then for every family of `n ≥ a` points some point lies in the
hulls of at least `min β (1 / C(m a, a)) C(n, a)` of the subfamilies of `a` points. This is the case
of convexity spaces of a theorem of N. Alon, G. Kalai, J. Matoušek and R. Meshulam. -/
theorem PartitionBound.hasSelection (h : PartitionBound C m a) (hm : 0 < m) {β : ℝ}
    (hF : HasFractionalHelly C.sets m (1 / ((m * a : ℕ) : ℝ) ^ (m * a)) β) :
    HasSelection C.sets a (min β (1 / (m * a).choose a)) := by
  classical
  have ha : 0 < a := h.pos hm
  refine hasSelection_of_forall_le ha fun n v hn => ?_
  let κ := (univ.powersetCard a : Finset (Finset (Fin n)))
  have hκ : Fintype.card κ = n.choose a := by simp [κ]
  let W : κ → Set X := fun S => C.hull (v '' ((S : Finset (Fin n)) : Set (Fin n)))
  -- a set of `m a` points gives `m` intersecting hulls
  have hex (U : Finset (Fin n)) : ∃ s : Finset κ, #U = m * a →
      #s = m ∧ (⋂ S ∈ s, W S).Nonempty ∧ s.biUnion (fun S => (S : Finset (Fin n))) = U := by
    by_cases hU : #U = m * a
    · obtain ⟨s, hs, hsa, hsU, z, hz⟩ := h.exists_disjoint_family hm v hU
      refine ⟨s.subtype (· ∈ univ.powersetCard a), fun _ => ⟨?_, ⟨z, ?_⟩, ?_⟩⟩
      · rw [card_subtype, filter_true_of_mem fun S hS => by simp [hsa S hS], hs]
      · exact Set.mem_iInter₂.2 fun S hS => Set.mem_iInter₂.1 hz S (mem_subtype.1 hS)
      · rw [← hsU]
        ext i
        simp only [mem_biUnion, mem_subtype, id, Subtype.exists]
        constructor
        · rintro ⟨S, hS, hSs, hi⟩
          exact ⟨S, hSs, hi⟩
        · rintro ⟨S, hSs, hi⟩
          exact ⟨S, mem_powersetCard.2 ⟨subset_univ S, hsa S hSs⟩, hSs, hi⟩
    · exact ⟨∅, fun h => (hU h).elim⟩
  choose g hg using hex
  have h1 : n.choose (m * a) ≤ {s : Finset κ | #s = m ∧ (⋂ S ∈ s, W S).Nonempty}.ncard := by
    have h0 : #((univ : Finset (Fin n)).powersetCard (m * a)) = n.choose (m * a) := by simp
    rw [← h0, ← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard_of_injOn g (fun U hU => ?_) (fun U hU U' hU' hUU => ?_)
      (Set.toFinite _)
    · obtain ⟨h2, h3, -⟩ := hg U (mem_powersetCard.1 (mem_coe.1 hU)).2
      exact ⟨h2, h3⟩
    · rw [← (hg U (mem_powersetCard.1 (mem_coe.1 hU)).2).2.2,
        ← (hg U' (mem_powersetCard.1 (mem_coe.1 hU')).2).2.2, hUU]
  have h2 : m ≤ Fintype.card κ := by
    obtain ⟨U, -, hU⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n))) (n := m * a)
      (by simpa using hn)
    rw [← (hg U hU).1]
    exact card_le_univ _
  have hma : 0 < m * a := Nat.mul_pos hm ha
  obtain ⟨x, hx⟩ := hF.exists_mul_card_le_ncard (U := W) (fun S => C.hull_mem _) h2 (by
    have h3 : (Fintype.card κ).choose m ≤ (m * a) ^ (m * a) * n.choose (m * a) := by
      refine (Nat.choose_le_pow _ _).trans ?_
      rw [hκ]
      refine (Nat.pow_le_pow_left (Nat.choose_le_pow n a) m).trans ?_
      rw [← pow_mul, mul_comm a m]
      exact pow_le_pow_mul_choose hn
    have h4 : (0 : ℝ) < ((m * a : ℕ) : ℝ) ^ (m * a) := by positivity
    rw [one_div, inv_mul_le_iff₀ h4]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Nat.cast_le.2 h1) h4.le)
    exact_mod_cast h3)
  refine ⟨x, ?_⟩
  rw [hκ] at hx
  refine hx.trans (Nat.cast_le.2 (Set.ncard_le_ncard_of_injOn (fun S => (S : Finset (Fin n)))
    (fun S hS => ⟨(mem_powersetCard.1 S.2).2, fun A hA hSA => ?_⟩) Subtype.val_injective.injOn
    (Set.toFinite _)))
  exact image_hull_subset C hA hSA hS

end TopComb.AbstractConvexity
