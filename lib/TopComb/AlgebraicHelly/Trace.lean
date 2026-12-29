module

public import TopComb.AlgebraicHelly.Critical
public import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic.Linarith

/-! # Finite witnesses for Helly bounds on discrete sets, arXiv:1508.02380 -/

@[expose] public section
noncomputable section
namespace TopComb.AlgebraicHelly
open Finset
open scoped Classical

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {I : Type} {S : Set E}
  {k h : ℕ}

/-- Local finiteness, the discrete-set convention for lattice Helly bounds. -/
def DiscreteSet (S : Set E) := ∀ K : Set E, IsCompact K → (S ∩ K).Finite

/-- Points on distinct supporting hyperplanes of a convex body.
Midpoints of distinct witnesses and their midpoints with interior points
lie in a region containing fewer than `k` elements of `S`. -/
def Packing (S : Set E) (k h : ℕ) : Prop :=
  ∀ {J : Type} [Fintype J] (p : J → E) (A : Set E) (T : Finset E),
    Function.Injective p → (∀ i, p i ∈ S) → #T < k → (∀ x ∈ A, x ∈ S → x ∈ T) →
    (∀ i j, i ≠ j → midpoint ℝ (p i) (p j) ∈ A) →
    (∀ i, ∀ x ∈ A, midpoint ℝ (p i) x ∈ A) →
    (∀ x ∈ T, x ∈ S ∧ x ∈ A) → (∀ i, p i ∉ A) →
    (∀ x ∈ A, ∀ y ∈ A, midpoint ℝ x y ∈ A) → Fintype.card J ≤ h

set_option maxHeartbeats 850000 in
theorem local_bound (hs : DiscreteSet S) (hp : Packing S k h)
    (K : Set E) (hc : Convex ℝ K) (hk : IsCompact K) (a : I → E →L[ℝ] ℝ) (u : I → ℝ)
    (s : Finset I) (hb : ¬ Many S k (K ∩ {x | ∀ i ∈ s, a i x < u i})) :
    ∃ t ⊆ s, #t ≤ h ∧ ¬ Many S k (K ∩ {x | ∀ i ∈ t, a i x < u i}) := by
  let T := (hs K hk).toFinset
  have hT (x) : x ∈ T ↔ x ∈ S ∧ x ∈ K := Set.Finite.mem_toFinset _
  let U (s : Finset I) := T.filter fun x => ∀ i ∈ s, a i x < u i
  have hn : #(U s) < k := by
    by_contra! he
    obtain ⟨t,ht,he⟩ := exists_subset_card_eq he
    apply hb
    refine ⟨t,he,fun x hx => ?_⟩
    obtain ⟨h₁,h₂⟩ := mem_filter.mp (ht hx)
    exact ⟨((hT x).mp h₁).1,((hT x).mp h₁).2,h₂⟩
  let W := s.powerset.filter fun t => #(U t) < k
  obtain ⟨t,ht,hmin⟩ := exists_min_image W card ⟨s,by simp [W,hn]⟩
  obtain ⟨ht,hk'⟩ := mem_filter.mp ht
  have hts := mem_powerset.mp ht
  refine ⟨t,hts,?_,?_⟩
  case refine_2 =>
    rintro ⟨z,hz,hm⟩
    have hzu : z ⊆ U t := by
      intro x hx
      obtain ⟨hs,hk,ha⟩ := hm x hx
      exact mem_filter.mpr ⟨(hT x).mpr ⟨hs,hk⟩,ha⟩
    exact hk'.not_ge (hz ▸ card_le_card hzu)
  let f (i : t) (x : E) := a i x - u i
  have heq : good T f 0 = U t := by
    ext x
    simp [good,f,U,sub_neg]
  have hd (i : t) : k ≤ #(dropOne T f i) := by
    have he : k ≤ #(U (t.erase i.val)) := by
      by_contra! he
      exact (card_erase_lt_of_mem i.property).not_ge (hmin _ (mem_filter.mpr
        ⟨mem_powerset.mpr ((erase_subset _ _).trans hts),he⟩))
    refine he.trans (card_le_card fun x hx => ?_)
    obtain ⟨hx,hu⟩ := mem_filter.mp hx
    exact mem_drop.mpr ⟨hx,fun j hj => sub_neg.mpr
      (hu _ (mem_erase.mpr ⟨fun hh => hj (Subtype.ext hh),j.property⟩))⟩
  obtain ⟨b,p,hb,hp'⟩ := adjust T f (by rwa [heq]) hd
  let A := {x ∈ K | ∀ i, f i x < b i}
  have hle (i j) : f i (p j) ≤ b i := by
    by_cases he : i = j
    · subst i; exact (hp' j).2.1.le
    exact ((hp' j).2.2 i he).le
  have havg (i) (x y : E) : f i (midpoint ℝ x y) + f i (midpoint ℝ x y) = f i x + f i y := by
    have h := congrArg (a i.val) (midpoint_add_self ℝ x y)
    simp only [map_add] at h
    unfold f
    linarith only [h]
  have hk₁ (i) := (hT _).mp (hp' i).1
  rw [← Fintype.card_coe]
  refine hp p A (good T f b) ?_ (fun i => (hk₁ i).1) hb
    (fun x hx hs => mem_filter.mpr ⟨(hT x).mpr ⟨hs,hx.1⟩,hx.2⟩) ?_ ?_ ?_ ?_ ?_
  · intro i j he
    by_contra hn
    have := (hp' j).2.2 i hn
    rw [← he,(hp' i).2.1] at this
    exact lt_irrefl _ this
  · intro i j hn
    refine ⟨hc.midpoint_mem (hk₁ i).2 (hk₁ j).2,fun l => ?_⟩
    by_cases he : l = i
    · subst l
      linarith only [havg i (p i) (p j), hle i i, (hp' j).2.2 i hn]
    · linarith only [havg l (p i) (p j), hle l j, (hp' i).2.2 l he]
  · intro i x hx
    refine ⟨hc.midpoint_mem (hk₁ i).2 hx.1, fun l => ?_⟩
    linarith only [havg l (p i) x, hle l i, hx.2 l]
  · intro x hx
    obtain ⟨hx,hf⟩ := mem_filter.mp hx
    exact ⟨((hT x).mp hx).1,((hT x).mp hx).2,hf⟩
  · intro i hi
    exact (hi.2 i).ne (hp' i).2.1
  · intro x hx y hy
    refine ⟨hc.midpoint_mem hx.1 hy.1,fun l => ?_⟩
    linarith only [havg l x y,hx.2 l,hy.2 l]

end TopComb.AlgebraicHelly
