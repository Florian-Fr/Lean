module

public import Mathlib.Analysis.Convex.Radon
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Max

/-! # Helly numbers for properties, arXiv:1508.02380 -/

@[expose] public section
noncomputable section
namespace TopComb.AlgebraicHelly
open Finset
open scoped Classical
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {I : Type}

/-- Intersection indexed by a finite set. -/
def cut (U : I → Set E) (s : Finset I) : Set E := {x | ∀ i ∈ s, x ∈ U i}

/-- A convex set meets the prescribed subset. -/
def Hit (S A : Set E) := ∃ x ∈ S, x ∈ A

/-- A set contains at least `k` distinct points of `S`. -/
def Many (S : Set E) (k : ℕ) (A : Set E) :=
  ∃ t : Finset E, #t = k ∧ ∀ x ∈ t, x ∈ S ∧ x ∈ A

/-- A Helly bound, testing all subfamilies of size at most `h`. -/
def Bound (P : Set E → Prop) (h : ℕ) : Prop :=
  ∀ {J : Type} (U : J → Set E) (s : Finset J), (∀ i ∈ s, Convex ℝ (U i)) →
    (∀ t ⊆ s, #t ≤ h → P (cut U t)) → P (cut U s)

/-- An inclusion-minimal family whose intersection lacks a property. -/
def Critical (P : Set E → Prop) (U : I → Set E) (s : Finset I) :=
  ¬ P (cut U s) ∧ ∀ t ⊂ s, P (cut U t)

variable {P : Set E → Prop} {h k : ℕ} {U : I → Set E} {s : Finset I}

theorem bound_iff : Bound P h ↔ ∀ {J : Type} (U : J → Set E) (s : Finset J),
    (∀ i ∈ s, Convex ℝ (U i)) → Critical P U s → #s ≤ h := by
  constructor
  · intro hb J U s hc he
    by_contra! ht
    exact he.1 (hb U s hc fun t hts hle => he.2 t (Finset.ssubset_iff_subset_ne.mpr
      ⟨hts,ne_of_apply_ne card (hle.trans_lt ht).ne⟩))
  · intro hb J U s hc ht
    by_contra he
    let A := s.powerset.filter fun t => ¬ P (cut U t)
    obtain ⟨t,hm,hmin⟩ := exists_min_image A card ⟨s,by simp [A,he]⟩
    obtain ⟨hm,hn⟩ := mem_filter.mp hm
    have hts := mem_powerset.mp hm
    have hcr : Critical P U t := by
      refine ⟨hn,fun u hu => ?_⟩
      by_contra hno
      exact (card_lt_card hu).not_ge (hmin u (mem_filter.mpr
        ⟨mem_powerset.mpr (hu.1.trans hts),hno⟩))
    exact hn (ht t hts (hb U t (fun i hi => hc i (hts hi)) hcr))

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem cut_anti {t : Finset I} (h : t ⊆ s) : cut U s ⊆ cut U t :=
  fun _ hx i hi => hx i (h hi)

theorem convex_cut (hc : ∀ i ∈ s, Convex ℝ (U i)) : Convex ℝ (cut U s) :=
  fun _ hx _ hy _ _ ha hb he i hi => hc i hi (hx i hi) (hy i hi) ha hb he

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem many_one (S : Set E) : Many S 1 = Hit S := by
  funext A
  apply propext
  constructor
  · rintro ⟨t,ht,hs⟩
    obtain ⟨x,hx⟩ := card_pos.mp (ht ▸ one_pos)
    exact ⟨x,hs x hx⟩
  · rintro ⟨x,hx,ha⟩
    exact ⟨{x},by simp,by simp [hx,ha]⟩

end TopComb.AlgebraicHelly
