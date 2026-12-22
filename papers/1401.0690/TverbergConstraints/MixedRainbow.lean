module

public import TverbergConstraints.Section9Mixed
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

/-!
# Rainbow convex hulls for mixed color classes

Section 4.1 of Vrećica and Živaljević, *Chessboard complexes indomitable*,
arXiv:0911.3512. Theorem 9.2 of arXiv:1401.0690 gives Proposition 5 by applying
it to the barycentric extension of the point configuration. Labels distinguish
vertices even when two locations coincide. The dimension inequality (14) uses
integer subtraction throughout.
-/

noncomputable section

open Finset TopComb

namespace TverbergConstraints

local notation "E" d:max => EuclideanSpace ℝ (Fin d)

variable {α κ : Type*} {r d N ℓ k : ℕ}

/-- Enumerate a finite set of labels as the vertices of a simplex. -/
theorem simplex_labeling {S : Finset α} (hS : S.card = N + 1) :
    ∃ e : Fin (N + 1) ↪ α, univ.map e = S := by
  let u := (S.equivFinOfCardEq hS).symm
  refine ⟨u.toEmbedding.trans (Function.Embedding.subtype (· ∈ S)), ?_⟩
  rw [← map_map, map_univ_equiv, ← attach_eq_univ, attach_map_val]

/-- A continuous rainbow partition theorem on a simplex gives intersecting convex
hulls on any configuration of its labeled vertices. -/
theorem affine_rainbow_hulls (S : Finset α) (p : α → E d) (col : α → κ)
    (e : Fin (N + 1) ↪ α) (he : univ.map e = S)
    (htv : ∀ f : (Fin (N + 1) → ℝ) → Fin d → ℝ, ContinuousOn f (Simplex N) →
      ∃ σ : Fin r → Finset (Fin (N + 1)), IsTvPartition f σ ∧
        ∀ i, Set.InjOn (col ∘ e) (σ i : Set (Fin (N + 1)))) :
    ∃ A : Fin r → Finset α, (∀ i, A i ⊆ S) ∧ (∀ i, (A i).Nonempty) ∧
      (∀ i j, i ≠ j → Disjoint (A i) (A j)) ∧ (∀ i, Set.InjOn col (A i : Set α)) ∧
      (⋂ i, convexHull ℝ (p '' (A i : Set α))).Nonempty := by
  let g : (Fin (N + 1) → ℝ) → E d := fun x => ∑ v, x v • p (e v)
  let f : (Fin (N + 1) → ℝ) → Fin d → ℝ := fun x => WithLp.ofLp (g x)
  have hf : Continuous f := (PiLp.continuous_ofLp 2 _).comp
    (continuous_finsetSum _ fun v _ => (continuous_apply v).smul continuous_const)
  obtain ⟨σ, ⟨hne, hdisj, y, hy⟩, hrain⟩ := htv f hf.continuousOn
  refine ⟨fun i => (σ i).map e, ?_, fun i => (hne i).map,
    fun i j hij => (disjoint_map e).mpr (hdisj i j hij), ?_, WithLp.toLp 2 y, ?_⟩
  · intro i
    rw [← he]
    exact map_subset_map.mpr (subset_univ _)
  · intro i v hv w hw heq
    obtain ⟨v', hv', rfl⟩ := mem_map.mp hv
    obtain ⟨w', hw', rfl⟩ := mem_map.mp hw
    exact congrArg e (hrain i hv' hw' heq)
  · refine Set.mem_iInter.mpr fun i => ?_
    obtain ⟨x, hx, hxy⟩ := hy i
    have hgx : g x = WithLp.toLp 2 y := by rw [← hxy]
    have hzero (v : Fin (N + 1)) (hv : v ∉ σ i) : x v = 0 := by
      by_contra h
      exact hv (hx.2 (mem_supp.mpr h))
    have hsum : g x = ∑ v ∈ σ i, x v • p (e v) :=
      (sum_subset (subset_univ (σ i)) fun v _ hv => by simp [hzero v hv]).symm
    have hw : ∑ v ∈ σ i, x v = 1 :=
      (sum_subset (subset_univ (σ i)) fun v _ hv => hzero v hv).trans hx.1.2
    rw [← hgx, hsum]
    exact (convex_convexHull ℝ _).sum_mem (fun v _ => hx.1.1 v) hw fun v hv =>
      subset_convexHull ℝ _ ⟨e v, mem_map.mpr ⟨v, hv, rfl⟩, rfl⟩

/-- With `ℓ` classes of size `r - 1`, inequality (14) of arXiv:0911.3512 is the
mass condition of Theorem 9.2 of arXiv:1401.0690. -/
theorem mixed_counts (hr : 2 ≤ r) :
    ((r : ℤ) - 1) * ((d : ℤ) - ℓ + 1) + 1 ≤ (r : ℤ) * k ↔
      ((r : ℤ) - 1) * ((d : ℤ) - k + 1) - k < (ℓ * (r - 1) : ℕ) := by
  rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one, Int.lt_iff_add_one_le]
  constructor <;> intro h <;> linarith

/-- Proposition 5 of arXiv:0911.3512, allowing extra vertices in the large
classes. Each of the `r` disjoint sets contains at most one label of each color. Inequality
(14) over the integers also admits `ℓ > d + 1`; that case is an extension proved through
Theorem 9.2 of arXiv:1401.0690. -/
theorem mixed_rainbow_hulls (hr : Nat.Prime r) (S : Finset α) (p : α → E d)
    (col : α → Fin (ℓ + k))
    (hsmall : ∀ t : Fin ℓ, (S.filter fun v => col v = Fin.castAdd k t).card = r - 1)
    (hlarge : ∀ t : Fin k, 2 * r - 1 ≤ (S.filter fun v => col v = Fin.natAdd ℓ t).card)
    (hbound : ((r : ℤ) - 1) * ((d : ℤ) - ℓ + 1) + 1 ≤ (r : ℤ) * k) :
    ∃ A : Fin r → Finset α, (∀ i, A i ⊆ S) ∧ (∀ i, (A i).Nonempty) ∧
      (∀ i j, i ≠ j → Disjoint (A i) (A j)) ∧ (∀ i, Set.InjOn col (A i : Set α)) ∧
      (⋂ i, convexHull ℝ (p '' (A i : Set α))).Nonempty := by
  have hr2 := hr.two_le
  have hmass := (mixed_counts hr2).mp hbound
  have hpos : S.card ≠ 0 := by
    intro h
    rw [card_eq_zero.mp h] at hsmall hlarge
    have hl : ℓ = 0 := by
      by_contra! hn
      have := hsmall ⟨0, by omega⟩
      simp at this
      omega
    have hk : k = 0 := by
      by_contra! hn
      have := hlarge ⟨0, by omega⟩
      simp at this
      omega
    have hdeg := (mixed_mass_condition_iff hr2 _).mp hmass
    simp [hl, hk] at hdeg
  obtain ⟨N, hN⟩ := Nat.exists_eq_succ_of_ne_zero hpos
  obtain ⟨e, he⟩ := simplex_labeling hN
  have hcount (t : Fin (ℓ + k)) :
      (univ.filter fun v => (col ∘ e) v = t).card = (S.filter fun v => col v = t).card := by
    rw [← he, filter_map, card_map]
    rfl
  refine affine_rainbow_hulls S p col e he (theorem_9_2 hr (col ∘ e) ?_ ?_ ?_)
  · intro t
    rw [hcount, hsmall]
  · intro t
    rw [hcount]
    exact hlarge t
  · simpa only [hcount, hsmall, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] using
      hmass

/-- The point-set form of Proposition 5 of arXiv:0911.3512. Distinct labels are
distinct points and the color classes have the prescribed cardinalities. -/
theorem mixed_rainbow_subsets (hr : Nat.Prime r) (S : Finset (E d))
    (col : E d → Fin (ℓ + k))
    (hsmall : ∀ t : Fin ℓ, (S.filter fun v => col v = Fin.castAdd k t).card = r - 1)
    (hlarge : ∀ t : Fin k, (S.filter fun v => col v = Fin.natAdd ℓ t).card = 2 * r - 1)
    (hbound : ((r : ℤ) - 1) * ((d : ℤ) - ℓ + 1) + 1 ≤ (r : ℤ) * k) :
    ∃ A : Fin r → Finset (E d), (∀ i, A i ⊆ S) ∧ (∀ i, (A i).Nonempty) ∧
      (∀ i j, i ≠ j → Disjoint (A i) (A j)) ∧ (∀ i, Set.InjOn col (A i : Set (E d))) ∧
      (⋂ i, convexHull ℝ (A i : Set (E d))).Nonempty := by
  simpa only [Set.image_id] using
    mixed_rainbow_hulls hr S id col hsmall (fun t => (hlarge t).ge) hbound

/-- Theorem 6 of arXiv:0911.3512 for prime `r`. One large color and `d` small colors give
equality in (14). The multiplicity `r` is prime as in Proposition 5; the printed statement of
Theorem 6 leaves primality to the surrounding text. -/
theorem one_large_color (hr : Nat.Prime r) (S : Finset α) (p : α → E d)
    (col : α → Fin (d + 1))
    (hsmall : ∀ t : Fin d, (S.filter fun v => col v = t.castSucc).card = r - 1)
    (hlarge : (S.filter fun v => col v = Fin.last d).card = 2 * r - 1) :
    ∃ A : Fin r → Finset α, (∀ i, A i ⊆ S) ∧ (∀ i, (A i).Nonempty) ∧
      (∀ i j, i ≠ j → Disjoint (A i) (A j)) ∧ (∀ i, Set.InjOn col (A i : Set α)) ∧
      (⋂ i, convexHull ℝ (p '' (A i : Set α))).Nonempty := by
  refine mixed_rainbow_hulls hr S p col hsmall ?_ (by simp)
  intro t
  rw [Subsingleton.elim t 0]
  exact hlarge.ge

/-- Corollary 7 of arXiv:0911.3512, the colored Radon theorem. The last color
occurs three times and the other `d` colors once each. -/
theorem colored_radon (S : Finset α) (p : α → E d) (col : α → Fin (d + 1))
    (hsmall : ∀ t : Fin d, (S.filter fun v => col v = t.castSucc).card = 1)
    (hlarge : (S.filter fun v => col v = Fin.last d).card = 3) :
    ∃ A : Fin 2 → Finset α, (∀ i, A i ⊆ S) ∧ (∀ i, (A i).Nonempty) ∧
      (∀ i j, i ≠ j → Disjoint (A i) (A j)) ∧ (∀ i, Set.InjOn col (A i : Set α)) ∧
      (⋂ i, convexHull ℝ (p '' (A i : Set α))).Nonempty :=
  one_large_color Nat.prime_two S p col hsmall hlarge

end TverbergConstraints
