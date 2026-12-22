module

public import TopComb.Convex.HellyBounded
public import TopComb.Convex.MinimaxDeterminant
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic.Linarith

/-!
# Best uniform approximation by polynomials

Rademacher and Schoenberg, *Helly's theorems on convex domains and
Tchebycheff's approximation problem* (1950), Theorem 4, pp. 253–254.

For a bounded function on an interval the error of best approximation by
polynomials of degree less than n is the supremum of the local errors on
n + 1 distinct nodes. The function need not be continuous or measurable.
-/

@[expose] public section

noncomputable section

open Set Polynomial

namespace TopComb.Minimax

variable {s : Set ℝ} {n : ℕ} {f : ℝ → ℝ} {r : ℝ}

/-- The values of the determinant quotient on increasing tuples in s. -/
def localErrors (n : ℕ) (s : Set ℝ) (f : ℝ → ℝ) : Set ℝ :=
  {e | ∃ x : Fin (n + 1) → ℝ, StrictMono x ∧ (∀ i, x i ∈ s) ∧ localError x (f ∘ x) = e}

/-- The error of P measured in the supremum norm on s. -/
def uniformError (s : Set ℝ) (f : ℝ → ℝ) (P : ℝ[X]) : ℝ :=
  sSup ((fun x => |f x - P.eval x|) '' s)

private def slab (n : ℕ) (f : ℝ → ℝ) (r x : ℝ) : Set (Fin n → ℝ) :=
  evalCoefficients n x ⁻¹' Icc (f x - r) (f x + r)

private theorem mem_slab {a : Fin n → ℝ} {x : ℝ} :
    a ∈ slab n f r x ↔ |f x - evalCoefficients n x a| ≤ r := by
  rw [slab, mem_preimage, mem_Icc, abs_sub_le_iff]
  constructor <;> rintro ⟨h, k⟩ <;> constructor <;> linarith

/-- On any n distinct nodes, the map from coefficients to values is a linear
isomorphism. The intersection of the corresponding slabs is therefore bounded. -/
private theorem bounded_slabs (B : Finset s) (hB : B.card = n) (f : ℝ → ℝ) (r : ℝ) :
    Bornology.IsBounded (⋂ x ∈ B, slab n f r x) := by
  classical
  subst n
  let h : Set.InjOn (fun x : s => x.val) ↑B := Subtype.val_injective.injOn
  let L := (degreeLTEquiv ℝ B.card).symm.trans (Lagrange.funEquivDegreeLT h)
  let low := fun x : B => f x.val - r
  let high := fun x : B => f x.val + r
  have hK : IsCompact (L.symm '' Icc low high) :=
    isCompact_Icc.image L.symm.toLinearMap.continuous_of_finiteDimensional
  apply hK.isBounded.subset
  intro a ha
  refine ⟨L a, ?_, L.symm_apply_apply a⟩
  exact ⟨fun x => (mem_iInter₂.mp ha x.val x.property).1,
    fun x => (mem_iInter₂.mp ha x.val x.property).2⟩

private theorem extend_nodes (hs : s.Infinite) (I : Finset s) (hI : I.card ≤ n + 1) :
    ∃ x : Fin (n + 1) → ℝ, StrictMono x ∧ (∀ i, x i ∈ s) ∧ ∀ t ∈ I, ∃ i, x i = t.val := by
  have : Infinite s := infinite_coe_iff.mpr hs
  obtain ⟨J, hIJ, hJ⟩ := Infinite.exists_superset_card_eq I (n + 1) hI
  let e := J.orderEmbOfFin hJ
  refine ⟨fun i => (e i).val, fun _ _ h => e.strictMono h, fun i => (e i).property, ?_⟩
  intro t ht
  have hm : t ∈ range e := by rw [Finset.range_orderEmbOfFin]; exact hIJ ht
  obtain ⟨i, rfl⟩ := hm
  exact ⟨i, rfl⟩

theorem localErrors_nonempty (n : ℕ) (hs : s.Infinite) (f : ℝ → ℝ) :
    (localErrors n s f).Nonempty := by
  obtain ⟨x, hx, hxs, _⟩ := extend_nodes (n := n) hs ∅ (by simp)
  exact ⟨_, x, hx, hxs, rfl⟩

/-- A simultaneous error bound on an infinite subset of the line is feasible
if and only if it bounds every one of the local determinant quotients. -/
theorem exists_approximation_iff (hs : s.Infinite) :
    (∃ P : ℝ[X], P.degree < n ∧ ∀ t ∈ s, |f t - P.eval t| ≤ r) ↔
      r ∈ upperBounds (localErrors n s f) := by
  classical
  constructor
  · rintro ⟨P, hp, hP⟩ _ ⟨x, hx, hxs, rfl⟩
    exact localError_le hx _ hp (fun i => hP (x i) (hxs i))
  intro hr
  let F : s → Set (Fin n → ℝ) := fun t => slab n f r t
  have hc : ∀ t, Convex ℝ (F t) := fun t =>
    (convex_Icc _ _).linear_preimage (evalCoefficients n t)
  have hcl : ∀ t, IsClosed (F t) := fun t =>
    isClosed_Icc.preimage (evalCoefficients n t).continuous_of_finiteDimensional
  have : Infinite s := infinite_coe_iff.mpr hs
  obtain ⟨B, _, hB⟩ := Infinite.exists_superset_card_eq (∅ : Finset s) n (by simp)
  have hi : (⋂ t, F t).Nonempty := by
    apply helly_of_bounded_finset hc hcl B (bounded_slabs B hB f r)
    intro I hI
    rw [Module.finrank_pi, Fintype.card_fin] at hI
    obtain ⟨x, hx, hxs, he⟩ := extend_nodes hs I hI
    obtain ⟨P, hp, hP⟩ := (localError_isLeast hx (f ∘ x)).1
    have hm := mem_degreeLT.mpr hp
    refine ⟨degreeLTEquiv ℝ n ⟨P, hm⟩, mem_iInter₂.mpr fun t ht => ?_⟩
    obtain ⟨i, hi⟩ := he t ht
    unfold F
    rw [mem_slab, evalCoefficients_of_poly hm, ← hi]
    exact (hP i).trans (hr ⟨x, hx, hxs, rfl⟩)
  obtain ⟨a, ha⟩ := hi
  let P := (degreeLTEquiv ℝ n).symm a
  refine ⟨P.val, mem_degreeLT.mp P.property, fun t ht => ?_⟩
  exact mem_slab.mp (mem_iInter.mp ha ⟨t, ht⟩)

/-- The least attainable error bound on an infinite set, using only
boundedness of the data. -/
theorem isLeast_approximation (n : ℕ) (hs : s.Infinite)
    (hf : ∃ M, ∀ t ∈ s, |f t| ≤ M) :
    IsLeast {r : ℝ | ∃ P : ℝ[X], P.degree < n ∧ ∀ t ∈ s, |f t - P.eval t| ≤ r}
      (sSup (localErrors n s f)) := by
  obtain ⟨M, hM⟩ := hf
  have hb : BddAbove (localErrors n s f) := by
    refine ⟨M, (exists_approximation_iff hs).mp ⟨0, by simp, ?_⟩⟩
    simpa using hM
  have hu := isLUB_csSup (localErrors_nonempty n hs f) hb
  exact ⟨(exists_approximation_iff hs).mpr hu.1, fun _ h => hu.2 ((exists_approximation_iff hs).mp h)⟩

private theorem le_uniformError (hs : IsCompact s) (hf : ∃ M, ∀ t ∈ s, |f t| ≤ M)
    (P : ℝ[X]) {t : ℝ} (ht : t ∈ s) : |f t - P.eval t| ≤ uniformError s f P := by
  refine le_csSup ?_ (mem_image_of_mem _ ht)
  obtain ⟨M, hM⟩ := hf
  obtain ⟨L, hL⟩ := hs.bddAbove_image P.continuous.abs.continuousOn
  refine ⟨M + L, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  exact (abs_sub _ _).trans (add_le_add (hM u hu) (hL (mem_image_of_mem _ hu)))

/-- Rademacher–Schoenberg, Theorem 4. A best uniform approximant exists on a
nondegenerate compact interval for every bounded real function. Its error is
the supremum of the determinant quotients on increasing (n + 1)-tuples. -/
theorem rademacher_schoenberg_theorem_4 {a b : ℝ} (hab : a < b) (n : ℕ)
    (hf : ∃ M, ∀ t ∈ Icc a b, |f t| ≤ M) :
    ∃ P : ℝ[X], P.degree < n ∧
      uniformError (Icc a b) f P = sSup (localErrors n (Icc a b) f) ∧
      ∀ Q : ℝ[X], Q.degree < n → uniformError (Icc a b) f P ≤ uniformError (Icc a b) f Q := by
  have h := isLeast_approximation n (Icc_infinite hab) hf
  obtain ⟨P, hp, hP⟩ := h.1
  have hl (Q : ℝ[X]) (hq : Q.degree < n) :
      sSup (localErrors n (Icc a b) f) ≤ uniformError (Icc a b) f Q :=
    h.2 ⟨Q, hq, fun _ ht => le_uniformError isCompact_Icc hf Q ht⟩
  have hu : uniformError (Icc a b) f P ≤ sSup (localErrors n (Icc a b) f) := by
    apply csSup_le ((nonempty_Icc.mpr hab.le).image _)
    rintro _ ⟨t, ht, rfl⟩
    exact hP t ht
  exact ⟨P, hp, hu.antisymm (hl P hp), fun Q hq => hu.trans (hl Q hq)⟩

end TopComb.Minimax
