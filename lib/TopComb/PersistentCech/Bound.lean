module

public import TopComb.PersistentCech.Complexes
public import TopComb.PersistentCech.Packing

/-!
# Linear bounds on persistent Betti numbers

Theorem 6 of arXiv:2409.05241 and its Vietoris–Rips variant. Map each site to a point of a
separated net at distance at most the difference of the radii. On homology the inclusion
factors through the image complex. The number of its nonempty faces is bounded by packing,
uniformly in the homological degree and coefficient field.
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace TopComb.PersistentCech

variable {d : ℕ} {s t : ℝ}

private theorem persistentBetti_le_count (k : Type*) [Field k] {E : Type*}
    [PseudoMetricSpace E] {S V : Finset E} [o : LinearOrder S]
    {K L : PreAbstractSimplicialComplex S} (h : K ≤ L)
    (hL : L ≤ rips S t)
    (hu : ∀ [DecidableEq S] (q : S → S), (∀ x, dist x (q x) ≤ t - s) →
      ∀ σ ∈ K, σ ∪ σ.image q ∈ L)
    {N : ℕ} (hv : V ⊆ S) (hc : ∀ x ∈ S, ∃ y ∈ V, dist x y ≤ t - s)
    (hf : ∀ F : Finset (Finset E),
      (∀ σ ∈ F, σ.Nonempty ∧ σ ⊆ V ∧ ∀ x ∈ σ, ∀ y ∈ σ, dist x y ≤ 2 * t) → F.card ≤ N)
    (p : ℕ) : persistentBetti k h p ≤ N := by
  let : DecidableEq S := o.toDecidableEq
  choose f hfv hfd using fun x : S => hc x x.property
  let q : S → S := fun x => ⟨f x, hv (hfv x)⟩
  have hq := @hu o.toDecidableEq q hfd
  refine ((persistentBetti_le_snap k h hq p).trans
    (finrank_redHom_le_faces k (K.map q) p)).trans ?_
  -- Forget the subtype labels to count subsets of the net in the ambient space.
  let i : S → E := Subtype.val
  have hi : Function.Injective i := Subtype.val_injective
  have hfin := (K.map q).faces.toFinite.image (Finset.image i)
  rw [← Set.ncard_image_of_injective _ (Finset.image_injective hi),
    Set.ncard_eq_toFinset_card _ hfin]
  apply hf
  intro τ hτ
  obtain ⟨σ, hσ, rfl⟩ := hfin.mem_toFinset.1 hτ
  have hr := hL (snap_le hq hσ)
  refine ⟨hr.1.image i, image_subset_iff.2 ?_, ?_⟩
  · intro x hx
    obtain ⟨ρ, _, rfl⟩ := PreAbstractSimplicialComplex.mem_map_iff.1 hσ
    obtain ⟨y, _, rfl⟩ := mem_image.1 hx
    exact hfv y
  · intro x hx y hy
    obtain ⟨a, ha, rfl⟩ := mem_image.1 hx
    obtain ⟨b, hb, rfl⟩ := mem_image.1 hy
    exact hr.2 a ha b hb

/-- A bound for a pair of complexes satisfying the union condition and a diameter bound. -/
theorem persistentBetti_le_capacity (k : Type*) [Field k]
    {S : Finset (EuclideanSpace ℝ (Fin d))} [LinearOrder S]
    {K L : PreAbstractSimplicialComplex S} (h : K ≤ L) (ht : 0 ≤ t) (hst : s < t)
    (hL : L ≤ rips S t)
    (hu : ∀ [DecidableEq S] (q : S → S), (∀ x, dist x (q x) ≤ t - s) →
      ∀ σ ∈ K, σ ∪ σ.image q ∈ L)
    (p : ℕ) :
    persistentBetti k h p ≤ 2 ^ capacity d (t - s) (2 * t) * S.card := by
  obtain ⟨V, hv, hc, hf⟩ := exists_net_capacity d (sub_pos.2 hst)
    (mul_nonneg (by norm_num) ht : 0 ≤ 2 * t) S
  exact persistentBetti_le_count k h hL hu hv hc hf p

/-- An explicit bound for any two radii in the closed Čech filtration. -/
theorem cechBetti_le (k : Type*) [Field k] (S : Finset (EuclideanSpace ℝ (Fin d)))
    (hs : 0 ≤ s) (hst : s < t) (p : ℕ) :
    cechBetti k S s t hst.le p ≤ 2 ^ capacity d (t - s) (2 * t) * S.card := by
  let : LinearOrder S := IsWellOrder.linearOrder WellOrderingRel
  exact persistentBetti_le_capacity k (cech_mono S hst.le) (hs.trans hst.le) hst
    (cech_le_rips S t) (fun _ => cech_union hst.le) p

/-- The bound for Vietoris–Rips complexes with diameter thresholds `2s` and `2t`. -/
theorem ripsBetti_le (k : Type*) [Field k] (S : Finset (EuclideanSpace ℝ (Fin d)))
    (hs : 0 ≤ s) (hst : s < t) (p : ℕ) :
    ripsBetti k S s t hst.le p ≤ 2 ^ capacity d (t - s) (2 * t) * S.card := by
  let : LinearOrder S := IsWellOrder.linearOrder WellOrderingRel
  exact persistentBetti_le_capacity k (rips_mono S hst.le) (hs.trans hst.le) hst
    le_rfl (fun _ => rips_union hst.le) p

private theorem capacity_mul (d : ℕ) {r : ℝ} (hr : 0 < r) (ε : ℝ) :
    capacity d ((1 + ε) * r - r) (2 * ((1 + ε) * r)) =
      capacity d ε (2 * (1 + ε)) := by
  unfold capacity
  rw [show ((1 + ε) * r - r) / 2 = ε / 2 * r by ring, ← mul_assoc, ← add_mul,
    mul_pow, mul_pow, mul_div_mul_right _ _ (pow_ne_zero _ hr.ne')]

/-- For positive starting radii the constant can be chosen uniformly over all intervals with
a fixed ratio of endpoints, for both filtrations. See Section 1 of arXiv:2409.05241. -/
theorem linear_bound_ratio (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℕ, ∀ (k : Type*) [Field k] (S : Finset (EuclideanSpace ℝ (Fin d))) (p : ℕ)
        (r : ℝ) (hr : 0 < r),
      let h : r ≤ (1 + ε) * r := by nlinarith
      cechBetti k S r ((1 + ε) * r) h p ≤ C * S.card ∧
        ripsBetti k S r ((1 + ε) * r) h p ≤ C * S.card := by
  refine ⟨2 ^ capacity d ε (2 * (1 + ε)), fun k _ S p r hr => ?_⟩
  have h : r < (1 + ε) * r := by nlinarith
  rw [← capacity_mul d hr ε]
  exact ⟨cechBetti_le k S hr.le h p, ripsBetti_le k S hr.le h p⟩

/-- **Theorem 6 of arXiv:2409.05241.** For each dimension and positive enlargement, one
constant bounds the persistent reduced Čech Betti number per point, uniformly over all
finite sets, coefficient fields and homological degrees. -/
theorem linear_bound (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℕ, ∀ (k : Type*) [Field k] (S : Finset (EuclideanSpace ℝ (Fin d))) (p : ℕ),
      cechBetti k S 1 (1 + ε) (le_add_of_nonneg_right hε.le) p ≤ C * S.card := by
  have h : (1 : ℝ) < 1 + ε := lt_add_of_pos_right _ hε
  exact ⟨_, fun k _ S p => cechBetti_le k S zero_le_one h p⟩

/-- The Vietoris–Rips variant in the remark after Theorem 6 of arXiv:2409.05241. -/
theorem linear_bound_rips (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℕ, ∀ (k : Type*) [Field k] (S : Finset (EuclideanSpace ℝ (Fin d))) (p : ℕ),
      ripsBetti k S 1 (1 + ε) (le_add_of_nonneg_right hε.le) p ≤ C * S.card := by
  have h : (1 : ℝ) < 1 + ε := lt_add_of_pos_right _ hε
  exact ⟨_, fun k _ S p => ripsBetti_le k S zero_le_one h p⟩

end TopComb.PersistentCech
