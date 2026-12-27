module

public import TopComb.LineTransversals.CircleLines
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Data.Set.Card

/-!
# Families of sets in the plane that are pierced by `k` lines

A line in the plane is given as `{p | ⟪u, p⟫ = c}` with `u ≠ 0`. A family of sets has a line
transversal if one line meets all members, it has the property `T(r)` if every subfamily of at most
`r` members has a line transversal, and it is pierced by `k` lines if there are `k` lines such that
every member meets one of them.

## Main results

* `PiercedByLines.of_finite_subfamilies`: a family of compact sets is pierced by `k` lines if every
  finite subfamily is.
* `exists_mem_inner_eq_of_mem_convexHull`: a line that meets the convex hull of a connected set
  meets the set.
* `PiercedByLines.exists_line_meets`: if a finite family is pierced by `k` lines, one line meets at
  least the `k`-th part of its members.

The notions are those of D. McGinnis and S. Zerbib, arXiv:2103.05565. For the compactness argument
the pairs `(u, c)` are normalized to norm one, which adds the pair `(0, ±1)`; the line of that pair
is empty.
-/

@[expose] public section

noncomputable section

open Set Metric
open scoped RealInnerProductSpace

namespace TopComb.LineTransversals

/-- Some line meets all members of the family `F`. -/
def HasLineTransversal (F : Set (Set Plane)) : Prop :=
  ∃ (u : Plane) (c : ℝ), u ≠ 0 ∧ ∀ S ∈ F, ∃ p ∈ S, ⟪u, p⟫ = c

/-- The property `T(r)`: every `r` or fewer members of the family have a line transversal. -/
def HasPropertyT (r : ℕ) (F : Set (Set Plane)) : Prop :=
  ∀ G ⊆ F, G.encard ≤ r → HasLineTransversal G

/-- There are `k` lines whose union meets all members of the family `F`. -/
def PiercedByLines (k : ℕ) (F : Set (Set Plane)) : Prop :=
  ∃ (u : Fin k → Plane) (c : Fin k → ℝ), (∀ i, u i ≠ 0) ∧ ∀ S ∈ F, ∃ i, ∃ p ∈ S, ⟪u i, p⟫ = c i

/-- There are `k` lines whose union meets all members of the family `F`, and one of the lines
contains the point `q`. -/
def PiercedByLinesThrough (q : Plane) (k : ℕ) (F : Set (Set Plane)) : Prop :=
  ∃ (u : Fin k → Plane) (c : Fin k → ℝ), (∀ i, u i ≠ 0) ∧ (∃ i, ⟪u i, q⟫ = c i) ∧
    ∀ S ∈ F, ∃ i, ∃ p ∈ S, ⟪u i, p⟫ = c i

theorem PiercedByLinesThrough.piercedByLines {q : Plane} {k : ℕ} {F : Set (Set Plane)}
    (h : PiercedByLinesThrough q k F) : PiercedByLines k F := by
  obtain ⟨u, c, hu, -, hF⟩ := h
  exact ⟨u, c, hu, hF⟩

theorem piercedByLines_one {F : Set (Set Plane)} : PiercedByLines 1 F ↔ HasLineTransversal F := by
  constructor
  · rintro ⟨u, c, hu, h⟩
    refine ⟨u 0, c 0, hu 0, fun S hS => ?_⟩
    obtain ⟨i, hi⟩ := h S hS
    rwa [Subsingleton.elim i 0] at hi
  · rintro ⟨u, c, hu, h⟩
    exact ⟨fun _ => u, fun _ => c, fun _ => hu, fun S hS => ⟨0, h S hS⟩⟩

theorem HasLineTransversal.mono {F G : Set (Set Plane)} (h : HasLineTransversal G) (hFG : F ⊆ G) :
    HasLineTransversal F := by
  obtain ⟨u, c, hu, h⟩ := h
  exact ⟨u, c, hu, fun S hS => h S (hFG hS)⟩

/-- The pairs `(u, c)` for which `{p | ⟪u, p⟫ = c}` meets a compact set form a closed set. -/
theorem isClosed_setOf_exists_inner_eq {S : Set Plane} (hS : IsCompact S) :
    IsClosed {v : Plane × ℝ | ∃ p ∈ S, ⟪v.1, p⟫ = v.2} := by
  have : CompactSpace S := isCompact_iff_compactSpace.1 hS
  have h : IsClosed {q : (Plane × ℝ) × S | ⟪q.1.1, (q.2 : Plane)⟫ = q.1.2} :=
    isClosed_eq (by fun_prop) (by fun_prop)
  convert isClosedMap_fst_of_compactSpace _ h using 1
  ext v
  simp

/-- A family of compact sets is pierced by `k` lines if every finite subfamily is pierced by `k`
lines. -/
theorem PiercedByLines.of_finite_subfamilies {k : ℕ} {F : Set (Set Plane)}
    (hcpt : ∀ S ∈ F, IsCompact S) (h : ∀ G ⊆ F, G.Finite → PiercedByLines k G) :
    PiercedByLines k F := by
  let K : Set (Fin k → Plane × ℝ) := univ.pi fun _ => sphere 0 1
  have hK : IsCompact K := isCompact_univ_pi fun _ => isCompact_sphere 0 1
  let L : F → Set (Fin k → Plane × ℝ) := fun S =>
    ⋃ i, (fun w => w i) ⁻¹' {v : Plane × ℝ | ∃ p ∈ S.1, ⟪v.1, p⟫ = v.2}
  obtain ⟨w, hwK, hwL⟩ := hK.inter_iInter_nonempty L (fun S => isClosed_iUnion_of_finite fun i =>
    (isClosed_setOf_exists_inner_eq (hcpt S S.2)).preimage (continuous_apply i)) (by
      intro J
      obtain ⟨u, c, hu, hJ⟩ := h ((↑) '' (J : Set F)) (by rintro _ ⟨S, -, rfl⟩; exact S.2)
        (J.finite_toSet.image _)
      have hn : ∀ i, 0 < ‖(u i, c i)‖ := fun i =>
        norm_pos_iff.2 fun h => hu i (congrArg Prod.fst h)
      refine ⟨fun i => ‖(u i, c i)‖⁻¹ • (u i, c i), fun i _ => ?_, mem_iInter₂.2 fun S hS => ?_⟩
      · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hn i).ne']
      · obtain ⟨i, p, hp, hpi⟩ := hJ S ⟨S, hS, rfl⟩
        refine mem_iUnion.2 ⟨i, p, hp, ?_⟩
        simp only [Prod.smul_mk, smul_eq_mul, real_inner_smul_left, hpi])
  classical
  refine ⟨fun i => if (w i).1 = 0 then circlePoint 0 else (w i).1, fun i => (w i).2, fun i => ?_,
    fun S hS => ?_⟩
  · dsimp only
    split_ifs with h0
    · exact circlePoint_ne_zero 0
    · exact h0
  · obtain ⟨i, p, hp, hpi⟩ := mem_iUnion.1 (mem_iInter.1 hwL ⟨S, hS⟩)
    refine ⟨i, p, hp, ?_⟩
    have h0 : (w i).1 ≠ 0 := by
      intro h0
      have h1 : ‖w i‖ = 1 := mem_sphere_zero_iff_norm.1 (hwK i (mem_univ i))
      rw [h0, inner_zero_left] at hpi
      rw [show w i = 0 from Prod.ext h0 hpi.symm, norm_zero] at h1
      exact zero_ne_one h1
    simpa only [ite_eq_right h0] using hpi

/-- If for all choices of finite subfamilies one of them is pierced by `k` lines, then one of the
families `F i` of compact sets is pierced by `k` lines. -/
theorem exists_piercedByLines_of_finite_subfamilies {ι : Type*} {k : ℕ} {F : ι → Set (Set Plane)}
    (hcpt : ∀ i, ∀ S ∈ F i, IsCompact S)
    (h : ∀ G : ι → Set (Set Plane), (∀ i, G i ⊆ F i) → (∀ i, (G i).Finite) →
      ∃ i, PiercedByLines k (G i)) : ∃ i, PiercedByLines k (F i) := by
  by_contra! hno
  have h' : ∀ i, ∃ G ⊆ F i, G.Finite ∧ ¬ PiercedByLines k G := by
    intro i
    by_contra! hi
    exact hno i (.of_finite_subfamilies (hcpt i) hi)
  choose G hGF hGfin hG using h'
  obtain ⟨i, hi⟩ := h G hGF hGfin
  exact hG i hi

/-- A line that meets the convex hull of a connected set meets the set. -/
theorem exists_mem_inner_eq_of_mem_convexHull {S : Set Plane} (hS : IsPreconnected S) {u p : Plane}
    (hp : p ∈ convexHull ℝ S) : ∃ p' ∈ S, ⟪u, p'⟫ = ⟪u, p⟫ := by
  have hI : IsPreconnected ((fun x : Plane => ⟪u, x⟫) '' S) :=
    hS.image _ (by fun_prop : Continuous fun x : Plane => ⟪u, x⟫).continuousOn
  have hconv : Convex ℝ ((innerₛₗ ℝ u) ⁻¹' ((fun x : Plane => ⟪u, x⟫) '' S)) :=
    hI.ordConnected.convex.linear_preimage _
  exact convexHull_min (fun x hx => mem_image_of_mem (fun x : Plane => ⟪u, x⟫) hx) hconv hp

/-- If a finite family is pierced by `k ≥ 1` lines, one line meets at least the `k`-th part of the
members. -/
theorem PiercedByLines.exists_line_meets {k : ℕ} (hk : 0 < k) {F : Set (Set Plane)}
    (hfin : F.Finite) (h : PiercedByLines k F) :
    ∃ (u : Plane) (c : ℝ), u ≠ 0 ∧
      F.ncard ≤ k * {S | S ∈ F ∧ ∃ p ∈ S, ⟪u, p⟫ = c}.ncard := by
  classical
  obtain ⟨u, c, hu, hF⟩ := h
  by_contra! hno
  let M : Fin k → Finset (Set Plane) := fun i =>
    hfin.toFinset.filter fun S => ∃ p ∈ S, ⟪u i, p⟫ = c i
  have hM : ∀ i, k * (M i).card < hfin.toFinset.card := by
    intro i
    have := hno (u i) (c i) (hu i)
    rw [ncard_eq_toFinset_card F hfin] at this
    convert this
    rw [← ncard_coe_finset]
    congr 1
    ext S
    simp [M]
  have hsub : hfin.toFinset ⊆ Finset.univ.biUnion M := by
    intro S hS
    obtain ⟨i, hi⟩ := hF S (hfin.mem_toFinset.1 hS)
    exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, Finset.mem_filter.2 ⟨hS, hi⟩⟩
  have h1 := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have h2 := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty (α := Fin k)) fun i _ => hM i
  rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h2
  exact absurd (Nat.lt_of_mul_lt_mul_left h2) h1.not_gt

end TopComb.LineTransversals
