module

public import TopComb.LowerEnvelopes.PlanarDiagrams
public import TopComb.LowerEnvelopes.PolygonFamilies

/-!
# Lowest linear forms and the directions of ties

Let `p i`, `i ∈ P`, be finitely many linear forms on the plane that do not lie on a line. For a
direction `d` let `minimizers p P d` be the set of the indices of the forms with the smallest value
at `d`. These sets describe a lower envelope of planes close to a common point of the planes. The
directions in which the smallest value belongs to two different forms are the directions of the
edges at this point.

## Main definitions

* `TopComb.LowerEnvelopes.minimizers`: the indices of the forms with the smallest value.
* `TopComb.LowerEnvelopes.tieDirections`: the unit vectors at which two different forms have the
  smallest value.

## Main results

* `TopComb.LowerEnvelopes.nonempty_tieDirections`: there is a direction with a tie.
* `TopComb.LowerEnvelopes.ncard_range_minimizers_le`: the number of the sets `minimizers p P d` is
  at most seven times the number of the directions with ties.
* `TopComb.LowerEnvelopes.ncard_tieDirections_eq_three`: for three forms there are three directions
  with ties.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Section 7.5.
-/

@[expose] public section

open Filter Topology

namespace TopComb.LowerEnvelopes

variable {ι : Type*} {p : ι → ℝ × ℝ →ₗ[ℝ] ℝ} {P : Set ι}

/-- The indices of the linear forms `p i`, `i ∈ P`, with the smallest value at `d`. -/
def minimizers (p : ι → ℝ × ℝ →ₗ[ℝ] ℝ) (P : Set ι) (d : ℝ × ℝ) : Set ι :=
  {i | i ∈ P ∧ ∀ j ∈ P, p i d ≤ p j d}

/-- The unit vectors at which the smallest value of the linear forms `p i`, `i ∈ P`, belongs to at
least two different forms. -/
def tieDirections (p : ι → ℝ × ℝ →ₗ[ℝ] ℝ) (P : Set ι) : Set (ℝ × ℝ) := {u | ‖u‖ = 1 ∧ HasTie p P u}

theorem HasTie.smul {u : ℝ × ℝ} (h : HasTie p P u) {r : ℝ} (hr : 0 < r) : HasTie p P (r • u) := by
  obtain ⟨i, hi, j, hj, h1, h2, h3⟩ := h
  refine ⟨i, hi, j, hj, h1, ?_, fun k hk => ?_⟩
  · rw [map_smul, map_smul, h2]
  · rw [map_smul, map_smul]
    exact mul_le_mul_of_nonneg_left (h3 k hk) hr.le

theorem minimizers_smul (d : ℝ × ℝ) {r : ℝ} (hr : 0 < r) :
    minimizers p P (r • d) = minimizers p P d := by
  ext i
  simp only [minimizers, map_smul, smul_eq_mul, Set.mem_ofPred_eq, mul_le_mul_iff_right₀ hr]

theorem finite_tieDirections (hP : P.Finite) : (tieDirections p P).Finite := by
  refine ((hP.prod hP).biUnion (t := fun q => {u | ‖u‖ = 1 ∧ p q.1 ≠ p q.2 ∧
    p q.1 u = p q.2 u}) fun q _ => ?_).subset ?_
  · rcases Set.eq_empty_or_nonempty {u | ‖u‖ = 1 ∧ p q.1 ≠ p q.2 ∧ p q.1 u = p q.2 u}
      with h | ⟨u, hu, hq, hu'⟩
    · rw [h]
      exact Set.finite_empty
    · refine (Set.toFinite {u, -u}).subset fun v hv => ?_
      exact PolygonFamily.eq_or_eq_neg_of_apply_eq hq hu hv.1 hu' hv.2.2
  · rintro u ⟨hu, i, hi, j, hj, h3, h4, -⟩
    exact Set.mem_biUnion (x := (i, j)) ⟨hi, hj⟩ ⟨hu, h3, h4⟩

/-- On a line in the plane the set of the lowest forms is locally constant except at ties. -/
private theorem eventually_minimizers_eq (hP : P.Finite) (hne : P.Nonempty) (v w : ℝ × ℝ) {t : ℝ}
    (ht : ¬ HasTie p P (v + t • w)) :
    ∀ᶠ s in 𝓝 t, minimizers p P (v + s • w) = minimizers p P (v + t • w) := by
  obtain ⟨i, hi, hmin⟩ := Set.exists_min_image P (fun i => p i (v + t • w)) hP hne
  have h1 : ∀ j ∈ minimizers p P (v + t • w), p j = p i := by
    rintro j ⟨hj, hj'⟩
    by_contra h
    exact ht ⟨j, hj, i, hi, h, le_antisymm (hj' i hi) (hmin j hj), hj'⟩
  have hc : ∀ j, Continuous fun s : ℝ => p j (v + s • w) := by
    intro j
    simp only [map_add, map_smul, smul_eq_mul]
    fun_prop
  have h2 : ∀ᶠ s in 𝓝 t, ∀ j ∈ P, j ∉ minimizers p P (v + t • w) →
      p i (v + s • w) < p j (v + s • w) := by
    refine (eventually_all_finite hP).2 fun j hj => ?_
    by_cases hj' : j ∈ minimizers p P (v + t • w)
    · exact Eventually.of_forall fun s h => absurd hj' h
    · refine ((hc i).continuousAt.eventually_lt (hc j).continuousAt ?_).mono fun s hs _ => hs
      refine (hmin j hj).lt_of_ne fun h => hj' ⟨hj, fun k hk => ?_⟩
      exact h.symm.le.trans (hmin k hk)
  filter_upwards [h2] with s hs
  ext j
  constructor
  · rintro ⟨hj, hj'⟩
    by_contra h
    exact (hs j hj h).not_ge (hj' i hi)
  · intro hj
    refine ⟨hj.1, fun k hk => ?_⟩
    rw [h1 j hj]
    by_cases hk' : k ∈ minimizers p P (v + t • w)
    · rw [h1 k hk']
    · exact (hs k hk hk').le

private theorem exists_basis_plane (d : ℝ × ℝ) :
    ∃ a t : ℝ, d = a • ((1 : ℝ), (0 : ℝ)) + t • ((0 : ℝ), (1 : ℝ)) :=
  ⟨d.1, d.2, by ext <;> simp⟩

private theorem Spread.nonempty (h : Spread p P) : P.Nonempty := by
  obtain ⟨i, hi, -⟩ := h (1, 0) (by simp)
  exact ⟨i, hi⟩

private theorem exists_hasTie (hP : P.Finite) (h : Spread p P) :
    ∃ t : ℝ, HasTie p P ((1, 0) + t • ((0 : ℝ), (1 : ℝ))) := by
  by_contra hno
  simp only [not_exists] at hno
  obtain ⟨i, hi, hmin⟩ := Set.exists_min_image P (fun i => p i ((1, 0) + (0 : ℝ) • (0, 1))) hP
    h.nonempty
  have h1 : ∀ t : ℝ, i ∈ minimizers p P ((1, 0) + t • ((0 : ℝ), (1 : ℝ))) := by
    have h2 := fun t => eventually_minimizers_eq hP h.nonempty ((1 : ℝ), (0 : ℝ)) (0, 1) (hno t)
    intro t
    have h3 : minimizers p P ((1, 0) + t • ((0 : ℝ), (1 : ℝ))) =
        minimizers p P ((1, 0) + (0 : ℝ) • ((0 : ℝ), (1 : ℝ))) := by
      rcases le_total t 0 with h4 | h4
      · exact PlanarDiagram.eq_of_forall_eventually_eq
          (g := fun t : ℝ => minimizers p P ((1, 0) + t • ((0 : ℝ), (1 : ℝ)))) h4 fun u _ => h2 u
      · exact (PlanarDiagram.eq_of_forall_eventually_eq
          (g := fun t : ℝ => minimizers p P ((1, 0) + t • ((0 : ℝ), (1 : ℝ)))) h4 fun u _ =>
            h2 u).symm
    rw [h3]
    exact ⟨hi, hmin⟩
  have h2 : ∀ j ∈ P, p j (0, 1) = p i (0, 1) := by
    intro j hj
    by_contra hne
    have h3 := fun t => (h1 t).2 j hj
    simp only [map_add, map_smul, smul_eq_mul] at h3
    have h4 : p j (0, 1) - p i (0, 1) ≠ 0 := sub_ne_zero.2 hne
    have h5 := h3 ((p i (1, 0) - p j (1, 0) - 1) / (p j (0, 1) - p i (0, 1)))
    have h6 := div_mul_cancel₀ (p i (1, 0) - p j (1, 0) - 1) h4
    linarith [mul_sub ((p i (1, 0) - p j (1, 0) - 1) / (p j (0, 1) - p i (0, 1))) (p j (0, 1))
      (p i (0, 1))]
  obtain ⟨j, hj, k, hk, hjk⟩ := h (0, 1) (by simp)
  exact hjk ((h2 j hj).trans (h2 k hk).symm)

/-- Finitely many linear forms on the plane that do not lie on a line have a direction with a
tie. -/
theorem nonempty_tieDirections (hP : P.Finite) (h : Spread p P) : (tieDirections p P).Nonempty := by
  obtain ⟨t, ht⟩ := exists_hasTie hP h
  have h1 : ((1 : ℝ), (0 : ℝ)) + t • ((0 : ℝ), (1 : ℝ)) ≠ 0 := fun h => by
    simpa using congrArg Prod.fst h
  refine ⟨_, ?_, ht.smul (inv_pos.2 (norm_pos_iff.2 h1))⟩
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h1)]

/-- The ties on the two lines at distance one from the origin give different directions. -/
private theorem ncard_ties_add_le (hP : P.Finite) :
    {t : ℝ | HasTie p P (((1 : ℝ), (0 : ℝ)) + t • ((0 : ℝ), (1 : ℝ)))}.Finite ∧
    {t : ℝ | HasTie p P ((-1 : ℝ) • ((1 : ℝ), (0 : ℝ)) + t • ((0 : ℝ), (1 : ℝ)))}.Finite ∧
    {t : ℝ | HasTie p P (((1 : ℝ), (0 : ℝ)) + t • ((0 : ℝ), (1 : ℝ)))}.ncard +
      {t : ℝ | HasTie p P ((-1 : ℝ) • ((1 : ℝ), (0 : ℝ)) + t • ((0 : ℝ), (1 : ℝ)))}.ncard ≤
        (tieDirections p P).ncard := by
  let g : ℝ → ℝ → ℝ × ℝ := fun a t => a • ((1 : ℝ), (0 : ℝ)) + t • ((0 : ℝ), (1 : ℝ))
  have hg : ∀ a t, g a t = (a, t) := fun a t => by simp [g]
  have hg0 : ∀ a t, a ≠ 0 → 0 < ‖g a t‖ := fun a t ha => norm_pos_iff.2 fun h => by
    rw [hg] at h
    exact ha (congrArg Prod.fst h)
  let N : ℝ → ℝ → ℝ × ℝ := fun a t => ‖g a t‖⁻¹ • g a t
  have hN : ∀ a t, a ≠ 0 → HasTie p P (g a t) → N a t ∈ tieDirections p P := fun a t ha ht =>
    ⟨by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hg0 a t ha).ne'],
      ht.smul (inv_pos.2 (hg0 a t ha))⟩
  have hinj : ∀ a t t', a ≠ 0 → N a t = N a t' → t = t' := by
    intro a t t' ha h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [N, hg, Prod.smul_mk, smul_eq_mul] at h1 h2
    rw [mul_left_injective₀ ha h1] at h2
    have h3 := hg0 a t' ha
    rw [hg] at h3
    exact mul_left_cancel₀ (inv_pos.2 h3).ne' h2
  have hsign : ∀ a t, (N a t).1 = ‖g a t‖⁻¹ * a := fun a t => by
    simp only [N, hg, Prod.smul_mk, smul_eq_mul]
  have hfin := finite_tieDirections (p := p) hP
  have e1 : {t : ℝ | HasTie p P (((1 : ℝ), (0 : ℝ)) + t • ((0 : ℝ), (1 : ℝ)))} =
      {t | HasTie p P (g 1 t)} := by simp [g]
  rw [e1]
  change {t | HasTie p P (g 1 t)}.Finite ∧ {t | HasTie p P (g (-1) t)}.Finite ∧
    {t | HasTie p P (g 1 t)}.ncard + {t | HasTie p P (g (-1) t)}.ncard ≤ _
  have h1 : Set.MapsTo (N 1) {t | HasTie p P (g 1 t)} (tieDirections p P) := fun t ht =>
    hN 1 t one_ne_zero ht
  have h2 : Set.MapsTo (N (-1)) {t | HasTie p P (g (-1) t)} (tieDirections p P) := fun t ht =>
    hN (-1) t (by norm_num) ht
  have i1 : Set.InjOn (N 1) {t | HasTie p P (g 1 t)} := fun t _ t' _ h =>
    hinj 1 t t' one_ne_zero h
  have i2 : Set.InjOn (N (-1)) {t | HasTie p P (g (-1) t)} := fun t _ t' _ h =>
    hinj (-1) t t' (by norm_num) h
  have f1 := Set.Finite.of_injOn h1 i1 hfin
  have f2 := Set.Finite.of_injOn h2 i2 hfin
  refine ⟨f1, f2, ?_⟩
  rw [← i1.ncard_image, ← i2.ncard_image,
    ← Set.ncard_union_eq ?_ (f1.image _) (f2.image _)]
  · exact Set.ncard_le_ncard (Set.union_subset h1.image_subset h2.image_subset) hfin
  · refine Set.disjoint_left.2 ?_
    rintro _ ⟨t, -, rfl⟩ ⟨t', -, h⟩
    have h3 := congrArg Prod.fst h
    rw [hsign, hsign] at h3
    have h4 := inv_pos.2 (hg0 1 t one_ne_zero)
    have h5 := inv_pos.2 (hg0 (-1) t' (by norm_num))
    linarith

/-- **The faces at a vertex**: the number of the sets of the lowest forms is at most seven times the
number of the directions with ties. -/
theorem ncard_range_minimizers_le (hP : P.Finite) (h : Spread p P) :
    (Set.range (minimizers p P)).ncard ≤ 7 * (tieDirections p P).ncard := by
  obtain ⟨f1, f2, h1⟩ := ncard_ties_add_le (p := p) hP
  have h2 := PlanarDiagram.ncard_range_le f1 fun t ht =>
    eventually_minimizers_eq hP h.nonempty _ _ ht
  have h3 := PlanarDiagram.ncard_range_le f2 fun t ht =>
    eventually_minimizers_eq hP h.nonempty _ _ ht
  have h4 := (Set.ncard_pos (finite_tieDirections hP)).2 (nonempty_tieDirections hP h)
  set R1 := Set.range fun t : ℝ => minimizers p P (((1 : ℝ), (0 : ℝ)) + t • ((0 : ℝ), (1 : ℝ)))
  set R2 := Set.range fun t : ℝ =>
    minimizers p P ((-1 : ℝ) • ((1 : ℝ), (0 : ℝ)) + t • ((0 : ℝ), (1 : ℝ)))
  set R3 : Set (Set ι) := {minimizers p P (0, 1), minimizers p P (-(0, 1)), minimizers p P 0}
  have h5 : Set.range (minimizers p P) ⊆ R1 ∪ (R2 ∪ R3) := by
    rintro _ ⟨d, rfl⟩
    obtain ⟨a, t, rfl⟩ := exists_basis_plane d
    rcases lt_trichotomy a 0 with ha | rfl | ha
    · refine Or.inr (Or.inl ⟨t / -a, ?_⟩)
      dsimp only
      rw [← minimizers_smul _ (neg_pos.2 ha), smul_add, smul_smul, smul_smul,
        mul_div_cancel₀ _ (neg_pos.2 ha).ne', neg_mul_neg, mul_one]
    · refine Or.inr (Or.inr ?_)
      rw [zero_smul, zero_add]
      rcases lt_trichotomy t 0 with ht | rfl | ht
      · refine Or.inr (Or.inl ?_)
        rw [← minimizers_smul (-(0, 1)) (neg_pos.2 ht), neg_smul_neg]
      · exact Or.inr (Or.inr (by rw [zero_smul]; rfl))
      · exact Or.inl (minimizers_smul _ ht)
    · refine Or.inl ⟨t / a, ?_⟩
      dsimp only
      rw [← minimizers_smul _ ha, smul_add, smul_smul, mul_div_cancel₀ _ ha.ne']
  have h6 : R3.ncard ≤ 3 := by
    refine (Set.ncard_insert_le _ _).trans (Nat.succ_le_succ ?_)
    exact (Set.ncard_insert_le _ _).trans (by rw [Set.ncard_singleton])
  have h7 := Set.ncard_le_ncard h5 (h2.1.union (h3.1.union (Set.toFinite R3)))
  have h8 := Set.ncard_union_le R1 (R2 ∪ R3)
  have h9 := Set.ncard_union_le R2 R3
  have h10 := h2.2
  have h11 := h3.2
  omega

/-! ### Three forms -/

/-- A linear form on the plane has a zero that is not the origin. -/
theorem exists_ne_zero_apply_eq_zero (χ : ℝ × ℝ →ₗ[ℝ] ℝ) : ∃ w : ℝ × ℝ, w ≠ 0 ∧ χ w = 0 := by
  have h1 : ∀ v : ℝ × ℝ, χ v = v.1 * χ (1, 0) + v.2 * χ (0, 1) := by
    intro v
    conv_lhs => rw [show v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) by ext <;> simp]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  by_cases h : χ (0, 1) = 0
  · exact ⟨(0, 1), by simp, h⟩
  · refine ⟨(χ (0, 1), -χ (1, 0)), fun h2 => h (congrArg Prod.fst h2), ?_⟩
    rw [h1]
    ring

private theorem exists_tie_of_three {i j k : ι} (hP : P = {i, j, k}) (h : Spread p P) :
    p i ≠ p j ∧ ∃ u : ℝ × ℝ, ‖u‖ = 1 ∧ p i u = p j u ∧ p i u < p k u ∧
      ∀ u', ‖u'‖ = 1 → p i u' = p j u' → p i u' ≤ p k u' → u' = u := by
  have key : ∀ d : ℝ × ℝ, d ≠ 0 → p i d = p j d → p i d ≠ p k d := by
    intro d hd h1 h2
    obtain ⟨a, ha, b, hb, hab⟩ := h d hd
    have h3 : ∀ m ∈ P, p m d = p i d := by
      rw [hP]
      rintro m (rfl | rfl | rfl)
      exacts [rfl, h1.symm, h2.symm]
    exact hab ((h3 a ha).trans (h3 b hb).symm)
  have hij : p i ≠ p j := by
    intro hij
    obtain ⟨w, hw, hw'⟩ := exists_ne_zero_apply_eq_zero (p i - p k)
    exact key w hw (by rw [hij]) (sub_eq_zero.1 hw')
  refine ⟨hij, ?_⟩
  obtain ⟨w, hw, hw'⟩ := exists_ne_zero_apply_eq_zero (p i - p j)
  replace hw' : p i w = p j w := sub_eq_zero.1 hw'
  obtain ⟨r, hr, hr'⟩ : ∃ r : ℝ, r ≠ 0 ∧ r * p i w < r * p k w := by
    rcases lt_or_gt_of_ne (key w hw hw') with h1 | h1
    · exact ⟨1, one_ne_zero, by linarith⟩
    · exact ⟨-1, by norm_num, by linarith⟩
  have hw0 : 0 < ‖r • w‖ := norm_pos_iff.2 (smul_ne_zero hr hw)
  have h1 : ‖(‖r • w‖⁻¹ • r • w)‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hw0.ne']
  have h2 : p i (‖r • w‖⁻¹ • r • w) = p j (‖r • w‖⁻¹ • r • w) := by
    simp only [map_smul, hw']
  have h3 : p i (‖r • w‖⁻¹ • r • w) < p k (‖r • w‖⁻¹ • r • w) := by
    rw [map_smul, map_smul, map_smul, map_smul]
    exact mul_lt_mul_of_pos_left hr' (inv_pos.2 hw0)
  refine ⟨_, h1, h2, h3, fun u' hu' h4 h5 => ?_⟩
  refine (PolygonFamily.eq_or_eq_neg_of_apply_eq hij h1 hu' h2 h4).resolve_right fun h6 => ?_
  rw [h6, map_neg, map_neg] at h5
  linarith

/-- **The edges at a simple vertex**: for three forms on the plane that do not lie on a line there
are exactly three directions with ties. -/
theorem ncard_tieDirections_eq_three (hP : P.ncard = 3) (h : Spread p P) :
    (tieDirections p P).ncard = 3 := by
  obtain ⟨a, b, c, -, -, -, habc⟩ := Set.ncard_eq_three.1 hP
  obtain ⟨n1, u, hu, u1, u2, u3⟩ := exists_tie_of_three habc h
  obtain ⟨n2, v, hv, v1, v2, v3⟩ := exists_tie_of_three (i := a) (j := c) (k := b)
    (by rw [habc]; ext; simp; tauto) h
  obtain ⟨n3, w, hw, w1, w2, w3⟩ := exists_tie_of_three (i := b) (j := c) (k := a)
    (by rw [habc]; ext; simp; tauto) h
  have ha : a ∈ P := by simp [habc]
  have hb : b ∈ P := by simp [habc]
  have hc : c ∈ P := by simp [habc]
  refine Set.ncard_eq_three.2 ⟨u, v, w, ?_, ?_, ?_, Set.Subset.antisymm ?_ ?_⟩
  · rintro rfl
    linarith
  · rintro rfl
    linarith
  · rintro rfl
    linarith
  · rintro d ⟨hd, i, hi, j, hj, hij, h1, h2⟩
    have da := h2 a ha
    have db := h2 b hb
    have dc := h2 c hc
    rw [habc] at hi hj
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi hj ⊢
    rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl
    · exact absurd rfl hij
    · exact Or.inl (u3 d hd h1 dc)
    · exact Or.inr (Or.inl (v3 d hd h1 db))
    · exact Or.inl (u3 d hd h1.symm (h1 ▸ dc))
    · exact absurd rfl hij
    · exact Or.inr (Or.inr (w3 d hd h1 da))
    · exact Or.inr (Or.inl (v3 d hd h1.symm (h1 ▸ db)))
    · exact Or.inr (Or.inr (w3 d hd h1.symm (h1 ▸ da)))
    · exact absurd rfl hij
  · have hall : ∀ {q : ι → Prop}, q a → q b → q c → ∀ m ∈ P, q m := by
      intro q h1 h2 h3 m hm
      rw [habc] at hm
      rcases hm with rfl | rfl | rfl
      exacts [h1, h2, h3]
    rintro d (rfl | rfl | rfl)
    · exact ⟨hu, a, ha, b, hb, n1, u1, hall le_rfl u1.le u2.le⟩
    · exact ⟨hv, a, ha, c, hc, n2, v1, hall le_rfl v2.le v1.le⟩
    · exact ⟨hw, b, hb, c, hc, n3, w1, hall w2.le le_rfl w1.le⟩

end TopComb.LowerEnvelopes
