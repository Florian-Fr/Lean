module

public import TopComb.Unknot.LocatedRefine

@[expose] public section

/-!
# Corner prism steps (located steps for the corner absorption)

The proved absorption (`absorbModelCornerStmt`) needs a *corner*: the attached walls of the
prism must have a common point just outside them. A prism over a simplex that keeps all its
walls has none. A prism whose height vanishes on one wall `x i₀ = 0` does
(`IsCornerPrismCell`): that wall is free.

`collapsesIn_corner_of_prismCell`: a step along an affine prism cell `φ(prism a b)` splits into
the thin prisms between the graphs `gᵢ = a + ∑_{l ≥ i} (b - a)(e_l) x_l` (the staircase
layers), `i = 0, …, k`, removed from the top. The layer between `g_{i+1}` and `g_i` has height
`(b - a)(eᵢ) xᵢ`, which vanishes on the wall `xᵢ = 0`: it is a corner prism cell.

`CollapsesIn.corner`: every located collapse by affine prism cells (`PrismIn Δ`) refines to one by
corner prism cells (`CornerIn Δ`).
-/

noncomputable section

open Set Finset

namespace TopComb

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `C` is an affine image of a model prism whose height vanishes on the wall `x i₀ = 0`, with
kept part `K`. -/
def IsCornerPrismCell (C K : Set E) : Prop :=
  ∃ (k : ℕ) (φ : ((Fin (k + 1) → ℝ) × ℝ) →ᵃ[ℝ] E) (a b : (Fin (k + 1) → ℝ) →ᵃ[ℝ] ℝ)
    (i₀ : Fin (k + 1)), PrismAdmissible a b ∧ InjOn φ (prism a b) ∧
    (∀ x ∈ modelSimplex k, x i₀ = 0 → a x = b x) ∧ C = φ '' prism a b ∧ K = φ '' prismKept a b

/-- The located predicate for corner prism cells. -/
def CornerIn {J : Type*} (Δ : J → Set E) (C K : Set E) : Prop :=
  (∃ j, C ⊆ Δ j) ∧ IsCornerPrismCell C K

/-- An affine function on the model simplex is the combination of its vertex values. -/
theorem affine_eq_sum_single {k : ℕ} (f : (Fin (k + 1) → ℝ) →ᵃ[ℝ] ℝ) {x : Fin (k + 1) → ℝ}
    (hx : ∑ l, x l = 1) : f x = ∑ l, x l * f (Pi.single l 1) := by
  have hlin : ∀ l, f (Pi.single l 1) = f 0 + f.linear (Pi.single l 1) := fun l => by
    have := f.map_vadd 0 (Pi.single l (1 : ℝ))
    rw [vadd_eq_add, add_zero, vadd_eq_add] at this
    rw [this, add_comm]
  have hx' : x = ∑ l, x l • (Pi.single l (1 : ℝ) : Fin (k + 1) → ℝ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  have h0 : f x = f 0 + f.linear x := by
    have := f.map_vadd 0 x
    rw [vadd_eq_add, add_zero, vadd_eq_add] at this
    rw [this, add_comm]
  rw [h0]
  conv_lhs => rw [hx', map_sum]
  simp only [map_smul, smul_eq_mul, hlin, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
    hx, one_mul]

variable [FiniteDimensional ℝ E]

/-- **A prism step splits into corner prism steps.** -/
theorem collapsesIn_corner_of_prismCell {J : Type*} {Δ : J → Set E} {k : ℕ}
    {φ : ((Fin (k + 1) → ℝ) × ℝ) →ᵃ[ℝ] E} {a b : (Fin (k + 1) → ℝ) →ᵃ[ℝ] ℝ}
    (had : PrismAdmissible a b) (hinj : InjOn φ (prism a b)) {j : J}
    (hCΔ : φ '' prism a b ⊆ Δ j) {Y : Set E} (hY : IsClosed Y)
    (hCY : φ '' prism a b ∩ Y = φ '' prismKept a b) :
    CollapsesIn (CornerIn Δ) (Y ∪ φ '' prism a b) Y := by
  classical
  -- the heights at the vertices
  set d : Fin (k + 1) → ℝ := fun l => b (Pi.single l 1) - a (Pi.single l 1)
  have hsingle : ∀ l, (Pi.single l (1 : ℝ) : Fin (k + 1) → ℝ) ∈ modelSimplex k := fun l =>
    ⟨fun i => by simp only [Pi.single_apply]; split_ifs <;> norm_num, by simp⟩
  have hd : ∀ l, 0 ≤ d l := fun l => sub_nonneg.2 (had.1 _ (hsingle l))
  -- the staircase graphs
  let H : ℕ → (Fin (k + 1) → ℝ) →ᵃ[ℝ] ℝ := fun i =>
    (∑ l ∈ Finset.univ.filter (fun l : Fin (k + 1) => i ≤ l.val),
      d l • (LinearMap.proj (R := ℝ) (φ := fun _ : Fin (k + 1) => ℝ) l)).toAffineMap
  let g : ℕ → (Fin (k + 1) → ℝ) →ᵃ[ℝ] ℝ := fun i => a + H i
  have hg : ∀ i x, g i x = a x + ∑ l ∈ Finset.univ.filter (fun l : Fin (k + 1) => i ≤ l.val),
      d l * x l := fun i x => by
    simp [g, H, LinearMap.sum_apply]
  have hgk : ∀ x, g (k + 1) x = a x := fun x => by
    rw [hg]
    have : Finset.univ.filter (fun l : Fin (k + 1) => k + 1 ≤ l.val) = ∅ :=
      Finset.filter_false_of_mem fun l _ => by omega
    rw [this, Finset.sum_empty, add_zero]
  have hg0 : ∀ x ∈ modelSimplex k, g 0 x = b x := fun x hx => by
    rw [hg, Finset.filter_true_of_mem fun l _ => Nat.zero_le _]
    have hb := affine_eq_sum_single b hx.2
    have ha := affine_eq_sum_single a hx.2
    have : ∑ l, d l * x l = b x - a x := by
      rw [hb, ha, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp only [d]; ring
    linarith
  have hstep : ∀ (i : ℕ) (hi : i < k + 1) x, g i x = g (i + 1) x + d ⟨i, hi⟩ * x ⟨i, hi⟩ :=
    fun i hi x => by
      rw [hg, hg]
      have : Finset.univ.filter (fun l : Fin (k + 1) => i ≤ l.val) =
          insert ⟨i, hi⟩ (Finset.univ.filter (fun l : Fin (k + 1) => i + 1 ≤ l.val)) := by
        ext l
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      rw [this, Finset.sum_insert (by simp)]
      ring
  have hmono : ∀ i x, x ∈ modelSimplex k → g (i + 1) x ≤ g i x := fun i x hx => by
    rcases Nat.lt_or_ge i (k + 1) with hi | hi
    · rw [hstep i hi x]; nlinarith [hd ⟨i, hi⟩, hx.1 ⟨i, hi⟩]
    · rw [hg, hg]
      have h1 : Finset.univ.filter (fun l : Fin (k + 1) => i + 1 ≤ l.val) = ∅ :=
        Finset.filter_false_of_mem fun l _ => by omega
      have h2 : Finset.univ.filter (fun l : Fin (k + 1) => i ≤ l.val) = ∅ :=
        Finset.filter_false_of_mem fun l _ => by omega
      rw [h1, h2]
  have hga : ∀ i x, x ∈ modelSimplex k → a x ≤ g i x := fun i x hx => by
    rw [hg]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun l _ => mul_nonneg (hd l) (hx.1 l))
  have hgb : ∀ i x, x ∈ modelSimplex k → g i x ≤ b x := fun i x hx => by
    induction i with
    | zero => exact (hg0 x hx).le
    | succ i ih => exact (hmono i x hx).trans ih
  -- the partial prisms
  have hPsub : ∀ i, prism a (g i) ⊆ prism a b := fun i q hq =>
    ⟨hq.1, hq.2.1, hq.2.2.trans (hgb i q.1 hq.1)⟩
  have hkeptY : ∀ q ∈ prismKept a b, φ q ∈ Y := fun q hq =>
    ((hCY.symm ▸ mem_image_of_mem φ hq : φ q ∈ φ '' prism a b ∩ Y)).2
  have hYP : ∀ q ∈ prism a b, φ q ∈ Y → q ∈ prismKept a b := fun q hq hqY => by
    obtain ⟨q', hq', hqq'⟩ := (hCY ▸ ⟨mem_image_of_mem φ hq, hqY⟩ : φ q ∈ φ '' prismKept a b)
    rw [← hinj hq'.1 hq hqq']; exact hq'
  -- one layer
  have hlayer : ∀ (i : ℕ) (hi : i < k + 1),
      CollapsesIn (CornerIn Δ) (Y ∪ φ '' prism a (g i)) (Y ∪ φ '' prism a (g (i + 1))) := by
    intro i hi
    by_cases hdi : d ⟨i, hi⟩ = 0
    · have : prism a (g i) = prism a (g (i + 1)) := by
        ext q; simp only [prism, mem_ofPred_eq, hstep i hi q.1, hdi, zero_mul, add_zero]
      rw [this]; exact CollapsesIn.refl _ _
    have hdpos : 0 < d ⟨i, hi⟩ := lt_of_le_of_ne (hd _) (Ne.symm hdi)
    have hadm : PrismAdmissible (g (i + 1)) (g i) :=
      ⟨fun x hx => hmono i x hx, fun x hx hpos => by
        rw [hstep i hi x]; nlinarith [hpos ⟨i, hi⟩]⟩
    have hLsub : prism (g (i + 1)) (g i) ⊆ prism a b := fun q hq =>
      ⟨hq.1, (hga (i + 1) q.1 hq.1).trans hq.2.1, hq.2.2.trans (hgb i q.1 hq.1)⟩
    have hinjL : InjOn φ (prism (g (i + 1)) (g i)) := hinj.mono hLsub
    have hY' : IsClosed (Y ∪ φ '' prism a (g (i + 1))) :=
      hY.union ((isCompact_prism _ _).image φ.continuous_of_finiteDimensional).isClosed
    have hsplit : Y ∪ φ '' prism a (g i) =
        (Y ∪ φ '' prism a (g (i + 1))) ∪ φ '' prism (g (i + 1)) (g i) := by
      rw [Set.union_assoc, ← Set.image_union]
      congr 2
      ext q
      simp only [prism, Set.mem_union, mem_ofPred_eq]
      constructor
      · rintro ⟨hq, h1, h2⟩
        by_cases ht : q.2 ≤ g (i + 1) q.1
        · exact Or.inl ⟨hq, h1, ht⟩
        · exact Or.inr ⟨hq, (not_le.1 ht).le, h2⟩
      · rintro (⟨hq, h1, h2⟩ | ⟨hq, h1, h2⟩)
        · exact ⟨hq, h1, h2.trans (hmono i q.1 hq)⟩
        · exact ⟨hq, (hga (i + 1) q.1 hq).trans h1, h2⟩
    have hcap : φ '' prism (g (i + 1)) (g i) ∩ (Y ∪ φ '' prism a (g (i + 1))) =
        φ '' prismKept (g (i + 1)) (g i) := by
      apply Set.Subset.antisymm
      · rintro _ ⟨⟨q, hq, rfl⟩, hY'' | ⟨q', hq', hqq'⟩⟩
        · rcases (hYP q (hLsub hq) hY'').2 with h | ⟨l, hl⟩
          · refine ⟨q, ⟨hq, Or.inl (le_antisymm ?_ hq.2.1)⟩, rfl⟩
            rw [h]; exact hga (i + 1) q.1 hq.1
          · exact ⟨q, ⟨hq, Or.inr ⟨l, hl⟩⟩, rfl⟩
        · have := hinj (hPsub (i + 1) hq') (hLsub hq) hqq'
          subst this
          exact ⟨q', ⟨hq, Or.inl (le_antisymm hq'.2.2 hq.2.1)⟩, rfl⟩
      · rintro _ ⟨q, ⟨hq, h | ⟨l, hl⟩⟩, rfl⟩
        · refine ⟨⟨q, hq, rfl⟩, Or.inr ⟨q, ⟨hq.1, h ▸ hga (i + 1) q.1 hq.1, h.le⟩, rfl⟩⟩
        · exact ⟨⟨q, hq, rfl⟩, Or.inl (hkeptY q ⟨hLsub hq, Or.inr ⟨l, hl⟩⟩)⟩
    rw [hsplit]
    refine ElemCollapseIn.collapsesIn ⟨_, _, isCollapseCell_image_prism φ hadm hinjL, hY', hcap,
      rfl, ⟨j, (image_mono hLsub).trans hCΔ⟩, k, φ, g (i + 1), g i, ⟨i, hi⟩, hadm, hinjL,
      fun x _ hx0 => by rw [hstep i hi x, hx0, mul_zero, add_zero], rfl, rfl⟩
  -- all layers
  have hall : ∀ n, n ≤ k + 1 → CollapsesIn (CornerIn Δ) (Y ∪ φ '' prism a (g (k + 1 - n))) Y := by
    intro n
    induction n with
    | zero =>
      intro _
      have : φ '' prism a (g (k + 1)) ⊆ Y := by
        rintro _ ⟨q, hq, rfl⟩
        exact hkeptY q ⟨hPsub _ hq, Or.inl (le_antisymm (by rw [← hgk]; exact hq.2.2) hq.2.1)⟩
      rw [Nat.sub_zero, union_eq_left.2 this]
      exact CollapsesIn.refl _ _
    | succ n ih =>
      intro hn
      have h1 : k + 1 - (n + 1) + 1 = k + 1 - n := by omega
      have := hlayer (k + 1 - (n + 1)) (by omega)
      rw [h1] at this
      exact this.trans (ih (by omega))
  have := hall (k + 1) le_rfl
  rw [Nat.sub_self] at this
  have hP0 : prism a (g 0) = prism a b := by
    ext q
    simp only [prism, mem_ofPred_eq]
    exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2, by rw [← hg0 q.1 h1]; exact h3⟩,
      fun ⟨h1, h2, h3⟩ => ⟨h1, h2, by rw [hg0 q.1 h1]; exact h3⟩⟩
  rwa [hP0] at this

/-- **Located prism collapses refine to corner prism collapses.** -/
theorem CollapsesIn.corner {J : Type*} {Δ : J → Set E} {X Y : Set E}
    (h : CollapsesIn (PrismIn Δ) X Y) : CollapsesIn (CornerIn Δ) X Y := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact CollapsesIn.refl _ _
  | head hstep _ ih =>
    obtain ⟨C, K, -, hY, hCY, rfl, ⟨j, hCj⟩, k, φ, a, b, had, hinj, rfl, rfl⟩ := hstep
    exact (collapsesIn_corner_of_prismCell had hinj hCj hY hCY).trans ih

end TopComb
