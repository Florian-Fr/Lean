module

public import TopComb.ConvexEquipartitions.ModelMapWeights

@[expose] public section

/-!
# The equivariant map from the complex of cells to the configuration space

Every cell contains a configuration with integral coordinates that is determined by the cell, and
this choice commutes with permutations. Extended affinely over the chains of cells it gives a map to
the configuration space: a convex combination of configurations from the cells of a chain lies in
the largest cell of the chain that occurs in it (`exists_ofInjective_sum_eq`).

* `rankPoint p`: the coordinate with the index `k` of the point `a` is the number of the points that
  do not come after `a` in the preorder of `p` with the index `k`; it lies in the cell `p`
  (`ofInjective_rankPoint`), and `rankPoint_smul` is the equivariance.
* `cellPoint q`: the affine extension. `injective_cellPoint`, `continuous_cellPoint`,
  `cellPoint_pAct`: **`cellPoint` is an equivariant map from the realization of `cellComplex d n` to
  the configuration space.**
* `injective_segment_cellPoint_modelMap`: the segment from a configuration `x` to
  `cellPoint (modelMap x)` consists of configurations, so `cellPoint ∘ modelMap` is equivariantly
  homotopic to the identity.

## References

* P. V. M. Blagojević, G. M. Ziegler, *Convex equipartitions via equivariant obstruction theory*,
  Israel J. Math. 200 (2014), 49–77.
-/

open Finset

namespace TopComb.ConvexEquipartitions

variable {d n : ℕ}

/-! ### Convex combinations of configurations -/

/-- A configuration whose points are separated in the way that the cell `m` prescribes lies in the
cell `m`. -/
theorem exists_ofInjective_eq_of_before {m : Cell d n} {x : Fin n → Fin d → ℝ}
    (h : ∀ k a b, m.Before k a b → (∀ j < k, x a j = x b j) ∧ x a k < x b k) :
    ∃ hx, ConfigurationCell.ofInjective x hx = m := by
  have hx : Function.Injective x := by
    intro a b hab
    by_contra h1
    obtain ⟨k, hk | hk⟩ := m.exists_before h1
    · exact (h k a b hk).2.ne (congrFun hab k)
    · exact (h k b a hk).2.ne' (congrFun hab k)
  refine ⟨hx, ConfigurationCell.ext fun k a b => ⟨fun h1 => ?_, fun h1 =>
    ConfigurationCell.before_ofInjective.2 (h k a b h1)⟩⟩
  have hab : a ≠ b := by
    rintro rfl
    exact (ConfigurationCell.before_ofInjective.1 h1).2.false
  obtain ⟨j, hj⟩ := m.exists_before hab
  obtain ⟨rfl, h2⟩ := h1.unique (hj.imp
    (fun h2 => ConfigurationCell.before_ofInjective.2 (h j a b h2))
    fun h2 => ConfigurationCell.before_ofInjective.2 (h j b a h2))
  refine hj.resolve_right fun h3 => ?_
  exact lt_asymm (ConfigurationCell.before_ofInjective.1 h2).2 (h j b a h3).2

/-- A configuration in a smaller cell does not separate points in the opposite way. -/
theorem eq_and_le_of_ofInjective_le {m : Cell d n} {x : Fin n → Fin d → ℝ}
    {hx : Function.Injective x} (h : ConfigurationCell.ofInjective x hx ≤ m) {k : Fin d}
    {a b : Fin n} (hk : m.Before k a b) : (∀ j < k, x a j = x b j) ∧ x a k ≤ x b k := by
  have hab : a ≠ b := by
    rintro rfl
    exact hk.1 ((m.total k a a).elim id id)
  obtain ⟨j, hj⟩ := (ConfigurationCell.ofInjective x hx).exists_before hab
  have key : (j = k ∧ x a k < x b k) ∨ k < j := by
    rcases hj with hj | hj
    · rcases h j a b hj with h1 | ⟨i, hi, h1⟩
      · obtain ⟨rfl, -⟩ := hk.unique (Or.inl h1)
        exact Or.inl ⟨rfl, (ConfigurationCell.before_ofInjective.1 hj).2⟩
      · obtain ⟨rfl, -⟩ := hk.unique h1
        exact Or.inr hi
    · rcases h j b a hj with h1 | ⟨i, hi, h1⟩
      · obtain ⟨rfl, h2⟩ := hk.unique (Or.inr h1)
        exact absurd (Or.resolve_left (m.total j a b) h1.1) h2.1
      · obtain ⟨rfl, -⟩ := hk.unique h1.symm
        exact Or.inr hi
  have h2 : ∀ i < j, x a i = x b i := by
    rcases hj with hj | hj
    · exact (ConfigurationCell.before_ofInjective.1 hj).1
    · exact fun i hi => ((ConfigurationCell.before_ofInjective.1 hj).1 i hi).symm
  rcases key with ⟨rfl, h1⟩ | h1
  · exact ⟨h2, h1.le⟩
  · exact ⟨fun i hi => h2 i (hi.trans h1), (h2 k h1).le⟩

/-- **A convex combination of configurations from cells that are at most `m`**, one of which lies in
`m` and has a positive coefficient, lies in the cell `m`. -/
theorem exists_ofInjective_sum_eq {ι : Type*} {s : Finset ι} {c : ι → ℝ}
    {z : ι → Fin n → Fin d → ℝ} {m : Cell d n} (hc : ∀ i ∈ s, 0 ≤ c i)
    (hz : ∀ i ∈ s, c i ≠ 0 → ∃ h, ConfigurationCell.ofInjective (z i) h ≤ m)
    (hm : ∃ i ∈ s, c i ≠ 0 ∧ ∃ h, ConfigurationCell.ofInjective (z i) h = m) :
    ∃ h, ConfigurationCell.ofInjective (∑ i ∈ s, c i • z i) h = m := by
  refine exists_ofInjective_eq_of_before fun k a b hk => ?_
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have h1 : ∀ i ∈ s, c i ≠ 0 → (∀ j < k, z i a j = z i b j) ∧ z i a k ≤ z i b k := by
    intro i hi hci
    obtain ⟨h, h2⟩ := hz i hi hci
    exact eq_and_le_of_ofInjective_le h2 hk
  constructor
  · intro j hj
    refine sum_congr rfl fun i hi => ?_
    by_cases hci : c i = 0
    · simp [hci]
    · rw [(h1 i hi hci).1 j hj]
  · refine sum_lt_sum (fun i hi => ?_) ?_
    · by_cases hci : c i = 0
      · simp [hci]
      · exact mul_le_mul_of_nonneg_left (h1 i hi hci).2 (hc i hi)
    · obtain ⟨i, hi, hci, h, rfl⟩ := hm
      exact ⟨i, hi, mul_lt_mul_of_pos_left (ConfigurationCell.before_ofInjective.1 hk).2
        ((hc i hi).lt_of_ne' hci)⟩

/-! ### The point of a cell -/

/-- The configuration with integral coordinates in the cell `p`: the coordinate with the index `k`
of the point `a` is the number of the points that do not come after `a` in the preorder with the
index `k`. -/
noncomputable def rankPoint (p : Cell d n) : Fin n → Fin d → ℝ :=
  fun a k => ({c | p.R k c a}.ncard : ℝ)

theorem rankPoint_le_iff (p : Cell d n) (k : Fin d) (a b : Fin n) :
    rankPoint p a k ≤ rankPoint p b k ↔ p.R k a b := by
  rw [rankPoint, rankPoint, Nat.cast_le]
  exact ncard_le_ncard_iff_of_total (p.total k) (p.trans k) a b

/-- The point of the cell `p` lies in the cell `p`. -/
theorem exists_ofInjective_rankPoint (p : Cell d n) :
    ∃ h, ConfigurationCell.ofInjective (rankPoint p) h = p := by
  refine exists_ofInjective_eq_of_before fun k a b hk => ⟨fun j hj => ?_, ?_⟩
  · have h1 : p.R j a b := p.refines j k hj.le a b ((p.total k a b).resolve_right hk.1)
    exact le_antisymm ((rankPoint_le_iff p j a b).2 h1) ((rankPoint_le_iff p j b a).2 (hk.2 j hj))
  · rw [← not_le, rankPoint_le_iff]
    exact hk.1

theorem injective_rankPoint (p : Cell d n) : Function.Injective (rankPoint p) :=
  (exists_ofInjective_rankPoint p).choose

theorem ofInjective_rankPoint (p : Cell d n) :
    ConfigurationCell.ofInjective (rankPoint p) (injective_rankPoint p) = p :=
  (exists_ofInjective_rankPoint p).choose_spec

theorem rankPoint_smul (σ : Equiv.Perm (Fin n)) (p : Cell d n) :
    rankPoint (σ • p) = tupAct σ (rankPoint p) := by
  funext a k
  have h : {c | (σ • p).R k c a} = σ '' {c | p.R k c (σ.symm a)} := by
    ext c
    rw [σ.image_eq_preimage_symm]
    rfl
  rw [rankPoint, h, Set.ncard_image_of_injective _ σ.injective]
  rfl

/-! ### The affine extension -/

/-- **The map from the complex of cells to the configuration space**: the affine extension of
`rankPoint`. -/
noncomputable def cellPoint (q : Cell d n → ℝ) : Fin n → Fin d → ℝ := ∑ p, q p • rankPoint p

theorem continuous_cellPoint : Continuous (cellPoint (d := d) (n := n)) :=
  continuous_finsetSum _ fun p _ => (continuous_apply p).smul continuous_const

theorem cellPoint_pAct (σ : Equiv.Perm (Fin n)) (q : Cell d n → ℝ) :
    cellPoint (AKS.pAct σ q) = tupAct σ (cellPoint q) := by
  have h : cellPoint (AKS.pAct σ q) = ∑ p, q p • rankPoint (σ • p) := by
    refine (Fintype.sum_equiv (MulAction.toPerm σ) _ _ fun p => ?_).symm
    simp [AKS.pAct]
  rw [h]
  funext a k
  simp only [rankPoint_smul, cellPoint, tupAct, Finset.sum_apply, Pi.smul_apply]

/-- A point of the realization is mapped into the largest cell of its support. -/
theorem exists_ofInjective_cellPoint {q : Cell d n → ℝ} (hq : q ∈ Realization (cellComplex d n)) :
    ∃ m ∈ supp q, (∀ p ∈ supp q, p ≤ m) ∧
      ∃ h, ConfigurationCell.ofInjective (cellPoint q) h = m := by
  obtain ⟨hq0, hq1, hne, hchain⟩ := hq
  obtain ⟨m, hm⟩ := (supp q).exists_maximal hne
  have hle : ∀ p ∈ supp q, p ≤ m := fun p hp =>
    (hchain.total (mem_coe.2 hp) (mem_coe.2 hm.1)).elim id fun h => hm.2 hp h
  refine ⟨m, hm.1, hle, exists_ofInjective_sum_eq (fun p _ => hq0 p) (fun p _ hp => ?_)
    ⟨m, mem_univ m, mem_supp.1 hm.1, exists_ofInjective_rankPoint m⟩⟩
  exact ⟨injective_rankPoint p, (ofInjective_rankPoint p).trans_le (hle p (mem_supp.2 hp))⟩

/-- The image of a point of the realization is a configuration of different points. -/
theorem injective_cellPoint {q : Cell d n → ℝ} (hq : q ∈ Realization (cellComplex d n)) :
    Function.Injective (cellPoint q) := by
  obtain ⟨m, -, -, h, -⟩ := exists_ofInjective_cellPoint hq
  exact h

/-! ### The composite on the configuration space -/

/-- **The composite `cellPoint ∘ modelMap` is homotopic to the identity** by segments in the
configuration space; the homotopy commutes with permutations because its maps do and the segments
are natural. -/
theorem injective_segment_cellPoint_modelMap {x : Fin n → Fin d → ℝ} (hx : Function.Injective x)
    {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    Function.Injective ((1 - t) • x + t • cellPoint (modelMap x)) := by
  obtain ⟨m, hm, -, hz, hzm⟩ := exists_ofInjective_cellPoint (modelMap_mem_realization hx)
  have hle : ConfigurationCell.ofInjective _ hz ≤ ConfigurationCell.ofInjective x hx :=
    hzm.trans_le (le_of_modelMap_ne_zero hx (mem_supp.1 hm))
  rcases ht.2.eq_or_lt with rfl | h1
  · simpa using hz
  · have h2 := exists_ofInjective_sum_eq (s := univ) (c := fun i : Bool => if i then 1 - t else t)
      (z := fun i : Bool => if i then x else cellPoint (modelMap x))
      (m := ConfigurationCell.ofInjective x hx) (by simp [ht.1, h1.le])
      (by
        rintro (_ | _) - -
        · exact ⟨hz, hle⟩
        · exact ⟨hx, le_rfl⟩)
      ⟨true, mem_univ _, by simpa using (sub_pos.2 h1).ne', hx, rfl⟩
    simpa using h2.choose

end TopComb.ConvexEquipartitions
