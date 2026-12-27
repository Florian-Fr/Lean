module

public import TopComb.ConvexEquipartitions.TopChainFan
public import TopComb.ConvexEquipartitions.ModelMapPoints

@[expose] public section

/-!
# The strata above a minimal cell

Let `baseCell c n` be the minimal element of `Cell (c + 1) n` of the configurations whose points
agree in all coordinates but the last and are ordered by the last coordinate as `0 < … < n - 1`. The
cells `u ≥ baseCell c n` are the cells of the configurations `(q a, a)`, `a = 0, …, n - 1`, with
`q : Fin n → ℝ^c`, and they give a division of `W_n^{⊕c}` into convex cones.

* `cellOf q`: the cell of the configuration with the points `(q a, a)`;
* `cellValue u`: the point `rankPoint u` of the cell without its last coordinate, centred: a point
  of `W_n^{⊕c}`; `cellValue_smul` is the equivariance;
* `isConeFan_cellOf`: **the cells above `baseCell c n` form a conical stratification of `W_n^{⊕c}`
  with the points `cellValue u`.**

## References

* P. V. M. Blagojević, G. M. Ziegler, *Convex equipartitions via equivariant obstruction theory*,
  Israel J. Math. 200 (2014), 49–77.
-/

open Finset

namespace TopComb.ConvexEquipartitions

variable {c d n : ℕ}

/-- A configuration `x` lies in a cell that is at most `u` if it does not separate points in the
opposite way. Converse of `eq_and_le_of_ofInjective_le`. -/
theorem ofInjective_le_of_forall {u : Cell d n} {x : Fin n → Fin d → ℝ}
    (hx : Function.Injective x)
    (h : ∀ k a b, u.Before k a b → (∀ j < k, x a j = x b j) ∧ x a k ≤ x b k) :
    ConfigurationCell.ofInjective x hx ≤ u := by
  intro l a b hl
  have hl' := ConfigurationCell.before_ofInjective.1 hl
  have hab : a ≠ b := by
    rintro rfl
    exact hl'.2.false
  obtain ⟨k, hk | hk⟩ := u.exists_before hab
  · obtain ⟨h1, h2⟩ := h k a b hk
    rcases lt_trichotomy l k with h3 | rfl | h3
    · exact absurd (h1 l h3) hl'.2.ne
    · exact Or.inl hk
    · exact Or.inr ⟨k, h3, Or.inl hk⟩
  · obtain ⟨h1, h2⟩ := h k b a hk
    rcases lt_trichotomy l k with h3 | rfl | h3
    · exact absurd (h1 l h3) hl'.2.ne'
    · exact absurd h2 (not_le_of_gt hl'.2)
    · exact Or.inr ⟨k, h3, Or.inr hk⟩

/-! ### The cells of the configurations `(q a, a)` -/

/-- The configuration of the points `(q a, a)`. -/
def liftConf (q : Fin n → Fin c → ℝ) : Fin n → Fin (c + 1) → ℝ := fun a => Fin.snoc (q a) (a : ℝ)

@[simp] theorem liftConf_castSucc (q : Fin n → Fin c → ℝ) (a : Fin n) (k : Fin c) :
    liftConf q a k.castSucc = q a k := by simp [liftConf]

@[simp] theorem liftConf_last (q : Fin n → Fin c → ℝ) (a : Fin n) :
    liftConf q a (Fin.last c) = (a : ℝ) := by simp [liftConf]

theorem injective_liftConf (q : Fin n → Fin c → ℝ) : Function.Injective (liftConf q) := by
  intro a b h
  have h1 := congrFun h (Fin.last c)
  rw [liftConf_last, liftConf_last] at h1
  exact Fin.ext (Nat.cast_injective h1)

/-- The cell of the configuration of the points `(q a, a)`. -/
def cellOf (q : Fin n → Fin c → ℝ) : Cell (c + 1) n :=
  ConfigurationCell.ofInjective (liftConf q) (injective_liftConf q)

/-- The minimal cell of the points that agree in all coordinates but the last, and are ordered by
the last one as the numbers `0 < … < n - 1`. -/
def baseCell (c n : ℕ) : Cell (c + 1) n := cellOf 0

private theorem forall_lt_castSucc {p : Fin (c + 1) → Prop} {k : Fin c} :
    (∀ j < k.castSucc, p j) ↔ ∀ j < k, p j.castSucc := by
  refine ⟨fun h j hj => h _ (Fin.castSucc_lt_castSucc_iff.2 hj), fun h j hj => ?_⟩
  cases j using Fin.lastCases with
  | last => exact absurd hj (not_lt_of_ge (Fin.le_last _))
  | cast j => exact h j (Fin.castSucc_lt_castSucc_iff.1 hj)

private theorem forall_lt_last {p : Fin (c + 1) → Prop} :
    (∀ j < Fin.last c, p j) ↔ ∀ j : Fin c, p j.castSucc := by
  refine ⟨fun h j => h _ (Fin.castSucc_lt_last j), fun h j hj => ?_⟩
  cases j using Fin.lastCases with
  | last => exact absurd hj (lt_irrefl _)
  | cast j => exact h j

theorem before_cellOf_castSucc {q : Fin n → Fin c → ℝ} {k : Fin c} {a b : Fin n} :
    (cellOf q).Before k.castSucc a b ↔ (∀ j < k, q a j = q b j) ∧ q a k < q b k := by
  rw [cellOf, ConfigurationCell.before_ofInjective, forall_lt_castSucc]
  simp

theorem before_cellOf_last {q : Fin n → Fin c → ℝ} {a b : Fin n} :
    (cellOf q).Before (Fin.last c) a b ↔ q a = q b ∧ a < b := by
  rw [cellOf, ConfigurationCell.before_ofInjective, forall_lt_last]
  simp [funext_iff]

theorem before_baseCell {k : Fin (c + 1)} {a b : Fin n} :
    (baseCell c n).Before k a b ↔ k = Fin.last c ∧ a < b := by
  cases k using Fin.lastCases with
  | last => rw [baseCell, before_cellOf_last]; simp
  | cast k =>
    rw [baseCell, before_cellOf_castSucc]
    simp [(Fin.castSucc_lt_last k).ne]

/-- The cells above `baseCell c n`: points that are separated by the last coordinate only are
ordered as the numbers. -/
theorem baseCell_le_iff {u : Cell (c + 1) n} :
    baseCell c n ≤ u ↔ ∀ a b, u.Before (Fin.last c) a b → a < b := by
  constructor
  · intro h a b hab
    have hne : a ≠ b := by
      rintro rfl
      exact hab.1 ((u.total _ a a).elim id id)
    refine hne.lt_or_gt.resolve_right fun h1 => ?_
    rcases h (Fin.last c) b a (before_baseCell.2 ⟨rfl, h1⟩) with h2 | ⟨j, hj, h2⟩
    · exact h2.1 ((u.total _ a b).resolve_right hab.1)
    · exact hj.ne (hab.unique h2.symm).1
  · intro h k a b hk
    obtain ⟨rfl, hab⟩ := before_baseCell.1 hk
    obtain ⟨j, hj⟩ := u.exists_before hab.ne
    rcases eq_or_ne j (Fin.last c) with rfl | h1
    · exact Or.inl (hj.resolve_right fun h2 => lt_asymm hab (h _ _ h2))
    · exact Or.inr ⟨j, lt_of_le_of_ne (Fin.le_last j) h1, hj⟩

theorem baseCell_le_cellOf (q : Fin n → Fin c → ℝ) : baseCell c n ≤ cellOf q :=
  baseCell_le_iff.2 fun _ _ h => (before_cellOf_last.1 h).2

/-- A criterion for `cellOf q = u`. -/
theorem cellOf_eq {u : Cell (c + 1) n} (hu : baseCell c n ≤ u) {q : Fin n → Fin c → ℝ}
    (h : ∀ (k : Fin c) a b, u.Before k.castSucc a b → (∀ j < k, q a j = q b j) ∧ q a k < q b k)
    (h' : ∀ a b, u.Before (Fin.last c) a b → q a = q b) : cellOf q = u := by
  obtain ⟨_, h1⟩ := exists_ofInjective_eq_of_before (m := u) (x := liftConf q) (by
    intro k a b hk
    cases k using Fin.lastCases with
    | last =>
      rw [forall_lt_last]
      have h2 := h' a b hk
      have h3 := baseCell_le_iff.1 hu a b hk
      simpa [h2] using h3
    | cast k =>
      rw [forall_lt_castSucc]
      simpa using h k a b hk)
  exact h1

theorem eq_and_le_of_cellOf_le {u : Cell (c + 1) n} {q : Fin n → Fin c → ℝ} (h : cellOf q ≤ u)
    {k : Fin c} {a b : Fin n} (hk : u.Before k.castSucc a b) :
    (∀ j < k, q a j = q b j) ∧ q a k ≤ q b k := by
  have h1 := eq_and_le_of_ofInjective_le (hx := injective_liftConf q) h hk
  rw [forall_lt_castSucc] at h1
  simpa using h1

theorem eq_of_cellOf_le {u : Cell (c + 1) n} {q : Fin n → Fin c → ℝ} (h : cellOf q ≤ u)
    {a b : Fin n} (hk : u.Before (Fin.last c) a b) : q a = q b := by
  have h1 := (eq_and_le_of_ofInjective_le (hx := injective_liftConf q) h hk).1
  rw [forall_lt_last] at h1
  funext j
  simpa using h1 j

/-! ### The point of a cell in `W_n^{⊕c}` -/

/-- The mean of the values of `rankPoint u` in one coordinate. -/
noncomputable def rankMean (u : Cell (c + 1) n) (k : Fin c) : ℝ :=
  (∑ a, rankPoint u a k.castSucc) / n

/-- **The point of the cell `u` in `W_n^{⊕c}`**: the point `rankPoint u` without its last
coordinate, centred. -/
noncomputable def cellValue (u : Cell (c + 1) n) : Wsub n c :=
  ⟨fun a k => rankPoint u a k.castSucc - rankMean u k, by
    rw [mem_Wsub]
    change ∑ a, _ = _
    funext k
    rw [Finset.sum_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, rankMean]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hn.ne'), sub_self]
      rfl⟩

theorem cellValue_apply (u : Cell (c + 1) n) (a : Fin n) (k : Fin c) :
    (cellValue u : Fin n → Fin c → ℝ) a k = rankPoint u a k.castSucc - rankMean u k := rfl

theorem cellValue_smul (σ : Equiv.Perm (Fin n)) (u : Cell (c + 1) n) :
    cellValue (σ • u) = AKS.wsubRep σ (cellValue u) := by
  refine Subtype.ext ?_
  rw [AKS.coe_wsubRep_apply]
  funext a k
  have h : rankMean (σ • u) k = rankMean u k := by
    rw [rankMean, rankMean, rankPoint_smul]
    congr 1
    exact σ.symm.sum_comp fun a => rankPoint u a k.castSucc
  rw [cellValue_apply, h, rankPoint_smul]
  rfl

theorem before_rankPoint {u : Cell d n} {k : Fin d} {a b : Fin n} (h : u.Before k a b) :
    (∀ j < k, rankPoint u a j = rankPoint u b j) ∧ rankPoint u a k < rankPoint u b k := by
  rw [← ofInjective_rankPoint u] at h
  exact ConfigurationCell.before_ofInjective.1 h

/-- The point of a cell above `baseCell c n` lies in its stratum. -/
theorem cellOf_cellValue {u : Cell (c + 1) n} (hu : baseCell c n ≤ u) :
    cellOf (cellValue u : Fin n → Fin c → ℝ) = u := by
  refine cellOf_eq hu (fun k a b hk => ?_) (fun a b hk => ?_)
  · have h := before_rankPoint hk
    rw [forall_lt_castSucc] at h
    simpa [cellValue_apply] using h
  · have h := (before_rankPoint hk).1
    rw [forall_lt_last] at h
    funext k
    simp [cellValue_apply, h k]

/-! ### The conical stratification -/

theorem eq_zero_of_cellOf_eq_baseCell {v : Wsub n c}
    (hv : cellOf (v : Fin n → Fin c → ℝ) = baseCell c n) : v = 0 := by
  have h1 : ∀ a b, (v : Fin n → Fin c → ℝ) a = (v : Fin n → Fin c → ℝ) b := by
    have key : ∀ a b, a < b → (v : Fin n → Fin c → ℝ) a = (v : Fin n → Fin c → ℝ) b :=
      fun a b hab => eq_of_cellOf_le hv.le (before_baseCell.2 ⟨rfl, hab⟩)
    intro a b
    rcases lt_trichotomy a b with h | rfl | h
    exacts [key a b h, rfl, (key b a h).symm]
  have h2 : ∑ a, (v : Fin n → Fin c → ℝ) a = 0 := mem_Wsub.1 v.2
  refine Subtype.ext (funext fun a => ?_)
  rw [Finset.sum_congr rfl fun b _ => h1 b a, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ] at h2
  exact (smul_eq_zero.1 h2).resolve_left (Nat.cast_ne_zero.2 (Fin.pos a).ne')

theorem cellOf_add {p q : Fin n → Fin c → ℝ} (h : cellOf q ≤ cellOf p) :
    cellOf (p + q) = cellOf p := by
  refine cellOf_eq (baseCell_le_cellOf p) (fun k a b hk => ?_) (fun a b hk => ?_)
  · obtain ⟨h1, h2⟩ := before_cellOf_castSucc.1 hk
    obtain ⟨h3, h4⟩ := eq_and_le_of_cellOf_le h hk
    exact ⟨fun j hj => by simp [h1 j hj, h3 j hj], add_lt_add_of_lt_of_le h2 h4⟩
  · simp [eq_of_cellOf_le h hk, (before_cellOf_last.1 hk).1]

theorem cellOf_smul {t : ℝ} (ht : 0 < t) (p : Fin n → Fin c → ℝ) :
    cellOf (t • p) = cellOf p := by
  refine cellOf_eq (baseCell_le_cellOf p) (fun k a b hk => ?_) (fun a b hk => ?_)
  · obtain ⟨h1, h2⟩ := before_cellOf_castSucc.1 hk
    exact ⟨fun j hj => by simp [h1 j hj], by simpa using mul_lt_mul_of_pos_left h2 ht⟩
  · simp [(before_cellOf_last.1 hk).1]

/-- A ray from a point `q` in the direction `-p`, where `p` lies in the same stratum, leaves the
stratum through a smaller one. -/
theorem exists_cellOf_sub_lt {p q : Fin n → Fin c → ℝ} (h : cellOf p = cellOf q)
    (h0 : cellOf p ≠ baseCell c n) : ∃ t : ℝ, 0 < t ∧ cellOf (q - t • p) < cellOf p := by
  classical
  set u := cellOf p with hu
  have hp : ∀ {k : Fin c} {a b}, u.Before k.castSucc a b → _ := fun hk =>
    before_cellOf_castSucc.1 hk
  have hq : ∀ {k : Fin c} {a b}, u.Before k.castSucc a b →
      (∀ j < k, q a j = q b j) ∧ q a k < q b k := fun hk => by
    rw [h] at hk
    exact before_cellOf_castSucc.1 hk
  let S : Finset (Fin n × Fin n × Fin c) := univ.filter fun x => u.Before x.2.2.castSucc x.1 x.2.1
  let r : Fin n × Fin n × Fin c → ℝ := fun x =>
    (q x.2.1 x.2.2 - q x.1 x.2.2) / (p x.2.1 x.2.2 - p x.1 x.2.2)
  have hS : S.Nonempty := by
    by_contra hS
    refine h0 (cellOf_eq (baseCell_le_cellOf p) (q := 0) (fun k a b hk => ?_)
      fun a b _ => rfl).symm
    exact absurd ⟨(a, b, k), by simpa [S] using hk⟩ hS
  obtain ⟨⟨a₀, b₀, k₀⟩, hx₀, hmin⟩ := S.exists_min_image r hS
  have hk₀ : u.Before k₀.castSucc a₀ b₀ := by simpa [S] using hx₀
  set t := r (a₀, b₀, k₀) with ht
  have ht0 : 0 < t := div_pos (sub_pos.2 (hq hk₀).2) (sub_pos.2 (hp hk₀).2)
  refine ⟨t, ht0, lt_of_le_of_ne (ofInjective_le_of_forall _ fun k a b hk => ?_) fun heq => ?_⟩
  · cases k using Fin.lastCases with
    | last =>
      have h1 := (before_cellOf_last.1 hk).1
      have h2 : q a = q b := by
        rw [h] at hk
        exact (before_cellOf_last.1 hk).1
      have h3 := baseCell_le_iff.1 (baseCell_le_cellOf p) a b hk
      rw [forall_lt_last]
      exact ⟨fun j => by simp [h1, h2], by simpa using h3.le⟩
    | cast k =>
      rw [forall_lt_castSucc]
      refine ⟨fun j hj => by simp [(hp hk).1 j hj, (hq hk).1 j hj], ?_⟩
      have h1 : t ≤ (q b k - q a k) / (p b k - p a k) :=
        hmin (a, b, k) (by simpa [S] using hk)
      rw [le_div_iff₀ (sub_pos.2 (hp hk).2)] at h1
      simp only [liftConf_castSucc, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      linarith
  · rw [← heq] at hk₀
    have h1 := (before_cellOf_castSucc.1 hk₀).2
    have h2 : t * (p b₀ k₀ - p a₀ k₀) = q b₀ k₀ - q a₀ k₀ :=
      div_mul_cancel₀ _ (sub_pos.2 (hp (heq ▸ hk₀)).2).ne'
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h1
    linarith

/-- **The cells above `baseCell c n` form a conical stratification of `W_n^{⊕c}`.** -/
theorem isConeFan_cellOf (c n : ℕ) : IsConeFan (baseCell c n)
    (fun v : Wsub n c => cellOf (v : Fin n → Fin c → ℝ)) cellValue where
  base_le _ := baseCell_le_cellOf _
  cell_zero := rfl
  eq_zero _ := eq_zero_of_cellOf_eq_baseCell
  value_base := eq_zero_of_cellOf_eq_baseCell (cellOf_cellValue le_rfl)
  cell_value _ hu := cellOf_cellValue hu
  cell_add _ _ h := cellOf_add h
  cell_smul _ _ ht := cellOf_smul ht _
  exit _ _ h h0 := exists_cellOf_sub_lt h h0

end TopComb.ConvexEquipartitions
