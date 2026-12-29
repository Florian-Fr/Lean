module

public import TopComb.Polytopes.FacetRepresentation

/-!
# Transportation polytopes with two rows

The transportation polytope with margins `a ∈ ℝ^m` and `b ∈ ℝ^n` consists of the nonnegative
`m × n` matrices with row sums `a i` and column sums `b j`. This file describes the polytopes with
two rows, all column sums `2`, and odd row sums `2q + 1` and `2p + 1`, where `n = p + q + 1`.

* `TopComb.Polytopes.transportationPolytope`: the definition.
* `TopComb.Polytopes.isPolytope_transportationPolytope`: transportation polytopes are polytopes.
* `TopComb.Polytopes.affineDim_transportationPolytope_two`: the dimension is `p + q`.
* `TopComb.Polytopes.facets_transportationPolytope_two`: the facets are given by the equations
  `X i j = 0`, and different equations give different facets.
* `TopComb.Polytopes.exists_mem_transportationPolytope_two_iff`: the sets of entries that vanish
  simultaneously at some point of the polytope.

## References

* J. A. De Loera, S. Klee, *Not all simplicial polytopes are weakly vertex-decomposable*,
  arXiv:1203.1676, Section 2.2 and the proof of Theorem 3.1.
-/

@[expose] public section

open Set Convex

namespace TopComb.Polytopes

variable {m n : ℕ}

/-- **The transportation polytope with margins `a` and `b`**: the nonnegative matrices with row sums
`a i` and column sums `b j`. -/
def transportationPolytope (a : Fin m → ℝ) (b : Fin n → ℝ) : Set (Fin m → Fin n → ℝ) :=
  {X | (∀ i j, 0 ≤ X i j) ∧ (∀ i, ∑ j, X i j = a i) ∧ ∀ j, ∑ i, X i j = b j}

variable (m n) in
/-- The linear map that takes a matrix to its row sums and column sums. -/
def marginMap : (Fin m → Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ) × (Fin n → ℝ) where
  toFun X := (fun i => ∑ j, X i j, fun j => ∑ i, X i j)
  map_add' X Y := by simp [Finset.sum_add_distrib, Prod.ext_iff, funext_iff]
  map_smul' c X := by simp [Finset.mul_sum, Prod.ext_iff, funext_iff]

theorem marginMap_eq_iff {X : Fin m → Fin n → ℝ} {a : Fin m → ℝ} {b : Fin n → ℝ} :
    marginMap m n X = (a, b) ↔ (∀ i, ∑ j, X i j = a i) ∧ ∀ j, ∑ i, X i j = b j := by
  simp [marginMap, Prod.ext_iff, funext_iff]

/-- The function `X ↦ -X i j`. -/
noncomputable def negCell (s : Fin m × Fin n) : (Fin m → Fin n → ℝ) →ᴬ[ℝ] ℝ :=
  functionalSub (-(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) s.2).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => Fin n → ℝ) s.1)) 0

@[simp] theorem negCell_apply (s : Fin m × Fin n) (X : Fin m → Fin n → ℝ) :
    negCell s X = -X s.1 s.2 := by simp [negCell]

/-- The affine subspace of the matrices with the same row sums and column sums as `X₀`. -/
def marginSpace (X₀ : Fin m → Fin n → ℝ) : AffineSubspace ℝ (Fin m → Fin n → ℝ) :=
  AffineSubspace.mk' X₀ (LinearMap.ker (marginMap m n))

theorem mem_marginSpace {X₀ X : Fin m → Fin n → ℝ} {a : Fin m → ℝ} {b : Fin n → ℝ}
    (h₀ : marginMap m n X₀ = (a, b)) :
    X ∈ marginSpace X₀ ↔ (∀ i, ∑ j, X i j = a i) ∧ ∀ j, ∑ i, X i j = b j := by
  rw [marginSpace, AffineSubspace.mem_mk', vsub_eq_sub, LinearMap.sub_mem_ker_iff, h₀,
    marginMap_eq_iff]

theorem transportationPolytope_eq {X₀ : Fin m → Fin n → ℝ} {a : Fin m → ℝ} {b : Fin n → ℝ}
    (h₀ : marginMap m n X₀ = (a, b)) :
    transportationPolytope a b = {X | X ∈ marginSpace X₀ ∧ ∀ s, negCell s X ≤ 0} := by
  ext X
  simp only [transportationPolytope, mem_ofPred_eq, mem_marginSpace h₀, negCell_apply, neg_nonpos,
    Prod.forall]
  tauto

/-- **Transportation polytopes are polytopes.** -/
theorem isPolytope_transportationPolytope (a : Fin m → ℝ) (b : Fin n → ℝ) :
    IsPolytope (transportationPolytope a b) := by
  rcases (transportationPolytope a b).eq_empty_or_nonempty with h | ⟨X₀, hX₀⟩
  · rw [h]
    exact ⟨∅, by simp⟩
  rw [isPolytope_iff_isConvexPolyhedron_and_isBounded]
  constructor
  · rw [transportationPolytope_eq (marginMap_eq_iff.2 hX₀.2)]
    exact isConvexPolyhedron_of_affineSubspace _ _
  · refine (isCompact_univ_pi fun i => isCompact_univ_pi fun _ : Fin n =>
      isCompact_Icc (a := (0 : ℝ)) (b := a i)).isBounded.subset fun X hX i _ j _ => ⟨hX.1 i j, ?_⟩
    rw [← hX.2.1 i]
    exact Finset.single_le_sum (fun j _ => hX.1 i j) (Finset.mem_univ j)

/-! ### Two rows and column sums two -/

section Two

variable {p q : ℕ}

/-- The matrices with two rows, column sums `2` and first row `x`. -/
def twoRowMatrix (x : Fin n → ℝ) : Fin 2 → Fin n → ℝ := ![x, fun j => 2 - x j]

theorem marginMap_twoRowMatrix {x : Fin n → ℝ} {c c' : ℝ} (hx : ∑ j, x j = c)
    (hc : c + c' = 2 * n) : marginMap 2 n (twoRowMatrix x) = (![c, c'], fun _ => 2) := by
  rw [marginMap_eq_iff]
  constructor
  · intro i
    fin_cases i
    · simpa [twoRowMatrix] using hx
    · simp only [twoRowMatrix, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Finset.sum_sub_distrib, hx]
      simp
      linarith
  · intro j
    simp [twoRowMatrix, Fin.sum_univ_two]

/-- The dimension of the space of the matrices with two rows and with row sums and column sums
`0`. -/
theorem finrank_ker_marginMap_two (n : ℕ) :
    Module.finrank ℝ (LinearMap.ker (marginMap 2 (n + 1))) = n := by
  let σ : (Fin (n + 1) → ℝ) →ₗ[ℝ] ℝ := ∑ j, LinearMap.proj j
  have hσ : ∀ x, σ x = ∑ j, x j := fun x => by simp [σ]
  let L : (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin 2 → Fin (n + 1) → ℝ) := LinearMap.pi ![.id, -.id]
  have hL0 : ∀ x, L x 0 = x := fun x => rfl
  have hL1 : ∀ x, L x 1 = -x := fun x => rfl
  have hLinj : Function.Injective L := fun x y h => by rw [← hL0 x, h, hL0]
  have h1 : LinearMap.ker (marginMap 2 (n + 1)) = (LinearMap.ker σ).map L := by
    ext X
    rw [LinearMap.mem_ker, show (0 : (Fin 2 → ℝ) × (Fin (n + 1) → ℝ)) = (0, 0) from rfl,
      marginMap_eq_iff, Submodule.mem_map]
    constructor
    · rintro ⟨h2, h3⟩
      refine ⟨X 0, (hσ _).trans (h2 0), ?_⟩
      ext i j
      have h4 := h3 j
      rw [Fin.sum_univ_two] at h4
      fin_cases i
      · rfl
      · change (-X 0) j = X 1 j
        rw [Pi.neg_apply]
        simp only [Pi.zero_apply] at h4
        linarith
    · rintro ⟨x, hx, rfl⟩
      rw [LinearMap.mem_ker, hσ] at hx
      refine ⟨fun i => ?_, fun j => ?_⟩
      · fin_cases i
        · exact hx
        · change ∑ j, (-x) j = 0
          simp [hx]
      · rw [Fin.sum_univ_two, hL0, hL1]
        simp
  have h2 : LinearMap.range σ = ⊤ := by
    refine LinearMap.range_eq_top.2 fun c => ⟨Pi.single 0 c, ?_⟩
    rw [hσ, Finset.sum_pi_single']
    simp
  have h3 := LinearMap.finrank_range_add_finrank_ker σ
  rw [h2, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at h3
  rw [h1, ← (Submodule.equivMapOfInjective L hLinj _).finrank_eq]
  omega

/-- The margins of the transportation polytopes with two rows, `p + q + 1` columns, row sums
`2q + 1` and `2p + 1`, and column sums `2`. -/
noncomputable def oddRowSums (p q : ℕ) : Fin 2 → ℝ := ![2 * q + 1, 2 * p + 1]

theorem marginMap_twoRowMatrix_odd {x : Fin (p + q + 1) → ℝ} (hx : ∑ j, x j = 2 * q + 1) :
    marginMap 2 (p + q + 1) (twoRowMatrix x) = (oddRowSums p q, fun _ => 2) :=
  marginMap_twoRowMatrix hx (by push_cast; ring)

theorem negCell_twoRowMatrix_neg {x : Fin n → ℝ} {s : Fin 2 × Fin n}
    (h0 : s.1 = 0 → 0 < x s.2) (h1 : s.1 = 1 → x s.2 < 2) : negCell s (twoRowMatrix x) < 0 := by
  obtain ⟨i, j⟩ := s
  rw [negCell_apply, neg_lt_zero]
  fin_cases i
  · exact h0 rfl
  · exact sub_pos.2 (h1 rfl)

variable (p q) in
/-- The matrix with constant rows. -/
noncomputable def oddCenter : Fin 2 → Fin (p + q + 1) → ℝ :=
  twoRowMatrix fun _ => (2 * q + 1) / (p + q + 1)

theorem marginMap_oddCenter :
    marginMap 2 (p + q + 1) (oddCenter p q) = (oddRowSums p q, fun _ => 2) := by
  refine marginMap_twoRowMatrix_odd ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  have : (p + q + 1 : ℝ) ≠ 0 := by positivity
  field_simp

theorem exists_strict_oddCenter :
    ∃ X ∈ marginSpace (oddCenter p q), ∀ s, negCell s X < 0 := by
  have h : (0 : ℝ) < p + q + 1 := by positivity
  refine ⟨oddCenter p q, AffineSubspace.self_mem_mk' _ _, fun s =>
    negCell_twoRowMatrix_neg (fun _ => by positivity) fun _ => ?_⟩
  rw [div_lt_iff₀ h]
  have : (0 : ℝ) ≤ p := by positivity
  linarith

/-- **The dimension** of the transportation polytope with row sums `2q + 1` and `2p + 1` and with
`p + q + 1` columns of sum `2` is `p + q`. -/
theorem affineDim_transportationPolytope_two (p q : ℕ) :
    affineDim (transportationPolytope (oddRowSums p q) fun _ : Fin (p + q + 1) => 2) = p + q := by
  rw [affineDim, ← direction_affineSpan, affineSpan_eq_of_strict
    (transportationPolytope_eq marginMap_oddCenter) exists_strict_oddCenter, marginSpace,
    AffineSubspace.direction_mk', finrank_ker_marginMap_two]

/-- For `p, q ≥ 1` there is a matrix with the given margins in which exactly one prescribed entry is
`0` and all other entries are positive. -/
theorem exists_single_zero_oddRowSums (hp : 1 ≤ p) (hq : 1 ≤ q) (s : Fin 2 × Fin (p + q + 1)) :
    ∃ X ∈ marginSpace (oddCenter p q), negCell s X = 0 ∧ ∀ t, t ≠ s → negCell t X < 0 := by
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hpq : (0 : ℝ) < p + q := by linarith
  -- the first row has the entry `u` in the column of `s` and the entry `c` in all other columns
  have key : ∀ (j₀ : Fin (p + q + 1)) (u c : ℝ), u + (p + q) * c = 2 * q + 1 →
      twoRowMatrix (fun j => if j = j₀ then u else c) ∈ marginSpace (oddCenter p q) := by
    intro j₀ u c h
    refine (mem_marginSpace marginMap_oddCenter).2 (marginMap_eq_iff.1
      (marginMap_twoRowMatrix_odd ?_))
    have h1 : ∀ j : Fin (p + q + 1),
        (if j = j₀ then u else c) = (if j = j₀ then u - c else 0) + c :=
      fun j => by split_ifs <;> ring
    rw [Finset.sum_congr rfl fun j _ => h1 j, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp only [Finset.mem_univ, ite_true]
    push_cast
    linarith
  obtain ⟨i, j₀⟩ := s
  have hrow : i = 0 ∨ i = 1 := by omega
  rcases hrow with rfl | rfl
  · refine ⟨_, key j₀ 0 ((2 * q + 1) / (p + q)) (by field_simp; ring), ?_, fun t ht => ?_⟩
    · simp [twoRowMatrix]
    · refine negCell_twoRowMatrix_neg (fun h => ?_) fun h => ?_
      · rw [ite_eq_right fun h' => ht (Prod.ext h h')]
        positivity
      · split_ifs
        · norm_num
        · rw [div_lt_iff₀ hpq]
          linarith
  · refine ⟨_, key j₀ 2 ((2 * q - 1) / (p + q)) (by field_simp; ring), ?_, fun t ht => ?_⟩
    · simp [twoRowMatrix]
    · refine negCell_twoRowMatrix_neg (fun h => ?_) fun h => ?_
      · split_ifs
        · norm_num
        · exact div_pos (by linarith) hpq
      · rw [ite_eq_right fun h' => ht (Prod.ext h h'), div_lt_iff₀ hpq]
        linarith

/-- **The facets** of the transportation polytope with row sums `2q + 1` and `2p + 1`, `p, q ≥ 1`,
and with `p + q + 1` columns of sum `2` are the sets `{X | X i j = 0}`, one for every entry. -/
theorem facets_transportationPolytope_two (hp : 1 ≤ p) (hq : 1 ≤ q) :
    (Function.Injective fun s : Fin 2 × Fin (p + q + 1) =>
      {X ∈ transportationPolytope (oddRowSums p q) fun _ => 2 | X s.1 s.2 = 0}) ∧
    {H | IsFacet (transportationPolytope (oddRowSums p q) fun _ : Fin (p + q + 1) => 2) H} =
      range fun s : Fin 2 × Fin (p + q + 1) =>
        {X ∈ transportationPolytope (oddRowSums p q) fun _ => 2 | X s.1 s.2 = 0} := by
  simpa only [negCell_apply, neg_eq_zero] using facets_eq_of_strict
    (transportationPolytope_eq (marginMap_oddCenter (p := p) (q := q))) exists_strict_oddCenter
    (exists_single_zero_oddRowSums hp hq)

/-- **The sets of entries that vanish at a common point** of the transportation polytope with row
sums `2q + 1` and `2p + 1` and with `p + q + 1` columns of sum `2`: there are no two entries of the
same column, at most `p` entries of the first row and at most `q` entries of the second row. -/
theorem exists_mem_transportationPolytope_two_iff (S : Finset (Fin 2 × Fin (p + q + 1))) :
    (∃ X ∈ transportationPolytope (oddRowSums p q) fun _ : Fin (p + q + 1) => 2,
      ∀ s ∈ S, X s.1 s.2 = 0) ↔
    (∀ s ∈ S, ∀ t ∈ S, s.2 = t.2 → s = t) ∧
      ∀ i, (S.filter fun s => s.1 = i).card ≤ (![p, q] : Fin 2 → ℕ) i := by
  classical
  constructor
  · rintro ⟨X, ⟨hX0, hXa, hXb⟩, hS⟩
    have hsum : ∀ j, X 0 j + X 1 j = 2 := fun j => by
      simpa [Fin.sum_univ_two] using hXb j
    have hcol : ∀ s ∈ S, ∀ t ∈ S, s.2 = t.2 → s = t := by
      rintro ⟨i, j⟩ hs ⟨i', j'⟩ ht h
      dsimp only at h
      subst h
      by_contra hne
      have h1 := hS _ hs
      have h2 := hS _ ht
      have h3 := hsum j
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
        rcases (by omega : i' = 0 ∨ i' = 1) with rfl | rfl <;> simp_all
    have hcount : ∀ i i' : Fin 2, (∀ j, X i j = 0 → X i' j = 2) →
        (2 : ℝ) * (S.filter fun s => s.1 = i).card ≤ oddRowSums p q i' := by
      intro i i' h
      rw [← hXa i']
      have h' : ∀ s ∈ S.filter (fun s => s.1 = i), X i' s.2 = 2 := fun s hs => by
        obtain ⟨hs', rfl⟩ := Finset.mem_filter.1 hs
        exact h s.2 (hS s hs')
      calc (2 : ℝ) * (S.filter fun s => s.1 = i).card
          = ∑ s ∈ S.filter (fun s => s.1 = i), X i' s.2 := by
            rw [Finset.sum_congr rfl h', Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ = ∑ j ∈ (S.filter fun s => s.1 = i).image Prod.snd, X i' j := by
            rw [Finset.sum_image]
            exact fun s hs t ht h =>
              hcol s (Finset.mem_filter.1 hs).1 t (Finset.mem_filter.1 ht).1 h
        _ ≤ ∑ j, X i' j :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ => hX0 i' j
    refine ⟨hcol, fun i => ?_⟩
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · have h1 : (2 : ℝ) * (S.filter fun s => s.1 = 0).card ≤ 2 * p + 1 :=
        hcount 0 1 fun j h => by linarith [hsum j]
      have h2 : 2 * (S.filter fun s => s.1 = 0).card ≤ 2 * p + 1 := by
        exact_mod_cast h1
      change _ ≤ p
      omega
    · have h1 : (2 : ℝ) * (S.filter fun s => s.1 = 1).card ≤ 2 * q + 1 :=
        hcount 1 0 fun j h => by linarith [hsum j]
      have h2 : 2 * (S.filter fun s => s.1 = 1).card ≤ 2 * q + 1 := by
        exact_mod_cast h1
      change _ ≤ q
      omega
  · rintro ⟨hcol, hcard⟩
    let A : Fin 2 → Finset (Fin (p + q + 1)) := fun i => (S.filter fun s => s.1 = i).image Prod.snd
    have hmA : ∀ i j, j ∈ A i ↔ (i, j) ∈ S := by
      intro i j
      simp only [A, Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨⟨i', j'⟩, ⟨h, rfl⟩, rfl⟩
        exact h
      · exact fun h => ⟨_, ⟨h, rfl⟩, rfl⟩
    have hA0 : (A 0).card ≤ p := Finset.card_image_le.trans (hcard 0)
    have hA1 : (A 1).card ≤ q := Finset.card_image_le.trans (hcard 1)
    have hdisj : Disjoint (A 0) (A 1) := Finset.disjoint_left.2 fun j h0 h1 => by
      have := hcol _ ((hmA 0 j).1 h0) _ ((hmA 1 j).1 h1) rfl
      simp at this
    let R : Finset (Fin (p + q + 1)) := (A 0 ∪ A 1)ᶜ
    have hR : R.card + ((A 0).card + (A 1).card) = p + q + 1 := by
      rw [← Finset.card_union_of_disjoint hdisj, Finset.card_compl_add_card, Fintype.card_fin]
    have hR0 : (0 : ℝ) < R.card := by
      have : 0 < R.card := by omega
      exact_mod_cast this
    have hR' : (R.card : ℝ) + ((A 0).card + (A 1).card) = p + q + 1 := by exact_mod_cast hR
    have hA0' : ((A 0).card : ℝ) ≤ p := by exact_mod_cast hA0
    have hA1' : ((A 1).card : ℝ) ≤ q := by exact_mod_cast hA1
    let c : ℝ := (2 * q + 1 - 2 * (A 1).card) / R.card
    have hc0 : 0 ≤ c := div_nonneg (by linarith) hR0.le
    have hc2 : c ≤ 2 := by
      rw [div_le_iff₀ hR0]
      linarith
    let x : Fin (p + q + 1) → ℝ := fun j => (if j ∈ A 1 then 2 else 0) + if j ∈ R then c else 0
    have hx : ∑ j, x j = 2 * q + 1 := by
      simp only [x, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
        nsmul_eq_mul, c]
      field_simp
      ring
    have hxval : ∀ j, x j = 0 ∧ j ∈ A 0 ∨ x j = 2 ∧ j ∈ A 1 ∨ x j = c := by
      intro j
      by_cases h0 : j ∈ A 0
      · have h1 : j ∉ A 1 := Finset.disjoint_left.1 hdisj h0
        exact .inl ⟨by simp [x, R, h0, h1], h0⟩
      · by_cases h1 : j ∈ A 1
        · exact .inr (.inl ⟨by simp [x, R, h1], h1⟩)
        · exact .inr (.inr (by simp [x, R, h0, h1]))
    refine ⟨twoRowMatrix x, ⟨fun i j => ?_, marginMap_eq_iff.1 (marginMap_twoRowMatrix_odd hx)⟩, ?_⟩
    · have h1 : 0 ≤ x j ∧ x j ≤ 2 := by
        rcases hxval j with ⟨h, -⟩ | ⟨h, -⟩ | h <;> rw [h]
        exacts [⟨le_rfl, zero_le_two⟩, ⟨zero_le_two, le_rfl⟩, ⟨hc0, hc2⟩]
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
      · exact h1.1
      · exact sub_nonneg.2 h1.2
    · rintro ⟨i, j⟩ hs
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
      · have h0 := (hmA 0 j).2 hs
        have h1 : j ∉ A 1 := Finset.disjoint_left.1 hdisj h0
        change x j = 0
        simp [x, R, h0, h1]
      · have h1 := (hmA 1 j).2 hs
        change 2 - x j = 0
        simp [x, R, h1]

end Two

end TopComb.Polytopes
