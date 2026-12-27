module

public import TopComb.ConvexEquipartitions.TopChainSuspension
public import TopComb.TopObstruction.Bubble

@[expose] public section

/-!
# The value of the suspended chain on a simplexwise linear map

Let `V` be the sum of `W_n^{⊕c}` and a line with the trivial action, by an equivariant linear
isomorphism `T : W_n^{⊕c} × ℝ ≃ V`. The simplexwise linear map with the values `T (cellValue u, 1)`
at the cells and `T (0, ∓1)` at the poles has its zeros on the edges between the pole `false` and
the translates of `baseCell c n`. To move them into top faces, the values at the translates of
`baseCell c n` are changed: for a maximal chain `z` above `baseCell c n` the value at
`g • baseCell c n` is `-∑ i, g • cellValue (z i)` (`starValue`).

* `linMap_suspValue_ne_zero`: this map has no zeros on the faces that are not top-dimensional;
* `sum_suspCoeff_mul_obs`: **the pairing of the suspended chain with its obstruction cochain is
  `±1`**: the map has exactly one zero on the faces of the chain;
* `exists_suspValue`: **if `n` is a prime power, the obstruction cochain of this map is not the
  coboundary of an equivariant cochain.** This is the statement for later use.

## References

* P. V. M. Blagojević, G. M. Ziegler, *Convex equipartitions via equivariant obstruction theory*,
  Israel J. Math. 200 (2014), 49–77.
-/

noncomputable section

open Finset TopComb.TopObstruction

namespace TopComb.ConvexEquipartitions

open SuspCell

variable {c n m : ℕ}

/-- Every cell has a translate above `baseCell c n`. -/
theorem exists_baseCell_le_smul (u : Cell (c + 1) n) :
    ∃ g : Equiv.Perm (Fin n), baseCell c n ≤ g • u := by
  let r : Fin n → ℝ := fun a => rankPoint u a (Fin.last c)
  refine ⟨(Tuple.sort r)⁻¹, baseCell_le_iff.2 fun a b hab => ?_⟩
  have h1 : u.Before (Fin.last c) (Tuple.sort r a) (Tuple.sort r b) := by
    simpa [ConfigurationCell.smul_before] using hab
  have h2 : r (Tuple.sort r a) < r (Tuple.sort r b) := (before_rankPoint h1).2
  by_contra h3
  exact (Tuple.monotone_sort r (not_lt.1 h3)).not_gt h2

/-! ### The values at the cells -/

open scoped Classical in
/-- **The changed values**: at `g • baseCell c n` the image under `g` of
`-∑ i, cellValue (z i)`, and `cellValue u` at the other cells. -/
def starValue (z : Fin (m + 1) → Cell (c + 1) n) (u : Cell (c + 1) n) : Wsub n c :=
  if h : ∃ g : Equiv.Perm (Fin n), u = g • baseCell c n then
    AKS.wsubRep h.choose (-∑ i, cellValue (z i)) else cellValue u

theorem starValue_smul_baseCell (z : Fin (m + 1) → Cell (c + 1) n) (g : Equiv.Perm (Fin n)) :
    starValue z (g • baseCell c n) = AKS.wsubRep g (-∑ i, cellValue (z i)) := by
  have h : ∃ g' : Equiv.Perm (Fin n), g • baseCell c n = g' • baseCell c n := ⟨g, rfl⟩
  have h1 : h.choose = g := by
    have h2 := h.choose_spec
    rw [← inv_smul_eq_iff, ← mul_smul, ConfigurationCell.smul_eq_self_iff, mul_eq_one_iff_eq_inv,
      inv_inj] at h2
    exact h2
  rw [starValue, dite_eq_left h, h1]

theorem starValue_baseCell (z : Fin (m + 1) → Cell (c + 1) n) :
    starValue z (baseCell c n) = -∑ i, cellValue (z i) := by
  have h := starValue_smul_baseCell z 1
  rwa [one_smul, map_one] at h

theorem starValue_of_lt (z : Fin (m + 1) → Cell (c + 1) n) {u : Cell (c + 1) n}
    (hu : baseCell c n < u) : starValue z u = cellValue u := by
  refine dite_eq_right ?_
  rintro ⟨g, rfl⟩
  have h1 : g⁻¹ • baseCell c n ≤ baseCell c n := by
    simpa using ConfigurationCell.smul_le_smul g⁻¹ hu.le
  have h2 := ConfigurationCell.smul_eq_of_le h1
  rw [inv_smul_eq_iff] at h2
  exact hu.ne h2

theorem starValue_smul (z : Fin (m + 1) → Cell (c + 1) n) (g : Equiv.Perm (Fin n))
    (u : Cell (c + 1) n) : starValue z (g • u) = AKS.wsubRep g (starValue z u) := by
  by_cases h : ∃ g : Equiv.Perm (Fin n), u = g • baseCell c n
  · obtain ⟨g', rfl⟩ := h
    rw [← mul_smul, starValue_smul_baseCell, starValue_smul_baseCell, map_mul]
    rfl
  · have h' : ¬ ∃ g' : Equiv.Perm (Fin n), g • u = g' • baseCell c n := by
      rintro ⟨g', hg'⟩
      exact h ⟨g⁻¹ * g', by rw [mul_smul, ← hg', inv_smul_smul]⟩
    rw [starValue, starValue, dite_eq_right h, dite_eq_right h', cellValue_smul]

/-- **A nonnegative relation between the changed values over a chain above `baseCell c n`** has
equal coefficients at `baseCell c n` and at the elements of the chain `z`, and no other coefficients. -/
theorem relation_starValue {z : Fin (m + 1) → Cell (c + 1) n} (hz : StrictMono z)
    (hzτ : ∀ i, baseCell c n < z i) {β : Cell (c + 1) n → ℝ} (h0 : ∀ u, 0 ≤ β u)
    (hτ : ∀ u, β u ≠ 0 → baseCell c n ≤ u) (hch : ∀ u v, β u ≠ 0 → β v ≠ 0 → u ≤ v ∨ v ≤ u)
    (hsum : ∑ u, β u • starValue z u = 0) :
    (∀ i, β (z i) = β (baseCell c n)) ∧
      ∀ u, u ≠ baseCell c n → (∀ i, z i ≠ u) → β u = 0 := by
  let β' : Cell (c + 1) n → ℝ := Function.update β (baseCell c n) 0
  have hβ' : ∀ u, u ≠ baseCell c n → β' u = β u := fun u hu => Function.update_of_ne hu ..
  have hβ0 : β' (baseCell c n) = 0 := Function.update_self ..
  have hne : ∀ u, β' u ≠ 0 → β u ≠ 0 ∧ u ≠ baseCell c n := by
    intro u hu
    by_cases h1 : u = baseCell c n
    · exact absurd (h1 ▸ hβ0) hu
    · exact ⟨hβ' u h1 ▸ hu, h1⟩
  have hcc : ChainCombination (baseCell c n) β' := by
    refine ⟨fun u => ?_, fun u hu => lt_of_le_of_ne (hτ u (hne u hu).1) (hne u hu).2.symm,
      fun u v hu hv => hch u v (hne u hu).1 (hne v hv).1⟩
    by_cases h1 : u = baseCell c n
    · rw [h1, hβ0]
    · rw [hβ' u h1]; exact h0 u
  have hsum' : ∑ u, β' u • cellValue u =
      ∑ u, pushFun z (fun _ => β (baseCell c n)) u • cellValue u := by
    refine Eq.trans ?_ (sum_pushFun_smul z _ cellValue).symm
    rw [← Finset.smul_sum]
    rw [← Finset.add_sum_erase _ _ (mem_univ (baseCell c n)), starValue_baseCell, smul_neg,
      neg_add_eq_zero] at hsum
    rw [hsum, ← Finset.add_sum_erase _ _ (mem_univ (baseCell c n)), hβ0, zero_smul, zero_add]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [hβ' u (ne_of_mem_erase hu)]
    by_cases h1 : β u = 0
    · rw [h1, zero_smul, zero_smul]
    · rw [starValue_of_lt z (lt_of_le_of_ne (hτ u h1) (ne_of_mem_erase hu).symm)]
  have key := (isConeFan_cellOf c n).combination_unique hcc
    (chainCombination_pushFun (fun _ => h0 _) hzτ fun i j =>
      (le_total i j).imp (fun h => hz.monotone h) (fun h => hz.monotone h)) hsum'
  refine ⟨fun i => ?_, fun u hu hu' => ?_⟩
  · rw [← hβ' _ (hzτ i).ne', key, pushFun_apply hz.injective]
  · rw [← hβ' u hu, key, pushFun_of_forall_ne _ hu']

/-- A nonnegative relation between the changed values over a chain of cells has at least `m + 2`
terms, if it is not trivial. -/
theorem card_le_of_relation_starValue {z : Fin (m + 1) → Cell (c + 1) n} (hz : StrictMono z)
    (hzτ : ∀ i, baseCell c n < z i) {β : Cell (c + 1) n → ℝ} (h0 : ∀ u, 0 ≤ β u)
    (hne : ∃ u, β u ≠ 0) (hch : ∀ u v, β u ≠ 0 → β v ≠ 0 → u ≤ v ∨ v ≤ u)
    (hsum : ∑ u, β u • starValue z u = 0) : m + 2 ≤ (univ.filter fun u => β u ≠ 0).card := by
  classical
  -- translate the chain such that it lies above `baseCell c n`
  obtain ⟨u₀, hu₀, hmin⟩ := (univ.filter fun u => β u ≠ 0).exists_minimal
    (by obtain ⟨u, hu⟩ := hne; exact ⟨u, by simpa using hu⟩)
  obtain ⟨g, hg⟩ := exists_baseCell_le_smul u₀
  let β' : Cell (c + 1) n → ℝ := fun u => β (g⁻¹ • u)
  have hu₀' : β u₀ ≠ 0 := by simpa using hu₀
  have hle : ∀ u, β u ≠ 0 → u₀ ≤ u := fun u hu =>
    (hch u₀ u hu₀' hu).elim id fun h => hmin (by simpa using hu) h
  have hsum' : ∑ u, β' u • starValue z u = 0 := by
    have h1 := congrArg (AKS.wsubRep g) hsum
    rw [map_zero, map_sum] at h1
    rw [← h1]
    refine (Fintype.sum_equiv (MulAction.toPerm g) _ _ fun u => ?_).symm
    simp only [MulAction.toPerm_apply, β', inv_smul_smul, starValue_smul, map_smul]
  obtain ⟨h1, h2⟩ := relation_starValue hz hzτ (β := β') (fun u => h0 _)
    (fun u hu => hg.trans (by simpa using ConfigurationCell.smul_le_smul g (hle _ hu)))
    (fun u v hu hv => (hch _ _ hu hv).imp (ConfigurationCell.smul_le_smul_iff g⁻¹).1
      (ConfigurationCell.smul_le_smul_iff g⁻¹).1) hsum'
  have h3 : β' (baseCell c n) ≠ 0 := by
    intro h3
    have h4 : β' (g • u₀) ≠ 0 := by simpa [β'] using hu₀'
    refine h4 (by_contra fun _ => ?_)
    by_cases h5 : g • u₀ = baseCell c n
    · exact h4 (h5 ▸ h3)
    · by_cases h6 : ∃ i, z i = g • u₀
      · obtain ⟨i, hi⟩ := h6
        exact h4 (by rw [← hi, h1 i, h3])
      · push Not at h6
        exact h4 (h2 _ h5 h6)
  let w : Fin (m + 2) → Cell (c + 1) n := fun i => g⁻¹ • (Fin.cons (baseCell c n) z :
    Fin (m + 2) → Cell (c + 1) n) i
  have hw : Function.Injective w := (MulAction.injective g⁻¹).comp
    (Fin.strictMono_cons.2 ⟨hzτ, hz⟩).injective
  have h4 : univ.image w ⊆ univ.filter fun u => β u ≠ 0 := by
    intro u hu
    obtain ⟨i, -, rfl⟩ := mem_image.1 hu
    rw [mem_filter]
    refine ⟨mem_univ _, ?_⟩
    cases i using Fin.cases with
    | zero => exact h3
    | succ i => exact fun h => h3 ((h1 i).symm.trans h)
  simpa [card_image_of_injective _ hw] using card_le_card h4

/-! ### The values on the suspension -/

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The values of the simplexwise linear map at the vertices of the suspension:
`T (starValue z u, 1)` at the cells, `T (0, -1)` at the pole `false` and `T (0, 1)` at the pole `true`. -/
def suspValue (T : (Wsub n c × ℝ) ≃ₗ[ℝ] V) (z : Fin (m + 1) → Cell (c + 1) n) :
    SuspCell (c + 1) n → V
  | cell u => T (starValue z u, 1)
  | pole s => T (0, if s then 1 else -1)

theorem suspValue_smul {ρ : Equiv.Perm (Fin n) →* (V ≃L[ℝ] V)} {T : (Wsub n c × ℝ) ≃ₗ[ℝ] V}
    (hT : ∀ g w t, ρ g (T (w, t)) = T (AKS.wsubRep g w, t)) (z : Fin (m + 1) → Cell (c + 1) n)
    (g : Equiv.Perm (Fin n)) (x : SuspCell (c + 1) n) :
    suspValue T z (g • x) = ρ g (suspValue T z x) := by
  cases x with
  | cell u => rw [smul_cell, suspValue, suspValue, hT, starValue_smul]
  | pole s => rw [smul_pole, suspValue, hT, map_zero]

/-- The simplexwise linear map in coordinates. -/
theorem linMap_suspValue (T : (Wsub n c × ℝ) ≃ₗ[ℝ] V) (z : Fin (m + 1) → Cell (c + 1) n)
    (p : SuspCell (c + 1) n → ℝ) : linMap (suspValue T z) p =
      T (∑ u, p (cell u) • starValue z u,
        ∑ u, p (cell u) + p (pole true) - p (pole false)) := by
  rw [linMap, SuspCell.sum_eq, Fintype.sum_bool]
  simp only [suspValue, ← map_smul, ← map_sum, ← map_add]
  congr 1
  refine Prod.ext ?_ ?_
  · simp [Prod.fst_sum]
  · simp [Prod.snd_sum]
    ring

/-- **The simplexwise linear map has no zeros on the faces that are not top-dimensional.** -/
theorem linMap_suspValue_ne_zero (T : (Wsub n c × ℝ) ≃ₗ[ℝ] V)
    {z : Fin (m + 1) → Cell (c + 1) n} (hz : StrictMono z) (hzτ : ∀ i, baseCell c n < z i)
    {p : SuspCell (c + 1) n → ℝ} (hp : p ∈ Realization (suspComplex (c + 1) n))
    (hcard : (supp p).card ≤ m + 2) : linMap (suspValue T z) p ≠ 0 := by
  classical
  intro h
  obtain ⟨hp0, hp1, -, hch, hpole⟩ := hp
  rw [linMap_suspValue, LinearEquiv.map_eq_zero_iff, Prod.mk_eq_zero] at h
  obtain ⟨h1, h2⟩ := h
  rw [SuspCell.sum_eq, Fintype.sum_bool] at hp1
  have hS : 0 ≤ ∑ u, p (cell u) := Finset.sum_nonneg fun u _ => hp0 _
  have ht := hp0 (pole true)
  have hf : p (pole false) ≠ 0 := by
    intro h3
    linarith
  have hne : ∃ u, p (cell u) ≠ 0 := by
    by_contra! h3
    have h4 : p (pole true) ≠ 0 := by
      intro h4
      simp only [h3, Finset.sum_const_zero] at h2 hp1
      linarith
    exact Bool.noConfusion (hpole true false (mem_supp.2 h4) (mem_supp.2 hf))
  have h3 := card_le_of_relation_starValue hz hzτ (β := fun u => p (cell u)) (fun u => hp0 _) hne
    (fun u v hu hv => hch u v (mem_supp.2 hu) (mem_supp.2 hv)) h1
  have h4 : insert (pole false) ((univ.filter fun u => p (cell u) ≠ 0).image cell) ⊆ supp p := by
    intro x hx
    rcases mem_insert.1 hx with rfl | hx
    · exact mem_supp.2 hf
    · obtain ⟨u, hu, rfl⟩ := mem_image.1 hx
      exact mem_supp.2 (by simpa using hu)
  have h5 := card_le_card h4
  rw [card_insert_of_notMem (by simp), card_image_of_injective _ fun u v h => cell.inj h] at h5
  omega

/-! ### The pairing -/

section Pairing

variable (T : (Wsub n c × ℝ) ≃ₗ[ℝ] V) {z : Fin (m + 1) → Cell (c + 1) n}

private theorem sum_suspTuple (s : Bool) (f : Fin (m + 2) → Cell (c + 1) n)
    (α : Fin (m + 3) → ℝ) : ∑ i, α i • suspValue T z (suspTuple s f i) =
      T (∑ i, α (Fin.succ i) • starValue z (f i),
        ∑ i : Fin (m + 2), α (Fin.succ i) + α 0 * if s then 1 else -1) := by
  rw [Fin.sum_univ_succ]
  simp only [suspTuple_zero, suspTuple_succ, suspValue, ← map_smul, ← map_sum, ← map_add]
  congr 1
  refine Prod.ext ?_ ?_
  · simp [Prod.fst_sum]
  · simp [Prod.snd_sum]
    ring

/-- `0` is not in the image of a face with the pole `true`. -/
theorem not_inside_suspTuple_true (f : Fin (m + 2) → Cell (c + 1) n) :
    ¬ Inside fun i => suspValue T z (suspTuple true f i) := by
  rintro ⟨α, hα, -, hα0⟩
  rw [sum_suspTuple, LinearEquiv.map_eq_zero_iff, Prod.mk_eq_zero] at hα0
  have h1 : 0 < ∑ i : Fin (m + 2), α (Fin.succ i) :=
    Finset.sum_pos (fun i _ => hα _) univ_nonempty
  have h2 := hα0.2
  have h3 := hα 0
  simp only [ite_true, mul_one] at h2
  linarith

/-- `0` is in the image of the interior of only one face with the pole `false`. -/
theorem inside_suspTuple_false (hz : StrictMono z) (hzτ : ∀ i, baseCell c n < z i)
    {f : Fin (m + 2) → Cell (c + 1) n} (hf : StrictMono f) (hfτ : ∀ i, baseCell c n ≤ f i) :
    Inside (fun i => suspValue T z (suspTuple false f i)) ↔
      f = Fin.cons (baseCell c n) z := by
  classical
  have hw : StrictMono (Fin.cons (baseCell c n) z : Fin (m + 2) → Cell (c + 1) n) :=
    Fin.strictMono_cons.2 ⟨hzτ, hz⟩
  constructor
  · rintro ⟨α, hα, -, hα0⟩
    rw [sum_suspTuple, LinearEquiv.map_eq_zero_iff, Prod.mk_eq_zero] at hα0
    set β := pushFun f fun i => α (Fin.succ i)
    have hβf : ∀ i, β (f i) = α (Fin.succ i) := fun i => pushFun_apply hf.injective _ i
    have hβ : ∀ u, β u ≠ 0 → ∃ i, f i = u := fun u hu => exists_of_pushFun_ne_zero hu
    obtain ⟨h1, h2⟩ := relation_starValue hz hzτ (β := β)
      (fun u => Finset.sum_nonneg fun i _ => by split_ifs <;> simp [(hα _).le])
      (fun u hu => by obtain ⟨i, rfl⟩ := hβ u hu; exact hfτ i)
      (fun u v hu hv => by
        obtain ⟨i, rfl⟩ := hβ u hu
        obtain ⟨j, rfl⟩ := hβ v hv
        exact (le_total i j).imp (fun h => hf.monotone h) (fun h => hf.monotone h))
      ((sum_pushFun_smul _ _ _).trans hα0.1)
    have h3 : β (baseCell c n) ≠ 0 := by
      intro h3
      have h4 : β (f 0) ≠ 0 := by rw [hβf]; exact (hα _).ne'
      by_cases h5 : f 0 = baseCell c n
      · exact h4 (h5 ▸ h3)
      · by_cases h6 : ∃ i, z i = f 0
        · obtain ⟨i, hi⟩ := h6
          exact h4 (by rw [← hi, h1 i, h3])
        · push Not at h6
          exact h4 (h2 _ h5 h6)
    rw [← hf.range_inj_of_wellFoundedLT hw]
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨i, rfl⟩
      by_contra h4
      have h5 : β (f i) ≠ 0 := by rw [hβf]; exact (hα _).ne'
      refine h5 (h2 _ (fun h => h4 ⟨0, h.symm⟩) fun j hj => h4 ⟨j.succ, hj⟩)
    · rintro _ ⟨i, rfl⟩
      cases i using Fin.cases with
      | zero => exact hβ _ h3
      | succ i => exact hβ _ (by rw [Fin.cons_succ, h1 i]; exact h3)
  · rintro rfl
    have hm : (0 : ℝ) < 2 * (m + 2) := by positivity
    refine ⟨Fin.cons (1 / 2) fun _ => 1 / (2 * (m + 2)), fun i => ?_, ?_, ?_⟩
    · cases i using Fin.cases with
      | zero => simp
      | succ i => simpa using hm
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, Finset.sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      push_cast
      field_simp
      ring
    · rw [sum_suspTuple, LinearEquiv.map_eq_zero_iff, Prod.mk_eq_zero]
      constructor
      · simp only [Fin.cons_succ]
        rw [← Finset.smul_sum, Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        rw [starValue_baseCell, Finset.sum_congr rfl fun i _ => starValue_of_lt z (hzτ i),
          neg_add_cancel, smul_zero]
      · simp only [Fin.cons_zero, Fin.cons_succ, Finset.sum_const, card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        push_cast
        field_simp
        simp

variable [FiniteDimensional ℝ V] (b : Module.Basis (Fin (m + 2)) ℝ V)

/-- The images of the vertices of this face are affinely independent. -/
theorem hdet_suspTuple_ne_zero (hz : StrictMono z) (hzτ : ∀ i, baseCell c n < z i) :
    hdet b (fun i => suspValue T z (suspTuple false (Fin.cons (baseCell c n) z) i)) ≠ 0 := by
  rw [hdet_eq_det]
  refine det_ne_zero_of_linearIndependent b (Fintype.linearIndependent_iff.2 fun g hg => ?_)
  have h0 : ∀ i : Fin (m + 2), suspValue T z (suspTuple false (Fin.cons (baseCell c n) z) i.succ) -
      suspValue T z (suspTuple false (Fin.cons (baseCell c n) z) 0) =
        T (starValue z ((Fin.cons (baseCell c n) z : Fin (m + 2) → Cell (c + 1) n) i), 2) := by
    intro i
    rw [suspTuple_succ, suspTuple_zero, suspValue, suspValue, ← map_sub]
    congr 1
    refine Prod.ext (by simp) ?_
    norm_num
  simp only [h0, ← map_smul, ← map_sum] at hg
  rw [LinearEquiv.map_eq_zero_iff] at hg
  have h1 : ∑ i, g i • starValue z ((Fin.cons (baseCell c n) z : Fin (m + 2) → _) i) = 0 := by
    simpa [Prod.fst_sum] using congrArg Prod.fst hg
  have h2 : ∑ i, g i = 0 := by
    have := congrArg Prod.snd hg
    simp only [Prod.snd_sum, Prod.smul_snd, smul_eq_mul, Prod.snd_zero, ← Finset.sum_mul] at this
    linarith
  rw [Fin.sum_univ_succ] at h1
  simp only [Fin.cons_zero, Fin.cons_succ] at h1
  simp only [starValue_baseCell, starValue_of_lt z (hzτ _)] at h1
  rw [smul_neg, Finset.smul_sum, ← sub_eq_neg_add, ← Finset.sum_sub_distrib] at h1
  have h1' : ∑ i, (g i.succ - g 0) • cellValue (z i) = 0 :=
    (Finset.sum_congr rfl fun i _ => sub_smul _ _ _).trans h1
  have h3 := Fintype.linearIndependent_iff.1 ((isConeFan_cellOf c n).linearIndependent hz.injective
    hzτ fun i j => (le_total i j).imp (fun h => hz.monotone h) (fun h => hz.monotone h)) _ h1'
  have h4 : ∀ i, g i = g 0 := by
    intro i
    cases i using Fin.cases with
    | zero => rfl
    | succ i => exact sub_eq_zero.1 (h3 i)
  rw [Finset.sum_congr rfl fun i _ => h4 i, Finset.sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul] at h2
  intro i
  rw [h4 i]
  exact (mul_eq_zero.1 h2).resolve_left (Nat.cast_ne_zero.2 (Nat.succ_ne_zero _))

omit [FiniteDimensional ℝ V] in
/-- The obstruction cochain vanishes on faces without a zero in the interior. -/
theorem obs_linMap_eq_zero {U : Type*} [Fintype U] [DecidableEq U] {k : ℕ} [FiniteDimensional ℝ V]
    (b : Module.Basis (Fin (k + 1)) ℝ V) (y : U → V) {x : Fin (k + 2) → U}
    (h : ¬ Inside fun i => y (x i)) : obs b (linMap y) x = 0 := by
  refine TauCeti.brouwerDegree_eq_zero_of_forall_ne fun v hv hv0 => h ?_
  rw [linMap_chart] at hv0
  exact ⟨bary b v, hv, sum_bary b v, hv0⟩

/-- **The pairing of the suspended chain with the obstruction cochain of the simplexwise linear map
is `±1`.** -/
theorem sum_suspCoeff_mul_obs (b₀ : Module.Basis (Fin (m + 1)) ℝ (Wsub n c)) (hz : StrictMono z)
    (hzτ : ∀ i, baseCell c n < z i) :
    ∑ x, suspCoeff b₀ x * obs b (linMap (suspValue T z)) x = 1 ∨
      ∑ x, suspCoeff b₀ x * obs b (linMap (suspValue T z)) x = -1 := by
  classical
  have hw : StrictMono (Fin.cons (baseCell c n) z : Fin (m + 2) → Cell (c + 1) n) :=
    Fin.strictMono_cons.2 ⟨hzτ, hz⟩
  have hwτ : ∀ i, baseCell c n ≤ (Fin.cons (baseCell c n) z : Fin (m + 2) → Cell (c + 1) n) i := by
    intro i
    cases i using Fin.cases with
    | zero => exact le_rfl
    | succ i => exact (hzτ i).le
  rw [sum_suspCoeff_mul, Finset.sum_eq_single (Fin.cons (baseCell c n) z)]
  · rw [obs_linMap_eq_zero b _ (not_inside_suspTuple_true T _), sub_zero, obs_linMap b _ _
      (hdet_suspTuple_ne_zero T b hz hzτ), ite_eq_left ((inside_suspTuple_false T hz hzτ hw hwτ).2
        rfl)]
    have h1 := (isConeFan_cellOf c n).topCoeff_eq_one_or b₀ hw hwτ
    rcases (hdet_suspTuple_ne_zero T b hz hzτ).lt_or_gt with h2 | h2
    · rw [sign_neg h2]
      rcases h1 with h1 | h1 <;> simp [h1]
    · rw [sign_pos h2]
      rcases h1 with h1 | h1 <;> simp [h1]
  · intro f _ hf
    by_cases h1 : StrictMono f ∧ ∀ i, baseCell c n ≤ f i
    · rw [obs_linMap_eq_zero b _ (not_inside_suspTuple_true T _), obs_linMap_eq_zero b _ fun h =>
        hf ((inside_suspTuple_false T hz hzτ h1.1 h1.2).1 h), sub_zero, mul_zero]
    · rw [topCoeff, ite_eq_right h1, zero_mul]
  · simp

end Pairing

/-- **Equivariant values on the suspension with a nontrivial obstruction.** Let `n` be a power of
the prime `p`, and let the permutations act on `V ≅ W_n^{⊕c} × ℝ` by the given action on `W_n^{⊕c}` and
trivially on the line. There are equivariant values at the vertices of the suspension of the complex
of cells, namely `(0, -1)` and `(0, 1)` at the poles, such that the simplexwise linear map has no
zeros on the faces that are not top-dimensional, and such that its obstruction cochain is not the
coboundary of an equivariant cochain. -/
theorem exists_suspValue [FiniteDimensional ℝ V] {p k : ℕ} (hp : p.Prime) (hn : n = p ^ k)
    (b : Module.Basis (Fin (m + 2)) ℝ V) (ρ : Equiv.Perm (Fin n) →* (V ≃L[ℝ] V))
    (T : (Wsub n c × ℝ) ≃ₗ[ℝ] V) (hT : ∀ g w t, ρ g (T (w, t)) = T (AKS.wsubRep g w, t)) :
    ∃ y : SuspCell (c + 1) n → V, (∀ g x, y (g • x) = ρ g (y x)) ∧
      y (pole false) = T (0, -1) ∧ y (pole true) = T (0, 1) ∧
      (∀ q ∈ Realization (suspComplex (c + 1) n), (supp q).card ≤ m + 2 → linMap y q ≠ 0) ∧
      ∀ e : (Fin (m + 2) → SuspCell (c + 1) n) → ℤ, IsEqv ⊤ (chiDet ρ) e →
        ¬ ∀ x : Fin (m + 3) → SuspCell (c + 1) n, FaceTuple (suspComplex (c + 1) n) x →
          cobdry e x = obs b (linMap y) x := by
  have hdim : Module.finrank ℝ (Wsub n c) = m + 1 := by
    have h1 := T.finrank_eq
    rw [Module.finrank_prod, Module.finrank_self, Module.finrank_eq_card_basis b,
      Fintype.card_fin] at h1
    omega
  let b₀ : Module.Basis (Fin (m + 1)) ℝ (Wsub n c) := Module.finBasisOfFinrankEq ℝ _ hdim
  obtain ⟨z, hz, hzτ⟩ := (isConeFan_cellOf c n).exists_fullChain hdim.ge
  refine ⟨suspValue T z, suspValue_smul hT z, rfl, rfl,
    fun q hq hcard => linMap_suspValue_ne_zero T hz hzτ hq hcard, fun e he h => ?_⟩
  have h1 := dvd_sum_suspCoeff_mul_cobdry hp hn b₀ (chiDet_eq_of_prod ρ T hT) he
  have h2 : ∑ x, suspCoeff b₀ x * cobdry e x =
      ∑ x, suspCoeff b₀ x * obs b (linMap (suspValue T z)) x := by
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : suspCoeff b₀ x = 0
    · rw [hx, zero_mul, zero_mul]
    · rw [h x (faceTuple_of_suspCoeff_ne_zero hx)]
  rw [h2] at h1
  have h3 : (p : ℤ) ∣ 1 := by
    rcases sum_suspCoeff_mul_obs T b b₀ hz hzτ with h4 | h4
    · rwa [h4] at h1
    · rwa [h4, dvd_neg] at h1
  exact hp.one_lt.ne' (Int.natCast_dvd_natCast.1 (by simpa using h3) |> Nat.dvd_one.1)

end TopComb.ConvexEquipartitions
