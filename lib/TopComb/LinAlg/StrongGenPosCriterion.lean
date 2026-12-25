module

public import TopComb.LinAlg.PerlesSigron

@[expose] public section

/-!
# Fewer conditions for strong general position (Perles–Sigron)

Points `p 0, …, p (m - 1)` of `ℝ^d` are in strong general position (`TopComb.StrongGenPos`) if for
all pairwise disjoint index sets `F_1, …, F_r` the affine hulls of `p(F_1), …, p(F_r)` meet in
codimension `min (d + 1, ∑ (d - dim aff p(F_ν)))`, where the empty set has codimension `d + 1`.
This file reduces the number of conditions, after M. A. Perles and M. Sigron, *Strong general
position*, arXiv:1409.2899.

* `GenPos p`: every at most `d + 1` of the points are affinely independent (general position).
* `StrongGenPos.genPos`: strong general position implies general position.
* `strongGenPos_iff_of_genPos`: Theorem 2.2 of the paper. For points in general position it
  suffices to consider pairwise disjoint `F_1, …, F_r` with `2 ≤ r ≤ d + 1` and
  `|F_ν| = d + 1 - ε_ν`, `1 ≤ ε_ν ≤ d`. The affine hulls have to meet in a single point if
  `∑ ε_ν = d`, and to have no common point if `∑ ε_ν = d + 1`, or if `F_1 ∪ ⋯ ∪ F_r` is the whole
  set and `d + 1 < ∑ ε_ν ≤ d + min ε_ν`.
* `strongGenPos_iff_of_le_card`: for at least `d (d + 1)` points the last clause can be omitted.

## Proof outline

The affine hull of `p(S)` is the trace of the span `V(S)` of the vectors `(1, p j)`, `j ∈ S`, on
the hyperplane `x₀ = 1`. In general position `V(S)` has codimension `d + 1 - |S|` for
`|S| ≤ d + 1`. Three reductions are used.

* A family with `∑ ε_ν > d` has a minimal subfamily with this property, and in a minimal one every
  `ε_ν` is at least `∑ ε - d`. If some point is not used, it can be added to one of the sets as
  long as `∑ ε > d + 1`, which only enlarges the intersection.
* If `∑ ε_ν < d`, removing one point from one of the sets increases `∑ ε` by one and lowers the
  dimension of the intersection by at most one.
* Empty sets, and sets with more than `d` points, play no role.
-/

noncomputable section

open Finset Module Submodule

namespace TopComb

namespace StrongGP

variable {m d : ℕ}

/-- The span of the vectors `(1, p j)`, `j ∈ S`. -/
def hullLift (p : Fin m → Fin d → ℝ) (S : Finset (Fin m)) : Submodule ℝ (W d) :=
  span ℝ ((ιA d ∘ p) '' ↑S)

theorem hullLift_mono (p : Fin m → Fin d → ℝ) {S T : Finset (Fin m)} (h : S ⊆ T) :
    hullLift p S ≤ hullLift p T :=
  span_mono (Set.image_mono (Finset.coe_subset.2 h))

theorem hullLift_insert (p : Fin m → Fin d → ℝ) (S : Finset (Fin m)) (j : Fin m) :
    hullLift p (insert j S) = hullLift p S ⊔ ℝ ∙ (ιA d (p j)) := by
  rw [hullLift, Finset.coe_insert, Set.image_insert_eq, span_insert, sup_comm]
  rfl

theorem affA_iInf_hullLift {κ : Type*} (p : Fin m → Fin d → ℝ) (F : κ → Finset (Fin m)) :
    affA (⨅ i, hullLift p (F i)) = ⨅ i, affineSpan ℝ (p '' ↑(F i)) := by
  rw [affA_iInf]
  exact iInf_congr fun i => affA_span p _

theorem acodim_affineSpan (p : Fin m → Fin d → ℝ) (S : Finset (Fin m)) :
    acodim d (affineSpan ℝ (p '' ↑S)) = codim d (hullLift p S) := by
  rw [← affA_span]
  exact acodim_affA_span (fun j => by simp) S

/-- The codimension of an intersection is at most the sum of the codimensions. -/
theorem codim_iInf_le {κ : Type*} [Fintype κ] (V : κ → Submodule ℝ (W d)) :
    codim d (⨅ i, V i) ≤ ∑ i, codim d (V i) := by
  classical
  have key : ∀ s : Finset κ, codim d (⨅ i ∈ s, V i) ≤ ∑ i ∈ s, codim d (V i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [codim_top]
    | insert a s ha ih =>
      rw [Finset.iInf_insert, Finset.sum_insert ha]
      have h := Submodule.finrank_sup_add_finrank_inf_eq (V a) (⨅ i ∈ s, V i)
      have := finrank_le_W (V a ⊔ ⨅ i ∈ s, V i)
      unfold codim at *
      omega
  simpa using key univ

theorem codim_eq_succ_iff {V : Submodule ℝ (W d)} : codim d V = d + 1 ↔ V = ⊥ := by
  rw [← Submodule.finrank_eq_zero (R := ℝ), codim]
  have := finrank_le_W V
  omega

/-- The affine hulls of the sets `p(F_i)` have no common point if and only if the intersection
of the spans lies in the hyperplane `x₀ = 0`. -/
theorem iInf_eq_bot_iff {κ : Type*} (p : Fin m → Fin d → ℝ) (F : κ → Finset (Fin m)) :
    (⨅ i, affineSpan ℝ (p '' (F i : Set (Fin m)))) = ⊥ ↔ ⨅ i, hullLift p (F i) ≤ H0 d := by
  rw [← affA_iInf_hullLift]
  constructor
  · intro h
    by_contra hc
    have h1 := acodim_affA (⨅ i, hullLift p (F i))
    rw [ite_eq_right hc, h] at h1
    simp only [acodim, ↓reduceIte] at h1
    exact hc (codim_eq_succ_iff.1 h1.symm ▸ bot_le)
  · intro h
    by_contra hc
    obtain ⟨a, ha⟩ := (AffineSubspace.nonempty_iff_ne_bot _).2 hc
    have := mem_H0.1 (h (mem_affA.1 ha))
    simp at this

/-- Strong general position in terms of the spans of the vectors `(1, p j)`. -/
theorem strongGenPos_iff_hullLift (p : Fin m → Fin d → ℝ) :
    StrongGenPos p ↔ ∀ (k : ℕ) (F : Fin k → Finset (Fin m)),
      (∀ i j, i ≠ j → Disjoint (F i) (F j)) →
      (d < ∑ i, codim d (hullLift p (F i)) → ⨅ i, hullLift p (F i) ≤ H0 d) ∧
      (∑ i, codim d (hullLift p (F i)) ≤ d → ¬ (⨅ i, hullLift p (F i) ≤ H0 d) ∧
        codim d (⨅ i, hullLift p (F i)) = ∑ i, codim d (hullLift p (F i))) := by
  unfold StrongGenPos
  refine forall_congr' fun k => forall_congr' fun F => forall_congr' fun _ => ?_
  rw [← affA_iInf_hullLift, acodim_affA]
  simp only [acodim_affineSpan]
  have hle := codim_iInf_le fun i => hullLift p (F i)
  have hbot : codim d (⨅ i, hullLift p (F i)) = d + 1 → ⨅ i, hullLift p (F i) ≤ H0 d :=
    fun h => codim_eq_succ_iff.1 h ▸ bot_le
  generalize ∑ i, codim d (hullLift p (F i)) = σ at hle ⊢
  split_ifs with h
  · simp only [h, not_true_eq_false, false_and, implies_true, true_and]
    grind
  · simp only [h, not_false_eq_true, true_and]
    have hne := mt hbot h
    have : codim d (⨅ i, hullLift p (F i)) ≤ d + 1 := Nat.sub_le _ _
    grind

end StrongGP

open StrongGP

variable {m d : ℕ}

/-- General position: every at most `d + 1` of the points are affinely independent. -/
def GenPos (p : Fin m → Fin d → ℝ) : Prop :=
  ∀ T : Finset (Fin m), #T ≤ d + 1 → AffineIndependent ℝ fun i : T => p i

/-- In general position the span of the vectors `(1, p j)`, `j ∈ S`, has dimension
`min (|S|, d + 1)`. -/
theorem GenPos.finrank_hullLift {p : Fin m → Fin d → ℝ} (hp : GenPos p) (S : Finset (Fin m)) :
    finrank ℝ ↥(hullLift p S) = min #S (d + 1) := by
  classical
  have key : ∀ S : Finset (Fin m), #S ≤ d + 1 → finrank ℝ ↥(hullLift p S) = #S := by
    intro S hS
    rcases S.eq_empty_or_nonempty with rfl | hne
    · rw [hullLift, Finset.coe_empty, Set.image_empty, span_empty, finrank_bot, card_empty]
    have h1 := acodim_affineSpan p S
    have hnb : affineSpan ℝ (p '' (S : Set (Fin m))) ≠ ⊥ := by
      rw [ne_eq, affineSpan_eq_bot]
      exact ((Finset.coe_nonempty.2 hne).image p).ne_empty
    have hpos := hne.card_pos
    have h2 := (hp S hS).finrank_vectorSpan (n := #S - 1) (by simp; omega)
    have hr : Set.range (fun i : S => p i) = p '' (S : Set (Fin m)) := by
      ext x; simp
    rw [hr] at h2
    rw [acodim, ite_eq_right hnb, direction_affineSpan, h2, codim] at h1
    have := finrank_le_W (hullLift p S)
    omega
  rcases le_total #S (d + 1) with h | h
  · rw [key S h, min_eq_left h]
  · obtain ⟨T, hTS, hT⟩ := Finset.exists_subset_card_eq h
    have h1 := key T hT.le
    have h2 := Submodule.finrank_mono (hullLift_mono p hTS)
    have h3 := finrank_le_W (hullLift p S)
    omega

theorem GenPos.codim_hullLift {p : Fin m → Fin d → ℝ} (hp : GenPos p) (S : Finset (Fin m)) :
    codim d (hullLift p S) = d + 1 - #S := by
  rw [codim, hp.finrank_hullLift]
  omega

/-- The remark after Definition 2.1 of arXiv:1409.2899: strong general position implies general
position. -/
theorem StrongGenPos.genPos {p : Fin m → Fin d → ℝ} (hp : StrongGenPos p) : GenPos p := by
  classical
  intro T
  induction T using Finset.induction_on with
  | empty => exact fun _ => affineIndependent_of_subsingleton ℝ _
  | insert a T ha ih =>
    intro hT
    rw [card_insert_of_notMem ha] at hT
    have hTi := ih (by omega)
    have hnot : p a ∉ affineSpan ℝ (p '' (T : Set (Fin m))) := by
      intro hmem
      rcases T.eq_empty_or_nonempty with rfl | hne
      · rw [Finset.coe_empty, Set.image_empty, AffineSubspace.span_empty] at hmem
        exact AffineSubspace.notMem_bot ℝ _ _ hmem
      have hpos := hne.card_pos
      have h := hp 2 ![{a}, T] (by
        intro i j hij
        fin_cases i <;> fin_cases j <;> simp_all [Finset.disjoint_singleton_left,
          Finset.disjoint_singleton_right])
      have hnb : (⨅ i, affineSpan ℝ (p '' ((![{a}, T] : Fin 2 → Finset (Fin m)) i :
          Set (Fin m)))) ≠ ⊥ := by
        refine (AffineSubspace.nonempty_iff_ne_bot _).1 ⟨p a, ?_⟩
        rw [SetLike.mem_coe, AffineSubspace.mem_iInf_iff]
        intro i
        fin_cases i
        · exact subset_affineSpan ℝ _ (by simp)
        · exact hmem
      have hnbT : affineSpan ℝ (p '' (T : Set (Fin m))) ≠ ⊥ := by
        rw [ne_eq, affineSpan_eq_bot]
        exact ((Finset.coe_nonempty.2 hne).image p).ne_empty
      have hr : Set.range (fun i : T => p i) = p '' (T : Set (Fin m)) := by
        ext x; simp
      have h2 := hTi.finrank_vectorSpan (n := #T - 1) (by simp; omega)
      rw [hr] at h2
      have ha' : acodim d (affineSpan ℝ (p '' (({a} : Finset (Fin m)) : Set (Fin m)))) = d := by
        rw [acodim_affineSpan, codim, hullLift, Finset.coe_singleton, Set.image_singleton,
          finrank_span_singleton]
        · omega
        · intro h0
          have := congrFun h0 0
          simp at this
      have hT' : acodim d (affineSpan ℝ (p '' (T : Set (Fin m)))) = d - (#T - 1) := by
        rw [acodim, ite_eq_right hnbT, direction_affineSpan, h2]
      rw [Fin.sum_univ_two] at h
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h
      rw [ha', hT', acodim, ite_eq_right hnb] at h
      omega
    refine AffineIndependent.affineIndependent_of_notMem_span
      (i := ⟨a, mem_insert_self a T⟩) ?_ ?_
    · let e : {y : ↥(insert a T) // y ≠ ⟨a, mem_insert_self a T⟩} ↪ T :=
        ⟨fun y => ⟨y.1.1, (mem_insert.1 y.1.2).resolve_left fun h => y.2 (Subtype.ext h)⟩,
          fun x y h => Subtype.ext (Subtype.ext (congrArg (fun z : T => (z : Fin m)) h))⟩
      exact hTi.comp_embedding e
    · refine fun h => hnot (affineSpan_mono ℝ ?_ h)
      rintro _ ⟨y, hy, rfl⟩
      exact ⟨y.1, (mem_insert.1 y.2).resolve_left fun h => hy (Subtype.ext h), rfl⟩

/-! ### The reductions -/

namespace StrongGP

/-- Disjoint nonempty sets of at most `d` indices, the only families that play a role. -/
structure Admissible {κ : Type} (d : ℕ) (F : κ → Finset (Fin m)) : Prop where
  disjoint : Pairwise fun i j => Disjoint (F i) (F j)
  nonempty : ∀ i, (F i).Nonempty
  card_le : ∀ i, #(F i) ≤ d

/-- The number `∑ ε_ν` for `ε_ν = d + 1 - |F_ν|`. -/
def defect {κ : Type} [Fintype κ] (d : ℕ) (F : κ → Finset (Fin m)) : ℕ :=
  ∑ i, (d + 1 - #(F i))

variable {p : Fin m → Fin d → ℝ}

theorem GenPos.sum_codim (hp : GenPos p) {κ : Type} [Fintype κ] (F : κ → Finset (Fin m)) :
    ∑ i, codim d (hullLift p (F i)) = defect d F :=
  Finset.sum_congr rfl fun i _ => hp.codim_hullLift (F i)

/-- Changing one member of a family changes the defect by the change of its summand. -/
theorem defect_update {κ : Type} [Fintype κ] [DecidableEq κ] (F : κ → Finset (Fin m)) (μ : κ)
    (T : Finset (Fin m)) :
    defect d (Function.update F μ T) + (d + 1 - #(F μ)) = defect d F + (d + 1 - #T) := by
  unfold defect
  rw [← Finset.add_sum_erase _ _ (mem_univ μ), ← Finset.add_sum_erase univ _ (mem_univ μ)]
  have : ∑ i ∈ univ.erase μ, (d + 1 - #(Function.update F μ T i)) =
      ∑ i ∈ univ.erase μ, (d + 1 - #(F i)) :=
    Finset.sum_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [this, Function.update_self]
  omega

theorem Admissible.update {κ : Type} [DecidableEq κ] {F : κ → Finset (Fin m)}
    (hF : Admissible d F) (μ : κ) {T : Finset (Fin m)} (hT : T.Nonempty) (hTd : #T ≤ d)
    (hdisj : ∀ i, i ≠ μ → Disjoint (F i) T) : Admissible d (Function.update F μ T) where
  disjoint := by
    intro i j hij
    by_cases hi : i = μ
    · subst hi
      rw [Function.update_self, Function.update_of_ne hij.symm]
      exact (hdisj j hij.symm).symm
    · rw [Function.update_of_ne hi]
      by_cases hj : j = μ
      · subst hj
        rw [Function.update_self]
        exact hdisj i hi
      · rw [Function.update_of_ne hj]
        exact hF.disjoint hij
  nonempty i := by
    by_cases hi : i = μ
    · subst hi; rwa [Function.update_self]
    · rw [Function.update_of_ne hi]; exact hF.nonempty i
  card_le i := by
    by_cases hi : i = μ
    · subst hi; rwa [Function.update_self]
    · rw [Function.update_of_ne hi]; exact hF.card_le i

theorem le_defect {κ : Type} [Fintype κ] {F : κ → Finset (Fin m)} (i : κ) :
    d + 1 - #(F i) ≤ defect d F :=
  Finset.single_le_sum (f := fun i => d + 1 - #(F i)) (fun _ _ => Nat.zero_le _) (mem_univ i)

/-- The conditions of the criterion, for families indexed by any finite type. -/
structure Conditions (p : Fin m → Fin d → ℝ) : Prop where
  point : ∀ (κ : Type) [Fintype κ] (F : κ → Finset (Fin m)), Admissible d F →
    2 ≤ Fintype.card κ → Fintype.card κ ≤ d + 1 → defect d F = d →
    ¬ (⨅ i, hullLift p (F i) ≤ H0 d) ∧ codim d (⨅ i, hullLift p (F i)) = d
  empty : ∀ (κ : Type) [Fintype κ] (F : κ → Finset (Fin m)), Admissible d F →
    2 ≤ Fintype.card κ → Fintype.card κ ≤ d + 1 → defect d F = d + 1 →
    ⨅ i, hullLift p (F i) ≤ H0 d
  whole : ∀ (κ : Type) [Fintype κ] (F : κ → Finset (Fin m)), Admissible d F →
    2 ≤ Fintype.card κ → Fintype.card κ ≤ d + 1 → d + 1 < defect d F →
    (∀ i, defect d F ≤ d + (d + 1 - #(F i))) → (∀ j, ∃ i, j ∈ F i) →
    ⨅ i, hullLift p (F i) ≤ H0 d

/-- A family with `d < ∑ ε_ν ≤ d + min ε_ν` has empty intersection: as long as `∑ ε_ν > d + 1` and
some point is not used, this point can be added to one of the sets. -/
theorem Conditions.le_H0_of_minimal (hC : Conditions p) {κ : Type} [Fintype κ] :
    ∀ (s : ℕ) (F : κ → Finset (Fin m)), Admissible d F → defect d F = s → d < s →
      (∀ i, s ≤ d + (d + 1 - #(F i))) → ⨅ i, hullLift p (F i) ≤ H0 d := by
  classical
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro F hF hs hds hmin
    have hge : ∀ i, 1 ≤ d + 1 - #(F i) := fun i => by have := hF.card_le i; omega
    have hcard : Fintype.card κ ≤ s := by
      rw [← hs, defect, Fintype.card, Finset.card_eq_sum_ones]
      exact Finset.sum_le_sum fun i _ => hge i
    have hle1 : ∀ i, d + 1 - #(F i) ≤ d := fun i => by
      have := (hF.nonempty i).card_pos
      omega
    have h2 : 2 ≤ Fintype.card κ := by
      by_contra h
      have : Subsingleton κ := Fintype.card_le_one_iff_subsingleton.1 (by omega)
      rcases isEmpty_or_nonempty κ with h0 | ⟨⟨i⟩⟩
      · simp only [defect, Finset.univ_eq_empty, Finset.sum_empty] at hs
        omega
      · rw [defect, Fintype.sum_subsingleton _ i] at hs
        have := hle1 i
        omega
    have hcard' : Fintype.card κ ≤ d + 1 := by
      obtain ⟨i⟩ : Nonempty κ := Fintype.card_pos_iff.1 (by omega)
      have h1 : Fintype.card κ - 1 ≤ ∑ j ∈ univ.erase i, (d + 1 - #(F j)) := by
        rw [← Finset.card_univ, ← Finset.card_erase_of_mem (mem_univ i), Finset.card_eq_sum_ones]
        exact Finset.sum_le_sum fun j _ => hge j
      have h3 := Finset.add_sum_erase univ (fun j => d + 1 - #(F j)) (mem_univ i)
      have h4 := hmin i
      change _ = defect d F at h3
      omega
    rcases Nat.eq_or_lt_of_le hds with h1 | h1
    · exact hC.empty κ F hF h2 hcard' (by omega)
    by_cases hall : ∀ j, ∃ i, j ∈ F i
    · exact hC.whole κ F hF h2 hcard' (by omega) (fun i => hs ▸ hmin i) hall
    push Not at hall
    obtain ⟨q, hq⟩ := hall
    obtain ⟨μ, hμ⟩ : ∃ μ, 2 ≤ d + 1 - #(F μ) := by
      by_contra h
      push Not at h
      have : defect d F = Fintype.card κ := by
        rw [defect, Fintype.card, Finset.card_eq_sum_ones]
        refine Finset.sum_congr rfl fun i _ => ?_
        have := hge i
        have := h i
        omega
      omega
    have hins : #(insert q (F μ)) = #(F μ) + 1 := card_insert_of_notMem (hq μ)
    have hup := defect_update (d := d) F μ (insert q (F μ))
    rw [hins, hs] at hup
    have hF' : Admissible d (Function.update F μ (insert q (F μ))) :=
      hF.update μ (insert_nonempty _ _) (by omega) fun i hi =>
        Finset.disjoint_insert_right.2 ⟨hq i, hF.disjoint hi⟩
    refine le_trans (iInf_mono fun i => ?_) (ih (s - 1) (by omega) _ hF' (by omega) (by omega)
      fun i => ?_)
    · by_cases hi : i = μ
      · subst hi
        rw [Function.update_self]
        exact hullLift_mono p (subset_insert _ _)
      · rw [Function.update_of_ne hi]
    · by_cases hi : i = μ
      · subst hi
        rw [Function.update_self, hins]
        have := hmin i
        omega
      · rw [Function.update_of_ne hi]
        have := hmin i
        omega

/-- A family with `∑ ε_ν > d` has empty intersection. -/
theorem Conditions.le_H0 (hC : Conditions p) {κ : Type} [Fintype κ] {F : κ → Finset (Fin m)}
    (hF : Admissible d F) (hd : d < defect d F) : ⨅ i, hullLift p (F i) ≤ H0 d := by
  classical
  obtain ⟨R, hRd, hR⟩ : ∃ R : Finset κ, d < ∑ i ∈ R, (d + 1 - #(F i)) ∧
      ∀ i ∈ R, ¬ d < ∑ j ∈ R.erase i, (d + 1 - #(F j)) := by
    obtain ⟨R, -, hR⟩ := exists_minimal_le_of_wellFoundedLT
      (fun R : Finset κ => d < ∑ i ∈ R, (d + 1 - #(F i))) univ hd
    exact ⟨R, hR.prop, fun i hi h =>
      Finset.notMem_erase i R (hR.le_of_le h (Finset.erase_subset _ _) hi)⟩
  have hsum : defect d (fun i : R => F i) = ∑ i ∈ R, (d + 1 - #(F i)) :=
    Finset.sum_coe_sort R fun i => d + 1 - #(F i)
  have hmin : ∀ i : R, defect d (fun i : R => F i) ≤ d + (d + 1 - #(F i)) := by
    intro i
    have h1 := hR i.1 i.2
    have h2 := Finset.add_sum_erase R (fun j => d + 1 - #(F j)) i.2
    omega
  have hF' : Admissible d fun i : R => F i :=
    ⟨fun i j hij => hF.disjoint fun h => hij (Subtype.ext h), fun i => hF.nonempty i,
      fun i => hF.card_le i⟩
  have hd' : d < defect d (fun i : R => F i) := by
    rw [hsum]
    exact hRd
  have h := hC.le_H0_of_minimal (defect d fun i : R => F i) (fun i : R => F i) hF' rfl hd' hmin
  exact (le_iInf fun i : R => iInf_le (fun i => hullLift p (F i)) i.1).trans h

/-- A nonempty family with `∑ ε_ν ≤ d` has intersection of codimension `∑ ε_ν`. -/
theorem Conditions.codim_eq (hC : Conditions p) (hp : GenPos p) {κ : Type} [Fintype κ]
    [Nonempty κ] : ∀ (n : ℕ) (F : κ → Finset (Fin m)), Admissible d F → defect d F + n = d →
      ¬ (⨅ i, hullLift p (F i) ≤ H0 d) ∧
        codim d (⨅ i, hullLift p (F i)) = defect d F := by
  classical
  intro n
  induction n with
  | zero =>
    intro F hF hs
    rw [add_zero] at hs
    by_cases h2 : 2 ≤ Fintype.card κ
    · refine hs.symm ▸ hC.point κ F hF h2 ?_ hs
      refine le_trans ?_ (hs.le.trans (Nat.le_succ d))
      rw [defect, Fintype.card, Finset.card_eq_sum_ones]
      refine Finset.sum_le_sum fun i _ => ?_
      have := hF.card_le i
      omega
    · have : Subsingleton κ := Fintype.card_le_one_iff_subsingleton.1 (by omega)
      obtain ⟨i⟩ := ‹Nonempty κ›
      have hinf : (⨅ j, hullLift p (F j)) = hullLift p (F i) :=
        le_antisymm (iInf_le _ i) (le_iInf fun j => Subsingleton.elim i j ▸ le_rfl)
      rw [hinf, hp.codim_hullLift, defect, Fintype.sum_subsingleton _ i]
      refine ⟨fun h => ?_, rfl⟩
      obtain ⟨j, hj⟩ := hF.nonempty i
      have := mem_H0.1 (h (subset_span ⟨j, hj, rfl⟩))
      simp at this
  | succ n ih =>
    intro F hF hs
    obtain ⟨μ, hμ⟩ : ∃ μ, 2 ≤ #(F μ) := by
      by_contra h
      push Not at h
      obtain ⟨i⟩ := ‹Nonempty κ›
      have h1 := le_defect (d := d) (F := F) i
      have := h i
      omega
    obtain ⟨q, hq⟩ : (F μ).Nonempty := hF.nonempty μ
    have her : #((F μ).erase q) = #(F μ) - 1 := card_erase_of_mem hq
    have hup := defect_update (d := d) F μ ((F μ).erase q)
    have hcμ := hF.card_le μ
    have hF' : Admissible d (Function.update F μ ((F μ).erase q)) :=
      hF.update μ (Finset.card_pos.1 (by omega)) (by omega) fun i hi =>
        (hF.disjoint hi).mono_right (Finset.erase_subset _ _)
    obtain ⟨h1, h2⟩ := ih _ hF' (by omega)
    set F' := Function.update F μ ((F μ).erase q) with hF'def
    set W := ⨅ i, hullLift p (F i) with hW
    set V := hullLift p ((F μ).erase q) with hV
    have hWF' : (⨅ i, hullLift p (F' i)) = W ⊓ V := by
      refine le_antisymm (le_inf (iInf_mono fun i => ?_) ?_) (le_iInf fun i => ?_)
      · by_cases hi : i = μ
        · subst hi
          rw [hF'def, Function.update_self]
          exact hullLift_mono p (Finset.erase_subset _ _)
        · rw [hF'def, Function.update_of_ne hi]
      · refine (iInf_le _ μ).trans ?_
        rw [hF'def, Function.update_self]
      · by_cases hi : i = μ
        · subst hi
          rw [hF'def, Function.update_self]
          exact inf_le_right
        · rw [hF'def, Function.update_of_ne hi]
          exact inf_le_left.trans (iInf_le _ i)
    refine ⟨fun h => h1 (hWF'.le.trans (inf_le_left.trans h)), ?_⟩
    have hle := codim_iInf_le fun i => hullLift p (F i)
    rw [GenPos.sum_codim hp] at hle
    have h3 := Submodule.finrank_sup_add_finrank_inf_eq W V
    have h4 : finrank ℝ ↥(W ⊔ V) ≤ finrank ℝ ↥(hullLift p (F μ)) :=
      Submodule.finrank_mono (sup_le (iInf_le _ μ) (hullLift_mono p (Finset.erase_subset _ _)))
    have h5 := hp.finrank_hullLift (F μ)
    have h6 := hp.finrank_hullLift ((F μ).erase q)
    rw [min_eq_left (by omega)] at h5 h6
    change finrank ℝ ↥V = _ at h6
    rw [hWF'] at h2
    have := finrank_le_W W
    have := finrank_le_W (W ⊓ V)
    change codim d W ≤ _ at hle
    unfold codim at hle h2 ⊢
    omega

/-- The conditions suffice for strong general position. -/
theorem Conditions.strongGenPos (hC : Conditions p) (hp : GenPos p) : StrongGenPos p := by
  classical
  rw [strongGenPos_iff_hullLift]
  intro k F hdisj
  rw [GenPos.sum_codim hp]
  by_cases hne : ∀ i, (F i).Nonempty
  swap
  · push Not at hne
    obtain ⟨i, hi⟩ := hne
    have h1 := le_defect (d := d) (F := F) i
    rw [hi, card_empty] at h1
    refine ⟨fun _ => (iInf_le _ i).trans ?_, fun h => by omega⟩
    rw [hi, hullLift, Finset.coe_empty, Set.image_empty, span_empty]
    exact bot_le
  let κ := {i : Fin k // #(F i) ≤ d}
  let G : κ → Finset (Fin m) := fun i => F i
  have hG : Admissible d G := ⟨fun i j hij => hdisj _ _ fun h => hij (Subtype.ext h),
    fun i => hne i, fun i => i.2⟩
  have htop : ∀ i, ¬ #(F i) ≤ d → hullLift p (F i) = ⊤ := by
    intro i hi
    have h1 := hp.finrank_hullLift (F i)
    rw [min_eq_right (by omega)] at h1
    exact Submodule.eq_top_of_finrank_eq (h1.trans finrank_W.symm)
  have hinf : (⨅ i, hullLift p (F i)) = ⨅ i, hullLift p (G i) := by
    refine le_antisymm (le_iInf fun i => iInf_le _ i.1) (le_iInf fun i => ?_)
    by_cases hi : #(F i) ≤ d
    · exact iInf_le (fun i => hullLift p (G i)) ⟨i, hi⟩
    · exact htop i hi ▸ le_top
  have hsum : defect d F = defect d G := by
    unfold defect
    rw [← Finset.sum_filter_of_ne (p := fun i => #(F i) ≤ d) fun i _ hi => by omega]
    exact Finset.sum_subtype _ (by simp) _
  rw [hinf, hsum]
  refine ⟨fun h => hC.le_H0 hG h, fun h => ?_⟩
  rcases isEmpty_or_nonempty κ with h0 | h0
  · rw [iInf_of_empty, defect, Finset.univ_eq_empty, Finset.sum_empty, codim_top]
    exact ⟨fun h => H0_ne_top (top_le_iff.1 h), rfl⟩
  · exact hC.codim_eq hp (d - defect d G) G hG (by omega)

end StrongGP

/-! ### The criterion -/

/-- Theorem 2.2 of M. A. Perles and M. Sigron, *Strong general position*, arXiv:1409.2899. Points
`p 0, …, p (m - 1)` in general position in `ℝ^d` are in strong general position if and only if the
following holds for all pairwise disjoint index sets `F_1, …, F_r` with `2 ≤ r ≤ d + 1` and
`1 ≤ |F_ν| ≤ d`, where `ε_ν = d + 1 - |F_ν|`:

* if `∑ ε_ν = d`, the affine hulls of the sets `p(F_ν)` have exactly one common point;
* if `∑ ε_ν = d + 1`, or if `d + 1 < ∑ ε_ν ≤ d + min ε_ν` and the sets `F_ν` cover all indices,
  the affine hulls have no common point. -/
theorem strongGenPos_iff_of_genPos {p : Fin m → Fin d → ℝ} (hp : GenPos p) :
    StrongGenPos p ↔ ∀ (r : ℕ) (F : Fin r → Finset (Fin m)), 2 ≤ r → r ≤ d + 1 →
      (∀ i j, i ≠ j → Disjoint (F i) (F j)) → (∀ i, 1 ≤ #(F i) ∧ #(F i) ≤ d) →
      (∑ i, (d + 1 - #(F i)) = d →
        ∃ x, (⋂ i, (affineSpan ℝ (p '' ↑(F i)) : Set (Fin d → ℝ))) = {x}) ∧
      (∑ i, (d + 1 - #(F i)) = d + 1 →
        (⋂ i, (affineSpan ℝ (p '' ↑(F i)) : Set (Fin d → ℝ))) = ∅) ∧
      (univ.biUnion F = univ → d + 1 < ∑ i, (d + 1 - #(F i)) →
        (∀ i, ∑ j, (d + 1 - #(F j)) ≤ d + (d + 1 - #(F i))) →
        (⋂ i, (affineSpan ℝ (p '' ↑(F i)) : Set (Fin d → ℝ))) = ∅) := by
  classical
  have hset : ∀ {κ : Type} (F : κ → Finset (Fin m)),
      (⋂ i, (affineSpan ℝ (p '' ↑(F i)) : Set (Fin d → ℝ))) =
        ((⨅ i, affineSpan ℝ (p '' ↑(F i)) : AffineSubspace ℝ (Fin d → ℝ)) : Set (Fin d → ℝ)) :=
    fun F => (AffineSubspace.coe_iInf _).symm
  have hemp : ∀ {κ : Type} (F : κ → Finset (Fin m)),
      (⋂ i, (affineSpan ℝ (p '' ↑(F i)) : Set (Fin d → ℝ))) = ∅ ↔
        ⨅ i, hullLift p (F i) ≤ H0 d := by
    intro κ F
    rw [hset, ← iInf_eq_bot_iff, ← AffineSubspace.bot_coe ℝ (Fin d → ℝ), SetLike.coe_set_eq]
  constructor
  · intro h r F hr hrd hdisj hF
    have h1 := (strongGenPos_iff_hullLift p).1 h r F hdisj
    rw [GenPos.sum_codim hp] at h1
    refine ⟨fun hs => ?_, fun hs => (hemp F).2 (h1.1 (by unfold defect; omega)),
      fun _ hs _ => (hemp F).2 (h1.1 (by unfold defect; omega))⟩
    obtain ⟨h2, h3⟩ := h1.2 hs.le
    have h4 := acodim_affA (⨅ i, hullLift p (F i))
    rw [ite_eq_right h2, h3, affA_iInf_hullLift] at h4
    change _ = ∑ i, (d + 1 - #(F i)) at h4
    have h5 := mt (iInf_eq_bot_iff p F).1 h2
    rw [acodim, ite_eq_right h5, hs] at h4
    obtain ⟨x, hx⟩ := (AffineSubspace.nonempty_iff_ne_bot _).2 h5
    have h6 : finrank ℝ (⨅ i, affineSpan ℝ (p '' (F i : Set (Fin m)))).direction ≤ d :=
      (Submodule.finrank_le _).trans (by simp)
    have hdir : (⨅ i, affineSpan ℝ (p '' (F i : Set (Fin m)))).direction = ⊥ := by
      rcases Nat.eq_zero_or_pos d with rfl | hd
      · exact Submodule.eq_bot_of_subsingleton
      · rw [← Submodule.finrank_eq_zero (R := ℝ)]
        omega
    refine ⟨x, ?_⟩
    rw [hset]
    ext y
    rw [Set.mem_singleton_iff, SetLike.mem_coe]
    refine ⟨fun hy => ?_, fun hy => hy ▸ hx⟩
    have := AffineSubspace.vsub_mem_direction hy hx
    rwa [hdir, Submodule.mem_bot, vsub_eq_zero_iff_eq] at this
  · intro h
    refine Conditions.strongGenPos ⟨?_, ?_, ?_⟩ hp
    · intro κ _ F hF h2 hd hs
      let e := Fintype.equivFin κ
      have hinf : (⨅ i, hullLift p (F i)) = ⨅ i, hullLift p (F (e.symm i)) :=
        (e.symm.iInf_comp (g := fun i => hullLift p (F i))).symm
      have hsum : ∑ i, (d + 1 - #(F (e.symm i))) = d :=
        (e.symm.sum_comp fun i => d + 1 - #(F i)).trans hs
      obtain ⟨x, hx⟩ := (h _ (fun i => F (e.symm i)) h2 hd
        (fun i j hij => hF.disjoint fun h => hij (e.symm.injective h))
        (fun i => ⟨(hF.nonempty _).card_pos, hF.card_le _⟩)).1 hsum
      have hnot : ¬ ⨅ i, hullLift p (F (e.symm i)) ≤ H0 d := by
        rw [← hemp, hx]
        exact Set.singleton_ne_empty x
      rw [hinf]
      refine ⟨hnot, ?_⟩
      have h4 := acodim_affA (⨅ i, hullLift p (F (e.symm i)))
      rw [hset] at hx
      have hbot : (⨅ i, affineSpan ℝ (p '' (F (e.symm i) : Set (Fin m)))) ≠ ⊥ :=
        (AffineSubspace.nonempty_iff_ne_bot _).1 (hx ▸ Set.singleton_nonempty x)
      have hdir : (⨅ i, affineSpan ℝ (p '' (F (e.symm i) : Set (Fin m)))).direction = ⊥ := by
        rw [AffineSubspace.direction_eq_vectorSpan, hx, vectorSpan_singleton]
      rw [ite_eq_right hnot, affA_iInf_hullLift, acodim, ite_eq_right hbot, hdir,
        finrank_bot] at h4
      exact h4.symm
    · intro κ _ F hF h2 hd hs
      let e := Fintype.equivFin κ
      have hinf : (⨅ i, hullLift p (F i)) = ⨅ i, hullLift p (F (e.symm i)) :=
        (e.symm.iInf_comp (g := fun i => hullLift p (F i))).symm
      rw [hinf, ← hemp]
      exact (h _ (fun i => F (e.symm i)) h2 hd
        (fun i j hij => hF.disjoint fun h => hij (e.symm.injective h))
        (fun i => ⟨(hF.nonempty _).card_pos, hF.card_le _⟩)).2.1
        ((e.symm.sum_comp fun i => d + 1 - #(F i)).trans hs)
    · intro κ _ F hF h2 hd hs hmin hall
      let e := Fintype.equivFin κ
      have hinf : (⨅ i, hullLift p (F i)) = ⨅ i, hullLift p (F (e.symm i)) :=
        (e.symm.iInf_comp (g := fun i => hullLift p (F i))).symm
      have hsum : ∑ i, (d + 1 - #(F (e.symm i))) = defect d F :=
        e.symm.sum_comp fun i => d + 1 - #(F i)
      rw [hinf, ← hemp]
      refine (h _ (fun i => F (e.symm i)) h2 hd
        (fun i j hij => hF.disjoint fun h => hij (e.symm.injective h))
        (fun i => ⟨(hF.nonempty _).card_pos, hF.card_le _⟩)).2.2 ?_ (hsum ▸ hs)
        (fun i => hsum ▸ hmin _)
      refine Finset.eq_univ_of_forall fun j => ?_
      obtain ⟨i, hi⟩ := hall j
      exact mem_biUnion.2 ⟨e i, mem_univ _, by simpa using hi⟩

/-- Remark (b) after Theorem 2.2 of arXiv:1409.2899: for at least `d (d + 1)` points in general
position it suffices to consider the families with `∑ ε_ν = d` and with `∑ ε_ν = d + 1`. -/
theorem strongGenPos_iff_of_le_card {p : Fin m → Fin d → ℝ} (hp : GenPos p)
    (hm : d * (d + 1) ≤ m) :
    StrongGenPos p ↔ ∀ (r : ℕ) (F : Fin r → Finset (Fin m)), 2 ≤ r → r ≤ d + 1 →
      (∀ i j, i ≠ j → Disjoint (F i) (F j)) → (∀ i, 1 ≤ #(F i) ∧ #(F i) ≤ d) →
      (∑ i, (d + 1 - #(F i)) = d →
        ∃ x, (⋂ i, (affineSpan ℝ (p '' ↑(F i)) : Set (Fin d → ℝ))) = {x}) ∧
      (∑ i, (d + 1 - #(F i)) = d + 1 →
        (⋂ i, (affineSpan ℝ (p '' ↑(F i)) : Set (Fin d → ℝ))) = ∅) := by
  classical
  rw [strongGenPos_iff_of_genPos hp]
  refine forall_congr' fun r => forall_congr' fun F => forall_congr' fun hr =>
    forall_congr' fun hrd => forall_congr' fun hdisj => forall_congr' fun hF => ?_
  refine and_congr_right fun _ => and_iff_left ?_
  intro hall hs _
  exfalso
  have h1 : m = ∑ i, #(F i) := by
    rw [← Finset.card_biUnion fun i _ j _ hij => hdisj i j hij, hall, Finset.card_univ,
      Fintype.card_fin]
  have h2 : ∑ i, (d + 1 - #(F i)) + ∑ i, #(F i) = r * (d + 1) := by
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun i _ =>
      (Nat.sub_add_cancel ((hF i).2.trans (Nat.le_succ d)))]
    simp
  have h3 : r * (d + 1) ≤ (d + 1) * (d + 1) := Nat.mul_le_mul_right _ hrd
  have h4 : (d + 1) * (d + 1) = d * (d + 1) + (d + 1) := by ring
  omega

/-- Strong general position without the assumption of general position: the condition consists of
general position and the conditions of `strongGenPos_iff_of_genPos`. -/
theorem strongGenPos_iff {p : Fin m → Fin d → ℝ} :
    StrongGenPos p ↔ GenPos p ∧ ∀ (r : ℕ) (F : Fin r → Finset (Fin m)), 2 ≤ r → r ≤ d + 1 →
      (∀ i j, i ≠ j → Disjoint (F i) (F j)) → (∀ i, 1 ≤ #(F i) ∧ #(F i) ≤ d) →
      (∑ i, (d + 1 - #(F i)) = d →
        ∃ x, (⋂ i, (affineSpan ℝ (p '' ↑(F i)) : Set (Fin d → ℝ))) = {x}) ∧
      (∑ i, (d + 1 - #(F i)) = d + 1 →
        (⋂ i, (affineSpan ℝ (p '' ↑(F i)) : Set (Fin d → ℝ))) = ∅) ∧
      (univ.biUnion F = univ → d + 1 < ∑ i, (d + 1 - #(F i)) →
        (∀ i, ∑ j, (d + 1 - #(F j)) ≤ d + (d + 1 - #(F i))) →
        (⋂ i, (affineSpan ℝ (p '' ↑(F i)) : Set (Fin d → ℝ))) = ∅) :=
  ⟨fun h => ⟨h.genPos, (strongGenPos_iff_of_genPos h.genPos).1 h⟩,
    fun h => (strongGenPos_iff_of_genPos h.1).2 h.2⟩

end TopComb
