module

public import TopComb.Por.StretchedBridge
public import TopComb.Por.StablePair
public import TopComb.Por.Dominance

@[expose] public section

/-!
# The dominant term of the Tverberg system of a dominant sequence

Let `u : Pt r d → ℕ → ℝ` be positive and ordered `q`-increasing, with the interval crux
`CruxRank q d u w` for a rank `w` of the transitions (`Dominance`), and let `c` color the
positions with classes of at most `d + 1` elements. For the Cramer coordinate `l` of the Tverberg
system (`OrdQTverberg`), the nonzero terms are the admissible bijections, that is, the level
assignments of the positions other than `l` (`valid_lv_of`), with value
`∏_{i ≠ l} u i (λ i)` (`prod_adm`).

* Sorting (Pór, arXiv:1805.07197, §6): an assignment that is not the placement of its pattern of
  missing colors is beaten by the placement by a factor `q` (`prod_le_place`).
* Pór's Lemma 6.2: if a placement is not stable (`StablePattern`), exchanging two missing colors
  gains more than a factor `q` (`switch_gain`); the computation goes through the sets of
  positions above each cut (`prod_place_eq`), and the gain is the product of the interval crux.
* Hence the largest term is the placement of a stable pattern and beats every other term by a
  factor `q` (`exists_dominant`, Pór's Theorem 6.1), since the stable pattern is unique. For
  `q > (r(d + 1))!` it fixes the sign of the coordinate (`pos_dominant`); every coordinate is
  nonzero (`cramer_ne_zero_of_cruxRank`).
* For a coloring that is not colorful, the pair rule (`exists_stablePair_range`) gives two
  coordinates whose dominant bijections differ by a transposition of columns, hence of opposite
  signs (`exists_cramer_mul_neg_of_cruxRank`, Pór's Lemma 9.1 and Theorem 9.2).
-/

noncomputable section

open Finset Function Equiv Equiv.Perm

namespace TopComb

namespace SuperDomTverberg

open OrdQTverberg LevelGreedy StretchedTverberg Por

variable {r d : ℕ} {c : Pt r d → Fin r} {u : Pt r d → ℕ → ℝ} {l : Pt r d}
  {F : Cl r d → Rw r d}

/-! ### Admissible bijections are level assignments -/

theorem ncol_lvl_of (hA : ∀ x, ent c u l (F x) x ≠ 0) {v : ℕ} (hv : v ≤ d) :
    ((F (ncol l v)).2 : ℕ) = v := by
  unfold ncol
  split_ifs with h h'
  · rw [adm_self hA, h]
  · rw [adm_unit hA]
    simp only
    omega
  · omega

theorem eq_ncol_of (hA : ∀ x, ent c u l (F x) x ≠ 0) {x : Cl r d} {v : ℕ}
    (hx : ((F x).2 : ℕ) = v) (hnot : ∀ i, i ≠ l → x ≠ .inl i) : x = ncol l v := by
  rcases x with i | s
  · by_cases hi : i = l
    · subst hi
      rw [adm_self hA] at hx
      subst hx
      simp [ncol]
    · exact absurd rfl (hnot i hi)
  · rw [adm_unit hA] at hx
    subst hx
    simp [ncol]

/-- An admissible bijection is a level assignment of the positions other than `l`. -/
theorem valid_lv_of (hF : Bijective F) (hA : ∀ x, ent c u l (F x) x ≠ 0) :
    Valid (cN c) d (posE r d l) (lvOf F) (zOf l F) := by
  refine ⟨fun i _ => ?_, fun v hv m => ?_⟩
  · unfold lvOf
    split_ifs
    · exact Nat.lt_succ_iff.1 (F _).2.2
    · exact Nat.zero_le _
  · set ρ : Rw r d := (m, ⟨v, by omega⟩) with hρ
    have hset : {i ∈ posE r d l | cN c i = m ∧ lvOf F i = v} =
        ({i | i ≠ l ∧ F (.inl i) = ρ} : Finset (Pt r d)).map Fin.valEmbedding := by
      ext j
      simp only [mem_filter, posE, mem_erase, mem_range, mem_map, mem_univ, true_and,
        Fin.valEmbedding_apply]
      constructor
      · rintro ⟨⟨hjl, hjn⟩, hc, hlv⟩
        have hjl' : (⟨j, hjn⟩ : Pt r d) ≠ l := fun h => hjl (by rw [← h])
        refine ⟨⟨j, hjn⟩, ⟨hjl', row_ext ?_ ?_⟩, rfl⟩
        · rw [adm_pt hA hjl']
          exact (cN_val (c := c) ⟨j, hjn⟩).symm.trans hc
        · rw [← lvOf_val]
          exact hlv
      · rintro ⟨i, ⟨hil, hFi⟩, rfl⟩
        refine ⟨⟨fun h => hil (Fin.ext h), i.2⟩, ?_, ?_⟩
        · rw [cN_val, ← adm_pt hA hil, hFi]
        · rw [lvOf_val, hFi]
    rw [hset, card_map]
    have hncol : F (ncol l v) = (zOf l F v, ⟨v, by omega⟩) :=
      row_ext rfl (ncol_lvl_of hA hv)
    by_cases hz : zOf l F v = m
    · rw [ite_eq_left hz, card_eq_zero, filter_eq_empty_iff]
      rintro i - ⟨hil, hFi⟩
      have : F (.inl i) = F (ncol l v) := by rw [hFi, hncol, hz]
      exact ncol_ne l v i hil (hF.1 this).symm
    · rw [ite_eq_right hz]
      obtain ⟨x, hx⟩ := hF.2 ρ
      have hxn : x ≠ ncol l v := fun h => hz (by rw [zOf, ← h, hx])
      obtain ⟨i, hil, rfl⟩ : ∃ i, i ≠ l ∧ x = .inl i := by
        by_contra h
        push Not at h
        exact hxn (eq_ncol_of hA (by rw [hx]) fun i hi h' => h i hi h')
      rw [card_eq_one]
      refine ⟨i, eq_singleton_iff_unique_mem.2 ⟨by simp [hil, hx], fun i' hi' => ?_⟩⟩
      simp only [mem_filter, mem_univ, true_and] at hi'
      have := hF.1 (hi'.2.trans hx.symm)
      simpa using this

/-- The columns of an admissible bijection: point columns at their levels, the column `inl l` at
level `0` and the unit columns at their levels, with the missing colors. -/
theorem eq_of_adm (hA : ∀ x, ent c u l (F x) x ≠ 0) :
    (∀ i, i ≠ l → F (.inl i) = (c i, ⟨lvOf F i, by rw [lvOf_val]; exact (F (.inl i)).2.2⟩)) ∧
      F (.inl l) = (zOf l F 0, 0) ∧
      ∀ s : Fin d, F (.inr s) = (zOf l F (s + 1), s.succ) := by
  refine ⟨fun i hi => row_ext (adm_pt hA hi) (by simp only; rw [lvOf_val]), ?_, fun s => ?_⟩
  · refine row_ext (by simp [zOf, ncol]) (by rw [adm_self hA]; rfl)
  · refine row_ext ?_ (by rw [adm_unit hA]; simp)
    have : ncol l ((s : ℕ) + 1) = .inr s := by
      simp only [ncol, Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel, s.2, dite_true]
    rw [zOf, this]

/-! ### The bijection of a placement -/

variable (c l) in
/-- The bijection of the placement of the pattern `z` of the positions other than `l`. -/
def plF (z : ℕ → Fin r) : Cl r d → Rw r d
  | .inl i => if i = l then (z 0, 0) else
      (c i, ⟨place (cN c) d (posE r d l) z i, Nat.lt_succ_of_le (place_le _ _ _ _ _)⟩)
  | .inr s => (z (s + 1), s.succ)

theorem plF_inl {z : ℕ → Fin r} {i : Pt r d} (hi : i ≠ l) :
    plF c l z (.inl i) = (c i, ⟨place (cN c) d (posE r d l) z i,
      Nat.lt_succ_of_le (place_le _ _ _ _ _)⟩) := by
  simp [plF, hi]

theorem plF_self {z : ℕ → Fin r} : plF c l z (.inl l) = (z 0, 0) := by
  simp [plF]

theorem plF_inr {z : ℕ → Fin r} (s : Fin d) : plF c l z (.inr s) = (z (s + 1), s.succ) := rfl

theorem plF_ent_ne (hpos : ∀ i, ∀ t < d + 1, 0 < u i t) {z : ℕ → Fin r} (x : Cl r d) :
    ent c u l (plF c l z x) x ≠ 0 := by
  rcases x with i | s
  · by_cases hi : i = l
    · subst hi
      rw [plF_self]
      simp [ent, bvec]
    · rw [plF_inl hi]
      simp only [ent, Sum.inl.injEq, hi, ite_false, tvMat, ite_true]
      exact (hpos _ _ (Nat.lt_succ_of_le (place_le _ _ _ _ _))).ne'
  · rw [plF_inr]
    simp [ent, tvMat]

theorem plF_bij (hr : 2 ≤ r) {z : ℕ → Fin r} (hz : ValidZ (cN c) d (posE r d l) z) :
    Bijective (plF c l z) := by
  have hV := valid_place d (posE r d l) z hz
  set g := place (cN c) d (posE r d l) z
  have hmem : ∀ i : Pt r d, i ≠ l → (i : ℕ) ∈ posE r d l := fun i hi =>
    mem_erase.2 ⟨fun h => hi (Fin.ext h), mem_range.2 i.2⟩
  have hmiss : ∀ (i : Pt r d) (v : ℕ), i ≠ l → v ≤ d → c i = z v → g i = v → False := by
    intro i v hi hv hc hg
    have := hV.2 v hv (z v)
    rw [ite_eq_left rfl, card_eq_zero, filter_eq_empty_iff] at this
    exact this (hmem i hi) ⟨by rw [cN_val, hc], hg⟩
  have huniq : ∀ i i' : Pt r d, i ≠ l → i' ≠ l → c i = c i' → g i = g i' → i = i' := by
    intro i i' hi hi' hc hg
    have h1 := hV.2 (g i) (place_le _ _ _ _ _) (c i)
    have h2 : #{j ∈ posE r d l | cN c j = c i ∧ g j = g i} ≤ 1 := by
      rw [h1]; split_ifs <;> omega
    have := card_le_one.1 h2 i (mem_filter.2 ⟨hmem i hi, by rw [cN_val], rfl⟩) i'
      (mem_filter.2 ⟨hmem i' hi', by rw [cN_val, hc], hg.symm⟩)
    exact Fin.ext this
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun x y h => ?_, card_eq (by omega)⟩
  have h1 := congrArg Prod.fst h
  have h2 := congrArg (fun ρ : Rw r d => (ρ.2 : ℕ)) h
  rcases x with i | s <;> rcases y with i' | s'
  · by_cases hi : i = l <;> by_cases hi' : i' = l
    · rw [hi, hi']
    · rw [hi, plF_self, plF_inl hi'] at h1 h2
      exact (hmiss i' 0 hi' (Nat.zero_le _) h1.symm h2.symm).elim
    · rw [hi', plF_self, plF_inl hi] at h1 h2
      exact (hmiss i 0 hi (Nat.zero_le _) h1 h2).elim
    · rw [plF_inl hi, plF_inl hi'] at h1 h2
      rw [huniq i i' hi hi' h1 h2]
  · by_cases hi : i = l
    · rw [hi, plF_self, plF_inr] at h2
      simp at h2
    · rw [plF_inl hi, plF_inr] at h1 h2
      simp only [Fin.val_succ] at h2
      exact (hmiss i _ hi (by omega) h1 h2).elim
  · by_cases hi' : i' = l
    · rw [hi', plF_self, plF_inr] at h2
      simp at h2
    · rw [plF_inl hi', plF_inr] at h1 h2
      simp only [Fin.val_succ] at h2
      exact (hmiss i' _ hi' (by omega) h1.symm h2.symm).elim
  · rw [plF_inr, plF_inr] at h2
    simp only [Fin.val_succ] at h2
    rw [Fin.ext (by omega : (s : ℕ) = s')]

theorem lvOf_plF {z : ℕ → Fin r} {j : ℕ} (hj : j ∈ posE r d l) :
    lvOf (plF c l z) j = place (cN c) d (posE r d l) z j := by
  have hjn : j < (r - 1) * (d + 1) + 1 := mem_range.1 (mem_of_mem_erase hj)
  have hjl : (⟨j, hjn⟩ : Pt r d) ≠ l := fun h => (ne_of_mem_erase hj) (by rw [← h])
  rw [show j = ((⟨j, hjn⟩ : Pt r d) : ℕ) from rfl, lvOf_val, plF_inl hjl]

theorem zOf_plF {z : ℕ → Fin r} {v : ℕ} (hv : v ≤ d) : zOf l (plF c l z) v = z v := by
  unfold zOf ncol
  split_ifs with h h'
  · rw [plF_self, h]
  · rw [plF_inr]
    simp only
    congr 1
    omega
  · omega

/-! ### Values of admissible bijections -/

/-- `u`, extended to `ℕ` by `1`. -/
def uN (u : Pt r d → ℕ → ℝ) (i t : ℕ) : ℝ :=
  if h : i < (r - 1) * (d + 1) + 1 then u ⟨i, h⟩ t else 1

theorem uN_val (i : Pt r d) (t : ℕ) : uN u i t = u i t := by simp [uN, i.2]

theorem uN_pos (hpos : ∀ i, ∀ t < d + 1, 0 < u i t) (i : ℕ) {t : ℕ} (ht : t ≤ d) :
    0 < uN u i t := by
  unfold uN
  split_ifs
  · exact hpos _ _ (by omega)
  · exact one_pos

theorem ent_nonneg_of (hpos : ∀ i, ∀ t < d + 1, 0 < u i t) (ρ : Rw r d) (x : Cl r d) :
    0 ≤ ent c u l ρ x := by
  unfold ent
  split_ifs
  · unfold bvec
    split_ifs <;> norm_num
  · rcases x with i | s
    · simp only [tvMat]
      split_ifs
      · exact (hpos _ _ ρ.2.2).le
      · exact le_rfl
    · simp only [tvMat]
      split_ifs <;> norm_num

/-- The value of an admissible bijection: the product of `u i (λ i)` over the positions `i ≠ l`
at their levels. -/
theorem prod_adm (hA : ∀ x, ent c u l (F x) x ≠ 0) :
    ∏ x, ent c u l (F x) x = ∏ i ∈ posE r d l, uN u i (lvOf F i) := by
  rw [adm_prod hA, ← map_erase_eq, prod_map]
  exact prod_congr rfl fun i _ => by simp only [Fin.valEmbedding_apply, uN_val, lvOf_val]

theorem prod_lvl_le_on {ι : Type*} [LinearOrder ι] {d : ℕ} {q : ℝ} (hq : 1 ≤ q)
    {u : ι → ℕ → ℝ} {A : Finset ι} (hpos : ∀ i ∈ A, ∀ t ≤ d, 0 < u i t)
    (hord : ∀ i ∈ A, ∀ j ∈ A, i < j → ∀ t < d, q * (u i (t + 1) * u j t) < u j (t + 1) * u i t)
    {lam mu : ι → ℕ} (hlam : ∀ i ∈ A, lam i ≤ d) (hmu : ∀ i ∈ A, mu i ≤ d)
    (hcard : ∀ t < d, #{i ∈ A | t < lam i} = #{i ∈ A | t < mu i})
    (hmono : ∀ i ∈ A, ∀ j ∈ A, i < j → mu i ≤ mu j) (hne : ∃ i ∈ A, lam i ≠ mu i) :
    q * ∏ i ∈ A, u i (lam i) ≤ ∏ i ∈ A, u i (mu i) := by
  set g : ι → ℕ → ℝ := fun i t => u i (t + 1) / u i t with hg
  have hgpos : ∀ i ∈ A, ∀ t < d, 0 < g i t := fun i hi t ht =>
    div_pos (hpos i hi _ (by omega)) (hpos i hi _ (by omega))
  have hgord : ∀ i ∈ A, ∀ j ∈ A, i < j → ∀ t < d, q * g i t < g j t := by
    intro i hi j hj hij t ht
    have h1 := hpos i hi t (by omega)
    have h2 := hpos j hj t (by omega)
    have := hord i hi j hj hij t ht
    simp only [hg]
    rw [← mul_div_assoc, div_lt_div_iff₀ h1 h2]
    linarith
  have hexp : ∀ lam' : ι → ℕ, (∀ i ∈ A, lam' i ≤ d) → ∏ i ∈ A, u i (lam' i) =
      (∏ i ∈ A, u i 0) * ∏ t ∈ range d, ∏ i ∈ A with t < lam' i, g i t := by
    intro lam' hl
    have h1 : ∀ i ∈ A, u i (lam' i) =
        u i 0 * ∏ t ∈ range d, (if t < lam' i then g i t else 1) := by
      intro i hi
      rw [telescope (hpos i hi) _ (hl i hi), ← prod_filter]
      congr 2
      ext t
      simp only [mem_range, mem_filter]
      have := hl i hi
      omega
    rw [prod_congr rfl h1, prod_mul_distrib, prod_comm]
    simp only [prod_filter]
  rw [hexp lam hlam, hexp mu hmu, ← mul_assoc, mul_comm q, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun i hi => (hpos i hi 0 (by omega)).le)
  obtain ⟨i0, hi0, hne0⟩ := hne
  have hXpos : ∀ t ∈ range d, 0 ≤ ∏ i ∈ A with t < lam i, g i t := fun t ht =>
    prod_nonneg fun i hi => (hgpos i (mem_filter.1 hi).1 t (mem_range.1 ht)).le
  have hstep : ∀ t ∈ range d, {i ∈ A | t < lam i} ≠ {i ∈ A | t < mu i} →
      q * ∏ i ∈ A with t < lam i, g i t ≤ ∏ i ∈ A with t < mu i, g i t := by
    intro t ht hST
    have ht' := mem_range.1 ht
    refine exchange hq (A := A) (fun i hi => hgpos i hi t ht')
      (fun a ha b hb hab => hgord a ha b hb hab t ht') (filter_subset _ _) ?_ (filter_subset _ _)
      (hcard t ht') hST
    intro a ha b hb haT
    rw [mem_filter] at hb haT
    by_contra hba
    rcases (not_lt.1 hba).lt_or_eq with hba | hba
    · exact haT ⟨ha, lt_of_lt_of_le hb.2 (hmono b hb.1 a ha hba)⟩
    · exact haT ⟨ha, hba ▸ hb.2⟩
  refine mul_prod_le (by linarith) hXpos (fun t ht => ?_)
    (t0 := min (lam i0) (mu i0)) ?_ ?_
  · by_cases hST : {i ∈ A | t < lam i} = {i ∈ A | t < mu i}
    · rw [hST]
    · have := hstep t ht hST
      have := hXpos t ht
      nlinarith
  · have := hlam i0 hi0
    have := hmu i0 hi0
    rw [mem_range]
    omega
  · apply hstep _ (by have := hlam i0 hi0; have := hmu i0 hi0; rw [mem_range]; omega)
    intro hST
    have := congrArg (i0 ∈ ·) hST
    simp only [mem_filter, hi0, true_and, eq_iff_iff] at this
    omega

theorem place_mono {c' : ℕ → Fin r} {t : ℕ} {E : Finset ℕ} {z : ℕ → Fin r} {i j : ℕ}
    (hj : j ∈ E) (hc : c' i = c' j) (hij : i < j) : place c' t E z i ≤ place c' t E z j := by
  unfold place
  refine card_le_card fun v hv => ?_
  rw [mem_filter] at hv ⊢
  refine ⟨hv.1, ?_⟩
  have : ab c' E j < ab c' E i := by
    unfold ab
    rw [hc]
    exact abv_lt_abv hij (mem_cls.2 ⟨hj, rfl⟩)
  rw [← hc]
  omega

/-- **Sorting.** A level assignment that is not the placement of its pattern has a value smaller
by a factor `q` than the placement. -/
theorem prod_le_place {q : ℝ} (hq : 1 ≤ q) (hpos : ∀ i, ∀ t < d + 1, 0 < u i t)
    (hord : ∀ i j : Pt r d, i < j → ∀ t, t + 1 < d + 1 →
      q * (u i (t + 1) * u j t) < u j (t + 1) * u i t)
    {lv : ℕ → ℕ} {z : ℕ → Fin r} (hV : Valid (cN c) d (posE r d l) lv z)
    (hne : ∃ i ∈ posE r d l, lv i ≠ place (cN c) d (posE r d l) z i) :
    q * ∏ i ∈ posE r d l, uN u i (lv i) ≤
      ∏ i ∈ posE r d l, uN u i (place (cN c) d (posE r d l) z i) := by
  set E := posE r d l with hE
  have hEn : ∀ i ∈ E, i < (r - 1) * (d + 1) + 1 := fun i hi => mem_range.1 (mem_of_mem_erase hi)
  have key : ∀ γ : Fin r, (∀ i ∈ cls (cN c) E γ, lv i = place (cN c) d E z i) ∨
      q * ∏ i ∈ cls (cN c) E γ, uN u i (lv i) ≤
        ∏ i ∈ cls (cN c) E γ, uN u i (place (cN c) d E z i) := by
    intro γ
    by_cases h : ∀ i ∈ cls (cN c) E γ, lv i = place (cN c) d E z i
    · exact Or.inl h
    push Not at h
    refine Or.inr (prod_lvl_le_on hq (fun i hi t ht => uN_pos hpos i ht)
      (fun i hi j hj hij t ht => ?_) (fun i hi => hV.1 i (cls_subset _ _ hi))
      (fun i _ => place_le _ _ _ _ _) (fun t ht => ?_) (fun i hi j hj hij => ?_) h)
    · have hin := hEn i (cls_subset _ _ hi)
      have hjn := hEn j (cls_subset _ _ hj)
      have := hord ⟨i, hin⟩ ⟨j, hjn⟩ (Fin.lt_def.2 hij) t (by omega)
      simpa [uN, hin, hjn] using this
    · have h1 := card_filter_le_lv hV γ (t + 1)
      have h2 := card_filter_le_lv (valid_place d E z (validZ_of_valid hV)) γ (t + 1)
      rw [← h2] at h1
      have e1 : {i ∈ cls (cN c) E γ | t < lv i} = {i ∈ cls (cN c) E γ | t + 1 ≤ lv i} :=
        filter_congr fun _ _ => Nat.lt_iff_add_one_le
      have e2 : {i ∈ cls (cN c) E γ | t < place (cN c) d E z i} =
          {i ∈ cls (cN c) E γ | t + 1 ≤ place (cN c) d E z i} :=
        filter_congr fun _ _ => Nat.lt_iff_add_one_le
      rw [e1, e2, h1]
    · exact place_mono (cls_subset _ _ hj) ((mem_cls.1 hi).2.trans (mem_cls.1 hj).2.symm) hij
  obtain ⟨i0, hi0, hne0⟩ := hne
  rw [← prod_fiberwise E (cN c), ← prod_fiberwise E (cN c)]
  refine mul_prod_le (by linarith) (fun γ _ => prod_nonneg fun i hi =>
    (uN_pos hpos i (hV.1 i (mem_filter.1 hi).1)).le) (fun γ _ => ?_) (mem_univ (cN c i0)) ?_
  · rcases key γ with h | h
    · exact le_of_eq (prod_congr rfl fun i hi => by rw [h i hi])
    · have h0 : 0 ≤ ∏ i ∈ cls (cN c) E γ, uN u i (lv i) := prod_nonneg fun i hi =>
        (uN_pos hpos i (hV.1 i (cls_subset _ _ hi))).le
      exact le_trans (le_mul_of_one_le_left h0 hq) h
  · rcases key (cN c i0) with h | h
    · exact absurd (h i0 (mem_cls.2 ⟨hi0, rfl⟩)) hne0
    · exact h

/-! ### Exchanging two missing colors (Pór's Lemma 6.2) -/

/-- The element of `A` with exactly `k` elements of `A` above it. -/
def elemAt (A : Finset ℕ) (k : ℕ) : ℕ := if h : ∃ x ∈ A, abv A x = k then h.choose else 0

theorem elemAt_spec {A : Finset ℕ} {k : ℕ} (hk : k < #A) :
    elemAt A k ∈ A ∧ abv A (elemAt A k) = k := by
  have h : ∃ x ∈ A, abv A x = k := by
    have : k ∈ A.image (abv A) := by rw [image_abv]; exact mem_range.2 hk
    simpa using this
  unfold elemAt
  simp only [h, ↓reduceDIte]
  exact h.choose_spec

theorem le_elemAt {A : Finset ℕ} {k x : ℕ} (hk : k < #A) (h : abv A x ≤ k) :
    elemAt A k ≤ x := by
  obtain ⟨h1, h2⟩ := elemAt_spec hk
  by_contra h'
  have := abv_lt_abv (not_le.1 h') h1
  omega

theorem elemAt_le {A : Finset ℕ} {k x : ℕ} (hk : k < #A) (hx : x ∈ A) (h : k ≤ abv A x) :
    x ≤ elemAt A k := by
  obtain ⟨h1, h2⟩ := elemAt_spec hk
  by_contra h'
  have := abv_lt_abv (not_le.1 h') hx
  omega

theorem elemAt_anti {A : Finset ℕ} {k k' : ℕ} (hkk : k ≤ k') (hk' : k' < #A) :
    elemAt A k' ≤ elemAt A k := by
  obtain ⟨h1, h2⟩ := elemAt_spec (lt_of_le_of_lt hkk hk')
  exact le_elemAt hk' (by omega)

theorem upper_succ {A : Finset ℕ} {k : ℕ} (hk : k < #A) :
    upper (k + 1) A = insert (elemAt A k) (upper k A) ∧ elemAt A k ∉ upper k A := by
  obtain ⟨h1, h2⟩ := elemAt_spec hk
  refine ⟨?_, fun h => by have := (mem_upper.1 h).2; omega⟩
  ext x
  rw [mem_insert, mem_upper, mem_upper]
  constructor
  · rintro ⟨hx, h⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | h
    · exact Or.inr ⟨hx, h⟩
    · exact Or.inl (abv_injOn A hx h1 (h.trans h2.symm))
  · rintro (rfl | ⟨hx, h⟩)
    · exact ⟨h1, by omega⟩
    · exact ⟨hx, by omega⟩

/-- The ratio of the coordinates `v + 1` and `v` of the position `i`. -/
def rho (u : Pt r d → ℕ → ℝ) (v i : ℕ) : ℝ := uN u i (v + 1) / uN u i v

theorem rho_pos (hpos : ∀ i, ∀ t < d + 1, 0 < u i t) {v : ℕ} (hv : v < d) (i : ℕ) :
    0 < rho u v i :=
  div_pos (uN_pos hpos i (by omega)) (uN_pos hpos i (by omega))

/-- The value of a level assignment through the sets of positions above each cut. -/
theorem prod_eq_cut (hpos : ∀ i, ∀ t < d + 1, 0 < u i t) {E : Finset ℕ} {lv : ℕ → ℕ}
    (hlv : ∀ i ∈ E, lv i ≤ d) : ∏ i ∈ E, uN u i (lv i) =
      (∏ i ∈ E, uN u i 0) * ∏ v ∈ range d, ∏ i ∈ E with v < lv i, rho u v i := by
  have h1 : ∀ i ∈ E, uN u i (lv i) =
      uN u i 0 * ∏ v ∈ range d, (if v < lv i then rho u v i else 1) := by
    intro i hi
    rw [telescope (v := uN u i) (d := d) (fun t ht => uN_pos hpos i ht) _ (hlv i hi),
      ← prod_filter]
    congr 2
    ext t
    simp only [mem_range, mem_filter]
    have := hlv i hi
    omega
  rw [prod_congr rfl h1, prod_mul_distrib, prod_comm]
  simp only [prod_filter]

/-- The value of a placement: above each cut, each class contributes its largest elements. -/
theorem prod_place_eq (hpos : ∀ i, ∀ t < d + 1, 0 < u i t) (E : Finset ℕ) (z : ℕ → Fin r) :
    ∏ i ∈ E, uN u i (place (cN c) d E z i) = (∏ i ∈ E, uN u i 0) *
      ∏ v ∈ range d, ∏ γ, ∏ i ∈ upper (cnt z d γ (v + 1)) (cls (cN c) E γ), rho u v i := by
  rw [prod_eq_cut hpos (fun i _ => place_le _ _ _ _ _)]
  congr 1
  refine prod_congr rfl fun v hv => ?_
  rw [← prod_fiberwise _ (cN c)]
  refine prod_congr rfl fun γ _ => ?_
  have hv' := mem_range.1 hv
  rw [← filter_le_place (c := cN c) (t := d) (E := E) (z := z) (m := γ) (u := v + 1)
    (mem_Icc.2 ⟨by omega, by omega⟩)]
  congr 1
  ext i
  simp only [mem_filter, mem_cls]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨⟨h1, h3⟩, by omega⟩
  · rintro ⟨⟨h1, h3⟩, h2⟩
    exact ⟨⟨h1, by omega⟩, h3⟩

theorem cnt_swap_out {z : ℕ → Fin r} {s t v hi : ℕ} (hst : s < t) (hthi : t ≤ hi)
    (h : v < s ∨ t ≤ v) (γ : Fin r) :
    cnt (fun w => z (Equiv.swap s t w)) hi γ (v + 1) = cnt z hi γ (v + 1) := by
  unfold cnt
  rcases h with h | h
  · refine card_nbij' (Equiv.swap s t) (Equiv.swap s t) (fun w hw => ?_) (fun w hw => ?_)
      (fun w _ => Equiv.swap_apply_self _ _ _) (fun w _ => Equiv.swap_apply_self _ _ _)
    · simp only [coe_filter, mem_Icc, Set.mem_ofPred_eq] at hw ⊢
      refine ⟨?_, hw.2⟩
      rw [Equiv.swap_apply_def]
      split_ifs <;> omega
    · simp only [coe_filter, mem_Icc, Set.mem_ofPred_eq] at hw ⊢
      refine ⟨?_, by rw [Equiv.swap_apply_self]; exact hw.2⟩
      rw [Equiv.swap_apply_def]
      split_ifs <;> omega
  · congr 1
    refine filter_congr fun w hw => ?_
    rw [mem_Icc] at hw
    simp only
    rw [Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]

theorem cnt_swap_in {z : ℕ → Fin r} {s t v hi : ℕ} (hsv : s ≤ v) (hvt : v < t) (hthi : t ≤ hi)
    (γ : Fin r) :
    cnt (fun w => z (Equiv.swap s t w)) hi γ (v + 1) + (if z s = γ then 1 else 0) =
      cnt z hi γ (v + 1) + (if z t = γ then 1 else 0) := by
  unfold cnt
  have hI : Icc (v + 1) hi = insert t ((Icc (v + 1) hi).erase t) :=
    (insert_erase (mem_Icc.2 ⟨by omega, hthi⟩)).symm
  have hX : {w ∈ (Icc (v + 1) hi).erase t | z (Equiv.swap s t w) ≠ γ} =
      {w ∈ (Icc (v + 1) hi).erase t | z w ≠ γ} := filter_congr fun w hw => by
    rw [mem_erase, mem_Icc] at hw
    rw [Equiv.swap_apply_of_ne_of_ne (by omega) hw.1]
  rw [hI, filter_insert, filter_insert]
  beta_reduce
  rw [Equiv.swap_apply_right, hX]
  have hnot : t ∉ {w ∈ (Icc (v + 1) hi).erase t | z w ≠ γ} := by simp
  by_cases h1 : z s = γ <;> by_cases h2 : z t = γ <;> simp [h1, h2, card_insert_of_notMem hnot]

/-- Exchanging the missing colors of the levels `s < t` changes the factors of one cut
`v ∈ [s, t)`: the class `z s` loses its lowest element above the cut, and the class `z t` gains
its highest element below the cut. -/
theorem prod_cut_swap {E : Finset ℕ} {z : ℕ → Fin r} {s t v : ℕ} (hsv : s ≤ v) (hvt : v < t)
    (htd : t ≤ d) (hzst : z s ≠ z t) (hα : 1 ≤ cnt z d (z s) (v + 1))
    (hαc : cnt z d (z s) (v + 1) ≤ #(cls (cN c) E (z s)))
    (hβ : cnt z d (z t) (v + 1) < #(cls (cN c) E (z t))) :
    (∏ γ, ∏ i ∈ upper (cnt (fun w => z (Equiv.swap s t w)) d γ (v + 1)) (cls (cN c) E γ),
        rho u v i) * rho u v (elemAt (cls (cN c) E (z s)) (cnt z d (z s) (v + 1) - 1)) =
      (∏ γ, ∏ i ∈ upper (cnt z d γ (v + 1)) (cls (cN c) E γ), rho u v i) *
        rho u v (elemAt (cls (cN c) E (z t)) (cnt z d (z t) (v + 1))) := by
  set α := z s with hαdef
  set β := z t with hβdef
  set z' : ℕ → Fin r := fun w => z (Equiv.swap s t w) with hz'
  set P : Fin r → ℕ → ℝ := fun γ k => ∏ i ∈ upper k (cls (cN c) E γ), rho u v i with hP
  have hsw := fun γ => cnt_swap_in (z := z) hsv hvt htd γ
  have e1 : cnt z' d α (v + 1) + 1 = cnt z d α (v + 1) := by
    have := hsw α
    rw [ite_eq_left rfl, ite_eq_right (Ne.symm hzst)] at this
    exact this
  have e2 : cnt z' d β (v + 1) = cnt z d β (v + 1) + 1 := by
    have := hsw β
    rw [ite_eq_right hzst, ite_eq_left rfl] at this
    exact this
  have e3 : ∀ γ, γ ≠ α → γ ≠ β → cnt z' d γ (v + 1) = cnt z d γ (v + 1) := fun γ h1 h2 => by
    have := hsw γ
    rw [ite_eq_right (Ne.symm h1), ite_eq_right (Ne.symm h2)] at this
    exact this
  have hβα : β ∈ univ.erase α := mem_erase.2 ⟨Ne.symm hzst, mem_univ _⟩
  have split : ∀ f : Fin r → ℝ, ∏ γ, f γ = f α * (f β * ∏ γ ∈ (univ.erase α).erase β, f γ) :=
    fun f => by rw [mul_prod_erase _ _ hβα, mul_prod_erase _ _ (mem_univ α)]
  have hrest : ∏ γ ∈ (univ.erase α).erase β, P γ (cnt z' d γ (v + 1)) =
      ∏ γ ∈ (univ.erase α).erase β, P γ (cnt z d γ (v + 1)) := prod_congr rfl fun γ hγ => by
    rw [mem_erase, mem_erase] at hγ
    rw [e3 γ hγ.2.1 hγ.1]
  have hA := upper_succ (A := cls (cN c) E α) (k := cnt z d α (v + 1) - 1) (by omega)
  have hB := upper_succ (A := cls (cN c) E β) (k := cnt z d β (v + 1)) hβ
  have pA : P α (cnt z d α (v + 1)) = rho u v (elemAt (cls (cN c) E α)
      (cnt z d α (v + 1) - 1)) * P α (cnt z' d α (v + 1)) := by
    simp only [hP]
    rw [show cnt z d α (v + 1) = cnt z d α (v + 1) - 1 + 1 by omega, hA.1, prod_insert hA.2,
      show cnt z' d α (v + 1) = cnt z d α (v + 1) - 1 by omega]
    simp
  have pB : P β (cnt z' d β (v + 1)) = rho u v (elemAt (cls (cN c) E β)
      (cnt z d β (v + 1))) * P β (cnt z d β (v + 1)) := by
    simp only [hP]
    rw [e2, hB.1, prod_insert hB.2]
  have l1 := split fun γ => P γ (cnt z' d γ (v + 1))
  have l2 := split fun γ => P γ (cnt z d γ (v + 1))
  simp only [hP] at l1 l2 pA pB hrest
  rw [l1, l2, hrest, pA, pB]
  ring

/-- The position `x`, as a point of `Pt r d`. -/
def toPt (x : ℕ) : Pt r d := if h : x < (r - 1) * (d + 1) + 1 then ⟨x, h⟩ else 0

theorem toPt_val {x : ℕ} (h : x < (r - 1) * (d + 1) + 1) : ((toPt x : Pt r d) : ℕ) = x := by
  simp [toPt, h]

/-- **Pór's Lemma 6.2** (arXiv:1805.07197). If the stability condition fails for the levels
`s < t`, exchanging their missing colors gains more than a factor `q`. -/
theorem switch_gain {q : ℝ} {w : ℕ → ℕ} (hpos : ∀ i, ∀ t < d + 1, 0 < u i t)
    (hw : CruxRank q d u w) {z : ℕ → Fin r} (hV : VZ (cN c) 0 d (posE r d l) z) {s τ t : ℕ}
    (hsτ : s ≤ τ) (hτt : τ < t) (htd : t ≤ d) (hmax : ∀ v, s ≤ v → v < t → w v ≤ w τ)
    (hzst : z s ≠ z t) {a b : ℕ}
    (ha : a ∈ upper (cnt z d (z s) (τ + 1)) (cls (cN c) (posE r d l) (z s)))
    (hb : b ∈ cls (cN c) (posE r d l) (z t))
    (hb' : b ∉ upper (cnt z d (z t) (τ + 1)) (cls (cN c) (posE r d l) (z t))) (hab : a < b) :
    q * ∏ i ∈ posE r d l, uN u i (place (cN c) d (posE r d l) z i) <
      ∏ i ∈ posE r d l, uN u i
        (place (cN c) d (posE r d l) (fun w => z (Equiv.swap s t w)) i) := by
  set E := posE r d l with hE
  set A := cls (cN c) E (z s) with hA
  set B := cls (cN c) E (z t) with hB
  set iv : ℕ → ℕ := fun v => elemAt A (cnt z d (z s) (v + 1) - 1) with hiv
  set jv : ℕ → ℕ := fun v => elemAt B (cnt z d (z t) (v + 1)) with hjv
  have hEn : ∀ i ∈ E, i < (r - 1) * (d + 1) + 1 := fun i hi =>
    mem_range.1 (mem_of_mem_erase hi)
  have hα1 : ∀ v, v < t → 1 ≤ cnt z d (z s) (v + 1) := fun v hv =>
    cnt_pos (u := v + 1) (v := t) (m := z s) (by omega) htd (Ne.symm hzst)
  have hαc : ∀ v, cnt z d (z s) (v + 1) ≤ #A := fun v => cnt_le_card hV (Nat.zero_le _) _
  have hβ : ∀ v, s ≤ v → v < d → cnt z d (z t) (v + 1) < #B := fun v h1 h2 => by
    have e1 := cnt_split z (z t) (lo := 0) (τ := v) (hi := d) (by omega) (by omega)
    have e2 := cnt_pos (z := z) (hi := v) (u := 0) (v := s) (m := z t) (Nat.zero_le _) h1 hzst
    have e3 : cnt z d (z t) 0 = #B := hV (z t)
    omega
  have hivA : ∀ v, v < t → iv v ∈ A ∧ abv A (iv v) = cnt z d (z s) (v + 1) - 1 :=
    fun v h2 => elemAt_spec (by have := hα1 v h2; have := hαc v; omega)
  have hjvB : ∀ v, s ≤ v → v < t → jv v ∈ B ∧ abv B (jv v) = cnt z d (z t) (v + 1) :=
    fun v h1 h2 => elemAt_spec (hβ v h1 (by omega))
  have hsub : Icc s (t - 1) ⊆ range d := fun v hv => by
    rw [mem_Icc] at hv
    rw [mem_range]
    omega
  have hsplit : ∀ f g : ℕ → ℝ, (∏ v ∈ range d, f v) * ∏ v ∈ Icc s (t - 1), g v =
      ∏ v ∈ range d, (f v * if v ∈ Icc s (t - 1) then g v else 1) := fun f g => by
    rw [prod_mul_distrib, prod_ite_mem, inter_eq_right.2 hsub]
  have hrel : (∏ i ∈ E, uN u i (place (cN c) d E (fun w => z (Equiv.swap s t w)) i)) *
        ∏ v ∈ Icc s (t - 1), rho u v (iv v) =
      (∏ i ∈ E, uN u i (place (cN c) d E z i)) * ∏ v ∈ Icc s (t - 1), rho u v (jv v) := by
    rw [prod_place_eq hpos, prod_place_eq hpos, mul_assoc, mul_assoc, hsplit, hsplit]
    congr 1
    refine prod_congr rfl fun v hv => ?_
    have hv' := mem_range.1 hv
    by_cases hvI : v ∈ Icc s (t - 1)
    · simp only [hvI, ↓reduceIte]
      rw [mem_Icc] at hvI
      exact prod_cut_swap (by omega) (by omega) htd hzst (hα1 v (by omega)) (hαc v)
        (hβ v hvI.1 hv')
    · simp only [hvI, ↓reduceIte, mul_one]
      rw [mem_Icc] at hvI
      refine prod_congr rfl fun γ _ => ?_
      rw [cnt_swap_out (by omega) htd (by omega) γ]
  set P : ℕ → Pt r d := fun v => toPt (iv v) with hP
  set Q : ℕ → Pt r d := fun v => toPt (jv v) with hQ
  have hPv : ∀ v, v < t → (P v : ℕ) = iv v := fun v h2 =>
    toPt_val (hEn _ (cls_subset _ _ (hivA v h2).1))
  have hQv : ∀ v, s ≤ v → v < t → (Q v : ℕ) = jv v := fun v h1 h2 =>
    toPt_val (hEn _ (cls_subset _ _ (hjvB v h1 h2).1))
  have hmonoP : MonotoneOn P (Set.Icc s (t - 1)) := by
    intro v hv v' hv' hvv
    rw [Fin.le_def, hPv v (by have := hv.2; omega), hPv v' (by have := hv'.2; omega)]
    have := cnt_anti z d (z s) (show v + 1 ≤ v' + 1 by omega)
    have := hα1 v' (by have := hv'.2; omega)
    have := hα1 v (by have := hv.2; omega)
    have := hαc v
    exact elemAt_anti (by omega) (by omega)
  have hmonoQ : MonotoneOn Q (Set.Icc s (t - 1)) := by
    intro v hv v' hv' hvv
    rw [Fin.le_def, hQv v hv.1 (by have := hv.2; omega), hQv v' hv'.1 (by have := hv'.2; omega)]
    have := cnt_anti z d (z t) (show v + 1 ≤ v' + 1 by omega)
    exact elemAt_anti (by omega) (hβ v hv.1 (by have := hv.2; omega))
  have hPQ : P τ < Q τ := by
    rw [Fin.lt_def, hPv τ hτt, hQv τ hsτ hτt]
    have h1 : iv τ ≤ a := le_elemAt (by have := hα1 τ hτt; have := hαc τ; omega)
      (by have := (mem_upper.1 ha).2; omega)
    have h2 : b ≤ jv τ := elemAt_le (hβ τ hsτ (by omega)) hb
      (not_lt.1 fun h => hb' (mem_upper.2 ⟨hb, h⟩))
    omega
  have hcrux := hw s τ (t - 1) hsτ (by omega) (by omega) (fun v h1 h2 => hmax v h1 (by omega))
    P Q hmonoP hmonoQ hPQ
  have hfr : ∀ v ∈ Icc s (t - 1), fr u v (P v) (Q v) = rho u v (jv v) / rho u v (iv v) := by
    intro v hv
    rw [mem_Icc] at hv
    have e1 : ∀ (p : Pt r d) (k : ℕ), u p k = uN u p k := fun p k => (uN_val p k).symm
    have a1 := uN_pos hpos (iv v) (t := v) (by omega)
    have a2 := uN_pos hpos (iv v) (t := v + 1) (by omega)
    have a3 := uN_pos hpos (jv v) (t := v) (by omega)
    have a4 := uN_pos hpos (jv v) (t := v + 1) (by omega)
    simp only [fr, rho, e1, hPv v (by omega), hQv v hv.1 (by omega)]
    field_simp
  rw [prod_congr rfl hfr, prod_div_distrib] at hcrux
  have hI : 0 < ∏ v ∈ Icc s (t - 1), rho u v (iv v) := prod_pos fun v hv =>
    rho_pos hpos (by rw [mem_Icc] at hv; omega) _
  have hX : 0 < ∏ i ∈ E, uN u i (place (cN c) d E z i) :=
    prod_pos fun i _ => uN_pos hpos i (place_le _ _ _ _ _)
  rw [lt_div_iff₀ hI] at hcrux
  have h3 : q * (∏ i ∈ E, uN u i (place (cN c) d E z i)) * ∏ v ∈ Icc s (t - 1), rho u v (iv v) <
      (∏ i ∈ E, uN u i (place (cN c) d E (fun w => z (Equiv.swap s t w)) i)) *
        ∏ v ∈ Icc s (t - 1), rho u v (iv v) := by
    rw [hrel]
    nlinarith
  exact lt_of_mul_lt_mul_right h3 hI.le

/-! ### The dominant term -/

theorem validZ_swap {c' : ℕ → Fin r} {E : Finset ℕ} {z : ℕ → Fin r} (hz : ValidZ c' d E z)
    {s t : ℕ} (hs : s ≤ d) (ht : t ≤ d) : ValidZ c' d E (fun v => z (Equiv.swap s t v)) := by
  intro m
  have h := hz m
  have : #{v ∈ range (d + 1) | z (Equiv.swap s t v) = m} = #{v ∈ range (d + 1) | z v = m} := by
    refine card_nbij' (Equiv.swap s t) (Equiv.swap s t) (fun v hv => ?_) (fun v hv => ?_)
      (fun v _ => Equiv.swap_apply_self _ _ _) (fun v _ => Equiv.swap_apply_self _ _ _)
    · simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hv ⊢
      refine ⟨?_, hv.2⟩
      rw [Equiv.swap_apply_def]
      split_ifs <;> omega
    · simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hv ⊢
      refine ⟨?_, by rw [Equiv.swap_apply_self]; exact hv.2⟩
      rw [Equiv.swap_apply_def]
      split_ifs <;> omega
  show #{v ∈ range (d + 1) | z (Equiv.swap s t v) = m} + _ = _
  omega

theorem term_sigS (eqv : Cl r d ≃ Rw r d) {G : Cl r d → Rw r d} (hG : Bijective G) :
    term c u l eqv (sigS eqv hG) = ∏ x, ent c u l (G x) x := by
  simp only [term, sigS_apply]

/-- **The dominant term** (Pór, arXiv:1805.07197, Theorem 6.1). For a sequence with the interval
crux, the Cramer coordinate `l` has an admissible bijection whose term beats every other term by a
factor `q`: the placement of the stable pattern. -/
theorem exists_dominant {q : ℝ} {w : ℕ → ℕ} (hr : 2 ≤ r) (hq : 1 < q)
    (hpos : ∀ i, ∀ t < d + 1, 0 < u i t)
    (hord : ∀ i j : Pt r d, i < j → ∀ t, t + 1 < d + 1 →
      q * (u i (t + 1) * u j t) < u j (t + 1) * u i t)
    (hw : CruxRank q d u w) (hprop : ∀ m, #{i | c i = m} ≤ d + 1) (eqv : Cl r d ≃ Rw r d)
    (l : Pt r d) :
    ∃ (F : Cl r d → Rw r d) (hF : Bijective F), (∀ x, ent c u l (F x) x ≠ 0) ∧
      VZ (cN c) 0 d (posE r d l) (zOf l F) ∧ Stable (cN c) w 0 d (posE r d l) (zOf l F) ∧
      (∀ j ∈ posE r d l, lvOf F j = place (cN c) d (posE r d l) (zOf l F) j) ∧
      ∀ σ, σ ≠ sigS eqv hF → q * |term c u l eqv σ| ≤ term c u l eqv (sigS eqv hF) := by
  classical
  set E := posE r d l with hE
  have hnonneg : ∀ σ, 0 ≤ term c u l eqv σ := fun σ =>
    prod_nonneg fun x _ => ent_nonneg_of hpos _ _
  obtain ⟨σ₀, -, hmax⟩ := exists_max_image (univ : Finset (Perm (Rw r d))) (term c u l eqv)
    univ_nonempty
  set F₀ : Cl r d → Rw r d := fun x => σ₀ (eqv x) with hF₀def
  have hF₀ : Bijective F₀ := σ₀.bijective.comp eqv.bijective
  have hσ₀ : sigS eqv hF₀ = σ₀ := Equiv.ext fun κ => by simp [sigS, F₀]
  have hplace : ∀ z, ValidZ (cN c) d E z →
      ∏ i ∈ E, uN u i (place (cN c) d E z i) ≤ term c u l eqv σ₀ := by
    intro z hz
    have hb := plF_bij (c := c) (l := l) hr hz
    have := hmax (sigS eqv hb) (mem_univ _)
    rwa [term_sigS, prod_adm (plF_ent_ne hpos),
      prod_congr rfl fun j hj => by rw [lvOf_plF hj]] at this
  have hposE : ∀ lv : ℕ → ℕ, (∀ i ∈ E, lv i ≤ d) → 0 < ∏ i ∈ E, uN u i (lv i) := fun lv h =>
    prod_pos fun i hi => uN_pos hpos i (h i hi)
  have hpos₀ : 0 < term c u l eqv σ₀ :=
    lt_of_lt_of_le (hposE _ fun i _ => place_le _ _ _ _ _)
      (hplace _ (validZ_gz d E (good_posE hr hprop l)))
  have hA₀ : ∀ x, ent c u l (F₀ x) x ≠ 0 := by
    have := hpos₀.ne'
    rw [term] at this
    exact fun x => prod_ne_zero_iff.1 this x (mem_univ x)
  have hval₀ : term c u l eqv σ₀ = ∏ i ∈ E, uN u i (lvOf F₀ i) := prod_adm hA₀
  have hV₀ := valid_lv_of hF₀ hA₀
  have hVZ₀ : VZ (cN c) 0 d E (zOf l F₀) := vz_iff_validZ.2 (validZ_of_valid hV₀)
  -- the improving switch of a non-stable placement
  have hswitch : ∀ z, VZ (cN c) 0 d E z → ¬ Stable (cN c) w 0 d E z →
      q * ∏ i ∈ E, uN u i (place (cN c) d E z i) < term c u l eqv σ₀ := by
    intro z hz hns
    unfold Stable at hns
    push Not at hns
    obtain ⟨s, τ, t, -, hsτ, hτt, htd, hmx, hzst, a, ha, b, hb, hb', hba⟩ := hns
    have hab : a < b := by
      refine lt_of_le_of_ne hba fun h => hzst ?_
      rw [← (mem_cls.1 (upper_subset _ _ ha)).2, ← (mem_cls.1 hb).2, h]
    refine lt_of_lt_of_le (switch_gain hpos hw hz hsτ hτt htd hmx hzst ha hb hb' hab)
      (hplace _ (validZ_swap (vz_iff_validZ.1 hz) (by omega) htd))
  have hpl₀ : ∀ j ∈ E, lvOf F₀ j = place (cN c) d E (zOf l F₀) j := by
    by_contra h
    push Not at h
    have h1 := prod_le_place hq.le hpos hord hV₀ h
    have h2 := hplace _ (validZ_of_valid hV₀)
    have h3 := hposE _ fun i hi => hV₀.1 i hi
    rw [hval₀] at h2
    nlinarith
  have hst₀ : Stable (cN c) w 0 d E (zOf l F₀) := by
    by_contra hns
    have h1 := hswitch _ hVZ₀ hns
    have e : ∏ i ∈ E, uN u i (lvOf F₀ i) = ∏ i ∈ E, uN u i (place (cN c) d E (zOf l F₀) i) :=
      prod_congr rfl fun j hj => by rw [hpl₀ j hj]
    rw [hval₀, e] at h1
    have h3 := hposE _ fun i _ => place_le (cN c) d E (zOf l F₀) i
    nlinarith
  refine ⟨F₀, hF₀, hA₀, hVZ₀, hst₀, hpl₀, fun σ hσ => ?_⟩
  rw [hσ₀] at hσ ⊢
  rw [abs_of_nonneg (hnonneg σ)]
  set G : Cl r d → Rw r d := fun x => σ (eqv x) with hGdef
  have hG : Bijective G := σ.bijective.comp eqv.bijective
  by_cases hA : ∀ x, ent c u l (G x) x ≠ 0
  · have hval : term c u l eqv σ = ∏ i ∈ E, uN u i (lvOf G i) := prod_adm hA
    have hV := valid_lv_of hG hA
    by_cases hpl : ∀ j ∈ E, lvOf G j = place (cN c) d E (zOf l G) j
    · have hVZ : VZ (cN c) 0 d E (zOf l G) := vz_iff_validZ.2 (validZ_of_valid hV)
      by_cases hst : Stable (cN c) w 0 d E (zOf l G)
      · exfalso
        have hz := stable_unique w d 0 d (by omega) E _ _ hVZ hst hVZ₀ hst₀
        have hGF : G = F₀ := by
          refine (eq_of_lvl hF₀ hG.1 hA₀ hA fun i hi => ?_).symm
          have hiE : (i : ℕ) ∈ E := mem_erase.2 ⟨fun h => hi (Fin.ext h), mem_range.2 i.2⟩
          rw [← lvOf_val, ← lvOf_val, hpl₀ _ hiE, hpl _ hiE]
          exact place_congr (fun v h1 h2 => (hz v (Nat.zero_le _) h2).symm) _
        apply hσ
        refine Equiv.ext fun κ => ?_
        have := congrFun hGF (eqv.symm κ)
        simpa [G, F₀] using this
      · have e : ∏ i ∈ E, uN u i (lvOf G i) = ∏ i ∈ E, uN u i (place (cN c) d E (zOf l G) i) :=
          prod_congr rfl fun j hj => by rw [hpl j hj]
        rw [hval, e]
        exact (hswitch _ hVZ hst).le
    · push Not at hpl
      rw [hval]
      exact (prod_le_place hq.le hpos hord hV hpl).trans (hplace _ (validZ_of_valid hV))
  · push Not at hA
    obtain ⟨x, hx⟩ := hA
    have : term c u l eqv σ = 0 := prod_eq_zero (mem_univ x) hx
    rw [this, mul_zero]
    exact hpos₀.le

/-- **The sign of a Cramer coordinate** (Pór, arXiv:1805.07197, §6). For `q > (r(d + 1))!`, the
Cramer coordinate `l` is nonzero, with the sign of the dominant bijection. -/
theorem pos_dominant {q : ℝ} {w : ℕ → ℕ} (hr : 2 ≤ r)
    (hqf : ((r * (d + 1)).factorial : ℝ) < q) (hpos : ∀ i, ∀ t < d + 1, 0 < u i t)
    (hord : ∀ i j : Pt r d, i < j → ∀ t, t + 1 < d + 1 →
      q * (u i (t + 1) * u j t) < u j (t + 1) * u i t)
    (hw : CruxRank q d u w) (hprop : ∀ m, #{i | c i = m} ≤ d + 1) (eqv : Cl r d ≃ Rw r d)
    (l : Pt r d) :
    ∃ (F : Cl r d → Rw r d) (hF : Bijective F), (∀ x, ent c u l (F x) x ≠ 0) ∧
      VZ (cN c) 0 d (posE r d l) (zOf l F) ∧ Stable (cN c) w 0 d (posE r d l) (zOf l F) ∧
      (∀ j ∈ posE r d l, lvOf F j = place (cN c) d (posE r d l) (zOf l F) j) ∧
      0 < ((sign (sigS eqv hF) : ℤ) : ℝ) * (tvA c u eqv).cramer bvec (eqv (.inl l)) := by
  have hf : (1 : ℝ) ≤ ((r * (d + 1)).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hq1 : 1 < q := by linarith
  have hq0 : 0 < q := by linarith
  obtain ⟨F, hF, hA, hVZ, hst, hpl, hdom⟩ := exists_dominant hr hq1 hpos hord hw hprop eqv l
  refine ⟨F, hF, hA, hVZ, hst, hpl, ?_⟩
  set σ0 := sigS eqv hF with hσ0def
  have hP : 0 < term c u l eqv σ0 := by
    rw [term_sigS]
    exact prod_pos fun x _ => lt_of_le_of_ne (ent_nonneg_of hpos _ _) (hA x).symm
  have hdom' : ∀ σ ∈ univ.erase σ0, |term c u l eqv σ| ≤ term c u l eqv σ0 / q := by
    intro σ hσ
    rw [le_div_iff₀ hq0, mul_comm]
    exact hdom σ (ne_of_mem_erase hσ)
  have hcard : ((univ.erase σ0).card : ℝ) < q := by
    calc ((univ.erase σ0).card : ℝ) ≤ (Fintype.card (Perm (Rw r d)) : ℝ) := by
          exact_mod_cast card_erase_le
      _ = ((r * (d + 1)).factorial : ℝ) := by
          rw [Fintype.card_perm]
          simp [Fintype.card_prod]
      _ < q := hqf
  refine key_of_dominant eqv l σ0 ?_
  calc ∑ σ ∈ univ.erase σ0, |term c u l eqv σ|
      ≤ ∑ σ ∈ univ.erase σ0, term c u l eqv σ0 / q := sum_le_sum hdom'
    _ = (univ.erase σ0).card * (term c u l eqv σ0 / q) := by rw [sum_const, nsmul_eq_mul]
    _ < q * (term c u l eqv σ0 / q) := mul_lt_mul_of_pos_right hcard (div_pos hP hq0)
    _ = term c u l eqv σ0 := mul_div_cancel₀ _ hq0.ne'

/-- For a proper coloring every Cramer coordinate is nonzero (Pór, arXiv:1805.07197, §8). -/
theorem cramer_ne_zero_of_cruxRank {q : ℝ} {w : ℕ → ℕ} (hr : 2 ≤ r)
    (hqf : ((r * (d + 1)).factorial : ℝ) < q) (hpos : ∀ i, ∀ t < d + 1, 0 < u i t)
    (hord : ∀ i j : Pt r d, i < j → ∀ t, t + 1 < d + 1 →
      q * (u i (t + 1) * u j t) < u j (t + 1) * u i t)
    (hw : CruxRank q d u w) (hprop : ∀ m, #{i | c i = m} ≤ d + 1) (eqv : Cl r d ≃ Rw r d)
    (l : Pt r d) : (tvA c u eqv).cramer bvec (eqv (.inl l)) ≠ 0 := by
  intro h
  obtain ⟨F, hF, -, -, -, -, hpos'⟩ := pos_dominant hr hqf hpos hord hw hprop eqv l
  rw [h, mul_zero] at hpos'
  exact lt_irrefl _ hpos'

/-- Exchanging two consecutive elements of a class does not change the placement of a pattern,
up to exchanging the two elements. -/
theorem place_pair {c' : ℕ → Fin r} {t : ℕ} {S : Finset ℕ} {a b : ℕ} (ha : a ∈ S) (hb : b ∈ S)
    (hab : a < b) (hc : c' a = c' b) (hbet : ∀ j, a < j → j < b → c' j ≠ c' a)
    (z : ℕ → Fin r) :
    place c' t (S.erase a) z b = place c' t (S.erase b) z a ∧
      ∀ i ∈ S, i ≠ a → i ≠ b → place c' t (S.erase a) z i = place c' t (S.erase b) z i := by
  have hplace : ∀ i i', c' i = c' i' → ab c' (S.erase a) i = ab c' (S.erase b) i' →
      place c' t (S.erase a) z i = place c' t (S.erase b) z i' := by
    intro i i' hci hab'
    unfold place
    rw [hci, hab']
  set m := c' a with hm
  set A := cls c' S m with hA
  have haA : a ∈ A := mem_cls.2 ⟨ha, rfl⟩
  have hbA : b ∈ A := mem_cls.2 ⟨hb, hc.symm⟩
  have hbet' : ∀ j ∈ A, a < j → b ≤ j := fun j hj h => by
    by_contra h'
    exact hbet j h (by omega) (mem_cls.1 hj).2
  obtain ⟨hpair, hoth⟩ := abv_erase_pair haA hbA hab hbet'
  refine ⟨hplace b a hc.symm ?_, fun i hi hia hib => hplace i i rfl ?_⟩
  · unfold ab
    rw [← hc, ← hm, cls_erase, cls_erase]
    exact hpair.symm
  · by_cases hci : c' i = m
    · unfold ab
      rw [hci, cls_erase, cls_erase]
      exact hoth i (mem_cls.2 ⟨hi, hci⟩) hia hib
    · unfold ab
      rw [cls_erase_of_ne (fun h => hci h.symm),
        cls_erase_of_ne (fun h => hci (h.symm.trans hc.symm))]

/-- **Opposite signs** (Pór, arXiv:1805.07197, Lemma 9.1 and Theorem 9.2). For a proper coloring
that is not colorful, two Cramer coordinates have opposite signs. -/
theorem exists_cramer_mul_neg_of_cruxRank {q : ℝ} {w : ℕ → ℕ} (hr : 2 ≤ r)
    (hqf : ((r * (d + 1)).factorial : ℝ) < q) (hpos : ∀ i, ∀ t < d + 1, 0 < u i t)
    (hord : ∀ i j : Pt r d, i < j → ∀ t, t + 1 < d + 1 →
      q * (u i (t + 1) * u j t) < u j (t + 1) * u i t)
    (hw : CruxRank q d u w) (hprop : ∀ m, #{i | c i = m} ≤ d + 1) (hc : ¬ Colorful r d c)
    (eqv : Cl r d ≃ Rw r d) :
    ∃ a b : Pt r d, (tvA c u eqv).cramer bvec (eqv (.inl a)) *
      (tvA c u eqv).cramer bvec (eqv (.inl b)) < 0 := by
  obtain ⟨ℓ₁, ℓ₂, h12, h1, h2, hc12, hbet, hagree⟩ := exists_stablePair_range (c := cN c) w
    (fun m => by rw [card_cls_posE]; exact hprop m) (colorfulN_of_colorful hc)
  have h1' := mem_range.1 h1
  have h2' := mem_range.1 h2
  set A : Pt r d := ⟨ℓ₁, h1'⟩ with hAdef
  set B : Pt r d := ⟨ℓ₂, h2'⟩ with hBdef
  have hAB : A ≠ B := fun h => by
    have := congrArg Fin.val h
    simp only [hAdef, hBdef] at this
    omega
  obtain ⟨F₁, hF₁, hA₁, hV₁, hS₁, hpl₁, hpos₁⟩ := pos_dominant hr hqf hpos hord hw hprop eqv A
  obtain ⟨F₂, hF₂, hA₂, hV₂, hS₂, hpl₂, hpos₂⟩ := pos_dominant hr hqf hpos hord hw hprop eqv B
  have hz : ∀ v ≤ d, zOf A F₁ v = zOf B F₂ v := fun v hv =>
    hagree _ _ hV₁ hS₁ hV₂ hS₂ v (Nat.zero_le _) hv
  have pair := place_pair (c' := cN c) (t := d) h1 h2 h12 hc12 hbet (zOf A F₁)
  have hpc : ∀ j, place (cN c) d (posE r d B) (zOf B F₂) j =
      place (cN c) d (posE r d B) (zOf A F₁) j :=
    place_congr fun v _ hv => (hz v hv).symm
  obtain ⟨e1i, e1s, e1u⟩ := eq_of_adm hA₁
  obtain ⟨e2i, e2s, e2u⟩ := eq_of_adm hA₂
  have hcAB : c A = c B := by rw [← cN_val (c := c) A, ← cN_val (c := c) B]; exact hc12
  have hmem : ∀ i : Pt r d, ((i : ℕ) ∈ range ((r - 1) * (d + 1) + 1)) := fun i => mem_range.2 i.2
  have hswap : ∀ x, F₂ x = F₁ (Equiv.swap (.inl A) (.inl B) x) := by
    intro x
    rcases x with i | s
    · by_cases hiA : i = A
      · rw [hiA, swap_apply_left, e2i A hAB, e1i B (Ne.symm hAB)]
        refine row_ext hcAB ?_
        simp only
        have hAE : (A : ℕ) ∈ posE r d B :=
          mem_erase.2 ⟨fun h => hAB (Fin.ext h), hmem A⟩
        have hBE : (B : ℕ) ∈ posE r d A :=
          mem_erase.2 ⟨fun h => hAB (Fin.ext h.symm), hmem B⟩
        rw [hpl₂ _ hAE, hpl₁ _ hBE, hpc]
        exact pair.1.symm
      · by_cases hiB : i = B
        · rw [hiB, swap_apply_right, e2s, e1s]
          exact row_ext (hz 0 (Nat.zero_le _)).symm rfl
        · rw [swap_apply_of_ne_of_ne (by simpa using hiA) (by simpa using hiB), e2i i hiB,
            e1i i hiA]
          refine row_ext rfl ?_
          simp only
          have hiE1 : (i : ℕ) ∈ posE r d A :=
            mem_erase.2 ⟨fun h => hiA (Fin.ext h), hmem i⟩
          have hiE2 : (i : ℕ) ∈ posE r d B :=
            mem_erase.2 ⟨fun h => hiB (Fin.ext h), hmem i⟩
          rw [hpl₂ _ hiE2, hpl₁ _ hiE1, hpc]
          exact (pair.2 i (hmem i) (fun h => hiA (Fin.ext h)) (fun h => hiB (Fin.ext h))).symm
    · rw [swap_apply_of_ne_of_ne (by simp) (by simp), e2u, e1u]
      exact row_ext (hz _ (by omega)).symm rfl
  have hsign := sign_sigS_comp_neg eqv hF₁ hF₂ _ (sign_swap (by simpa using hAB)) hswap
  rw [hsign] at hpos₂
  refine ⟨A, B, ?_⟩
  set sA := sign (sigS eqv hF₁)
  have hs : ((sA : ℤ) : ℝ) * ((sA : ℤ) : ℝ) = 1 := sign_cast_mul_self _
  have h3 := mul_pos hpos₁ hpos₂
  push_cast at h3
  nlinarith

end SuperDomTverberg

end TopComb
