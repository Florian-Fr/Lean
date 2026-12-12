module

public import TopComb.Por.StretchedLeading
public import TopComb.Por.LevelPair

@[expose] public section

/-!
# Admissible bijections and level assignments

For a coloring `c` of the positions `Pt r d` and a strictly increasing `e : Pt r d → ℕ`, the
admissible bijections of the matrix `ent c (su d e) l` (Cramer's rule for the coordinate `l`)
are the level assignments of the positions other than `l` (`valid_lv`): the point column `inl i`
goes to the row `(c i, λ i)`, and the column `inl l` and the unit columns go to the color missing
from their level. The weight `wt e l F` is the weight of the level assignment for the weights
`(d + 2)^(e i)`, which grow fast enough (`SI_pow`).

* `greedyF c l`: the admissible bijection of the greedy level assignment; it has the largest
  weight (`wt_lt_greedyF`), so it fixes the sign of the Cramer coordinate (`pos_greedyF`).
  Every Cramer coordinate of a proper coloring is nonzero (`cramer_ne_zero`).
* For a proper coloring that is not colorful, the pair rule (`exists_pair`) gives two positions
  whose greedy bijections differ by a transposition of columns, so two Cramer coordinates have
  opposite signs (`exists_cramer_mul_neg`).
-/

noncomputable section

open Finset Function Equiv Equiv.Perm

namespace TopComb

namespace StretchedTverberg

open OrdQTverberg LevelGreedy

variable {r d : ℕ}

/-- The coloring `c` of the positions, extended to `ℕ`. -/
def cN (c : Pt r d → Fin r) (i : ℕ) : Fin r :=
  if h : i < (r - 1) * (d + 1) + 1 then c ⟨i, h⟩ else c 0

/-- The places `e` of the positions, extended to `ℕ`. -/
def eN (e : Pt r d → ℕ) (i : ℕ) : ℕ := if h : i < (r - 1) * (d + 1) + 1 then e ⟨i, h⟩ else 0

/-- The positions other than `l`, as natural numbers. -/
def posE (r d : ℕ) (l : ℕ) : Finset ℕ := (range ((r - 1) * (d + 1) + 1)).erase l

/-- The levels of the point columns of a bijection, as a function on `ℕ`. -/
def lvOf (F : Cl r d → Rw r d) (i : ℕ) : ℕ :=
  if h : i < (r - 1) * (d + 1) + 1 then ((F (.inl ⟨i, h⟩)).2 : ℕ) else 0

variable {c : Pt r d → Fin r} {e : Pt r d → ℕ}

theorem cN_val (i : Pt r d) : cN c i = c i := by simp [cN, i.2]

theorem eN_val (i : Pt r d) : eN e i = e i := by simp [eN, i.2]

theorem lvOf_val (F : Cl r d → Rw r d) (i : Pt r d) : lvOf F i = ((F (.inl i)).2 : ℕ) := by
  simp [lvOf, i.2]

theorem map_erase_eq (l : Pt r d) : (univ.erase l).map Fin.valEmbedding = posE r d l := by
  ext j
  simp only [mem_map, mem_erase, mem_univ, and_true, Fin.valEmbedding_apply, posE, mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨fun h => hi (Fin.ext h), i.2⟩
  · rintro ⟨hj, hjn⟩
    exact ⟨⟨j, hjn⟩, fun h => hj (by rw [← h]), rfl⟩

theorem sum_posE (l : Pt r d) (f : ℕ → ℕ) :
    ∑ j ∈ posE r d l, f j = ∑ i ∈ univ.erase l, f i := by
  rw [← map_erase_eq, sum_map]
  rfl

/-- The weight of a bijection is the weight of its level assignment. -/
theorem wt_eq_weight (l : Pt r d) (F : Cl r d → Rw r d) :
    wt e l F = weight (fun i => (d + 2) ^ eN e i) (posE r d l) (lvOf F) := by
  rw [wt, weight, sum_posE]
  exact sum_congr rfl fun i _ => by rw [lvOf_val, eN_val]

/-- The weights `(d + 2)^(e i)` grow fast enough for the greedy assignment. -/
theorem SI_pow (he : StrictMono e) (l : Pt r d) :
    SI (fun i => (d + 2) ^ eN e i) d (posE r d l) := by
  intro p hp
  have hpn : p < (r - 1) * (d + 1) + 1 := mem_range.1 (mem_of_mem_erase hp)
  rw [mul_sum]
  refine sum_mul_pow_lt (K := d + 2) (a := fun _ => d + 1) (f := eN e) (by omega) ?_ ?_
    (fun _ _ => by omega)
  · intro i hi j hj h
    simp only [coe_filter, Set.mem_ofPred_eq, posE, mem_erase, mem_range] at hi hj
    simp only [eN, hi.1.2, hj.1.2, dite_true] at h
    exact congrArg Fin.val (he.injective h)
  · intro i hi
    simp only [mem_filter, posE, mem_erase, mem_range] at hi
    simp only [eN, hi.1.2, hpn, dite_true]
    exact he (show (⟨i, hi.1.2⟩ : Pt r d) < ⟨p, hpn⟩ from hi.2)

theorem card_cls_posE (m : Fin r) :
    #(cls (cN c) (range ((r - 1) * (d + 1) + 1)) m) = #{i | c i = m} := by
  rw [← card_map Fin.valEmbedding]
  congr 1
  ext j
  simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_cls, mem_range]
  constructor
  · rintro ⟨hj, hc⟩
    exact ⟨⟨j, hj⟩, by rw [← hc]; exact (cN_val (c := c) ⟨j, hj⟩).symm, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i.2, by rw [cN_val, hi]⟩

/-- The positions other than `l` admit level assignments when every class has at most `d + 1`
elements. -/
theorem good_posE (hr : 2 ≤ r) (hprop : ∀ m, #{i | c i = m} ≤ d + 1) (l : Pt r d) :
    Good (cN c) d (posE r d l) :=
  good_erase (by omega) l.2 fun m => by rw [card_cls_posE]; exact hprop m

/-! ### Admissible bijections are level assignments -/

/-- The column of the matrix `ent c u l` that is not a point column other than `l`, at level
`v`. -/
def ncol (l : Pt r d) (v : ℕ) : Cl r d :=
  if v = 0 then .inl l else if h' : v - 1 < d then .inr ⟨v - 1, h'⟩ else .inl l

/-- The colors missing from the levels of a bijection. -/
def zOf (l : Pt r d) (F : Cl r d → Rw r d) (v : ℕ) : Fin r := (F (ncol l v)).1

variable {l : Pt r d} {F : Cl r d → Rw r d}

theorem ncol_lvl (hA : ∀ x, ent c (su d e) l (F x) x ≠ 0) {v : ℕ} (hv : v ≤ d) :
    ((F (ncol l v)).2 : ℕ) = v := by
  unfold ncol
  split_ifs with h h'
  · rw [adm_self hA, h]
  · rw [adm_unit hA]
    simp only
    omega
  · omega

theorem eq_ncol (hA : ∀ x, ent c (su d e) l (F x) x ≠ 0) {x : Cl r d} {v : ℕ}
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

theorem ncol_ne (l : Pt r d) (v : ℕ) (i : Pt r d) (hi : i ≠ l) : ncol l v ≠ .inl i := by
  unfold ncol
  split_ifs <;> simp [Ne.symm hi]

/-- An admissible bijection is a level assignment of the positions other than `l`. -/
theorem valid_lv (hF : Bijective F) (hA : ∀ x, ent c (su d e) l (F x) x ≠ 0) :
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
      row_ext rfl (ncol_lvl hA hv)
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
        exact hxn (eq_ncol hA (by rw [hx]) fun i hi h' => h i hi h')
      rw [card_eq_one]
      refine ⟨i, eq_singleton_iff_unique_mem.2 ⟨by simp [hil, hx], fun i' hi' => ?_⟩⟩
      simp only [mem_filter, mem_univ, true_and] at hi'
      have := hF.1 (hi'.2.trans hx.symm)
      simpa using this

/-! ### The greedy bijection -/

variable (c l) in
/-- The bijection of the greedy level assignment of the positions other than `l`. -/
def greedyF : Cl r d → Rw r d
  | .inl i => if i = l then (gz (cN c) d (posE r d l) 0, 0) else
      (c i, ⟨glv (cN c) d (posE r d l) i, Nat.lt_succ_of_le (place_le _ _ _ _ _)⟩)
  | .inr s => (gz (cN c) d (posE r d l) (s + 1), s.succ)

theorem greedyF_inl {i : Pt r d} (hi : i ≠ l) :
    greedyF c l (.inl i) = (c i, ⟨glv (cN c) d (posE r d l) i,
      Nat.lt_succ_of_le (place_le _ _ _ _ _)⟩) := by
  simp [greedyF, hi]

theorem greedyF_self : greedyF c l (.inl l) = (gz (cN c) d (posE r d l) 0, 0) := by
  simp [greedyF]

theorem greedyF_inr (s : Fin d) :
    greedyF c l (.inr s) = (gz (cN c) d (posE r d l) (s + 1), s.succ) := rfl

theorem greedyF_ent_ne (l : Pt r d) (x : Cl r d) : ent c (su d e) l (greedyF c l x) x ≠ 0 := by
  rcases x with i | s
  · by_cases hi : i = l
    · subst hi
      rw [greedyF_self]
      simp [ent, bvec]
    · rw [greedyF_inl hi]
      simp only [ent, Sum.inl.injEq, hi, ite_false, tvMat, ite_true]
      exact (su_pos _ _).ne'
  · rw [greedyF_inr]
    simp [ent, tvMat]

theorem greedyF_bij (hr : 2 ≤ r) (hprop : ∀ m, #{i | c i = m} ≤ d + 1) (l : Pt r d) :
    Bijective (greedyF c l) := by
  have hV := valid_glv (good_posE hr hprop l)
  set g := glv (cN c) d (posE r d l)
  set z := gz (cN c) d (posE r d l)
  have hmem : ∀ i : Pt r d, i ≠ l → (i : ℕ) ∈ posE r d l := fun i hi =>
    mem_erase.2 ⟨fun h => hi (Fin.ext h), mem_range.2 i.2⟩
  -- no point sits in the slot of the missing color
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
    · rw [hi, greedyF_self, greedyF_inl hi'] at h1 h2
      exact (hmiss i' 0 hi' (Nat.zero_le _) h1.symm h2.symm).elim
    · rw [hi', greedyF_self, greedyF_inl hi] at h1 h2
      exact (hmiss i 0 hi (Nat.zero_le _) h1 h2).elim
    · rw [greedyF_inl hi, greedyF_inl hi'] at h1 h2
      rw [huniq i i' hi hi' h1 h2]
  · by_cases hi : i = l
    · rw [hi, greedyF_self, greedyF_inr] at h2
      simp at h2
    · rw [greedyF_inl hi, greedyF_inr] at h1 h2
      simp only [Fin.val_succ] at h2
      exact (hmiss i _ hi (by omega) h1 h2).elim
  · by_cases hi' : i' = l
    · rw [hi', greedyF_self, greedyF_inr] at h2
      simp at h2
    · rw [greedyF_inl hi', greedyF_inr] at h1 h2
      simp only [Fin.val_succ] at h2
      exact (hmiss i' _ hi' (by omega) h1.symm h2.symm).elim
  · rw [greedyF_inr, greedyF_inr] at h2
    simp only [Fin.val_succ] at h2
    rw [Fin.ext (by omega : (s : ℕ) = s')]

theorem lvOf_greedyF {j : ℕ} (hj : j ∈ posE r d l) :
    lvOf (greedyF c l) j = glv (cN c) d (posE r d l) j := by
  have hjn : j < (r - 1) * (d + 1) + 1 := mem_range.1 (mem_of_mem_erase hj)
  have hjl : (⟨j, hjn⟩ : Pt r d) ≠ l := fun h => (ne_of_mem_erase hj) (by rw [← h])
  rw [show j = ((⟨j, hjn⟩ : Pt r d) : ℕ) from rfl, lvOf_val, greedyF_inl hjl]

/-- **The greedy bijection has the largest weight** among the admissible bijections. -/
theorem wt_lt_greedyF (hr : 2 ≤ r) (he : StrictMono e) (hprop : ∀ m, #{i | c i = m} ≤ d + 1)
    (l : Pt r d) {G : Cl r d → Rw r d} (hG : Bijective G)
    (hA : ∀ x, ent c (su d e) l (G x) x ≠ 0) (hne : G ≠ greedyF c l) :
    wt e l G < wt e l (greedyF c l) := by
  have hle : wt e l G ≤ wt e l (greedyF c l) := by
    rw [wt_eq_weight, wt_eq_weight, weight_congr fun j hj => lvOf_greedyF hj]
    exact weight_le_glv (valid_lv hG hA) (SI_pow he l)
  refine lt_of_le_of_ne hle fun h => hne ?_
  exact eq_of_wt_eq he.injective hG (greedyF_bij hr hprop l) hA (greedyF_ent_ne l) h

theorem pos_greedyF (hr : 2 ≤ r) (he : StrictMono e) (hprop : ∀ m, #{i | c i = m} ≤ d + 1)
    (eqv : Cl r d ≃ Rw r d) (l : Pt r d) :
    0 < ((sign (sigS eqv (greedyF_bij hr hprop l)) : ℤ) : ℝ) *
      (tvA c (su d e) eqv).cramer bvec (eqv (.inl l)) :=
  sign_cramer he.injective eqv l (greedyF_bij hr hprop l) (greedyF_ent_ne l)
    fun _ hG hA hne => wt_lt_greedyF hr he hprop l hG hA hne

/-- For a proper coloring every Cramer coordinate is nonzero. -/
theorem cramer_ne_zero (hr : 2 ≤ r) (he : StrictMono e) (hprop : ∀ m, #{i | c i = m} ≤ d + 1)
    (eqv : Cl r d ≃ Rw r d) (l : Pt r d) : (tvA c (su d e) eqv).cramer bvec (eqv (.inl l)) ≠ 0 := by
  intro h
  have := pos_greedyF hr he hprop eqv l
  rw [h, mul_zero] at this
  exact lt_irrefl _ this

theorem colorfulN_of_colorful (hc : ¬ Colorful r d c) : ¬ ColorfulN r d (cN c) := by
  intro h
  refine hc fun k => (Finite.injective_iff_bijective).1 fun j j' hjj => ?_
  have h1 := h k (Nat.le_of_lt_succ k.2) j j.2 j' j'.2
  rw [cN, cN, dite_eq_left (window_lt k.2 j.2), dite_eq_left (window_lt k.2 j'.2)] at h1
  exact Fin.ext (h1 hjj)

/-- **Opposite signs.** For a proper coloring that is not colorful, two Cramer coordinates have
opposite signs. -/
theorem exists_cramer_mul_neg (hr : 2 ≤ r) (he : StrictMono e)
    (hprop : ∀ m, #{i | c i = m} ≤ d + 1) (hc : ¬ Colorful r d c) (eqv : Cl r d ≃ Rw r d) :
    ∃ a b : Pt r d, (tvA c (su d e) eqv).cramer bvec (eqv (.inl a)) *
      (tvA c (su d e) eqv).cramer bvec (eqv (.inl b)) < 0 := by
  obtain ⟨a, b, hab, hbn, hcab, hbet, hz⟩ := exists_pair hr d (cN c)
    (fun m => by rw [card_cls_posE]; exact hprop m) (colorfulN_of_colorful hc)
  set A : Pt r d := ⟨a, by omega⟩ with hA
  set B : Pt r d := ⟨b, hbn⟩ with hB
  have hAB : A ≠ B := fun h => by
    have := congrArg Fin.val h
    simp only [hA, hB] at this
    omega
  have hposE : ∀ l : Pt r d, posE r d l = (range ((r - 1) * (d + 1) + 1)).erase l := fun _ => rfl
  have hpair := glv_pair (E := range ((r - 1) * (d + 1) + 1)) (mem_range.2 (by omega))
    (mem_range.2 hbn) hab hcab (fun j _ h1 h2 => hbet j h1 h2) hz
  have hcAB : c A = c B := (cN_val (c := c) A).symm.trans (hcab.trans (cN_val (c := c) B))
  -- the two greedy bijections differ by the transposition of the columns `inl A`, `inl B`
  have hswap : ∀ x, greedyF c B x = greedyF c A (Equiv.swap (.inl A) (.inl B) x) := by
    intro x
    rcases x with i | s
    · by_cases hiA : i = A
      · subst hiA
        rw [swap_apply_left, greedyF_inl hAB, greedyF_inl hAB.symm]
        refine row_ext hcAB ?_
        simp only
        exact hpair.1.symm
      · by_cases hiB : i = B
        · subst hiB
          rw [swap_apply_right, greedyF_self, greedyF_self]
          refine row_ext ?_ rfl
          exact (hz 0 (Nat.zero_le _)).symm
        · rw [swap_apply_of_ne_of_ne (by simpa using hiA) (by simpa using hiB),
            greedyF_inl hiA, greedyF_inl hiB]
          refine row_ext rfl ?_
          simp only
          refine (hpair.2 i (mem_range.2 i.2) (fun h => hiA (Fin.ext h))
            (fun h => hiB (Fin.ext h))).symm
    · rw [swap_apply_of_ne_of_ne (by simp) (by simp), greedyF_inr, greedyF_inr]
      exact row_ext (hz _ (by omega)).symm rfl
  have hsign := sign_sigS_comp_neg eqv (greedyF_bij hr hprop A) (greedyF_bij hr hprop B) _
    (sign_swap (by simpa using hAB)) hswap
  have h1 := pos_greedyF (e := e) hr he hprop eqv A
  have h2 := pos_greedyF (e := e) hr he hprop eqv B
  rw [hsign] at h2
  refine ⟨A, B, ?_⟩
  set sA := sign (sigS eqv (greedyF_bij hr hprop A))
  have hs : ((sA : ℤ) : ℝ) * ((sA : ℤ) : ℝ) = 1 := sign_cast_mul_self _
  have h3 := mul_pos h1 h2
  push_cast at h3
  nlinarith

end StretchedTverberg

end TopComb
