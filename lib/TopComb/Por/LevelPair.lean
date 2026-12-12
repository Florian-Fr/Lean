module

public import TopComb.Por.LevelGreedy

@[expose] public section

/-!
# Two consecutive elements of a class with the same greedy pattern

Let `c` color the positions `0, …, n - 1`, `n = (r - 1)(d + 1) + 1`, with every class of at most
`d + 1` elements. If the coloring is not colorful (`ColorfulN`), there are two consecutive
elements `a < b` of one class such that the greedy level assignments of the positions without
`a` and without `b` (levels `0, …, d`) have the same missing colors (`exists_pair`). Then the two
greedy assignments agree after exchanging `a` and `b` (`glv_pair`).

The proof is by induction on `d`, following the case analysis of Pór (arXiv:1805.07197, §8) for
the top level. Let `x = (r - 1) d`, `U = {0, …, x}` and `V = {x, …, n - 1}` (the last window).
* If every class meets `V` and has at most `d` elements in `U`, the window `V` is colorful, the
  top level of every greedy assignment without a position `ℓ ∈ U` is `V ∖ {x}`, missing the color
  of `x`, and the rest is the greedy assignment of `U ∖ {ℓ}`: induction (`gz_reduce`).
* If every class missing from `V` has `d + 1` elements in `U`, and some class `m` does, the first
  two elements of `m` work: without either of them the top level misses `m`, and below it the class
  `m` fills every level, so its elements are never compared (`gz_tight`).
* Otherwise some class missing from `V` has at most `d` elements, and it is deficient with
  maximum below `x`; some class `m` meets `V` twice, and its last two elements work: the top level
  misses the same color without either of them, and what remains is the same set.
-/

noncomputable section

open Finset

namespace TopComb

namespace LevelGreedy

variable {r : ℕ} {c : ℕ → Fin r}

/-- The positions `0, …, (r - 1)(d + 1)` are colorful under `c`: every window
`{(r - 1) k, …, (r - 1) k + r - 1}` has `r` distinct colors. -/
def ColorfulN (r d : ℕ) (c : ℕ → Fin r) : Prop :=
  ∀ k ≤ d, ∀ j < r, ∀ j' < r, c ((r - 1) * k + j) = c ((r - 1) * k + j') → j = j'

/-! ### Basic facts on the greedy choice -/

theorem gz_succ_top (t : ℕ) (E : Finset ℕ) : gz c (t + 1) E (t + 1) = beta c E (t + 1) := by
  simp [gz]

theorem gz_succ_of_le {t s : ℕ} (hs : s ≤ t) (E : Finset ℕ) :
    gz c (t + 1) E s = gz c t (E \ topOf c E (beta c E (t + 1))) s := by
  simp only [gz, ite_eq_right (show s ≠ t + 1 by omega)]

theorem ab_congr {E E' : Finset ℕ} {i : ℕ} (h : cls c E (c i) = cls c E' (c i)) :
    ab c E i = ab c E' i := by
  unfold ab
  rw [h]

/-- Under `Good` the greedy choice is the unique deficient class of smallest key. -/
theorem key_beta_lt {E : Finset ℕ} {t : ℕ} (hG : Good c t E) {m : Fin r}
    (hm : #(cls c E m) ≤ t) (hne : m ≠ beta c E t) : key c E (beta c E t) < key c E m := by
  have hD := defic_nonempty hG
  have hle := key_beta_le hD hm
  refine lt_of_le_of_ne hle fun heq => hne ?_
  rcases Nat.eq_zero_or_pos (key c E m) with h0 | h0
  · rw [h0, key_eq_zero_iff] at heq
    rw [key_eq_zero_iff] at h0
    exact eq_of_cls_empty hG h0 heq
  · have hm' : (cls c E m).Nonempty := by
      rw [nonempty_iff_ne_empty]
      intro he
      rw [← key_eq_zero_iff] at he
      omega
    have hb : (cls c E (beta c E t)).Nonempty := by
      rw [nonempty_iff_ne_empty]
      intro he
      rw [← key_eq_zero_iff] at he
      omega
    rw [key_eq_max hm', key_eq_max hb] at heq
    have h1 := (mem_cls.1 (max'_mem _ hm')).2
    have h2 := (mem_cls.1 (max'_mem _ hb)).2
    rw [Nat.add_right_cancel heq] at h2
    exact h1.symm.trans h2

theorem cls_eq_of_agree {E₁ E₂ : Finset ℕ} {m : Fin r}
    (h : ∀ i, c i ≠ m → (i ∈ E₁ ↔ i ∈ E₂)) {m' : Fin r} (hm : m' ≠ m) :
    cls c E₁ m' = cls c E₂ m' := by
  ext i
  simp only [mem_cls]
  constructor
  · rintro ⟨hi, rfl⟩
    exact ⟨(h i hm).1 hi, rfl⟩
  · rintro ⟨hi, rfl⟩
    exact ⟨(h i hm).2 hi, rfl⟩

/-- **A class that fills every level is never compared**: the greedy pattern does not depend on
its elements. -/
theorem gz_tight {m : Fin r} : ∀ (t : ℕ) (E₁ E₂ : Finset ℕ), Good c t E₁ → Good c t E₂ →
    (∀ i, c i ≠ m → (i ∈ E₁ ↔ i ∈ E₂)) → #(cls c E₁ m) = t + 1 → #(cls c E₂ m) = t + 1 →
      ∀ s ≤ t, gz c t E₁ s = gz c t E₂ s := by
  have hbeta : ∀ (t : ℕ) (E₁ E₂ : Finset ℕ), (∀ i, c i ≠ m → (i ∈ E₁ ↔ i ∈ E₂)) →
      #(cls c E₁ m) = t + 1 → #(cls c E₂ m) = t + 1 → beta c E₁ t = beta c E₂ t := by
    intro t E₁ E₂ h h1 h2
    refine beta_congr (fun m' => ?_) fun m' hm' => ?_
    · by_cases hm : m' = m
      · subst hm
        omega
      · rw [cls_eq_of_agree h hm]
    · have hm : m' ≠ m := by
        rintro rfl
        omega
      exact key_congr (cls_eq_of_agree h hm)
  intro t
  induction t with
  | zero =>
    intro E₁ E₂ _ _ h h1 h2 s _
    simp only [gz]
    exact hbeta 0 E₁ E₂ h h1 h2
  | succ t ih =>
    intro E₁ E₂ hG₁ hG₂ h h1 h2 s hs
    have hb := hbeta _ _ _ h h1 h2
    rcases Nat.lt_or_ge s (t + 1) with hs' | hs'
    · rw [gz_succ_of_le (by omega), gz_succ_of_le (by omega)]
      have hG₁' := good_step hG₁
      have hG₂' := good_step hG₂
      rw [hb] at hG₁' ⊢
      set β := beta c E₂ (t + 1) with hβ
      have hβm : m ≠ β := by
        intro hm
        have := beta_defic (defic_nonempty hG₂)
        rw [← hβ, ← hm] at this
        omega
      refine ih _ _ hG₁' hG₂' (fun i hi => ?_) ?_ ?_ s (by omega)
      · have hab : ab c E₁ i = ab c E₂ i := ab_congr (cls_eq_of_agree h hi)
        simp only [mem_sdiff, mem_topOf, h i hi, hab]
      · have := card_cls_sdiff_topOf (c := c) (E := E₁) (m := β) (m' := m) fun _ => by
          rw [← card_pos]; omega
        rw [ite_eq_right hβm] at this
        omega
      · have := card_cls_sdiff_topOf (c := c) (E := E₂) (m := β) (m' := m) fun _ => by
          rw [← card_pos]; omega
        rw [ite_eq_right hβm] at this
        omega
    · obtain rfl : s = t + 1 := by omega
      rw [gz_succ_top, gz_succ_top, hb]

theorem abv_erase' {A : Finset ℕ} {a : ℕ} (ha : a ∈ A) (i : ℕ) :
    abv (A.erase a) i + (if i < a then 1 else 0) = abv A i := by
  split_ifs with h
  · exact abv_erase ha h
  · unfold abv
    rw [add_zero]
    congr 1
    ext j
    simp only [mem_filter, mem_erase]
    constructor
    · rintro ⟨⟨-, hj⟩, h'⟩
      exact ⟨hj, h'⟩
    · rintro ⟨hj, h'⟩
      exact ⟨⟨by omega, hj⟩, h'⟩

/-- **Exchanging the pair.** If the greedy patterns without `a` and without `b` agree, for
consecutive elements `a < b` of one class, the greedy assignments agree after exchanging `a`
and `b`. -/
theorem glv_pair {t : ℕ} {E : Finset ℕ} {a b : ℕ} (ha : a ∈ E) (hb : b ∈ E) (hab : a < b)
    (hc : c a = c b) (hbet : ∀ j ∈ E, a < j → j < b → c j ≠ c a)
    (hz : ∀ s ≤ t, gz c t (E.erase a) s = gz c t (E.erase b) s) :
    glv c t (E.erase a) b = glv c t (E.erase b) a ∧
      ∀ i ∈ E, i ≠ a → i ≠ b → glv c t (E.erase a) i = glv c t (E.erase b) i := by
  have hpl : ∀ (E' : Finset ℕ) i, glv c t E' i = place c t E' (gz c t E') i := fun _ _ => rfl
  have hzz : ∀ i, place c t (E.erase a) (gz c t (E.erase a)) i =
      place c t (E.erase a) (gz c t (E.erase b)) i :=
    place_congr fun v _ hv => hz v hv
  have hplace : ∀ i i', c i = c i' → ab c (E.erase a) i = ab c (E.erase b) i' →
      glv c t (E.erase a) i = glv c t (E.erase b) i' := by
    intro i i' hci hab'
    rw [hpl, hpl, hzz]
    unfold place
    rw [hci, hab']
  set m := c a with hm
  have hclsa : cls c (E.erase a) m = (cls c E m).erase a := by
    ext j; simp only [mem_cls, mem_erase]; tauto
  have hclsb : cls c (E.erase b) m = (cls c E m).erase b := by
    ext j; simp only [mem_cls, mem_erase]; rw [hc]; tauto
  have haA : a ∈ cls c E m := mem_cls.2 ⟨ha, rfl⟩
  have hbA : b ∈ cls c E m := mem_cls.2 ⟨hb, hc.symm⟩
  refine ⟨hplace b a hc.symm ?_, fun i hi hia hib => hplace i i rfl ?_⟩
  · unfold ab
    rw [← hc, ← hm, hclsa, hclsb]
    have h1 := abv_erase' haA b
    have h2 := abv_erase' hbA a
    rw [ite_eq_right (by omega)] at h1
    rw [ite_eq_left hab] at h2
    have h3 : abv (cls c E m) a = abv (cls c E m) b + 1 := by
      unfold abv
      have : {j ∈ cls c E m | a < j} = insert b {j ∈ cls c E m | b < j} := by
        ext j
        simp only [mem_filter, mem_insert, mem_cls]
        constructor
        · rintro ⟨⟨hj, hcj⟩, h⟩
          by_contra h'
          push Not at h'
          exact hbet j hj h (lt_of_le_of_ne (h'.2 ⟨hj, hcj⟩) h'.1) hcj
        · rintro (rfl | ⟨⟨hj, hcj⟩, h⟩)
          · exact ⟨⟨hb, hc.symm⟩, hab⟩
          · exact ⟨⟨hj, hcj⟩, hab.trans h⟩
      rw [this, card_insert_of_notMem (by simp)]
    omega
  · by_cases hci : c i = m
    · unfold ab
      rw [hci, hclsa, hclsb]
      have h1 := abv_erase' haA i
      have h2 := abv_erase' hbA i
      have h3 : (i < a ↔ i < b) := by
        constructor
        · intro h; omega
        · intro h
          by_contra h'
          exact hbet i hi (by omega) h hci
      by_cases h4 : i < a
      · rw [ite_eq_left h4] at h1
        rw [ite_eq_left (h3.1 h4)] at h2
        omega
      · rw [ite_eq_right h4] at h1
        rw [ite_eq_right (fun h => h4 (h3.2 h))] at h2
        omega
    · refine ab_congr ?_
      ext j
      simp only [mem_cls, mem_erase]
      constructor
      · rintro ⟨⟨hja, hj⟩, hcj⟩
        refine ⟨⟨fun h => hci ?_, hj⟩, hcj⟩
        rw [← hcj, h]
        exact hc.symm
      · rintro ⟨⟨hjb, hj⟩, hcj⟩
        refine ⟨⟨fun h => hci ?_, hj⟩, hcj⟩
        rw [← hcj, h]

/-! ### The pair rule -/

/-- `a < b` are consecutive elements of one class whose greedy patterns (levels `0, …, d`, on
the positions `0, …, (r - 1)(d + 1)` without `a`, resp. without `b`) agree. -/
def PairAt (r d : ℕ) (c : ℕ → Fin r) (a b : ℕ) : Prop :=
  a < b ∧ b < (r - 1) * (d + 1) + 1 ∧ c a = c b ∧ (∀ j, a < j → j < b → c j ≠ c a) ∧
    ∀ s ≤ d, gz c d ((range ((r - 1) * (d + 1) + 1)).erase a) s =
      gz c d ((range ((r - 1) * (d + 1) + 1)).erase b) s

theorem good_erase {t ℓ : ℕ} (hr : 1 ≤ r) (hℓ : ℓ < (r - 1) * (t + 1) + 1)
    (hprop : ∀ m, #(cls c (range ((r - 1) * (t + 1) + 1)) m) ≤ t + 1) :
    Good c t ((range ((r - 1) * (t + 1) + 1)).erase ℓ) := by
  refine ⟨?_, fun m => (card_le_card fun i hi => ?_).trans (hprop m)⟩
  · rw [card_erase_of_mem (mem_range.2 hℓ), card_range, Nat.add_sub_cancel]
    obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    rw [Nat.succ_mul]
  · rw [mem_cls] at hi ⊢
    exact ⟨mem_of_mem_erase hi.1, hi.2⟩

theorem cls_erase_of_ne {E : Finset ℕ} {ℓ : ℕ} {m : Fin r} (h : c ℓ ≠ m) :
    cls c (E.erase ℓ) m = cls c E m := by
  ext i
  simp only [mem_cls, mem_erase]
  constructor
  · rintro ⟨⟨-, hi⟩, hc⟩
    exact ⟨hi, hc⟩
  · rintro ⟨hi, hc⟩
    exact ⟨⟨by rintro rfl; exact h hc, hi⟩, hc⟩

theorem cls_erase {E : Finset ℕ} {ℓ : ℕ} {m : Fin r} :
    cls c (E.erase ℓ) m = (cls c E m).erase ℓ := by
  ext i
  simp only [mem_cls, mem_erase]
  tauto

theorem sum_card_cls_Ico {x r' : ℕ} : ∑ m, #(cls c (Ico x (x + r')) m) = r' := by
  rw [sum_card_cls, Nat.card_Ico, Nat.add_sub_cancel_left]

/-- **Case: the first two elements of a class.** If every class missing from the last window
has `d + 2` elements in `U`, the first two elements of such a class form a pair. -/
theorem pair_first (hr : 2 ≤ r) {d : ℕ}
    (hprop : ∀ m, #(cls c (range ((r - 1) * (d + 1 + 1) + 1)) m) ≤ d + 1 + 1) {m : Fin r}
    (hm : d + 2 ≤ #(cls c (range ((r - 1) * (d + 1) + 1)) m))
    (hA : ∀ m'', cls c (Ico ((r - 1) * (d + 1)) ((r - 1) * (d + 1 + 1) + 1)) m'' = ∅ →
      d + 2 ≤ #(cls c (range ((r - 1) * (d + 1) + 1)) m'')) :
    ∃ a b, PairAt r (d + 1) c a b := by
  set x := (r - 1) * (d + 1) with hx
  set n := (r - 1) * (d + 1 + 1) + 1 with hn
  have hxn : x + r = n := by
    rw [hx, hn, Nat.mul_succ (r - 1) (d + 1)]
    omega
  set A := cls c (range n) m with hAdef
  have hUA : cls c (range (x + 1)) m ⊆ A := fun i hi => by
    rw [mem_cls] at hi ⊢
    exact ⟨mem_range.2 (by have := mem_range.1 hi.1; omega), hi.2⟩
  have hAU : A = cls c (range (x + 1)) m :=
    (eq_of_subset_of_card_le hUA (by have := hprop m; rw [← hAdef] at this; omega)).symm
  have hAcard : #A = d + 2 := by
    have := hprop m
    rw [← hAdef] at this
    have := card_le_card hUA
    omega
  have hAx : ∀ i ∈ A, i ≤ x := fun i hi => by
    rw [hAU, mem_cls, mem_range] at hi
    omega
  have hAm : ∀ i ∈ A, c i = m := fun i hi => (mem_cls.1 hi).2
  have hAn : ∀ i ∈ A, i < n := fun i hi => mem_range.1 (mem_cls.1 hi).1
  have hAne : A.Nonempty := by rw [← card_pos]; omega
  set a := A.min' hAne with ha
  have haA : a ∈ A := min'_mem _ _
  have hA'ne : (A.erase a).Nonempty := by
    rw [← card_pos, card_erase_of_mem haA]
    omega
  set b := (A.erase a).min' hA'ne with hb
  have hbA' : b ∈ A.erase a := min'_mem _ _
  have hbA : b ∈ A := mem_of_mem_erase hbA'
  have hab : a < b := lt_of_le_of_ne (min'_le _ _ hbA) (ne_of_mem_erase hbA').symm
  -- without any element of `A`, the top level misses `m`
  have hbeta : ∀ ℓ ∈ A, beta c ((range n).erase ℓ) (d + 1) = m := by
    intro ℓ hℓ
    have hcl : cls c ((range n).erase ℓ) m = A.erase ℓ := cls_erase
    have hclne : (cls c ((range n).erase ℓ) m).Nonempty := by
      rw [hcl, ← card_pos, card_erase_of_mem hℓ]
      omega
    refine beta_eq (by rw [hcl, card_erase_of_mem hℓ]; omega) fun m'' hm'' hdef => ?_
    by_contra hk
    push Not at hk
    have hc'' : cls c ((range n).erase ℓ) m'' = cls c (range n) m'' :=
      cls_erase_of_ne (by rw [hAm ℓ hℓ]; exact Ne.symm hm'')
    have hV : cls c (Ico x n) m'' = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro j hj
      rw [mem_cls, mem_Ico] at hj
      have hjE : j ∈ cls c ((range n).erase ℓ) m'' := by
        rw [hc'', mem_cls]
        exact ⟨mem_range.2 hj.1.2, hj.2⟩
      have h1 := le_key hjE
      rw [key_eq_max hclne] at hk
      obtain ⟨M, hMdef⟩ : ∃ M, M = (cls c ((range n).erase ℓ) m).max' hclne := ⟨_, rfl⟩
      have hMmem : M ∈ cls c ((range n).erase ℓ) m := hMdef ▸ max'_mem _ hclne
      rw [← hMdef] at hk
      have hMA : M ∈ A := by
        rw [hcl] at hMmem
        exact mem_of_mem_erase hMmem
      have h2 := hAx M hMA
      have hjM : j = M := by omega
      have := hAm M hMA
      rw [← hjM, hj.2] at this
      exact hm'' this
    have h1 := hA m'' hV
    have h2 : cls c (range (x + 1)) m'' ⊆ cls c (range n) m'' := fun i hi => by
      rw [mem_cls] at hi ⊢
      exact ⟨mem_range.2 (by have := mem_range.1 hi.1; omega), hi.2⟩
    have h3 := card_le_card h2
    rw [← hc''] at h3
    omega
  have hgood : ∀ ℓ ∈ A, Good c (d + 1) ((range n).erase ℓ) := fun ℓ hℓ =>
    good_erase (by omega) (hAn ℓ hℓ) hprop
  have hY : topOf c ((range n).erase a) m = topOf c ((range n).erase b) m := by
    ext i
    simp only [mem_topOf, mem_erase]
    constructor
    · rintro ⟨⟨hia, hi⟩, hcm, h0⟩
      have hib : i ≠ b := fun h => hcm (h ▸ hAm b hbA)
      refine ⟨⟨hib, hi⟩, hcm, ?_⟩
      rw [ab_congr (E' := (range n).erase a)]
      · exact h0
      · rw [cls_erase_of_ne (fun h => hcm (by rw [← h, hAm b hbA])),
          cls_erase_of_ne (fun h => hcm (by rw [← h, hAm a haA]))]
    · rintro ⟨⟨hib, hi⟩, hcm, h0⟩
      have hia : i ≠ a := fun h => hcm (h ▸ hAm a haA)
      refine ⟨⟨hia, hi⟩, hcm, ?_⟩
      rw [ab_congr (E' := (range n).erase b)]
      · exact h0
      · rw [cls_erase_of_ne (fun h => hcm (by rw [← h, hAm a haA])),
          cls_erase_of_ne (fun h => hcm (by rw [← h, hAm b hbA]))]
  refine ⟨a, b, hab, hAn b hbA, (hAm a haA).trans (hAm b hbA).symm, fun j h1 h2 hj => ?_,
    fun s hs => ?_⟩
  · have hjn : j < n := by have := hAn b hbA; omega
    have hjA : j ∈ A := mem_cls.2 ⟨mem_range.2 hjn, hj.trans (hAm a haA)⟩
    have hja : j ≠ a := by omega
    have := min'_le (A.erase a) j (mem_erase.2 ⟨hja, hjA⟩)
    rw [← hb] at this
    omega
  · rcases Nat.lt_or_ge s (d + 1) with hs' | hs'
    · rw [gz_succ_of_le (by omega), gz_succ_of_le (by omega), hbeta a haA, hbeta b hbA, ← hY]
      have hGa := good_step (hgood a haA)
      have hGb := good_step (hgood b hbA)
      rw [hbeta a haA] at hGa
      rw [hbeta b hbA, ← hY] at hGb
      refine gz_tight (m := m) d _ _ hGa hGb (fun i hi => ?_) ?_ ?_ s (by omega)
      · have hia : i ≠ a := fun h => hi (h ▸ hAm a haA)
        have hib : i ≠ b := fun h => hi (h ▸ hAm b hbA)
        simp only [mem_sdiff, mem_erase, hia, hib, ne_eq, not_false_eq_true, true_and]
      · rw [cls_sdiff_topOf_self, cls_erase, card_erase_of_mem haA]
        omega
      · rw [hY, cls_sdiff_topOf_self, cls_erase, card_erase_of_mem hbA]
        omega
    · obtain rfl : s = d + 1 := by omega
      rw [gz_succ_top, gz_succ_top, hbeta a haA, hbeta b hbA]

/-- **Case: the last two elements of a class.** If some class missing from the last window has
at most `d + 1` elements, and some class `m` meets the last window twice, the last two elements of
`m` form a pair. -/
theorem pair_last (hr : 2 ≤ r) {d : ℕ}
    (hprop : ∀ m, #(cls c (range ((r - 1) * (d + 1 + 1) + 1)) m) ≤ d + 1 + 1) {m m' : Fin r}
    (hm' : cls c (Ico ((r - 1) * (d + 1)) ((r - 1) * (d + 1 + 1) + 1)) m' = ∅)
    (hm'U : #(cls c (range ((r - 1) * (d + 1) + 1)) m') ≤ d + 1)
    (hm : 2 ≤ #(cls c (Ico ((r - 1) * (d + 1)) ((r - 1) * (d + 1 + 1) + 1)) m)) :
    ∃ a b, PairAt r (d + 1) c a b := by
  set x := (r - 1) * (d + 1) with hx
  set n := (r - 1) * (d + 1 + 1) + 1 with hn
  have hxn : x + r = n := by
    rw [hx, hn, Nat.mul_succ (r - 1) (d + 1)]
    omega
  set A := cls c (range n) m with hAdef
  have hVA : cls c (Ico x n) m ⊆ A := fun i hi => by
    rw [mem_cls, mem_Ico] at hi
    exact mem_cls.2 ⟨mem_range.2 hi.1.2, hi.2⟩
  have hAm : ∀ i ∈ A, c i = m := fun i hi => (mem_cls.1 hi).2
  have hAn : ∀ i ∈ A, i < n := fun i hi => mem_range.1 (mem_cls.1 hi).1
  obtain ⟨p, hp, q, hq, hpq⟩ := one_lt_card.1 (show 1 < #(cls c (Ico x n) m) by omega)
  have hpx : x ≤ p := (mem_Ico.1 (mem_cls.1 hp).1).1
  have hqx : x ≤ q := (mem_Ico.1 (mem_cls.1 hq).1).1
  have hAne : A.Nonempty := ⟨p, hVA hp⟩
  set b := A.max' hAne with hb
  have hbA : b ∈ A := max'_mem _ _
  have hA'ne : (A.erase b).Nonempty := by
    by_cases hpb : p = b
    · exact ⟨q, mem_erase.2 ⟨fun h => hpq (hpb.trans h.symm), hVA hq⟩⟩
    · exact ⟨p, mem_erase.2 ⟨hpb, hVA hp⟩⟩
  set a := (A.erase b).max' hA'ne with ha
  have haA' : a ∈ A.erase b := max'_mem _ _
  have haA : a ∈ A := mem_of_mem_erase haA'
  have hab : a < b := lt_of_le_of_ne (le_max' _ _ haA) (ne_of_mem_erase haA')
  have hxa : x ≤ a := by
    by_cases hpb : p = b
    · have : q ≤ a := le_max' _ _ (mem_erase.2 ⟨fun h => hpq (hpb.trans h.symm), hVA hq⟩)
      omega
    · have : p ≤ a := le_max' _ _ (mem_erase.2 ⟨hpb, hVA hp⟩)
      omega
  have hmm' : m ≠ m' := by
    rintro rfl
    rw [hm'] at hp
    exact notMem_empty _ hp
  have hm'lt : ∀ j ∈ cls c (range n) m', j < x := fun j hj => by
    rw [mem_cls, mem_range] at hj
    by_contra h
    have : j ∈ cls c (Ico x n) m' := mem_cls.2 ⟨mem_Ico.2 ⟨by omega, hj.1⟩, hj.2⟩
    rw [hm'] at this
    exact notMem_empty _ this
  have hm'def : #(cls c (range n) m') ≤ d + 1 := by
    refine (card_le_card fun j hj => ?_).trans hm'U
    have := hm'lt j hj
    rw [mem_cls] at hj ⊢
    exact ⟨mem_range.2 (by omega), hj.2⟩
  set Ea := (range n).erase a with hEa
  set Eb := (range n).erase b with hEb
  have hGa : Good c (d + 1) Ea := good_erase (by omega) (hAn a haA) hprop
  have hGb : Good c (d + 1) Eb := good_erase (by omega) (hAn b hbA) hprop
  have hclsab : ∀ m'', m'' ≠ m → cls c Ea m'' = cls c Eb m'' := fun m'' h => by
    rw [hEa, hEb, cls_erase_of_ne (by rw [hAm a haA]; exact Ne.symm h),
      cls_erase_of_ne (by rw [hAm b hbA]; exact Ne.symm h)]
  have hclsa' : cls c Ea m' = cls c (range n) m' :=
    cls_erase_of_ne (by rw [hAm a haA]; exact hmm')
  have hkey' : key c Ea m' ≤ x := by
    rw [key, hclsa']
    exact Finset.sup_le fun j hj => hm'lt j hj
  set m0 := beta c Ea (d + 1) with hm0
  have hDa := defic_nonempty hGa
  have hm0key : key c Ea m0 ≤ x :=
    (key_beta_le hDa (by rw [hclsa']; exact hm'def)).trans hkey'
  have hm0m : m0 ≠ m := by
    intro h
    have hbEa : b ∈ cls c Ea m := mem_cls.2 ⟨mem_erase.2 ⟨hab.ne', mem_cls.1 hbA |>.1⟩, hAm b hbA⟩
    have := le_key hbEa
    rw [← h] at this
    omega
  have hbetab : beta c Eb (d + 1) = m0 := by
    refine beta_eq (by rw [← hclsab m0 hm0m]; exact beta_defic hDa) fun m'' hne hdef => ?_
    rw [← key_congr (hclsab m0 hm0m)]
    by_cases hmm : m'' = m
    · subst hmm
      have haEb : a ∈ cls c Eb m'' :=
        mem_cls.2 ⟨mem_erase.2 ⟨hab.ne, mem_cls.1 haA |>.1⟩, hAm a haA⟩
      have := le_key haEb
      omega
    · rw [← key_congr (hclsab m'' hmm)]
      exact key_beta_lt hGa (by rw [hclsab m'' hmm]; exact hdef) hne
  have htopA : ∀ i ∈ Ea, c i = m → (ab c Ea i = 0 ↔ i = b) := by
    intro i hi hci
    have hiA : i ∈ A := mem_cls.2 ⟨mem_of_mem_erase hi, hci⟩
    rw [ab_eq_zero_iff]
    constructor
    · intro h
      have hbEa : b ∈ Ea := mem_erase.2 ⟨hab.ne', mem_cls.1 hbA |>.1⟩
      have := h b hbEa (by rw [hci, hAm b hbA])
      exact le_antisymm (le_max' _ _ hiA) this
    · rintro rfl j hj hcj
      exact le_max' _ _ (mem_cls.2 ⟨mem_of_mem_erase hj, hcj.trans hci⟩)
  have htopB : ∀ i ∈ Eb, c i = m → (ab c Eb i = 0 ↔ i = a) := by
    intro i hi hci
    have hiA' : i ∈ A.erase b := mem_erase.2 ⟨ne_of_mem_erase hi,
      mem_cls.2 ⟨mem_of_mem_erase hi, hci⟩⟩
    rw [ab_eq_zero_iff]
    constructor
    · intro h
      have haEb : a ∈ Eb := mem_erase.2 ⟨hab.ne, mem_cls.1 haA |>.1⟩
      have := h a haEb (by rw [hci, hAm a haA])
      exact le_antisymm (le_max' _ _ hiA') this
    · rintro rfl j hj hcj
      exact le_max' _ _ (mem_erase.2 ⟨ne_of_mem_erase hj,
        mem_cls.2 ⟨mem_of_mem_erase hj, hcj.trans hci⟩⟩)
  have hset : Ea \ topOf c Ea m0 = Eb \ topOf c Eb m0 := by
    ext i
    simp only [mem_sdiff, mem_topOf]
    by_cases hci : c i = m
    · have hcm0 : c i ≠ m0 := by rw [hci]; exact Ne.symm hm0m
      constructor
      · rintro ⟨hi, h⟩
        have hib : i ≠ b := fun h' => h ⟨hi, hcm0, (htopA i hi hci).2 h'⟩
        have hia : i ≠ a := ne_of_mem_erase hi
        have hiEb : i ∈ Eb := mem_erase.2 ⟨hib, mem_of_mem_erase hi⟩
        exact ⟨hiEb, fun h' => hia ((htopB i hiEb hci).1 h'.2.2)⟩
      · rintro ⟨hi, h⟩
        have hia : i ≠ a := fun h' => h ⟨hi, hcm0, (htopB i hi hci).2 h'⟩
        have hib : i ≠ b := ne_of_mem_erase hi
        have hiEa : i ∈ Ea := mem_erase.2 ⟨hia, mem_of_mem_erase hi⟩
        exact ⟨hiEa, fun h' => hib ((htopA i hiEa hci).1 h'.2.2)⟩
    · have hia : i ≠ a := fun h => hci (h ▸ hAm a haA)
      have hib : i ≠ b := fun h => hci (h ▸ hAm b hbA)
      have hab' : ab c Ea i = ab c Eb i := ab_congr (hclsab _ hci)
      simp only [hEa, hEb, mem_erase, hia, hib, ne_eq, not_false_eq_true, true_and] at hab' ⊢
      rw [hab']
  refine ⟨a, b, hab, hAn b hbA, (hAm a haA).trans (hAm b hbA).symm, fun j h1 h2 hj => ?_,
    fun s hs => ?_⟩
  · have hjn : j < n := by have := hAn b hbA; omega
    have hjA : j ∈ A := mem_cls.2 ⟨mem_range.2 hjn, hj.trans (hAm a haA)⟩
    have hjb : j ≠ b := by omega
    have := le_max' (A.erase b) j (mem_erase.2 ⟨hjb, hjA⟩)
    rw [← ha] at this
    omega
  · rcases Nat.lt_or_ge s (d + 1) with hs' | hs'
    · rw [gz_succ_of_le (by omega), gz_succ_of_le (by omega), hbetab, ← hm0, hset]
    · obtain rfl : s = d + 1 := by omega
      rw [gz_succ_top, gz_succ_top, hbetab]

/-- **Case: the last window is colorful.** If every class meets the last window once and has at
most `d + 1` elements in `U`, the greedy pattern without a position `ℓ ∈ U` misses the color of
`x` on top and continues with the greedy pattern of `U ∖ {ℓ}`. -/
theorem gz_reduce {d : ℕ}
    (hV : ∀ m, #(cls c (Ico ((r - 1) * (d + 1)) ((r - 1) * (d + 1 + 1) + 1)) m) = 1)
    (hU : ∀ m, #(cls c (range ((r - 1) * (d + 1) + 1)) m) ≤ d + 1) {ℓ : ℕ}
    (hℓ : ℓ ≤ (r - 1) * (d + 1)) : ∀ s ≤ d + 1,
      gz c (d + 1) ((range ((r - 1) * (d + 1 + 1) + 1)).erase ℓ) s =
        if s = d + 1 then c ((r - 1) * (d + 1)) else
          gz c d ((range ((r - 1) * (d + 1) + 1)).erase ℓ) s := by
  set x := (r - 1) * (d + 1) with hx
  set n := (r - 1) * (d + 1 + 1) + 1 with hn
  have hxn : x < n := by
    rw [hx, hn, Nat.mul_succ (r - 1) (d + 1)]
    omega
  set E := (range n).erase ℓ with hE
  set m1 := c x with hm1
  have hVuniq : ∀ i ∈ Ico x n, ∀ j ∈ Ico x n, c i = c j → i = j := fun i hi j hj h =>
    card_le_one.1 (hV (c i)).le i (mem_cls.2 ⟨hi, rfl⟩) j (mem_cls.2 ⟨hj, h.symm⟩)
  have hVex : ∀ m, ∃ v ∈ Ico x n, c v = m := fun m => by
    obtain ⟨v, hv⟩ := card_pos.1 (by rw [hV m]; omega : 0 < #(cls c (Ico x n) m))
    exact ⟨v, (mem_cls.1 hv).1, (mem_cls.1 hv).2⟩
  have hm1x : ∀ i ∈ cls c E m1, i ≤ x := fun i hi => by
    rw [mem_cls, mem_erase, mem_range] at hi
    by_contra h
    exact h (le_of_eq (hVuniq i (mem_Ico.2 ⟨by omega, hi.1.2⟩) x (mem_Ico.2 ⟨le_rfl, hxn⟩)
      hi.2))
  have hbeta : beta c E (d + 1) = m1 := by
    refine beta_eq ((card_le_card fun i hi => ?_).trans (hU m1)) fun m'' hne _ => ?_
    · have := hm1x i hi
      rw [mem_cls, mem_erase, mem_range] at hi
      rw [mem_cls, mem_range]
      exact ⟨by omega, hi.2⟩
    · obtain ⟨v, hv, hcv⟩ := hVex m''
      have hvx : v ≠ x := fun h => hne (by rw [← hcv, h])
      have hv' := mem_Ico.1 hv
      have hvE : v ∈ cls c E m'' := mem_cls.2 ⟨mem_erase.2 ⟨by omega, mem_range.2 hv'.2⟩, hcv⟩
      have h1 := le_key hvE
      have h2 : key c E m1 ≤ x + 1 := Finset.sup_le fun i hi => by
        have := hm1x i hi
        omega
      omega
  have htop : ∀ i, i ∈ topOf c E m1 ↔ i ∈ E ∧ x < i := by
    intro i
    rw [mem_topOf, ab_eq_zero_iff]
    constructor
    · rintro ⟨hi, hci, h0⟩
      refine ⟨hi, ?_⟩
      obtain ⟨v, hv, hcv⟩ := hVex (c i)
      have hvx : v ≠ x := fun h => hci (by rw [← hcv, h])
      have hv' := mem_Ico.1 hv
      have := h0 v (mem_erase.2 ⟨by omega, mem_range.2 hv'.2⟩) hcv
      omega
    · rintro ⟨hi, hxi⟩
      have hin := mem_range.1 (mem_of_mem_erase hi)
      refine ⟨hi, fun h => ?_, fun j hj hcj => ?_⟩
      · have := hVuniq i (mem_Ico.2 ⟨by omega, hin⟩) x (mem_Ico.2 ⟨le_rfl, hxn⟩) h
        omega
      · by_contra hji
        have hjn := mem_range.1 (mem_of_mem_erase hj)
        have := hVuniq j (mem_Ico.2 ⟨by omega, hjn⟩) i (mem_Ico.2 ⟨by omega, hin⟩) hcj
        omega
  have hset : E \ topOf c E m1 = (range (x + 1)).erase ℓ := by
    ext i
    rw [mem_sdiff, htop, hE]
    simp only [mem_erase, mem_range]
    omega
  intro s hs
  rcases Nat.lt_or_ge s (d + 1) with hs' | hs'
  · rw [gz_succ_of_le (by omega), hbeta, hset, ite_eq_right (by omega)]
  · obtain rfl : s = d + 1 := by omega
    rw [gz_succ_top, hbeta, ite_eq_left rfl]

/-- **The pair rule.** A coloring of `0, …, (r - 1)(d + 1)` with classes of at most `d + 1`
elements that is not colorful has two consecutive elements `a < b` of one class whose greedy
patterns agree (Pór, arXiv:1805.07197, §8). -/
theorem exists_pair (hr : 2 ≤ r) : ∀ (d : ℕ) (c : ℕ → Fin r),
    (∀ m, #(cls c (range ((r - 1) * (d + 1) + 1)) m) ≤ d + 1) → ¬ ColorfulN r d c →
      ∃ a b, PairAt r d c a b := by
  intro d
  induction d with
  | zero =>
    intro c hprop hnc
    exfalso
    refine hnc fun k hk j hj j' hj' hcc => ?_
    obtain rfl : k = 0 := by omega
    simp only [mul_zero, zero_add] at hcc
    by_contra hne
    have := hprop (c j)
    have hsub : ({j, j'} : Finset ℕ) ⊆ cls c (range ((r - 1) * (0 + 1) + 1)) (c j) := by
      intro i hi
      rw [mem_insert, mem_singleton] at hi
      rw [mem_cls, mem_range]
      rcases hi with rfl | rfl
      · exact ⟨by omega, rfl⟩
      · exact ⟨by omega, hcc.symm⟩
    have := card_le_card hsub
    rw [card_pair hne] at this
    omega
  | succ d ih =>
    intro c hprop hnc
    set x := (r - 1) * (d + 1) with hx
    set n := (r - 1) * (d + 1 + 1) + 1 with hn
    have hxn : x + r = n := by
      rw [hx, hn, Nat.mul_succ (r - 1) (d + 1)]
      omega
    have hsumV : ∑ m, #(cls c (Ico x n) m) = r := by
      rw [← hxn]
      exact sum_card_cls_Ico
    by_cases hA : (∀ m'', cls c (Ico x n) m'' = ∅ → d + 2 ≤ #(cls c (range (x + 1)) m'')) ∧
        ∃ m, d + 2 ≤ #(cls c (range (x + 1)) m)
    · obtain ⟨hA1, m, hm⟩ := hA
      exact pair_first hr hprop hm hA1
    by_cases hB : (∃ m', cls c (Ico x n) m' = ∅ ∧ #(cls c (range (x + 1)) m') ≤ d + 1) ∧
        ∃ m, 2 ≤ #(cls c (Ico x n) m)
    · obtain ⟨⟨m', hm', hm'U⟩, m, hm⟩ := hB
      exact pair_last hr hprop hm' hm'U hm
    -- the last window is colorful and every class has at most `d + 1` elements in `U`
    have hfin : ∀ f : Fin r → ℕ, ∑ m, f m = r → (∀ m, f m ≤ 1) ∨ (∀ m, 1 ≤ f m) →
        ∀ m, f m = 1 := by
      intro f hf h m
      have h1 := add_sum_erase univ f (mem_univ m)
      rcases h with h | h
      · have : ∑ m' ∈ univ.erase m, f m' ≤ #(univ.erase m) * 1 :=
          sum_le_card_nsmul _ _ _ fun m' _ => h m'
        rw [card_erase_of_mem (mem_univ m), card_univ, Fintype.card_fin] at this
        have := h m
        omega
      · have : #(univ.erase m) * 1 ≤ ∑ m' ∈ univ.erase m, f m' :=
          card_nsmul_le_sum _ _ _ fun m' _ => h m'
        rw [card_erase_of_mem (mem_univ m), card_univ, Fintype.card_fin] at this
        have := h m
        omega
    have hV : ∀ m, #(cls c (Ico x n) m) = 1 := by
      refine hfin _ hsumV ?_
      by_cases h1 : ∀ m'', cls c (Ico x n) m'' = ∅ → d + 2 ≤ #(cls c (range (x + 1)) m'')
      · right
        intro m
        rw [Nat.one_le_iff_ne_zero, Ne, card_eq_zero]
        intro he
        exact hA ⟨h1, m, h1 m he⟩
      · left
        push Not at h1
        obtain ⟨m', hm', hm'U⟩ := h1
        intro m
        by_contra h
        exact hB ⟨⟨m', hm', by omega⟩, m, by omega⟩
    have hU : ∀ m, #(cls c (range (x + 1)) m) ≤ d + 1 := by
      intro m
      by_contra h
      have hne : ∀ m'', cls c (Ico x n) m'' ≠ ∅ := fun m'' he => by
        have := hV m''
        rw [he, card_empty] at this
        omega
      exact hA ⟨fun m'' he => absurd he (hne m''), m, by omega⟩
    have hnc' : ¬ ColorfulN r d c := by
      intro hcol
      refine hnc fun k hk j hj j' hj' hcc => ?_
      rcases Nat.lt_or_ge k (d + 1) with hk' | hk'
      · exact hcol k (by omega) j hj j' hj' hcc
      · obtain rfl : k = d + 1 := by omega
        have hmem : ∀ i < r, x + i ∈ Ico x n := fun i hi => mem_Ico.2 ⟨by omega, by omega⟩
        have := card_le_one.1 (hV (c (x + j))).le (x + j) (mem_cls.2 ⟨hmem j hj, rfl⟩)
          (x + j') (mem_cls.2 ⟨hmem j' hj', hcc.symm⟩)
        omega
    obtain ⟨a, b, hab, hbn, hcab, hbet, hz⟩ := ih c hU hnc'
    refine ⟨a, b, hab, by omega, hcab, hbet, fun s hs => ?_⟩
    rw [gz_reduce hV hU (by omega) s hs, gz_reduce hV hU (by omega) s hs]
    split_ifs
    · rfl
    · exact hz s (by omega)

end LevelGreedy

end TopComb
