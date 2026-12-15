module

public import TopComb.Por.StablePattern

@[expose] public section

/-!
# Two consecutive elements of a class with the same stable pattern

Let `c` color the positions `0, …, (r - 1)(d + 1)` with classes of at most `d + 1` elements, and
let `w` rank the transitions between the levels `0, …, d`. If the coloring is not colorful, there
are two consecutive elements `ℓ₁ < ℓ₂` of one class such that the stable patterns
(`StablePattern`) of the positions without `ℓ₁` and without `ℓ₂` agree (`exists_stablePair`,
`exists_stablePair_range`). This is the combinatorial part of Pór's Theorem 9.2
(arXiv:1805.07197), for an arbitrary order of the transitions; `exists_pair` (`LevelPair`) is the
case where the top transition dominates.

The proof is by induction on the number of levels. Cut at a `w`-maximal transition `τ₀`, with
`U = {a, …, x}` and `V = {x, …, b}` the positions of the windows below and above it, and compare
the excesses of the classes over the numbers of levels (`exc`).
* No excess on either side: every stable pattern places `U` (without the removed position) below
  the cut and `V` above it (`topSet_eq_of_lt`), and the induction applies to the side that is not
  colorful.
* More excess below (`pair_low`): a class `m` with too many elements in `U` fills every level
  below the cut in every stable pattern without its smallest element (`card_cls_eq_of_exc`), so the
  color `m` is present on the lowest level and the two smallest elements of `m` can be exchanged
  (`stable_transfer_up`).
* More excess above (`pair_high`): the mirror image, with the two largest elements of a class.
In the case of equal positive excess, the class of `x` decides which side is used.
-/

noncomputable section

open Finset

namespace TopComb

namespace LevelGreedy

variable {r : ℕ} {c : ℕ → Fin r}

/-! ### Exchanging two consecutive elements of a class -/

theorem abv_erase_pair {A : Finset ℕ} {p q : ℕ} (hp : p ∈ A) (hq : q ∈ A) (hpq : p < q)
    (hbet : ∀ j ∈ A, p < j → q ≤ j) :
    abv (A.erase q) p = abv (A.erase p) q ∧
      ∀ i ∈ A, i ≠ p → i ≠ q → abv (A.erase p) i = abv (A.erase q) i := by
  have h3 : abv A p = abv A q + 1 := by
    unfold abv
    have : {j ∈ A | p < j} = insert q {j ∈ A | q < j} := by
      ext j
      simp only [mem_filter, mem_insert]
      constructor
      · rintro ⟨hj, h⟩
        rcases (hbet j hj h).lt_or_eq with h' | rfl
        · exact Or.inr ⟨hj, h'⟩
        · exact Or.inl rfl
      · rintro (rfl | ⟨hj, h⟩)
        · exact ⟨hq, hpq⟩
        · exact ⟨hj, hpq.trans h⟩
    rw [this, card_insert_of_notMem (by simp)]
  refine ⟨?_, fun i hi hip hiq => ?_⟩
  · have h1 := abv_erase' hq p
    have h2 := abv_erase' hp q
    rw [ite_eq_left hpq] at h1
    rw [ite_eq_right (by omega)] at h2
    omega
  · have h1 := abv_erase' hp i
    have h2 := abv_erase' hq i
    by_cases h : i < p
    · rw [ite_eq_left h] at h1
      rw [ite_eq_left (h.trans hpq)] at h2
      omega
    · have : ¬ i < q := fun h' => by have := hbet i hi (by omega); omega
      rw [ite_eq_right h] at h1
      rw [ite_eq_right this] at h2
      omega

theorem abv_of_min {B : Finset ℕ} {i : ℕ} (hi : i ∈ B) (h : ∀ j ∈ B, i ≤ j) :
    abv B i + 1 = #B := by
  unfold abv
  have : {j ∈ B | i < j} = B.erase i := by
    ext j
    simp only [mem_filter, mem_erase]
    constructor
    · rintro ⟨hj, h'⟩
      exact ⟨h'.ne', hj⟩
    · rintro ⟨h', hj⟩
      exact ⟨hj, lt_of_le_of_ne (h j hj) (Ne.symm h')⟩
  rw [this, card_erase_add_one hi]

theorem abv_of_max {B : Finset ℕ} {i : ℕ} (h : ∀ j ∈ B, j ≤ i) : abv B i = 0 := by
  unfold abv
  rw [card_eq_zero, filter_eq_empty_iff]
  exact fun j hj => not_lt.2 (h j hj)

theorem cnt_pos {z : ℕ → Fin r} {hi u v : ℕ} {m : Fin r} (h1 : u ≤ v) (h2 : v ≤ hi)
    (h : z v ≠ m) : 0 < cnt z hi m u :=
  card_pos.2 ⟨v, mem_filter.2 ⟨mem_Icc.2 ⟨h1, h2⟩, h⟩⟩

/-- **Exchanging the two smallest elements of a class.** Let `ℓ₁ < ℓ₂` be the two smallest
elements of a class `m` of `S`. If the color `m` is present on the lowest level, a stable pattern
for `S ∖ ℓ₁` is stable for `S ∖ ℓ₂`. -/
theorem stable_transfer_up {w : ℕ → ℕ} {lo hi : ℕ} {S : Finset ℕ} {ℓ₁ ℓ₂ : ℕ}
    {z : ℕ → Fin r} (h1 : ℓ₁ ∈ S) (h2 : ℓ₂ ∈ S) (h12 : ℓ₁ < ℓ₂) (hc : c ℓ₁ = c ℓ₂)
    (hmin : ∀ j ∈ S, c j = c ℓ₁ → j ≠ ℓ₁ → ℓ₂ ≤ j)
    (hV : VZ c lo hi (S.erase ℓ₁) z) (hS : Stable c w lo hi (S.erase ℓ₁) z)
    (hlo : z lo ≠ c ℓ₁) : Stable c w lo hi (S.erase ℓ₂) z := by
  set m := c ℓ₁ with hm
  set A := cls c S m with hA
  have hp : ℓ₁ ∈ A := mem_cls.2 ⟨h1, rfl⟩
  have hq : ℓ₂ ∈ A := mem_cls.2 ⟨h2, hc.symm⟩
  have hbet : ∀ j ∈ A, ℓ₁ < j → ℓ₂ ≤ j := fun j hj h =>
    hmin j (mem_cls.1 hj).1 (mem_cls.1 hj).2 (ne_of_gt h)
  have hmin' : ∀ j ∈ A, ℓ₁ ≤ j := fun j hj => by
    by_cases h : j = ℓ₁
    · omega
    · have := hmin j (mem_cls.1 hj).1 (mem_cls.1 hj).2 h
      omega
  obtain ⟨hpair, hoth⟩ := abv_erase_pair hp hq h12 hbet
  have hc1 : ∀ γ, γ ≠ m → cls c (S.erase ℓ₁) γ = cls c S γ := fun γ h =>
    cls_erase_of_ne (Ne.symm h)
  have hc2 : ∀ γ, γ ≠ m → cls c (S.erase ℓ₂) γ = cls c S γ := fun γ h =>
    cls_erase_of_ne (by rw [← hc]; exact Ne.symm h)
  have hm1 : cls c (S.erase ℓ₁) m = A.erase ℓ₁ := cls_erase
  have hm2 : cls c (S.erase ℓ₂) m = A.erase ℓ₂ := cls_erase
  have htr : ∀ k i, i ∈ A → i ≠ ℓ₁ → i ≠ ℓ₂ →
      (i ∈ upper k (A.erase ℓ₂) ↔ i ∈ upper k (A.erase ℓ₁)) := fun k i hi h1' h2' => by
    rw [mem_upper, mem_upper, mem_erase, mem_erase, hoth i hi h1' h2']
    tauto
  intro s τ t hs hsτ hτt hth hmax hne a ha b hb hb'
  by_cases hsm : z s = m
  · have htm : z t ≠ m := fun h => hne (hsm.trans h.symm)
    rw [hc2 _ htm] at hb hb'
    rw [hsm, hm2] at ha
    have ha' : a ∈ upper (cnt z hi m (τ + 1)) (A.erase ℓ₁) := by
      by_cases haℓ : a = ℓ₁
      · exfalso
        subst haℓ
        have h3 := (mem_upper.1 ha).2
        have h4 := abv_of_min (mem_erase.2 ⟨h12.ne, hp⟩) fun j hj => hmin' j (mem_of_mem_erase hj)
        have h5 := card_erase_add_one hq
        have h6 := card_erase_add_one hp
        have h7 := hV m
        rw [hm1, cnt_split z m (lo := lo) (τ := τ) (by omega) (by omega)] at h7
        have h8 := cnt_pos (hi := τ) le_rfl (by omega) hlo
        omega
      · have ha2 := upper_subset _ _ ha
        exact (htr _ a (mem_of_mem_erase ha2) haℓ (ne_of_mem_erase ha2)).1 ha
    exact hS s τ t hs hsτ hτt hth hmax hne a (by rw [hsm, hm1]; exact ha') b
      (by rw [hc1 _ htm]; exact hb) (by rw [hc1 _ htm]; exact hb')
  rw [hc2 _ hsm] at ha
  by_cases htm : z t = m
  · rw [htm, hm2] at hb hb'
    by_cases hbℓ : b = ℓ₁
    · rw [hbℓ] at hb'
      have h3 : ℓ₂ ∉ upper (cnt z hi m (τ + 1)) (A.erase ℓ₁) := by
        rw [mem_upper, mem_erase, ← hpair]
        rw [mem_upper, mem_erase] at hb'
        tauto
      have := hS s τ t hs hsτ hτt hth hmax hne a (by rw [hc1 _ hsm]; exact ha) ℓ₂
        (by rw [htm, hm1]; exact mem_erase.2 ⟨h12.ne', hq⟩) (by rw [htm, hm1]; exact h3)
      omega
    · have hb2 : b ∈ A := mem_of_mem_erase hb
      have hb3 : b ≠ ℓ₂ := ne_of_mem_erase hb
      exact hS s τ t hs hsτ hτt hth hmax hne a (by rw [hc1 _ hsm]; exact ha) b
        (by rw [htm, hm1]; exact mem_erase.2 ⟨hbℓ, hb2⟩)
        (by rw [htm, hm1]; exact fun h => hb' ((htr _ b hb2 hbℓ hb3).2 h))
  · rw [hc2 _ htm] at hb hb'
    exact hS s τ t hs hsτ hτt hth hmax hne a (by rw [hc1 _ hsm]; exact ha) b
      (by rw [hc1 _ htm]; exact hb) (by rw [hc1 _ htm]; exact hb')

/-- **Exchanging the two largest elements of a class.** Let `ℓ₁ < ℓ₂` be the two largest
elements of a class `m` of `S`. If the color `m` is present on the highest level, a stable pattern
for `S ∖ ℓ₂` is stable for `S ∖ ℓ₁`. -/
theorem stable_transfer_down {w : ℕ → ℕ} {lo hi : ℕ} {S : Finset ℕ} {ℓ₁ ℓ₂ : ℕ}
    {z : ℕ → Fin r} (h1 : ℓ₁ ∈ S) (h2 : ℓ₂ ∈ S) (h12 : ℓ₁ < ℓ₂) (hc : c ℓ₁ = c ℓ₂)
    (hmax : ∀ j ∈ S, c j = c ℓ₁ → j ≠ ℓ₂ → j ≤ ℓ₁)
    (hS : Stable c w lo hi (S.erase ℓ₂) z) (hhi : z hi ≠ c ℓ₁) :
    Stable c w lo hi (S.erase ℓ₁) z := by
  set m := c ℓ₁ with hm
  set A := cls c S m with hA
  have hp : ℓ₁ ∈ A := mem_cls.2 ⟨h1, rfl⟩
  have hq : ℓ₂ ∈ A := mem_cls.2 ⟨h2, hc.symm⟩
  have hmax' : ∀ j ∈ A, j ≠ ℓ₂ → j ≤ ℓ₁ := fun j hj h =>
    hmax j (mem_cls.1 hj).1 (mem_cls.1 hj).2 h
  have hbet : ∀ j ∈ A, ℓ₁ < j → ℓ₂ ≤ j := fun j hj h => by
    by_cases h' : j = ℓ₂
    · omega
    · have := hmax' j hj h'
      omega
  obtain ⟨hpair, hoth⟩ := abv_erase_pair hp hq h12 hbet
  have hc1 : ∀ γ, γ ≠ m → cls c (S.erase ℓ₁) γ = cls c S γ := fun γ h =>
    cls_erase_of_ne (Ne.symm h)
  have hc2 : ∀ γ, γ ≠ m → cls c (S.erase ℓ₂) γ = cls c S γ := fun γ h =>
    cls_erase_of_ne (by rw [← hc]; exact Ne.symm h)
  have hm1 : cls c (S.erase ℓ₁) m = A.erase ℓ₁ := cls_erase
  have hm2 : cls c (S.erase ℓ₂) m = A.erase ℓ₂ := cls_erase
  have htr : ∀ k i, i ∈ A → i ≠ ℓ₁ → i ≠ ℓ₂ →
      (i ∈ upper k (A.erase ℓ₂) ↔ i ∈ upper k (A.erase ℓ₁)) := fun k i hi h1' h2' => by
    rw [mem_upper, mem_upper, mem_erase, mem_erase, hoth i hi h1' h2']
    tauto
  intro s τ t hs hsτ hτt hth hmx hne a ha b hb hb'
  by_cases hsm : z s = m
  · have htm : z t ≠ m := fun h => hne (hsm.trans h.symm)
    rw [hc1 _ htm] at hb hb'
    rw [hsm, hm1] at ha
    by_cases haℓ : a = ℓ₂
    · rw [haℓ] at ha
      have h3 : ℓ₁ ∈ upper (cnt z hi m (τ + 1)) (A.erase ℓ₂) := by
        rw [mem_upper, mem_erase, hpair]
        rw [mem_upper, mem_erase] at ha
        exact ⟨⟨h12.ne, hp⟩, ha.2⟩
      have := hS s τ t hs hsτ hτt hth hmx hne ℓ₁ (by rw [hsm, hm2]; exact h3) b
        (by rw [hc2 _ htm]; exact hb) (by rw [hc2 _ htm]; exact hb')
      omega
    · have ha2 := upper_subset _ _ ha
      exact hS s τ t hs hsτ hτt hth hmx hne a
        (by rw [hsm, hm2]; exact (htr _ a (mem_of_mem_erase ha2) (ne_of_mem_erase ha2) haℓ).2 ha)
        b (by rw [hc2 _ htm]; exact hb) (by rw [hc2 _ htm]; exact hb')
  rw [hc1 _ hsm] at ha
  by_cases htm : z t = m
  · rw [htm, hm1] at hb hb'
    by_cases hbℓ : b = ℓ₂
    · exfalso
      rw [hbℓ, mem_upper, abv_of_max fun j hj => ?_] at hb'
      · exact hb' ⟨mem_erase.2 ⟨h12.ne', hq⟩, cnt_pos (v := hi) (by omega) le_rfl hhi⟩
      · by_cases h : j = ℓ₂
        · omega
        · exact (hmax' j (mem_of_mem_erase hj) h).trans h12.le
    · have hb2 : b ∈ A := mem_of_mem_erase hb
      have hb3 : b ≠ ℓ₁ := ne_of_mem_erase hb
      exact hS s τ t hs hsτ hτt hth hmx hne a (by rw [hc2 _ hsm]; exact ha) b
        (by rw [htm, hm2]; exact mem_erase.2 ⟨hbℓ, hb2⟩)
        (by rw [htm, hm2]; exact fun h => hb' ((htr _ b hb2 hb3 hbℓ).1 h))
  · rw [hc1 _ htm] at hb hb'
    exact hS s τ t hs hsτ hτt hth hmx hne a (by rw [hc2 _ hsm]; exact ha) b
      (by rw [hc2 _ htm]; exact hb) (by rw [hc2 _ htm]; exact hb')

/-! ### Excess and a class that fills the levels below the cut -/

variable (c) in
/-- The total excess of the classes of `A` over `n`. -/
def exc (A : Finset ℕ) (n : ℕ) : ℕ := ∑ γ, (#(cls c A γ) - n)

/-- **A class that fills the levels below the cut.** Let `E` be split into `X` (placed at or below
a cut, `nb` levels) and `Y` (placed above it, `nt` levels), with stable numbers of elements above
the cut, and let `x ∈ E` cut `E` by position into `X₀ = {f i ≤ f x}` and `Y₀ = {f i > f x}`, with
`#X₀ = #X`. If the class `m` has at least `nb` elements in `X₀` and the excess of `X₀` is at
least that of `Y₀` (or one less, with a condition on the class of `x`), then `X` contains `nb`
elements of `m`: the color `m` is present on every level below the cut. The order of positions is
given by `f`, so that the statement applies to both orientations. -/
theorem card_cls_eq_of_exc {f : ℕ → ℤ} {E X Y : Finset ℕ} {x : ℕ} {m : Fin r} {nb nt : ℕ}
    (hX : X ⊆ E) (hY : Y ⊆ E) (hXY : ∀ i ∈ E, i ∈ X ∨ i ∈ Y) (hd : Disjoint X Y) (hx : x ∈ E)
    (hcls : ∀ i ∈ X, ∀ j ∈ Y, c i = c j → f i < f j)
    (hXb : ∀ γ, #(cls c X γ) ≤ nb) (hYt : ∀ γ, #(cls c Y γ) ≤ nt)
    (hcard : #X = #{i ∈ E | f i ≤ f x})
    (hst : ∀ α β, #(cls c X α) < nb → #(cls c Y β) < nt →
      ∀ a ∈ cls c Y α, ∀ b ∈ cls c X β, f b < f a)
    (hm : nb ≤ #(cls c {i ∈ E | f i ≤ f x} m))
    (hF : exc c {i ∈ E | f x < f i} nt ≤ exc c {i ∈ E | f i ≤ f x} nb ∨
      (exc c {i ∈ E | f x < f i} nt = exc c {i ∈ E | f i ≤ f x} nb + 1 ∧ c x ≠ m ∧
        #(cls c {i ∈ E | f i ≤ f x} (c x)) ≤ nb ∧ #(cls c {i ∈ E | f x < f i} (c x)) < nt)) :
    #(cls c X m) = nb := by
  set X₀ := {i ∈ E | f i ≤ f x} with hX₀
  set Y₀ := {i ∈ E | f x < f i} with hY₀
  set P := {i ∈ X | f x < f i} with hP
  set Q := {i ∈ Y | f i ≤ f x} with hQ
  refine le_antisymm (hXb m) (not_lt.1 fun hlt => ?_)
  obtain ⟨u, hu, hux⟩ : ∃ u ∈ cls c Y m, f u ≤ f x := by
    by_contra h
    push Not at h
    have : cls c X₀ m ⊆ cls c X m := fun i hi => by
      rw [mem_cls, mem_filter] at hi
      rcases hXY i hi.1.1 with h' | h'
      · exact mem_cls.2 ⟨h', hi.2⟩
      · exact absurd hi.1.2 (not_le.2 (h i (mem_cls.2 ⟨h', hi.2⟩)))
    have := card_le_card this
    omega
  have huY := (mem_cls.1 hu).1
  have hPQ : #P = #Q := by
    have h1 := card_filter_add_card_filter_not (s := X) (fun i => f i ≤ f x)
    have h2 : #X₀ = #{i ∈ X | f i ≤ f x} + #Q := by
      rw [← card_union_of_disjoint (disjoint_filter_filter hd)]
      congr 1
      ext i
      simp only [hX₀, mem_filter, mem_union]
      constructor
      · rintro ⟨hi, h⟩
        rcases hXY i hi with h' | h'
        · exact Or.inl ⟨h', h⟩
        · exact Or.inr ⟨h', h⟩
      · rintro (⟨h', h⟩ | ⟨h', h⟩)
        · exact ⟨hX h', h⟩
        · exact ⟨hY h', h⟩
    have h3 : {i ∈ X | ¬ f i ≤ f x} = P := filter_congr fun i _ => not_le
    rw [h3] at h1
    omega
  have hPb : ∀ β, #(cls c P β) ≤ #(cls c Y₀ β) - nt := by
    intro β
    rcases (cls c P β).eq_empty_or_nonempty with h | ⟨y, hy⟩
    · rw [h, card_empty]
      exact Nat.zero_le _
    obtain ⟨hyP, hyβ⟩ := mem_cls.1 hy
    obtain ⟨hyX, hyx⟩ := mem_filter.1 hyP
    have hβt : #(cls c Y β) = nt := by
      refine le_antisymm (hYt β) (not_lt.1 fun h => ?_)
      have := hst m β hlt h u hu y (mem_cls.2 ⟨hyX, hyβ⟩)
      omega
    have hsub : cls c Y β ∪ cls c P β ⊆ cls c Y₀ β := by
      intro j hj
      rcases mem_union.1 hj with hj | hj
      · obtain ⟨hjY, hjβ⟩ := mem_cls.1 hj
        have := hcls y hyX j hjY (hyβ.trans hjβ.symm)
        exact mem_cls.2 ⟨mem_filter.2 ⟨hY hjY, by omega⟩, hjβ⟩
      · obtain ⟨hjP, hjβ⟩ := mem_cls.1 hj
        obtain ⟨hjX, hjx⟩ := mem_filter.1 hjP
        exact mem_cls.2 ⟨mem_filter.2 ⟨hX hjX, hjx⟩, hjβ⟩
    have hdisj : Disjoint (cls c Y β) (cls c P β) :=
      disjoint_left.2 fun j hj hj' =>
        disjoint_left.1 hd (mem_filter.1 (mem_cls.1 hj').1).1 (mem_cls.1 hj).1
    have := card_le_card hsub
    rw [card_union_of_disjoint hdisj, hβt] at this
    omega
  have hPsum : #P ≤ exc c Y₀ nt := by
    rw [← sum_card_cls P]
    exact sum_le_sum fun β _ => hPb β
  have hQb : ∀ γ, #(cls c X₀ γ) - nb + (if γ = m then 1 else 0) ≤ #(cls c Q γ) := by
    intro γ
    have hsub : cls c X₀ γ ⊆ cls c X γ ∪ cls c Q γ := fun i hi => by
      obtain ⟨hi1, hi2⟩ := mem_cls.1 hi
      obtain ⟨hiE, hix⟩ := mem_filter.1 hi1
      rcases hXY i hiE with h' | h'
      · exact mem_union.2 (Or.inl (mem_cls.2 ⟨h', hi2⟩))
      · exact mem_union.2 (Or.inr (mem_cls.2 ⟨mem_filter.2 ⟨h', hix⟩, hi2⟩))
    have h1 := (card_le_card hsub).trans (card_union_le _ _)
    have h2 := hXb γ
    split_ifs with h
    · subst h
      omega
    · omega
  have htot : ∑ γ, (#(cls c X₀ γ) - nb + (if γ = m then 1 else 0)) = exc c X₀ nb + 1 := by
    simp only [sum_add_distrib, sum_ite_eq', mem_univ, ↓reduceIte]
    rfl
  have hQsum : exc c X₀ nb + 1 ≤ #Q := by
    rw [← htot, ← sum_card_cls Q]
    exact sum_le_sum fun γ _ => hQb γ
  rcases hF with hF | ⟨hF, hxm, hxX₀, hxY₀⟩
  · omega
  set mx := c x with hmx
  have hsplit1 := add_sum_erase univ
    (fun γ => #(cls c X₀ γ) - nb + (if γ = m then 1 else 0)) (mem_univ mx)
  have hsplit2 := add_sum_erase univ (fun γ => #(cls c Q γ)) (mem_univ mx)
  have hle := sum_le_sum fun γ (_ : γ ∈ univ.erase mx) => hQb γ
  rw [sum_card_cls] at hsplit2
  rw [htot] at hsplit1
  simp only [hxm, ↓reduceIte] at hsplit1
  have hQx : #(cls c Q mx) = 0 := by omega
  rw [card_eq_zero] at hQx
  have hxX : x ∈ X := by
    rcases hXY x hx with h | h
    · exact h
    · have : x ∈ cls c Q mx := mem_cls.2 ⟨mem_filter.2 ⟨h, le_rfl⟩, rfl⟩
      rw [hQx] at this
      simp at this
  have hYx : #(cls c Y mx) < nt := by
    have : cls c Y mx ⊆ cls c Y₀ mx := fun j hj => by
      obtain ⟨hjY, hjc⟩ := mem_cls.1 hj
      refine mem_cls.2 ⟨mem_filter.2 ⟨hY hjY, not_le.1 fun h => ?_⟩, hjc⟩
      have : j ∈ cls c Q mx := mem_cls.2 ⟨mem_filter.2 ⟨hjY, h⟩, hjc⟩
      rw [hQx] at this
      simp at this
    exact (card_le_card this).trans_lt hxY₀
  have := hst m mx hlt hYx u hu x (mem_cls.2 ⟨hxX, rfl⟩)
  omega

/-! ### The cut at a `w`-maximal transition -/

theorem botSet_lt_topSet {hi τ : ℕ} {E : Finset ℕ} {z : ℕ → Fin r} {i j : ℕ}
    (hi' : i ∈ botSet c hi τ E z) (hj : j ∈ topSet c hi τ E z) (hc : c i = c j) : i < j := by
  obtain ⟨hiE, hi2⟩ := mem_filter.1 hi'
  obtain ⟨-, hj2⟩ := mem_filter.1 hj
  rw [hc] at hi2
  exact lt_of_mem_upper (mem_cls.2 ⟨hiE, hc⟩) hi2 hj2

theorem mem_botSet_or_topSet {hi τ : ℕ} {E : Finset ℕ} {z : ℕ → Fin r} {i : ℕ} (h : i ∈ E) :
    i ∈ botSet c hi τ E z ∨ i ∈ topSet c hi τ E z := by
  by_cases h' : i ∈ upper (cnt z hi (c i) (τ + 1)) (cls c E (c i))
  · exact Or.inr (mem_filter.2 ⟨h, h'⟩)
  · exact Or.inl (mem_filter.2 ⟨h, h'⟩)

theorem disjoint_botSet_topSet {hi τ : ℕ} {E : Finset ℕ} {z : ℕ → Fin r} :
    Disjoint (botSet c hi τ E z) (topSet c hi τ E z) :=
  disjoint_left.2 fun _ h h' => (mem_filter.1 h).2 (mem_filter.1 h').2

theorem card_cls_botSet {lo hi τ : ℕ} {E : Finset ℕ} {z : ℕ → Fin r} (hV : VZ c lo hi E z)
    (hτ : lo ≤ τ + 1) (hτ' : τ ≤ hi) (γ : Fin r) :
    #(cls c (botSet c hi τ E z) γ) = cnt z τ γ lo :=
  (vz_bot hV hτ hτ' γ).symm

theorem card_cls_topSet {lo hi τ : ℕ} {E : Finset ℕ} {z : ℕ → Fin r} (hV : VZ c lo hi E z)
    (hτ : lo ≤ τ + 1) (γ : Fin r) : #(cls c (topSet c hi τ E z) γ) = cnt z hi γ (τ + 1) :=
  (vz_top hV hτ γ).symm

theorem card_botSet {lo hi τ : ℕ} {E : Finset ℕ} {z : ℕ → Fin r} (hV : VZ c lo hi E z)
    (hτ : lo ≤ τ + 1) (hτ' : τ ≤ hi) : #(botSet c hi τ E z) = (r - 1) * (τ + 1 - lo) := by
  rw [← sum_card_cls, ← sum_cnt z τ lo]
  exact sum_congr rfl fun γ _ => card_cls_botSet hV hτ hτ' γ

theorem card_topSet {lo hi τ : ℕ} {E : Finset ℕ} {z : ℕ → Fin r} (hV : VZ c lo hi E z)
    (hτ : lo ≤ τ + 1) : #(topSet c hi τ E z) = (r - 1) * (hi - τ) := by
  rw [← sum_card_cls, show hi - τ = hi + 1 - (τ + 1) by omega, ← sum_cnt z hi (τ + 1)]
  exact sum_congr rfl fun γ _ => card_cls_topSet hV hτ γ

/-- Stability across a `w`-maximal transition, in terms of the two parts. -/
theorem lt_of_stable_split {w : ℕ → ℕ} {lo hi τ₀ : ℕ} {E : Finset ℕ} {z : ℕ → Fin r}
    (hS : Stable c w lo hi E z) (hV : VZ c lo hi E z) (hlo : lo ≤ τ₀) (hhi : τ₀ < hi)
    (hmax : ∀ v, lo ≤ v → v < hi → w v ≤ w τ₀) {α β : Fin r}
    (hα : #(cls c (botSet c hi τ₀ E z) α) < τ₀ + 1 - lo)
    (hβ : #(cls c (topSet c hi τ₀ E z) β) < hi - τ₀) {a b : ℕ}
    (ha : a ∈ cls c (topSet c hi τ₀ E z) α) (hb : b ∈ cls c (botSet c hi τ₀ E z) β) : b < a := by
  have h1 := cnt_split z α (lo := lo) (by omega) hhi.le
  rw [card_cls_botSet hV (by omega) hhi.le] at hα
  rw [card_cls_topSet hV (by omega)] at hβ
  rw [cls_topSet] at ha
  rw [cls_botSet, mem_sdiff] at hb
  exact splitStable_of_stable hS hV hlo hhi hmax α β (by beta_reduce; rw [← hV α]; omega) hβ a ha
    b hb.1 hb.2

/-- If `Y ⊆ E` lies above `E ∖ Y` and has the right numbers of elements, it is the set of the
elements placed above a `w`-maximal transition by any stable pattern. -/
theorem topSet_eq_of_lt {w : ℕ → ℕ} {lo hi τ₀ : ℕ} {E Y : Finset ℕ} {z : ℕ → Fin r}
    (hS : Stable c w lo hi E z) (hV : VZ c lo hi E z) (hlo : lo ≤ τ₀) (hhi : τ₀ < hi)
    (hmax : ∀ v, lo ≤ v → v < hi → w v ≤ w τ₀) (hYE : Y ⊆ E)
    (hlt : ∀ y ∈ Y, ∀ i ∈ E, i ∉ Y → i < y) (hYt : ∀ γ, #(cls c Y γ) ≤ hi - τ₀)
    (hYb : ∀ γ, #(cls c E γ) - #(cls c Y γ) ≤ τ₀ + 1 - lo) (hY : #Y = (r - 1) * (hi - τ₀)) :
    topSet c hi τ₀ E z = Y ∧ botSet c hi τ₀ E z = E \ Y := by
  have hup : ∀ γ, upper #(cls c Y γ) (cls c E γ) = cls c Y γ := fun γ => by
    refine upper_eq_of_lt (fun i hi => ?_) fun y hy i hi hiY => ?_
    · exact mem_cls.2 ⟨hYE (mem_cls.1 hi).1, (mem_cls.1 hi).2⟩
    · exact hlt y (mem_cls.1 hy).1 i (mem_cls.1 hi).1 fun h => hiY (mem_cls.2 ⟨h, (mem_cls.1 hi).2⟩)
  have hnat : SplitStable c E (τ₀ + 1 - lo) (hi - τ₀) fun γ => #(cls c Y γ) := by
    intro α β _ _ a ha b hb hb'
    rw [hup] at ha hb'
    exact hlt a (mem_cls.1 ha).1 b (mem_cls.1 hb).1 fun h => hb' (mem_cls.2 ⟨h, (mem_cls.1 hb).2⟩)
  have hT := eq_of_splitStable (splitStable_of_stable hS hV hlo hhi hmax) hnat
    (fun γ => cnt_le_card hV (by omega) γ)
    (fun γ => card_le_card fun i hi => mem_cls.2 ⟨hYE (mem_cls.1 hi).1, (mem_cls.1 hi).2⟩)
    (fun γ => by have := cnt_le z hi γ (τ₀ + 1); omega) hYt
    (fun γ => by
      have h1 := cnt_split z γ (lo := lo) (by omega) hhi.le
      have h2 := cnt_le z τ₀ γ lo
      rw [hV γ] at h1
      omega) hYb
    (by rw [sum_cnt, sum_card_cls, hY]; congr 1; omega)
  have htop : topSet c hi τ₀ E z = Y := by
    ext i
    simp only [topSet, mem_filter]
    rw [show cnt z hi (c i) (τ₀ + 1) = #(cls c Y (c i)) from congrFun hT (c i), hup]
    constructor
    · rintro ⟨-, h⟩
      exact (mem_cls.1 h).1
    · intro h
      exact ⟨hYE h, mem_cls.2 ⟨h, rfl⟩⟩
  refine ⟨htop, ?_⟩
  ext i
  constructor
  · intro h
    refine mem_sdiff.2 ⟨(mem_filter.1 h).1, fun hY' => ?_⟩
    rw [← htop] at hY'
    exact disjoint_left.1 disjoint_botSet_topSet h hY'
  · intro h
    rcases mem_botSet_or_topSet (z := z) (hi := hi) (τ := τ₀) (mem_sdiff.1 h).1 with h' | h'
    · exact h'
    · rw [htop] at h'
      exact absurd h' (mem_sdiff.1 h).2

theorem exc_erase {A : Finset ℕ} {ℓ : ℕ} (hℓ : ℓ ∈ A) (n : ℕ) :
    exc c (A.erase ℓ) n + (if n < #(cls c A (c ℓ)) then 1 else 0) = exc c A n := by
  unfold exc
  rw [← add_sum_erase _ _ (mem_univ (c ℓ)), ← add_sum_erase _ _ (mem_univ (c ℓ))]
  rw [sum_congr rfl fun γ hγ => by rw [cls_erase_of_ne (Ne.symm (ne_of_mem_erase hγ))]]
  have h1 : #(cls c (A.erase ℓ) (c ℓ)) + 1 = #(cls c A (c ℓ)) := by
    rw [cls_erase]
    exact card_erase_add_one (mem_cls.2 ⟨hℓ, rfl⟩)
  split_ifs <;> omega

theorem card_cls_erase_eq {S : Finset ℕ} {ℓ₁ ℓ₂ : ℕ} (h1 : ℓ₁ ∈ S) (h2 : ℓ₂ ∈ S)
    (hc : c ℓ₁ = c ℓ₂) (γ : Fin r) : #(cls c (S.erase ℓ₁) γ) = #(cls c (S.erase ℓ₂) γ) := by
  by_cases h : c ℓ₁ = γ
  · rw [cls_erase, cls_erase, card_erase_of_mem (mem_cls.2 ⟨h1, h⟩),
      card_erase_of_mem (mem_cls.2 ⟨h2, hc ▸ h⟩)]
  · rw [cls_erase_of_ne h, cls_erase_of_ne (hc ▸ h)]

theorem lt_of_cnt_eq {z : ℕ → Fin r} {hi u v : ℕ} {m : Fin r} (h1 : u ≤ v) (h2 : v ≤ hi)
    (hz : z v = m) : cnt z hi m u < hi + 1 - u := by
  unfold cnt
  have : {w ∈ Icc u hi | z w ≠ m} ⊆ (Icc u hi).erase v := fun w hw => by
    rw [mem_filter] at hw
    exact mem_erase.2 ⟨fun h => hw.2 (h ▸ hz), hw.1⟩
  have := card_le_card this
  rw [card_erase_of_mem (mem_Icc.2 ⟨h1, h2⟩), Nat.card_Icc] at this
  omega

/-! ### The pair rule -/

variable (c) in
/-- `ℓ₁ < ℓ₂` are consecutive elements of one class of `P` such that any two stable patterns for
`P ∖ ℓ₁` and `P ∖ ℓ₂` (levels `lo, …, hi`) agree. -/
def StablePairAt (w : ℕ → ℕ) (lo hi : ℕ) (P : Finset ℕ) (ℓ₁ ℓ₂ : ℕ) : Prop :=
  ℓ₁ < ℓ₂ ∧ ℓ₁ ∈ P ∧ ℓ₂ ∈ P ∧ c ℓ₁ = c ℓ₂ ∧ (∀ j, ℓ₁ < j → j < ℓ₂ → c j ≠ c ℓ₁) ∧
    ∀ z₁ z₂ : ℕ → Fin r, VZ c lo hi (P.erase ℓ₁) z₁ → Stable c w lo hi (P.erase ℓ₁) z₁ →
      VZ c lo hi (P.erase ℓ₂) z₂ → Stable c w lo hi (P.erase ℓ₂) z₂ →
        ∀ v, lo ≤ v → v ≤ hi → z₁ v = z₂ v

/-- **The pair rule, excess below the cut.** Cut the positions `a, …, b` at
`x = a + (r - 1)(τ₀ + 1 - lo)`, with `τ₀` a `w`-maximal transition. If a class `m` has more than
`τ₀ + 1 - lo` elements in `U = {a, …, x}` and the excess of `U` is larger than that of
`V = {x, …, b}` (or equal, with at most `τ₀ + 1 - lo` elements of the class of `x` in `U`), the
two smallest elements of `m` form a pair. -/
theorem pair_low {w : ℕ → ℕ} {lo hi τ₀ a x b : ℕ} (hτ₀ : lo ≤ τ₀) (hτ₀' : τ₀ < hi)
    (hmax : ∀ v, lo ≤ v → v < hi → w v ≤ w τ₀)
    (hx : x = a + (r - 1) * (τ₀ + 1 - lo)) (hb : b = x + (r - 1) * (hi - τ₀))
    {m : Fin r} (hm : τ₀ + 1 - lo < #(cls c (Icc a x) m))
    (hlow : exc c (Icc x b) (hi - τ₀) < exc c (Icc a x) (τ₀ + 1 - lo) ∨
      (exc c (Icc x b) (hi - τ₀) = exc c (Icc a x) (τ₀ + 1 - lo) ∧
        #(cls c (Icc a x) (c x)) ≤ τ₀ + 1 - lo)) :
    ∃ ℓ₁ ℓ₂, StablePairAt c w lo hi (Icc a b) ℓ₁ ℓ₂ := by
  have hUne : (cls c (Icc a x) m).Nonempty := card_pos.1 (by omega)
  set ℓ₁ := (cls c (Icc a x) m).min' hUne with hℓ₁def
  have hℓ₁ := min'_mem _ hUne
  have hU2 : ((cls c (Icc a x) m).erase ℓ₁).Nonempty :=
    card_pos.1 (by rw [card_erase_of_mem hℓ₁]; omega)
  set ℓ₂ := ((cls c (Icc a x) m).erase ℓ₁).min' hU2 with hℓ₂def
  have hℓ₂ := min'_mem _ hU2
  obtain ⟨hℓ₁U, hcℓ₁⟩ := mem_cls.1 hℓ₁
  obtain ⟨hℓ₂U, hcℓ₂⟩ := mem_cls.1 (mem_of_mem_erase hℓ₂)
  rw [mem_Icc] at hℓ₁U hℓ₂U
  have h12 : ℓ₁ < ℓ₂ := lt_of_le_of_ne (min'_le _ _ (mem_of_mem_erase hℓ₂))
    (ne_of_mem_erase hℓ₂).symm
  have hxb : x ≤ b := by omega
  have hsmall : ∀ j ∈ Icc a b, c j = m → j ≠ ℓ₁ → ℓ₂ ≤ j := by
    intro j hj hcj hne
    by_cases hjx : j ≤ x
    · exact min'_le _ _ (mem_erase.2 ⟨hne, mem_cls.2 ⟨mem_Icc.2 ⟨(mem_Icc.1 hj).1, hjx⟩, hcj⟩⟩)
    · omega
  have hP1 : ℓ₁ ∈ Icc a b := mem_Icc.2 ⟨hℓ₁U.1, by omega⟩
  have hP2 : ℓ₂ ∈ Icc a b := mem_Icc.2 ⟨hℓ₂U.1, by omega⟩
  refine ⟨ℓ₁, ℓ₂, h12, hP1, hP2, hcℓ₁.trans hcℓ₂.symm, fun j hj1 hj2 hcj => ?_, ?_⟩
  · have := hsmall j (mem_Icc.2 ⟨by omega, by omega⟩) (hcj.trans hcℓ₁) (by omega)
    omega
  intro z₁ z₂ hV₁ hS₁ hV₂ hS₂ v hv1 hv2
  set E := (Icc a b).erase ℓ₁ with hE
  have hxE : x ∈ E := mem_erase.2 ⟨by omega, mem_Icc.2 ⟨by omega, hxb⟩⟩
  have hX₀ : {i ∈ E | ((i : ℕ) : ℤ) ≤ (x : ℤ)} = (Icc a x).erase ℓ₁ := by
    ext i
    simp only [hE, mem_filter, mem_erase, mem_Icc]
    omega
  have hY₀ : {i ∈ E | (x : ℤ) < ((i : ℕ) : ℤ)} = (Icc x b).erase x := by
    ext i
    simp only [hE, mem_filter, mem_erase, mem_Icc]
    omega
  have hexX : exc c ((Icc a x).erase ℓ₁) (τ₀ + 1 - lo) + 1 = exc c (Icc a x) (τ₀ + 1 - lo) := by
    have := exc_erase (c := c) (mem_Icc.2 hℓ₁U) (τ₀ + 1 - lo)
    rw [hcℓ₁, ite_eq_left hm] at this
    exact this
  have hxV : x ∈ Icc x b := mem_Icc.2 ⟨le_rfl, hxb⟩
  have hexY := exc_erase (c := c) hxV (hi - τ₀)
  have hlo : z₁ lo ≠ m := by
    have key := card_cls_eq_of_exc (f := fun i => (i : ℤ)) (E := E) (X := botSet c hi τ₀ E z₁)
      (Y := topSet c hi τ₀ E z₁) (x := x) (m := m) (nb := τ₀ + 1 - lo) (nt := hi - τ₀)
      (filter_subset _ _) (filter_subset _ _) (fun i hi => mem_botSet_or_topSet hi)
      disjoint_botSet_topSet hxE
      (fun i hi j hj hc => by exact_mod_cast botSet_lt_topSet hi hj hc)
      (fun γ => by
        rw [card_cls_botSet hV₁ (by omega) hτ₀'.le]
        have := cnt_le z₁ τ₀ γ lo
        omega)
      (fun γ => by
        rw [card_cls_topSet hV₁ (by omega)]
        have := cnt_le z₁ hi γ (τ₀ + 1)
        omega)
      (by
        rw [hX₀, card_botSet hV₁ (by omega) hτ₀'.le, card_erase_of_mem (mem_Icc.2 hℓ₁U),
          Nat.card_Icc]
        omega)
      (fun α β hα hβ a' ha b' hb => by
        exact_mod_cast lt_of_stable_split hS₁ hV₁ hτ₀ hτ₀' hmax hα hβ ha hb)
      (by
        rw [hX₀, cls_erase, card_erase_of_mem hℓ₁]
        omega)
      (by
        rw [hX₀, hY₀]
        split_ifs at hexY with h
        · rcases hlow with hlow | hlow
          · left
            omega
          · left; omega
        · rcases hlow with hlow | ⟨hlow, hcx⟩
          · left; omega
          · right
            have hxm : c x ≠ m := fun h' => by rw [h'] at hcx; omega
            refine ⟨by omega, hxm, ?_, ?_⟩
            · rw [cls_erase_of_ne (by rw [hcℓ₁]; exact Ne.symm hxm)]
              exact hcx
            · rw [cls_erase, card_erase_of_mem (mem_cls.2 ⟨hxV, rfl⟩)]
              omega)
    rw [card_cls_botSet hV₁ (by omega) hτ₀'.le] at key
    intro h
    have := lt_of_cnt_eq (hi := τ₀) (u := lo) le_rfl hτ₀ h
    omega
  have hS₁' := stable_transfer_up (S := Icc a b) hP1 hP2 h12 (hcℓ₁.trans hcℓ₂.symm)
    (fun j hj hcj hne => hsmall j hj (hcj.trans hcℓ₁) hne) hV₁ hS₁ (by rw [hcℓ₁]; exact hlo)
  have hV₁' : VZ c lo hi ((Icc a b).erase ℓ₂) z₁ := fun γ => by
    rw [hV₁ γ, card_cls_erase_eq hP1 hP2 (hcℓ₁.trans hcℓ₂.symm) γ]
  exact stable_unique w (hi - lo) lo hi (by omega) _ z₁ z₂ hV₁' hS₁' hV₂ hS₂ v hv1 hv2

/-- **The pair rule, excess above the cut.** The mirror image of `pair_low`: the two largest
elements of a class with more than `hi - τ₀` elements in `V` form a pair. -/
theorem pair_high {w : ℕ → ℕ} {lo hi τ₀ a x b : ℕ} (hτ₀ : lo ≤ τ₀) (hτ₀' : τ₀ < hi)
    (hmax : ∀ v, lo ≤ v → v < hi → w v ≤ w τ₀)
    (hx : x = a + (r - 1) * (τ₀ + 1 - lo)) (hb : b = x + (r - 1) * (hi - τ₀))
    {m : Fin r} (hm : hi - τ₀ < #(cls c (Icc x b) m))
    (hhigh : exc c (Icc a x) (τ₀ + 1 - lo) < exc c (Icc x b) (hi - τ₀) ∨
      (exc c (Icc a x) (τ₀ + 1 - lo) = exc c (Icc x b) (hi - τ₀) ∧
        #(cls c (Icc x b) (c x)) ≤ hi - τ₀)) :
    ∃ ℓ₁ ℓ₂, StablePairAt c w lo hi (Icc a b) ℓ₁ ℓ₂ := by
  have hVne : (cls c (Icc x b) m).Nonempty := card_pos.1 (by omega)
  set ℓ₂ := (cls c (Icc x b) m).max' hVne with hℓ₂def
  have hℓ₂ := max'_mem _ hVne
  have hV2 : ((cls c (Icc x b) m).erase ℓ₂).Nonempty :=
    card_pos.1 (by rw [card_erase_of_mem hℓ₂]; omega)
  set ℓ₁ := ((cls c (Icc x b) m).erase ℓ₂).max' hV2 with hℓ₁def
  have hℓ₁ := max'_mem _ hV2
  obtain ⟨hℓ₂V, hcℓ₂⟩ := mem_cls.1 hℓ₂
  obtain ⟨hℓ₁V, hcℓ₁⟩ := mem_cls.1 (mem_of_mem_erase hℓ₁)
  rw [mem_Icc] at hℓ₁V hℓ₂V
  have h12 : ℓ₁ < ℓ₂ := lt_of_le_of_ne (le_max' _ _ (mem_of_mem_erase hℓ₁)) (ne_of_mem_erase hℓ₁)
  have hxb : x ≤ b := by omega
  have hax : a ≤ x := by omega
  have hlarge : ∀ j ∈ Icc a b, c j = m → j ≠ ℓ₂ → j ≤ ℓ₁ := by
    intro j hj hcj hne
    by_cases hjx : x ≤ j
    · exact le_max' _ _ (mem_erase.2 ⟨hne, mem_cls.2 ⟨mem_Icc.2 ⟨hjx, (mem_Icc.1 hj).2⟩, hcj⟩⟩)
    · omega
  have hP1 : ℓ₁ ∈ Icc a b := mem_Icc.2 ⟨by omega, hℓ₁V.2⟩
  have hP2 : ℓ₂ ∈ Icc a b := mem_Icc.2 ⟨by omega, hℓ₂V.2⟩
  have hc : c ℓ₁ = c ℓ₂ := hcℓ₁.trans hcℓ₂.symm
  refine ⟨ℓ₁, ℓ₂, h12, hP1, hP2, hc, fun j hj1 hj2 hcj => ?_, ?_⟩
  · have := hlarge j (mem_Icc.2 ⟨by omega, by omega⟩) (hcj.trans hcℓ₁) (by omega)
    omega
  intro z₁ z₂ hV₁ hS₁ hV₂ hS₂ v hv1 hv2
  set E := (Icc a b).erase ℓ₂ with hE
  have hxE : x ∈ E := mem_erase.2 ⟨by omega, mem_Icc.2 ⟨hax, hxb⟩⟩
  have hX₀ : {i ∈ E | -((i : ℕ) : ℤ) ≤ -(x : ℤ)} = (Icc x b).erase ℓ₂ := by
    ext i
    simp only [hE, mem_filter, mem_erase, mem_Icc]
    omega
  have hY₀ : {i ∈ E | -(x : ℤ) < -((i : ℕ) : ℤ)} = (Icc a x).erase x := by
    ext i
    simp only [hE, mem_filter, mem_erase, mem_Icc]
    omega
  have hexX : exc c ((Icc x b).erase ℓ₂) (hi - τ₀) + 1 = exc c (Icc x b) (hi - τ₀) := by
    have := exc_erase (c := c) (mem_Icc.2 hℓ₂V) (hi - τ₀)
    rw [hcℓ₂, ite_eq_left hm] at this
    exact this
  have hxU : x ∈ Icc a x := mem_Icc.2 ⟨hax, le_rfl⟩
  have hexY := exc_erase (c := c) hxU (τ₀ + 1 - lo)
  have hhi : z₂ hi ≠ m := by
    have key := card_cls_eq_of_exc (f := fun i => -(i : ℤ)) (E := E) (X := topSet c hi τ₀ E z₂)
      (Y := botSet c hi τ₀ E z₂) (x := x) (m := m) (nb := hi - τ₀) (nt := τ₀ + 1 - lo)
      (filter_subset _ _) (filter_subset _ _) (fun i hi => (mem_botSet_or_topSet hi).symm)
      disjoint_botSet_topSet.symm hxE
      (fun i hi j hj hc => by
        have := botSet_lt_topSet hj hi hc.symm
        omega)
      (fun γ => by
        rw [card_cls_topSet hV₂ (by omega)]
        have := cnt_le z₂ hi γ (τ₀ + 1)
        omega)
      (fun γ => by
        rw [card_cls_botSet hV₂ (by omega) hτ₀'.le]
        have := cnt_le z₂ τ₀ γ lo
        omega)
      (by
        rw [hX₀, card_topSet hV₂ (by omega), card_erase_of_mem (mem_Icc.2 hℓ₂V), Nat.card_Icc]
        omega)
      (fun α β hα hβ a' ha b' hb => by
        have := lt_of_stable_split hS₂ hV₂ hτ₀ hτ₀' hmax hβ hα hb ha
        omega)
      (by
        rw [hX₀, cls_erase, card_erase_of_mem hℓ₂]
        omega)
      (by
        rw [hX₀, hY₀]
        split_ifs at hexY with h
        · rcases hhigh with hhigh | hhigh
          · left; omega
          · left; omega
        · rcases hhigh with hhigh | ⟨hhigh, hcx⟩
          · left; omega
          · right
            have hxm : c x ≠ m := fun h' => by rw [h'] at hcx; omega
            refine ⟨by omega, hxm, ?_, ?_⟩
            · rw [cls_erase_of_ne (by rw [hcℓ₂]; exact Ne.symm hxm)]
              exact hcx
            · rw [cls_erase, card_erase_of_mem (mem_cls.2 ⟨hxU, rfl⟩)]
              omega)
    rw [card_cls_topSet hV₂ (by omega)] at key
    intro h
    have := lt_of_cnt_eq (hi := hi) (u := τ₀ + 1) (by omega) le_rfl h
    omega
  have hS₂' := stable_transfer_down (S := Icc a b) hP1 hP2 h12 hc
    (fun j hj hcj hne => hlarge j hj (hcj.trans hcℓ₁) hne) hS₂ (by rw [hcℓ₁]; exact hhi)
  have hV₂' : VZ c lo hi ((Icc a b).erase ℓ₁) z₂ := fun γ => by
    rw [hV₂ γ, card_cls_erase_eq hP2 hP1 hc.symm γ]
  exact stable_unique w (hi - lo) lo hi (by omega) _ z₁ z₂ hV₁ hS₁ hV₂' hS₂' v hv1 hv2

/-! ### Colorful colorings and the induction -/

/-- The positions `a, …, a + (r - 1) L` are colorful under `c`: every window
`{a + (r - 1) k, …, a + (r - 1) k + r - 1}`, `k < L`, has `r` distinct colors. -/
def ColorfulAt (c : ℕ → Fin r) (a L : ℕ) : Prop :=
  ∀ k < L, ∀ j < r, ∀ j' < r, c (a + (r - 1) * k + j) = c (a + (r - 1) * k + j') → j = j'

theorem colorfulAt_add {a L₁ L₂ : ℕ} (h1 : ColorfulAt c a L₁)
    (h2 : ColorfulAt c (a + (r - 1) * L₁) L₂) : ColorfulAt c a (L₁ + L₂) := by
  intro k hk j hj j' hj' hcc
  rcases Nat.lt_or_ge k L₁ with hk1 | hk1
  · exact h1 k hk1 j hj j' hj' hcc
  · have he : a + (r - 1) * k = a + (r - 1) * L₁ + (r - 1) * (k - L₁) := by
      rw [add_assoc, ← mul_add, Nat.add_sub_cancel' hk1]
    rw [he] at hcc
    exact h2 (k - L₁) (by omega) j hj j' hj' hcc

theorem colorfulN_iff_colorfulAt {d : ℕ} : ColorfulN r d c ↔ ColorfulAt c 0 (d + 1) := by
  simp only [ColorfulN, ColorfulAt, zero_add, Nat.lt_succ_iff]

/-- Two stable patterns that cut a `w`-maximal transition in the same way, and agree below and
above it, agree. -/
theorem agree_of_split {w : ℕ → ℕ} {lo hi τ₀ : ℕ} (hτ₀ : lo ≤ τ₀) (hτ₀' : τ₀ < hi)
    {E₁ E₂ Y₁ Y₂ : Finset ℕ} {z₁ z₂ : ℕ → Fin r}
    (hV₁ : VZ c lo hi E₁ z₁) (hS₁ : Stable c w lo hi E₁ z₁)
    (hV₂ : VZ c lo hi E₂ z₂) (hS₂ : Stable c w lo hi E₂ z₂)
    (h₁ : topSet c hi τ₀ E₁ z₁ = Y₁ ∧ botSet c hi τ₀ E₁ z₁ = E₁ \ Y₁)
    (h₂ : topSet c hi τ₀ E₂ z₂ = Y₂ ∧ botSet c hi τ₀ E₂ z₂ = E₂ \ Y₂)
    (hbot : VZ c lo τ₀ (E₁ \ Y₁) z₁ → Stable c w lo τ₀ (E₁ \ Y₁) z₁ →
      VZ c lo τ₀ (E₂ \ Y₂) z₂ → Stable c w lo τ₀ (E₂ \ Y₂) z₂ →
        ∀ v, lo ≤ v → v ≤ τ₀ → z₁ v = z₂ v)
    (htop : VZ c (τ₀ + 1) hi Y₁ z₁ → Stable c w (τ₀ + 1) hi Y₁ z₁ →
      VZ c (τ₀ + 1) hi Y₂ z₂ → Stable c w (τ₀ + 1) hi Y₂ z₂ →
        ∀ v, τ₀ + 1 ≤ v → v ≤ hi → z₁ v = z₂ v) :
    ∀ v, lo ≤ v → v ≤ hi → z₁ v = z₂ v := by
  intro v hv1 hv2
  rcases Nat.lt_or_ge τ₀ v with hv | hv
  · refine htop ?_ ?_ ?_ ?_ v hv hv2
    · rw [← h₁.1]; exact vz_top hV₁ (by omega)
    · rw [← h₁.1]; exact stable_top hS₁ (by omega)
    · rw [← h₂.1]; exact vz_top hV₂ (by omega)
    · rw [← h₂.1]; exact stable_top hS₂ (by omega)
  · refine hbot ?_ ?_ ?_ ?_ v hv1 hv
    · rw [← h₁.2]; exact vz_bot hV₁ (by omega) hτ₀'.le
    · rw [← h₁.2]; exact stable_bot hS₁ hV₁ (by omega) hτ₀'.le
    · rw [← h₂.2]; exact vz_bot hV₂ (by omega) hτ₀'.le
    · rw [← h₂.2]; exact stable_bot hS₂ hV₂ (by omega) hτ₀'.le

theorem card_cls_le_of_subset {A B : Finset ℕ} (h : A ⊆ B) (γ : Fin r) :
    #(cls c A γ) ≤ #(cls c B γ) :=
  card_le_card fun _ hi => mem_cls.2 ⟨h (mem_cls.1 hi).1, (mem_cls.1 hi).2⟩

theorem card_cls_le_union {A B C : Finset ℕ} (h : A ⊆ B ∪ C) (γ : Fin r) :
    #(cls c A γ) ≤ #(cls c B γ) + #(cls c C γ) := by
  refine (card_le_card fun i hi => ?_).trans (card_union_le _ _)
  obtain ⟨hA, hc⟩ := mem_cls.1 hi
  rcases mem_union.1 (h hA) with h' | h'
  · exact mem_union.2 (Or.inl (mem_cls.2 ⟨h', hc⟩))
  · exact mem_union.2 (Or.inr (mem_cls.2 ⟨h', hc⟩))

/-- **The pair rule** (Pór, arXiv:1805.07197, Theorem 9.2, for an arbitrary order of the
transitions). Let `c` color the positions `a, …, a + (r - 1)(k + 1)` with classes of at most
`k + 1` elements, not colorful. Then two consecutive elements `ℓ₁ < ℓ₂` of one class have the same
stable pattern: any stable patterns (levels `lo, …, lo + k`) without `ℓ₁` and without `ℓ₂`
agree. -/
theorem exists_stablePair (w : ℕ → ℕ) : ∀ (k lo a : ℕ),
    (∀ m, #(cls c (Icc a (a + (r - 1) * (k + 1))) m) ≤ k + 1) → ¬ ColorfulAt c a (k + 1) →
      ∃ ℓ₁ ℓ₂, StablePairAt c w lo (lo + k) (Icc a (a + (r - 1) * (k + 1))) ℓ₁ ℓ₂ := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro lo a hprop hnc
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exfalso
    apply hnc
    intro k' hk' j hj j' hj' hcc
    obtain rfl : k' = 0 := by omega
    by_contra hne
    have hsub : ({a + (r - 1) * 0 + j, a + (r - 1) * 0 + j'} : Finset ℕ) ⊆
        cls c (Icc a (a + (r - 1) * (0 + 1))) (c (a + (r - 1) * 0 + j)) := by
      intro i hi
      rw [mem_insert, mem_singleton] at hi
      rw [mem_cls, mem_Icc]
      rcases hi with rfl | rfl
      · exact ⟨⟨by omega, by omega⟩, rfl⟩
      · exact ⟨⟨by omega, by omega⟩, hcc.symm⟩
    have := card_le_card hsub
    rw [card_pair (by omega)] at this
    have := hprop (c (a + (r - 1) * 0 + j))
    omega
  obtain ⟨τ₀, hτ₀, hmaxf⟩ := exists_max_image (Ico lo (lo + k)) w
    ⟨lo, mem_Ico.2 ⟨le_rfl, by omega⟩⟩
  rw [mem_Ico] at hτ₀
  have hmax : ∀ v, lo ≤ v → v < lo + k → w v ≤ w τ₀ := fun v h1 h2 =>
    hmaxf v (mem_Ico.2 ⟨h1, h2⟩)
  set nb := τ₀ + 1 - lo with hnb
  set nt := lo + k - τ₀ with hnt
  set x := a + (r - 1) * nb with hx
  set b := a + (r - 1) * (k + 1) with hb
  have hb' : b = x + (r - 1) * nt := by
    rw [hb, hx, add_assoc, ← mul_add]
    congr 2
    omega
  have hxb : x ≤ b := by omega
  have hax : a ≤ x := by omega
  have hcardV : #(Icc x b) = (r - 1) * nt + 1 := by rw [Nat.card_Icc]; omega
  have hprop' : ∀ m, #(cls c (Icc a x) m) + #(cls c (Icc x b) m) ≤ k + 2 := fun m => by
    have h1 := card_union_add_card_inter (cls c (Icc a x) m) (cls c (Icc x b) m)
    have h2 : cls c (Icc a x) m ∪ cls c (Icc x b) m ⊆ cls c (Icc a b) m := fun i hi => by
      rcases mem_union.1 hi with hi | hi <;>
      · obtain ⟨hi1, hi2⟩ := mem_cls.1 hi
        rw [mem_Icc] at hi1
        exact mem_cls.2 ⟨mem_Icc.2 ⟨by omega, by omega⟩, hi2⟩
    have h3 : cls c (Icc a x) m ∩ cls c (Icc x b) m ⊆ {x} := fun i hi => by
      obtain ⟨h1, h2⟩ := mem_inter.1 hi
      rw [mem_cls, mem_Icc] at h1 h2
      rw [mem_singleton]
      omega
    have := card_le_card h2
    have := card_le_card h3
    have := hprop m
    rw [card_singleton] at *
    omega
  by_cases hcase : exc c (Icc a x) nb = 0 ∧ exc c (Icc x b) nt = 0
  · have hU : ∀ m, #(cls c (Icc a x) m) ≤ nb := fun m => by
      have := (sum_eq_zero_iff.1 hcase.1) m (mem_univ m)
      omega
    have hV : ∀ m, #(cls c (Icc x b) m) ≤ nt := fun m => by
      have := (sum_eq_zero_iff.1 hcase.2) m (mem_univ m)
      omega
    by_cases hcU : ColorfulAt c a nb
    · have hcV : ¬ ColorfulAt c x nt := fun h => hnc (by
        have := colorfulAt_add hcU h
        rwa [show nb + nt = k + 1 by omega] at this)
      have := ih (nt - 1) (by omega) (τ₀ + 1) x (by
          rw [show nt - 1 + 1 = nt by omega, ← hb']
          exact hV) (by rwa [show nt - 1 + 1 = nt by omega])
      rw [show nt - 1 + 1 = nt by omega, ← hb', show τ₀ + 1 + (nt - 1) = lo + k by omega] at this
      obtain ⟨ℓ₁, ℓ₂, h12, h1, h2, hc, hbet, hagree⟩ := this
      rw [mem_Icc] at h1 h2
      have hsplit : ∀ ℓ, x ≤ ℓ → ℓ ≤ b → ∀ z, VZ c lo (lo + k) ((Icc a b).erase ℓ) z →
          Stable c w lo (lo + k) ((Icc a b).erase ℓ) z →
          topSet c (lo + k) τ₀ ((Icc a b).erase ℓ) z = (Icc x b).erase ℓ ∧
            botSet c (lo + k) τ₀ ((Icc a b).erase ℓ) z =
              ((Icc a b).erase ℓ) \ ((Icc x b).erase ℓ) := by
        intro ℓ hℓ1 hℓ2 z hVz hSz
        refine topSet_eq_of_lt hSz hVz hτ₀.1 hτ₀.2 hmax (fun i hi => ?_) (fun y hy i hi hiY => ?_)
          (fun γ => (card_cls_le_of_subset (erase_subset _ _) γ).trans (hV γ)) (fun γ => ?_) ?_
        · rw [mem_erase, mem_Icc] at hi ⊢
          exact ⟨hi.1, by omega, hi.2.2⟩
        · rw [mem_erase, mem_Icc] at hy hi hiY
          by_contra h
          exact hiY ⟨hi.1, by omega, hi.2.2⟩
        · have := card_cls_le_union (c := c) (A := (Icc a b).erase ℓ) (B := (Icc a x).erase x)
            (C := (Icc x b).erase ℓ) (fun i hi => by
              rw [mem_union, mem_erase, mem_erase, mem_Icc, mem_Icc]
              rw [mem_erase, mem_Icc] at hi
              omega) γ
          have := card_cls_le_of_subset (c := c) (erase_subset x (Icc a x)) γ
          have := hU γ
          omega
        · rw [card_erase_of_mem (mem_Icc.2 ⟨hℓ1, hℓ2⟩), hcardV, Nat.add_sub_cancel]
      have hbotEq : ∀ ℓ, x ≤ ℓ → ℓ ≤ b →
          (Icc a b).erase ℓ \ (Icc x b).erase ℓ = (Icc a x).erase x := fun ℓ h1 h2 => by
        ext i
        simp only [mem_sdiff, mem_erase, mem_Icc]
        omega
      refine ⟨ℓ₁, ℓ₂, h12, mem_Icc.2 ⟨by omega, h1.2⟩, mem_Icc.2 ⟨by omega, h2.2⟩, hc, hbet, ?_⟩
      intro z₁ z₂ hV₁ hS₁ hV₂ hS₂
      refine agree_of_split hτ₀.1 hτ₀.2 hV₁ hS₁ hV₂ hS₂ (hsplit ℓ₁ h1.1 h1.2 z₁ hV₁ hS₁)
        (hsplit ℓ₂ h2.1 h2.2 z₂ hV₂ hS₂) (fun a1 a2 a3 a4 => ?_) (fun a1 a2 a3 a4 =>
          hagree z₁ z₂ a1 a2 a3 a4)
      rw [hbotEq ℓ₁ h1.1 h1.2] at a1 a2
      rw [hbotEq ℓ₂ h2.1 h2.2] at a3 a4
      exact stable_unique w (τ₀ - lo) lo τ₀ (by omega) _ z₁ z₂ a1 a2 a3 a4
    · have := ih (nb - 1) (by omega) lo a (by
          rw [show nb - 1 + 1 = nb by omega, ← hx]
          exact hU) (by rwa [show nb - 1 + 1 = nb by omega])
      rw [show nb - 1 + 1 = nb by omega, ← hx, show lo + (nb - 1) = τ₀ by omega] at this
      obtain ⟨ℓ₁, ℓ₂, h12, h1, h2, hc, hbet, hagree⟩ := this
      rw [mem_Icc] at h1 h2
      have hsplit : ∀ ℓ, a ≤ ℓ → ℓ ≤ x → ∀ z, VZ c lo (lo + k) ((Icc a b).erase ℓ) z →
          Stable c w lo (lo + k) ((Icc a b).erase ℓ) z →
          topSet c (lo + k) τ₀ ((Icc a b).erase ℓ) z = (Icc x b).erase x ∧
            botSet c (lo + k) τ₀ ((Icc a b).erase ℓ) z =
              ((Icc a b).erase ℓ) \ ((Icc x b).erase x) := by
        intro ℓ hℓ1 hℓ2 z hVz hSz
        refine topSet_eq_of_lt hSz hVz hτ₀.1 hτ₀.2 hmax (fun i hi => ?_) (fun y hy i hi hiY => ?_)
          (fun γ => (card_cls_le_of_subset (erase_subset _ _) γ).trans (hV γ)) (fun γ => ?_) ?_
        · rw [mem_erase, mem_Icc] at hi ⊢
          exact ⟨by omega, by omega, hi.2.2⟩
        · rw [mem_erase, mem_Icc] at hy hi hiY
          by_contra h
          exact hiY ⟨by omega, by omega, hi.2.2⟩
        · have := card_cls_le_union (c := c) (A := (Icc a b).erase ℓ) (B := (Icc a x).erase ℓ)
            (C := (Icc x b).erase x) (fun i hi => by
              rw [mem_union, mem_erase, mem_erase, mem_Icc, mem_Icc]
              rw [mem_erase, mem_Icc] at hi
              omega) γ
          have := card_cls_le_of_subset (c := c) (erase_subset ℓ (Icc a x)) γ
          have := hU γ
          omega
        · rw [card_erase_of_mem (mem_Icc.2 ⟨le_rfl, hxb⟩), hcardV, Nat.add_sub_cancel]
      have hbotEq : ∀ ℓ, a ≤ ℓ → ℓ ≤ x →
          (Icc a b).erase ℓ \ (Icc x b).erase x = (Icc a x).erase ℓ := fun ℓ h1 h2 => by
        ext i
        simp only [mem_sdiff, mem_erase, mem_Icc]
        omega
      refine ⟨ℓ₁, ℓ₂, h12, mem_Icc.2 ⟨h1.1, by omega⟩, mem_Icc.2 ⟨h2.1, by omega⟩, hc, hbet, ?_⟩
      intro z₁ z₂ hV₁ hS₁ hV₂ hS₂
      refine agree_of_split hτ₀.1 hτ₀.2 hV₁ hS₁ hV₂ hS₂ (hsplit ℓ₁ h1.1 h1.2 z₁ hV₁ hS₁)
        (hsplit ℓ₂ h2.1 h2.2 z₂ hV₂ hS₂) (fun a1 a2 a3 a4 => ?_) (fun a1 a2 a3 a4 =>
          stable_unique w (lo + k - (τ₀ + 1)) (τ₀ + 1) (lo + k) (by omega) _ z₁ z₂ a1 a2 a3 a4)
      rw [hbotEq ℓ₁ h1.1 h1.2] at a1 a2
      rw [hbotEq ℓ₂ h2.1 h2.2] at a3 a4
      exact hagree z₁ z₂ a1 a2 a3 a4
  have hU0 : exc c (Icc a x) nb ≠ 0 → ∃ m, nb < #(cls c (Icc a x) m) := fun h => by
    obtain ⟨m, -, hm⟩ := exists_ne_zero_of_sum_ne_zero h
    exact ⟨m, by omega⟩
  have hV0 : exc c (Icc x b) nt ≠ 0 → ∃ m, nt < #(cls c (Icc x b) m) := fun h => by
    obtain ⟨m, -, hm⟩ := exists_ne_zero_of_sum_ne_zero h
    exact ⟨m, by omega⟩
  rcases lt_trichotomy (exc c (Icc x b) nt) (exc c (Icc a x) nb) with h | h | h
  · obtain ⟨m, hm⟩ := hU0 (by omega)
    exact pair_low hτ₀.1 hτ₀.2 hmax hx hb' hm (Or.inl h)
  · have hpos : exc c (Icc a x) nb ≠ 0 := fun h0 => hcase ⟨h0, by omega⟩
    by_cases hcx : #(cls c (Icc a x) (c x)) ≤ nb
    · obtain ⟨m, hm⟩ := hU0 hpos
      exact pair_low hτ₀.1 hτ₀.2 hmax hx hb' hm (Or.inr ⟨h, hcx⟩)
    · obtain ⟨m, hm⟩ := hV0 (by omega)
      have := hprop' (c x)
      exact pair_high hτ₀.1 hτ₀.2 hmax hx hb' hm (Or.inr ⟨h.symm, by omega⟩)
  · obtain ⟨m, hm⟩ := hV0 (by omega)
    exact pair_high hτ₀.1 hτ₀.2 hmax hx hb' hm (Or.inl h)

/-- The pair rule for the positions `0, …, (r - 1)(d + 1)` and the levels `0, …, d`
(Pór, arXiv:1805.07197, Theorem 9.2). -/
theorem exists_stablePair_range (w : ℕ → ℕ) {d : ℕ}
    (hprop : ∀ m, #(cls c (range ((r - 1) * (d + 1) + 1)) m) ≤ d + 1)
    (hnc : ¬ ColorfulN r d c) :
    ∃ ℓ₁ ℓ₂, StablePairAt c w 0 d (range ((r - 1) * (d + 1) + 1)) ℓ₁ ℓ₂ := by
  have := exists_stablePair (c := c) w d 0 0 (by simpa [Nat.range_succ_eq_Icc_zero] using hprop)
    (by rwa [← colorfulN_iff_colorfulAt])
  simpa [Nat.range_succ_eq_Icc_zero] using this

/-- A pattern for the levels `0, …, t` in the sense of `ValidZ`. -/
theorem vz_iff_validZ {t : ℕ} {E : Finset ℕ} {z : ℕ → Fin r} :
    VZ c 0 t E z ↔ ValidZ c t E z := by
  have h : ∀ m, #{v ∈ range (t + 1) | z v = m} + cnt z t m 0 = t + 1 := fun m => by
    have := card_filter_add_card_filter_not (s := Icc 0 t) (fun v => z v = m)
    rw [Nat.card_Icc, Nat.sub_zero] at this
    unfold cnt
    rw [Nat.range_succ_eq_Icc_zero]
    exact this
  constructor
  · intro hV m
    have := h m
    rw [hV m] at this
    exact this
  · intro hV m
    have := h m
    have := hV m
    omega

end LevelGreedy

end TopComb
