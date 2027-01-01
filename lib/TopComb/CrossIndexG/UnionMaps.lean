module

public import TopComb.CrossIndexG.Basic

/-!
# Maps to `Q_n G` on unions of two invariant subposets

The constructions behind Lemma 3.11 and Theorem 1.4 of arXiv:2605.12909 (V. Bui,
H. R. Daneshpajouh, R. Karasev, *The mapping index through the lens of the cross-index*).

Maps to `Q_n G` defined on a subset `S` of a `G`-poset `P` are recorded by a sign `s : P → G` and a
value `v : P → ℕ` (`IsXMap S s v n`); `xind_le_iff_isXMap` links them to the cross-index of a
`G`-invariant subposet. For `G`-invariant `A`, `B` with maps `(s_A, v_A)` to `Q_n G` on `A` and
`(s_B, v_B)` on `B`:

* `isXMap_union_of_downClosed` (**Lemma 3.11**): if no element of `A ∪ B` outside `A` lies below an
  element of `A`, then `A ∪ B` maps to `Q_{n + m + 1} G` (`B` maps to `Q_m G`).
* `isXMap_union_zero` (the case `xind B = 0` of **Theorem 1.4 (a)**): `A ∪ B` maps to
  `Q_{n + 2} G`. An element of `A` is *low* if it lies above no element of `B`, *high* if it lies
  above one and below none; the elements of `B` and the elements of `A` between two elements of
  `B` are *mid*. Low elements keep `(s_A, v_A)`, high ones get `(s_A, v_A + 2)`, and a mid element
  `x` gets the sign of the elements of `B` below it (well defined, since `xind B = 0`) and the
  least value `midVal x` above the values of the low elements below `x`. This replaces the
  induction over the levels of `A` of the paper's proof.
* `isXMap_union_zero_of_order_two` (the case `xind B = 0` of **Theorem 1.4 (b)**): for a group
  in which any two distinct elements differ by right multiplication with `t`, a variant with
  values up to `n + 1`: a mid element takes the value `midVal x - 1` unless a low element of value
  `midVal x - 1` below it has a different sign, and high elements get `(s_A · t, v_A + 1)`.
* `isXMap_union_of_step`: peeling off the levels of `B` one at a time turns a bound
  `n + c` for `xind B = 0` into `n + c (m + 1)` for maps of `B` to `Q_m G`.
-/

@[expose] public section

namespace TopComb.CrossIndexG

/-! ### Maps to `Q_n G` on a subset -/

section IsXMap

variable {G : Type*} [Group G] {P : Type*} [Preorder P] [MulAction G P]

/-- A `G`-map to `Q_n G` on the subset `S`, given by an equivariant sign `s` and an invariant
value `v ≤ n` such that `x ≤ y` in `S` gives equal signs and values or a smaller value. -/
structure IsXMap (S : Set P) (s : P → G) (v : P → ℕ) (n : ℕ) : Prop where
  sign_smul : ∀ (g : G), ∀ x ∈ S, s (g • x) = g * s x
  val_smul : ∀ (g : G), ∀ x ∈ S, v (g • x) = v x
  val_le : ∀ x ∈ S, v x ≤ n
  mono : ∀ x ∈ S, ∀ y ∈ S, x ≤ y → (s x = s y ∧ v x = v y) ∨ v x < v y

namespace IsXMap

variable {S T : Set P} {s : P → G} {v : P → ℕ} {n m : ℕ}

theorem subset (h : IsXMap T s v n) (hST : S ⊆ T) : IsXMap S s v n :=
  ⟨fun g x hx => h.sign_smul g x (hST hx), fun g x hx => h.val_smul g x (hST hx),
    fun x hx => h.val_le x (hST hx), fun x hx y hy => h.mono x (hST hx) y (hST hy)⟩

theorem le (h : IsXMap S s v n) (hnm : n ≤ m) : IsXMap S s v m :=
  ⟨h.sign_smul, h.val_smul, fun x hx => (h.val_le x hx).trans hnm, h.mono⟩

theorem val_le_val (h : IsXMap S s v n) {x y : P} (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≤ y) :
    v x ≤ v y := by
  rcases h.mono x hx y hy hxy with ⟨_, h'⟩ | h'
  exacts [h'.le, h'.le]

theorem sign_eq_of_val_eq (h : IsXMap S s v n) {x y : P} (hx : x ∈ S) (hy : y ∈ S)
    (hxy : x ≤ y) (hv : v x = v y) : s x = s y := by
  rcases h.mono x hx y hy hxy with ⟨h', _⟩ | h'
  exacts [h', absurd hv h'.ne]

theorem sign_eq_of_zero (h : IsXMap S s v 0) {x y : P} (hx : x ∈ S) (hy : y ∈ S)
    (hxy : x ≤ y) : s x = s y :=
  h.sign_eq_of_val_eq hx hy hxy (by have := h.val_le x hx; have := h.val_le y hy; omega)

/-- The `G`-map on the subposet `↥A` defined by an `IsXMap` on `A`. -/
def toGMap {A : SubMulAction G P} (h : IsXMap (A : Set P) s v n) : GMap G A (Qn G n) :=
  GMap.ofSignVal (fun x => s x) (fun x => ⟨v x, Nat.lt_succ_of_le (h.val_le x x.2)⟩)
    (fun g x => h.sign_smul g x x.2) (fun g x => Fin.ext (h.val_smul g x x.2))
    fun x y hxy => by
      rcases h.mono x x.2 y y.2 hxy with ⟨h1, h2⟩ | h2
      exacts [.inl ⟨h1, Fin.ext h2⟩, .inr h2]

end IsXMap

open Classical in
/-- The sign of a `G`-map on `↥A`, extended by `1` outside `A`. -/
noncomputable def extSign {n : ℕ} (A : SubMulAction G P) (f : GMap G A (Qn G n)) (x : P) : G :=
  if h : x ∈ A then (f ⟨x, h⟩).sign else 1

open Classical in
/-- The value of a `G`-map on `↥A`, extended by `0` outside `A`. -/
noncomputable def extVal {n : ℕ} (A : SubMulAction G P) (f : GMap G A (Qn G n)) (x : P) : ℕ :=
  if h : x ∈ A then ((f ⟨x, h⟩).val : ℕ) else 0

theorem extSign_of_mem {n : ℕ} {A : SubMulAction G P} (f : GMap G A (Qn G n)) {x : P}
    (hx : x ∈ A) : extSign A f x = (f ⟨x, hx⟩).sign := by
  simp [extSign, hx]

theorem extVal_of_mem {n : ℕ} {A : SubMulAction G P} (f : GMap G A (Qn G n)) {x : P}
    (hx : x ∈ A) : extVal A f x = ((f ⟨x, hx⟩).val : ℕ) := by
  simp [extVal, hx]

theorem isXMap_ext {n : ℕ} (A : SubMulAction G P) (f : GMap G A (Qn G n)) :
    IsXMap (A : Set P) (extSign A f) (extVal A f) n := by
  have hs : ∀ (g : G) (x : P) (hx : x ∈ A),
      f ⟨g • x, A.smul_mem g hx⟩ = g • f ⟨x, hx⟩ := fun g x hx => f.map_smul g ⟨x, hx⟩
  refine ⟨fun g x hx => ?_, fun g x hx => ?_, fun x hx => ?_, fun x hx y hy hxy => ?_⟩
  · rw [extSign_of_mem f hx, extSign_of_mem f (A.smul_mem g hx), hs g x hx, Qn.smul_sign]
  · rw [extVal_of_mem f hx, extVal_of_mem f (A.smul_mem g hx), hs g x hx, Qn.smul_val]
  · rw [extVal_of_mem f hx]
    exact Nat.lt_succ_iff.mp (f ⟨x, hx⟩).val.isLt
  · rw [extSign_of_mem f hx, extSign_of_mem f hy, extVal_of_mem f hx, extVal_of_mem f hy]
    rcases Qn.le_iff.mp (f.monotone (show (⟨x, hx⟩ : A) ≤ ⟨y, hy⟩ from hxy)) with h | h
    · exact .inl ⟨by rw [h], by rw [h]⟩
    · exact .inr h

/-- `xind A ≤ n` iff there is a map to `Q_n G` on `A` in the sense of `IsXMap`. -/
theorem xind_le_iff_isXMap (A : SubMulAction G P) {n : ℕ} :
    xind G A ≤ n ↔ ∃ (s : P → G) (v : P → ℕ), IsXMap (A : Set P) s v n := by
  rw [xind_le_iff]
  exact ⟨fun ⟨f⟩ => ⟨_, _, isXMap_ext A f⟩, fun ⟨_, _, h⟩ => ⟨h.toGMap⟩⟩

/-- `xind P ≤ n` iff there is a map to `Q_n G` on all of `P` in the sense of `IsXMap`. -/
theorem xind_le_iff_isXMap_univ {n : ℕ} :
    xind G P ≤ n ↔ ∃ (s : P → G) (v : P → ℕ), IsXMap (Set.univ : Set P) s v n := by
  rw [← xind_top, xind_le_iff_isXMap]
  rfl

end IsXMap

/-! ### Lemma 3.11: a downward-closed part -/

section DownClosed

variable {G : Type*} [Group G] {P : Type*} [Preorder P] [MulAction G P]
  {A B : SubMulAction G P} {sA sB : P → G} {vA vB : P → ℕ} {n m : ℕ}

open Classical in
/-- The map of Lemma 3.11: the map of `A` on `A`, the map of `B` shifted by `n + 1` elsewhere. -/
noncomputable def downSign (A : SubMulAction G P) (sA sB : P → G) (x : P) : G :=
  if x ∈ A then sA x else sB x

open Classical in
/-- The value of the map of Lemma 3.11. -/
noncomputable def downVal (A : SubMulAction G P) (vA vB : P → ℕ) (n : ℕ) (x : P) : ℕ :=
  if x ∈ A then vA x else vB x + n + 1

/-- **Lemma 3.11** (maps): if `A` is downward closed in `A ∪ B`, maps to `Q_n G` on `A` and to
`Q_m G` on `B` give a map to `Q_{n + m + 1} G` on `A ∪ B`. -/
theorem isXMap_union_of_downClosed (hA : IsXMap (A : Set P) sA vA n)
    (hB : IsXMap (B : Set P) sB vB m)
    (hdown : ∀ x ∈ (A : Set P) ∪ B, ∀ y ∈ A, x ≤ y → x ∈ A) :
    IsXMap ((A : Set P) ∪ B) (downSign A sA sB) (downVal A vA vB n) (n + m + 1) := by
  have hmem : ∀ (g : G) (x : P), g • x ∈ A ↔ x ∈ A := fun g x =>
    ⟨fun h => by simpa using A.smul_mem g⁻¹ h, A.smul_mem g⟩
  have hB' : ∀ x ∈ (A : Set P) ∪ B, x ∉ A → x ∈ B := fun x hx hxA => hx.resolve_left hxA
  refine ⟨fun g x hx => ?_, fun g x hx => ?_, fun x hx => ?_, fun x hx y hy hxy => ?_⟩
  · by_cases hxA : x ∈ A
    · simp [downSign, hxA, (hmem g x).mpr hxA, hA.sign_smul g x hxA]
    · simp [downSign, hxA, mt (hmem g x).mp hxA, hB.sign_smul g x (hB' x hx hxA)]
  · by_cases hxA : x ∈ A
    · simp [downVal, hxA, (hmem g x).mpr hxA, hA.val_smul g x hxA]
    · simp [downVal, hxA, mt (hmem g x).mp hxA, hB.val_smul g x (hB' x hx hxA)]
  · by_cases hxA : x ∈ A
    · simp only [downVal, hxA, ite_true]; have := hA.val_le x hxA; omega
    · simp only [downVal, hxA, ite_false]; have := hB.val_le x (hB' x hx hxA); omega
  · by_cases hyA : y ∈ A
    · have hxA := hdown x hx y hyA hxy
      simpa [downSign, downVal, hxA, hyA] using hA.mono x hxA y hyA hxy
    · have hyB := hB' y hy hyA
      by_cases hxA : x ∈ A
      · refine .inr ?_
        simp only [downVal, hxA, hyA, ite_true, ite_false]
        have := hA.val_le x hxA; omega
      · simpa [downSign, downVal, hxA, hyA] using hB.mono x (hB' x hx hxA) y hyB hxy

end DownClosed

/-! ### The case `xind B = 0` of Theorem 1.4 -/

section Zero

variable {G : Type*} [Group G] {P : Type*} [Preorder P] [MulAction G P]
  {A B : SubMulAction G P} {sA sB : P → G} {vA vB : P → ℕ} {n : ℕ}

/-- `x` lies above an element of `B`. -/
def AboveB (B : SubMulAction G P) (x : P) : Prop := ∃ b ∈ B, b ≤ x

/-- `x` lies below an element of `B`. -/
def BelowB (B : SubMulAction G P) (x : P) : Prop := ∃ b ∈ B, x ≤ b

theorem aboveB_of_mem {x : P} (hx : x ∈ B) : AboveB B x := ⟨x, hx, le_rfl⟩

theorem belowB_of_mem {x : P} (hx : x ∈ B) : BelowB B x := ⟨x, hx, le_rfl⟩

theorem AboveB.mono {x y : P} (h : AboveB B x) (hxy : x ≤ y) : AboveB B y :=
  let ⟨b, hb, h⟩ := h; ⟨b, hb, h.trans hxy⟩

theorem BelowB.mono {x y : P} (h : BelowB B y) (hxy : x ≤ y) : BelowB B x :=
  let ⟨b, hb, h⟩ := h; ⟨b, hb, hxy.trans h⟩

/-- The numbers above the values of the low elements of `A` below `x`. -/
def lowBound (A B : SubMulAction G P) (vA : P → ℕ) (x : P) : Set ℕ :=
  {k | ∀ a ∈ A, ¬ AboveB B a → a ≤ x → vA a < k}

/-- The value of a mid element: the least number above the values of the low elements below. -/
noncomputable def midVal (A B : SubMulAction G P) (vA : P → ℕ) (x : P) : ℕ :=
  sInf (lowBound A B vA x)

theorem succ_mem_lowBound (hA : IsXMap (A : Set P) sA vA n) (x : P) :
    n + 1 ∈ lowBound A B vA x := fun a ha _ _ => Nat.lt_succ_of_le (hA.val_le a ha)

theorem midVal_mem (hA : IsXMap (A : Set P) sA vA n) (x : P) :
    midVal A B vA x ∈ lowBound A B vA x :=
  Nat.sInf_mem ⟨_, succ_mem_lowBound hA x⟩

theorem midVal_le_of_mem {x : P} {k : ℕ} (hk : k ∈ lowBound A B vA x) : midVal A B vA x ≤ k :=
  Nat.sInf_le hk

theorem midVal_le (hA : IsXMap (A : Set P) sA vA n) (x : P) : midVal A B vA x ≤ n + 1 :=
  midVal_le_of_mem (succ_mem_lowBound hA x)

theorem midVal_mono (hA : IsXMap (A : Set P) sA vA n) {x y : P} (hxy : x ≤ y) :
    midVal A B vA x ≤ midVal A B vA y :=
  midVal_le_of_mem fun a ha hlow hax => midVal_mem hA y a ha hlow (hax.trans hxy)

theorem lt_midVal (hA : IsXMap (A : Set P) sA vA n) {a x : P} (ha : a ∈ A)
    (hlow : ¬ AboveB B a) (hax : a ≤ x) : vA a < midVal A B vA x :=
  midVal_mem hA x a ha hlow hax

open Classical in
/-- The sign of a mid element: the sign of a chosen element of `B` below it. -/
noncomputable def midSign (B : SubMulAction G P) (sB : P → G) (x : P) : G :=
  if h : AboveB B x then sB h.choose else 1

theorem midSign_eq (hB : IsXMap (B : Set P) sB vB 0) {x b : P} (hx : BelowB B x) (hb : b ∈ B)
    (hbx : b ≤ x) : midSign B sB x = sB b := by
  have hab : AboveB B x := ⟨b, hb, hbx⟩
  obtain ⟨b', hb', hxb'⟩ := hx
  rw [midSign, dite_eq_left hab]
  obtain ⟨hc, hcx⟩ := hab.choose_spec
  rw [hB.sign_eq_of_zero hc hb' (hcx.trans hxb'), hB.sign_eq_of_zero hb hb' (hbx.trans hxb')]

/-- Elements of `A ∪ B` above no element of `B` lie in `A`. -/
theorem mem_A_of_not_aboveB {x : P} (hx : x ∈ (A : Set P) ∪ B) (h : ¬ AboveB B x) : x ∈ A :=
  hx.resolve_right fun hB => h (aboveB_of_mem hB)

/-- Elements of `A ∪ B` below no element of `B` lie in `A`. -/
theorem mem_A_of_not_belowB {x : P} (hx : x ∈ (A : Set P) ∪ B) (h : ¬ BelowB B x) : x ∈ A :=
  hx.resolve_right fun hB => h (belowB_of_mem hB)

open Classical in
/-- The sign of the map of `A ∪ B` to `Q_{n+2} G`. -/
noncomputable def unionSign (B : SubMulAction G P) (sA sB : P → G) (x : P) : G :=
  if AboveB B x ∧ BelowB B x then midSign B sB x else sA x

open Classical in
/-- The value of the map of `A ∪ B` to `Q_{n+2} G`: low `v_A`, mid `midVal`, high `v_A + 2`. -/
noncomputable def unionVal (A B : SubMulAction G P) (vA : P → ℕ) (x : P) : ℕ :=
  if ¬ AboveB B x then vA x else if BelowB B x then midVal A B vA x else vA x + 2

/-- The low elements of value `midVal x - 1` below `x` do not all have the sign of `x`. -/
def Incoherent (A B : SubMulAction G P) (sA sB : P → G) (vA : P → ℕ) (x : P) : Prop :=
  ∃ a ∈ A, ¬ AboveB B a ∧ a ≤ x ∧ vA a + 1 = midVal A B vA x ∧ sA a ≠ midSign B sB x

open Classical in
/-- The sign of the map of `A ∪ B` to `Q_{n+1} G` for groups of order two. -/
noncomputable def unionSign₂ (B : SubMulAction G P) (sA sB : P → G) (t : G) (x : P) : G :=
  if AboveB B x ∧ BelowB B x then midSign B sB x else if AboveB B x then sA x * t else sA x

open Classical in
/-- The value of the map of `A ∪ B` to `Q_{n+1} G` for groups of order two. -/
noncomputable def unionVal₂ (A B : SubMulAction G P) (sA sB : P → G) (vA : P → ℕ) (x : P) : ℕ :=
  if ¬ AboveB B x then vA x
  else if BelowB B x then
    (if Incoherent A B sA sB vA x then midVal A B vA x else midVal A B vA x - 1)
  else vA x + 1

section Cases

variable {x : P}

theorem unionSign_mid (h1 : AboveB B x) (h2 : BelowB B x) :
    unionSign B sA sB x = midSign B sB x := by simp [unionSign, h1, h2]

theorem unionSign_not_mid (h : ¬ (AboveB B x ∧ BelowB B x)) : unionSign B sA sB x = sA x := by
  simp only [unionSign]; exact ite_eq_right h

theorem unionVal_low (h : ¬ AboveB B x) : unionVal A B vA x = vA x := by simp [unionVal, h]

theorem unionVal_mid (h1 : AboveB B x) (h2 : BelowB B x) :
    unionVal A B vA x = midVal A B vA x := by simp [unionVal, h1, h2]

theorem unionVal_high (h1 : AboveB B x) (h2 : ¬ BelowB B x) :
    unionVal A B vA x = vA x + 2 := by simp [unionVal, h1, h2]

theorem unionSign₂_mid {t : G} (h1 : AboveB B x) (h2 : BelowB B x) :
    unionSign₂ B sA sB t x = midSign B sB x := by simp [unionSign₂, h1, h2]

theorem unionSign₂_high {t : G} (h1 : AboveB B x) (h2 : ¬ BelowB B x) :
    unionSign₂ B sA sB t x = sA x * t := by simp [unionSign₂, h1, h2]

theorem unionSign₂_low {t : G} (h : ¬ AboveB B x) : unionSign₂ B sA sB t x = sA x := by
  simp [unionSign₂, h]

theorem unionVal₂_low (h : ¬ AboveB B x) : unionVal₂ A B sA sB vA x = vA x := by
  simp [unionVal₂, h]

theorem unionVal₂_inc (h1 : AboveB B x) (h2 : BelowB B x) (h : Incoherent A B sA sB vA x) :
    unionVal₂ A B sA sB vA x = midVal A B vA x := by simp [unionVal₂, h1, h2, h]

theorem unionVal₂_coh (h1 : AboveB B x) (h2 : BelowB B x) (h : ¬ Incoherent A B sA sB vA x) :
    unionVal₂ A B sA sB vA x = midVal A B vA x - 1 := by simp [unionVal₂, h1, h2, h]

theorem unionVal₂_high (h1 : AboveB B x) (h2 : ¬ BelowB B x) :
    unionVal₂ A B sA sB vA x = vA x + 1 := by simp [unionVal₂, h1, h2]

end Cases

variable [CovariantClass G P (· • ·) (· ≤ ·)]

theorem aboveB_smul_iff (g : G) {x : P} : AboveB B (g • x) ↔ AboveB B x := by
  constructor
  · rintro ⟨b, hb, h⟩
    exact ⟨g⁻¹ • b, B.smul_mem _ hb, by simpa using gsmul_le_gsmul g⁻¹ h⟩
  · rintro ⟨b, hb, h⟩
    exact ⟨g • b, B.smul_mem _ hb, gsmul_le_gsmul g h⟩

theorem belowB_smul_iff (g : G) {x : P} : BelowB B (g • x) ↔ BelowB B x := by
  constructor
  · rintro ⟨b, hb, h⟩
    exact ⟨g⁻¹ • b, B.smul_mem _ hb, by simpa using gsmul_le_gsmul g⁻¹ h⟩
  · rintro ⟨b, hb, h⟩
    exact ⟨g • b, B.smul_mem _ hb, gsmul_le_gsmul g h⟩

theorem midVal_smul (hA : IsXMap (A : Set P) sA vA n) (g : G) (x : P) :
    midVal A B vA (g • x) = midVal A B vA x := by
  unfold midVal
  congr 1
  ext k
  constructor
  · intro h a ha hlow hax
    have := h (g • a) (A.smul_mem g ha) (by rwa [aboveB_smul_iff]) (gsmul_le_gsmul g hax)
    rwa [hA.val_smul g a ha] at this
  · intro h a ha hlow hax
    have ha' : g⁻¹ • a ∈ A := A.smul_mem _ ha
    have := h (g⁻¹ • a) ha' (by rwa [aboveB_smul_iff]) (by simpa using gsmul_le_gsmul g⁻¹ hax)
    rwa [← hA.val_smul g _ ha', smul_inv_smul] at this

theorem midSign_smul (hB : IsXMap (B : Set P) sB vB 0) (g : G) {x : P} (hab : AboveB B x)
    (hbe : BelowB B x) : midSign B sB (g • x) = g * midSign B sB x := by
  obtain ⟨b, hb, hbx⟩ := hab
  rw [midSign_eq hB hbe hb hbx, midSign_eq hB ((belowB_smul_iff g).mpr hbe) (B.smul_mem g hb)
    (gsmul_le_gsmul g hbx), hB.sign_smul g b hb]

/-- **Theorem 1.4 (a)** for `xind B = 0` (maps): a map to `Q_n G` on `A` and one to `Q_0 G` on `B`
give a map to `Q_{n+2} G` on `A ∪ B`, for every group. -/
theorem isXMap_union_zero (hA : IsXMap (A : Set P) sA vA n) (hB : IsXMap (B : Set P) sB vB 0) :
    IsXMap ((A : Set P) ∪ B) (unionSign B sA sB) (unionVal A B vA) (n + 2) := by
  refine ⟨fun g x hx => ?_, fun g x hx => ?_, fun x hx => ?_, fun x hx y hy hxy => ?_⟩
  · by_cases h : AboveB B x ∧ BelowB B x
    · rw [unionSign_mid h.1 h.2, unionSign_mid ((aboveB_smul_iff g).mpr h.1)
        ((belowB_smul_iff g).mpr h.2)]
      exact midSign_smul hB g h.1 h.2
    · have h' : ¬ (AboveB B (g • x) ∧ BelowB B (g • x)) := by
        rwa [aboveB_smul_iff, belowB_smul_iff]
      have hxA : x ∈ A := by
        by_cases ha : AboveB B x
        · exact mem_A_of_not_belowB hx fun hb => h ⟨ha, hb⟩
        · exact mem_A_of_not_aboveB hx ha
      rw [unionSign_not_mid h, unionSign_not_mid h']
      exact hA.sign_smul g x hxA
  · by_cases h1 : AboveB B x
    · have h1' := (aboveB_smul_iff (B := B) g).mpr h1
      by_cases h2 : BelowB B x
      · rw [unionVal_mid h1 h2, unionVal_mid h1' ((belowB_smul_iff g).mpr h2)]
        exact midVal_smul hA g x
      · rw [unionVal_high h1 h2, unionVal_high h1' (by rwa [belowB_smul_iff]),
          hA.val_smul g x (mem_A_of_not_belowB hx h2)]
    · rw [unionVal_low h1, unionVal_low (by rwa [aboveB_smul_iff]),
        hA.val_smul g x (mem_A_of_not_aboveB hx h1)]
  · by_cases h1 : AboveB B x
    · by_cases h2 : BelowB B x
      · rw [unionVal_mid h1 h2]; have := midVal_le (B := B) hA x; omega
      · rw [unionVal_high h1 h2]; have := hA.val_le x (mem_A_of_not_belowB hx h2); omega
    · rw [unionVal_low h1]; have := hA.val_le x (mem_A_of_not_aboveB hx h1); omega
  · by_cases hax : AboveB B x
    · have hay : AboveB B y := hax.mono hxy
      by_cases hby : BelowB B y
      · have hbx : BelowB B x := hby.mono hxy
        -- mid, mid
        rw [unionSign_mid hax hbx, unionSign_mid hay hby, unionVal_mid hax hbx,
          unionVal_mid hay hby]
        rcases (midVal_mono hA hxy).lt_or_eq with h | h
        · exact .inr h
        · obtain ⟨b, hb, hbx'⟩ := hax
          exact .inl ⟨by rw [midSign_eq hB hbx hb hbx', midSign_eq hB hby hb (hbx'.trans hxy)], h⟩
      · have hyA := mem_A_of_not_belowB hy hby
        rw [unionSign_not_mid (fun h => hby h.2), unionVal_high hay hby]
        by_cases hbx : BelowB B x
        · -- mid, high
          rw [unionVal_mid hax hbx]
          refine .inr (Nat.lt_of_le_of_lt (midVal_le_of_mem fun a ha _ hal => ?_)
            (Nat.lt_succ_self _))
          exact Nat.lt_succ_of_le (hA.val_le_val ha hyA (hal.trans hxy))
        · -- high, high
          have hxA := mem_A_of_not_belowB hx hbx
          rw [unionSign_not_mid (fun h => hbx h.2), unionVal_high hax hbx]
          rcases hA.mono x hxA y hyA hxy with ⟨h1, h2⟩ | h
          · exact .inl ⟨h1, by rw [h2]⟩
          · exact .inr (by omega)
    · have hxA := mem_A_of_not_aboveB hx hax
      rw [unionSign_not_mid (fun h => hax h.1), unionVal_low hax]
      by_cases hay : AboveB B y
      · by_cases hby : BelowB B y
        · -- low, mid
          rw [unionVal_mid hay hby]
          exact .inr (lt_midVal hA hxA hax hxy)
        · -- low, high
          have hyA := mem_A_of_not_belowB hy hby
          rw [unionVal_high hay hby]
          exact .inr (by have := hA.val_le_val hxA hyA hxy; omega)
      · -- low, low
        have hyA := mem_A_of_not_aboveB hy hay
        rw [unionSign_not_mid (fun h => hay h.1), unionVal_low hay]
        exact hA.mono x hxA y hyA hxy

theorem incoherent_smul_iff (hA : IsXMap (A : Set P) sA vA n) (hB : IsXMap (B : Set P) sB vB 0)
    (g : G) {x : P} (hab : AboveB B x) (hbe : BelowB B x) :
    Incoherent A B sA sB vA (g • x) ↔ Incoherent A B sA sB vA x := by
  unfold Incoherent
  rw [midVal_smul hA, midSign_smul hB g hab hbe]
  constructor
  · rintro ⟨a, ha, hlow, hax, hv, hs⟩
    have ha' : g⁻¹ • a ∈ A := A.smul_mem _ ha
    refine ⟨g⁻¹ • a, ha', by rwa [aboveB_smul_iff], by simpa using gsmul_le_gsmul g⁻¹ hax,
      by rwa [hA.val_smul _ _ ha], fun h => hs ?_⟩
    rw [hA.sign_smul _ _ ha] at h
    rw [← h, mul_inv_cancel_left]
  · rintro ⟨a, ha, hlow, hax, hv, hs⟩
    refine ⟨g • a, A.smul_mem g ha, by rwa [aboveB_smul_iff], gsmul_le_gsmul g hax,
      by rwa [hA.val_smul _ _ ha], fun h => hs ?_⟩
    rw [hA.sign_smul _ _ ha] at h
    exact mul_left_cancel h

/-- **Theorem 1.4 (b)** for `xind B = 0` (maps): if any two distinct elements of `G` differ by
right multiplication with `t` (as in a group of order two), a map to `Q_n G` on `A` and one to
`Q_0 G` on `B` give a map to `Q_{n+1} G` on `A ∪ B`. -/
theorem isXMap_union_zero_of_order_two {t : G} (ht : ∀ u w : G, u ≠ w → u = w * t)
    (hA : IsXMap (A : Set P) sA vA n) (hB : IsXMap (B : Set P) sB vB 0) :
    IsXMap ((A : Set P) ∪ B) (unionSign₂ B sA sB t) (unionVal₂ A B sA sB vA) (n + 1) := by
  refine ⟨fun g x hx => ?_, fun g x hx => ?_, fun x hx => ?_, fun x hx y hy hxy => ?_⟩
  · by_cases h1 : AboveB B x
    · have h1' := (aboveB_smul_iff (B := B) g).mpr h1
      by_cases h2 : BelowB B x
      · rw [unionSign₂_mid h1 h2, unionSign₂_mid h1' ((belowB_smul_iff g).mpr h2)]
        exact midSign_smul hB g h1 h2
      · rw [unionSign₂_high h1 h2, unionSign₂_high h1' (by rwa [belowB_smul_iff]),
          hA.sign_smul g x (mem_A_of_not_belowB hx h2), mul_assoc]
    · rw [unionSign₂_low h1, unionSign₂_low (by rwa [aboveB_smul_iff]),
        hA.sign_smul g x (mem_A_of_not_aboveB hx h1)]
  · by_cases h1 : AboveB B x
    · have h1' := (aboveB_smul_iff (B := B) g).mpr h1
      by_cases h2 : BelowB B x
      · have h2' := (belowB_smul_iff (B := B) g).mpr h2
        have hi := incoherent_smul_iff hA hB g h1 h2
        by_cases h3 : Incoherent A B sA sB vA x
        · rw [unionVal₂_inc h1 h2 h3, unionVal₂_inc h1' h2' (hi.mpr h3), midVal_smul hA]
        · rw [unionVal₂_coh h1 h2 h3, unionVal₂_coh h1' h2' (mt hi.mp h3), midVal_smul hA]
      · rw [unionVal₂_high h1 h2, unionVal₂_high h1' (by rwa [belowB_smul_iff]),
          hA.val_smul g x (mem_A_of_not_belowB hx h2)]
    · rw [unionVal₂_low h1, unionVal₂_low (by rwa [aboveB_smul_iff]),
        hA.val_smul g x (mem_A_of_not_aboveB hx h1)]
  · by_cases h1 : AboveB B x
    · by_cases h2 : BelowB B x
      · have := midVal_le (B := B) hA x
        by_cases h3 : Incoherent A B sA sB vA x
        · rw [unionVal₂_inc h1 h2 h3]; exact this
        · rw [unionVal₂_coh h1 h2 h3]; omega
      · rw [unionVal₂_high h1 h2]; have := hA.val_le x (mem_A_of_not_belowB hx h2); omega
    · rw [unionVal₂_low h1]; have := hA.val_le x (mem_A_of_not_aboveB hx h1); omega
  · by_cases hax : AboveB B x
    · have hay : AboveB B y := hax.mono hxy
      by_cases hby : BelowB B y
      · have hbx : BelowB B x := hby.mono hxy
        -- mid, mid
        have hs : midSign B sB x = midSign B sB y := by
          obtain ⟨b, hb, hbx'⟩ := hax
          rw [midSign_eq hB hbx hb hbx', midSign_eq hB hby hb (hbx'.trans hxy)]
        rw [unionSign₂_mid hax hbx, unionSign₂_mid hay hby]
        have hle : unionVal₂ A B sA sB vA x ≤ unionVal₂ A B sA sB vA y := by
          have hm := midVal_mono (B := B) hA hxy
          by_cases hix : Incoherent A B sA sB vA x
          · have hiy : Incoherent A B sA sB vA y ∨ midVal A B vA x < midVal A B vA y := by
              rcases hm.lt_or_eq with hm | hm
              · exact .inr hm
              · obtain ⟨a, ha, hlow, hax', hv, hsa⟩ := hix
                exact .inl ⟨a, ha, hlow, hax'.trans hxy, hv.trans hm, hs ▸ hsa⟩
            rw [unionVal₂_inc hax hbx hix]
            by_cases hiy' : Incoherent A B sA sB vA y
            · rw [unionVal₂_inc hay hby hiy']; exact hm
            · rw [unionVal₂_coh hay hby hiy']
              rcases hiy with hiy | hiy
              · exact absurd hiy hiy'
              · omega
          · rw [unionVal₂_coh hax hbx hix]
            by_cases hiy' : Incoherent A B sA sB vA y
            · rw [unionVal₂_inc hay hby hiy']; omega
            · rw [unionVal₂_coh hay hby hiy']; omega
        rcases hle.lt_or_eq with h | h
        · exact .inr h
        · exact .inl ⟨hs, h⟩
      · have hyA := mem_A_of_not_belowB hy hby
        rw [unionSign₂_high hay hby, unionVal₂_high hay hby]
        by_cases hbx : BelowB B x
        · -- mid, high
          rw [unionSign₂_mid hax hbx]
          have hm : midVal A B vA x ≤ vA y + 1 :=
            midVal_le_of_mem fun a ha _ hal =>
              Nat.lt_succ_of_le (hA.val_le_val ha hyA (hal.trans hxy))
          by_cases hix : Incoherent A B sA sB vA x
          · rw [unionVal₂_inc hax hbx hix]
            rcases hm.lt_or_eq with hm | hm
            · exact .inr hm
            · refine .inl ⟨?_, hm⟩
              obtain ⟨a, ha, _, hax', hv, hsa⟩ := hix
              have hva : vA a = vA y := by omega
              have hsy : sA a = sA y := hA.sign_eq_of_val_eq ha hyA (hax'.trans hxy) hva
              exact ht _ _ (fun h => hsa (hsy.trans h.symm))
          · rw [unionVal₂_coh hax hbx hix]
            exact .inr (by omega)
        · -- high, high
          have hxA := mem_A_of_not_belowB hx hbx
          rw [unionSign₂_high hax hbx, unionVal₂_high hax hbx]
          rcases hA.mono x hxA y hyA hxy with ⟨h1, h2⟩ | h
          · exact .inl ⟨by rw [h1], by rw [h2]⟩
          · exact .inr (by omega)
    · have hxA := mem_A_of_not_aboveB hx hax
      rw [unionSign₂_low hax, unionVal₂_low hax]
      by_cases hay : AboveB B y
      · by_cases hby : BelowB B y
        · -- low, mid
          rw [unionSign₂_mid hay hby]
          have hlt := lt_midVal hA hxA hax hxy (B := B)
          by_cases hiy : Incoherent A B sA sB vA y
          · rw [unionVal₂_inc hay hby hiy]; exact .inr hlt
          · rw [unionVal₂_coh hay hby hiy]
            rcases (Nat.le_sub_one_of_lt hlt).lt_or_eq with h | h
            · exact .inr h
            · refine .inl ⟨?_, h⟩
              by_contra hs
              exact hiy ⟨x, hxA, hax, hxy, by omega, hs⟩
        · -- low, high
          have hyA := mem_A_of_not_belowB hy hby
          rw [unionVal₂_high hay hby]
          exact .inr (by have := hA.val_le_val hxA hyA hxy; omega)
      · -- low, low
        have hyA := mem_A_of_not_aboveB hy hay
        rw [unionSign₂_low hay, unionVal₂_low hay]
        exact hA.mono x hxA y hyA hxy

end Zero

/-! ### Peeling off the levels of `B` -/

section Peel

variable {G : Type*} [Group G] {P : Type*} [Preorder P] [MulAction G P]
  {B : SubMulAction G P} {sB : P → G} {vB : P → ℕ} {m : ℕ}

/-- The elements of `B` of value at most `j`, a `G`-invariant subposet. -/
def levelLE (hB : IsXMap (B : Set P) sB vB m) (j : ℕ) : SubMulAction G P where
  carrier := {x | x ∈ B ∧ vB x ≤ j}
  smul_mem' g x hx := ⟨B.smul_mem g hx.1, by rw [hB.val_smul g x hx.1]; exact hx.2⟩

/-- The elements of `B` of value `j`, a `G`-invariant subposet. -/
def levelEq (hB : IsXMap (B : Set P) sB vB m) (j : ℕ) : SubMulAction G P where
  carrier := {x | x ∈ B ∧ vB x = j}
  smul_mem' g x hx := ⟨B.smul_mem g hx.1, by rw [hB.val_smul g x hx.1]; exact hx.2⟩

theorem isXMap_levelEq (hB : IsXMap (B : Set P) sB vB m) (j : ℕ) :
    IsXMap (levelEq hB j : Set P) sB (fun _ => 0) 0 :=
  ⟨fun g x hx => hB.sign_smul g x hx.1, fun _ _ _ => rfl, fun _ _ => le_rfl,
    fun _ hx _ hy hxy => .inl ⟨hB.sign_eq_of_val_eq hx.1 hy.1 hxy (hx.2.trans hy.2.symm), rfl⟩⟩

/-- **Peeling the levels of `B`**: if a map on `A'` to `Q_k G` and one on `B'` to `Q_0 G` always
give a map to `Q_{k + c} G` on `A' ∪ B'`, then maps to `Q_n G` on `A` and to `Q_m G` on `B`
give a map to `Q_{n + c (m + 1)} G` on `A ∪ B`. -/
theorem isXMap_union_of_step (c : ℕ)
    (step : ∀ (A' B' : SubMulAction G P) (sA' sB' : P → G) (vA' vB' : P → ℕ) (k : ℕ),
      IsXMap (A' : Set P) sA' vA' k → IsXMap (B' : Set P) sB' vB' 0 →
        ∃ (s : P → G) (v : P → ℕ), IsXMap ((A' : Set P) ∪ B') s v (k + c))
    {A : SubMulAction G P} {sA : P → G} {vA : P → ℕ} {n : ℕ}
    (hA : IsXMap (A : Set P) sA vA n) (hB : IsXMap (B : Set P) sB vB m) :
    ∃ (s : P → G) (v : P → ℕ), IsXMap ((A : Set P) ∪ B) s v (n + c * (m + 1)) := by
  have key : ∀ j : ℕ, ∃ (s : P → G) (v : P → ℕ),
      IsXMap ((A : Set P) ∪ levelLE hB j) s v (n + c * (j + 1)) := by
    intro j
    induction j with
    | zero =>
      obtain ⟨s, v, h⟩ := step A (levelEq hB 0) sA sB vA _ n hA (isXMap_levelEq hB 0)
      refine ⟨s, v, (h.subset ?_).le (by omega)⟩
      rintro x (hx | ⟨hx, hx'⟩)
      exacts [.inl hx, .inr ⟨hx, Nat.le_zero.mp hx'⟩]
    | succ j ih =>
      obtain ⟨s, v, h⟩ := ih
      obtain ⟨s', v', h'⟩ := step (A ⊔ levelLE hB j) (levelEq hB (j + 1)) s sB v _ _ h
        (isXMap_levelEq hB (j + 1))
      refine ⟨s', v', (h'.subset ?_).le (by rw [Nat.mul_succ c (j + 1)]; omega)⟩
      rintro x (hx | ⟨hx, hx'⟩)
      · exact .inl (.inl hx)
      · rcases Nat.lt_or_eq_of_le hx' with hlt | heq
        · exact .inl (.inr ⟨hx, Nat.lt_succ_iff.mp hlt⟩)
        · exact .inr ⟨hx, heq⟩
  obtain ⟨s, v, h⟩ := key m
  refine ⟨s, v, h.subset ?_⟩
  rintro x (hx | hx)
  exacts [.inl hx, .inr ⟨hx, hB.val_le x hx⟩]

end Peel

end TopComb.CrossIndexG
