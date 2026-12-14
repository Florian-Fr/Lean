module

public import SignRank.MainLemma
public import TopologicalFLM.MaxSupport
public import TopComb.Index.Invariants

@[expose] public section

/-!
# VC dimension, crosspolytopes in the sign complex, and the coindex

* `omegaDiamond F s` (Definition 25 of arXiv:2604.01510): the largest `k` such that the free
  ℤ/2-precomplex with faces `F` and vertex involution `s` contains a copy of `∂◇_k`, an injective
  equivariant vertex map `Label (Fin k) → V` taking every transversal `{1^±, …, k^±}` to a face.
* `AntiShattered A T`: every sign pattern on `T` or its negative is the restriction of a row,
  and `omegaDiamond_faces`: `ω_◇(S(A))` is the largest size of an antipodally shattered set.
* `theorem_26`: `ω_◇(S(A)) ≤ 2 VC(A) + 1`, `VC(A) ≤ ω_◇(S(A))` and `ω_◇(S(A)) ≤ coind(S(A)) + 1`;
  `theorem_26_even`: the printed `ω_◇(S(A))/2 ≤ VC(A)` for even `ω_◇(S(A))`.
* `proposition_6`: `VC(A) − 1 ≤ coind(S(A))`.
* `chain_3`, `chain_3_index`: the chain `VC(A) − 1 ≤ coind(S(A)) ≤ ind(S(A)) ≤ rank^±(A) − 1`.
-/

noncomputable section
open Set Finset
open scoped RealInnerProductSpace

namespace SignRank
open TopComb TopologicalFLM Signed Examples

variable {I J : Type*}

@[simp] theorem base_signed (c : Bool) (j : J) : base (signed c j) = j := by
  cases c <;> rfl

theorem sgn_signed (c : Bool) (j : J) : sgn (signed c j) = if c then 1 else -1 := by
  cases c <;> rfl

/-- A signed row hits `j^c` iff the entry has the sign of `c` times the sign of the row. -/
theorem hit_signed (A : I → J → ℝ) (a : Label I) (c : Bool) (j : J) :
    Sign.hit A a (signed c j) ↔ A (base a) j = sgn a * (if c then 1 else -1) := by
  rw [hit_iff, base_signed, sgn_signed]

/-! ### Definition 25 -/

open Classical in
/-- The image `{φ(1^{c 1}), …, φ(k^{c k})}` of a transversal of `∂◇_k`. -/
def transversal {V : Type*} {k : ℕ} (φ : Label (Fin k) → V) (c : Fin k → Bool) : Finset V :=
  Finset.univ.image fun i => φ (signed (c i) i)

theorem mem_transversal {V : Type*} {k : ℕ} {φ : Label (Fin k) → V} {c : Fin k → Bool} {v : V} :
    v ∈ transversal φ c ↔ ∃ i, φ (signed (c i) i) = v := by
  simp only [transversal, Finset.mem_image, Finset.mem_univ, true_and]

/-- A copy of the boundary of the crosspolytope `∂◇_k` as a free ℤ/2-subcomplex of the
precomplex with faces `F` and vertex involution `s`: an injective equivariant map
`Label (Fin k) → V` taking every transversal `{1^{c 1}, …, k^{c k}}` to a face. -/
def HasCrossCopy {V : Type*} (F : Set (Finset V)) (s : V → V) (k : ℕ) : Prop :=
  ∃ φ : Label (Fin k) → V, Function.Injective φ ∧ (∀ x, φ (flip _ x) = s (φ x)) ∧
    ∀ c : Fin k → Bool, transversal φ c ∈ F

/-- **Definition 25** of arXiv:2604.01510: `ω_◇(K)`, the largest `k` such that the free
ℤ/2-complex `K` (faces `F`, vertex involution `s`) has a copy of `∂◇_k` as a free ℤ/2-subcomplex.
For a simplicial complex with a free simplicial involution `t` this is
`omegaDiamond K.faces t.s`. -/
def omegaDiamond {V : Type*} (F : Set (Finset V)) (s : V → V) : ℕ :=
  sSup {k | HasCrossCopy F s k}

/-- `T` is antipodally shattered: every sign pattern on `T` or its negative is the restriction of
a row of `A`; equivalently, `∂◇_T` is a subcomplex of `S(A)`. -/
def AntiShattered (A : I → J → ℝ) (T : Finset J) : Prop :=
  ∀ s : J → Bool, ∃ a : Label I, ∀ j ∈ T, Sign.hit A a (signed (s j) j)

theorem AntiShattered.mono {A : I → J → ℝ} {S T : Finset J} (h : AntiShattered A T)
    (hST : S ⊆ T) : AntiShattered A S := fun s => by
  obtain ⟨a, ha⟩ := h s
  exact ⟨a, fun j hj => ha j (hST hj)⟩

theorem antiShattered_of_shattered {A : I → J → ℝ} {T : Finset J} (h : Sign.Shattered A T) :
    AntiShattered A T := fun s => by
  obtain ⟨i, hi⟩ := h s
  refine ⟨.inl i, fun j hj => (hit_signed A _ _ _).mpr ?_⟩
  change A i j = 1 * _
  rw [one_mul]
  exact hi j hj

/-- The image of a transversal under a copy of `∂◇_k` in `S(A)`. -/
theorem image_signed {k : ℕ} (φ : Label (Fin k) → Label J)
    (hφ : ∀ x, φ (flip _ x) = flip J (φ x)) (c : Bool) (i : Fin k) :
    φ (signed c i) = signed (c == (φ (.inl i)).isLeft) (base (φ (.inl i))) := by
  have key (y : Label J) :
      signed y.isLeft (base y) = y ∧ signed (!y.isLeft) (base y) = flip J y := by
    cases y <;> exact ⟨rfl, rfl⟩
  cases c
  · rw [signed_false, Bool.false_beq, (key _).2]
    exact hφ (.inl i)
  · rw [signed_true, Bool.true_beq, (key _).1]

variable [Fintype J]

omit [Fintype J] in
/-- A copy of `∂◇_k` in `S(A)` gives an antipodally shattered set of `k` columns. -/
theorem exists_antiShattered_of_hasCrossCopy {A : I → J → ℝ} {k : ℕ}
    (h : HasCrossCopy (faces A).faces (flip J) k) :
    ∃ T : Finset J, AntiShattered A T ∧ T.card = k := by
  classical
  obtain ⟨φ, hinj, hφ, hface⟩ := h
  let w : Fin k → J := fun i => base (φ (.inl i))
  let o : Fin k → Bool := fun i => (φ (.inl i)).isLeft
  have himg (c : Bool) (i : Fin k) : φ (signed c i) = signed (c == o i) (w i) :=
    image_signed φ hφ c i
  have hw : Function.Injective w := by
    intro i i' he
    have h1 : φ (.inl i) = signed (o i) (w i) := by
      simpa using himg true i
    have h2 : φ (.inl i') = signed (o i') (w i) := by
      simpa [he] using himg true i'
    by_cases ho : o i = o i'
    · exact Sum.inl_injective (hinj (h1.trans (ho ▸ h2.symm)))
    · have h3 : φ (.inr i) = signed (o i') (w i) := by
        have := himg false i
        rw [signed_false] at this
        have hb : (false == o i) = o i' := by
          revert ho; cases o i <;> cases o i' <;> decide
        rw [this, hb]
      exact absurd (hinj (h3.trans h2.symm)) (by simp)
  refine ⟨Finset.univ.image w, fun s => ?_, by rw [Finset.card_image_of_injective _ hw,
    card_univ, Fintype.card_fin]⟩
  obtain ⟨-, a, ha⟩ := hface fun i => s (w i) == o i
  refine ⟨a, fun j hj => ?_⟩
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hj
  have := ha _ (mem_transversal.mpr ⟨i, rfl⟩)
  rw [himg] at this
  convert this using 2
  cases s (w i) <;> cases o i <;> rfl

omit [Fintype J] in
/-- An antipodally shattered set of `k ≥ 1` columns gives a copy of `∂◇_k` in `S(A)`. -/
theorem hasCrossCopy_of_antiShattered {A : I → J → ℝ} {T : Finset J} (h : AntiShattered A T)
    (hT : T.Nonempty) : HasCrossCopy (faces A).faces (flip J) T.card := by
  classical
  let e : Fin T.card ≃ T := T.equivFin.symm
  let φ : Label (Fin T.card) → Label J := Sum.map (fun i => (e i).val) (fun i => (e i).val)
  have he : Function.Injective fun i => (e i).val := Subtype.val_injective.comp e.injective
  refine ⟨φ, Sum.map_injective.mpr ⟨he, he⟩, fun x => by cases x <;> rfl, fun c => ?_⟩
  obtain ⟨a, ha⟩ := h fun j => if hj : j ∈ T then c (e.symm ⟨j, hj⟩) else true
  refine ⟨⟨_, mem_transversal.mpr ⟨⟨0, hT.card_pos⟩, rfl⟩⟩, a, fun y hy => ?_⟩
  obtain ⟨i, rfl⟩ := mem_transversal.mp hy
  have := ha (e i).val (e i).property
  simp only [Subtype.coe_eta, Equiv.symm_apply_apply, (e i).property, dite_true] at this
  convert this using 1
  cases c i <;> rfl

/-- `ω_◇(S(A))` is the largest size of an antipodally shattered set of columns, the dual sign
rank of Alon, Moran and Yehudayoff. -/
theorem omegaDiamond_faces (A : I → J → ℝ) :
    omegaDiamond (faces A).faces (flip J) = Sign.dimension (AntiShattered A) := by
  classical
  have hbdd : BddAbove {k | HasCrossCopy (faces A).faces (flip J) k} := by
    refine ⟨Fintype.card J, fun k hk => ?_⟩
    obtain ⟨T, -, rfl⟩ := exists_antiShattered_of_hasCrossCopy (A := A) hk
    exact card_le_univ T
  refine le_antisymm (csSup_le' fun k hk => ?_) ?_
  · obtain ⟨T, hT, rfl⟩ := exists_antiShattered_of_hasCrossCopy (A := A) hk
    exact Sign.dim_le hT
  · rcases Nat.eq_zero_or_pos (Sign.dimension (AntiShattered A)) with h0 | hpos
    · rw [h0]; exact Nat.zero_le _
    have hex : ∃ T, AntiShattered A T := by
      by_contra hn
      push Not at hn
      have : Sign.dimension (AntiShattered A) = 0 := by
        unfold Sign.dimension
        simp [hn]
      omega
    obtain ⟨T, hT, hc⟩ := Sign.dim_attained hex
    rw [← hc]
    exact le_csSup hbdd (hasCrossCopy_of_antiShattered hT (card_pos.mp (hc ▸ hpos)))

/-- An antipodally shattered set has at most `2 VC(A) + 1` columns: split it into a part of size
`VC(A) + 1` and the rest; each misses a pattern, and the pattern that agrees with the first
missing pattern on the first part and with the negative of the second on the rest is realized
neither by a row nor by the negative of a row. -/
theorem AntiShattered.card_le {A : I → J → ℝ} {S : Finset J} (h : AntiShattered A S) :
    S.card ≤ 2 * Sign.vc A + 1 := by
  classical
  have missing (t : Finset J) (ht : Sign.vc A < t.card) :
      ∃ a : J → Bool, ∀ i, ¬ ∀ j ∈ t, A i j = if a j then 1 else -1 := by
    have hn : ¬ Sign.Shattered A t := fun hs => ht.not_ge (Sign.dim_le hs)
    simp only [Sign.Shattered, not_forall, not_exists] at hn ⊢
    exact hn
  by_contra! hS
  obtain ⟨t, ht, he⟩ := Finset.exists_subset_card_eq (show Sign.vc A + 1 ≤ S.card by omega)
  obtain ⟨a, ha⟩ := missing t (by omega)
  obtain ⟨b, hb⟩ := missing (S \ t) (by rw [Finset.card_sdiff_of_subset ht]; omega)
  obtain ⟨r, hr⟩ := h fun j => if j ∈ t then a j else !(b j)
  rcases r with i | i
  · apply ha i
    intro j hj
    have := (hit_signed A _ _ _).mp (hr j (ht hj))
    simpa [hj, sgn, base] using this
  · apply hb i
    intro j hj
    obtain ⟨hj, hj'⟩ := Finset.mem_sdiff.mp hj
    have := (hit_signed A _ _ _).mp (hr j hj)
    cases h' : b j <;> simp [hj', h', sgn, base] at this ⊢ <;> linarith

/-- An antipodally shattered set of `d + 1` columns gives an equivariant map from `S^d` to
`|S(A)|`: on the sphere of `ℝ^T`, the signed columns of largest score `±x_j` are hit by the row
realizing the sign pattern of `x` up to sign. -/
theorem AntiShattered.coindexGE {A : I → J → ℝ} {T : Finset J} {d : ℕ} (h : AntiShattered A T)
    (hT : T.card = d + 1) : CoindexGE (Sign.neg A) d := by
  classical
  have : Nonempty J := ⟨(T.equivFin.symm ⟨0, by omega⟩).val⟩
  let e : Fin (d + 1) ≃ T := (T.equivFin.trans (finCongr hT)).symm
  let coord (j : J) (x : Sphere d) : ℝ := if hj : j ∈ T then x.val (e.symm ⟨j, hj⟩) else 0
  have hcoord (j : J) : Continuous (coord j) := by
    by_cases hj : j ∈ T
    · simp only [coord, hj, dite_true]; fun_prop
    · simp only [coord, hj, dite_false]; fun_prop
  have hcoord_neg (j : J) (x : Sphere d) : coord j (-x) = -coord j x := by
    by_cases hj : j ∈ T <;> simp [coord, hj]
  let b : Label J → Sphere d → ℝ := fun i x => if base i ∈ T then sgn i * coord (base i) x else -1
  have hb (i : Label J) : Continuous (b i) := by
    by_cases hi : base i ∈ T
    · simp only [b, hi, ite_true]; exact continuous_const.mul (hcoord _)
    · simp only [b, hi, ite_false]; exact continuous_const
  have hflip (i : Label J) : base (flip J i) = base i ∧ sgn (flip J i) = -sgn i := by
    cases i <;> simp [base, sgn]
  refine Sign.coindex_of_max A b hb (fun i x => ?_) (fun x => ?_)
  · simp only [b, (hflip i).1, (hflip i).2, hcoord_neg]
    split_ifs <;> ring
  · -- the sign pattern of `x` on `T`
    obtain ⟨a, ha⟩ := h fun j => if hj : j ∈ T then decide (0 < x.val (e.symm ⟨j, hj⟩)) else true
    refine ⟨a, fun i hmax => ?_⟩
    obtain ⟨k, hk⟩ : ∃ k, x.val k ≠ 0 := by
      by_contra! hz
      have hx := x.property
      have : x.val = 0 := by ext k; exact hz k
      simp [this] at hx
    have hce : coord (e k).val x = x.val k := by
      simp [coord, (e k).property]
    have hpos : 0 < b i x := by
      have hk' := (e k).property
      rcases lt_or_gt_of_ne hk with hneg | hpos
      · refine lt_of_lt_of_le ?_ (hmax (.inr (e k).val))
        have : b (.inr (e k).val) x = -x.val k := by
          simp only [b, base, Sum.elim_inr, id, hk', ite_true, sgn, hce]; ring
        rw [this]; linarith
      · refine lt_of_lt_of_le ?_ (hmax (.inl (e k).val))
        have : b (.inl (e k).val) x = x.val k := by
          simp only [b, base, Sum.elim_inl, id, hk', ite_true, sgn, hce]; ring
        rw [this]; linarith
    have hi : base i ∈ T := by
      by_contra hi
      simp only [b, hi, ite_false] at hpos
      norm_num at hpos
    have hai := ha (base i) hi
    simp only [hi, dite_true] at hai
    have hc : coord (base i) x = x.val (e.symm ⟨base i, hi⟩) := by simp [coord, hi]
    simp only [b, hi, ite_true, hc] at hpos
    rcases i with j | j
    · have h0 : 0 < x.val (e.symm ⟨j, hi⟩) := by simpa [sgn] using hpos
      simpa [h0] using hai
    · have h0 : ¬ 0 < x.val (e.symm ⟨j, hi⟩) := by
        simp only [sgn, base, Sum.elim_inr, id] at hpos
        linarith
      simpa [h0] using hai

/-- **Theorem 26** of arXiv:2604.01510: `ω_◇(S(A)) ≤ 2 VC(A) + 1`, `VC(A) ≤ ω_◇(S(A))` and
`ω_◇(S(A)) ≤ coind(S(A)) + 1`. -/
theorem theorem_26 (A : I → J → ℝ) :
    omegaDiamond (faces A).faces (flip J) ≤ 2 * Sign.vc A + 1 ∧
      Sign.vc A ≤ omegaDiamond (faces A).faces (flip J) ∧
      ∀ d : ℕ, d + 1 ≤ omegaDiamond (faces A).faces (flip J) → CoindexGE (Sign.neg A) d := by
  classical
  rw [omegaDiamond_faces]
  refine ⟨Finset.sup_le fun T hT => (mem_filter.mp hT).2.card_le, ?_, fun d hd => ?_⟩
  · exact Finset.sup_le fun T hT => Sign.dim_le (antiShattered_of_shattered (mem_filter.mp hT).2)
  · have hex : ∃ T, AntiShattered A T := by
      by_contra hn
      push Not at hn
      have : Sign.dimension (AntiShattered A) = 0 := by unfold Sign.dimension; simp [hn]
      omega
    obtain ⟨T, hT, hc⟩ := Sign.dim_attained hex
    obtain ⟨S, hS, hSc⟩ := Finset.exists_subset_card_eq (show d + 1 ≤ T.card by omega)
    exact (hT.mono hS).coindexGE hSc

/-- **Theorem 26** of arXiv:2604.01510, the printed first inequality `ω_◇(S(A))/2 ≤ VC(A)`, for
even `ω_◇(S(A))`. -/
theorem theorem_26_even (A : I → J → ℝ) (h : Even (omegaDiamond (faces A).faces (flip J))) :
    (omegaDiamond (faces A).faces (flip J) : ℝ) / 2 ≤ Sign.vc A := by
  obtain ⟨m, hm⟩ := h
  have := (theorem_26 A).1
  rw [hm] at this ⊢
  have : m ≤ Sign.vc A := by omega
  push_cast
  have : (m : ℝ) ≤ Sign.vc A := by exact_mod_cast this
  linarith

/-- **Proposition 6** of arXiv:2604.01510: `VC(A) − 1 ≤ coind(S(A))`. -/
theorem proposition_6 (A : I → J → ℝ) (h : 1 ≤ Sign.vc A) :
    CoindexGE (Sign.neg A) (Sign.vc A - 1) :=
  (theorem_26 A).2.2 _ (by have := (theorem_26 A).2.1; omega)

theorem neg_involutive (A : I → J → ℝ) : Function.Involutive (Sign.neg A) := fun p =>
  Subtype.ext (by funext x; simp [Sign.neg])

theorem continuous_neg (A : I → J → ℝ) : Continuous (Sign.neg A) :=
  continuous_induced_rng.mpr (by
    change Continuous fun p : Sign.points A => p.val ∘ flip J
    exact continuous_pi fun x => (continuous_apply _).comp continuous_subtype_val)

/-- The chain `(3)` of arXiv:2604.01510:
`VC(A) − 1 ≤ coind(S(A)) ≤ ind(S(A)) ≤ rank^±(A) − 1`, with the numerical ℤ/2-coindex and index
of `|S(A)|` (the bottom element stands for `−1`). -/
theorem chain_3 [Nonempty (I ⊕ J)] (A : I → J → ℝ) :
    letI := Z2.ofInvolution (Sign.neg A) (neg_involutive A)
    (∀ d : ℕ, d + 1 ≤ Sign.vc A → (d : WithBot ℕ∞) ≤ Z2.coind (Sign.points A)) ∧
      Z2.coind (Sign.points A) ≤ Z2.ind (Sign.points A) ∧
      Z2.ind (Sign.points A) ≤ ((signRank A - 1 : ℕ) : WithBot ℕ∞) := by
  let := Z2.ofInvolution (Sign.neg A) (neg_involutive A)
  let := Z2.continuousConstSMul_ofInvolution (neg_involutive A) (continuous_neg A)
  refine ⟨fun d hd => ?_, ?_, ?_⟩
  · refine Z2.CoindexGE.le_coind ?_
    rw [Z2.coindexGE_ofInvolution_iff]
    exact ((proposition_6 A (by omega)).of_le (by omega))
  · refine Z2.le_of_forall_natCast_le fun n hn => Z2.natCast_le_ind_iff.mpr
      ⟨(Z2.le_coind_iff.mp hn).nonempty, fun k hk hi => ?_⟩
    have := (Z2.le_coind_iff.mp hn).le_of_indexLE hi
    omega
  · rw [Z2.ind_le_iff, Z2.indexLE_ofInvolution_iff]
    exact corollary_2 A

/-- The chain `(3)` of arXiv:2604.01510 with the index in `ℝ ∪ {∞}`:
`VC(A) − 1 ≤ ind(S(A)) ≤ rank^±(A) − 1`. -/
theorem chain_3_index [Nonempty (I ⊕ J)] (A : I → J → ℝ) :
    (((Sign.vc A : ℝ) - 1 : ℝ) : WithTop ℝ) ≤ index (Sign.neg A) ∧
      index (Sign.neg A) ≤ (((signRank A : ℝ) - 1 : ℝ) : WithTop ℝ) := by
  refine ⟨?_, corollary_2_index A⟩
  rcases Nat.eq_zero_or_pos (Sign.vc A) with h0 | hpos
  · rw [h0]
    unfold index
    split_ifs
    · exact WithTop.coe_le_coe.mpr (le_trans (by norm_num) (Nat.cast_nonneg _))
    · exact le_top
    · simp
  · have := (proposition_6 A hpos).le_index
    refine le_trans (le_of_eq ?_) this
    rw [Nat.cast_sub hpos]
    push_cast
    rfl

end SignRank
