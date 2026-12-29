module

public import TopComb.AntichainCutsets.Basic
public import Mathlib.Algebra.Order.Group.Int
public import Mathlib.Order.Cover
public import Mathlib.Order.Preorder.Finite

/-!
# Gradings of discrete posets

A poset is *discrete* if every interval has a finite maximal chain, and it has *finite height* if
the lengths of its finite chains are bounded. This file constructs gradings with values in sets of
integers.

* `isGrading_rangeFactorization`: a function on a discrete poset that increases by one in every
  covering relation is a grading onto its range, if a maximal element has the largest value and a
  minimal element has the smallest value.
* `exists_isGrading_of_hasUniformChains`, `exists_isGrading_of_isGraded_Icc`: **a discrete poset
  with graded intervals, in which any two elements have a common upper bound and a common lower
  bound, has a grading with values in a subset of `ℤ`.**
* `HasUniformChains.isGraded_Icc`: if in each interval the maximal chains are finite with the same
  number of elements, all intervals are graded.

## References

* S. Foldes, R. Woodroofe, *Antichain cutsets of strongly connected posets*, arXiv:1109.5705.
-/

@[expose] public section

open Set

universe u

namespace TopComb.AntichainCutsets

variable {P : Type u} [PartialOrder P] {a b x y z : P} {c D : Set P} {ρ : P → ℤ}

/-! ### Definitions -/

variable (P) in
/-- **Discrete posets**: every interval has a maximal chain of finite length. -/
def IsDiscretePoset : Prop :=
  ∀ a b : P, a ≤ b → ∃ c : Set (Icc a b), IsMaxChain (· ≤ ·) c ∧ c.Finite

variable (P) in
/-- **Posets of finite height**: the lengths of the finite chains are bounded. The length of a chain
is one less than its number of elements. -/
def HasFiniteHeight : Prop :=
  ∃ n : ℕ, ∀ c : Finset P, IsChain (· ≤ ·) (c : Set P) → c.card ≤ n + 1

variable (P) in
/-- **Graded posets**: there is an `R`-grading for some total order `R`. By `IsGrading.isGraded` the
universe of `R` does not matter. -/
def IsGraded : Prop :=
  ∃ (R : Type u) (_ : LinearOrder R) (ρ : P → R), IsGrading ρ

variable (P) in
/-- In each interval the maximal chains are finite with the same number of elements. -/
def HasUniformChains : Prop :=
  ∀ a b : P, a ≤ b → ∃ n : ℕ, ∀ c ∈ maxChainsIn (Icc a b), c.Finite ∧ c.ncard = n

theorem IsGrading.isGraded {R : Type*} [LinearOrder R] {ρ : P → R} (hρ : IsGrading ρ) :
    IsGraded P := by
  obtain ⟨c, hc, -⟩ := exists_subset_maxChainsIn (P := P) IsChain.empty (empty_subset univ)
  rw [mem_maxChainsIn_univ] at hc
  obtain ⟨h₁, h₂⟩ := hρ c hc
  have hinj := injOn_of_strictMonoOn hc.isChain h₁
  choose e he he' using fun r => h₂.symm ▸ mem_univ (α := R) r
  let _ : LinearOrder c := LinearOrder.lift' (fun x => ρ x) fun x y h => Subtype.ext
    (hinj x.2 y.2 h)
  refine ⟨c, inferInstance, fun x => ⟨e (ρ x), he _⟩, fun d hd => ?_⟩
  obtain ⟨h₃, h₄⟩ := hρ d hd
  refine ⟨fun x hx y hy hxy => ?_, eq_univ_of_forall fun t => ?_⟩
  · change ρ (e (ρ x)) < ρ (e (ρ y))
    rw [he', he']
    exact h₃ hx hy hxy
  · obtain ⟨x, hx, hxt⟩ := h₄.symm ▸ mem_univ (ρ t)
    exact ⟨x, hx, Subtype.ext (hinj (he _) t.2 ((he' _).trans hxt))⟩

theorem IsDiscretePoset.exists_finite (hd : IsDiscretePoset P) (hab : a ≤ b) :
    ∃ c ∈ maxChainsIn (Icc a b), c.Finite := by
  obtain ⟨c, hc, hfin⟩ := hd a b hab
  exact ⟨_, mem_maxChainsIn_iff_subtype.2 ⟨c, hc, rfl⟩, hfin.image _⟩

theorem isDiscretePoset_of_exists_finite
    (h : ∀ a b : P, a ≤ b → ∃ c ∈ maxChainsIn (Icc a b), c.Finite) : IsDiscretePoset P := by
  intro a b hab
  obtain ⟨c, hc, hfin⟩ := h a b hab
  obtain ⟨c', hc', rfl⟩ := mem_maxChainsIn_iff_subtype.1 hc
  exact ⟨c', hc', hfin.of_finite_image Subtype.val_injective.injOn⟩

theorem HasFiniteHeight.finite (h : HasFiniteHeight P) (hc : IsChain (· ≤ ·) c) : c.Finite := by
  obtain ⟨n, hn⟩ := h
  by_contra hinf
  obtain ⟨t, ht, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf (n + 2)
  have := hn t (hc.mono ht)
  omega

theorem HasFiniteHeight.icc (h : HasFiniteHeight P) (a b : P) : HasFiniteHeight (Icc a b) := by
  obtain ⟨n, hn⟩ := h
  refine ⟨n, fun c hc => ?_⟩
  have := hn (c.map (Function.Embedding.subtype _)) (by
    rw [Finset.coe_map]
    exact (IsChain.image_embedding_iff (φ := OrderEmbedding.subtype _)).2 hc)
  rwa [Finset.card_map] at this

/-- A poset with a strictly monotone function to the natural numbers has locally finite height. -/
theorem hasFiniteHeight_Icc_of_strictMono {r : P → ℕ} (hr : StrictMono r) (a b : P) :
    HasFiniteHeight (Icc a b) := by
  refine ⟨r b, fun c hc => ?_⟩
  rw [← Finset.card_range (r b + 1)]
  exact Finset.card_le_card_of_injOn (fun x => r x)
    (fun x _ => by simpa using Nat.lt_succ_of_le (hr.monotone x.2.2))
    (injOn_of_strictMonoOn hc fun _ _ _ _ h => hr h)

/-- A poset in which every interval has finite height is discrete. -/
theorem isDiscretePoset_of_hasFiniteHeight (h : ∀ a b : P, a ≤ b → HasFiniteHeight (Icc a b)) :
    IsDiscretePoset P := by
  intro a b hab
  obtain ⟨c, hc, -⟩ := (IsChain.empty (r := ((· ≤ ·) : Icc a b → _ → Prop))).exists_maxChain
  exact ⟨c, hc, (h a b hab).finite hc.isChain⟩

/-! ### Functions that increase by one in covering relations -/

theorem strictMono_of_covBy (hd : IsDiscretePoset P) (hρ : ∀ x y, x ⋖ y → ρ y = ρ x + 1) :
    StrictMono ρ := by
  intro a b hab
  obtain ⟨c, hc, hfin⟩ := hd.exists_finite hab.le
  have ha := left_mem_of_maxChainsIn_Icc hab.le hc
  suffices h : {x | x ∈ c ∧ ¬ (x = a ∨ ρ a < ρ x)} = ∅ by
    by_contra hb
    exact h.subset ⟨right_mem_of_maxChainsIn_Icc hab.le hc, not_or.2 ⟨hab.ne', hb⟩⟩
  by_contra hne
  obtain ⟨x, ⟨hx, hx'⟩, hmin⟩ := (hfin.subset (sep_subset c _)).exists_minimal
    (nonempty_iff_ne_empty.2 hne)
  obtain ⟨hxa, hx'⟩ := not_or.1 hx'
  obtain ⟨w, ⟨hw, hwx⟩, hmax⟩ := (hfin.inter_of_left (Iio x)).exists_maximal
    ⟨a, ha, lt_of_le_of_ne (hc.1 hx).1 (Ne.symm hxa)⟩
  have hcov : w ⋖ x := by
    refine ⟨hwx, fun u hwu hux => ?_⟩
    refine (hmax ⟨hc.2.2 u ⟨(hc.1 hw).1.trans hwu.le, hux.le.trans (hc.1 hx).2⟩ fun z hz => ?_,
      hux⟩ hwu.le).not_gt hwu
    rcases hc.2.1.total hz hw with h | h
    · exact .inr (h.trans hwu.le)
    by_cases hzx : z < x
    · exact .inr ((hmax ⟨hz, hzx⟩ h).trans hwu.le)
    · exact .inl (hux.le.trans ((hc.2.1.total hz hx).elim
        (fun h' => (eq_of_le_of_not_lt h' hzx).ge) id))
  have h₁ := hρ w x hcov
  by_cases hwa : w = a
  · rw [hwa] at h₁
    omega
  · have := hmin (y := w) ⟨hw, not_or.2 ⟨hwa, by omega⟩⟩ hwx.le
    exact hwx.not_ge this

/-- In a maximal chain, an element that is not the largest one is covered by an element of the
chain. -/
theorem exists_covBy_mem (hρ : StrictMono ρ) (hD : D ∈ maxChainsIn univ) (hx : x ∈ D) (hy : y ∈ D)
    (hxy : x < y) : ∃ w ∈ D, x ⋖ w := by
  obtain ⟨w, ⟨hw, hxw⟩, hmin⟩ := (measure fun z => (ρ z - ρ x).toNat).wf.has_min (D ∩ Ioi x)
    ⟨y, hy, hxy⟩
  refine ⟨w, hw, hxw, fun u hxu huw => ?_⟩
  refine hmin u ⟨hD.2.2 u (mem_univ u) fun z hz => ?_, hxu⟩ ?_
  · rcases hD.2.1.total hz hx with h | h
    · exact .inr (h.trans hxu.le)
    rcases hD.2.1.total hw hz with h' | h'
    · exact .inl (huw.le.trans h')
    rcases h.eq_or_lt with rfl | h
    · exact .inr hxu.le
    rcases h'.eq_or_lt with rfl | h'
    · exact .inl huw.le
    have h₁ := hρ h
    have h₂ := hρ h'
    exact absurd (show (ρ z - ρ x).toNat < (ρ w - ρ x).toNat by omega) (hmin z ⟨hz, h⟩)
  · have h₁ := hρ hxu
    have h₂ := hρ huw
    change (ρ u - ρ x).toNat < (ρ w - ρ x).toNat
    omega

/-- **Gradings from covering relations.** Let `ρ` be a function on a discrete poset with
`ρ y = ρ x + 1` if `y` covers `x`, such that no value is larger than the value of a maximal element
or smaller than the value of a minimal element. Then `ρ` is a grading onto its range. -/
theorem isGrading_rangeFactorization (hd : IsDiscretePoset P)
    (hρ : ∀ x y, x ⋖ y → ρ y = ρ x + 1) (hmax : ∀ x y, IsMax x → ρ y ≤ ρ x)
    (hmin : ∀ x y, IsMin x → ρ x ≤ ρ y) : IsGrading (rangeFactorization ρ) := by
  have hmono := strictMono_of_covBy hd hρ
  intro D hD
  refine ⟨fun x _ y _ h => hmono h, eq_univ_of_forall ?_⟩
  rintro ⟨_, y, rfl⟩
  suffices h : ∃ z ∈ D, ρ z = ρ y from h.imp fun z hz => ⟨hz.1, Subtype.ext hz.2⟩
  obtain ⟨x₀, hx₀⟩ := hD.nonempty_iff.1 ⟨y⟩
  rw [← mem_maxChainsIn_univ] at hD
  -- there are elements of the chain with values on both sides
  obtain ⟨x, hx, hxy⟩ : ∃ x ∈ D, ρ x ≤ ρ y := by
    by_contra! h
    obtain ⟨z, hz, hz'⟩ := (measure fun z => (ρ z - ρ y).toNat).wf.has_min D ⟨x₀, hx₀⟩
    refine (h z hz).not_ge (hmin z y fun u hu => ?_)
    have key : ∀ t ∈ D, z ≤ t := fun t ht => (hD.2.1.total ht hz).elim (fun h' => by
      by_contra hne
      have h₁ := hmono (lt_of_le_not_ge h' hne)
      have h₂ := h t ht
      exact hz' t ht (show (ρ t - ρ y).toNat < (ρ z - ρ y).toNat by omega)) id
    exact key u (hD.2.2 u (mem_univ u) fun t ht => .inl (hu.trans (key t ht)))
  obtain ⟨x', hx', hyx'⟩ : ∃ x ∈ D, ρ y ≤ ρ x := by
    by_contra! h
    obtain ⟨z, hz, hz'⟩ := (measure fun z => (ρ y - ρ z).toNat).wf.has_min D ⟨x₀, hx₀⟩
    refine (h z hz).not_ge (hmax z y fun u hu => ?_)
    have key : ∀ t ∈ D, t ≤ z := fun t ht => (hD.2.1.total ht hz).elim id fun h' => by
      by_contra hne
      have h₁ := hmono (lt_of_le_not_ge h' hne)
      have h₂ := h t ht
      exact hz' t ht (show (ρ y - ρ t).toNat < (ρ y - ρ z).toNat by omega)
    exact key u (hD.2.2 u (mem_univ u) fun t ht => .inr ((key t ht).trans hu))
  -- all values between them occur
  have key : ∀ n : ℕ, ρ x + n ≤ ρ x' → ∃ z ∈ D, ρ z = ρ x + n := by
    intro n
    induction n with
    | zero => exact fun _ => ⟨x, hx, by simp⟩
    | succ n ih =>
      intro hn'
      obtain ⟨z, hz, hzn⟩ := ih (by omega)
      have hzx : z < x' := by
        rcases hD.2.1.total hz hx' with h | h
        · exact lt_of_le_of_ne h (by rintro rfl; omega)
        · have := hmono.monotone h
          omega
      obtain ⟨w, hw, hzw⟩ := exists_covBy_mem hmono hD hz hx' hzx
      exact ⟨w, hw, by rw [hρ z w hzw]; omega⟩
  obtain ⟨z, hz, hzy⟩ := key (ρ y - ρ x).toNat (by omega)
  exact ⟨z, hz, by omega⟩

/-! ### Posets with uniform intervals -/

theorem HasUniformChains.isDiscretePoset (h : HasUniformChains P) : IsDiscretePoset P := by
  refine isDiscretePoset_of_exists_finite fun a b hab => ?_
  obtain ⟨n, hn⟩ := h a b hab
  obtain ⟨c, hc, -⟩ := exists_maxChainsIn_pair hab (left_mem_Icc.2 hab) (right_mem_Icc.2 hab)
  exact ⟨c, hc, (hn c hc).1⟩

theorem HasUniformChains.hasFiniteHeight_Icc (h : HasUniformChains P) (hab : a ≤ b) :
    HasFiniteHeight (Icc a b) := by
  obtain ⟨n, hn⟩ := h a b hab
  refine ⟨n, fun c hc => ?_⟩
  obtain ⟨d, hd, hcd⟩ := hc.exists_maxChain
  obtain ⟨h₁, h₂⟩ := hn _ (mem_maxChainsIn_iff_subtype.2 ⟨d, hd, rfl⟩)
  rw [ncard_image_of_injective _ Subtype.val_injective] at h₂
  have := ncard_le_ncard hcd (h₁.of_finite_image Subtype.val_injective.injOn)
  rw [ncard_coe_finset] at this
  omega

theorem HasUniformChains.subtype_Icc (h : HasUniformChains P) (a b : P) :
    HasUniformChains (Icc a b) := by
  intro x y hxy
  obtain ⟨n, hn⟩ := h x y hxy
  have e : Subtype.val '' Icc x y = Icc (x : P) y := by
    ext z
    exact ⟨fun ⟨w, hw, e⟩ => e ▸ hw, fun h => ⟨⟨z, x.2.1.trans h.1, h.2.trans y.2.2⟩, h, rfl⟩⟩
  refine ⟨n, fun c hc => ?_⟩
  obtain ⟨h₁, h₂⟩ := hn _ (e ▸ image_val_mem_maxChainsIn.2 hc)
  exact ⟨h₁.of_finite_image Subtype.val_injective.injOn,
    by rwa [ncard_image_of_injective _ Subtype.val_injective] at h₂⟩

/-- Let the maximal chains of each interval be finite with the same number of elements, and let any
two elements have a common lower bound and a common upper bound. Then there is a grading with values
in a set of integers. -/
theorem exists_isGrading_of_hasUniformChains (h : HasUniformChains P)
    (hl : ∀ x y : P, ∃ a, a ≤ x ∧ a ≤ y) (hu : ∀ x y : P, ∃ b, x ≤ b ∧ y ≤ b) :
    ∃ (R : Set ℤ) (ρ : P → R), IsGrading ρ := by
  rcases isEmpty_or_nonempty P with hP | ⟨⟨x₀⟩⟩
  · refine ⟨∅, hP.elim, fun c _ => ⟨fun x => hP.elim x, eq_univ_of_forall fun r => r.2.elim⟩⟩
  have hd := h.isDiscretePoset
  choose! n hn using h
  have hadd {x y z : P} (hxy : x ≤ y) (hyz : y ≤ z) : n x z + 1 = n x y + n y z := by
    obtain ⟨c, hc, hfc⟩ := hd.exists_finite hxy
    obtain ⟨d, hd, hfd⟩ := hd.exists_finite hyz
    obtain ⟨h₁, h₂⟩ := union_mem_maxChainsIn_Icc hxy hyz hc hd
    have := ncard_union_add_ncard_inter c d hfc hfd
    rwa [h₂, ncard_singleton, (hn x z (hxy.trans hyz) _ h₁).2, (hn x y hxy c hc).2,
      (hn y z hyz d hd).2] at this
  have hcov {x y : P} (hxy : x ⋖ y) : n x y = 2 := by
    rw [← (hn x y hxy.le _ (pair_mem_maxChainsIn_Icc hxy)).2, ncard_pair hxy.ne]
  choose w hw hw' using hl x₀
  let ρ (y : P) : ℤ := n (w y) y - n (w y) x₀
  have key {v y : P} (h₁ : v ≤ x₀) (h₂ : v ≤ y) : ρ y = n v y - n v x₀ := by
    obtain ⟨t, h₃, h₄⟩ := hl v (w y)
    have e₁ := hadd h₃ h₁
    have e₂ := hadd h₃ h₂
    have e₃ := hadd h₄ (hw y)
    have e₄ := hadd h₄ (hw' y)
    change (n (w y) y - n (w y) x₀ : ℤ) = _
    omega
  have hρ (x y : P) (hxy : x ⋖ y) : ρ y = ρ x + 1 := by
    have e₁ := hadd (hw' x) hxy.le
    rw [hcov hxy] at e₁
    rw [key (hw x) ((hw' x).trans hxy.le), key (hw x) (hw' x)]
    omega
  have hmono := (strictMono_of_covBy hd hρ).monotone
  refine ⟨range ρ, rangeFactorization ρ, isGrading_rangeFactorization hd hρ (fun x y hx => ?_)
    fun x y hx => ?_⟩
  · obtain ⟨z, h₁, h₂⟩ := hu x y
    exact hmono (h₂.trans (hx h₁))
  · obtain ⟨z, h₁, h₂⟩ := hl x y
    exact hmono ((hx h₁).trans h₂)

/-- If the maximal chains of each interval are finite with the same number of elements, then every
interval is graded. -/
theorem HasUniformChains.isGraded_Icc (h : HasUniformChains P) (hab : a ≤ b) :
    IsGraded (Icc a b) := by
  obtain ⟨R, ρ, hρ⟩ := exists_isGrading_of_hasUniformChains (h.subtype_Icc a b)
    (fun x y => ⟨⟨a, left_mem_Icc.2 hab⟩, x.2.1, y.2.1⟩)
    (fun x y => ⟨⟨b, right_mem_Icc.2 hab⟩, x.2.2, y.2.2⟩)
  exact hρ.isGraded

theorem hasUniformChains_of_isGraded_Icc (hd : IsDiscretePoset P)
    (hg : ∀ a b : P, a ≤ b → IsGraded (Icc a b)) : HasUniformChains P := by
  intro a b hab
  obtain ⟨R, _, ρ, hρ⟩ := hg a b hab
  obtain ⟨c₀, hc₀, hfin⟩ := hd a b hab
  have : Finite R := finite_univ_iff.1 ((hρ c₀ hc₀).2 ▸ hfin.image ρ)
  refine ⟨Nat.card R, fun c hc => ?_⟩
  obtain ⟨c, hc', rfl⟩ := mem_maxChainsIn_iff_subtype.1 hc
  have hinj := injOn_of_strictMonoOn hc'.isChain (hρ c hc').1
  exact ⟨(Finite.of_finite_image (toFinite _) hinj).image _, by rw [ncard_image_of_injective _
    Subtype.val_injective, ← hinj.ncard_image, (hρ c hc').2, ncard_univ]⟩

/-- **Local gradings give a grading.** Let `P` be a discrete poset in which every interval is graded
and any two elements have a common upper bound and a common lower bound. Then `P` has an
`R`-grading for a set `R` of integers. Lemma 9 of arXiv:1109.5705. -/
theorem exists_isGrading_of_isGraded_Icc (hd : IsDiscretePoset P)
    (hg : ∀ a b : P, a ≤ b → IsGraded (Icc a b)) (hl : ∀ x y : P, ∃ a, a ≤ x ∧ a ≤ y)
    (hu : ∀ x y : P, ∃ b, x ≤ b ∧ y ≤ b) : ∃ (R : Set ℤ) (ρ : P → R), IsGrading ρ :=
  exists_isGrading_of_hasUniformChains (hasUniformChains_of_isGraded_Icc hd hg) hl hu

end TopComb.AntichainCutsets
