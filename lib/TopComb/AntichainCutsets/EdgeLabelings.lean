module

public import TopComb.AntichainCutsets.ConnectedIntervals
public import Mathlib.Data.List.Chain
public import Mathlib.Data.List.Lex

/-!
# EL-labelings and supersolvable lattices

An edge labeling of a poset gives a word of labels to every maximal chain of an interval. It is an
*EL-labeling* if every interval has exactly one ascending maximal chain, this chain
lexicographically precedes the other ones, and the lexicographic order extends to a well-order.

* `isStronglyConnected_of_isELLabeling`: **a graded bounded poset of finite height with an
  EL-labeling is strongly connected.** If a chain has a descent at `y`, then `y` can be exchanged
  for another element such that the word of labels becomes smaller.
* `isAntichainCutset_iff_of_isELLabeling`, `isAntichainCutset_iff_of_isELLabeling_lattice`: the
  antichain cutsets of such posets, and of graded lattices of locally finite height with an
  EL-labeling, are exactly the level sets.
* `IsSupersolvableLattice.exists_isGrading_forall_iff`: **the antichain cutsets of a supersolvable
  lattice are exactly the level sets.**

The poset may be infinite, and words are compared with weak ascents and labels in a partial order,
as in the source. For finite posets and strict ascents see `TopComb.AcyclicCat.IsELLabeling`.

## References

* S. Foldes, R. Woodroofe, *Antichain cutsets of strongly connected posets*, arXiv:1109.5705.
* P. McNamara, H. Thomas, *Poset edge-labellings and left modularity*, European J. Combin. 27
  (2006), 101–113.
-/

@[expose] public section

open Set

namespace TopComb.AntichainCutsets

variable {P Λ R : Type*} [PartialOrder P] [PartialOrder Λ] [LinearOrder R] {a b x y z : P}
  {l m : List P} {lab : P → P → Λ}

/-! ### Uniform intervals -/

/-- In a discrete poset with a grading, the maximal chains of each interval are finite with the same
number of elements. -/
theorem IsGrading.hasUniformChains {ρ : P → R} (hρ : IsGrading ρ) (hd : IsDiscretePoset P) :
    HasUniformChains P := by
  intro a b hab
  obtain ⟨E, hE, ha, hb⟩ := exists_maxChainsIn_pair hab (mem_univ a) (mem_univ b)
  have key {c : Set P} (hc : c ∈ maxChainsIn (Icc a b)) :
      InjOn ρ c ∧ ρ '' c = Icc (ρ a) (ρ b) := by
    have hF := replaceIcc_mem_maxChainsIn hE ha hb hab (subset_univ _) hc
    obtain ⟨h₁, h₂⟩ := hρ _ (mem_maxChainsIn_univ.1 hF)
    have hcF : c ⊆ replaceIcc E a b c := subset_union_right
    have haF := hcF (left_mem_of_maxChainsIn_Icc hab hc)
    have hbF := hcF (right_mem_of_maxChainsIn_Icc hab hc)
    have hle {u v : P} (hu : u ∈ replaceIcc E a b c) (hv : v ∈ replaceIcc E a b c)
        (h : ρ u ≤ ρ v) : u ≤ v := (hF.2.1.total hu hv).elim id fun h' => by
      by_contra hne
      exact (h₁ hv hu (lt_of_le_not_ge h' hne)).not_ge h
    refine ⟨(injOn_of_strictMonoOn hF.2.1 h₁).mono hcF, Subset.antisymm ?_ fun r hr => ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨h₁.monotoneOn haF (hcF hx) (hc.1 hx).1, h₁.monotoneOn (hcF hx) hbF (hc.1 hx).2⟩
    · obtain ⟨z, hz, rfl⟩ := h₂.symm ▸ mem_univ r
      exact ⟨z, hc.2.2 z ⟨hle haF hz hr.1, hle hz hbF hr.2⟩ fun y hy =>
        hF.2.1.total hz (hcF hy), rfl⟩
  obtain ⟨d, hd, hfin⟩ := hd.exists_finite hab
  refine ⟨(Icc (ρ a) (ρ b)).ncard, fun c hc => ?_⟩
  obtain ⟨h₁, h₂⟩ := key hc
  exact ⟨.of_finite_image (h₂ ▸ (key hd).2 ▸ hfin.image ρ) h₁, by rw [← h₂, h₁.ncard_image]⟩

/-! ### Saturated chains as lists -/

/-- The list `l` is a chain of covering relations from `x` to `y`. In an interval `[x, y]` of finite
height these lists correspond to the maximal chains. -/
def IsSaturatedChain (l : List P) (x y : P) : Prop :=
  l.IsChain (· ⋖ ·) ∧ l.head? = some x ∧ l.getLast? = some y

theorem isSaturatedChain_singleton : IsSaturatedChain [z] x y ↔ z = x ∧ z = y := by
  simp [IsSaturatedChain]

theorem isSaturatedChain_cons_cons {u v : P} :
    IsSaturatedChain (u :: v :: l) x y ↔ u = x ∧ u ⋖ v ∧ IsSaturatedChain (v :: l) v y := by
  simp only [IsSaturatedChain, List.isChain_cons_cons, List.head?_cons, Option.some.injEq,
    List.getLast?_cons_cons]
  tauto

theorem IsSaturatedChain.mem_maxChainsIn (h : IsSaturatedChain l x y) :
    x ≤ y ∧ {z | z ∈ l} ∈ maxChainsIn (Icc x y) := by
  induction l generalizing x with
  | nil => simp [IsSaturatedChain] at h
  | cons u l ih =>
    cases l with
    | nil =>
      obtain ⟨rfl, rfl⟩ := isSaturatedChain_singleton.1 h
      simpa using singleton_mem_maxChainsIn_Icc u
    | cons v l =>
      obtain ⟨rfl, huv, h'⟩ := isSaturatedChain_cons_cons.1 h
      obtain ⟨h₁, h₂⟩ := ih h'
      refine ⟨huv.le.trans h₁, ?_⟩
      convert (union_mem_maxChainsIn_Icc huv.le h₁ (pair_mem_maxChainsIn_Icc huv) h₂).1 using 1
      ext z
      simp only [mem_ofPred_eq, List.mem_cons, mem_union, mem_insert_iff, mem_singleton_iff]
      tauto

theorem IsSaturatedChain.ncard_eq (h : IsSaturatedChain l x y) :
    {z | z ∈ l}.ncard = l.length := by
  classical
  have : l.Nodup := (h.1.imp fun _ _ h => h.lt).pairwise.imp fun h => h.ne
  rw [← List.toFinset_card_of_nodup this, ← ncard_coe_finset, List.coe_toFinset]

theorem exists_isSaturatedChain {c : Set P} (hxy : x ≤ y) (hc : c ∈ maxChainsIn (Icc x y))
    (hfin : c.Finite) : ∃ l, IsSaturatedChain l x y ∧ {z | z ∈ l} = c := by
  induction hn : c.ncard using Nat.strong_induction_on generalizing x c with
  | _ n ih =>
    subst hn
    rcases hxy.eq_or_lt with rfl | hlt
    · refine ⟨[x], isSaturatedChain_singleton.2 ⟨rfl, rfl⟩, ?_⟩
      simpa using (isAntichain_maxChainsIn _).eq (singleton_mem_maxChainsIn_Icc x) hc
        (singleton_subset_iff.2 (left_mem_of_maxChainsIn_Icc le_rfl hc))
    obtain ⟨w, hw, hxw⟩ := exists_covBy_mem_of_finite hlt hc hfin
    have hwy := (hc.1 hw).2
    have hx := left_mem_of_maxChainsIn_Icc hxy hc
    have hlt' : c ∩ Icc w y ⊂ c := ssubset_of_subset_of_ne inter_subset_left fun h =>
      hxw.lt.not_ge (inter_eq_left.1 h hx).1
    obtain ⟨l, hl, hl'⟩ := ih _ (ncard_lt_ncard hlt' hfin) hwy (inter_Icc_mem_maxChainsIn hc hw
        (right_mem_of_maxChainsIn_Icc hxy hc) (Icc_subset_Icc_left hxw.le))
        (hfin.subset inter_subset_left) rfl
    obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.1 hl.2.1
    refine ⟨x :: w :: t, isSaturatedChain_cons_cons.2 ⟨rfl, hxw, hl⟩, ?_⟩
    ext z
    have hz := Set.ext_iff.1 hl' z
    rw [mem_ofPred_eq] at hz ⊢
    rw [List.mem_cons, hz]
    refine ⟨fun h => h.elim (fun h => h ▸ hx) fun h => h.1, fun h => or_iff_not_imp_left.2
      fun hne => ⟨h, ?_, (hc.1 h).2⟩⟩
    exact (hc.2.1.total h hw).elim (fun h' => ((hxw.eq_or_eq (hc.1 h).1 h').resolve_left hne).ge) id

/-! ### EL-labelings -/

/-- The word of the labels of the covering relations of a chain. -/
def edgeWord (lab : P → P → Λ) : List P → List Λ
  | x :: y :: l => lab x y :: edgeWord lab (y :: l)
  | _ => []

/-- **EL-labelings.** An edge labeling with labels in a partially ordered set such that every
interval `[x, y]` has a unique ascending maximal chain, this chain lexicographically precedes all
other maximal chains of `[x, y]`, and the lexicographic order of the maximal chains of `[x, y]` has
a linear extension that is a well-order. Only the labels of covering relations are used. The
definition is that of Section 3.2 of arXiv:1109.5705. -/
def IsELLabeling (lab : P → P → Λ) : Prop :=
  ∀ x y : P, x ≤ y →
    (∃ l, IsSaturatedChain l x y ∧ (edgeWord lab l).IsChain (· ≤ ·) ∧
      ∀ m, IsSaturatedChain m x y → m ≠ l →
        ¬ (edgeWord lab m).IsChain (· ≤ ·) ∧ edgeWord lab l < edgeWord lab m) ∧
    ∃ r : {l // IsSaturatedChain l x y} → {l // IsSaturatedChain l x y} → Prop,
      IsWellOrder _ r ∧ ∀ l m, edgeWord lab l.1 < edgeWord lab m.1 → r l m

/-- A chain with a descent can be changed by one exchange such that its word becomes smaller. -/
theorem IsELLabeling.exists_exchange (h : IsELLabeling lab) (hU : HasUniformChains P)
    (hl : IsSaturatedChain l x y) (hasc : ¬ (edgeWord lab l).IsChain (· ≤ ·)) :
    ∃ m, IsSaturatedChain m x y ∧ edgeWord lab m < edgeWord lab l ∧
      (symmDiff {z | z ∈ l} {z | z ∈ m}).ncard = 2 := by
  induction l generalizing x with
  | nil => simp [edgeWord] at hasc
  | cons u l ih =>
    rcases l with _ | ⟨v, _ | ⟨w, l⟩⟩
    · simp [edgeWord] at hasc
    · simp [edgeWord] at hasc
    obtain ⟨rfl, huv, hl'⟩ := isSaturatedChain_cons_cons.1 hl
    obtain ⟨-, hvw, hl''⟩ := isSaturatedChain_cons_cons.1 hl'
    by_cases hle : lab u v ≤ lab v w
    · -- the descent is further up
      obtain ⟨m, hm, hlt, hcard⟩ := ih hl' fun h' => hasc (List.isChain_cons_cons.2 ⟨hle, h'⟩)
      obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.1 hm.2.1
      refine ⟨u :: v :: t, isSaturatedChain_cons_cons.2 ⟨rfl, huv, hm⟩,
        List.cons_lt_cons_iff.2 (.inr ⟨rfl, hlt⟩), ?_⟩
      have h₁ : u ∉ v :: w :: l := fun hu => huv.lt.not_ge (hl'.mem_maxChainsIn.2.1 hu).1
      have h₂ : u ∉ v :: t := fun hu => huv.lt.not_ge (hm.mem_maxChainsIn.2.1 hu).1
      rw [← hcard]
      congr 1
      ext z
      rcases eq_or_ne z u with rfl | hz
      · simp only [mem_symmDiff, mem_ofPred_eq, h₁, h₂]; simp
      · simp only [mem_symmDiff, mem_ofPred_eq, List.mem_cons, hz, false_or]
    · -- the descent is at `v`
      have hs : IsSaturatedChain [u, v, w] u w := isSaturatedChain_cons_cons.2 ⟨rfl, huv,
        isSaturatedChain_cons_cons.2 ⟨rfl, hvw, isSaturatedChain_singleton.2 ⟨rfl, rfl⟩⟩⟩
      obtain ⟨m, hm, hasc', hm'⟩ := (h u w hs.mem_maxChainsIn.1).1
      have hne : [u, v, w] ≠ m := by
        rintro rfl
        exact hle (List.isChain_cons_cons.1 hasc').1
      have hlt := (hm' _ hs hne).2
      obtain ⟨n, hn⟩ := hU u w hs.mem_maxChainsIn.1
      have hlen : m.length = 3 := by
        rw [← hm.ncard_eq, (hn _ hm.mem_maxChainsIn.2).2, ← (hn _ hs.mem_maxChainsIn.2).2,
          hs.ncard_eq]
        rfl
      obtain ⟨u', v', w', rfl⟩ := List.length_eq_three.1 hlen
      obtain ⟨rfl, huv', hm₁⟩ := isSaturatedChain_cons_cons.1 hm
      obtain ⟨-, hvw', hm₂⟩ := isSaturatedChain_cons_cons.1 hm₁
      obtain ⟨-, rfl⟩ := isSaturatedChain_singleton.1 hm₂
      have hvv : v ≠ v' := by rintro rfl; exact hne rfl
      refine ⟨u' :: v' :: w' :: l, isSaturatedChain_cons_cons.2 ⟨rfl, huv',
        isSaturatedChain_cons_cons.2 ⟨rfl, hvw', hl''⟩⟩, ?_, ?_⟩
      · simp only [edgeWord, List.cons_lt_cons_iff] at hlt ⊢
        tauto
      · have key {v : P} (hv : v < w') : v ∉ w' :: l := fun hu =>
          hv.not_ge (hl''.mem_maxChainsIn.2.1 hu).1
        rw [show symmDiff {z | z ∈ u' :: v :: w' :: l} {z | z ∈ u' :: v' :: w' :: l} = {v, v'} from
          ?_, ncard_pair hvv]
        ext z
        have h₁ := huv.lt.ne'
        have h₂ := huv'.lt.ne'
        have h₃ := key hvw.lt
        have h₄ := key hvw'.lt
        rw [List.mem_cons, not_or] at h₃ h₄
        simp only [mem_symmDiff, mem_ofPred_eq, List.mem_cons, mem_insert_iff, mem_singleton_iff]
        constructor
        · tauto
        · rintro (rfl | rfl) <;> tauto

/-- Let the maximal chains of each interval be finite with the same number of elements. If the poset
has an EL-labeling, all intervals are strongly connected. -/
theorem IsELLabeling.isStronglyConnected_Icc (h : IsELLabeling lab) (hU : HasUniformChains P)
    (hab : a ≤ b) : IsStronglyConnected (Icc a b) := by
  obtain ⟨⟨l₀, h₀, -, h₀'⟩, r, hr, hr'⟩ := h a b hab
  rw [isStronglyConnected_coe_iff]
  refine isExchangeConnected_of_forall (d := {z | z ∈ l₀}) fun c hc => ?_
  obtain ⟨n, hn⟩ := hU a b hab
  obtain ⟨l, hl, rfl⟩ := exists_isSaturatedChain hab hc (hn c hc).1
  suffices H : ∀ l : {l // IsSaturatedChain l a b}, Relation.ReflTransGen
      (ExchangeStep (maxChainsIn (Icc a b))) {z | z ∈ l.1} {z | z ∈ l₀} from H ⟨l, hl⟩
  intro l
  induction l using hr.wf.induction with
  | _ l ih =>
    by_cases e : l.1 = l₀
    · rw [e]
    · obtain ⟨m, hm, hlt, hcard⟩ := h.exists_exchange hU l.2 (h₀' _ l.2 e).1
      exact .head ⟨l.2.mem_maxChainsIn.2, hm.mem_maxChainsIn.2, hcard⟩ (ih ⟨m, hm⟩ (hr' _ _ hlt))

/-- **EL-labelings and strong connectivity.** A bounded poset that is graded of finite height and
admits an EL-labeling is strongly connected. Lemma 15 of arXiv:1109.5705. -/
theorem isStronglyConnected_of_isELLabeling [BoundedOrder P] (hh : HasFiniteHeight P)
    (hg : IsGraded P) (h : IsELLabeling lab) : IsStronglyConnected P := by
  obtain ⟨R, _, ρ, hρ⟩ := hg
  have := h.isStronglyConnected_Icc (hρ.hasUniformChains
    (isDiscretePoset_of_hasFiniteHeight fun a b _ => hh.icc a b)) (bot_le (a := (⊤ : P)))
  rwa [isStronglyConnected_coe_iff, Icc_bot_top, ← isStronglyConnected_iff] at this

/-- **Graded EL-shellable posets.** In a graded bounded poset of finite height with an EL-labeling,
the antichain cutsets are exactly the level sets. A case of Proposition 3 of arXiv:1109.5705. -/
theorem isAntichainCutset_iff_of_isELLabeling [BoundedOrder P] (hh : HasFiniteHeight P) {ρ : P → R}
    (hρ : IsGrading ρ) (h : IsELLabeling lab) {A : Set P} :
    IsAntichainCutset A ↔ IsLevelSet ρ A :=
  (isStronglyConnected_of_isELLabeling hh hρ.isGraded h).isAntichainCutset_iff hρ

/-- **Graded lattices with an EL-labeling.** In an `R`-graded lattice of locally finite height with
an EL-labeling, the antichain cutsets are exactly the level sets. Corollary 16 of
arXiv:1109.5705. -/
theorem isAntichainCutset_iff_of_isELLabeling_lattice {L : Type*} [Lattice L] {lab : L → L → Λ}
    (hh : ∀ a b : L, a ≤ b → HasFiniteHeight (Icc a b)) {ρ : L → R} (hρ : IsGrading ρ)
    (h : IsELLabeling lab) {A : Set L} : IsAntichainCutset A ↔ IsLevelSet ρ A :=
  (isPairwiseLocallyStronglyConnected_of_isLocallyStronglyConnected
    (fun _ _ => h.isStronglyConnected_Icc (hρ.hasUniformChains
      (isDiscretePoset_of_hasFiniteHeight hh)))
    (fun x y => ⟨x ⊓ y, inf_le_left, inf_le_right⟩)
    fun x y => ⟨x ⊔ y, le_sup_left, le_sup_right⟩).isAntichainCutset_iff hρ

/-! ### Supersolvable lattices -/

/-- **Supersolvable lattices**: lattices of finite height with an EL-labeling that labels every
maximal chain with a permutation of `1, …, n`, as in Example 20 of arXiv:1109.5705. -/
def IsSupersolvableLattice (L : Type*) [Lattice L] [BoundedOrder L] : Prop :=
  HasFiniteHeight L ∧ ∃ (n : ℕ) (lab : L → L → ℕ), IsELLabeling lab ∧
    ∀ l, IsSaturatedChain l (⊥ : L) ⊤ → (edgeWord lab l).Perm (List.range' 1 n)

omit [PartialOrder P] [PartialOrder Λ] in
theorem length_edgeWord (lab : P → P → Λ) (x : P) (l : List P) :
    (edgeWord lab (x :: l)).length = l.length := by
  induction l generalizing x with
  | nil => rfl
  | cons y l ih => rw [edgeWord, List.length_cons, ih, List.length_cons]

/-- **Supersolvable lattices** have a grading with values in a set of integers, and their antichain
cutsets are exactly the level sets. A case of Proposition 3 of arXiv:1109.5705. -/
theorem IsSupersolvableLattice.exists_isGrading_forall_iff {L : Type*} [Lattice L] [BoundedOrder L]
    (h : IsSupersolvableLattice L) : ∃ (R : Set ℤ) (ρ : L → R), IsGrading ρ ∧
      ∀ A : Set L, IsAntichainCutset A ↔ IsLevelSet ρ A := by
  obtain ⟨hh, n, lab, hlab, hperm⟩ := h
  have hd : IsDiscretePoset L := isDiscretePoset_of_hasFiniteHeight fun a b _ => hh.icc a b
  -- all maximal chains have `n + 1` elements
  have key {c : Set L} (hc : c ∈ maxChainsIn univ) : c.Finite ∧ c.ncard = n + 1 := by
    have hfin := hh.finite hc.2.1
    obtain ⟨l, hl, rfl⟩ := exists_isSaturatedChain bot_le (Icc_bot_top (α := L) ▸ hc) hfin
    obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.1 hl.2.1
    rw [hl.ncard_eq, List.length_cons, ← length_edgeWord lab ⊥ t, (hperm _ hl).length_eq,
      List.length_range']
    exact ⟨hfin, rfl⟩
  have hU : HasUniformChains L := hasUniformChains_of_sdiff hd fun _ _ _ => ⟨univ, subset_univ _,
    fun c hc d hd => ⟨(key hc).1.sdiff, (ncard_eq_ncard_iff_ncard_sdiff_eq_ncard_sdiff (key hc).1
      (key hd).1).1 ((key hc).2.trans (key hd).2.symm)⟩⟩
  have hs := hlab.isStronglyConnected_Icc hU (bot_le (a := (⊤ : L)))
  rw [isStronglyConnected_coe_iff, Icc_bot_top, ← isStronglyConnected_iff] at hs
  exact hs.exists_isGrading_forall_iff hd

end TopComb.AntichainCutsets
