module

public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.SpecificLimits.Basic
public import TopComb.MassPartition.Scheme

@[expose] public section

/-!
# arXiv:1509.02959, Section 3.1: stratifications by cones

Stratifications of a finite-dimensional real normed space `V` by relatively open polyhedral cones,
following Section 3.1 of P. V. M. Blagojević, F. Frick, A. Haase, G. M. Ziegler, *Hyperplane mass
partitions via relative equivariant obstruction theory* (arXiv:1509.02959).

* `IsRelOpenPolyCone c`: `c = {x | f x = 0 (f ∈ F), g x > 0 (g ∈ G)}` for finite sets `F`, `G`
  of linear functionals; such a set is convex and equal to its intrinsic interior
  (`IsRelOpenPolyCone.intrinsicInterior_eq`).
* `IsConeStratification A C` (Definition 3.1): `C` is a finite partition of `V` into nonempty
  relatively open polyhedral cones, the closure of each cone and each subspace of `A` being a
  union of cones of `C`.
* `commonRefinement` (Definition 3.3), `closure_iInter_eq_iInter_closure` (Lemma 3.4),
  `IsConeStratification.commonRefinement` (Proposition 3.5).
* `LexPos i v`: the first `i − 1` coordinates of `v` vanish and the `i`-th one is positive
  (for `i = n + 1`: `v = 0`); the lexicographic sign type of a vector.
* `flagStrata φ`, `isConeStratification_flagStrata` (Example 3.2): a flag
  `V ⊃ L⁽¹⁾ ⊃ ⋯ ⊃ L⁽ʳ⁾ = L` with `L⁽ⁱ⁾ = ker φ₁ ∩ ⋯ ∩ ker φᵢ` and `dim L⁽ⁱ⁾ = dim V − i` gives
  the stratification of `V` associated to `{L}` by `L` and the two half-spaces of each
  `L⁽ⁱ⁻¹⁾ ∖ L⁽ⁱ⁾`.
* `isConeStratification_refinement_flagStrata` (Example 3.6): the common refinement of flag
  stratifications is a stratification associated to the arrangement of their subspaces.
-/

noncomputable section

open Set Filter Topology TopComb.MassPartition

namespace HyperplaneEOT.Strata

/-! ### Signs -/

theorem signFlip_apply {ι : Type*} (b : ZMod 2) (v : ι → ℝ) (t : ι) :
    signFlip b v t = signFlip b (v t) := by
  rcases zmod2_cases b with rfl | rfl <;> simp

theorem signFlip_signFlip {α : Type*} [InvolutiveNeg α] (b : ZMod 2) (v : α) :
    signFlip b (signFlip b v) = v := by
  rcases zmod2_cases b with rfl | rfl <;> simp

theorem signFlip_eq_zero_iff {α : Type*} [SubtractionMonoid α] (b : ZMod 2) (v : α) :
    signFlip b v = 0 ↔ v = 0 := by
  rcases zmod2_cases b with rfl | rfl <;> simp

theorem signFlip_clm_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (b : ZMod 2)
    (f : V →L[ℝ] ℝ) (x : V) : signFlip b f x = signFlip b (f x) := by
  rcases zmod2_cases b with rfl | rfl <;> simp

theorem exists_signFlip_pos {a : ℝ} (ha : a ≠ 0) :
    ∃ c : ZMod 2, 0 < signFlip c a := by
  rcases lt_or_gt_of_ne ha with h | h
  · exact ⟨1, by simpa using h⟩
  · exact ⟨0, by simpa using h⟩

theorem eq_of_signFlip_pos {b c : ZMod 2} {a : ℝ} (hb : 0 < signFlip b a) (hc : 0 ≤ signFlip c a) :
    b = c := by
  rcases zmod2_cases b with rfl | rfl <;> rcases zmod2_cases c with rfl | rfl <;>
    simp at hb hc ⊢ <;> linarith

/-! ### Relatively open polyhedral cones -/

section Cones

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A **relatively open polyhedral cone**: the set of solutions of finitely many linear equations
`f x = 0` and strict linear inequalities `g x > 0`. When it is nonempty it is the relative
interior of the polyhedral cone `{f x = 0, g x ≥ 0}`. -/
def IsRelOpenPolyCone (c : Set V) : Prop :=
  ∃ F G : Set (V →L[ℝ] ℝ), F.Finite ∧ G.Finite ∧
    c = {x | (∀ f ∈ F, f x = 0) ∧ ∀ g ∈ G, 0 < g x}

theorem IsRelOpenPolyCone.convex {c : Set V} (hc : IsRelOpenPolyCone c) : Convex ℝ c := by
  obtain ⟨F, G, -, -, rfl⟩ := hc
  intro x hx y hy a b ha hb hab
  refine ⟨fun f hf => ?_, fun g hg => ?_⟩
  · simp [hx.1 f hf, hy.1 f hf]
  · simp only [map_add, map_smul, smul_eq_mul]
    rcases ha.lt_or_eq with ha | rfl
    · exact add_pos_of_pos_of_nonneg (mul_pos ha (hx.2 g hg)) (mul_nonneg hb (hy.2 g hg).le)
    · simp only [zero_add] at hab
      subst hab
      simpa using hy.2 g hg

/-- A relatively open polyhedral cone is relatively open: it equals its intrinsic interior. -/
theorem IsRelOpenPolyCone.intrinsicInterior_eq {c : Set V} (hc : IsRelOpenPolyCone c) :
    intrinsicInterior ℝ c = c := by
  obtain ⟨F, G, -, hG, rfl⟩ := hc
  set c : Set V := {x | (∀ f ∈ F, f x = 0) ∧ ∀ g ∈ G, 0 < g x}
  let K : Submodule ℝ V := ⨅ f ∈ F, LinearMap.ker (f : V →ₗ[ℝ] ℝ)
  have hK : affineSpan ℝ c ≤ K.toAffineSubspace := by
    rw [affineSpan_le]
    intro x hx
    simp only [SetLike.mem_coe, Submodule.mem_toAffineSubspace, K, Submodule.mem_iInf,
      LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    exact hx.1
  have hU : IsOpen {x : V | ∀ g ∈ G, 0 < g x} := by
    have : {x : V | ∀ g ∈ G, 0 < g x} = ⋂ g ∈ G, {x | 0 < g x} := by ext; simp
    rw [this]
    exact hG.isOpen_biInter fun g _ => isOpen_lt continuous_const g.continuous
  have hpre : ((↑) ⁻¹' c : Set (affineSpan ℝ c)) =
      (↑) ⁻¹' {x : V | ∀ g ∈ G, 0 < g x} := by
    ext ⟨y, hy⟩
    have hy' := hK hy
    simp only [Submodule.mem_toAffineSubspace, K, Submodule.mem_iInf,
      LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hy'
    simp only [mem_preimage, c, mem_ofPred_eq]
    exact ⟨fun h => h.2, fun h => ⟨hy', h⟩⟩
  refine Subset.antisymm intrinsicInterior_subset fun x hx => ?_
  refine ⟨⟨x, subset_affineSpan ℝ c hx⟩, ?_, rfl⟩
  rw [hpre, (hU.preimage continuous_subtype_val).interior_eq]
  exact hx.2

theorem isRelOpenPolyCone_univ : IsRelOpenPolyCone (univ : Set V) :=
  ⟨∅, ∅, finite_empty, finite_empty, by ext; simp⟩

theorem isRelOpenPolyCone_iInter {ι : Type*} [Finite ι] {c : ι → Set V}
    (hc : ∀ i, IsRelOpenPolyCone (c i)) : IsRelOpenPolyCone (⋂ i, c i) := by
  choose F G hF hG hcFG using hc
  refine ⟨⋃ i, F i, ⋃ i, G i, finite_iUnion hF, finite_iUnion hG, ?_⟩
  ext x
  simp only [mem_iInter, hcFG, mem_ofPred_eq, mem_iUnion]
  constructor
  · intro h
    exact ⟨fun f ⟨i, hf⟩ => (h i).1 f hf, fun g ⟨i, hg⟩ => (h i).2 g hg⟩
  · intro h i
    exact ⟨fun f hf => h.1 f ⟨i, hf⟩, fun g hg => h.2 g ⟨i, hg⟩⟩

/-- **Lemma 3.4** of arXiv:1509.02959: for relatively open convex sets with nonempty
intersection, the closure of the intersection is the intersection of the closures. -/
theorem closure_iInter_eq_iInter_closure [FiniteDimensional ℝ V] {ι : Type*} {A : ι → Set V}
    (hconv : ∀ i, Convex ℝ (A i)) (hrel : ∀ i, intrinsicInterior ℝ (A i) = A i)
    (hne : (⋂ i, A i).Nonempty) : closure (⋂ i, A i) = ⋂ i, closure (A i) := by
  refine Subset.antisymm (subset_iInter fun i => closure_mono (iInter_subset _ i)) ?_
  intro x hx
  obtain ⟨y, hy⟩ := hne
  rw [mem_iInter] at hx hy
  have hseg : openSegment ℝ y x ⊆ ⋂ i, A i := by
    refine subset_iInter fun i => ?_
    have h := (hconv i).openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior
      (x := y) (y := x) (by rw [hrel i]; exact hy i)
      (by rw [intrinsicClosure_eq_closure]; exact hx i)
    rwa [hrel i] at h
  exact closure_mono hseg (segment_subset_closure_openSegment (right_mem_segment ℝ y x))

end Cones

/-! ### Stratifications by cones -/

section Stratification

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- `s` is a union of members of `C`. -/
def IsUnionOf (C : Set (Set V)) (s : Set V) : Prop := ∃ D ⊆ C, s = ⋃₀ D

/-- **Definition 3.1** of arXiv:1509.02959. A *stratification of `V` by cones associated to the
arrangement `A` of linear subspaces* is a finite family `C` of nonempty relatively open polyhedral
cones that partitions `V`, such that the closure of each cone of `C` and each subspace of `A` is
a union of cones of `C`. -/
structure IsConeStratification (A : Set (Submodule ℝ V)) (C : Set (Set V)) : Prop where
  finite : C.Finite
  nonempty : ∀ c ∈ C, c.Nonempty
  relOpenPolyCone : ∀ c ∈ C, IsRelOpenPolyCone c
  sUnion_eq : ⋃₀ C = univ
  pairwiseDisjoint : C.PairwiseDisjoint id
  closure_isUnionOf : ∀ c ∈ C, IsUnionOf C (closure c)
  subspace_isUnionOf : ∀ L ∈ A, IsUnionOf C (L : Set V)

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
/-- For a partition `C`, a set is a union of members of `C` iff it contains every member of `C`
that it meets. -/
theorem isUnionOf_iff {C : Set (Set V)} (hcov : ⋃₀ C = univ) (hdisj : C.PairwiseDisjoint id)
    {s : Set V} : IsUnionOf C s ↔ ∀ c ∈ C, (c ∩ s).Nonempty → c ⊆ s := by
  constructor
  · rintro ⟨D, hD, rfl⟩ c hc ⟨x, hxc, hxs⟩
    obtain ⟨c', hc', hxc'⟩ := hxs
    have : c = c' := by
      by_contra hne
      exact (hdisj hc (hD hc') hne).le_bot ⟨hxc, hxc'⟩
    subst this
    exact subset_sUnion_of_mem hc'
  · intro h
    refine ⟨{c ∈ C | c ⊆ s}, fun c hc => hc.1, Subset.antisymm (fun x hx => ?_) ?_⟩
    · have : x ∈ ⋃₀ C := hcov ▸ mem_univ x
      obtain ⟨c, hc, hxc⟩ := this
      exact ⟨c, ⟨hc, h c hc ⟨x, hxc, hx⟩⟩, hxc⟩
    · exact sUnion_subset fun c hc => hc.2

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
theorem eq_of_mem_of_mem {C : Set (Set V)} (hdisj : C.PairwiseDisjoint id) {c c' : Set V}
    (hc : c ∈ C) (hc' : c' ∈ C) {x : V} (hx : x ∈ c) (hx' : x ∈ c') : c = c' := by
  by_contra hne
  exact (hdisj hc hc' hne).le_bot ⟨hx, hx'⟩

/-- **Definition 3.3** of arXiv:1509.02959: the *common refinement* of the families `C i`, the
family of nonempty intersections `⋂ i, c i` with `c i ∈ C i`. -/
def commonRefinement {ι : Type*} (C : ι → Set (Set V)) : Set (Set V) :=
  {c | c.Nonempty ∧ ∃ f : ι → Set V, (∀ i, f i ∈ C i) ∧ c = ⋂ i, f i}

/-- **Proposition 3.5** of arXiv:1509.02959: the common refinement of stratifications by cones
associated to arrangements `A i` is a stratification by cones associated to `⋃ i, A i`. -/
theorem IsConeStratification.commonRefinement [FiniteDimensional ℝ V] {ι : Type*} [Finite ι]
    {A : ι → Set (Submodule ℝ V)} {C : ι → Set (Set V)}
    (hC : ∀ i, IsConeStratification (A i) (C i)) :
    IsConeStratification (⋃ i, A i) (commonRefinement C) := by
  -- every point lies in a unique member of each `C i`
  have hcov : ∀ i (x : V), ∃ c ∈ C i, x ∈ c := fun i x => by
    have : x ∈ ⋃₀ C i := (hC i).sUnion_eq ▸ mem_univ x
    simpa using this
  have hdisj : (Strata.commonRefinement C).PairwiseDisjoint id := by
    rintro c ⟨-, f, hf, rfl⟩ c' ⟨-, f', hf', rfl⟩ hne
    rw [Function.onFun, id, id, Set.disjoint_iff]
    rintro x ⟨hx, hx'⟩
    rw [mem_iInter] at hx hx'
    exact hne (by
      congr 1; funext i
      exact eq_of_mem_of_mem (hC i).pairwiseDisjoint (hf i) (hf' i) (hx i) (hx' i))
  have hcov' : ⋃₀ Strata.commonRefinement C = univ := by
    refine eq_univ_of_forall fun x => ?_
    choose f hf hxf using fun i => hcov i x
    exact ⟨⋂ i, f i, ⟨⟨x, mem_iInter.2 hxf⟩, f, hf, rfl⟩, mem_iInter.2 hxf⟩
  refine ⟨?_, fun c hc => hc.1, ?_, hcov', hdisj, ?_, ?_⟩
  · -- finiteness
    have hfin : (Set.pi univ C).Finite := Set.Finite.pi fun i => (hC i).finite
    refine (hfin.image fun f => ⋂ i, f i).subset ?_
    rintro c ⟨-, f, hf, rfl⟩
    exact ⟨f, fun i _ => hf i, rfl⟩
  · rintro c ⟨-, f, hf, rfl⟩
    exact isRelOpenPolyCone_iInter fun i => (hC i).relOpenPolyCone _ (hf i)
  · -- closures
    rintro c ⟨hne, f, hf, rfl⟩
    rw [isUnionOf_iff hcov' hdisj]
    have hcl : closure (⋂ i, f i) = ⋂ i, closure (f i) :=
      closure_iInter_eq_iInter_closure
        (fun i => ((hC i).relOpenPolyCone _ (hf i)).convex)
        (fun i => ((hC i).relOpenPolyCone _ (hf i)).intrinsicInterior_eq) hne
    rintro c' ⟨-, f', hf', rfl⟩ ⟨x, hx', hx⟩
    rw [hcl, mem_iInter] at hx
    rw [hcl]
    rw [mem_iInter] at hx'
    intro y hy
    rw [mem_iInter] at hy ⊢
    intro i
    have h := (isUnionOf_iff (hC i).sUnion_eq (hC i).pairwiseDisjoint).1
      ((hC i).closure_isUnionOf _ (hf i)) _ (hf' i) ⟨x, hx' i, hx i⟩
    exact h (hy i)
  · -- subspaces
    intro L hL
    obtain ⟨i, hLi⟩ := mem_iUnion.1 hL
    rw [isUnionOf_iff hcov' hdisj]
    rintro c ⟨-, f, hf, rfl⟩ ⟨x, hx, hxL⟩
    have h := (isUnionOf_iff (hC i).sUnion_eq (hC i).pairwiseDisjoint).1
      ((hC i).subspace_isUnionOf L hLi) _ (hf i) ⟨x, mem_iInter.1 hx i, hxL⟩
    exact (iInter_subset _ i).trans h

end Stratification

/-! ### Lexicographic sign types -/

section Lex

variable {n : ℕ}

/-- `LexPos i v` (for `1 ≤ i ≤ n + 1`): the first `i − 1` coordinates of `v` vanish and, if
`i ≤ n`, the `i`-th coordinate is positive. `LexPos (n + 1) v` says `v = 0`. In the notation of
arXiv:1509.02959, `LexPos i (y' − y)` is `y <_i y'`. -/
def LexPos (i : ℕ) (v : Fin n → ℝ) : Prop :=
  (∀ t : Fin n, (t : ℕ) + 1 < i → v t = 0) ∧ ∀ t : Fin n, (t : ℕ) + 1 = i → 0 < v t

theorem lexPos_top {v : Fin n → ℝ} : LexPos (n + 1) v ↔ v = 0 := by
  constructor
  · rintro ⟨h, -⟩
    funext t
    exact h t (by omega)
  · rintro rfl
    exact ⟨fun _ _ => rfl, fun t ht => by omega⟩

theorem lexPos_zero_iff {i : ℕ} (hi : i ∈ Icc 1 (n + 1)) : LexPos i (0 : Fin n → ℝ) ↔ i = n + 1 :=
  by
  constructor
  · intro h
    by_contra hne
    have : i - 1 < n := by simp only [mem_Icc] at hi; omega
    have := h.2 ⟨i - 1, this⟩ (by simp only [mem_Icc] at hi; simp; omega)
    simp at this
  · rintro rfl
    exact lexPos_top.2 rfl

theorem LexPos.add {i j : ℕ} {u v : Fin n → ℝ} (hu : LexPos i u) (hv : LexPos j v) :
    LexPos (min i j) (u + v) := by
  refine ⟨fun t ht => ?_, fun t ht => ?_⟩
  · simp [hu.1 t (by omega), hv.1 t (by omega)]
  · simp only [Pi.add_apply]
    rcases lt_trichotomy i j with h | h | h
    · rw [min_eq_left h.le] at ht
      rw [hv.1 t (by omega), add_zero]
      exact hu.2 t ht
    · subst h
      rw [min_self] at ht
      exact add_pos (hu.2 t ht) (hv.2 t ht)
    · rw [min_eq_right h.le] at ht
      rw [hu.1 t (by omega), zero_add]
      exact hv.2 t ht

theorem LexPos.signFlip_eq_zero_of_lt {i : ℕ} {b : ZMod 2} {v : Fin n → ℝ}
    (h : LexPos i (signFlip b v)) {t : Fin n} (ht : (t : ℕ) + 1 < i) : v t = 0 := by
  have := h.1 t ht
  rwa [signFlip_apply, signFlip_eq_zero_iff] at this

/-- Every vector has a lexicographic sign type. -/
theorem exists_lexPos (v : Fin n → ℝ) :
    ∃ i ∈ Icc 1 (n + 1), ∃ b : ZMod 2, LexPos i (signFlip b v) :=
  by
  classical
  by_cases hv : ∃ t, v t ≠ 0
  · let t₀ : ℕ := Nat.find (p := fun m => ∃ t : Fin n, (t : ℕ) = m ∧ v t ≠ 0)
      (by obtain ⟨t, ht⟩ := hv; exact ⟨t, t, rfl, ht⟩)
    have ht₀ := Nat.find_spec (p := fun m => ∃ t : Fin n, (t : ℕ) = m ∧ v t ≠ 0)
      (by obtain ⟨t, ht⟩ := hv; exact ⟨t, t, rfl, ht⟩)
    obtain ⟨t, htt, hvt⟩ := ht₀
    obtain ⟨b, hb⟩ := exists_signFlip_pos hvt
    refine ⟨t + 1, by simp only [mem_Icc]; omega, b, fun s hs => ?_, fun s hs => ?_⟩
    · rw [signFlip_apply, signFlip_eq_zero_iff]
      by_contra hne
      have := Nat.find_min (p := fun m => ∃ t : Fin n, (t : ℕ) = m ∧ v t ≠ 0)
        (by obtain ⟨t, ht⟩ := hv; exact ⟨t, t, rfl, ht⟩) (m := s) (by omega)
      exact this ⟨s, rfl, hne⟩
    · have : s = t := Fin.ext (by omega)
      subst this
      rw [signFlip_apply]
      exact hb
  · push Not at hv
    exact ⟨n + 1, by simp, 0, lexPos_top.2 (by funext t; simp [hv t])⟩

/-- The lexicographic sign type is unique (up to the sign of the zero vector). -/
theorem LexPos.unique {i j : ℕ} {b c : ZMod 2} {v : Fin n → ℝ} (hi : LexPos i (signFlip b v))
    (hj : LexPos j (signFlip c v)) (hi' : i ∈ Icc 1 (n + 1)) (hj' : j ∈ Icc 1 (n + 1)) :
    i = j ∧ (i = n + 1 ∨ b = c) := by
  simp only [mem_Icc] at hi' hj'
  have key : ∀ {i j : ℕ} {b c : ZMod 2}, LexPos i (signFlip b v) → LexPos j (signFlip c v) →
      1 ≤ i → j ≤ n + 1 → i < j → False := by
    intro i j b c hi hj h1 hj1 hij
    have hlt : i - 1 < n := by omega
    have h0 := hj.signFlip_eq_zero_of_lt (t := ⟨i - 1, hlt⟩) (by simp; omega)
    have hpos := hi.2 ⟨i - 1, hlt⟩ (by simp; omega)
    rw [signFlip_apply, h0] at hpos
    simp [signFlip] at hpos
  have hij : i = j := by
    rcases lt_trichotomy i j with h | h | h
    · exact (key hi hj hi'.1 hj'.2 h).elim
    · exact h
    · exact (key hj hi hj'.1 hi'.2 h).elim
  subst hij
  refine ⟨rfl, ?_⟩
  by_cases hn : i = n + 1
  · exact Or.inl hn
  · right
    have hlt : i - 1 < n := by omega
    have hb := hi.2 ⟨i - 1, hlt⟩ (by simp; omega)
    have hc := hj.2 ⟨i - 1, hlt⟩ (by simp; omega)
    rw [signFlip_apply] at hb hc
    exact eq_of_signFlip_pos hb hc.le

/-- Two vectors with the same lexicographic sign type satisfy the same `LexPos` conditions. -/
theorem lexPos_iff_of_lexPos {m i : ℕ} {β b : ZMod 2} {u u' : Fin n → ℝ}
    (hm : m ∈ Icc 1 (n + 1)) (hu : LexPos m (signFlip β u)) (hu' : LexPos m (signFlip β u'))
    (hi : i ∈ Icc 1 (n + 1)) : LexPos i (signFlip b u) ↔ LexPos i (signFlip b u') := by
  have aux : ∀ {u u' : Fin n → ℝ}, LexPos m (signFlip β u) → LexPos m (signFlip β u') →
      LexPos i (signFlip b u) → LexPos i (signFlip b u') := by
    intro u u' hu hu' h
    obtain ⟨rfl, h'⟩ := LexPos.unique h hu hi hm
    rcases h' with rfl | rfl
    · rw [lexPos_top, signFlip_eq_zero_iff] at hu hu' ⊢
      exact hu'
    · exact hu'
  exact ⟨aux hu hu', aux hu' hu⟩

/-- A vector of positive type `i ≤ n` is lexicographically positive. -/
theorem LexPos.toLex_pos {i : ℕ} {v : Fin n → ℝ} (h : LexPos i v) (h1 : 1 ≤ i) (hn : i ≤ n) :
    toLex (0 : Fin n → ℝ) < toLex v :=
  ⟨⟨i - 1, by omega⟩, fun j hj => (h.1 j (by simp [Fin.lt_def] at hj; omega)).symm,
    h.2 _ (by simp; omega)⟩

/-- A lexicographically nonnegative vector has a positive type. -/
theorem exists_lexPos_of_toLex_nonneg {v : Fin n → ℝ} (h : toLex (0 : Fin n → ℝ) ≤ toLex v) :
    ∃ i ∈ Icc 1 (n + 1), LexPos i v := by
  rcases h.lt_or_eq with h | h
  · obtain ⟨t, ht, hlt⟩ := h
    refine ⟨t + 1, by simp only [mem_Icc]; omega, fun s hs => ?_, fun s hs => ?_⟩
    · exact (ht s (show s < t by rw [Fin.lt_def]; omega)).symm
    · have : s = t := Fin.ext (by omega)
      subst this
      exact hlt
  · refine ⟨n + 1, by simp, lexPos_top.2 ?_⟩
    exact (congrArg ofLex h).symm

end Lex

/-! ### Flags (Example 3.2) -/

section Flag

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {r : ℕ}

/-- The values `(φ₁ x, …, φ_r x)` of `r` functionals. -/
def flagVal (φ : Fin r → V →L[ℝ] ℝ) (x : V) : Fin r → ℝ := fun j => φ j x

/-- The linear subspace `L = ker φ₁ ∩ ⋯ ∩ ker φ_r` at the end of the flag
`V ⊃ ker φ₁ ⊃ ker φ₁ ∩ ker φ₂ ⊃ ⋯`. -/
def flagSubspace (φ : Fin r → V →L[ℝ] ℝ) : Submodule ℝ V :=
  ⨅ j, LinearMap.ker (φ j : V →ₗ[ℝ] ℝ)

/-- The stratum `{x | (φ₁ x, …, φ_r x)` has sign type `(i, b)}`: for `i ≤ r` the half
`{φ₁ = ⋯ = φ_{i−1} = 0, (−1)^b φ_i > 0}` of `L⁽ⁱ⁻¹⁾ ∖ L⁽ⁱ⁾`; for `i = r + 1` the subspace `L`. -/
def flagStratum (φ : Fin r → V →L[ℝ] ℝ) (i : ℕ) (b : ZMod 2) : Set V :=
  {x | LexPos i (signFlip b (flagVal φ x))}

/-- The family of **Example 3.2** of arXiv:1509.02959 for the flag
`V = L⁽⁰⁾ ⊃ L⁽¹⁾ ⊃ ⋯ ⊃ L⁽ʳ⁾ = L`, `L⁽ⁱ⁾ = ker φ₁ ∩ ⋯ ∩ ker φᵢ`: the subspace `L` and the two
components `L⁽ⁱ⁻¹⁾ ∩ {φᵢ > 0}`, `L⁽ⁱ⁻¹⁾ ∩ {φᵢ < 0}` of each `L⁽ⁱ⁻¹⁾ ∖ L⁽ⁱ⁾`. -/
def flagStrata (φ : Fin r → V →L[ℝ] ℝ) : Set (Set V) :=
  (fun p : ℕ × ZMod 2 => flagStratum φ p.1 p.2) '' (Icc 1 (r + 1) ×ˢ univ)

theorem mem_flagStrata {φ : Fin r → V →L[ℝ] ℝ} {c : Set V} :
    c ∈ flagStrata φ ↔ ∃ i ∈ Icc 1 (r + 1), ∃ b, c = flagStratum φ i b := by
  simp only [flagStrata, mem_image, mem_prod, mem_univ, and_true, Prod.exists]
  exact ⟨fun ⟨i, b, hi, h⟩ => ⟨i, hi, b, h.symm⟩, fun ⟨i, hi, b, h⟩ => ⟨i, b, hi, h.symm⟩⟩

theorem flagStratum_top (φ : Fin r → V →L[ℝ] ℝ) (b : ZMod 2) :
    flagStratum φ (r + 1) b = (flagSubspace φ : Set V) := by
  ext x
  simp only [flagStratum, mem_ofPred_eq, lexPos_top, signFlip_eq_zero_iff, SetLike.mem_coe,
    flagSubspace, Submodule.mem_iInf, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  exact ⟨fun h j => congrFun h j, fun h => funext h⟩

/-- The closed set `{φ₁ = ⋯ = φ_{i−1} = 0, (−1)^b φ_i ≥ 0}`, the closure of a flag stratum. -/
def flagClosed (φ : Fin r → V →L[ℝ] ℝ) (i : ℕ) (b : ZMod 2) : Set V :=
  {x | (∀ t : Fin r, (t : ℕ) + 1 < i → φ t x = 0) ∧
    ∀ t : Fin r, (t : ℕ) + 1 = i → 0 ≤ signFlip b (φ t x)}

theorem isClosed_flagClosed (φ : Fin r → V →L[ℝ] ℝ) (i : ℕ) (b : ZMod 2) :
    IsClosed (flagClosed φ i b) := by
  have h1 : IsClosed {x : V | ∀ t : Fin r, (t : ℕ) + 1 < i → φ t x = 0} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun t => isClosed_iInter fun _ =>
      isClosed_eq (φ t).continuous continuous_const
  have h2 : IsClosed {x : V | ∀ t : Fin r, (t : ℕ) + 1 = i → 0 ≤ signFlip b (φ t x)} := by
    simp only [ofPred_forall]
    refine isClosed_iInter fun t => isClosed_iInter fun _ => ?_
    simp_rw [← signFlip_clm_apply]
    exact isClosed_le continuous_const (signFlip b (φ t)).continuous
  exact h1.inter h2

theorem flagStratum_subset_flagClosed (φ : Fin r → V →L[ℝ] ℝ) (i : ℕ) (b : ZMod 2) :
    flagStratum φ i b ⊆ flagClosed φ i b := by
  intro x hx
  refine ⟨fun t ht => hx.signFlip_eq_zero_of_lt ht, fun t ht => ?_⟩
  have := hx.2 t ht
  rw [signFlip_apply] at this
  exact this.le

theorem closure_flagStratum {φ : Fin r → V →L[ℝ] ℝ} (hφ : Function.Surjective (flagVal φ))
    (i : ℕ) (b : ZMod 2) : closure (flagStratum φ i b) = flagClosed φ i b := by
  refine Subset.antisymm ((isClosed_flagClosed φ i b).closure_subset_iff.2
    (flagStratum_subset_flagClosed φ i b)) fun x hx => ?_
  obtain ⟨v, hv⟩ := hφ (signFlip b fun t : Fin r => if (t : ℕ) + 1 = i then (1 : ℝ) else 0)
  have hv' : ∀ t, φ t v = signFlip b (if (t : ℕ) + 1 = i then (1 : ℝ) else 0) := fun t => by
    have := congrFun hv t
    rwa [signFlip_apply] at this
  have hmem : ∀ m : ℕ, x + (1 / ((m : ℝ) + 1)) • v ∈ flagStratum φ i b := by
    intro m
    have hpos : (0 : ℝ) < ((m : ℝ) + 1)⁻¹ := by positivity
    refine ⟨fun t ht => ?_, fun t ht => ?_⟩
    · rw [signFlip_apply, signFlip_eq_zero_iff]
      simp only [flagVal, map_add, map_smul, hx.1 t ht, hv', ht.ne, ite_false, smul_eq_mul]
      rcases zmod2_cases b with rfl | rfl <;> simp
    · rw [signFlip_apply]
      have h0 := hx.2 t ht
      simp only [flagVal, map_add, map_smul, hv', ht, ite_true, smul_eq_mul]
      rcases zmod2_cases b with rfl | rfl <;> simp at h0 ⊢ <;> linarith
  have htend : Tendsto (fun m : ℕ => x + (1 / ((m : ℝ) + 1)) • v) atTop (𝓝 x) := by
    have := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const v).const_add x
    simpa using this
  exact mem_closure_of_tendsto htend (Eventually.of_forall hmem)

theorem flagStratum_nonempty {φ : Fin r → V →L[ℝ] ℝ} (hφ : Function.Surjective (flagVal φ))
    (i : ℕ) (b : ZMod 2) : (flagStratum φ i b).Nonempty := by
  obtain ⟨v, hv⟩ := hφ (signFlip b fun t : Fin r => if (t : ℕ) + 1 = i then (1 : ℝ) else 0)
  refine ⟨v, ?_⟩
  simp only [flagStratum, mem_ofPred_eq, hv, signFlip_signFlip]
  exact ⟨fun t ht => by simp [ht.ne], fun t ht => by simp [ht]⟩

theorem isRelOpenPolyCone_flagStratum (φ : Fin r → V →L[ℝ] ℝ) (i : ℕ) (b : ZMod 2) :
    IsRelOpenPolyCone (flagStratum φ i b) := by
  refine ⟨φ '' {t | (t : ℕ) + 1 < i}, (fun t => signFlip b (φ t)) '' {t | (t : ℕ) + 1 = i},
    (toFinite _).image _, (toFinite _).image _, ?_⟩
  ext x
  simp only [flagStratum, LexPos, mem_ofPred_eq, forall_mem_image, signFlip_apply,
    signFlip_eq_zero_iff, signFlip_clm_apply, flagVal]

/-- **Example 3.2** of arXiv:1509.02959: a flag `V ⊃ L⁽¹⁾ ⊃ ⋯ ⊃ L⁽ʳ⁾ = L` with
`dim L⁽ⁱ⁾ = dim V − i` gives a stratification of `V` by cones associated to `{L}`. The flag is
`L⁽ⁱ⁾ = ker φ₁ ∩ ⋯ ∩ ker φᵢ`; the dimension condition is the surjectivity of
`x ↦ (φ₁ x, …, φ_r x)`. -/
theorem isConeStratification_flagStrata {φ : Fin r → V →L[ℝ] ℝ}
    (hφ : Function.Surjective (flagVal φ)) :
    IsConeStratification {flagSubspace φ} (flagStrata φ) := by
  have hcov : ⋃₀ flagStrata φ = univ := by
    refine eq_univ_of_forall fun x => ?_
    obtain ⟨i, hi, b, h⟩ := exists_lexPos (flagVal φ x)
    exact ⟨_, mem_flagStrata.2 ⟨i, hi, b, rfl⟩, h⟩
  have hdisj : (flagStrata φ).PairwiseDisjoint id := by
    intro c hc c' hc' hne
    obtain ⟨i, hi, b, rfl⟩ := mem_flagStrata.1 hc
    obtain ⟨i', hi', b', rfl⟩ := mem_flagStrata.1 hc'
    rw [Function.onFun, id, id, Set.disjoint_iff]
    rintro x ⟨hx, hx'⟩
    obtain ⟨rfl, h⟩ := LexPos.unique hx hx' hi hi'
    rcases h with rfl | rfl
    · exact hne (by rw [flagStratum_top, flagStratum_top])
    · exact hne rfl
  refine ⟨(((finite_Icc _ _).prod finite_univ).image _), fun c hc => ?_, fun c hc => ?_, hcov,
    hdisj, fun c hc => ?_, ?_⟩
  · obtain ⟨i, hi, b, rfl⟩ := mem_flagStrata.1 hc
    exact flagStratum_nonempty hφ i b
  · obtain ⟨i, hi, b, rfl⟩ := mem_flagStrata.1 hc
    exact isRelOpenPolyCone_flagStratum φ i b
  · obtain ⟨i, hi, b, rfl⟩ := mem_flagStrata.1 hc
    rw [isUnionOf_iff hcov hdisj, closure_flagStratum hφ]
    intro c' hc' ⟨y, hy, hyc⟩
    obtain ⟨i', hi', b', rfl⟩ := mem_flagStrata.1 hc'
    simp only [mem_Icc] at hi hi'
    intro z hz
    rcases lt_trichotomy i' i with h | rfl | h
    · exfalso
      have hlt : i' - 1 < r := by omega
      have h0 := hyc.1 ⟨i' - 1, hlt⟩ (by simp; omega)
      have hp := hy.2 ⟨i' - 1, hlt⟩ (by simp; omega)
      rw [signFlip_apply] at hp
      simp only [flagVal, h0] at hp
      simp [signFlip] at hp
    · by_cases hr : i' = r + 1
      · subst hr
        rw [flagStratum_top] at hz
        rw [← flagStratum_top φ b] at hz
        exact flagStratum_subset_flagClosed φ _ b hz
      · have hlt : i' - 1 < r := by omega
        have hp := hy.2 ⟨i' - 1, hlt⟩ (by simp; omega)
        have hq := hyc.2 ⟨i' - 1, hlt⟩ (by simp; omega)
        rw [signFlip_apply] at hp
        obtain rfl := eq_of_signFlip_pos hp hq
        exact flagStratum_subset_flagClosed φ _ _ hz
    · refine ⟨fun t ht => hz.signFlip_eq_zero_of_lt (by omega), fun t ht => ?_⟩
      rw [show φ t z = 0 from hz.signFlip_eq_zero_of_lt (by omega)]
      simp [signFlip]
  · intro L hL
    rw [mem_singleton_iff] at hL
    subst hL
    refine ⟨{flagStratum φ (r + 1) 0}, ?_, by rw [sUnion_singleton, flagStratum_top]⟩
    rw [singleton_subset_iff]
    exact mem_flagStrata.2 ⟨r + 1, by simp, 0, rfl⟩

/-- **Example 3.6** of arXiv:1509.02959: for an arrangement `{L_a}` and a flag ending at each
`L_a` (given by functionals `φ a` as in Example 3.2), the common refinement of the flag
stratifications is a stratification by cones associated to the arrangement. -/
theorem isConeStratification_refinement_flagStrata [FiniteDimensional ℝ V] {ι : Type*}
    [Finite ι] {r : ι → ℕ} (φ : (a : ι) → Fin (r a) → V →L[ℝ] ℝ)
    (hφ : ∀ a, Function.Surjective (flagVal (φ a))) :
    IsConeStratification (range fun a => flagSubspace (φ a))
      (commonRefinement fun a => flagStrata (φ a)) := by
  have h := IsConeStratification.commonRefinement fun a => isConeStratification_flagStrata (hφ a)
  rwa [show (⋃ a, ({flagSubspace (φ a)} : Set (Submodule ℝ V))) =
    range fun a => flagSubspace (φ a) by ext; simp [eq_comm]] at h

end Flag

end HyperplaneEOT.Strata
