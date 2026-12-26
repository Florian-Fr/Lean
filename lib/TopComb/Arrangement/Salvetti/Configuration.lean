module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TopComb.Arrangement.Salvetti.LeadingSigns
public import TopComb.Arrangement.Zaslavsky.Graphic

/-!
# Finite models of ordered configuration spaces

Let `W` be a finite set. The space of the injective maps `W → ℝ ^ d` is the complement of the
arrangement of the subspaces `x a = x b`. This is the tensor product of the braid arrangement with
`ℝ ^ d`; for `d = 2` it is the complexification of the braid arrangement. The strata by leading
signs are given by comparing the points lexicographically: the stratum of a configuration `x`
determines, for each `k`, the order of the points by the first `k` coordinates. This is a flag of
ordered partitions of `W`, each of which refines the preceding one, and the last of them is a linear
order.

For `d = 2` such a flag is an ordered partition of `W` together with a linear order that refines it;
for `W = Fin n` this is a permutation of the `n` points with some of the `n - 1` gaps between
neighbours marked. The order complex of the poset of these flags is a finite simplicial complex that
is homotopy equivalent to the ordered configuration space.

## Main definitions

* `ConfigurationCell κ W`: the flags `(R k)` of total preorders on `W`, indexed by a finite linearly
  ordered set `κ`, where `R k` refines `R j` for `j ≤ k`, such that different points are separated
  by one of them. A total preorder stands for an ordered partition: its blocks are the classes of
  the equivalent elements.
* `ConfigurationCell.Before k a b`: the blocks of `a` and `b` in the partitions with index less than
  `k` agree, and in the partition with index `k` the block of `a` comes before the block of `b`.

## Main results

* `nonempty_homotopyEquiv_configurationCell`: **the space of the injective maps `W → (κ → ℝ)` is
  homotopy equivalent to the order complex of the poset of the flags of ordered partitions.**
* `nonempty_homotopyEquiv_configurationCell_euclidean`: the version for `n` points in the Euclidean
  space `ℝ ^ d`.
* `nonempty_homotopyEquiv_configurationCell_complex`: the version for the plane `ℂ`, with the pairs
  of an ordered partition and a refining linear order.

## References

* M. Salvetti, *Topology of the complement of real hyperplanes in ℂ^N*, Invent. Math. 88 (1987),
  603–618.
* A. Björner, G. M. Ziegler, *Combinatorial stratification of complex arrangements*, J. Amer. Math.
  Soc. 5 (1992), 105–149.
-/

@[expose] public section

open Set TauCeti.AbstractSimplicialComplex
open scoped ContinuousMap

namespace TopComb

/-- **A flag of ordered partitions** of a set `W`, with the index set `κ`: total preorders `R k` on
`W`, such that `R k` refines `R j` for `j ≤ k`, and such that two different elements are separated
by one of them. -/
structure ConfigurationCell (κ W : Type*) [LinearOrder κ] where
  /-- `R k a b` means that the block of `a` in the ordered partition with index `k` does not come
  after the block of `b`. -/
  R : κ → W → W → Prop
  /-- The preorders are total. -/
  total : ∀ k a b, R k a b ∨ R k b a
  /-- The preorders are transitive. -/
  trans : ∀ k a b c, R k a b → R k b c → R k a c
  /-- Preorders with larger index are finer. -/
  refines : ∀ j k, j ≤ k → ∀ a b, R k a b → R j a b
  /-- Different elements are separated. -/
  separates : ∀ a b, (∀ k, R k a b ∧ R k b a) → a = b

namespace ConfigurationCell

variable {κ W : Type*} [LinearOrder κ]

/-- `a` comes before `b` in the partition with index `k`, and `a` and `b` belong to the same block
in all partitions with a smaller index. -/
def Before (p : ConfigurationCell κ W) (k : κ) (a b : W) : Prop :=
  ¬p.R k b a ∧ ∀ j < k, p.R j b a

variable [Finite κ]

theorem R_iff (p : ConfigurationCell κ W) {k : κ} {a b : W} :
    p.R k a b ↔ ∀ j ≤ k, ¬p.Before j b a := by
  refine ⟨fun h j hj h' => h'.1 (p.refines j k hj a b h), fun h => ?_⟩
  by_contra h1
  obtain ⟨j, hj, hmin⟩ := (Set.toFinite {j | ¬p.R j a b}).exists_le_minimal h1
  refine h j hj ⟨hmin.1, fun i hi => ?_⟩
  by_contra h2
  exact hi.not_ge (hmin.2 h2 hi.le)

@[ext] theorem ext {p q : ConfigurationCell κ W} (h : ∀ k a b, p.Before k a b ↔ q.Before k a b) :
    p = q := by
  have h1 : p.R = q.R := by
    funext k a b
    simp only [R_iff, h]
  cases p
  cases q
  congr

theorem exists_before (p : ConfigurationCell κ W) {a b : W} (h : a ≠ b) :
    ∃ k, p.Before k a b ∨ p.Before k b a := by
  by_contra! h1
  exact h (p.separates a b fun k => ⟨p.R_iff.2 fun j _ => (h1 j).2, p.R_iff.2 fun j _ => (h1 j).1⟩)

omit [Finite κ] in
/-- At most one index separates two elements for the first time, and it does so in one order. -/
theorem Before.unique {p : ConfigurationCell κ W} {j k : κ} {a b : W} (h : p.Before k a b)
    (h' : p.Before j a b ∨ p.Before j b a) : j = k ∧ p.Before j a b := by
  have hR : p.R k a b := (p.total k a b).resolve_right h.1
  rcases h' with h' | h'
  · rcases lt_trichotomy j k with h1 | rfl | h1
    · exact absurd (h.2 j h1) h'.1
    · exact ⟨rfl, h'⟩
    · exact absurd (h'.2 k h1) h.1
  · rcases lt_trichotomy j k with h1 | rfl | h1
    · exact absurd (p.refines j k h1.le a b hR) h'.1
    · exact absurd hR h'.1
    · exact absurd (p.refines k j h1.le b a ((p.total j b a).resolve_right h'.1)) h.1

/-- The order of the flags: if `a` and `b` are separated for the first time at the index `k` in `p`,
then in `q` they are separated in the same order at the index `k`, or they are separated at a
smaller index, in any order. -/
instance : PartialOrder (ConfigurationCell κ W) where
  le p q := ∀ k a b, p.Before k a b → q.Before k a b ∨ ∃ j < k, q.Before j a b ∨ q.Before j b a
  le_refl p k a b h := Or.inl h
  le_trans p q r h h' k a b hk := by
    rcases h k a b hk with h1 | ⟨j, hj, h1 | h1⟩
    · exact h' k a b h1
    · rcases h' j a b h1 with h2 | ⟨l, hl, h2⟩
      exacts [Or.inr ⟨j, hj, Or.inl h2⟩, Or.inr ⟨l, hl.trans hj, h2⟩]
    · rcases h' j b a h1 with h2 | ⟨l, hl, h2⟩
      exacts [Or.inr ⟨j, hj, Or.inr h2⟩, Or.inr ⟨l, hl.trans hj, h2.symm⟩]
  le_antisymm p q h h' := by
    have key : ∀ {p q : ConfigurationCell κ W},
        (∀ k a b, p.Before k a b → q.Before k a b ∨ ∃ j < k, q.Before j a b ∨ q.Before j b a) →
        (∀ k a b, q.Before k a b → p.Before k a b ∨ ∃ j < k, p.Before j a b ∨ p.Before j b a) →
        ∀ k a b, p.Before k a b → q.Before k a b := by
      intro p q h h' k a b hk
      refine (h k a b hk).resolve_right ?_
      rintro ⟨j, hj, h1⟩
      have h2 : ∃ l ≤ j, p.Before l a b ∨ p.Before l b a := by
        rcases h1 with h1 | h1
        · rcases h' j a b h1 with h2 | ⟨l, hl, h2⟩
          exacts [⟨j, le_rfl, Or.inl h2⟩, ⟨l, hl.le, h2⟩]
        · rcases h' j b a h1 with h2 | ⟨l, hl, h2⟩
          exacts [⟨j, le_rfl, Or.inr h2⟩, ⟨l, hl.le, h2.symm⟩]
      obtain ⟨l, hl, h2⟩ := h2
      exact (hl.trans_lt hj).ne (hk.unique h2).1
    exact ext fun k a b => ⟨key h h' k a b, key h' h k a b⟩

theorem le_iff {p q : ConfigurationCell κ W} : p ≤ q ↔ ∀ k a b, p.Before k a b →
    q.Before k a b ∨ ∃ j < k, q.Before j a b ∨ q.Before j b a := Iff.rfl

/-- **The flag of a configuration** of different points `x a ∈ ℝ ^ κ`, `a ∈ W`: the preorder with
the index `k` is the lexicographic order of the points by the coordinates with an index at most `k`.
-/
def ofInjective (x : W → κ → ℝ) (hx : Function.Injective x) : ConfigurationCell κ W where
  R k a b := ∀ j ≤ k, (∀ i < j, x a i = x b i) → x a j ≤ x b j
  total k a b := by
    by_contra! h
    obtain ⟨⟨j, hj, h1, h2⟩, l, hl, h3, h4⟩ := h
    rcases lt_trichotomy j l with h5 | rfl | h5
    · exact h2.ne (h3 j h5)
    · exact lt_asymm h2 h4
    · exact h4.ne (h1 l h5)
  trans k a b c h h' j hj h1 := by
    have h2 : ∀ i, i < j → x a i = x b i ∧ x b i = x c i := by
      intro i
      induction i using WellFoundedLT.induction with
      | _ i ih =>
      intro hi
      have h3 := h i (hi.le.trans hj) fun l hl => (ih l hl (hl.trans hi)).1
      have h4 := h' i (hi.le.trans hj) fun l hl => (ih l hl (hl.trans hi)).2
      have h5 := h1 i hi
      constructor <;> linarith
    exact (h j hj fun i hi => (h2 i hi).1).trans (h' j hj fun i hi => (h2 i hi).2)
  refines j k hj a b h i hi := h i (hi.trans hj)
  separates a b h := hx <| funext fun k => by
    induction k using WellFoundedLT.induction with
    | _ k ih =>
    exact le_antisymm ((h k).1 k le_rfl ih) ((h k).2 k le_rfl fun i hi => (ih i hi).symm)

theorem before_ofInjective {x : W → κ → ℝ} {hx : Function.Injective x} {k : κ} {a b : W} :
    (ofInjective x hx).Before k a b ↔ (∀ j < k, x a j = x b j) ∧ x a k < x b k := by
  constructor
  · rintro ⟨h, h'⟩
    have h1 : ∀ j, j < k → x a j = x b j := by
      by_contra! h2
      obtain ⟨j, hj, h2⟩ := h2
      refine h fun l hl h3 => ?_
      rcases hl.lt_or_eq with hl | rfl
      · exact h' l hl l le_rfl h3
      · exact absurd (h3 j hj).symm h2
    refine ⟨h1, lt_of_not_ge fun h2 => h fun l hl h3 => ?_⟩
    rcases hl.lt_or_eq with hl | rfl
    exacts [(h1 l hl).ge, h2]
  · rintro ⟨h, h'⟩
    exact ⟨fun h1 => h'.not_ge (h1 k le_rfl fun i hi => (h i hi).symm),
      fun j hj l hl _ => (h l (hl.trans_lt hj)).ge⟩

/-- Every flag is the flag of a configuration: the coordinate with the index `k` of the point `a` is
the number of the elements that do not come after `a` in the preorder with the index `k`. -/
theorem exists_ofInjective_eq [Finite W] (p : ConfigurationCell κ W) :
    ∃ x hx, ofInjective x hx = p := by
  let x : W → κ → ℝ := fun a k => ({c | p.R k c a}.ncard : ℝ)
  have hrefl : ∀ k a, p.R k a a := fun k a => (p.total k a a).elim id id
  have hle : ∀ k a b, x a k ≤ x b k ↔ p.R k a b := by
    intro k a b
    rw [Nat.cast_le]
    constructor
    · intro h
      by_contra h1
      have h2 := (p.total k a b).resolve_left h1
      refine h.not_gt (Set.ncard_lt_ncard ⟨fun c hc => p.trans k c b a hc h2, fun h3 => ?_⟩
        (Set.toFinite _))
      exact h1 (h3 (hrefl k a))
    · exact fun h => Set.ncard_le_ncard (fun c hc => p.trans k c a b hc h) (Set.toFinite _)
  have hx : Function.Injective x := fun a b h => p.separates a b fun k =>
    ⟨(hle k a b).1 (congrFun h k).le, (hle k b a).1 (congrFun h k).ge⟩
  refine ⟨x, hx, ext fun k a b => ?_⟩
  rw [before_ofInjective, ← not_le, hle, and_comm]
  refine and_congr_right fun h => forall₂_congr fun j hj => ?_
  rw [le_antisymm_iff, hle, hle, and_iff_right_iff_imp]
  exact fun _ => p.refines j k hj.le a b ((p.total k a b).resolve_right h)

end ConfigurationCell

/-! ### The configuration spaces -/

section Configuration

open AffineArrangement

variable (κ W : Type*)

/-- The coordinate `x a k` of the point `x a` of a configuration `x : W → κ → ℝ`. -/
def coordinateForm (k : κ) (a : W) : (W → κ → ℝ) →ₗ[ℝ] ℝ :=
  (LinearMap.proj (R := ℝ) (φ := fun _ : κ => ℝ) k).comp
    (LinearMap.proj (R := ℝ) (φ := fun _ : W => κ → ℝ) a)

variable [LinearOrder W]

/-- The differences of the coordinates of the points of a configuration `x : W → κ → ℝ`: the forms
of the tensor product of the braid arrangement with `ℝ ^ κ`. -/
def configurationForms : κ → {p : W × W // p.1 < p.2} → (W → κ → ℝ) →ᵃ[ℝ] ℝ :=
  fun k p => (coordinateForm κ W k p.1.1 - coordinateForm κ W k p.1.2).toAffineMap

variable {κ W}

@[simp] theorem configurationForms_apply {k : κ} {p : {p : W × W // p.1 < p.2}} {x : W → κ → ℝ} :
    configurationForms κ W k p x = x p.1.1 k - x p.1.2 k := rfl

variable [LinearOrder κ]

omit [LinearOrder κ] in
theorem mem_subspaceComplement_configurationForms {x : W → κ → ℝ} :
    x ∈ subspaceComplement (configurationForms κ W) ↔ Function.Injective x := by
  constructor
  · intro h a b hab
    rcases lt_trichotomy a b with h1 | h1 | h1
    · obtain ⟨k, hk⟩ := h ⟨(a, b), h1⟩
      exact absurd (sub_eq_zero.2 (congrFun hab k)) hk
    · exact h1
    · obtain ⟨k, hk⟩ := h ⟨(b, a), h1⟩
      exact absurd (sub_eq_zero.2 (congrFun hab k).symm) hk
  · intro h p
    by_contra! h1
    exact p.2.ne (h (funext fun k => sub_eq_zero.1 (h1 k)))

variable [Finite κ]

theorem leadingSigns_configurationForms {x : W → κ → ℝ} (hx : Function.Injective x)
    (p : {p : W × W // p.1 < p.2}) (k : κ) :
    (leadingSigns (configurationForms κ W) x p k = -1 ↔
        (ConfigurationCell.ofInjective x hx).Before k p.1.1 p.1.2) ∧
      (leadingSigns (configurationForms κ W) x p k = 1 ↔
        (ConfigurationCell.ofInjective x hx).Before k p.1.2 p.1.1) := by
  rw [ConfigurationCell.before_ofInjective, ConfigurationCell.before_ofInjective]
  by_cases h : ∀ j < k, x p.1.1 j = x p.1.2 j
  · have h1 : leadingSigns (configurationForms κ W) x p k =
        SignType.sign (x p.1.1 k - x p.1.2 k) :=
      leading_of_forall fun j hj => sign_eq_zero_iff.2 (sub_eq_zero.2 (h j hj))
    rw [h1, sign_eq_neg_one_iff, sign_eq_one_iff, sub_neg, sub_pos]
    exact ⟨(and_iff_right h).symm, (and_iff_right fun j hj => (h j hj).symm).symm⟩
  · have h1 : leadingSigns (configurationForms κ W) x p k = 0 := by
      by_contra h1
      exact h fun j hj => sub_eq_zero.1 (sign_eq_zero_iff.1 ((leading_ne_zero_iff.1 h1).2 j hj))
    have h2 : ¬∀ j < k, x p.1.2 j = x p.1.1 j := fun h2 => h fun j hj => (h2 j hj).symm
    rw [h1]
    simp [h, h2]

/-- **The strata of the configuration space by leading signs correspond to the flags of ordered
partitions.** -/
theorem nonempty_configurationCell_orderIso [Finite W] :
    Nonempty (ConfigurationCell κ W ≃o LeadingStratum (configurationForms κ W)) := by
  choose x hx hxp using ConfigurationCell.exists_ofInjective_eq (κ := κ) (W := W)
  let g : ConfigurationCell κ W → LeadingStratum (configurationForms κ W) := fun p =>
    ⟨leadingSigns (configurationForms κ W) (x p), x p,
      mem_subspaceComplement_configurationForms.2 (hx p), rfl⟩
  have h0 : ∀ s : SignType, s ≠ 0 ↔ s = -1 ∨ s = 1 := by decide
  have hg1 : ∀ p e k, (g p).signs e k = -1 ↔ p.Before k e.1.1 e.1.2 := fun p e k => by
    conv_rhs => rw [← hxp p]
    exact (leadingSigns_configurationForms (hx p) e k).1
  have hg2 : ∀ p e k, (g p).signs e k = 1 ↔ p.Before k e.1.2 e.1.1 := fun p e k => by
    conv_rhs => rw [← hxp p]
    exact (leadingSigns_configurationForms (hx p) e k).2
  have hg0 : ∀ p e k, (g p).signs e k ≠ 0 ↔ p.Before k e.1.1 e.1.2 ∨ p.Before k e.1.2 e.1.1 :=
    fun p e k => by rw [h0, hg1, hg2]
  have hg : ∀ p q, g p ≤ g q ↔ p ≤ q := by
    intro p q
    constructor
    · intro h k a b hk
      rcases lt_trichotomy a b with h1 | rfl | h1
      · have h2 := (hg1 p ⟨(a, b), h1⟩ k).2 hk
        rcases h ⟨(a, b), h1⟩ k (by rw [h2]; decide) with h3 | ⟨j, hj, h3⟩
        · exact Or.inl ((hg1 q _ k).1 (h3.trans h2))
        · exact Or.inr ⟨j, hj, (hg0 q _ j).1 h3⟩
      · exact absurd ((p.total k a a).elim id id) hk.1
      · have h2 := (hg2 p ⟨(b, a), h1⟩ k).2 hk
        rcases h ⟨(b, a), h1⟩ k (by rw [h2]; decide) with h3 | ⟨j, hj, h3⟩
        · exact Or.inl ((hg2 q _ k).1 (h3.trans h2))
        · exact Or.inr ⟨j, hj, ((hg0 q _ j).1 h3).symm⟩
    · intro h e k hk
      rcases (h0 _).1 hk with h1 | h1
      · rcases h k _ _ ((hg1 p e k).1 h1) with h2 | ⟨j, hj, h2⟩
        · exact Or.inl (((hg1 q e k).2 h2).trans h1.symm)
        · exact Or.inr ⟨j, hj, (hg0 q e j).2 h2⟩
      · rcases h k _ _ ((hg2 p e k).1 h1) with h2 | ⟨j, hj, h2⟩
        · exact Or.inl (((hg2 q e k).2 h2).trans h1.symm)
        · exact Or.inr ⟨j, hj, (hg0 q e j).2 h2.symm⟩
  refine ⟨OrderIso.ofSurjective (OrderEmbedding.ofMapLEIff g hg) ?_⟩
  rintro ⟨_, y, hy, rfl⟩
  have hy' := mem_subspaceComplement_configurationForms.1 hy
  let p := ConfigurationCell.ofInjective y hy'
  refine ⟨p, LeadingStratum.ext (funext fun e => funext fun k => ?_)⟩
  obtain ⟨h1, h2⟩ := leadingSigns_configurationForms hy' e k
  have h3 : ∀ s t : SignType, (s = -1 ↔ t = -1) → (s = 1 ↔ t = 1) → s = t := by decide
  exact h3 _ _ ((hg1 p e k).trans h1.symm) ((hg2 p e k).trans h2.symm)

omit [LinearOrder W] in
/-- **A finite model of the ordered configuration space**: the space of the injective maps from a
finite set `W` to `ℝ ^ κ` is homotopy equivalent to the order complex of the poset of the flags of
ordered partitions of `W` with the index set `κ`. For two coordinates this is Salvetti's complex for
the braid arrangement, and in general the complex of A. Björner and G. M. Ziegler for its tensor
product with `ℝ ^ κ`. -/
theorem nonempty_homotopyEquiv_configurationCell [Finite W] :
    Nonempty ((orderComplex (ConfigurationCell κ W)).Realization ≃ₕ
      {x : W → κ → ℝ // Function.Injective x}) := by
  classical
  have := Fintype.ofFinite κ
  have := Fintype.ofFinite W
  let _ : LinearOrder W := LinearOrder.lift' (Fintype.equivFin W) (Fintype.equivFin W).injective
  obtain ⟨i⟩ := nonempty_configurationCell_orderIso (κ := κ) (W := W)
  obtain ⟨e⟩ := nonempty_homotopyEquiv_leadingStratum (configurationForms κ W)
  have h : subspaceComplement (configurationForms κ W) = {x | Function.Injective x} :=
    Set.ext fun _ => mem_subspaceComplement_configurationForms
  exact ⟨(Nerve.orderComplexHomeomorphOfOrderIso i).toHomotopyEquiv.trans
    (e.trans (Homeomorph.setCongr h).toHomotopyEquiv)⟩

/-- **A finite model of the space of `n` different points of the Euclidean space `ℝ ^ d`**: the
order complex of the poset of the flags of `d` ordered partitions of `Fin n`. -/
theorem nonempty_homotopyEquiv_configurationCell_euclidean (n d : ℕ) :
    Nonempty ((orderComplex (ConfigurationCell (Fin d) (Fin n))).Realization ≃ₕ
      {x : Fin n → EuclideanSpace ℝ (Fin d) // Function.Injective x}) := by
  obtain ⟨e⟩ := nonempty_homotopyEquiv_configurationCell (κ := Fin d) (W := Fin n)
  let h : (Fin n → EuclideanSpace ℝ (Fin d)) ≃ₜ (Fin n → Fin d → ℝ) :=
    Homeomorph.piCongrRight fun _ => (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph
  refine ⟨e.trans (h.subtype fun x => ?_).symm.toHomotopyEquiv⟩
  exact ((EuclideanSpace.equiv (Fin d) ℝ).injective.of_comp_iff x).symm

omit [LinearOrder W] in
/-- **A finite model of the ordered configuration space of the plane**: the space of the injective
maps from a finite set `W` to `ℂ` is homotopy equivalent to the order complex of the poset of the
pairs of an ordered partition of `W` and a linear order that refines it. -/
theorem nonempty_homotopyEquiv_configurationCell_complex [Finite W] :
    Nonempty ((orderComplex (ConfigurationCell (Fin 2) W)).Realization ≃ₕ
      {z : W → ℂ // Function.Injective z}) := by
  obtain ⟨e⟩ := nonempty_homotopyEquiv_configurationCell (κ := Fin 2) (W := W)
  let c : ℂ ≃ₜ (Fin 2 → ℝ) :=
    Complex.equivRealProdCLM.toHomeomorph.trans (Homeomorph.finTwoArrow (X := ℝ)).symm
  let h : (W → ℂ) ≃ₜ (W → Fin 2 → ℝ) := Homeomorph.piCongrRight fun _ => c
  refine ⟨e.trans (h.subtype fun x => ?_).symm.toHomotopyEquiv⟩
  exact (c.injective.of_comp_iff x).symm

omit [LinearOrder W] in
/-- For two coordinates the second preorder of a flag is antisymmetric, so a flag is an ordered
partition together with a linear order that refines it. -/
theorem ConfigurationCell.eq_of_R_one (p : ConfigurationCell (Fin 2) W) {a b : W} (h : p.R 1 a b)
    (h' : p.R 1 b a) : a = b :=
  p.separates a b fun k =>
    ⟨p.refines k 1 (Fin.le_last k) a b h, p.refines k 1 (Fin.le_last k) b a h'⟩

end Configuration

end TopComb
