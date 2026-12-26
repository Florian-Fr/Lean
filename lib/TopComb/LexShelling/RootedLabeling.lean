module

public import TopComb.Shelling.Labeling

/-!
# CL-labelings: labelings that depend on the chain below

Let `C` be an acyclic category with an object `s`, for instance a poset with least element `s`. In a
*rooted labeling* the label of an indecomposable arrow `x ⟶ y` depends also on a saturated chain `r`
from `s` to `x`, the *root*. For a poset this is a *chain-edge labeling* in the sense of Björner and
Wachs: the maximal chains have labelled steps, and if two of them agree in the first `d` steps,
then so do the labels of these steps. A saturated chain `c` that begins at the end of `r` has the
label sequence `rootedLabels κ r c`.

## Main definitions

* `RootedLabeling s Λ`, `rootedLabels κ r c`; `ofArrowLabeling ℓ`: a labeling of the arrows, as a
  rooted labeling that does not depend on the roots.
* `IsCLLabeling κ`: for every root `r` from `s` to `x` and every arrow `m : x ⟶ z` there is exactly
  one saturated chain with composition `m` and increasing labels, and it lexicographically precedes
  all other ones. For a poset, `r` and `m` form a *rooted interval*.
* `IsRising κ r c`, `IsFalling κ r c`: the labels are strictly increasing, or weakly decreasing.
* `HasRootedImprovements κ`: a chain with root `r` that is not lexicographically least has two
  successive arrows that can be replaced by a preceding chain. This is all that is used for
  shellings. CL-labelings have this property.

## Main results

* `isCLLabeling_ofArrowLabeling`, `isCLLabeling_ofArrowLabeling_iff`: EL-labelings are the
  CL-labelings that do not depend on the roots.
* `IsCLLabeling.hasRootedImprovements`, `IsCLLabeling.isRootedMediocre_iff`.
* `HasRootedImprovements.exists_exchange`: the exchange property that gives the shelling.

## References

* A. Björner, M. L. Wachs, *Bruhat order of Coxeter groups and shellability*, Adv. Math. 43 (1982),
  87–100.
* A. Björner, M. L. Wachs, *On lexicographically shellable posets*, Trans. Amer. Math. Soc. 277
  (1983), 323–341.
* A. Björner, M. L. Wachs, *Shellable nonpure complexes and posets. I*, Trans. Amer. Math. Soc. 348
  (1996), 1299–1327.
-/

@[expose] public section

open CategoryTheory

universe v u w

namespace TopComb.LexShelling

open AcyclicCat ArrowChain

variable {C : Type u} [Category.{v} C] {Λ : Type w} {s x y z t : C}

/-- A **rooted labeling** (chain-edge labeling): the label of an arrow `x ⟶ y` depends on a chain
from `s` to `x`. Only the labels of indecomposable arrows with saturated roots are used. -/
abbrev RootedLabeling (s : C) (Λ : Type w) : Type (max u v w) :=
  ∀ ⦃x y : C⦄, ArrowChain s x → (x ⟶ y) → Λ

/-- A labeling of the arrows as a rooted labeling that does not depend on the roots. -/
def ofArrowLabeling (s : C) (ℓ : ArrowLabeling C Λ) : RootedLabeling s Λ := fun _ _ _ f => ℓ f

variable (κ : RootedLabeling s Λ)

/-- The sequence of the labels of the chain `c` with the root `r`. The root of each step of `c`
consists of `r` and of the steps of `c` before it. -/
def rootedLabels : {x z : C} → ArrowChain s x → ArrowChain x z → List Λ
  | _, _, _, .nil _ => []
  | _, _, r, .cons f hf c => κ r f :: rootedLabels (r ++ single f hf) c

@[simp] theorem rootedLabels_nil (r : ArrowChain s x) : rootedLabels κ r (.nil x) = [] := rfl

@[simp] theorem rootedLabels_cons (r : ArrowChain s x) (f : x ⟶ y) (hf : x ≠ y)
    (c : ArrowChain y z) : rootedLabels κ r (cons f hf c) =
      κ r f :: rootedLabels κ (r ++ single f hf) c := rfl

/-- A chain with one more step. -/
theorem append_cons (r : ArrowChain s x) (f : x ⟶ y) (hf : x ≠ y) (c : ArrowChain y z) :
    r ++ cons f hf c = r ++ single f hf ++ c := (append_assoc r (single f hf) c).symm

@[simp] theorem rootedLabels_append (r : ArrowChain s x) (c : ArrowChain x y)
    (d : ArrowChain y z) :
    rootedLabels κ r (c ++ d) = rootedLabels κ r c ++ rootedLabels κ (r ++ c) d := by
  induction c with
  | nil => rw [append_nil]; rfl
  | cons f hf c ih =>
    rw [cons_append, rootedLabels_cons, rootedLabels_cons, ih, List.cons_append, append_cons r]

@[simp] theorem length_rootedLabels (r : ArrowChain s x) (c : ArrowChain x z) :
    (rootedLabels κ r c).length = c.length := by
  induction c with
  | nil => rfl
  | cons f hf c ih => rw [rootedLabels_cons, List.length_cons, ih, length_cons]

/-- If the labels do not depend on the roots, the label sequence is that of the labeling. -/
@[simp] theorem rootedLabels_ofArrowLabeling (ℓ : ArrowLabeling C Λ) (r : ArrowChain s x)
    (c : ArrowChain x z) : rootedLabels (ofArrowLabeling s ℓ) r c = c.labels ℓ := by
  induction c with
  | nil => rfl
  | cons f hf c ih => rw [rootedLabels_cons, ih, labels_cons]; rfl

/-- A condition on all pairs of successive labels, in terms of the arrows of the chain. -/
theorem isChain_rootedLabels_iff {R : Λ → Λ → Prop} {r : ArrowChain s x} {c : ArrowChain x z} :
    (rootedLabels κ r c).IsChain R ↔ ∀ ⦃u y v : C⦄ (a : ArrowChain x u) (f : u ⟶ y) (hf : u ≠ y)
      (g : y ⟶ v) (hg : y ≠ v) (b : ArrowChain v z), c = a ++ cons f hf (cons g hg b) →
        R (κ (r ++ a) f) (κ (r ++ a ++ single f hf) g) := by
  constructor
  · rintro h u y v a f hf g hg b rfl
    rw [rootedLabels_append, rootedLabels_cons, rootedLabels_cons] at h
    exact (List.isChain_cons_cons.mp (List.isChain_append.mp h).2.1).1
  · intro h
    induction c with
    | nil => exact List.isChain_nil
    | cons f hf c ih =>
      cases c with
      | nil => exact List.isChain_singleton _
      | cons g hg b =>
        refine List.isChain_cons_cons.mpr ⟨?_, ih ?_⟩
        · have h' := h (.nil _) f hf g hg b rfl
          rwa [append_nil] at h'
        · intro u y v a f' hf' g' hg' b' e
          have h' := h (cons f hf a) f' hf' g' hg' b' (congrArg (cons f hf) e)
          rwa [append_cons r f hf a] at h'

/-! ### The conditions -/

section Conditions

variable [LT Λ]

/-- The labels of the chain `c` with root `r` are strictly increasing. -/
def IsRising (r : ArrowChain s x) (c : ArrowChain x z) : Prop :=
  (rootedLabels κ r c).IsChain (· < ·)

/-- The labels of the chain `c` with root `r` are weakly decreasing: no label is smaller than the
next one. If the labels are in a poset, successive labels may be incomparable. -/
def IsFalling (r : ArrowChain s x) (c : ArrowChain x z) : Prop :=
  (rootedLabels κ r c).IsChain fun a b => ¬ a < b

/-- The label sequence of the saturated chain `c` with root `r` precedes those of all other
saturated chains with the same root and composition. -/
def IsRootedLexLeast (r : ArrowChain s x) (c : ArrowChain x z) : Prop :=
  ∀ d : ArrowChain x z, d.IsSaturated → d.comp = c.comp → d ≠ c →
    LexPrec (rootedLabels κ r c) (rootedLabels κ r d)

/-- **CL-labelings** (chain-lexicographic labelings). For each saturated root `r` from `s` to `x`
and each arrow `m : x ⟶ z` there is exactly one saturated chain with composition `m` and strictly
increasing labels, and it lexicographically precedes all other saturated chains with composition
`m`. In a poset with least element `s`, the pairs `r, m` are the rooted intervals. -/
def IsCLLabeling : Prop :=
  ∀ ⦃x z : C⦄ (r : ArrowChain s x), r.IsSaturated → ∀ m : x ⟶ z, ∃ c : ArrowChain x z,
    (c.IsSaturated ∧ c.comp = m) ∧ IsRising κ r c ∧
      ∀ d : ArrowChain x z, d.IsSaturated → d.comp = m → d ≠ c →
        ¬ IsRising κ r d ∧ LexPrec (rootedLabels κ r c) (rootedLabels κ r d)

/-- The successive arrows `f` and `g`, with the root `r`, can be replaced by a saturated chain with
the same composition that lexicographically precedes `f, g`. -/
def IsRootedImprovable (r : ArrowChain s x) (f : x ⟶ y) (hf : x ≠ y) (g : y ⟶ z) : Prop :=
  ∃ c : ArrowChain x z, c.IsSaturated ∧ c.comp = f ≫ g ∧
    LexPrec (rootedLabels κ r c) [κ r f, κ (r ++ single f hf) g]

/-- Every saturated chain with a saturated root that is not lexicographically least contains two
successive arrows that can be replaced by a preceding chain. -/
def HasRootedImprovements : Prop :=
  ∀ ⦃x t : C⦄ (r : ArrowChain s x) (c : ArrowChain x t), r.IsSaturated → c.IsSaturated →
    ¬ IsRootedLexLeast κ r c → ∃ (y q z : C) (a : ArrowChain x y) (f : y ⟶ q) (hf : y ≠ q)
      (g : q ⟶ z) (hg : q ≠ z) (b : ArrowChain z t), c = a ++ cons f hf (cons g hg b) ∧
        IsRootedImprovable κ (r ++ a) f hf g

/-- The chain `c` with root `r` is **mediocre** if no two successive arrows of it form a
lexicographically least chain. For CL-labelings these are the falling chains. -/
def IsRootedMediocre (r : ArrowChain s x) (c : ArrowChain x z) : Prop :=
  ∀ ⦃u y v : C⦄ (a : ArrowChain x u) (f : u ⟶ y) (hf : u ≠ y) (g : y ⟶ v) (hg : y ≠ v)
    (b : ArrowChain v z), c = a ++ cons f hf (cons g hg b) →
      ¬ IsRootedLexLeast κ (r ++ a) (cons f hf (single g hg))

end Conditions

variable {κ}

/-! ### CL-labelings have improvements -/

section Basic

variable [Preorder Λ]

theorem isRising_pair_iff {r : ArrowChain s x} {f : x ⟶ y} {hf : x ≠ y} {g : y ⟶ z} {hg : y ≠ z} :
    IsRising κ r (cons f hf (single g hg)) ↔ κ r f < κ (r ++ single f hf) g :=
  List.isChain_cons_cons.trans (and_iff_left (List.isChain_singleton _))

/-- If two successive arrows can be improved, they do not form a lexicographically least chain. -/
theorem IsRootedImprovable.not_isRootedLexLeast {r : ArrowChain s x} {f : x ⟶ y} {hf : x ≠ y}
    {g : y ⟶ z} (h : IsRootedImprovable κ r f hf g) (hg : y ≠ z) :
    ¬ IsRootedLexLeast κ r (cons f hf (single g hg)) := fun h' => by
  obtain ⟨c, hc, hc', hlt⟩ := h
  refine (h' c hc (hc'.trans (comp_pair f g hf hg).symm) ?_).asymm hlt
  rintro rfl
  exact not_lexPrec_self _ hlt

/-- In a CL-labeling the lexicographically least chains are the rising ones. -/
theorem IsCLLabeling.isRootedLexLeast_iff (h : IsCLLabeling κ) {r : ArrowChain s x}
    {c : ArrowChain x z} (hr : r.IsSaturated) (hc : c.IsSaturated) :
    IsRootedLexLeast κ r c ↔ IsRising κ r c := by
  obtain ⟨c₀, ⟨h₀, h₀'⟩, hi, hu⟩ := h r hr c.comp
  by_cases e : c = c₀
  · subst e
    exact iff_of_true (fun d hd hd' hne => (hu d hd hd' hne).2) hi
  · obtain ⟨h₁, h₂⟩ := hu c hc rfl e
    exact iff_of_false (fun h' => (h' c₀ h₀ h₀' (Ne.symm e)).asymm h₂) h₁

/-- In a CL-labeling, two successive arrows can be improved if and only if the first label is not
smaller than the second one. -/
theorem IsCLLabeling.isRootedImprovable_iff (h : IsCLLabeling κ) {r : ArrowChain s x} {f : x ⟶ y}
    {hf : x ≠ y} {g : y ⟶ z} (hr : r.IsSaturated) (hf' : Indecomposable f)
    (hg' : Indecomposable g) (hg : y ≠ z) :
    IsRootedImprovable κ r f hf g ↔ ¬ κ r f < κ (r ++ single f hf) g := by
  have hs : (cons f hf (single g hg)).IsSaturated := ⟨hf', hg', trivial⟩
  constructor
  · intro h' h''
    exact h'.not_isRootedLexLeast hg
      ((h.isRootedLexLeast_iff hr hs).mpr (isRising_pair_iff.mpr h''))
  · intro h'
    obtain ⟨c₀, ⟨h₀, h₀'⟩, hi, hu⟩ := h r hr (f ≫ g)
    refine ⟨c₀, h₀, h₀', (hu _ hs (comp_pair _ _ _ _) ?_).2⟩
    rintro rfl
    exact h' (isRising_pair_iff.mp hi)

/-- In a CL-labeling the mediocre chains are the falling chains. -/
theorem IsCLLabeling.isRootedMediocre_iff (h : IsCLLabeling κ) {r : ArrowChain s x}
    {c : ArrowChain x z} (hr : r.IsSaturated) (hc : c.IsSaturated) :
    IsRootedMediocre κ r c ↔ IsFalling κ r c := by
  rw [IsFalling, isChain_rootedLabels_iff]
  refine forall₃_congr fun u y v => forall₃_congr fun a f hf => forall₃_congr fun g hg b =>
    forall_congr' fun e => not_congr ?_
  subst e
  have hs := isSaturated_append.mp hc
  exact (h.isRootedLexLeast_iff (isSaturated_append.mpr ⟨hr, hs.1⟩)
    (isSaturated_pair hs.2.1 hs.2.2.1 _ _)).trans isRising_pair_iff

/-- **Every CL-labeling has improvements.** -/
theorem IsCLLabeling.hasRootedImprovements (h : IsCLLabeling κ) : HasRootedImprovements κ := by
  intro x t r c hr hc hl
  rw [h.isRootedLexLeast_iff hr hc, IsRising, isChain_rootedLabels_iff] at hl
  push Not at hl
  obtain ⟨u, y, v, a, f, hf, g, hg, b, rfl, hlt⟩ := hl
  have hs := isSaturated_append.mp hc
  exact ⟨u, y, v, a, f, hf, g, hg, b, rfl, (h.isRootedImprovable_iff
    (isSaturated_append.mpr ⟨hr, hs.1⟩) hs.2.1 hs.2.2.1 hg).mpr hlt⟩

/-- If a rooted labeling has improvements, two successive arrows can be improved unless they form a
lexicographically least chain. -/
theorem HasRootedImprovements.isRootedImprovable_iff (h : HasRootedImprovements κ)
    {r : ArrowChain s x} {f : x ⟶ y} {hf : x ≠ y} {g : y ⟶ z} (hr : r.IsSaturated)
    (hf' : Indecomposable f) (hg' : Indecomposable g) (hg : y ≠ z) :
    IsRootedImprovable κ r f hf g ↔ ¬ IsRootedLexLeast κ r (cons f hf (single g hg)) := by
  refine ⟨fun h' => h'.not_isRootedLexLeast hg, fun h' => ?_⟩
  obtain ⟨u', y', v', a', f', hf₁, g', hg₁, b', e, hi⟩ :=
    h r _ hr (isSaturated_pair hf' hg' _ _) h'
  cases a' with
  | nil =>
    obtain ⟨rfl, hh⟩ := cons.inj e
    obtain rfl := eq_of_heq hh.1
    obtain ⟨rfl, hh⟩ := cons.inj (eq_of_heq hh.2)
    obtain rfl := eq_of_heq hh.1
    rwa [append_nil] at hi
  | cons k hk a' =>
    have hlen := congrArg length e
    simp [single] at hlen
    omega

/-- If a rooted labeling has improvements, a chain is mediocre if and only if every two successive
arrows of it can be improved. -/
theorem HasRootedImprovements.isRootedMediocre_iff (h : HasRootedImprovements κ)
    {r : ArrowChain s x} {c : ArrowChain x z} (hr : r.IsSaturated) (hc : c.IsSaturated) :
    IsRootedMediocre κ r c ↔ ∀ ⦃u y v : C⦄ (a : ArrowChain x u) (f : u ⟶ y) (hf : u ≠ y)
      (g : y ⟶ v) (hg : y ≠ v) (b : ArrowChain v z), c = a ++ cons f hf (cons g hg b) →
        IsRootedImprovable κ (r ++ a) f hf g := by
  refine forall₃_congr fun u y v => forall₃_congr fun a f hf => forall₃_congr fun g hg b =>
    forall_congr' fun e => ?_
  subst e
  have hs := isSaturated_append.mp hc
  exact (h.isRootedImprovable_iff (isSaturated_append.mpr ⟨hr, hs.1⟩) hs.2.1 hs.2.2.1 hg).symm

/-- **The exchange property.** Let `κ` be a rooted labeling with improvements, and let `c ≠ d` be
saturated chains with the saturated root `r` that refine the chain `p`, where `d` does not precede
`c`. Then `d` has two successive arrows `f, g`, with a common object `y` that is not an object of
`p`, and `f, g` can be replaced by a preceding saturated chain. -/
theorem HasRootedImprovements.exists_exchange [IsAcyclicCat C] (h : HasRootedImprovements κ)
    {r : ArrowChain s x} {c d p : ArrowChain x z} (hr : r.IsSaturated) (hc : c.IsSaturated)
    (hd : d.IsSaturated) (hcp : c.Refines p) (hdp : d.Refines p) (hne : c ≠ d)
    (hdc : ¬ LexPrec (rootedLabels κ r d) (rootedLabels κ r c)) :
    ∃ (u y v : C) (a : ArrowChain x u) (f : u ⟶ y) (hf : u ≠ y) (g : y ⟶ v) (hg : y ≠ v)
      (b : ArrowChain v z), d = a ++ cons f hf (cons g hg b) ∧ y ∉ p.objs ∧
        IsRootedImprovable κ (r ++ a) f hf g := by
  obtain ⟨u, v, a, α, β, q, q', rfl, rfl, h₁, h₂, h₃⟩ := exists_first_difference hcp hdp hne
  have hα := (isSaturated_append.mp (isSaturated_append.mp hc).2).1
  have hβ := (isSaturated_append.mp (isSaturated_append.mp hd).2).1
  have ha := isSaturated_append.mpr ⟨hr, (isSaturated_append.mp hc).1⟩
  obtain ⟨u', y, v', a', f, hf, g, hg, b, rfl, hi⟩ := h (r ++ a) β ha hβ fun hl => hdc (by
    rw [rootedLabels_append, rootedLabels_append, rootedLabels_append, rootedLabels_append,
      lexPrec_append_left_iff]
    exact (hl α hα h₁ h₂).append_right _ _)
  refine ⟨u', y, v', a ++ a', f, hf, g, hg, b ++ q', ?_, h₃ y ?_ ?_, ?_⟩
  · rw [append_assoc, append_assoc]
    rfl
  · simp
  · rintro rfl
    exact hg (IsAcyclicCat.obj_eq g b.comp)
  · rwa [← append_assoc]

end Basic

/-! ### EL-labelings as a special case -/

section EL

variable [Preorder Λ] {ℓ : ArrowLabeling C Λ}

/-- **Every EL-labeling is a CL-labeling** that does not depend on the roots. -/
theorem isCLLabeling_ofArrowLabeling (h : IsELLabeling ℓ) :
    IsCLLabeling (ofArrowLabeling s ℓ) := by
  intro x z r _ m
  obtain ⟨c, hc, hi, hu⟩ := h m
  refine ⟨c, hc, ?_, fun d hd hd' hne => ?_⟩
  · rwa [IsRising, rootedLabels_ofArrowLabeling]
  · rw [IsRising, rootedLabels_ofArrowLabeling, rootedLabels_ofArrowLabeling]
    exact hu d hd hd' hne

/-- If every object is the end of a saturated chain from `s`, for instance in a finite poset with
least element `s`, then the EL-labelings are the CL-labelings that do not depend on the roots. -/
theorem isCLLabeling_ofArrowLabeling_iff (hs : ∀ x : C, ∃ r : ArrowChain s x, r.IsSaturated) :
    IsCLLabeling (ofArrowLabeling s ℓ) ↔ IsELLabeling ℓ := by
  refine ⟨fun h x z m => ?_, isCLLabeling_ofArrowLabeling⟩
  obtain ⟨r, hr⟩ := hs x
  obtain ⟨c, hc, hi, hu⟩ := h r hr m
  rw [IsRising, rootedLabels_ofArrowLabeling] at hi
  refine ⟨c, hc, hi, fun d hd hd' hne => ?_⟩
  have := hu d hd hd' hne
  rwa [IsRising, rootedLabels_ofArrowLabeling, rootedLabels_ofArrowLabeling] at this

/-- A labeling with improvements is a rooted labeling with improvements. -/
theorem hasRootedImprovements_ofArrowLabeling (h : HasImprovements ℓ) :
    HasRootedImprovements (ofArrowLabeling s ℓ) := by
  intro x t r c _ hc hl
  have hl' : ¬ IsLexLeast ℓ c := fun h' => hl fun d hd hd' hne => by
    rw [rootedLabels_ofArrowLabeling, rootedLabels_ofArrowLabeling]
    exact h' d hd hd' hne
  obtain ⟨y, q, z, a, f, hf, g, hg, b, e, c', hc', hcc, hlt⟩ := h c hc hl'
  exact ⟨y, q, z, a, f, hf, g, hg, b, e, c', hc', hcc, by
    rwa [rootedLabels_ofArrowLabeling]⟩

end EL

end TopComb.LexShelling
