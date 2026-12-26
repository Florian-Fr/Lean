module

public import TopComb.LexShelling.RootedShelling
public import TopComb.Shelling.PosetLabeling

/-!
# Recursive atom orderings

Let `Q` be a finite poset, not necessarily graded. A *recursive atom ordering* above an element `x`
is a list of the elements that cover `x` such that

* every such element `a` has again a recursive atom ordering, in which the elements that lie above
  a predecessor of `a` in the list come first;
* if `a` and a predecessor `b` of `a` lie below `y`, then there is an element `z ≤ y` that covers
  `a` and lies above a predecessor of `a`.

If `Q` has a least and a greatest element, a recursive atom ordering above `⊥` is a recursive atom
ordering of `Q` in the sense of Björner and Wachs. The main result is their theorem that a finite
poset has a recursive atom ordering if and only if it has a CL-labeling. Here no greatest element is
needed; then the statement is about all lower intervals together.

## Main results

* `IsRecursiveAtomOrder x l`: the list `l` is a recursive atom ordering above `x`.
* `IsRecursiveAtomOrder.exists_isCLLabeling`: a recursive atom ordering gives a CL-labeling with
  integers as labels, whose values on the steps from `x` can be prescribed in the order of `l`.
* `IsCLLabeling.exists_isRecursiveAtomOrder`: a CL-labeling, with labels in any preorder, gives a
  recursive atom ordering that refines the order of the labels.
* `exists_isRecursiveAtomOrder_iff`: **the equivalence**.
* `IsRecursiveAtomOrder.isNonpureShellable_orderComplex`: a finite poset with `⊥`, `⊤` and a
  recursive atom ordering has a shellable proper part.

## References

* A. Björner, M. L. Wachs, *On lexicographically shellable posets*, Trans. Amer. Math. Soc. 277
  (1983), 323–341.
* A. Björner, M. L. Wachs, *Shellable nonpure complexes and posets. I*, Trans. Amer. Math. Soc. 348
  (1996), 1299–1327.
-/

@[expose] public section

open CategoryTheory TauCeti.AbstractSimplicialComplex

universe w u

namespace TopComb.LexShelling

open AcyclicCat ArrowChain

variable {Q : Type u} [PartialOrder Q]

/-- **Recursive atom orderings** (Björner and Wachs). The list `l` contains each element that covers
`x` exactly once. For each such element `a` there is a recursive atom ordering `next a` above `a`,
and `u` stands for the list of the predecessors of `a` in `l`. -/
inductive IsRecursiveAtomOrder : Q → List Q → Prop
  | intro {x : Q} {l : List Q} (next : Q → List Q) (nodup : l.Nodup) (mem_iff : ∀ a, a ∈ l ↔ x ⋖ a)
    (step : ∀ a, x ⋖ a → IsRecursiveAtomOrder a (next a))
    (initial : ∀ u a v, l = u ++ a :: v → ∃ m₁ m₂, next a = m₁ ++ m₂ ∧
      (∀ z ∈ m₁, ∃ b ∈ u, b < z) ∧ ∀ z ∈ m₂, ∀ b ∈ u, ¬ b < z)
    (link : ∀ u a v, l = u ++ a :: v → ∀ b ∈ u, ∀ y, a < y → b < y →
      ∃ z, a ⋖ z ∧ z ≤ y ∧ ∃ c ∈ u, c < z) : IsRecursiveAtomOrder x l

/-! ### Labelings with roots from the end of a covering relation -/

section Restrict

variable {Λ : Type w} {x a y z : Q}

/-- The step `x ⋖ a` as an arrow. -/
abbrev covHom (h : x ⋖ a) : x ⟶ a := homOfLE h.le

/-- The rooted labeling above `a` that is given by the step `x ⋖ a`. -/
def restrictStep (κ : RootedLabeling x Λ) (h : x ⋖ a) : RootedLabeling a Λ :=
  fun _ _ r f => κ (covCons h r) f

theorem rootedLabels_restrictStep (κ : RootedLabeling x Λ) (h : x ⋖ a) (r : ArrowChain a y)
    (c : ArrowChain y z) :
    rootedLabels (LexShelling.restrictStep κ h) r c = rootedLabels κ (covCons h r) c := by
  induction c with
  | nil => rfl
  | cons f hf c ih => exact congrArg (_ :: ·) (ih _)

theorem rootedLabels_covCons (κ : RootedLabeling x Λ) (h : x ⋖ a) (c : ArrowChain a z) :
    rootedLabels κ (.nil x) (covCons h c) =
      κ (.nil x) (covHom h) :: rootedLabels (LexShelling.restrictStep κ h) (.nil a) c := by
  rw [rootedLabels_restrictStep]
  rfl

variable [Preorder Λ]

theorem IsCLLabeling.restrictStep {κ : RootedLabeling x Λ} (hκ : IsCLLabeling κ) (h : x ⋖ a) :
    IsCLLabeling (LexShelling.restrictStep κ h) := by
  intro y z r hr m
  obtain ⟨c, hc, hi, hu⟩ := hκ (covCons h r) ((isSaturated_covCons h r).mpr hr) m
  refine ⟨c, hc, by rwa [IsRising, rootedLabels_restrictStep], fun d hd hd' hne => ?_⟩
  rw [IsRising, rootedLabels_restrictStep, rootedLabels_restrictStep]
  exact hu d hd hd' hne

/-- A chain is rising if the chain without its first step is rising and the first label is smaller
than the second one. -/
theorem isRising_covCons_iff {κ : RootedLabeling x Λ} (h : x ⋖ a) {c : ArrowChain a z}
    (hc : c.IsSaturated) :
    IsRising κ (.nil x) (covCons h c) ↔ IsRising (LexShelling.restrictStep κ h) (.nil a) c ∧
      ∀ (b : Q) (hb : a ⋖ b) (d : ArrowChain b z), c = covCons hb d →
        κ (.nil x) (covHom h) < LexShelling.restrictStep κ h (.nil a) (covHom hb) := by
  rw [IsRising, rootedLabels_covCons, IsRising]
  cases c with
  | nil => exact iff_of_true (List.isChain_singleton _) ⟨List.isChain_nil, fun b hb d e => by
      exact (hb.ne (IsAcyclicCat.obj_eq (covHom hb) d.comp)).elim⟩
  | @cons _ y _ f hf c =>
    rw [rootedLabels_cons, List.isChain_cons_cons, and_comm]
    refine and_congr_right fun _ => ⟨fun h' b hb d e => ?_, fun h' => ?_⟩
    · obtain ⟨rfl, -⟩ := cons.inj e
      exact h'
    · exact h' y ((indecomposable_iff_covBy f).mp hc.1) c rfl

/-- **CL-labelings and first steps.** Let `κ` be a labeling with roots from `x`. Assume that the
labels above every step `x ⋖ a` form a CL-labeling, and that for every `z > x` there is a step
`x ⋖ a ≤ z` such that

* `κ (x ⋖ a) < κ (a ⋖ b)` for all `b` with `a ⋖ b ≤ z`;
* for all `b ≠ a` with `x ⋖ b ≤ z` the label `κ (x ⋖ a)` is smaller than `κ (x ⋖ b)`, and there is
  a step `b ⋖ w ≤ z` whose label is not greater than `κ (x ⋖ b)`.

Then `κ` is a CL-labeling. -/
theorem isCLLabeling_of_first_step [Finite Q] {κ : RootedLabeling x Λ}
    (h₁ : ∀ a (ha : x ⋖ a), IsCLLabeling (LexShelling.restrictStep κ ha))
    (h₂ : ∀ z, x < z → ∃ (a : Q) (ha : x ⋖ a), a ≤ z ∧
      (∀ b (hb : a ⋖ b), b ≤ z → κ (.nil x) (covHom ha) <
        LexShelling.restrictStep κ ha (.nil a) (covHom hb)) ∧
      ∀ b (hb : x ⋖ b), b ≤ z → b ≠ a → κ (.nil x) (covHom ha) < κ (.nil x) (covHom hb) ∧
        ∃ (w : Q) (hw : b ⋖ w), w ≤ z ∧ ¬ κ (.nil x) (covHom hb) <
          LexShelling.restrictStep κ hb (.nil b) (covHom hw)) :
    IsCLLabeling κ := by
  intro y z r hr m
  cases r with
  | @cons _ a _ f hf r =>
    have ha : x ⋖ a := (indecomposable_iff_covBy f).mp hr.1
    obtain ⟨c, hc, hi, hu⟩ := h₁ a ha r hr.2 m
    refine ⟨c, hc, ?_, fun d hd hd' hne => ?_⟩
    · rwa [IsRising, rootedLabels_restrictStep] at hi
    · have := hu d hd hd' hne
      rwa [IsRising, rootedLabels_restrictStep, rootedLabels_restrictStep] at this
  | nil =>
    by_cases hxz : x = z
    · subst hxz
      exact ⟨.nil x, ⟨trivial, Subsingleton.elim _ _⟩, List.isChain_nil,
        fun d _ _ hne => (hne d.eq_nil).elim⟩
    obtain ⟨a, ha, haz, h₃, h₄⟩ := h₂ z (lt_of_le_of_ne (leOfHom m) hxz)
    obtain ⟨c, ⟨hc, -⟩, hi, hu⟩ := h₁ a ha (.nil a) trivial (homOfLE haz)
    refine ⟨covCons ha c, ⟨(isSaturated_covCons _ _).mpr hc, Subsingleton.elim _ _⟩,
      (isRising_covCons_iff ha hc).mpr ⟨hi, fun b hb d _ => h₃ b hb d.le⟩, ?_⟩
    intro d hd _ hne
    obtain ⟨b, hb, d, rfl, hd'⟩ := exists_eq_covCons hd hxz
    rw [rootedLabels_covCons, rootedLabels_covCons, lexPrec_cons_cons, isRising_covCons_iff hb hd']
    by_cases hba : b = a
    · subst hba
      obtain ⟨h₅, h₆⟩ := hu d hd' (Subsingleton.elim _ _) (by rintro rfl; exact hne rfl)
      exact ⟨fun h' => h₅ h'.1, Or.inr ⟨rfl, h₆⟩⟩
    · obtain ⟨h₅, w, hw, hwz, h₆⟩ := h₄ b hb d.le hba
      refine ⟨fun ⟨h₇, h₈⟩ => ?_, Or.inl h₅⟩
      obtain ⟨g, hg, -⟩ := exists_isSaturated (homOfLE hwz)
      have hg' := (isSaturated_covCons hw g).mpr hg
      have hbz : b ≠ z := (hw.lt.trans_le hwz).ne
      obtain ⟨w', hw', d', rfl, -⟩ := exists_eq_covCons hd' hbz
      have h₉ := h₈ w' hw' d' rfl
      have hl := ((h₁ b hb).isRootedLexLeast_iff (r := .nil b) trivial hd').mpr h₇ _ hg'
        (Subsingleton.elim _ _)
      by_cases he : covCons hw g = covCons hw' d'
      · obtain rfl := eq_of_covCons_eq he
        exact h₆ h₉
      · have := hl he
        rw [rootedLabels_covCons, rootedLabels_covCons, lexPrec_cons_cons] at this
        rcases this with h' | ⟨h', -⟩
        · exact h₆ (h₉.trans h')
        · exact h₆ (h' ▸ h₉)

/-- In a CL-labeling the first label of the rising chain of `[x, z]` is smaller than the labels of
the other first steps. -/
theorem IsCLLabeling.lt_of_isRising {κ : RootedLabeling x Λ} (h : IsCLLabeling κ) {b : Q}
    {hb : x ⋖ b} {c : ArrowChain b z} (hc : c.IsSaturated)
    (hi : IsRising κ (.nil x) (covCons hb c)) (ha : x ⋖ a) (haz : a ≤ z) (hne : a ≠ b) :
    κ (.nil x) (covHom hb) < κ (.nil x) (covHom ha) := by
  obtain ⟨e, ⟨he, -⟩, hie, -⟩ := h.restrictStep ha (.nil a) trivial (homOfLE haz)
  have hc' := (isSaturated_covCons hb c).mpr hc
  have he' := (isSaturated_covCons ha e).mpr he
  have hlt := (h.isRootedLexLeast_iff (r := .nil x) trivial hc').mpr hi _ he'
    (Subsingleton.elim _ _) fun h' => hne (eq_of_covCons_eq h')
  rw [rootedLabels_covCons, rootedLabels_covCons, lexPrec_cons_cons] at hlt
  refine hlt.resolve_right fun ⟨h₁, h₂⟩ => ?_
  have hr : IsRising κ (.nil x) (covCons ha e) := by
    refine (isRising_covCons_iff ha he).mpr ⟨hie, fun w hw d hd => ?_⟩
    subst hd
    cases c with
    | nil => exact (not_lexPrec_nil_left _ h₂).elim
    | @cons _ v _ f hf c =>
      have hv : b ⋖ v := (indecomposable_iff_covBy f).mp hc.1
      have h₃ := ((isRising_covCons_iff hb hc).mp hi).2 v hv c rfl
      have h₂ : LexPrec (rootedLabels _ (.nil b) (covCons hv c)) _ := h₂
      rw [rootedLabels_covCons, rootedLabels_covCons, lexPrec_cons_cons] at h₂
      rw [← h₁]
      rcases h₂ with h₂ | ⟨h₂, -⟩
      · exact h₃.trans h₂
      · exact h₂ ▸ h₃
  have hlt' := (h.isRootedLexLeast_iff (r := .nil x) trivial he').mpr hr _ hc'
    (Subsingleton.elim _ _) fun h' => hne (eq_of_covCons_eq h').symm
  rw [rootedLabels_covCons, rootedLabels_covCons, lexPrec_cons_cons] at hlt'
  rcases hlt' with h' | ⟨-, h'⟩
  · exact (h₁ ▸ h').false
  · exact h'.asymm h₂

open Classical in
/-- The rooted labeling with the labels `φ a` for the steps `x ⋖ a` and the labelings `κ' a` above
these steps. -/
noncomputable def glueLabeling (φ : Q → Λ) (κ' : ∀ a, x ⋖ a → RootedLabeling a Λ) :
    RootedLabeling x Λ
  | _, z, .nil _, _ => φ z
  | _, z, .cons (y := a) _ _ r, f => if h : x ⋖ a then κ' a h r f else φ z

omit [Preorder Λ] in
theorem restrictStep_glueLabeling (φ : Q → Λ) (κ' : ∀ a, x ⋖ a → RootedLabeling a Λ)
    (h : x ⋖ a) : LexShelling.restrictStep (glueLabeling φ κ') h = κ' a h := by
  funext y z r f
  exact dite_eq_left h

end Restrict

/-! ### From recursive atom orderings to CL-labelings -/

section OfOrder

variable {x : Q}

omit [PartialOrder Q] in
/-- Integers for the elements of two lists: increasing along the lists, smaller than `k` for the
first list and greater than `k` for the second one. -/
theorem exists_int_labels {m₁ m₂ : List Q} (h : (m₁ ++ m₂).Nodup) (k : ℤ) : ∃ φ : Q → ℤ,
    (m₁ ++ m₂).Pairwise (fun a b => φ a < φ b) ∧ (∀ z ∈ m₁, φ z < k) ∧ ∀ z ∈ m₂, k < φ z := by
  classical
  have hd := (List.nodup_append.mp h).2.2
  have hidx : ∀ m : List Q, m.Nodup → m.Pairwise fun a b => m.idxOf a < m.idxOf b := fun m hm =>
    List.pairwise_iff_getElem.mpr fun i j hi hj hij => by
      rwa [hm.idxOf_getElem, hm.idxOf_getElem]
  let φ : Q → ℤ := fun z =>
    if z ∈ m₁ then k - m₁.length + m₁.idxOf z else k + 1 + m₂.idxOf z
  have h₁ : ∀ z ∈ m₁, φ z = k - m₁.length + m₁.idxOf z := fun z hz => ite_eq_left hz
  have h₂ : ∀ z ∈ m₂, φ z = k + 1 + m₂.idxOf z := fun z hz =>
    ite_eq_right fun hz' => hd z hz' z hz rfl
  have h₃ : ∀ z ∈ m₁, φ z < k := fun z hz => by
    have := List.idxOf_lt_length_iff.mpr hz
    rw [h₁ z hz]
    omega
  have h₄ : ∀ z ∈ m₂, k < φ z := fun z hz => by
    rw [h₂ z hz]
    omega
  refine ⟨φ, List.pairwise_append.mpr ⟨?_, ?_, fun a ha b hb => (h₃ a ha).trans (h₄ b hb)⟩,
    h₃, h₄⟩
  · refine (hidx m₁ (List.nodup_append.mp h).1).imp_of_mem fun ha hb hab => ?_
    rw [h₁ _ ha, h₁ _ hb]
    omega
  · refine (hidx m₂ (List.nodup_append.mp h).2.1).imp_of_mem fun ha hb hab => ?_
    rw [h₂ _ ha, h₂ _ hb]
    omega

omit [PartialOrder Q] in
/-- In a list along which `φ` increases, the predecessors of `a` are the elements with smaller
values. -/
theorem mem_left_iff {φ : Q → ℤ} {l u v : List Q} {a c : Q}
    (hφ : l.Pairwise fun a b => φ a < φ b) (hl : l = u ++ a :: v) :
    c ∈ u ↔ c ∈ l ∧ φ c < φ a := by
  subst hl
  obtain ⟨-, h₂, h₃⟩ := List.pairwise_append.mp hφ
  constructor
  · exact fun h => ⟨List.mem_append_left _ h, h₃ c h a List.mem_cons_self⟩
  · rintro ⟨h, hlt⟩
    rcases List.mem_append.mp h with h | h
    · exact h
    · rcases List.mem_cons.mp h with rfl | h
      · exact (lt_irrefl _ hlt).elim
      · exact ((List.pairwise_cons.mp h₂).1 c h).asymm hlt |>.elim

/-- **A recursive atom ordering gives a CL-labeling** (Björner and Wachs). The labels are integers.
The labels `φ a` of the steps from `x` can be any integers that increase along the ordering. -/
theorem IsRecursiveAtomOrder.exists_isCLLabeling [Finite Q] {l : List Q}
    (h : IsRecursiveAtomOrder x l) (φ : Q → ℤ) (hφ : l.Pairwise fun a b => φ a < φ b) :
    ∃ κ : RootedLabeling x ℤ, (∀ a (ha : x ⋖ a), κ (.nil x) (covHom ha) = φ a) ∧
      IsCLLabeling κ := by
  induction h generalizing φ with
  | @intro x l next nodup mem_iff step initial link ih =>
    have hex : ∀ a, x ⋖ a → ∃ (φ' : Q → ℤ) (κ' : RootedLabeling a ℤ),
        (∀ b (hb : a ⋖ b), κ' (.nil a) (covHom hb) = φ' b) ∧ IsCLLabeling κ' ∧
        (∀ b, a ⋖ b → (∃ c, x ⋖ c ∧ φ c < φ a ∧ c < b) → φ' b < φ a) ∧
        ∀ b, a ⋖ b → (¬ ∃ c, x ⋖ c ∧ φ c < φ a ∧ c < b) → φ a < φ' b := by
      intro a ha
      obtain ⟨u, v, hl⟩ := List.append_of_mem ((mem_iff a).mpr ha)
      obtain ⟨m₁, m₂, hn, h₁, h₂⟩ := initial u a v hl
      have hpred : ∀ c, c ∈ u ↔ x ⋖ c ∧ φ c < φ a := fun c => by
        rw [mem_left_iff hφ hl, mem_iff]
      have hna : (next a).Nodup ∧ ∀ b, b ∈ next a ↔ a ⋖ b := by
        cases step a ha with
        | intro _ h₁ h₂ => exact ⟨h₁, h₂⟩
      obtain ⟨φ', hφ', h₃, h₄⟩ := exists_int_labels (hn ▸ hna.1) (φ a)
      obtain ⟨κ', h₅, h₆⟩ := ih a ha φ' (hn ▸ hφ')
      refine ⟨φ', κ', h₅, h₆, fun b hb ⟨c, hc, hca, hcb⟩ => ?_, fun b hb hno => ?_⟩
      · have hb' := (hna.2 b).mpr hb
        rw [hn, List.mem_append] at hb'
        exact h₃ b (hb'.resolve_right fun hb' => h₂ b hb' c ((hpred c).mpr ⟨hc, hca⟩) hcb)
      · have hb' := (hna.2 b).mpr hb
        rw [hn, List.mem_append] at hb'
        refine h₄ b (hb'.resolve_left fun hb' => hno ?_)
        obtain ⟨c, hc, hcb⟩ := h₁ b hb'
        exact ⟨c, ((hpred c).mp hc).1, ((hpred c).mp hc).2, hcb⟩
    choose φ' κ' h₁ h₂ h₃ h₄ using hex
    refine ⟨glueLabeling φ κ', fun _ _ => rfl, isCLLabeling_of_first_step (fun a ha => ?_)
      fun z hz => ?_⟩
    · rw [restrictStep_glueLabeling]
      exact h₂ a ha
    · obtain ⟨a, ⟨ha, haz⟩, hmin⟩ := Set.exists_min_image {a | x ⋖ a ∧ a ≤ z} φ (Set.toFinite _)
        (exists_covBy_le_of_lt hz)
      have hinj : ∀ b, x ⋖ b → b ≤ z → b ≠ a → φ a < φ b := fun b hb hbz hne => by
        refine lt_of_le_of_ne (hmin b ⟨hb, hbz⟩) fun he => ?_
        obtain ⟨u, v, hl⟩ := List.append_of_mem ((mem_iff a).mpr ha)
        have hbl := (mem_iff b).mpr hb
        have h' := hφ
        rw [hl] at hbl h'
        rcases List.mem_append.mp hbl with h | h
        · exact ((List.pairwise_append.mp h').2.2 b h a List.mem_cons_self).ne' he
        · rcases List.mem_cons.mp h with rfl | h
          · exact hne rfl
          · exact ((List.pairwise_cons.mp (List.pairwise_append.mp h').2.1).1 b h).ne he
      refine ⟨a, ha, haz, fun b hb hbz => ?_, fun b hb hbz hne => ⟨hinj b hb hbz hne, ?_⟩⟩
      · rw [restrictStep_glueLabeling, h₁]
        refine h₄ a ha b hb ?_
        rintro ⟨c, hc, hca, hcb⟩
        exact (hmin c ⟨hc, (hcb.trans_le hbz).le⟩).not_gt hca
      · obtain ⟨u, v, hl⟩ := List.append_of_mem ((mem_iff b).mpr hb)
        have hau : a ∈ u := (mem_left_iff hφ hl).mpr ⟨(mem_iff a).mpr ha, hinj b hb hbz hne⟩
        have haz' : a < z := lt_of_le_of_ne haz (by
          rintro rfl
          exact ha.2 hb.lt (lt_of_le_of_ne hbz hne))
        have hbz' : b < z := lt_of_le_of_ne hbz (by
          rintro rfl
          exact hb.2 ha.lt haz')
        obtain ⟨w, hw, hwz, c, hc, hcw⟩ := link u b v hl a hau z hbz' haz'
        refine ⟨w, hw, hwz, ?_⟩
        rw [restrictStep_glueLabeling, h₁]
        have hc' := (mem_left_iff hφ hl).mp hc
        exact (h₃ b hb w hw ⟨c, (mem_iff c).mp hc'.1, hc'.2, hcw⟩).not_gt

end OfOrder

/-! ### From CL-labelings to recursive atom orderings -/

section ToOrder

variable {Λ : Type w} [Preorder Λ]

omit [PartialOrder Q] in
/-- A finite set can be listed such that a function to a preorder does not decrease. -/
theorem exists_list_of_preorder {S : Set Q} (hS : S.Finite) (f : Q → Λ) :
    ∃ l : List Q, l.Nodup ∧ (∀ a, a ∈ l ↔ a ∈ S) ∧ l.Pairwise fun a b => ¬ f b < f a := by
  have := hS.to_subtype
  obtain ⟨n, e, he⟩ := exists_equiv_fin_lexPrec fun a : S => [f a]
  refine ⟨List.ofFn fun i => (e i).1, List.nodup_ofFn.mpr (Subtype.val_injective.comp e.injective),
    fun a => ?_, List.pairwise_ofFn.mpr fun i j hij hlt => hij.not_gt (he j i ?_)⟩
  · rw [List.mem_ofFn]
    exact ⟨fun ⟨i, hi⟩ => hi ▸ (e i).2, fun ha => ⟨e.symm ⟨a, ha⟩, by simp⟩⟩
  · exact lexPrec_cons_cons.mpr (Or.inl hlt)

/-- **A CL-labeling gives a recursive atom ordering** (Björner and Wachs). The labels are in any
preorder. The ordering `m₁ ++ m₂` of the elements that cover `x` can be chosen such that no label is
greater than a later one, and such that a given set `U` of these elements that is closed upwards
with respect to the labels comes last. -/
theorem IsCLLabeling.exists_isRecursiveAtomOrder [Finite Q] {x : Q} {κ : RootedLabeling x Λ}
    (h : IsCLLabeling κ) (U : Q → Prop) (hU : ∀ a b (ha : x ⋖ a) (hb : x ⋖ b), U a →
      κ (.nil x) (covHom ha) < κ (.nil x) (covHom hb) → U b) :
    ∃ m₁ m₂ : List Q, IsRecursiveAtomOrder x (m₁ ++ m₂) ∧ (∀ a ∈ m₁, ¬ U a) ∧ ∀ a ∈ m₂, U a := by
  classical
  induction x using WellFoundedGT.induction generalizing U with
  | ind x ih =>
    by_cases hx : ∃ a, x ⋖ a
    swap
    · push Not at hx
      exact ⟨[], [], .intro (fun _ => []) List.nodup_nil (by simpa using hx)
        (fun a ha => (hx a ha).elim) (by simp) (by simp), by simp, by simp⟩
    obtain ⟨a₀, ha₀⟩ := hx
    -- the labels of the steps from `x`
    let f : Q → Λ := fun a => if ha : x ⋖ a then κ (.nil x) (covHom ha) else
      κ (.nil x) (covHom ha₀)
    have hf : ∀ a (ha : x ⋖ a), κ (.nil x) (covHom ha) = f a := fun a ha => by
      simp only [f, ha, dite_true]
    obtain ⟨m₁, hm₁, hmem₁, hp₁⟩ := exists_list_of_preorder
      (S := {a | x ⋖ a ∧ ¬ U a}) (Set.toFinite _) f
    obtain ⟨m₂, hm₂, hmem₂, hp₂⟩ := exists_list_of_preorder
      (S := {a | x ⋖ a ∧ U a}) (Set.toFinite _) f
    have hp : (m₁ ++ m₂).Pairwise fun a b => ¬ f b < f a :=
      List.pairwise_append.mpr ⟨hp₁, hp₂, fun a ha b hb hlt => by
        obtain ⟨ha, ha'⟩ := (hmem₁ a).mp ha
        obtain ⟨hb, hb'⟩ := (hmem₂ b).mp hb
        exact ha' (hU b a hb ha hb' (by rwa [hf, hf]))⟩
    have hmem : ∀ a, a ∈ m₁ ++ m₂ ↔ x ⋖ a := fun a => by
      rw [List.mem_append, hmem₁, hmem₂]
      exact ⟨fun h => h.elim And.left And.left, fun h => (em (U a)).symm.imp (⟨h, ·⟩) (⟨h, ·⟩)⟩
    have hnd : (m₁ ++ m₂).Nodup := List.nodup_append.mpr ⟨hm₁, hm₂, fun a ha b hb hab =>
      ((hmem₁ a).mp ha).2 (hab ▸ ((hmem₂ b).mp hb).2)⟩
    -- an element with a smaller label comes earlier
    have hleft : ∀ {u a v b}, m₁ ++ m₂ = u ++ a :: v → x ⋖ b → f b < f a → b ∈ u := by
      intro u a v b hl hb hlt
      have hbl := (hmem b).mpr hb
      rw [hl] at hbl hp
      refine (List.mem_append.mp hbl).resolve_right fun h' => ?_
      rcases List.mem_cons.mp h' with rfl | h'
      · exact hlt.false
      · exact (List.pairwise_cons.mp (List.pairwise_append.mp hp).2.1).1 b h' hlt
    have hright : ∀ {u a v b}, m₁ ++ m₂ = u ++ a :: v → b ∈ u → x ⋖ b ∧ b ≠ a ∧ ¬ f a < f b := by
      intro u a v b hl hb
      refine ⟨(hmem b).mp (hl ▸ List.mem_append_left _ hb), fun hba => ?_, ?_⟩
      · rw [hl] at hnd
        exact (List.nodup_append.mp hnd).2.2 b hb a List.mem_cons_self hba
      · rw [hl] at hp
        exact (List.pairwise_append.mp hp).2.2 b hb a List.mem_cons_self
    -- the two labels of a chain with two steps
    have key : ∀ {a z} (ha : x ⋖ a) (hz : a ⋖ z),
        ¬ f a < LexShelling.restrictStep κ ha (.nil a) (covHom hz) →
          ∃ b, x ⋖ b ∧ f b < f a ∧ b < z := by
      intro a z ha hz hnot
      obtain ⟨c, ⟨hc, -⟩, hi, -⟩ := h (.nil x) trivial (homOfLE (ha.lt.trans hz.lt).le)
      obtain ⟨b, hb, c, rfl, hc'⟩ := exists_eq_covCons hc (ha.lt.trans hz.lt).ne
      have hba : a ≠ b := by
        rintro rfl
        obtain ⟨w, hw, d, rfl, -⟩ := exists_eq_covCons hc' hz.ne
        obtain rfl := (hz.eq_or_eq hw.le d.le).resolve_left hw.ne'
        have := ((isRising_covCons_iff ha hc').mp hi).2 w hw d rfl
        rw [hf] at this
        exact hnot this
      refine ⟨b, hb, by simpa only [hf] using h.lt_of_isRising hc' hi ha hz.le hba,
        lt_of_le_of_ne c.le ?_⟩
      rintro rfl
      exact hb.2 ha.lt hz.lt
    have hstep : ∀ a (ha : x ⋖ a), ∃ n₁ n₂ : List Q, IsRecursiveAtomOrder a (n₁ ++ n₂) ∧
        (∀ z ∈ n₁, ¬ ∀ hz : a ⋖ z, f a < LexShelling.restrictStep κ ha (.nil a) (covHom hz)) ∧
        ∀ z ∈ n₂, ∀ hz : a ⋖ z, f a < LexShelling.restrictStep κ ha (.nil a) (covHom hz) :=
      fun a ha => ih a ha.lt (h.restrictStep ha) (fun z => ∀ hz : a ⋖ z,
        f a < LexShelling.restrictStep κ ha (.nil a) (covHom hz))
        fun b c hb hc hUb hbc _ => (hUb hb).trans hbc
    choose n₁ n₂ hn hn₁ hn₂ using hstep
    refine ⟨m₁, m₂, .intro (fun a => if ha : x ⋖ a then n₁ a ha ++ n₂ a ha else []) hnd hmem
      (fun a ha => by rw [dite_eq_left ha]; exact hn a ha) (fun u a v hl => ?_)
      (fun u a v hl b hb y hay hby => ?_), fun a ha => ((hmem₁ a).mp ha).2,
      fun a ha => ((hmem₂ a).mp ha).2⟩
    · have ha : x ⋖ a := (hmem a).mp (hl ▸ by simp)
      have hcov : ∀ z ∈ n₁ a ha ++ n₂ a ha, a ⋖ z := by
        cases hn a ha with
        | intro _ _ h₂ => exact fun z => (h₂ z).mp
      refine ⟨n₁ a ha, n₂ a ha, dite_eq_left ha, fun z hz => ?_, fun z hz b hb hbz => ?_⟩
      · obtain ⟨b, hb, hlt, hbz⟩ := key ha (hcov z (List.mem_append_left _ hz))
          fun h' => hn₁ a ha z hz fun _ => h'
        exact ⟨b, hleft hl hb hlt, hbz⟩
      · have hz' := hcov z (List.mem_append_right _ hz)
        obtain ⟨hb, hba, hnot⟩ := hright hl hb
        have hs : (ArrowChain.nil z).IsSaturated := trivial
        have hs' : (covCons hz' (.nil z)).IsSaturated := (isSaturated_covCons _ _).mpr hs
        have hr : IsRising κ (.nil x) (covCons ha (covCons hz' (.nil z))) := by
          refine (isRising_covCons_iff ha hs').mpr ⟨List.isChain_singleton _, fun w hw d hd => ?_⟩
          obtain rfl := eq_of_covCons_eq hd
          rw [hf]
          exact hn₂ a ha z hz hz'
        have := h.lt_of_isRising hs' hr hb hbz.le hba
        rw [hf, hf] at this
        exact hnot this
    · have ha : x ⋖ a := (hmem a).mp (hl ▸ by simp)
      obtain ⟨hb, hba, hnot⟩ := hright hl hb
      obtain ⟨d, ⟨hd, -⟩, hi, -⟩ := h.restrictStep ha (.nil a) trivial (homOfLE hay.le)
      obtain ⟨w, hw, d, rfl, hd'⟩ := exists_eq_covCons hd hay.ne
      obtain ⟨c, hc, hca, hcw⟩ := key ha hw fun hlt => hnot (by
        have := h.lt_of_isRising hd ((isRising_covCons_iff ha hd).mpr ⟨hi, fun w' hw' d' hd' => by
          obtain rfl := eq_of_covCons_eq hd'
          rwa [hf]⟩) hb hby.le hba
        rwa [hf, hf] at this)
      exact ⟨w, hw, d.le, c, hleft hl hc hca, hcw⟩

end ToOrder

/-! ### The equivalence -/

section Main

variable [Finite Q] {x : Q}

/-- Every element of the poset above `x` has a recursive atom ordering if `x` has one. -/
theorem IsRecursiveAtomOrder.exists_of_le {l : List Q} (h : IsRecursiveAtomOrder x l) {y : Q}
    (hxy : x ≤ y) : ∃ l', IsRecursiveAtomOrder y l' := by
  induction h with
  | @intro x l next nodup mem_iff step initial link ih =>
    rcases hxy.eq_or_lt with rfl | hlt
    · exact ⟨l, .intro next nodup mem_iff step initial link⟩
    · obtain ⟨a, ha, hay⟩ := exists_covBy_le_of_lt hlt
      exact ih a ha hay

theorem IsRecursiveAtomOrder.exists_isCLLabeling_int {l : List Q}
    (h : IsRecursiveAtomOrder x l) : ∃ κ : RootedLabeling x ℤ, IsCLLabeling κ := by
  have hl : l.Nodup := by
    cases h with
    | intro _ h => exact h
  obtain ⟨φ, hφ, -⟩ := exists_int_labels (m₁ := []) (m₂ := l) hl 0
  obtain ⟨κ, -, hκ⟩ := h.exists_isCLLabeling φ hφ
  exact ⟨κ, hκ⟩

/-- **Recursive atom orderings and CL-labelings** (Björner and Wachs). Above an element `x` of a
finite poset, not necessarily graded, there is a recursive atom ordering if and only if there is a
CL-labeling with roots from `x` and integers as labels. For the least element of a bounded poset the
right side says that the poset is CL-shellable. -/
theorem exists_isRecursiveAtomOrder_iff :
    (∃ l, IsRecursiveAtomOrder x l) ↔ ∃ κ : RootedLabeling x ℤ, IsCLLabeling κ := by
  refine ⟨fun ⟨l, h⟩ => h.exists_isCLLabeling_int, fun ⟨κ, h⟩ => ?_⟩
  obtain ⟨m₁, m₂, h, -⟩ := h.exists_isRecursiveAtomOrder (fun _ => True) fun _ _ _ _ _ _ => trivial
  exact ⟨_, h⟩

/-- Integers are sufficient as labels: if there is a CL-labeling with labels in some preorder, there
is one with integers as labels. -/
theorem IsCLLabeling.exists_int {Λ : Type w} [Preorder Λ] {κ : RootedLabeling x Λ}
    (h : IsCLLabeling κ) : ∃ κ' : RootedLabeling x ℤ, IsCLLabeling κ' := by
  obtain ⟨m₁, m₂, h, -⟩ := h.exists_isRecursiveAtomOrder (fun _ => True) fun _ _ _ _ _ _ => trivial
  exact h.exists_isCLLabeling_int

/-- **Posets with a recursive atom ordering are shellable** (Björner and Wachs). Let `P` be the
poset of the elements different from `⊥` and `⊤` of a finite poset `Q`, not necessarily graded, with
a recursive atom ordering. Then the order complex of `P` is shellable, not necessarily pure. -/
theorem IsRecursiveAtomOrder.isNonpureShellable_orderComplex [BoundedOrder Q] {P : Type u}
    [PartialOrder P] [Nonempty P] {ι : P ↪o Q} (hι : ∀ x, (∃ p, ι p = x) ↔ x ≠ ⊥ ∧ x ≠ ⊤)
    {l : List Q} (h : IsRecursiveAtomOrder (⊥ : Q) l) :
    IsNonpureShellable (orderComplex P).toPreAbstractSimplicialComplex :=
  let ⟨_, hκ⟩ := h.exists_isCLLabeling_int
  hκ.isNonpureShellable_orderComplex hι

end Main

end TopComb.LexShelling
