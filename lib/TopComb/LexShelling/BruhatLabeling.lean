module

public import TopComb.LexShelling.Products
public import TopComb.SubwordComplexes.RemovalSequences
public import TopComb.SubwordComplexes.BruhatPoset

/-!
# The CL-labeling of the dual Bruhat order

Let `v` be an element of a Coxeter group, and let `S` be a set of positions of a word `q` such that
the letters at these positions form a reduced word for `v`. A maximal chain that goes down from `v`
in the Bruhat order corresponds to a sequence of positions whose letters are removed one after the
other, such that all words that occur are reduced (`SubwordComplex.IsRemoval`). The position removed
in a step depends on the steps before it, so these labels form a labeling of the rooted steps.

* `bruhatLabeling cs q S s`: the labeling of the dual Bruhat order.
* `isCLLabeling_bruhatLabeling`: **it is a CL-labeling** (Björner and Wachs).
* `isCLShellable_dual_Icc`: the duals of the closed intervals of the Bruhat order are CL-shellable.

That the open intervals are shellable and that they are spheres is already contained in
`TopComb.BruhatPoset.isShellable_orderComplex_Ioo` and
`TopComb.BruhatPoset.nonempty_homeomorph_sphere_Ioo`; the present module describes the labels.

## References

* A. Björner, M. L. Wachs, *Bruhat order of Coxeter groups and shellability*, Adv. Math. 43 (1982),
  87–100.
-/

@[expose] public section

open Finset CategoryTheory OrderDual

universe u v

namespace TopComb.LexShelling

open AcyclicCat ArrowChain SubwordComplex BruhatPoset

variable {ι : Type u} {B W : Type v} [LinearOrder ι] [Group W] {M : CoxeterMatrix B}
  {cs : CoxeterSystem M W} {q : ι → B} {S T : Finset ι}

/-! ### Increasing removal sequences -/

/-- An increasing removal sequence is the first one in the lexicographic order. -/
theorem not_lt_of_isRemoval_pairwise {u : W} {a b : List ι} (hS : cs.IsReduced (subword q S))
    (ha : IsRemoval cs q u S a) (hb : IsRemoval cs q u S b) (hinc : b.Pairwise (· < ·)) :
    ¬ a < b := by
  induction a generalizing S b with
  | nil =>
    have h₁ := ha.length_add_eq hS
    have h₂ := hb.length_add_eq hS
    rw [List.length_nil] at h₁
    obtain rfl := List.length_eq_zero_iff.1 (show b.length = 0 by omega)
    exact lt_irrefl _
  | cons p a ih =>
    cases b with
    | nil => exact List.not_lt_nil _
    | cons s b =>
      intro hlt
      obtain ⟨ha₁, ha₂, ha₃⟩ := isRemoval_cons.1 ha
      rcases List.cons_lt_cons_iff.1 hlt with hps | ⟨rfl, hlt'⟩
      · refine (hb.isIncreasing hS hinc).not_bruhatLE sdiff_subset (hb.isReduced hS) ha₁
          (fun x hx hx' => ?_) ?_
        · have hxl : x ∈ s :: b := by simpa [hx, or_iff_not_imp_left] using hx'
          rcases List.mem_cons.1 hxl with rfl | hxl
          · exact hps
          · exact hps.trans ((List.pairwise_cons.1 hinc).1 x hxl)
        · have h₁ := isRemoval_append.1 ((List.append_nil (s :: b)).symm ▸ hb)
          rw [isRemoval_nil.1 h₁.2, cs.demazureProd_eq_wordProd_of_isReduced ha₂]
          exact ha₃.bruhatLE ha₂
      · exact ih ha₂ ha₃ (isRemoval_cons.1 hb).2.2 (List.pairwise_cons.1 hinc).2 hlt'

/-- Every element below the product of a reduced word is given by an increasing removal sequence. -/
theorem exists_isRemoval_pairwise {u : W} (hS : cs.IsReduced (subword q S))
    (hu : cs.BruhatLE u (cs.wordProd (subword q S))) :
    ∃ l, IsRemoval cs q u S l ∧ l.Pairwise (· < ·) := by
  obtain ⟨T, hTS, hT, rfl, hinc⟩ := exists_isIncreasing hS hu
  suffices h : ∃ l, IsRemoval cs q (cs.wordProd (subword q T)) S l ∧ l.Pairwise (· < ·) ∧
      ∀ x ∈ l, x ∈ S \ T from ⟨h.choose, h.choose_spec.1, h.choose_spec.2.1⟩
  clear hS hu
  induction hn : (S \ T).card generalizing S with
  | zero =>
    have h : S ⊆ T := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hn)
    obtain rfl := h.antisymm hTS
    exact ⟨[], rfl, .nil, by simp⟩
  | succ n ih =>
    have hne : (S \ T).Nonempty := card_pos.mp (by omega)
    obtain ⟨hpS, hpT⟩ := mem_sdiff.mp ((S \ T).min'_mem hne)
    have hmin : ∀ x ∈ S, x ∉ T → (S \ T).min' hne ≤ x := fun x hx hx' =>
      min'_le _ _ (mem_sdiff.mpr ⟨hx, hx'⟩)
    generalize (S \ T).min' hne = p at hpS hpT hmin
    have hT' : T ⊆ S.erase p := fun x hx => mem_erase.mpr ⟨fun e => hpT (e ▸ hx), hTS hx⟩
    have hcard : (S.erase p \ T).card = n := by
      rw [erase_sdiff_comm, card_erase_of_mem (mem_sdiff.mpr ⟨hpS, hpT⟩), hn, Nat.add_sub_cancel]
    have hinc' : IsIncreasing cs q (S.erase p) T := fun r hr hrT => by
      have hpr : p < r :=
        lt_of_le_of_ne (hmin r (mem_of_mem_erase hr) hrT) (ne_of_mem_erase hr).symm
      have e : (S.erase p).filter (r ≤ ·) = S.filter (r ≤ ·) := by
        ext x
        simp only [mem_filter, mem_erase, and_assoc]
        exact and_iff_right_of_imp fun h => (hpr.trans_le h.2).ne'
      rw [e]
      exact hinc r (mem_of_mem_erase hr) hrT
    have hred : cs.IsReduced (subword q (S.erase p)) := by
      by_cases hne' : (S.erase p \ T).Nonempty
      · obtain ⟨hr, hrT⟩ := mem_sdiff.mp ((S.erase p \ T).min'_mem hne')
        have h := hinc' _ hr hrT
        convert h using 2
        refine (union_subset hT' (filter_subset _ _)).antisymm' fun x hx => ?_
        by_cases hxT : x ∈ T
        · exact mem_union_left _ hxT
        · exact mem_union_right _ (mem_filter.mpr ⟨hx, min'_le _ _ (mem_sdiff.mpr ⟨hx, hxT⟩)⟩)
      · have h : S.erase p ⊆ T :=
          sdiff_eq_empty_iff_subset.mp (not_nonempty_iff_eq_empty.mp hne')
        rwa [h.antisymm hT']
    obtain ⟨l, h₁, h₂, h₃⟩ := ih hT' hinc' hcard
    refine ⟨p :: l, ⟨hpS, hred, h₁⟩, List.pairwise_cons.mpr ⟨fun x hx => ?_, h₂⟩, fun x hx => ?_⟩
    · obtain ⟨h₄, h₅⟩ := mem_sdiff.mp (h₃ x hx)
      exact lt_of_le_of_ne (hmin x (mem_of_mem_erase h₄) h₅) (ne_of_mem_erase h₄).symm
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact mem_sdiff.mpr ⟨hpS, hpT⟩
      · obtain ⟨h₄, h₅⟩ := mem_sdiff.mp (h₃ x hx)
        exact mem_sdiff.mpr ⟨mem_of_mem_erase h₄, h₅⟩

/-! ### The labeling -/

section Labeling

variable (cs q)

open scoped Classical in
/-- The position in `S` whose removal gives a word for `y`; `⊤` if there is none. -/
noncomputable def removedPosition (S : Finset ι) (y : (BruhatPoset cs)ᵒᵈ) : WithTop ι :=
  (S.filter fun p => cs.wordProd (subword q (S.erase p)) = val (ofDual y)).min

open scoped Classical in
/-- The positions that are left in a step to `y`. -/
noncomputable def stepPositions (S : Finset ι) (y : (BruhatPoset cs)ᵒᵈ) : Finset ι :=
  S.filter fun p => cs.wordProd (subword q (S.erase p)) ≠ val (ofDual y)

/-- The positions that are left after the steps of a chain. -/
noncomputable def restPositions : {x z : (BruhatPoset cs)ᵒᵈ} → Finset ι → ArrowChain x z → Finset ι
  | _, _, S, .nil _ => S
  | _, _, S, .cons (y := y) _ _ c => restPositions (stepPositions cs q S y) c

/-- The positions that are removed in the steps of a chain. -/
noncomputable def positionLabels :
    {x z : (BruhatPoset cs)ᵒᵈ} → Finset ι → ArrowChain x z → List (WithTop ι)
  | _, _, _, .nil _ => []
  | _, _, S, .cons (y := y) _ _ c =>
    removedPosition cs q S y :: positionLabels (stepPositions cs q S y) c

/-- **The labels of the dual Bruhat order** (Björner and Wachs). Let `S` give a reduced word for
`s`. The label of a step with a given root from `s` is the position of the letter that is removed
from the word that is left after the steps of the root. -/
noncomputable def bruhatLabeling (S : Finset ι) (s : (BruhatPoset cs)ᵒᵈ) :
    RootedLabeling s (WithTop ι) :=
  fun _ y r _ => removedPosition cs q (restPositions cs q S r) y

variable {cs q}

theorem restPositions_append {x y z : (BruhatPoset cs)ᵒᵈ} (S : Finset ι) (a : ArrowChain x y)
    (b : ArrowChain y z) :
    restPositions cs q S (a ++ b) = restPositions cs q (restPositions cs q S a) b := by
  induction a generalizing S with
  | nil => rfl
  | cons f hf a ih => exact ih _ b

theorem rootedLabels_bruhatLabeling {s x z : (BruhatPoset cs)ᵒᵈ} (r : ArrowChain s x)
    (c : ArrowChain x z) : rootedLabels (bruhatLabeling cs q S s) r c =
      positionLabels cs q (restPositions cs q S r) c := by
  induction c with
  | nil => rfl
  | cons f hf c ih =>
    rw [rootedLabels_cons, ih, restPositions_append]
    rfl

/-- The positions in `S` give a reduced word for `x`. -/
def IsWordFor (cs : CoxeterSystem M W) (q : ι → B) (S : Finset ι) (x : (BruhatPoset cs)ᵒᵈ) : Prop :=
  cs.IsReduced (subword q S) ∧ cs.wordProd (subword q S) = val (ofDual x)

variable {x y z : (BruhatPoset cs)ᵒᵈ}

open scoped Classical in
/-- The labels and the positions that are left if the letter at `p` is removed. -/
theorem removal_step (hS : IsWordFor cs q S x) {p : ι} (hp : p ∈ S)
    (h : IsWordFor cs q (S.erase p) y) :
    x ⋖ y ∧ removedPosition cs q S y = p ∧ stepPositions cs q S y = S.erase p := by
  have hcard : ∀ {p'}, p' ∈ S → cs.wordProd (subword q (S.erase p')) = val (ofDual y) →
      p' = p := fun {p'} hp' e => by
    refine eq_of_wordProd_erase_eq hS.1 hp' hp ?_ (e.trans h.2.symm)
    have h₁ := card_eq_length h.1
    rw [h.2, ← e, card_erase_of_mem hp, ← card_erase_of_mem hp'] at h₁
    rw [CoxeterSystem.IsReduced, ← h₁, length_subword]
  refine ⟨?_, ?_, ?_⟩
  · refine ofDual_covBy_ofDual_iff.mp (BruhatPoset.covBy_iff.mpr ⟨?_, ?_⟩)
    · rw [BruhatPoset.le_iff, ← hS.2, ← h.2]
      exact bruhatLE_of_subset hS.1 (erase_subset _ _)
    · rw [← hS.2, ← h.2, ← card_eq_length hS.1, ← card_eq_length h.1, card_erase_add_one hp]
  · rw [removedPosition, show (S.filter fun p' => cs.wordProd (subword q (S.erase p')) =
      val (ofDual y)) = {p} from ?_, min_singleton]
    ext p'
    rw [mem_filter, mem_singleton]
    exact ⟨fun h => hcard h.1 h.2, fun e => e ▸ ⟨hp, h.2⟩⟩
  · ext p'
    rw [stepPositions, mem_filter, mem_erase, and_comm]
    refine and_congr_left fun hp' => not_congr ⟨hcard hp', ?_⟩
    rintro rfl
    exact h.2

/-- Every covering relation is the removal of a letter. -/
theorem exists_removal_step (hS : IsWordFor cs q S x) (hxy : x ⋖ y) :
    ∃ p ∈ S, IsWordFor cs q (S.erase p) y := by
  obtain ⟨h₁, h₂⟩ := BruhatPoset.covBy_iff.mp (ofDual_covBy_ofDual_iff.mpr hxy)
  rw [BruhatPoset.le_iff, ← hS.2] at h₁
  rw [← hS.2, ← card_eq_length hS.1] at h₂
  obtain ⟨p, hp, h₃, h₄⟩ := exists_erase_of_bruhatLE hS.1 h₁ fun e => by
    rw [e, ← card_eq_length hS.1] at h₂
    omega
  refine ⟨p, hp, h₃, ?_⟩
  by_contra hne
  have h₅ := CoxeterSystem.BruhatLE.length_lt_of_ne h₄ fun e => hne e.symm
  rw [← card_eq_length h₃] at h₅
  have h₆ := card_erase_add_one hp
  omega

/-- **The labels of a saturated chain** form a removal sequence. -/
theorem exists_isRemoval_positionLabels (hS : IsWordFor cs q S x) {c : ArrowChain x z}
    (hc : c.IsSaturated) : ∃ l : List ι, IsRemoval cs q (val (ofDual z)) S l ∧
      positionLabels cs q S c = l.map (↑) ∧ IsWordFor cs q (restPositions cs q S c) z := by
  induction c generalizing S with
  | nil => exact ⟨[], hS.2, rfl, hS⟩
  | cons f hf c ih =>
    obtain ⟨p, hp, h⟩ := exists_removal_step hS ((indecomposable_iff_covBy f).mp hc.1)
    obtain ⟨-, h₁, h₂⟩ := removal_step hS hp h
    obtain ⟨l, h₃, h₄, h₅⟩ := ih h hc.2
    refine ⟨p :: l, ⟨hp, h.1, h₃⟩, ?_, ?_⟩
    · rw [positionLabels, h₁, h₂, h₄, List.map_cons]
    · rwa [restPositions, h₂]

/-- Every removal sequence gives a saturated chain. -/
theorem exists_isSaturated_positionLabels {l : List ι} (hS : IsWordFor cs q S x)
    (hl : IsRemoval cs q (val (ofDual z)) S l) :
    ∃ c : ArrowChain x z, c.IsSaturated ∧ positionLabels cs q S c = l.map (↑) := by
  induction l generalizing S x with
  | nil =>
    obtain rfl : x = z := ofDual.injective (val.injective (hS.2.symm.trans hl))
    exact ⟨.nil x, trivial, rfl⟩
  | cons p l ih =>
    obtain ⟨hp, h₁, h₂⟩ := isRemoval_cons.1 hl
    have h : IsWordFor cs q (S.erase p) (toDual (of cs (cs.wordProd (subword q (S.erase p))))) :=
      ⟨h₁, rfl⟩
    obtain ⟨hcov, h₃, h₄⟩ := removal_step hS hp h
    obtain ⟨c, hc, hcl⟩ := ih h h₂
    refine ⟨.cons (homOfLE hcov.le) hcov.ne c, ⟨(indecomposable_iff_covBy _).mpr hcov, hc⟩, ?_⟩
    rw [positionLabels, h₃, h₄, hcl, List.map_cons]

/-- A saturated chain is determined by its labels. -/
theorem eq_of_positionLabels_eq (hS : IsWordFor cs q S x) {c d : ArrowChain x z}
    (hc : c.IsSaturated) (hd : d.IsSaturated)
    (h : positionLabels cs q S c = positionLabels cs q S d) : c = d := by
  induction c generalizing S with
  | nil =>
    cases d with
    | nil => rfl
    | cons f hf d => exact absurd h (List.cons_ne_nil _ _).symm
  | cons f hf c ih =>
    cases d with
    | nil => exact absurd h (List.cons_ne_nil _ _)
    | cons g hg d =>
      obtain ⟨p, hp, h₁⟩ := exists_removal_step hS ((indecomposable_iff_covBy f).mp hc.1)
      obtain ⟨p', hp', h₁'⟩ := exists_removal_step hS ((indecomposable_iff_covBy g).mp hd.1)
      obtain ⟨-, h₂, h₃⟩ := removal_step hS hp h₁
      obtain ⟨-, h₂', h₃'⟩ := removal_step hS hp' h₁'
      rw [positionLabels, positionLabels, h₂, h₂', h₃, h₃'] at h
      obtain ⟨e, h⟩ := List.cons_eq_cons.mp h
      obtain rfl := WithTop.coe_injective e
      obtain rfl := ofDual.injective (val.injective (h₁.2.symm.trans h₁'.2))
      obtain rfl : f = g := Subsingleton.elim _ _
      rw [ih h₁ hc.2 hd.2 h]

/-- **The CL-labeling of the dual Bruhat order** (Björner and Wachs). Let `S` give a reduced word
for `s`. The labeling of the steps with a root from `s` by the positions of the letters that are
removed is a CL-labeling. -/
theorem isCLLabeling_bruhatLabeling {s : (BruhatPoset cs)ᵒᵈ} (hS : IsWordFor cs q S s) :
    IsCLLabeling (bruhatLabeling cs q S s) := by
  intro x z r hr m
  obtain ⟨-, -, -, hR⟩ := exists_isRemoval_positionLabels hS hr
  have hle : cs.BruhatLE (val (ofDual z))
      (cs.wordProd (subword q (restPositions cs q S r))) := by
    rw [hR.2]
    exact leOfHom m
  obtain ⟨l, hl, hinc⟩ := exists_isRemoval_pairwise hR.1 hle
  obtain ⟨c, hc, hcl⟩ := exists_isSaturated_positionLabels hR hl
  refine ⟨c, ⟨hc, Subsingleton.elim _ _⟩, ?_, fun d hd _ hne => ?_⟩
  · rw [IsRising, rootedLabels_bruhatLabeling, hcl, List.isChain_map]
    exact (hinc.imp fun h => WithTop.coe_lt_coe.mpr h).isChain
  · obtain ⟨l', hl', hdl, -⟩ := exists_isRemoval_positionLabels hR hd
    have hll : l' ≠ l := fun e => hne (eq_of_positionLabels_eq hR hd hc (by rw [hcl, hdl, e]))
    have hlt : l < l' :=
      lt_of_le_of_ne (not_lt.mp (not_lt_of_isRemoval_pairwise hR.1 hl' hl hinc)) hll.symm
    rw [IsRising, rootedLabels_bruhatLabeling, rootedLabels_bruhatLabeling, hcl, hdl]
    constructor
    · intro h
      rw [List.isChain_map] at h
      refine not_lt_of_isRemoval_pairwise hR.1 hl hl' (List.isChain_iff_pairwise.mp ?_) hlt
      exact h.imp fun _ _ h => WithTop.coe_lt_coe.mp h
    · have hp : ¬ l <+: l' := fun h => hll (h.eq_of_length (by
        have h₁ := hl.length_add_eq hR.1
        have h₂ := hl'.length_add_eq hR.1
        omega)).symm
      obtain ⟨u, a, b, t, t', hab, e, e'⟩ := lexPrec_iff_exists.mp ((lexPrec_iff_lt hp).mpr hlt)
      exact lexPrec_iff_exists.mpr ⟨u.map (↑), a, b, t.map (↑), t'.map (↑),
        WithTop.coe_lt_coe.mpr hab, by rw [e, List.map_append, List.map_cons],
        by rw [e', List.map_append, List.map_cons]⟩

/-- **The dual of a closed interval of the Bruhat order is CL-shellable** (Björner and Wachs). -/
theorem isCLShellable_dual_Icc (cs : CoxeterSystem M W) (u v : BruhatPoset cs)
    [Fact (toDual v ≤ toDual u)] : IsCLShellable (Set.Icc (toDual v) (toDual u)) := by
  obtain ⟨n, q, h₁, h₂⟩ := exists_subword cs (val v)
  have : Finite (Set.Icc (toDual v) (toDual u)) := (Set.finite_Icc _ _).to_subtype
  exact ((isCLLabeling_bruhatLabeling (s := toDual v) (q := q) (S := univ) ⟨h₁, h₂⟩).interval
    (r := .nil _) trivial).isCLShellable

end Labeling

end TopComb.LexShelling
