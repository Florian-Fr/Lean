module

public import TopComb.Shelling.ArrowChainNerve
public import TopComb.Shelling.Labeling
public import TopComb.Shelling.SpanningIndex
public import TopComb.AcyclicCat.HallTheorem

/-!
# Lexicographic shellability of nerves

Let `C` be a finite acyclic category with an initial object `s` and a terminal object `t`, such that
`C ∖ {s, t}` has an object. The maximal simplices of the nerve of `C ∖ {s, t}` correspond to the
saturated chains from `s` to `t`. Let `ℓ` be a labeling of the arrows of `C`.

## Main results

* `TopComb.AcyclicCat.HasImprovements.isShelling`: if `ℓ` has improvements, in particular if it is
  an EL-labeling or a LEX-labeling, then every linear order of the saturated chains that refines the
  lexicographic relation of the label sequences is a shelling. Chains with equal or incomparable
  label sequences may come in any order.
* `TopComb.AcyclicCat.HasImprovements.isSpanning_iff`: the spanning simplices are the mediocre
  chains; for EL-labelings these are the chains with weakly decreasing labels.
* `TopComb.AcyclicCat.isLexLabeling_iff_isShelling`: if any two saturated chains with the same
  composition are lexicographically comparable, the lexicographic order is a shelling if and only if
  `ℓ` is a LEX-labeling.
* `TopComb.AcyclicCat.HasImprovements.nonempty_homotopyEquiv_sphereWedge`,
  `TopComb.AcyclicCat.HasImprovements.exists_cohomologyBasis`,
  `TopComb.AcyclicCat.HasImprovements.moebius_eq`: the nerve is homotopy equivalent to a wedge of
  spheres, one of dimension `|c| - 2` for each mediocre chain `c` of `|c|` arrows; the elementary
  cochains of the mediocre chains are a basis of the reduced cohomology; the value of the Möbius
  function at `s ⟶ t` is the sum of `(-1) ^ |c|` over these chains.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: Section 12.2.
-/

@[expose] public section

open CategoryTheory Opposite SSet
open scoped Simplicial ContinuousMap

universe w' w v u

namespace TopComb

namespace AcyclicCat

open ArrowChain

variable {C : Type u} [Category.{v} C] {s t : C}

/-! ### Saturated chains as maximal simplices -/

/-- The saturated chains from `s` to `t`. -/
abbrev SaturatedChain (s t : C) : Type (max u v) := {c : ArrowChain s t // c.IsSaturated}

variable [IsAcyclicCat C] (hs : Limits.IsInitial s) (ht : Limits.IsTerminal t)

section Simplex

variable [hne : Nonempty (Deletion C {s, t})]

include hs ht hne in
theorem ne_of_nonempty_deletion : s ≠ t := by
  rintro rfl
  obtain ⟨x, hx⟩ := hne
  exact hx (Or.inl (IsAcyclicCat.obj_eq (ht.from x) (hs.to x)))

include hs ht hne in
/-- If there are other objects, a saturated chain from the initial to the terminal object has at
least two arrows. -/
theorem two_le_length {c : ArrowChain s t} (hc : c.IsSaturated) : 2 ≤ c.length := by
  cases c with
  | nil => exact (ne_of_nonempty_deletion hs ht rfl).elim
  | cons f hf c =>
    cases c with
    | nil =>
      obtain ⟨x, hx⟩ := hne
      rcases hc.1.2 (hs.to x) (ht.from x) (hs.hom_ext _ _) with h | h
      · exact (hx (Or.inl ((identities_iff _).mp h).symm)).elim
      · exact (hx (Or.inr ((identities_iff _).mp h))).elim
    | cons g hg c =>
      rw [length_cons, length_cons]
      omega

/-- The simplex of the nerve of `C ∖ {s, t}` that corresponds to a saturated chain from `s` to `t`:
its vertices are the inner objects of the chain. -/
noncomputable def chainSimplex (c : SaturatedChain s t) : (nerve (Deletion C {s, t})).N :=
  (exists_nerveChain_eq hs ht (two_le_length hs ht c.2)).choose

@[simp]
theorem nerveChain_chainSimplex (c : SaturatedChain s t) :
    nerveChain hs ht (chainSimplex hs ht c) = c.1 :=
  (exists_nerveChain_eq hs ht (two_le_length hs ht c.2)).choose_spec

theorem chainSimplex_injective : Function.Injective (chainSimplex hs ht) := fun c d h =>
  Subtype.ext (by rw [← nerveChain_chainSimplex hs ht c, h, nerveChain_chainSimplex])

/-- The dimension of the simplex is the number of arrows minus `2`. -/
theorem dim_chainSimplex (c : SaturatedChain s t) :
    (chainSimplex hs ht c).dim + 2 = c.1.length := by
  rw [← length_nerveChain hs ht, nerveChain_chainSimplex]

theorem le_chainSimplex_iff {x : (nerve (Deletion C {s, t})).N} {c : SaturatedChain s t} :
    x ≤ chainSimplex hs ht c ↔ c.1.Refines (nerveChain hs ht x) := by
  rw [← refines_nerveChain_iff hs ht, nerveChain_chainSimplex]

/-- The vertices of the simplex of a chain are its inner objects. -/
theorem mem_vert_chainSimplex {c : SaturatedChain s t}
    {y : (nerve (Deletion C {s, t})) _⦋0⦌} :
    y ∈ (nFaceLabeling (nerve (Deletion C {s, t}))).vert (chainSimplex hs ht c) ↔
      (y.obj 0).obj ∈ c.1.objs := by
  rw [mem_vert_iff_mem_objs hs ht, nerveChain_chainSimplex]

/-- The saturated chains give exactly the maximal simplices. -/
theorem isMax_iff_exists_chainSimplex [Finite C] {x : (nerve (Deletion C {s, t})).N} :
    IsMax x ↔ ∃ c, chainSimplex hs ht c = x := by
  constructor
  · intro hx
    obtain ⟨c, hc, hcx⟩ := exists_refines (nerveChain hs ht x)
    have h := (le_chainSimplex_iff hs ht (c := ⟨c, hc⟩)).mpr hcx
    exact ⟨_, (hx.eq_of_le h).symm⟩
  · rintro ⟨c, rfl⟩ y hy
    obtain ⟨d, hd, hdy⟩ := exists_refines (nerveChain hs ht y)
    have h := (le_chainSimplex_iff hs ht (c := ⟨d, hd⟩)).mpr hdy
    have h' := (le_chainSimplex_iff hs ht (c := ⟨d, hd⟩)).mp (hy.trans h)
    rw [nerveChain_chainSimplex] at h'
    obtain rfl : (⟨d, hd⟩ : SaturatedChain s t) = c := Subtype.ext (h'.eq_of_isSaturated c.2)
    exact h

/-- **Opposite faces.** Let `f, g` be successive arrows of `d` with the common object `y`. The face
of the simplex of `d` opposite to `y` is a face of the simplex of `e` if and only if `e` arises from
`d` by replacing `f, g` by a saturated chain with the same composition. -/
theorem oppositeLE_chainSimplex_iff {d e : SaturatedChain s t} {u v : C}
    {y : (nerve (Deletion C {s, t})) _⦋0⦌} {a : ArrowChain s u} {f : u ⟶ (y.obj 0).obj}
    {hf : u ≠ (y.obj 0).obj} {g : (y.obj 0).obj ⟶ v} {hg : (y.obj 0).obj ≠ v} {b : ArrowChain v t}
    (hd : d.1 = a ++ cons f hf (cons g hg b)) :
    (nFaceLabeling (nerve (Deletion C {s, t}))).OppositeLE (chainSimplex hs ht d) y
      (chainSimplex hs ht e) ↔
        ∃ c : ArrowChain u v, c.IsSaturated ∧ c.comp = f ≫ g ∧ e.1 = a ++ (c ++ b) := by
  have huv : u ≠ v := by
    rintro rfl
    exact hf (IsAcyclicCat.obj_eq f g)
  have hsat := isSaturated_append.mp (hd ▸ d.2)
  let p : ArrowChain s t := a ++ cons (f ≫ g) huv b
  have hdp : d.1.Refines p := by
    rw [hd]
    exact (Refines.refl a).append (refines_cons.mpr ⟨cons f hf (single g hg), b, rfl,
      comp_pair f g hf hg, Refines.refl b⟩)
  have hyp : (y.obj 0).obj ∉ p.objs := by
    have hnd := d.1.nodup_objs
    rw [hd, objs_append, objs_cons, objs_cons] at hnd
    intro h
    rw [objs_append, objs_cons] at h
    obtain ⟨-, h₂, h₃⟩ := List.nodup_append.mp hnd
    rcases List.mem_append.mp h with h | h
    · exact h₃ _ h _ List.mem_cons_self rfl
    · exact (List.nodup_cons.mp h₂).1 h
  constructor
  · intro ho
    have hep : e.1.Refines p := by
      by_cases hp : 2 ≤ p.length
      · obtain ⟨x, hx⟩ := exists_nerveChain_eq hs ht hp
        have h₁ : x ≤ chainSimplex hs ht d := (le_chainSimplex_iff hs ht).mpr (hx ▸ hdp)
        have h₂ := (le_chainSimplex_iff hs ht).mp (ho x h₁ fun h =>
          hyp (hx ▸ (mem_vert_iff_mem_objs hs ht).mp h))
        exact hx ▸ h₂
      · generalize p = p at hp
        cases p with
        | nil => exact (ne_of_nonempty_deletion hs ht rfl).elim
        | cons k hk p =>
          cases p with
          | nil => exact refines_single.mpr (ht.hom_ext _ _)
          | cons k' hk' p =>
            rw [length_cons, length_cons] at hp
            omega
    obtain ⟨a', c', he, ha', hc'⟩ := refines_append.mp hep
    obtain ⟨c, b', rfl, hc, hb'⟩ := refines_cons.mp hc'
    obtain rfl := ha'.eq_of_isSaturated hsat.1
    obtain rfl := hb'.eq_of_isSaturated hsat.2.2.2
    have hsat' := isSaturated_append.mp (he ▸ e.2)
    exact ⟨c, (isSaturated_append.mp hsat'.2).1, hc, he⟩
  · rintro ⟨c, -, hc, he⟩ x hx hyx
    rw [le_chainSimplex_iff, he]
    rw [le_chainSimplex_iff, hd] at hx
    exact hx.exchange (fun h => hyx ((mem_vert_iff_mem_objs hs ht).mpr h)) hc

end Simplex

/-! ### Shellings -/

section Shelling

variable {Λ : Type w} {ℓ : ArrowLabeling C Λ} {I : Type w'} [LinearOrder I]

variable [Nonempty (Deletion C {s, t})] {e : I ≃ SaturatedChain s t}

omit [Nonempty (Deletion C {s, t})] in
/-- An inner object of a chain, as a vertex of the nerve. -/
theorem exists_vertex {d : SaturatedChain s t} {y : C} (hy : y ∈ d.1.objs) (hyt : y ≠ t) :
    ∃ z : (nerve (Deletion C {s, t})) _⦋0⦌, (z.obj 0).obj = y :=
  ⟨ComposableArrows.mk₀ ⟨y, not_or.mpr ⟨ne_of_mem_objs hy, hyt⟩⟩, rfl⟩

variable (e) in
/-- The restriction set of the simplex of a chain consists of the objects between two successive
arrows that can be improved. -/
theorem HasImprovements.exists_oppositeLE_iff [Preorder Λ] (h : HasImprovements ℓ)
    (he : ∀ i j, LexPrec ((e i).1.labels ℓ) ((e j).1.labels ℓ) → i < j) {j : I} {u v : C}
    {y : (nerve (Deletion C {s, t})) _⦋0⦌} {a : ArrowChain s u} {f : u ⟶ (y.obj 0).obj}
    {hf : u ≠ (y.obj 0).obj} {g : (y.obj 0).obj ⟶ v} {hg : (y.obj 0).obj ≠ v} {b : ArrowChain v t}
    (hj : (e j).1 = a ++ cons f hf (cons g hg b)) :
    (∃ i < j, (nFaceLabeling (nerve (Deletion C {s, t}))).OppositeLE (chainSimplex hs ht (e j)) y
      (chainSimplex hs ht (e i))) ↔ IsImprovable ℓ f g := by
  have hsat := isSaturated_append.mp (hj ▸ (e j).2)
  constructor
  · rintro ⟨i, hij, ho⟩
    obtain ⟨c, hc, hc', hi⟩ := (oppositeLE_chainSimplex_iff hs ht hj).mp ho
    rw [h.isImprovable_iff hsat.2.1 hsat.2.2.1 hf hg]
    intro hl
    refine hij.not_gt (he j i ?_)
    have hlt := hl c hc (hc'.trans (comp_pair f g hf hg).symm) fun e' => hij.ne (e.injective
      (Subtype.ext (by rw [hi, hj, e']; rfl)))
    rw [hi, hj, labels_append, labels_append, labels_append, lexPrec_append_left_iff]
    exact hlt.append_right (b.labels ℓ) (b.labels ℓ)
  · rintro ⟨c, hc, hc', hlt⟩
    have hsat' : (a ++ (c ++ b)).IsSaturated :=
      isSaturated_append.mpr ⟨hsat.1, isSaturated_append.mpr ⟨hc, hsat.2.2.2⟩⟩
    refine ⟨e.symm ⟨_, hsat'⟩, he _ _ ?_, (oppositeLE_chainSimplex_iff hs ht hj).mpr
      ⟨c, hc, hc', by rw [e.apply_symm_apply]⟩⟩
    rw [e.apply_symm_apply, hj, labels_append, labels_append, labels_append,
      lexPrec_append_left_iff]
    exact hlt.append_right (b.labels ℓ) (b.labels ℓ)

variable [Finite C]

/-- **Lexicographic shellings.** Let `ℓ` be a labeling with improvements, for instance an
EL-labeling or a LEX-labeling, and let the saturated chains from `s` to `t` be listed in a linear
order in which `c` comes before `d` whenever the label sequence of `c` lexicographically precedes
that of `d`. Chains with equal or incomparable label sequences may come in any order. Then the
simplices of these chains form a shelling of the nerve of `C ∖ {s, t}`, not necessarily pure. -/
theorem HasImprovements.isShelling [Preorder Λ] (h : HasImprovements ℓ)
    (he : ∀ i j, LexPrec ((e i).1.labels ℓ) ((e j).1.labels ℓ) → i < j) :
    (nFaceLabeling (nerve (Deletion C {s, t}))).IsShelling fun i => chainSimplex hs ht (e i) := by
  have hst := ne_of_nonempty_deletion hs ht
  have key : ∀ ⦃i j⦄, i < j → ∀ p : ArrowChain s t, (e i).1.Refines p → (e j).1.Refines p →
      ∃ k < j, ∃ y ∈ (nFaceLabeling (nerve (Deletion C {s, t}))).vert (chainSimplex hs ht (e j)),
        (y.obj 0).obj ∉ p.objs ∧ (nFaceLabeling (nerve (Deletion C {s, t}))).OppositeLE
          (chainSimplex hs ht (e j)) y (chainSimplex hs ht (e k)) := by
    intro i j hij p hi hj
    obtain ⟨u, y, v, a, f, hf, g, hg, b, hd, hy, himp⟩ := h.exists_exchange (e i).2 (e j).2 hi hj
      (fun e' => hij.ne (e.injective (Subtype.ext e'))) fun h' => hij.not_gt (he j i h')
    have hyj : y ∈ (e j).1.objs := by
      rw [hd]
      simp
    have hyt : y ≠ t := by
      rintro rfl
      exact hy (mem_objs_of_ne hst p)
    obtain ⟨z, rfl⟩ := exists_vertex hyj hyt
    obtain ⟨k, hk, ho⟩ := (h.exists_oppositeLE_iff hs ht e he hd).mpr himp
    exact ⟨k, hk, z, (mem_vert_chainSimplex hs ht).mpr hyj, hy, ho⟩
  refine FaceLabeling.isShelling_iff_exists_opposite.mpr ⟨fun i j hij => ?_, fun x => ?_,
    fun i j hij => ?_, fun i j hij x hxj hxi => ?_⟩
  · have h' := (le_chainSimplex_iff hs ht).mp hij
    rw [nerveChain_chainSimplex] at h'
    exact (e.injective (Subtype.ext (h'.eq_of_isSaturated (e i).2))).symm
  · obtain ⟨c, hc, hcx⟩ := exists_refines (nerveChain hs ht x)
    refine ⟨e.symm ⟨c, hc⟩, ?_⟩
    rw [e.apply_symm_apply]
    exact (le_chainSimplex_iff hs ht).mpr hcx
  · obtain ⟨k, hk, y, hy, -, ho⟩ := key hij (single (hs.to t) hst)
      (refines_single.mpr (ht.hom_ext _ _)) (refines_single.mpr (ht.hom_ext _ _))
    exact ⟨k, hk, y, hy, ho⟩
  · obtain ⟨k, hk, y, hy, hyx, ho⟩ := key hij (nerveChain hs ht x)
      ((le_chainSimplex_iff hs ht).mp hxi) ((le_chainSimplex_iff hs ht).mp hxj)
    exact ⟨k, hk, y, hy, fun h' => hyx ((mem_vert_iff_mem_objs hs ht).mp h'), ho⟩

omit [Finite C] in
/-- **The spanning simplices of a lexicographic shelling** are the simplices of the mediocre chains.
-/
theorem HasImprovements.isSpanning_iff [Preorder Λ] (h : HasImprovements ℓ)
    (he : ∀ i j, LexPrec ((e i).1.labels ℓ) ((e j).1.labels ℓ) → i < j) {j : I} :
    (nFaceLabeling (nerve (Deletion C {s, t}))).IsSpanning (fun i => chainSimplex hs ht (e i)) j ↔
      IsMediocre ℓ (e j).1 := by
  rw [FaceLabeling.isSpanning_iff_subset, h.isMediocre_iff (e j).2]
  constructor
  · intro h' u y v a f hf g hg b hj
    have hy : y ∈ (e j).1.objs := by
      rw [hj]
      simp
    have hyt : y ≠ t := by
      rintro rfl
      exact hg (IsAcyclicCat.obj_eq g b.comp)
    obtain ⟨z, rfl⟩ := exists_vertex hy hyt
    exact (h.exists_oppositeLE_iff hs ht e he hj).mp
      (FaceLabeling.mem_restriction.mp (h' ((mem_vert_chainSimplex hs ht).mpr hy))).2
  · intro h' y hy
    refine FaceLabeling.mem_restriction.mpr ⟨hy, ?_⟩
    obtain ⟨u, v, a, f, hf, g, hg, b, hj⟩ := exists_eq_append_cons_cons
      ((mem_vert_chainSimplex hs ht).mp hy) fun h'' => (y.obj 0).property (Or.inr h'')
    exact (h.exists_oppositeLE_iff hs ht e he hj).mpr (h' a f hf g hg b hj)

/-- **The converse.** Let any two saturated chains with the same composition be lexicographically
comparable, and let the lexicographic order of the saturated chains from `s` to `t` be a shelling of
the nerve of `C ∖ {s, t}`. Then every chain that is not lexicographically least has an improvement,
also between other objects than `s` and `t`. -/
theorem IsLexTotal.hasImprovements_of_isShelling [Preorder Λ] (hT : IsLexTotal ℓ)
    (he : ∀ i j, LexPrec ((e i).1.labels ℓ) ((e j).1.labels ℓ) → i < j)
    (hF : (nFaceLabeling (nerve (Deletion C {s, t}))).IsShelling fun i =>
      chainSimplex hs ht (e i)) :
    HasImprovements ℓ := by
  intro x z c hc hl
  have hst := ne_of_nonempty_deletion hs ht
  simp only [IsLexLeast, not_forall] at hl
  obtain ⟨c', hc', hcc', hne, hlt⟩ := hl
  have hlt := (hT c c' hc hc' hcc'.symm hne.symm).resolve_left hlt
  have hxz : x ≠ z := by
    rintro rfl
    exact hne (c'.eq_nil.trans c.eq_nil.symm)
  obtain ⟨a, ha, -⟩ := exists_isSaturated (hs.to x)
  obtain ⟨b, hb, -⟩ := exists_isSaturated (ht.from z)
  have hsat : ∀ {d : ArrowChain x z}, d.IsSaturated → (a ++ (d ++ b)).IsSaturated := fun hd =>
    isSaturated_append.mpr ⟨ha, isSaturated_append.mpr ⟨hd, hb⟩⟩
  -- the two extended chains, and the common coarsening
  obtain ⟨i, hi⟩ := e.surjective ⟨_, hsat hc'⟩
  obtain ⟨j, hj⟩ := e.surjective ⟨_, hsat hc⟩
  have hi : (e i).1 = a ++ (c' ++ b) := congrArg Subtype.val hi
  have hj : (e j).1 = a ++ (c ++ b) := congrArg Subtype.val hj
  have hij : i < j := he i j (by
    rw [hi, hj, labels_append, labels_append, labels_append, labels_append,
      lexPrec_append_left_iff]
    exact hlt.append_right _ _)
  let p : ArrowChain s t := a ++ cons c.comp hxz b
  have hip : (e i).1.Refines p := by
    rw [hi]
    exact (Refines.refl a).append (refines_cons.mpr ⟨c', b, rfl, hcc', Refines.refl b⟩)
  have hjp : (e j).1.Refines p := by
    rw [hj]
    exact (Refines.refl a).append (refines_cons.mpr ⟨c, b, rfl, rfl, Refines.refl b⟩)
  obtain ⟨-, -, h₃, h₄⟩ := FaceLabeling.isShelling_iff_exists_opposite.mp hF
  have hex : ∃ k < j, ∃ y ∈ (nFaceLabeling (nerve (Deletion C {s, t}))).vert
      (chainSimplex hs ht (e j)), (y.obj 0).obj ∉ p.objs ∧
        (nFaceLabeling (nerve (Deletion C {s, t}))).OppositeLE (chainSimplex hs ht (e j)) y
          (chainSimplex hs ht (e k)) := by
    by_cases hp : 2 ≤ p.length
    · obtain ⟨σ, hσ⟩ := exists_nerveChain_eq hs ht hp
      obtain ⟨k, hk, y, hy, hyσ, ho⟩ := h₄ hij σ ((le_chainSimplex_iff hs ht).mpr (hσ ▸ hjp))
        ((le_chainSimplex_iff hs ht).mpr (hσ ▸ hip))
      exact ⟨k, hk, y, hy, fun h => hyσ ((mem_vert_iff_mem_objs hs ht).mpr (hσ ▸ h)), ho⟩
    · obtain ⟨k, hk, y, hy, ho⟩ := h₃ hij
      refine ⟨k, hk, y, hy, ?_, ho⟩
      generalize p = p at hp
      cases p with
      | nil => exact (hst rfl).elim
      | cons k' hk' p =>
        cases p with
        | nil => exact fun h => (y.obj 0).property (Or.inr (List.mem_singleton.mp h))
        | cons k'' hk'' p =>
          rw [length_cons, length_cons] at hp
          omega
  obtain ⟨k, hk, y, hy, hyp, ho⟩ := hex
  -- the vertex `y` is an inner object of `c`
  have hyc : (y.obj 0).obj ∈ c.objs ∧ (y.obj 0).obj ≠ z := by
    have hy' := (mem_vert_chainSimplex hs ht).mp hy
    rw [hj, objs_append, objs_append] at hy'
    simp only [p, objs_append, objs_cons, List.mem_append, List.mem_cons, not_or] at hy' hyp
    exact ⟨(hy'.resolve_left hyp.1).resolve_right hyp.2.2, hyp.2.1⟩
  obtain ⟨u, v, a', f, hf, g, hg, b', rfl⟩ := exists_eq_append_cons_cons hyc.1 hyc.2
  refine ⟨u, _, v, a', f, hf, g, hg, b', rfl, ?_⟩
  have hj' : (e j).1 = (a ++ a') ++ cons f hf (cons g hg (b' ++ b)) := by
    rw [hj, append_assoc, append_assoc]
    rfl
  obtain ⟨d, hd, hd', hk'⟩ := (oppositeLE_chainSimplex_iff hs ht hj').mp ho
  have hs' := (isSaturated_append.mp hc).2
  have hpair := isSaturated_pair hs'.1 hs'.2.1 hf hg
  refine ⟨d, hd, hd', ?_⟩
  have hne' : d ≠ cons f hf (single g hg) := by
    rintro rfl
    refine hk.ne (e.injective (Subtype.ext ?_))
    rw [hk', hj']
    rfl
  refine (hT d _ hd hpair (hd'.trans (comp_pair f g hf hg).symm) hne').resolve_right fun h => ?_
  refine hk.not_gt (he j k ?_)
  rw [hk', hj', labels_append ℓ (a ++ a') (cons f hf _), labels_append ℓ (a ++ a') (d ++ _),
    labels_append ℓ d, lexPrec_append_left_iff]
  exact h.append_right ((b' ++ b).labels ℓ) ((b' ++ b).labels ℓ)

/-- **LEX-labelings and shellings.** Let any two saturated chains with the same composition be
lexicographically comparable; for labels in a linear order this is the prefix condition. Then the
lexicographic order of the saturated chains from `s` to `t` is a shelling of the nerve of
`C ∖ {s, t}` if and only if `ℓ` is a LEX-labeling. -/
theorem isLexLabeling_iff_isShelling [Preorder Λ] (hT : IsLexTotal ℓ)
    (he : ∀ i j, LexPrec ((e i).1.labels ℓ) ((e j).1.labels ℓ) → i < j) :
    IsLexLabeling ℓ ↔ (nFaceLabeling (nerve (Deletion C {s, t}))).IsShelling fun i =>
      chainSimplex hs ht (e i) :=
  ⟨fun h => h.hasImprovements.isShelling hs ht he, fun h =>
    hT.isLexLabeling_iff.mpr (hT.hasImprovements_of_isShelling hs ht he h)⟩

/-! ### Consequences for the topology of the nerve -/

section Topology

variable [∀ x y : C, Finite (x ⟶ y)]

omit [IsAcyclicCat C] [Finite C] [Nonempty (Deletion C {s, t})] [∀ x y : C, Finite (x ⟶ y)] in
/-- A finite set with a strict partial order given by a relation of label sequences can be listed
such that the list is compatible with the relation. -/
theorem exists_equiv_fin_lexPrec {A : Type*} [Finite A] [Preorder Λ] (l : A → List Λ) :
    ∃ (n : ℕ) (e : Fin n ≃ A), ∀ i j, LexPrec (l (e i)) (l (e j)) → i < j := by
  classical
  let r : A → A → Prop := fun a b => LexPrec (l a) (l b)
  let _ : PartialOrder A :=
    { le := fun a b => a = b ∨ r a b
      lt := r
      le_refl := fun a => Or.inl rfl
      le_trans := by
        rintro a b c (rfl | h) (rfl | h')
        exacts [Or.inl rfl, Or.inr h', Or.inr h, Or.inr (LexPrec.trans h h')]
      lt_iff_le_not_ge := fun a b => ⟨fun h => ⟨Or.inr h, by
        rintro (rfl | h')
        exacts [not_lexPrec_self _ h, LexPrec.asymm h h']⟩, fun ⟨h, h'⟩ =>
          h.resolve_left fun e => h' (Or.inl e.symm)⟩
      le_antisymm := by
        rintro a b (rfl | h) (h' | h')
        exacts [rfl, rfl, h'.symm, (LexPrec.asymm h h').elim] }
  have := Fintype.ofFinite A
  let φ : A ≃ LinearExtension A := Equiv.refl A
  have : Fintype (LinearExtension A) := .ofEquiv A φ
  let ψ := Fintype.orderIsoFinOfCardEq (LinearExtension A) rfl
  refine ⟨_, ψ.toEquiv.trans φ.symm, fun i j h => ψ.lt_iff_lt.mp ?_⟩
  have h₁ : (φ.symm (ψ i) : A) < φ.symm (ψ j) := h
  exact lt_of_le_of_ne ((toLinearExtension (α := A)).monotone h₁.le) h₁.ne

include hs ht in
/-- **Shellability.** The nerve of `C ∖ {s, t}` is shellable if `C` has a labeling with
improvements, for instance an EL-labeling or a LEX-labeling. -/
theorem HasImprovements.isShellable [Preorder Λ] (h : HasImprovements ℓ) :
    (nFaceLabeling (nerve (Deletion C {s, t}))).IsShellable := by
  obtain ⟨n, e, he⟩ := exists_equiv_fin_lexPrec fun c : SaturatedChain s t => c.1.labels ℓ
  exact (h.isShelling hs ht he).isShellable

omit [Finite C] [∀ x y : C, Finite (x ⟶ y)] in
/-- The spanning simplices of a lexicographic shelling are listed by the mediocre saturated chains.
-/
theorem HasImprovements.exists_mediocre_iff [Preorder Λ] (h : HasImprovements ℓ)
    (he : ∀ i j, LexPrec ((e i).1.labels ℓ) ((e j).1.labels ℓ) → i < j)
    (σ : (nerve (Deletion C {s, t})).N) :
    (∃ c : SaturatedChain s t, IsMediocre ℓ c.1 ∧ chainSimplex hs ht c = σ) ↔
      σ ∈ (nFaceLabeling (nerve (Deletion C {s, t}))).spanning fun i =>
        chainSimplex hs ht (e i) := by
  constructor
  · rintro ⟨c, hc, rfl⟩
    exact ⟨e.symm c, (h.isSpanning_iff hs ht he).mpr (by rwa [e.apply_symm_apply]),
      congrArg _ (e.apply_symm_apply _)⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨e i, (h.isSpanning_iff hs ht he).mp hi, rfl⟩

include hs ht in
/-- **The homotopy type.** If `ℓ` has improvements, the nerve of `C ∖ {s, t}` is homotopy equivalent
to a wedge of spheres, with one sphere of dimension `|c| - 2` for each mediocre saturated chain `c`
from `s` to `t` with `|c|` arrows. -/
theorem HasImprovements.nonempty_homotopyEquiv_sphereWedge [Preorder Λ] (h : HasImprovements ℓ) :
    Nonempty (|nerve (Deletion C {s, t})| ≃ₕ TopCat.sphereWedge.{max u v}
      fun c : {c : SaturatedChain s t // IsMediocre ℓ c.1} => c.1.1.length - 2) := by
  obtain ⟨n, e, he⟩ := exists_equiv_fin_lexPrec fun c : SaturatedChain s t => c.1.labels ℓ
  obtain ⟨c₀, h₀, -⟩ := exists_isSaturated (ht.from s)
  have : Nonempty (Fin n) := ⟨e.symm ⟨c₀, h₀⟩⟩
  have hd : (fun c : {c : SaturatedChain s t // IsMediocre ℓ c.1} => c.1.1.length - 2) =
      fun c => (chainSimplex hs ht c.1).dim := funext fun c => by
    rw [← dim_chainSimplex hs ht, Nat.add_sub_cancel]
  rw [hd]
  refine (h.isShelling hs ht he).nonempty_homotopyEquiv_sphereWedge_of_index
    ((chainSimplex_injective hs ht).comp Subtype.val_injective) fun σ => ?_
  rw [← h.exists_mediocre_iff hs ht he]
  exact ⟨fun ⟨c, hc⟩ => ⟨c.1, c.2, hc⟩, fun ⟨c, hc, hc'⟩ => ⟨⟨c, hc⟩, hc'⟩⟩

/-- **A basis of the cohomology.** If `ℓ` has improvements, the reduced cohomology of the nerve of
`C ∖ {s, t}` in degree `n`, with coefficients in a ring `R`, has a basis that corresponds to the
mediocre saturated chains from `s` to `t` with `n + 2` arrows. The basis element of `c` is the class
of the elementary cochain of the simplex of `c`. -/
theorem HasImprovements.exists_cohomologyBasis [Preorder Λ] (h : HasImprovements ℓ) (R : Type w')
    [Ring R] (n : ℕ) : ∃ b : Module.Basis
        {c : SaturatedChain s t // IsMediocre ℓ c.1 ∧ c.1.length = n + 2} R
        (reducedCellCohomology R R (nerve (Deletion C {s, t})) n),
      ∀ c, ∀ σ : (nerve (Deletion C {s, t})).nonDegenerate n,
        N.mk σ.1 σ.2 = chainSimplex hs ht c.1 → ∃ h, b c =
          (pointClasses R R (nerve (Deletion C {s, t})) n).mkQ
            (cellClass R R (nerve (Deletion C {s, t})) n ⟨elementaryCochain R σ.1, h⟩) := by
  obtain ⟨m, e, he⟩ := exists_equiv_fin_lexPrec fun c : SaturatedChain s t => c.1.labels ℓ
  obtain ⟨c₀, h₀, -⟩ := exists_isSaturated (ht.from s)
  have : Nonempty (Fin m) := ⟨e.symm ⟨c₀, h₀⟩⟩
  refine (h.isShelling hs ht he).exists_cohomologyBasis_of_index R
    ((chainSimplex_injective hs ht).comp Subtype.val_injective) fun σ => ?_
  rw [← h.exists_mediocre_iff hs ht he]
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨⟨c.1, c.2.1, rfl⟩, Nat.add_right_cancel ((dim_chainSimplex hs ht c.1).trans c.2.2)⟩
  · rintro ⟨⟨c, hc, rfl⟩, hd⟩
    exact ⟨⟨c, hc, by rw [← dim_chainSimplex hs ht, hd]⟩, rfl⟩

include hs in
/-- **The Möbius function.** If `ℓ` has improvements, the value of the Möbius function of `C` at the
arrow `s ⟶ t` is the sum of `(-1) ^ |c|` over the mediocre saturated chains `c` from `s` to `t`. -/
theorem HasImprovements.moebius_eq [Preorder Λ] (h : HasImprovements ℓ) :
    moebius ℤ C (ht.from s) =
      ∑ᶠ c : {c : SaturatedChain s t // IsMediocre ℓ c.1}, (-1 : ℤ) ^ c.1.1.length := by
  obtain ⟨m, e, he⟩ := exists_equiv_fin_lexPrec fun c : SaturatedChain s t => c.1.labels ℓ
  obtain ⟨c₀, h₀, -⟩ := exists_isSaturated (ht.from s)
  have : Nonempty (Fin m) := ⟨e.symm ⟨c₀, h₀⟩⟩
  rw [moebius_eq_reducedTrispEulerChar hs ht (ne_of_nonempty_deletion hs ht),
    (h.isShelling hs ht he).reducedTrispEulerChar_eq_of_index
      (G := fun c : {c : SaturatedChain s t // IsMediocre ℓ c.1} => chainSimplex hs ht c.1)
      ((chainSimplex_injective hs ht).comp Subtype.val_injective) fun σ => by
        rw [← h.exists_mediocre_iff hs ht he]
        exact ⟨fun ⟨c, hc⟩ => ⟨c.1, c.2, hc⟩, fun ⟨c, hc, hc'⟩ => ⟨⟨c, hc⟩, hc'⟩⟩]
  refine finsum_congr fun c => ?_
  rw [← dim_chainSimplex hs ht, pow_add]
  norm_num

end Topology

end Shelling

end AcyclicCat

end TopComb
