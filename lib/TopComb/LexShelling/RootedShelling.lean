module

public import TopComb.LexShelling.RootedLabeling
public import TopComb.Shelling.LexPoset

/-!
# CL-shellable posets

Let `Q` be a finite poset with `⊥` and `⊤`, not necessarily graded, and let `P` be the poset of the
other elements, given by an order embedding `ι : P ↪o Q`. Let `κ` be a rooted labeling of the
covering relations of `Q` that has improvements, for instance a CL-labeling. Then every linear order
of the maximal chains of `Q` that refines the lexicographic relation of the label sequences is a
shelling of the order complex of `P`. The spanning simplices are the mediocre chains; for
CL-labelings these are the *falling chains*, with weakly decreasing labels.

The first part is for finite acyclic categories with an initial and a terminal object, in the
setting of `TopComb.Shelling.Lexicographic` and `TopComb.Shelling.LexInterior`.

## Main results

* `isShelling_chainSimplex_of_exchange`: the exchange criterion for an order of the saturated
  chains, without a labeling.
* `HasRootedImprovements.isShelling`, `HasRootedImprovements.isSpanning_iff`.
* `HasRootedImprovements.isShelling_chainFace`: the lexicographic shellings of posets.
* `IsCLLabeling.isNonpureShellable_orderComplex`: **CL-shellable posets are shellable.**
* `IsCLLabeling.nonempty_homotopyEquiv_sphereWedge`: the order complex is homotopy equivalent to a
  wedge of spheres, with one sphere of dimension `|c| - 2` for each falling maximal chain `c` of `Q`
  with `|c|` steps.
* `IsCLLabeling.mu_bot_top`: the Möbius number is the sum of `(-1) ^ |c|` over the falling chains.
* `IsCLLabeling.finrank_reducedCellCohomology`: the Betti number in degree `n` is the number of the
  falling chains with `n + 2` steps.

## References

* A. Björner, M. L. Wachs, *On lexicographically shellable posets*, Trans. Amer. Math. Soc. 277
  (1983), 323–341.
* A. Björner, M. L. Wachs, *Shellable nonpure complexes and posets. I*, Trans. Amer. Math. Soc. 348
  (1996), 1299–1327.
-/

@[expose] public section

open CategoryTheory SSet TauCeti.SetLike TauCeti.AbstractSimplicialComplex
open scoped Simplicial ContinuousMap

universe w' w v u

namespace TopComb.LexShelling

open AcyclicCat ArrowChain

/-! ### Orders of the saturated chains -/

section Exchange

variable {C : Type u} [Category.{v} C] {s t : C} [IsAcyclicCat C] (hs : Limits.IsInitial s)
  (ht : Limits.IsTerminal t) [Nonempty (Deletion C {s, t})] {I : Type w'} [LinearOrder I]
  {e : I ≃ SaturatedChain s t}

/-- **An exchange criterion.** Let the saturated chains from the initial to the terminal object be
listed in a linear order. Assume that for `i < j` and for every common coarsening `p` of the chains
`e i` and `e j` there are two successive arrows `f, g` of `e j` whose common object is not in `p`,
such that replacing `f, g` by another saturated chain gives an earlier chain. Then the order is a
shelling of the nerve of the category without the initial and the terminal object. -/
theorem isShelling_chainSimplex_of_exchange [Finite C]
    (h : ∀ ⦃i j⦄, i < j → ∀ p : ArrowChain s t, (e i).1.Refines p → (e j).1.Refines p →
      ∃ (u y v : C) (a : ArrowChain s u) (f : u ⟶ y) (hf : u ≠ y) (g : y ⟶ v) (hg : y ≠ v)
        (b : ArrowChain v t), (e j).1 = a ++ cons f hf (cons g hg b) ∧ y ∉ p.objs ∧
          ∃ k < j, ∃ c : ArrowChain u v, c.IsSaturated ∧ c.comp = f ≫ g ∧
            (e k).1 = a ++ (c ++ b)) :
    (nFaceLabeling (nerve (Deletion C {s, t}))).IsShelling fun i => chainSimplex hs ht (e i) := by
  have hst := ne_of_nonempty_deletion hs ht
  have key : ∀ ⦃i j⦄, i < j → ∀ p : ArrowChain s t, (e i).1.Refines p → (e j).1.Refines p →
      ∃ k < j, ∃ y ∈ (nFaceLabeling (nerve (Deletion C {s, t}))).vert (chainSimplex hs ht (e j)),
        (y.obj 0).obj ∉ p.objs ∧ (nFaceLabeling (nerve (Deletion C {s, t}))).OppositeLE
          (chainSimplex hs ht (e j)) y (chainSimplex hs ht (e k)) := by
    intro i j hij p hi hj
    obtain ⟨u, y, v, a, f, hf, g, hg, b, hd, hy, k, hk, hex⟩ := h hij p hi hj
    have hyj : y ∈ (e j).1.objs := by
      rw [hd]
      simp
    have hyt : y ≠ t := by
      rintro rfl
      exact hy (mem_objs_of_ne hst p)
    obtain ⟨z, rfl⟩ := exists_vertex hyj hyt
    exact ⟨k, hk, z, (mem_vert_chainSimplex hs ht).mpr hyj, hy,
      (oppositeLE_chainSimplex_iff hs ht hd).mpr hex⟩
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

/-- A simplex of the list is spanning if and only if any two successive arrows of its chain can be
replaced such that an earlier chain arises. -/
theorem isSpanning_chainSimplex_iff {j : I} :
    (nFaceLabeling (nerve (Deletion C {s, t}))).IsSpanning (fun i => chainSimplex hs ht (e i)) j ↔
      ∀ ⦃u y v : C⦄ (a : ArrowChain s u) (f : u ⟶ y) (hf : u ≠ y) (g : y ⟶ v) (hg : y ≠ v)
        (b : ArrowChain v t), (e j).1 = a ++ cons f hf (cons g hg b) →
          ∃ k < j, ∃ c : ArrowChain u v, c.IsSaturated ∧ c.comp = f ≫ g ∧
            (e k).1 = a ++ (c ++ b) := by
  rw [FaceLabeling.isSpanning_iff_subset]
  constructor
  · intro h' u y v a f hf g hg b hj
    have hy : y ∈ (e j).1.objs := by
      rw [hj]
      simp
    have hyt : y ≠ t := by
      rintro rfl
      exact hg (IsAcyclicCat.obj_eq g b.comp)
    obtain ⟨z, rfl⟩ := exists_vertex hy hyt
    obtain ⟨k, hk, ho⟩ :=
      (FaceLabeling.mem_restriction.mp (h' ((mem_vert_chainSimplex hs ht).mpr hy))).2
    exact ⟨k, hk, (oppositeLE_chainSimplex_iff hs ht hj).mp ho⟩
  · intro h' y hy
    refine FaceLabeling.mem_restriction.mpr ⟨hy, ?_⟩
    obtain ⟨u, v, a, f, hf, g, hg, b, hj⟩ := exists_eq_append_cons_cons
      ((mem_vert_chainSimplex hs ht).mp hy) fun h'' => (y.obj 0).property (Or.inr h'')
    obtain ⟨k, hk, hex⟩ := h' a f hf g hg b hj
    exact ⟨k, hk, (oppositeLE_chainSimplex_iff hs ht hj).mpr hex⟩

end Exchange

/-! ### Lexicographic shellings of nerves -/

section Nerve

variable {C : Type u} [Category.{v} C] {s t : C} {Λ : Type w} [Preorder Λ] {κ : RootedLabeling s Λ}
  {I : Type w'} [LinearOrder I] {e : I ≃ SaturatedChain s t}

/-- For a rooted labeling with improvements, two successive arrows `f, g` of a chain of the list can
be improved if and only if they can be replaced such that an earlier chain arises. -/
theorem HasRootedImprovements.exists_lt_iff (h : HasRootedImprovements κ)
    (he : ∀ i j, LexPrec (rootedLabels κ (.nil s) (e i).1) (rootedLabels κ (.nil s) (e j).1) →
      i < j) {j : I} {u y v : C} {a : ArrowChain s u} {f : u ⟶ y} {hf : u ≠ y} {g : y ⟶ v}
    {hg : y ≠ v} {b : ArrowChain v t} (hj : (e j).1 = a ++ cons f hf (cons g hg b)) :
    (∃ k < j, ∃ c : ArrowChain u v, c.IsSaturated ∧ c.comp = f ≫ g ∧ (e k).1 = a ++ (c ++ b)) ↔
      IsRootedImprovable κ a f hf g := by
  have hsat := isSaturated_append.mp (hj ▸ (e j).2)
  have hl : ∀ {i : I} {c : ArrowChain u v} {b' : ArrowChain v t}, (e i).1 = a ++ (c ++ b') →
      rootedLabels κ (.nil s) (e i).1 = rootedLabels κ (.nil s) a ++
        (rootedLabels κ a c ++ rootedLabels κ (a ++ c) b') := fun hi => by
    rw [hi, rootedLabels_append, rootedLabels_append]
    rfl
  have hj' : (e j).1 = a ++ (cons f hf (single g hg) ++ b) := hj
  constructor
  · rintro ⟨i, hij, c, hc, hc', hi⟩
    rw [h.isRootedImprovable_iff hsat.1 hsat.2.1 hsat.2.2.1 hg]
    intro hle
    refine hij.not_gt (he j i ?_)
    have hlt := hle c hc (hc'.trans (comp_pair f g hf hg).symm) fun e' => hij.ne (e.injective
      (Subtype.ext (by rw [hi, hj', e'])))
    rw [hl hi, hl hj', lexPrec_append_left_iff]
    exact hlt.append_right _ _
  · rintro ⟨c, hc, hc', hlt⟩
    have hsat' : (a ++ (c ++ b)).IsSaturated :=
      isSaturated_append.mpr ⟨hsat.1, isSaturated_append.mpr ⟨hc, hsat.2.2.2⟩⟩
    have hk : (e (e.symm ⟨_, hsat'⟩)).1 = a ++ (c ++ b) := by rw [e.apply_symm_apply]
    refine ⟨e.symm ⟨_, hsat'⟩, he _ _ ?_, c, hc, hc', hk⟩
    rw [hl hk, hl hj', lexPrec_append_left_iff]
    exact LexPrec.append_right (m := rootedLabels κ a (cons f hf (single g hg))) hlt _ _

variable [IsAcyclicCat C] (hs : Limits.IsInitial s) (ht : Limits.IsTerminal t)
  [Nonempty (Deletion C {s, t})]

/-- **Lexicographic shellings.** Let `κ` be a rooted labeling with improvements, for instance a
CL-labeling, and let the saturated chains from `s` to `t` be listed in a linear order in which `c`
comes before `d` whenever the label sequence of `c` lexicographically precedes that of `d`. Then the
simplices of these chains form a shelling of the nerve of `C ∖ {s, t}`, not necessarily pure. -/
theorem HasRootedImprovements.isShelling [Finite C] (h : HasRootedImprovements κ)
    (he : ∀ i j, LexPrec (rootedLabels κ (.nil s) (e i).1) (rootedLabels κ (.nil s) (e j).1) →
      i < j) :
    (nFaceLabeling (nerve (Deletion C {s, t}))).IsShelling fun i => chainSimplex hs ht (e i) := by
  refine isShelling_chainSimplex_of_exchange hs ht fun i j hij p hi hj => ?_
  obtain ⟨u, y, v, a, f, hf, g, hg, b, hd, hy, himp⟩ := h.exists_exchange (r := .nil s) trivial
    (e i).2 (e j).2 hi hj (fun e' => hij.ne (e.injective (Subtype.ext e')))
    fun h' => hij.not_gt (he j i h')
  exact ⟨u, y, v, a, f, hf, g, hg, b, hd, hy, (h.exists_lt_iff he hd).mpr himp⟩

/-- **The spanning simplices of a lexicographic shelling** are the simplices of the mediocre chains.
-/
theorem HasRootedImprovements.isSpanning_iff (h : HasRootedImprovements κ)
    (he : ∀ i j, LexPrec (rootedLabels κ (.nil s) (e i).1) (rootedLabels κ (.nil s) (e j).1) →
      i < j) {j : I} :
    (nFaceLabeling (nerve (Deletion C {s, t}))).IsSpanning (fun i => chainSimplex hs ht (e i)) j ↔
      IsRootedMediocre κ (.nil s) (e j).1 := by
  rw [isSpanning_chainSimplex_iff, h.isRootedMediocre_iff (r := .nil s) trivial (e j).2]
  exact forall₃_congr fun u y v => forall₃_congr fun a f hf => forall₃_congr fun g hg b =>
    forall_congr' fun hj => h.exists_lt_iff he hj

variable {D : Type u} [Category.{v} D] {F : D ⥤ C} [F.Full] [F.Faithful]
  (hF : AcyclicCat.IsInterior F s t) [IsAcyclicCat D] [Nonempty D]

omit [Nonempty (Deletion C {s, t})] in
/-- The lexicographic shellings of the nerve of `D`, if `C` arises from `D` by adding an initial and
a terminal object. -/
theorem HasRootedImprovements.isShelling_interior [Finite C] (h : HasRootedImprovements κ)
    (he : ∀ i j, LexPrec (rootedLabels κ (.nil s) (e i).1) (rootedLabels κ (.nil s) (e j).1) →
      i < j) :
    (nFaceLabeling (nerve D)).IsShelling fun i => interiorSimplex hF hs ht (e i) :=
  have := hF.nonempty_deletion
  (isShelling_interiorSimplex_iff hF hs ht).mpr (h.isShelling hs ht he)

omit [Nonempty (Deletion C {s, t})] in
theorem HasRootedImprovements.isSpanning_interior_iff [Finite C] (h : HasRootedImprovements κ)
    (he : ∀ i j, LexPrec (rootedLabels κ (.nil s) (e i).1) (rootedLabels κ (.nil s) (e j).1) →
      i < j) {j : I} :
    (nFaceLabeling (nerve D)).IsSpanning (fun i => interiorSimplex hF hs ht (e i)) j ↔
      IsRootedMediocre κ (.nil s) (e j).1 :=
  have := hF.nonempty_deletion
  ((h.isShelling hs ht he).isSpanning_map_orderIso hF.simplicesIso.symm
    (card_vert_simplicesIso_symm hF)).trans (h.isSpanning_iff hs ht he)

omit [IsAcyclicCat C] [Nonempty (Deletion C {s, t})] in
/-- The saturated chains can be listed in an order that refines the lexicographic relation. -/
theorem exists_equiv_fin_rootedLabels (κ : RootedLabeling s Λ) [Finite (SaturatedChain s t)] :
    ∃ (n : ℕ) (e : Fin n ≃ SaturatedChain s t), ∀ i j,
      LexPrec (rootedLabels κ (.nil s) (e i).1) (rootedLabels κ (.nil s) (e j).1) → i < j :=
  exists_equiv_fin_lexPrec fun c : SaturatedChain s t => rootedLabels κ (.nil s) c.1

omit [Nonempty (Deletion C {s, t})] in
/-- **A basis of the cohomology.** The reduced cohomology of the nerve of `D` in degree `n`, with
coefficients in a ring `R`, has a basis that corresponds to the mediocre saturated chains from `s`
to `t` with `n + 2` arrows. The basis element of `c` is the class of the elementary cochain of the
simplex of `c`. -/
theorem HasRootedImprovements.exists_cohomologyBasis [Finite C] [∀ x y : C, Finite (x ⟶ y)]
    (h : HasRootedImprovements κ) (R : Type w') [Ring R] (n : ℕ) : ∃ b : Module.Basis
        {c : SaturatedChain s t // IsRootedMediocre κ (.nil s) c.1 ∧ c.1.length = n + 2} R
        (reducedCellCohomology R R (nerve D) n),
      ∀ c, ∀ σ : (nerve D).nonDegenerate n, N.mk σ.1 σ.2 = interiorSimplex hF hs ht c.1 →
        ∃ h, b c = (pointClasses R R (nerve D) n).mkQ
          (cellClass R R (nerve D) n ⟨elementaryCochain R σ.1, h⟩) := by
  obtain ⟨m, e, he⟩ := exists_equiv_fin_rootedLabels (t := t) κ
  obtain ⟨c₀, h₀, -⟩ := exists_isSaturated (ht.from s)
  have : Nonempty (Fin m) := ⟨e.symm ⟨c₀, h₀⟩⟩
  refine (h.isShelling_interior hs ht hF he).exists_cohomologyBasis_of_index R
    ((interiorSimplex_injective hF hs ht).comp Subtype.val_injective) fun σ => ?_
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨⟨e.symm c.1, (h.isSpanning_interior_iff hs ht hF he).mpr ?_,
      congrArg _ (e.apply_symm_apply _)⟩, Nat.add_right_cancel
        ((dim_interiorSimplex hF hs ht c.1).trans c.2.2)⟩
    rw [e.apply_symm_apply]
    exact c.2.1
  · rintro ⟨⟨i, hi, rfl⟩, hd⟩
    exact ⟨⟨e i, (h.isSpanning_interior_iff hs ht hF he).mp hi,
      by rw [← dim_interiorSimplex hF hs ht, hd]⟩, rfl⟩

end Nerve

/-! ### Posets -/

section Poset

variable {P Q : Type u} [PartialOrder P] [PartialOrder Q] [BoundedOrder Q] {ι : P ↪o Q}
  (hι : ∀ x, (∃ p, ι p = x) ↔ x ≠ ⊥ ∧ x ≠ ⊤) [Nonempty P] [Finite Q] {Λ : Type w} [Preorder Λ]
  {κ : RootedLabeling (⊥ : Q) Λ} {I : Type w'} [LinearOrder I] {e : I ≃ SaturatedChain (⊥ : Q) ⊤}

/-- **Lexicographic shellings of posets.** Let `κ` be a rooted labeling of the covering relations of
`Q` with improvements, for instance a CL-labeling. Every linear order of the maximal chains of `Q`
in which `c` comes before `d` whenever the label sequence of `c` lexicographically precedes that of
`d` is a shelling of the order complex of `P`. -/
theorem HasRootedImprovements.isShelling_chainFace (h : HasRootedImprovements κ)
    (he : ∀ i j, LexPrec (rootedLabels κ (.nil ⊥) (e i).1) (rootedLabels κ (.nil ⊥) (e j).1) →
      i < j) :
    (faceLabeling (orderComplex P).toPreAbstractSimplicialComplex).IsShelling fun i =>
      chainFace hι (e i) :=
  (isShelling_chainFace_iff hι).mpr (h.isShelling_interior _ _ _ he)

/-- The spanning simplices of a lexicographic shelling are the faces of the mediocre chains. -/
theorem HasRootedImprovements.isSpanning_chainFace_iff (h : HasRootedImprovements κ)
    (he : ∀ i j, LexPrec (rootedLabels κ (.nil ⊥) (e i).1) (rootedLabels κ (.nil ⊥) (e j).1) →
      i < j) {j : I} :
    (faceLabeling (orderComplex P).toPreAbstractSimplicialComplex).IsSpanning
      (fun i => chainFace hι (e i)) j ↔ IsRootedMediocre κ (.nil ⊥) (e j).1 :=
  ((h.isShelling_interior _ _ _ he).isSpanning_map_orderIso (nerveNOrderIsoFace P)
    card_vert_nerveNOrderIsoFace).trans (h.isSpanning_interior_iff _ _ _ he)

include hι in
/-- The order complex of `P` is shellable if `Q` has a rooted labeling with improvements. -/
theorem HasRootedImprovements.isNonpureShellable_orderComplex (h : HasRootedImprovements κ) :
    IsNonpureShellable (orderComplex P).toPreAbstractSimplicialComplex := by
  obtain ⟨n, e, he⟩ := exists_equiv_fin_rootedLabels (t := ⊤) κ
  exact isNonpureShellable_iff_isShellable.mpr (h.isShelling_chainFace hι he).isShellable

include hι in
/-- **CL-shellable posets are shellable** (Björner and Wachs). If the finite poset `Q`, not
necessarily graded, has a CL-labeling, then the order complex of `P = Q ∖ {⊥, ⊤}` is shellable, not
necessarily pure. -/
theorem IsCLLabeling.isNonpureShellable_orderComplex (h : IsCLLabeling κ) :
    IsNonpureShellable (orderComplex P).toPreAbstractSimplicialComplex :=
  h.hasRootedImprovements.isNonpureShellable_orderComplex hι

/-- The faces of the falling chains are the spanning simplices. -/
theorem IsCLLabeling.isSpanning_chainFace_iff (h : IsCLLabeling κ)
    (he : ∀ i j, LexPrec (rootedLabels κ (.nil ⊥) (e i).1) (rootedLabels κ (.nil ⊥) (e j).1) →
      i < j) {j : I} :
    (faceLabeling (orderComplex P).toPreAbstractSimplicialComplex).IsSpanning
      (fun i => chainFace hι (e i)) j ↔ IsFalling κ (.nil ⊥) (e j).1 :=
  (h.hasRootedImprovements.isSpanning_chainFace_iff hι he).trans
    (h.isRootedMediocre_iff (r := .nil ⊥) trivial (e j).2)

include hι in
/-- **The homotopy type.** If `Q` has a rooted labeling with improvements, the space of the order
complex of `P` is homotopy equivalent to a wedge of spheres, with one sphere of dimension `|c| - 2`
for each mediocre maximal chain `c` of `Q` with `|c|` steps. -/
theorem HasRootedImprovements.nonempty_homotopyEquiv_sphereWedge (h : HasRootedImprovements κ) :
    Nonempty (Nerve.Poly (orderComplex P).toPreAbstractSimplicialComplex ≃ₕ TopCat.sphereWedge.{u}
      fun c : {c : SaturatedChain (⊥ : Q) ⊤ // IsRootedMediocre κ (.nil ⊥) c.1} =>
        c.1.1.length - 2) := by
  obtain ⟨n, e, he⟩ := exists_equiv_fin_rootedLabels (t := ⊤) κ
  obtain ⟨c₀, h₀, -⟩ := exists_isSaturated (homOfLE (bot_le : (⊥ : Q) ≤ ⊤))
  have : Nonempty (Fin n) := ⟨e.symm ⟨c₀, h₀⟩⟩
  obtain ⟨φ⟩ := (h.isShelling_chainFace hι he).nonempty_homotopyEquiv_sphereWedge_poly
  let G : {c : SaturatedChain (⊥ : Q) ⊤ // IsRootedMediocre κ (.nil ⊥) c.1} →
      (faceLabeling (orderComplex P).toPreAbstractSimplicialComplex).spanning
        fun i => chainFace hι (e i) := fun c => ⟨chainFace hι c.1, e.symm c.1,
    (h.isSpanning_chainFace_iff hι he).mpr (by rw [e.apply_symm_apply]; exact c.2),
      congrArg _ (e.apply_symm_apply _)⟩
  have hG : Function.Bijective G := by
    refine ⟨fun c d hcd => Subtype.ext (chainFace_injective hι (congrArg Subtype.val hcd)), ?_⟩
    rintro ⟨_, i, hi, rfl⟩
    exact ⟨⟨e i, (h.isSpanning_chainFace_iff hι he).mp hi⟩, rfl⟩
  obtain ⟨ψ⟩ := nonempty_sphereWedge_homeomorph (.ofBijective G hG) fun σ => σ.1.1.card - 1
  have hd : (fun c : {c : SaturatedChain (⊥ : Q) ⊤ // IsRootedMediocre κ (.nil ⊥) c.1} =>
      c.1.1.length - 2) = fun c => (Equiv.ofBijective G hG c).1.1.card - 1 := funext fun c => by
    rw [← card_chainFace hι]
    rfl
  rw [hd]
  exact ⟨φ.trans ψ.symm.toHomotopyEquiv⟩

omit [Finite Q] in
/-- For a CL-labeling the mediocre maximal chains are the falling ones. -/
def IsCLLabeling.mediocreEquiv (h : IsCLLabeling κ) :
    {c : SaturatedChain (⊥ : Q) ⊤ // IsFalling κ (.nil ⊥) c.1} ≃
      {c : SaturatedChain (⊥ : Q) ⊤ // IsRootedMediocre κ (.nil ⊥) c.1} :=
  Equiv.subtypeEquivRight fun c => (h.isRootedMediocre_iff (r := .nil ⊥) trivial c.2).symm

include hι in
/-- **The homotopy type of a CL-shellable poset** (Björner and Wachs). Let `Q` be a finite poset
with a CL-labeling. The space of the order complex of `P = Q ∖ {⊥, ⊤}` is homotopy equivalent to a
wedge of spheres, with one sphere of dimension `|c| - 2` for each falling maximal chain `c` of `Q`
with `|c|` steps. The dimensions may be different. -/
theorem IsCLLabeling.nonempty_homotopyEquiv_sphereWedge (h : IsCLLabeling κ) :
    Nonempty (Nerve.Poly (orderComplex P).toPreAbstractSimplicialComplex ≃ₕ TopCat.sphereWedge.{u}
      fun c : {c : SaturatedChain (⊥ : Q) ⊤ // IsFalling κ (.nil ⊥) c.1} =>
        c.1.1.length - 2) := by
  obtain ⟨φ⟩ := h.hasRootedImprovements.nonempty_homotopyEquiv_sphereWedge hι
  obtain ⟨ψ⟩ := nonempty_sphereWedge_homeomorph h.mediocreEquiv fun c => c.1.1.length - 2
  exact ⟨φ.trans ψ.symm.toHomotopyEquiv⟩

include hι in
/-- **A basis of the cohomology.** Let `Q` be a finite poset with a CL-labeling. The reduced
cohomology of the nerve of `P = Q ∖ {⊥, ⊤}` in degree `n`, with coefficients in any ring `R`, has a
basis that corresponds to the falling maximal chains of `Q` with `n + 2` steps. -/
theorem IsCLLabeling.nonempty_cohomologyBasis (h : IsCLLabeling κ) (R : Type w') [Ring R] (n : ℕ) :
    Nonempty (Module.Basis {c : SaturatedChain (⊥ : Q) ⊤ // IsFalling κ (.nil ⊥) c.1 ∧
      c.1.length = n + 2} R (reducedCellCohomology R R (nerve P) n)) := by
  obtain ⟨b, -⟩ := h.hasRootedImprovements.exists_cohomologyBasis Limits.isInitialBot
    Limits.isTerminalTop (isInterior_embeddingFunctor hι) R n
  exact ⟨b.reindex (Equiv.subtypeEquivRight fun c => and_congr_left fun _ =>
    h.isRootedMediocre_iff (r := .nil ⊥) trivial c.2)⟩

include hι in
/-- **Betti numbers.** Let `Q` be a finite poset with a CL-labeling. The rank of the reduced
cohomology of the nerve of `P = Q ∖ {⊥, ⊤}` in degree `n` is the number of the falling maximal
chains of `Q` with `n + 2` steps. -/
theorem IsCLLabeling.finrank_reducedCellCohomology (h : IsCLLabeling κ) (R : Type w') [Ring R]
    [StrongRankCondition R] (n : ℕ) :
    Module.finrank R (reducedCellCohomology R R (nerve P) n) =
      Nat.card {c : SaturatedChain (⊥ : Q) ⊤ // IsFalling κ (.nil ⊥) c.1 ∧ c.1.length = n + 2} := by
  obtain ⟨b⟩ := h.nonempty_cohomologyBasis hι R n
  exact Module.finrank_eq_nat_card_basis b

omit [Nonempty P] in
/-- **The Möbius function.** Let `Q` be a finite poset with `⊥` and `⊤` that has other elements, and
let `κ` be a rooted labeling with improvements. Then `μ ⊥ ⊤` is the sum of `(-1) ^ |c|` over the
mediocre maximal chains `c` of `Q`. -/
theorem HasRootedImprovements.mu_bot_top [LocallyFiniteOrder Q] [DecidableEq Q]
    (hne : ∃ x : Q, x ≠ ⊥ ∧ x ≠ ⊤) (h : HasRootedImprovements κ) :
    IncidenceAlgebra.mu ℤ (⊥ : Q) ⊤ =
      ∑ᶠ c : {c : SaturatedChain (⊥ : Q) ⊤ // IsRootedMediocre κ (.nil ⊥) c.1},
        (-1 : ℤ) ^ c.1.1.length := by
  obtain ⟨x, hx⟩ := hne
  have : Nonempty (Deletion Q {⊥, ⊤}) := ⟨⟨x, not_or.mpr hx⟩⟩
  have hs : Limits.IsInitial (⊥ : Q) := Limits.isInitialBot
  have ht : Limits.IsTerminal (⊤ : Q) := Limits.isTerminalTop
  have hmu : moebius ℤ Q (ht.from (⊥ : Q)) = IncidenceAlgebra.mu ℤ (⊥ : Q) ⊤ := by
    rw [moebius_eq_mu]
  obtain ⟨m, e, he⟩ := exists_equiv_fin_rootedLabels (t := ⊤) κ
  obtain ⟨c₀, h₀, -⟩ := exists_isSaturated (ht.from (⊥ : Q))
  have : Nonempty (Fin m) := ⟨e.symm ⟨c₀, h₀⟩⟩
  rw [← hmu, moebius_eq_reducedTrispEulerChar hs ht
    (ne_of_nonempty_deletion hs ht), (h.isShelling hs ht he).reducedTrispEulerChar_eq_of_index
      (G := fun c : {c : SaturatedChain (⊥ : Q) ⊤ // IsRootedMediocre κ (.nil ⊥) c.1} =>
        chainSimplex hs ht c.1) ((chainSimplex_injective hs ht).comp Subtype.val_injective)
      fun σ => ⟨fun ⟨c, hc⟩ => ⟨e.symm c.1, (h.isSpanning_iff hs ht he).mpr
        (by rw [e.apply_symm_apply]; exact c.2), (congrArg _ (e.apply_symm_apply _)).trans hc⟩,
        fun ⟨i, hi, hi'⟩ => ⟨⟨e i, (h.isSpanning_iff hs ht he).mp hi⟩, hi'⟩⟩]
  refine finsum_congr fun c => ?_
  rw [← dim_chainSimplex hs ht, pow_add]
  norm_num

omit [Nonempty P] in
/-- **The Möbius function of a CL-shellable poset** (Björner and Wachs). Let `Q` be a finite poset
with `⊥` and `⊤` that has other elements, and let `κ` be a CL-labeling. Then `μ ⊥ ⊤` is the sum of
`(-1) ^ |c|` over the falling maximal chains `c` of `Q`. -/
theorem IsCLLabeling.mu_bot_top [LocallyFiniteOrder Q] [DecidableEq Q]
    (hne : ∃ x : Q, x ≠ ⊥ ∧ x ≠ ⊤) (h : IsCLLabeling κ) : IncidenceAlgebra.mu ℤ (⊥ : Q) ⊤ =
      ∑ᶠ c : {c : SaturatedChain (⊥ : Q) ⊤ // IsFalling κ (.nil ⊥) c.1},
        (-1 : ℤ) ^ c.1.1.length := by
  rw [h.hasRootedImprovements.mu_bot_top hne]
  exact (finsum_comp_equiv h.mediocreEquiv
    (f := fun c => (-1 : ℤ) ^ c.1.1.length)).symm

end Poset

end TopComb.LexShelling
