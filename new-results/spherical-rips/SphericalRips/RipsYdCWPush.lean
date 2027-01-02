import TauCeti.Topology.CWComplex.Classical.Cylinder
import TauCeti.Topology.CWComplex.Classical.Pushout
import TauCeti.Topology.CWComplex.Comparison
import TauCeti.Topology.CWComplex.Classical.Sigma
import TauCeti.Topology.CWComplex.Classical.FiniteCWType
import TopComb.Morse.CellAttachment
import PaperLib.Topology.Homotopy.CofiberGluing

/-!
# Pushouts along cofibrations of spaces of CW type

Let `i : A → B` be an embedding whose image has the homotopy extension property, and let
`P = Z ∪_g B` be the pushout of `i` and a map `g : A → Z` in `TopCat`. If `A` has the homotopy type
of a finite CW complex and `B`, `Z` have the homotopy type of CW complexes, then so does `P`
(`SphericalRips.YdCW.cwType_of_isPushout`).

The pushout along the cofibration `i` is homotopy equivalent to the double mapping cylinder of
`B ← A → Z` (`HomotopyPushout.homotopyEquivPushoutOfLeft`), and double mapping cylinders are
invariant under homotopy equivalences of the three corners. So `A`, `B` and `Z` may be replaced
by CW complexes `W`, `B'` and `Z'`, `W` finite. The double mapping cylinder of
`f : W → B'` and `g : W → Z'` is the space obtained from `B' ⊔ Z'` by attaching the cylinder
`W × I` along its two ends (`SphericalRips.YdCW.isPushout_homotopyPushout`). The cylinder is a
finite CW complex relative to its two ends, so the result is a finite CW complex relative to a copy
of `B' ⊔ Z'` (`TauCeti.relativeCWPushout`). A finite relative CW complex whose base has CW type
has CW type (`SphericalRips.YdCW.cwType_of_finite_relCWComplex`): its cells are added one at a
time, by increasing dimension, each time along a map of a sphere into a space of CW type, and
cellular approximation moves the attaching map into a skeleton of a CW model
(`TopComb.HasCWModel.union_openCell`).

## Main results

* `SphericalRips.YdCW.cwType_of_finite_relCWComplex`: a finite relative CW complex over a base of
  CW type has CW type.
* `SphericalRips.YdCW.cwType_homotopyPushout`: the double mapping cylinder of two maps out of a
  finite CW complex into CW complexes has CW type.
* `SphericalRips.YdCW.cwType_of_isPushout`: **pushouts along cofibrations.**

## References

* A. Hatcher, *Algebraic Topology*, Chapter 0 (Proposition 0.18) and Section 4.1 (Theorem 4.8).
* R. Brown, *Topology and Groupoids*, Section 7.5.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Topology Set TauCeti Topology.RelCWComplex
open scoped ContinuousMap

universe u

namespace SphericalRips.YdCW

/-! ### CW models -/

section Model

/-- A space of CW type is homotopy equivalent to a Hausdorff space with a CW structure on the
whole space. -/
theorem exists_homotopyEquiv_cwComplex_univ (Y : Type u) [TopologicalSpace Y] [h : CWType Y] :
    ∃ (W : Type u) (_ : TopologicalSpace W) (_ : T2Space W) (_ : CWComplex (univ : Set W)),
      Nonempty (Y ≃ₕ W) := by
  obtain ⟨Z, _, _, C, _, ⟨e⟩⟩ := h.exists_homotopyEquiv
  exact ⟨C, _, inferInstance, cwComplexUniv C, ⟨e⟩⟩

/-- A space of CW type has a CW model in the sense of `TopComb.HasCWModel`. -/
theorem exists_hasCWModel (Y : Type u) [TopologicalSpace Y] [CWType Y] :
    ∃ J : ℕ → Type u, TopComb.HasCWModel Y J := by
  obtain ⟨W, _, _, _, ⟨e⟩⟩ := exists_homotopyEquiv_cwComplex_univ Y
  exact ⟨fun m ↦ cell (univ : Set W) m, W, _, ‹_›, ‹_›, ⟨e⟩, fun _ ↦ ⟨.refl _⟩⟩

/-- A space with a CW model has CW type. -/
theorem cwType_of_hasCWModel {Y : Type u} [TopologicalSpace Y] {J : ℕ → Type u}
    (h : TopComb.HasCWModel Y J) : CWType Y := by
  obtain ⟨W, _, _, _, ⟨e⟩, -⟩ := h
  have : CWType W := CWType.of_cwComplex_univ W
  exact e.cwType

/-- **Adding one open cell.** In a Hausdorff space with a relative CW structure, let `Y` be a
closed set of CW type containing the boundary of a cell `e` and disjoint from its open cell. Then
`Y ∪ e` has CW type. -/
theorem cwType_union_openCell {X : Type u} [TopologicalSpace X] [T2Space X] {C D : Set X}
    [RelCWComplex C D] {Y : Set X} (hY : IsClosed Y) [CWType Y] {n : ℕ} (e : cell C n)
    (hfY : cellFrontier n e ⊆ Y) (hd : Disjoint Y (openCell n e)) :
    CWType ↥(Y ∪ openCell n e) := by
  obtain ⟨J, hJ⟩ := exists_hasCWModel Y
  exact cwType_of_hasCWModel (TopComb.HasCWModel.union_openCell hY hJ e hfY hd)

/-- CW type of a subset is invariant under equality of subsets. -/
theorem cwType_of_eq {X : Type u} [TopologicalSpace X] {s t : Set X} (h : s = t) [CWType s] :
    CWType t :=
  h ▸ ‹_›

end Model

/-! ### Finite relative CW complexes over a base of CW type -/

section Relative

variable {P : Type u} [TopologicalSpace P] [T2Space P] {E : Set P}
  [RelCWComplex (univ : Set P) E]

/-- The skeleton `skeletonLT n` is the base together with the open cells of dimension `< n`. -/
theorem coe_skeletonLT_eq (n : ℕ) : (skeletonLT (univ : Set P) n : Set P) =
    E ∪ ⋃ (m : ℕ) (_ : m < n) (j : cell (univ : Set P) m), openCell m j := by
  rw [← iUnion_openCell_eq_skeletonLT]
  simp only [Nat.cast_lt]

/-- The skeleton `skeletonLT n` together with some of the open `n`-cells is closed: it is the
union of the skeleton and of the corresponding closed cells. -/
theorem skeletonLT_union_eq (n : ℕ) (s : Finset (cell (univ : Set P) n)) :
    (skeletonLT (univ : Set P) n : Set P) ∪ ⋃ e ∈ s, openCell n e =
      (skeletonLT (univ : Set P) n : Set P) ∪ ⋃ e ∈ s, closedCell n e := by
  refine subset_antisymm (union_subset_union_right _ (iUnion₂_mono fun e _ ↦
    openCell_subset_closedCell n e)) (union_subset subset_union_left ?_)
  refine iUnion₂_subset fun e he ↦ ?_
  rw [← cellFrontier_union_openCell_eq_closedCell]
  exact union_subset ((cellFrontier_subset_skeletonLT n e).trans subset_union_left)
    (subset_union_of_subset_right (subset_biUnion_of_mem (u := fun e ↦ openCell n e) he) _)

theorem isClosed_skeletonLT_union (n : ℕ) (s : Finset (cell (univ : Set P) n)) :
    IsClosed ((skeletonLT (univ : Set P) n : Set P) ∪ ⋃ e ∈ s, openCell n e) := by
  rw [skeletonLT_union_eq]
  exact (skeletonLT (univ : Set P) n).closed'.union
    (isClosed_biUnion_finset fun _ _ ↦ isClosed_closedCell)

theorem disjoint_skeletonLT_union (n : ℕ) (s : Finset (cell (univ : Set P) n))
    (e : cell (univ : Set P) n) (he : e ∉ s) :
    Disjoint ((skeletonLT (univ : Set P) n : Set P) ∪ ⋃ e' ∈ s, openCell n e')
      (openCell n e) := by
  rw [coe_skeletonLT_eq, union_assoc]
  refine disjoint_union_left.2 ⟨(disjointBase n e).symm, disjoint_union_left.2 ⟨?_, ?_⟩⟩
  · refine disjoint_iUnion_left.2 fun m ↦ disjoint_iUnion_left.2 fun hm ↦
      disjoint_iUnion_left.2 fun j ↦ disjoint_openCell_of_ne ?_
    intro h
    have := congrArg Sigma.fst h
    simp only at this
    omega
  · refine disjoint_iUnion_left.2 fun e' ↦ disjoint_iUnion_left.2 fun he' ↦
      disjoint_openCell_of_ne ?_
    intro h
    have : e' = e := eq_of_heq (Sigma.mk.inj h).2
    exact he (this ▸ he')

/-- The skeleton `skeletonLT (n + 1)` is `skeletonLT n` together with all open `n`-cells. -/
theorem skeletonLT_succ_eq {n : ℕ} [Fintype (cell (univ : Set P) n)] :
    (skeletonLT (univ : Set P) (n + 1 : ℕ) : Set P) =
      (skeletonLT (univ : Set P) n : Set P) ∪
        ⋃ e ∈ (Finset.univ : Finset (cell (univ : Set P) n)),
        openCell n e := by
  rw [coe_skeletonLT_eq, coe_skeletonLT_eq]
  ext x
  simp only [mem_union, mem_iUnion, Finset.mem_univ, exists_prop, true_and]
  constructor
  · rintro (hx | ⟨m, hm, j, hj⟩)
    · exact Or.inl (Or.inl hx)
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hm with hm | rfl
      · exact Or.inl (Or.inr ⟨m, hm, j, hj⟩)
      · exact Or.inr ⟨j, hj⟩
  · rintro ((hx | ⟨m, hm, j, hj⟩) | ⟨j, hj⟩)
    · exact Or.inl hx
    · exact Or.inr ⟨m, by omega, j, hj⟩
    · exact Or.inr ⟨n, by omega, j, hj⟩

/-- **A finite relative CW complex over a base of CW type has CW type.** -/
theorem cwType_of_finite_relCWComplex [RelCWComplex.Finite (univ : Set P)] [CWType E] :
    CWType P := by
  classical
  -- every skeleton has CW type
  have key : ∀ n : ℕ, CWType ↥(skeletonLT (univ : Set P) n : Set P) := by
    intro n
    induction n with
    | zero =>
      have h : E = (skeletonLT (univ : Set P) (0 : ℕ) : Set P) := by
        rw [coe_skeletonLT_eq]
        simp
      exact cwType_of_eq h
    | succ n ih =>
      have : Fintype (cell (univ : Set P) n) :=
        @Fintype.ofFinite _ (RelCWComplex.FiniteType.finite_cell n)
      have step : ∀ s : Finset (cell (univ : Set P) n),
          CWType ↥((skeletonLT (univ : Set P) n : Set P) ∪ ⋃ e ∈ s, openCell n e) := by
        intro s
        induction s using Finset.induction_on with
        | empty =>
          exact cwType_of_eq (s := (skeletonLT (univ : Set P) n : Set P)) (by simp)
        | insert e s he ihs =>
          have h := cwType_union_openCell
            (Y := (skeletonLT (univ : Set P) n : Set P) ∪ ⋃ e ∈ s, openCell n e)
            (isClosed_skeletonLT_union n s) e
            ((cellFrontier_subset_skeletonLT n e).trans subset_union_left)
            (disjoint_skeletonLT_union n s e he)
          refine cwType_of_eq (s := ((skeletonLT (univ : Set P) n : Set P) ∪
            ⋃ e ∈ s, openCell n e) ∪ openCell n e) ?_
          rw [Finset.set_biUnion_insert, union_assoc, union_comm (openCell n e)]
      have := step Finset.univ
      exact cwType_of_eq (skeletonLT_succ_eq (n := n)).symm
  -- the whole space is a skeleton
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
    (RelCWComplex.FiniteDimensional.eventually_isEmpty_cell (C := (univ : Set P)) (D := E))
  have h : (skeletonLT (univ : Set P) N : Set P) = univ := by
    have h1 : (skeletonLT (univ : Set P) ⊤ : Set P) = univ := skeletonLT_top
    rw [← iUnion_openCell_eq_skeletonLT] at h1
    rw [coe_skeletonLT_eq]
    refine Eq.trans ?_ h1
    congr 1
    ext x
    simp only [mem_iUnion, exists_prop]
    constructor
    · rintro ⟨m, -, j, hj⟩
      exact ⟨m, ENat.natCast_lt_top m, j, hj⟩
    · rintro ⟨m, -, j, hj⟩
      refine ⟨m, ?_, j, hj⟩
      by_contra hm
      exact (hN m (by omega)).false j
  have := key N
  have : CWType (univ : Set P) := cwType_of_eq h
  exact (Homeomorph.Set.univ P).symm.cwType

end Relative

/-! ### Disjoint unions -/

section Sum

variable (B Z : Type) [TopologicalSpace B] [TopologicalSpace Z]

/-- The two summands of `B ⊕ Z`, indexed by `Bool`. -/
def summand : Bool → Type := fun b ↦ Bool.rec Z B b

instance instTopologicalSpaceSummand (b : Bool) : TopologicalSpace (summand B Z b) :=
  Bool.rec (motive := fun b ↦ TopologicalSpace (summand B Z b)) ‹_› ‹_› b

/-- `B ⊕ Z` is homeomorphic to the disjoint union of the two summands indexed by `Bool`. -/
def sumHomeomorphSigma : (B ⊕ Z) ≃ₜ Σ b, summand B Z b where
  toFun := Sum.elim (fun x ↦ ⟨true, x⟩) fun z ↦ ⟨false, z⟩
  invFun
    | ⟨true, x⟩ => Sum.inl x
    | ⟨false, z⟩ => Sum.inr z
  left_inv x := by cases x <;> rfl
  right_inv
    | ⟨true, _⟩ => rfl
    | ⟨false, _⟩ => rfl
  continuous_toFun := continuous_sum_dom.2
    ⟨continuous_sigmaMk (σ := summand B Z) (i := true),
      continuous_sigmaMk (σ := summand B Z) (i := false)⟩
  continuous_invFun := continuous_sigma fun b ↦ by
    cases b
    · exact continuous_inr
    · exact continuous_inl

/-- The disjoint union of two Hausdorff CW complexes has CW type. -/
theorem cwType_sum [T2Space B] [T2Space Z] [CWComplex (univ : Set B)]
    [CWComplex (univ : Set Z)] : CWType (B ⊕ Z) := by
  have : ∀ b, T2Space (summand B Z b) := fun b ↦
    Bool.rec (motive := fun b ↦ T2Space (summand B Z b)) ‹_› ‹_› b
  let : ∀ b, CWComplex (univ : Set (summand B Z b)) := fun b ↦
    Bool.rec (motive := fun b ↦ CWComplex (univ : Set (summand B Z b))) ‹_› ‹_› b
  have : CWType (Σ b, summand B Z b) := CWType.of_cwComplex_univ _
  exact (sumHomeomorphSigma B Z).cwType

end Sum

/-! ### Double mapping cylinders as cell attachments -/

section Cylinder

open unitInterval

variable {W B Z : Type} [TopologicalSpace W] [T2Space W] [CWComplex (univ : Set W)]
  [TopologicalSpace B] [TopologicalSpace Z]

attribute [local instance] relCWComplexCylinder

variable (W) in
/-- The cylinder `W × I`. -/
abbrev cyl : Set (W × I) := (univ : Set W) ×ˢ (univ : Set I)

variable (W) in
/-- The two ends `W × {0, 1}` of the cylinder, its base as a relative CW complex. -/
abbrev cylBase : Set (W × I) := (univ : Set W) ×ˢ ({0, 1} : Set I) ∪ (∅ : Set W) ×ˢ univ

omit [TopologicalSpace W] [T2Space W] [CWComplex (univ : Set W)] in
theorem mem_cylBase {p : W × I} (hp : p ∈ cylBase W) : p.2 = 0 ∨ p.2 = 1 := by
  rcases hp with ⟨-, hp⟩ | ⟨hp, -⟩
  · exact hp
  · exact hp.elim

omit [T2Space W] [CWComplex (univ : Set W)] in
/-- On the ends of the cylinder, the points at the end `0` form a clopen set. -/
theorem isClopen_setOf_end_zero : IsClopen {p : cylBase W | (p : W × I).2 = 0} := by
  refine ⟨isClosed_eq (continuous_snd.comp continuous_subtype_val) continuous_const, ?_⟩
  have h : {p : cylBase W | (p : W × I).2 = 0} = {p : cylBase W | ((p : W × I).2 : ℝ) < 1} := by
    ext p
    simp only [mem_ofPred_eq]
    rcases mem_cylBase p.2 with h | h <;> rw [h] <;> norm_num
  rw [h]
  exact isOpen_lt (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))
    continuous_const

open Classical in
/-- The attaching map of the two ends: `f` at the end `0` and `g` at the end `1`. -/
def cylEnds (f : C(W, B)) (g : C(W, Z)) : C(cylBase W, B ⊕ Z) where
  toFun p := if (p : W × I).2 = 0 then Sum.inl (f (p : W × I).1) else Sum.inr (g (p : W × I).1)
  continuous_toFun := by
    refine Continuous.if ?_ (by fun_prop) (by fun_prop)
    intro p hp
    rw [isClopen_setOf_end_zero.frontier_eq] at hp
    exact hp.elim

/-- The map of the cylinder into the double mapping cylinder. -/
def cylMap (f : C(W, B)) (g : C(W, Z)) : C(cyl W, HomotopyPushout f g) :=
  ⟨fun p ↦ HomotopyPushout.mkCyl f g ((p : W × I).2, (p : W × I).1), by fun_prop⟩

/-- The map of `B ⊕ Z` into the double mapping cylinder. -/
def sumMap (f : C(W, B)) (g : C(W, Z)) : C(B ⊕ Z, HomotopyPushout f g) :=
  ⟨Sum.elim (HomotopyPushout.inl f g) (HomotopyPushout.inr f g),
    (HomotopyPushout.inl f g).continuous.sumElim (HomotopyPushout.inr f g).continuous⟩

/-- **The double mapping cylinder is a cell attachment**: it is the pushout of the inclusion of
the two ends of the cylinder `W × I` and of the attaching map `cylEnds f g`. -/
theorem isPushout_homotopyPushout (f : C(W, B)) (g : C(W, Z)) :
    IsPushout (relCWBaseInclusion (cyl W)) (TopCat.ofHom (cylEnds f g))
      (TopCat.ofHom (cylMap f g)) (TopCat.ofHom (sumMap f g)) := by
  classical
  have hw : ∀ p : cylBase W, cylMap f g ⟨p, ⟨trivial, trivial⟩⟩ =
      sumMap f g (cylEnds f g p) := by
    intro p
    rcases mem_cylBase p.2 with h | h
    · simp only [cylMap, cylEnds, sumMap, ContinuousMap.coe_mk, h, ite_true, Sum.elim_inl]
      exact HomotopyPushout.mkCyl_zero _
    · simp only [cylMap, cylEnds, sumMap, ContinuousMap.coe_mk, h, one_ne_zero, ite_false,
        Sum.elim_inr]
      exact HomotopyPushout.mkCyl_one _
  have hcomm : relCWBaseInclusion (cyl W) ≫ TopCat.ofHom (cylMap f g) =
      TopCat.ofHom (cylEnds f g) ≫ TopCat.ofHom (sumMap f g) := by
    ext p
    exact hw p
  refine ⟨⟨hcomm⟩, ⟨PushoutCocone.IsColimit.mk _ (fun s ↦ ?desc) (fun s ↦ ?fac₁)
    (fun s ↦ ?fac₂) (fun s m h₁ h₂ ↦ ?uniq)⟩⟩
  case desc =>
    have hs : ∀ p : cylBase W, s.inl ⟨p, ⟨trivial, trivial⟩⟩ =
        s.inr (cylEnds f g p) := fun p ↦ ConcreteCategory.congr_hom s.condition p
    let u : C(B, s.pt) := s.inr.hom.comp ⟨Sum.inl, continuous_inl⟩
    let v : C(Z, s.pt) := s.inr.hom.comp ⟨Sum.inr, continuous_inr⟩
    let H : (u.comp f).Homotopy (v.comp g) :=
      { toFun := fun q ↦ s.inl ⟨(q.2, q.1), ⟨trivial, trivial⟩⟩
        continuous_toFun := by fun_prop
        map_zero_left := fun w ↦ by
          have := hs ⟨(w, 0), Or.inl ⟨mem_univ _, Or.inl rfl⟩⟩
          simpa [cylEnds, u] using this
        map_one_left := fun w ↦ by
          have := hs ⟨(w, 1), Or.inl ⟨mem_univ _, Or.inr rfl⟩⟩
          simpa [cylEnds, v] using this }
    exact TopCat.ofHom (HomotopyPushout.desc u v H)
  case fac₁ =>
    ext p
    rfl
  case fac₂ =>
    ext (x | z) <;> rfl
  case uniq =>
    refine TopCat.hom_ext (HomotopyPushout.hom_ext (fun q ↦ ?_) (fun x ↦ ?_) fun z ↦ ?_)
    · exact ConcreteCategory.congr_hom h₁ ⟨(q.2, q.1), ⟨trivial, trivial⟩⟩
    · exact ConcreteCategory.congr_hom h₂ (Sum.inl x)
    · exact ConcreteCategory.congr_hom h₂ (Sum.inr z)

/-- The cylinder on a finite CW complex has finitely many cells. -/
theorem finite_cell_cyl [RelCWComplex.Finite (univ : Set W)] :
    Finite (Σ n, cell (cyl W) n) := by
  have := RelCWComplex.finite_cells_of_finite (C := (univ : Set W))
  refine Finite.of_injective (β := Σ n, cell (univ : Set W) n)
    (fun
      | ⟨0, c⟩ => isEmptyElim c
      | ⟨n + 1, c⟩ => ⟨n, TauCeti.cellCylinderEquiv n c⟩) ?_
  rintro ⟨_ | n, c⟩ ⟨_ | m, c'⟩ h
  · exact isEmptyElim c
  · exact isEmptyElim c
  · exact isEmptyElim c'
  · simp only [Sigma.mk.injEq] at h
    obtain ⟨rfl, h⟩ := h
    rw [(TauCeti.cellCylinderEquiv n).injective (eq_of_heq h)]

/-- **The double mapping cylinder of maps out of a finite CW complex into CW complexes has CW
type.** -/
theorem cwType_homotopyPushout [RelCWComplex.Finite (univ : Set W)] [T2Space B] [T2Space Z]
    [CWComplex (univ : Set B)] [CWComplex (univ : Set Z)] (f : C(W, B)) (g : C(W, Z)) :
    CWType (HomotopyPushout f g) := by
  let a := cylEnds f g
  let := relativeCWPushout (cyl W) a
  have : T2Space (B ⊕ Z) := inferInstance
  have hfin : RelCWComplex.Finite (univ : Set (relCWAdjunctionSpace (cyl W) a)) := by
    have := finite_cell_cyl (W := W)
    exact RelCWComplex.finite_of_finite_cells (.of_equiv _
      (Equiv.sigmaCongrRight fun n ↦ (relativeCWPushoutCellEquiv (cyl W) a n).symm))
  have : CWType (B ⊕ Z) := cwType_sum B Z
  have : CWType (range (pushout.inr (relCWBaseInclusion (cyl W)) (TopCat.ofHom a))) :=
    (isClosedEmbedding_pushout_inr_relCWBaseInclusion a).isEmbedding.toHomeomorph.symm.cwType
  have : CWType (relCWAdjunctionSpace (cyl W) a) := cwType_of_finite_relCWComplex
  let iso := (IsPushout.of_hasPushout (relCWBaseInclusion (cyl W)) (TopCat.ofHom a)).isoIsPushout
    _ _ (isPushout_homotopyPushout f g)
  exact (TopCat.homeoOfIso iso).symm.cwType

end Cylinder

/-! ### Pushouts along cofibrations -/

/-- **Pushouts along cofibrations of spaces of CW type have CW type.** Let `P` be the pushout of
an embedding `i : A → B` whose image has the homotopy extension property and of a map
`g : A → Z`. If `A` has the homotopy type of a finite CW complex and `B` and `Z` have the homotopy
type of CW complexes, then `P` has the homotopy type of a CW complex. -/
theorem cwType_of_isPushout {A B Z P : TopCat.{0}} {i : A ⟶ B} {g : A ⟶ Z} {j : B ⟶ P}
    {k : Z ⟶ P} (h : IsPushout i g j k) (hi : IsEmbedding i)
    (hiA : HasHomotopyExtensionProperty (range i)) [FiniteCWType A] [CWType B] [CWType Z] :
    CWType P := by
  obtain ⟨W, _, _, _, _, ⟨eA⟩⟩ := FiniteCWType.exists_homotopyEquiv_univ A
  obtain ⟨B', _, _, _, ⟨eB⟩⟩ := exists_homotopyEquiv_cwComplex_univ B
  obtain ⟨Z', _, _, _, ⟨eZ⟩⟩ := exists_homotopyEquiv_cwComplex_univ Z
  let i' : C(W, B) := i.hom.comp eA.symm.toFun
  let g' : C(W, Z) := g.hom.comp eA.symm.toFun
  have : CWType (HomotopyPushout (eB.toFun.comp i') (eZ.toFun.comp g')) :=
    cwType_homotopyPushout _ _
  let E₁ := HomotopyPushout.homotopyEquivLeft i' g' eB
  let E₂ := HomotopyPushout.homotopyEquivRight (eB.toFun.comp i') g' eZ
  let E₃ := HomotopyPushout.homotopyEquivMid i.hom g.hom eA.symm
  let E₄ := HomotopyPushout.homotopyEquivPushoutOfLeft h hi hiA
  exact (E₄.symm.trans (E₃.symm.trans (E₁.trans E₂))).cwType

end SphericalRips.YdCW
