module

public import TopComb.EquivariantHomotopy.FamilyHomology.FamilyPair
public import TopComb.EquivariantHomotopy.HomotopyRep.PairJoin
public import TopComb.EquivariantHomotopy.HomotopyRepresentation
public import TopComb.GCW.BorelCofibration
public import TopComb.GCW.BorelFixedCells
public import TopComb.GCW.OpenCell

/-!
# Neighborhoods of fixed sets and covers of their complements

Let `T` be a topological abelian group and `X` a `T`-space. For the localization theorem on the
fixed sets of a subgroup `H` two properties of `X` are needed: the set `X^H` is an equivariant
neighborhood deformation retract (`TopComb.TorusRep.IsNeighborhoodRetract`), and its complement is
covered by finitely many open invariant sets which have `T`-maps to orbits `T/K` with `H ⊄ K`
(`TopComb.TorusRep.HasOrbitCover`). The space is called tame (`TopComb.TorusRep.IsTame`) if this is
true for all closed subgroups `H`.

* `TopComb.TorusRep.IsNeighborhoodRetract.of_cofibration`: closed `T`-cofibrations;
* `TopComb.TorusRep.isTame_of_complex`: `T`-complexes of bounded dimension with finitely many
  isotropy groups are tame.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction
open scoped unitInterval

namespace TopComb.TorusRep

universe u

section Definitions

variable (T : Type u) [CommGroup T] [TopologicalSpace T] {X : Type u} [TopologicalSpace X]
  [MulAction T X]

/-- The set `A` is an equivariant neighborhood deformation retract: it is the zero set of an
invariant function `u ≥ 0`, and a homotopy through `T`-maps, constant on `A`, moves the set `u < 1`
into `A`. -/
def IsNeighborhoodRetract (A : Set X) : Prop :=
  ∃ (u : C(X, ℝ)) (R : C(I × X, X)), (∀ (g : T) x, u (g • x) = u x) ∧ (∀ x, 0 ≤ u x) ∧
    (∀ x, x ∈ A ↔ u x = 0) ∧ (∀ t (g : T) x, R (t, g • x) = g • R (t, x)) ∧ (∀ x, R (0, x) = x) ∧
      (∀ t, ∀ x ∈ A, R (t, x) = x) ∧ ∀ x, u x < 1 → R (1, x) ∈ A

/-- The set `C` is covered by finitely many open invariant sets which have `T`-maps to orbits `T/K`
with `H ⊄ K`. -/
def HasOrbitCover (H : Subgroup T) (C : Set X) : Prop :=
  ∃ (ι : Type u) (_ : Finite ι) (U : ι → Set X) (K : ι → Subgroup T),
    (∀ j, IsOpen (U j) ∧ IsClosed (K j : Set T) ∧ ¬ H ≤ K j ∧ ∃ φ : X → T ⧸ K j,
      ContinuousOn φ (U j) ∧ ∀ g : T, ∀ x ∈ U j, g • x ∈ U j ∧ φ (g • x) = g • φ x) ∧
    ∀ x ∈ C, ∃ j, x ∈ U j

variable (X) in
/-- A `T`-space is tame if the fixed sets of all closed subgroups are equivariant neighborhood
deformation retracts and their complements are covered by finitely many tubes. -/
structure IsTame : Prop where
  retract : ∀ H : Subgroup T, IsClosed (H : Set T) → IsNeighborhoodRetract T (fixedPoints H X)
  cover : ∀ H : Subgroup T, IsClosed (H : Set T) → HasOrbitCover T H (fixedPoints H X)ᶜ

end Definitions

variable {T : Type u} [CommGroup T] [TopologicalSpace T] {X : Type u} [TopologicalSpace X]
  [MulAction T X] [ContinuousSMul T X]

/-- A closed `T`-cofibration is an equivariant neighborhood deformation retract. -/
theorem IsNeighborhoodRetract.of_cofibration {A : Set X} (hA : IsGCofibration T A) :
    IsNeighborhoodRetract T A := by
  classical
  obtain ⟨hAc, hG, hE⟩ := hA
  let Z := {z : I × X // z.1 = 0 ∨ z.2 ∈ A}
  let act : MulAction T Z :=
    { smul := fun g z => ⟨(z.1.1, g • z.1.2), z.2.imp id fun h => hG g _ h⟩
      one_smul := fun z => Subtype.ext (Prod.ext rfl (one_smul _ _))
      mul_smul := fun g h z => Subtype.ext (Prod.ext rfl (mul_smul _ _ _)) }
  have : ContinuousSMul T Z := ⟨Continuous.subtype_mk
    ((continuous_subtype_val.comp continuous_snd).fst.prodMk
      (continuous_fst.smul (continuous_subtype_val.comp continuous_snd).snd)) _⟩
  let f : C(X, Z) := ⟨fun x => ⟨(0, x), .inl rfl⟩, by fun_prop⟩
  let φ : I × X → Z := fun p => if h : p.2 ∈ A then ⟨p, .inr h⟩ else f p.2
  have hφ : ∀ t, ∀ a, (h : a ∈ A) → φ (t, a) = ⟨(t, a), .inr h⟩ := fun t a h => dite_eq_left h
  obtain ⟨Φ, hΦG, hΦ0, hΦA⟩ := hE Z f φ (fun _ _ => rfl) (by
      rw [IsEmbedding.subtypeVal.continuousOn_iff]
      exact continuousOn_id.congr fun p hp => by
        change (φ (p.1, p.2)).1 = p
        rw [hφ _ _ hp.2])
    (fun g t a ha => by
      rw [hφ _ _ ha, hφ _ _ (hG g a ha)]
      rfl) (fun a ha => by
      rw [hφ _ _ ha]
      rfl)
  let π : C(Z, I × X) := ⟨Subtype.val, continuous_subtype_val⟩
  have hfix (t : I) (a : X) (ha : a ∈ A) : π (Φ (t, a)) = (t, a) :=
    (congrArg Subtype.val ((hΦA t a ha).trans (hφ t a ha)))
  -- the height which is lost
  let w : C(X × I, ℝ) := ⟨fun p => max 0 ((p.2 : ℝ) - (π (Φ (p.2, p.1))).1), by fun_prop⟩
  have hw (x : X) (t : I) : w.curry x t = max 0 ((t : ℝ) - (π (Φ (t, x))).1) := rfl
  have hzero (x : X) : ‖w.curry x‖ = 0 ↔ x ∈ A := by
    rw [norm_eq_zero]
    constructor
    · intro h
      have h1 (t : I) (ht : 0 < t) : (π (Φ (t, x))).2 ∈ A := by
        refine (Φ (t, x)).2.resolve_left fun h2 => ?_
        have h3 : max 0 ((t : ℝ) - (π (Φ (t, x))).1) = 0 := by
          rw [← hw, h]; rfl
        have h4 : ((π (Φ (t, x))).1 : ℝ) = 0 := congrArg Subtype.val h2
        rw [h4, sub_zero, max_eq_right t.2.1] at h3
        exact ht.ne' (Subtype.ext h3)
      have h2 : (π (Φ (0, x))).2 ∈ A := by
        have hc : Continuous fun t : I => (π (Φ (t, x))).2 := by fun_prop
        have hd : (0 : I) ∈ closure (Ioi (0 : I)) := by
          rw [closure_Ioi' ⟨1, zero_lt_one⟩]
          exact self_mem_Ici
        exact hAc.closure_subset_iff.mpr (image_subset_iff.mpr fun t ht => h1 t ht)
          (image_closure_subset_closure_image hc ⟨0, hd, rfl⟩)
      rwa [hΦ0] at h2
    · intro h
      refine ContinuousMap.ext fun t => ?_
      rw [hw, hfix t x h, sub_self, max_self]
      rfl
  refine ⟨⟨fun x => ‖w.curry x‖, w.curry.continuous.norm⟩, ⟨fun p => (π (Φ p)).2, by fun_prop⟩,
    fun g x => ?_, fun x => norm_nonneg (w.curry x), fun x => (hzero x).symm, fun t g x => ?_,
    fun x => ?_,     fun t a ha => congrArg Prod.snd (hfix t a ha), fun x hx => ?_⟩
  · refine congrArg (fun h : C(I, ℝ) => ‖h‖) (ContinuousMap.ext fun t => ?_)
    rw [hw, hw, hΦG]
    rfl
  · change (π (Φ (t, g • x))).2 = _
    rw [hΦG]
    rfl
  · change (π (Φ (0, x))).2 = x
    rw [hΦ0]
    rfl
  · refine (Φ (1, x)).2.resolve_left fun h => ?_
    have h1 := (w.curry x).norm_coe_le_norm 1
    rw [hw, show ((π (Φ (1, x))).1 : ℝ) = 0 from congrArg Subtype.val h, Set.Icc.coe_one, sub_zero,
      max_eq_right zero_le_one, norm_one] at h1
    exact absurd hx (not_lt.mpr h1)

/-- **Tubes in a complex.** The points of a `T`-complex of bounded dimension with finitely many
isotropy groups which are not fixed by `H` are covered by finitely many tubes. -/
theorem hasOrbitCover_of_complex [T2Space X] (K : GCWComplex T (univ : Set X)) {n : ℕ}
    (hn : K.skeletonLT n = univ) (hfin : (range fun x : X => stabilizer T x).Finite)
    (H : Subgroup T) : HasOrbitCover T H (fixedPoints H X)ᶜ := by
  classical
  -- neighborhoods of the skeleta
  have hs (m : ℕ) : IsNeighborhoodRetract T (K.skeletonLT (m + 1)) :=
    .of_cofibration (K.isSubcomplex_skeletonLT (m + 1)).rel.isGCofibration
  choose u R hu hu0 hA hRG hR0 hRA hR1 using hs
  let ι := ULift.{u} (Fin n) × {L : Subgroup T // L ∈ (range fun x : X => stabilizer T x) ∧ ¬ H ≤ L}
  have : Finite {L : Subgroup T // L ∈ (range fun x : X => stabilizer T x) ∧ ¬ H ≤ L} := by
    have h : {L : Subgroup T | L ∈ (range fun x : X => stabilizer T x) ∧ ¬ H ≤ L}.Finite :=
      hfin.subset fun _ h => h.1
    exact h.to_subtype
  have hst (m : ℕ) (j : K.cell m) :
      K.isotropy m j ∈ range fun x : X => stabilizer T x := ⟨_, K.stabilizer_charMap_center m j⟩
  let P (i : ι) (j : K.cell i.1.down) : Set X :=
    {x | u i.1.down x < 1 ∧ R i.1.down (1, x) ∈ K.openCell i.1.down j}
  have hP (i : ι) (j : K.cell i.1.down) : IsOpen (P i j) := by
    have hc := (K.cells i.1.down).isClosed_diff_openCell (K.isClosed_skeletonLT _) j
    have he : P i j = {x | u i.1.down x < 1} ∩ (fun x => R i.1.down (1, x)) ⁻¹'
        (K.skeletonLT (i.1.down + 1) \ K.openCell i.1.down j)ᶜ := by
      ext x
      refine and_congr_right fun h => ?_
      have h1 := hR1 _ x h
      simp only [mem_preimage, mem_compl_iff, mem_sdiff, h1, true_and, not_not]
    rw [he]
    exact (isOpen_lt (u _).continuous continuous_const).inter
      (hc.isOpen_compl.preimage (by fun_prop))
  let toL {A L : Subgroup T} (h : A = L) : T ⧸ A → T ⧸ L := Subgroup.quotientMapOfLE h.le
  have toLc {A L : Subgroup T} (h : A = L) : Continuous (toL h) := by
    subst h
    exact continuous_id.congr fun x => by
      induction x using QuotientGroup.induction_on with | H g => rfl
  have toLs {A L : Subgroup T} (h : A = L) (g : T) (x : T ⧸ A) : toL h (g • x) = g • toL h x := by
    induction x using QuotientGroup.induction_on with | H g => rfl
  let U (i : ι) : Set X := {x | ∃ j : K.cell i.1.down, K.isotropy _ j = i.2.1 ∧ x ∈ P i j}
  let φ (i : ι) (x : X) : T ⧸ i.2.1 :=
    if h : ∃ j : K.cell i.1.down, K.isotropy _ j = i.2.1 ∧ x ∈ P i j then
      toL h.choose_spec.1 ((K.cells _).openCellCoord h.choose (R i.1.down (1, x))).1
    else ((1 : T) : T ⧸ i.2.1)
  have hφ (i : ι) (x : X) (j : K.cell i.1.down) (hj : K.isotropy _ j = i.2.1) (hx : x ∈ P i j) :
      φ i x = toL hj ((K.cells _).openCellCoord j (R i.1.down (1, x))).1 := by
    have h : ∃ j : K.cell i.1.down, K.isotropy _ j = i.2.1 ∧ x ∈ P i j := ⟨j, hj, hx⟩
    refine (dite_eq_left h).trans ?_
    have key (j' : K.cell i.1.down) (hj' : K.isotropy _ j' = i.2.1) (hx' : x ∈ P i j') :
        toL hj' ((K.cells _).openCellCoord j' (R i.1.down (1, x))).1 =
          toL hj ((K.cells _).openCellCoord j (R i.1.down (1, x))).1 := by
      have : j' = j := by
        by_contra hne
        exact disjoint_left.mp ((K.cells _).disjoint_openCell hne) hx'.2 hx.2
      subst this
      rfl
    exact key _ h.choose_spec.1 h.choose_spec.2
  refine ⟨ι, inferInstance, U, fun i => i.2.1, fun i => ⟨?_, ?_, i.2.2.2, φ i, ?_, ?_⟩,
    fun x hx => ?_⟩
  · have : U i = ⋃ (j : K.cell i.1.down) (_ : K.isotropy _ j = i.2.1), P i j := by
      ext x; simp [U]
    rw [this]
    exact isOpen_iUnion fun j => isOpen_iUnion fun _ => hP i j
  · obtain ⟨x, hx⟩ := i.2.2.1
    have h : IsClosed ((stabilizer T x : Subgroup T) : Set T) :=
      isClosed_eq (continuous_id.smul continuous_const) continuous_const
    rw [show stabilizer T x = i.2.1 from hx] at h
    exact h
  · rintro x ⟨j, hj, hx⟩
    refine ContinuousAt.continuousWithinAt ?_
    have hc : ContinuousOn (fun x => toL hj ((K.cells _).openCellCoord j (R i.1.down (1, x))).1)
        (P i j) := by
      refine (toLc hj).comp_continuousOn (continuous_fst.comp_continuousOn ?_)
      exact ((K.cells _).continuousOn_openCellCoord (K.isClosed_skeletonLT _) j).comp
        (by fun_prop) fun y hy => hy.2
    exact ((hc.congr fun y hy => hφ i y j hj hy).continuousAt ((hP i j).mem_nhds hx))
  · rintro g x ⟨j, hj, hx⟩
    have hx' : g • x ∈ P i j := by
      refine ⟨(hu _ g x).trans_lt hx.1, ?_⟩
      rw [hRG]
      exact (K.cells _).smul_mem_openCell_iff.mpr hx.2
    refine ⟨⟨j, hj, hx'⟩, ?_⟩
    rw [hφ i x j hj hx, hφ i _ j hj hx', hRG, (K.cells _).openCellCoord_smul hx.2, toLs hj]
  · have h1 : x ∈ K.skeletonLT n := by rw [hn]; trivial
    obtain h | ⟨m, hm, j, hj⟩ := K.mem_base_or_exists_mem_openCell h1
    · exact h.elim
    have h2 : ¬ H ≤ K.isotropy m j := fun h => hx fun g => by
      change (g : T) • x = x
      have h3 : (g : T) • ((K.cells m).openCellCoord j x).1 =
          ((K.cells m).openCellCoord j x).1 := by
        generalize ((K.cells m).openCellCoord j x).1 = y
        induction y using QuotientGroup.induction_on with | H a =>
        change (((g : T) * a : T) : T ⧸ K.isotropy m j) = (a : T ⧸ K.isotropy m j)
        rw [QuotientGroup.eq, mul_inv, mul_right_comm, mul_assoc, mul_inv_cancel, mul_one]
        exact inv_mem (h g.2)
      rw [← (K.cells m).cellQuotMap_openCellCoord hj, (K.cells m).smul_cellQuotMap, h3]
    refine ⟨(⟨⟨m, hm⟩⟩, ⟨K.isotropy m j, hst m j, h2⟩), j, rfl, ?_⟩
    have h3 := K.openCell_subset_skeletonLT m j hj
    refine ⟨?_, ?_⟩
    · change u m x < 1
      rw [(hA m x).mp h3]
      exact zero_lt_one
    · change R m (1, x) ∈ K.openCell m j
      rwa [hRA m 1 x h3]

omit [ContinuousSMul T X] in
/-- The set of points fixed by a subgroup is a subcomplex. -/
theorem fixedPoints_isSubcomplex (K : GCWComplex T (univ : Set X)) (H : Subgroup T) :
    K.IsSubcomplex (fixedPoints H X) ∅ := by
  have h := K.isSubcomplex_isotropyIn (𝔉 := {L | H ≤ L})
    (fun L hL g x hx => ⟨x, hL hx, by simp [MulAut.conj_apply]⟩) (fun L hL L' hl => hL.trans hl)
    (by simp)
  have he : RelGCWComplex.isotropyIn (X := X) {L : Subgroup T | H ≤ L} = fixedPoints H X :=
    Set.ext fun x => ⟨fun h g => h g.2, fun h g hg => h ⟨g, hg⟩⟩
  rwa [univ_inter, empty_inter, he] at h

/-- **Complexes are tame.** -/
theorem isTame_of_complex [T2Space X] (K : GCWComplex T (univ : Set X)) {n : ℕ}
    (hn : K.skeletonLT n = univ) (hfin : (range fun x : X => stabilizer T x).Finite) :
    IsTame T X where
  retract H _ := .of_cofibration (fixedPoints_isSubcomplex K H).rel.isGCofibration
  cover H _ := hasOrbitCover_of_complex K hn hfin H

end TopComb.TorusRep
