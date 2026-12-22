module

public import TopComb.Cech.FinitisticCover
public import TopComb.Cohomology.BorelLocalization

/-!
# Finite orbit covers from numerable covers

For the finite `S`-type condition of tom Dieck, *Transformation Groups*, III.(3.2),
the cover need not be finite. A partition of unity on the orbit space of bounded
order suffices, provided only finitely many target orbits occur. Ostrand's sets
give disjoint open families, so maps with the same target glue.
-/

@[expose] public section

noncomputable section

open Set MulAction AlgebraicTopology Topology

namespace TopComb

variable {G X : Type} [Group G] [TopologicalSpace X] [MulAction G X]
  {k : Type} [CommRing k]

namespace OrbitCover

/-- Pull an open set of the orbit space back as an invariant subset. -/
def pull (W : Set (orbitRel.Quotient G X)) : SubMulAction G X where
  carrier := Quotient.mk (orbitRel G X) ⁻¹' W
  smul_mem' g x hx := by
    have he : Quotient.mk (orbitRel G X) (g • x) = Quotient.mk _ x :=
      Quotient.sound (orbitRel_apply.mpr ⟨g, rfl⟩)
    exact (show Quotient.mk (orbitRel G X) (g • x) ∈ W by rw [he]; exact hx)

theorem isOpen_pull {W : Set (orbitRel.Quotient G X)} (h : IsOpen W) :
    IsOpen (pull W : Set X) :=
  h.preimage continuous_quot_mk

/-- Maps with a common target on a pairwise disjoint family of open invariant
sets glue to a map on their union. -/
theorem merge {ι Y : Type} [TopologicalSpace Y] [MulAction G Y]
    (U : ι → SubMulAction G X) (ho : ∀ i, IsOpen (U i : Set X))
    (hd : ∀ i j, i ≠ j → Disjoint (U i : Set X) (U j : Set X))
    (hf : ∀ i, Nonempty (EquivariantMap G (U i) Y)) :
    ∃ V : SubMulAction G X, IsOpen (V : Set X) ∧ Nonempty (EquivariantMap G V Y) ∧
      ∀ i, U i ≤ V := by
  classical
  let V : SubMulAction G X := {
    carrier := ⋃ i, (U i : Set X)
    smul_mem' := fun g _ hx => by
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨i, (U i).smul_mem g hi⟩ }
  refine ⟨V, isOpen_iUnion ho, ?_, fun i _ hx => mem_iUnion.mpr ⟨i, hx⟩⟩
  choose j hj using (show ∀ x : V, ∃ i, x.val ∈ U i from fun x => mem_iUnion.mp x.property)
  let f (i : ι) := (hf i).some
  let F (x : V) := f (j x) ⟨x, hj x⟩
  have val (i : ι) (x : V) (hx : x.val ∈ U i) : F x = f i ⟨x, hx⟩ := by
    have he : i = j x := by
      by_contra h
      exact disjoint_left.mp (hd i (j x) h) hx (hj x)
    subst i
    rfl
  refine ⟨⟨⟨F, ?_⟩, ?_⟩⟩
  · refine continuous_def.mpr fun S hS => isOpen_iff_mem_nhds.mpr fun x hx => ?_
    have hp := hS.preimage (f (j x)).continuous
    obtain ⟨D, hD, he⟩ := isOpen_induced_iff.mp hp
    have hV : IsOpen ((Subtype.val : V → X) ⁻¹' ((U (j x) : Set X) ∩ D)) :=
      ((ho _).inter hD).preimage continuous_subtype_val
    refine Filter.mem_of_superset (hV.mem_nhds ⟨hj x, ?_⟩) ?_
    · change (⟨x, hj x⟩ : U (j x)) ∈ Subtype.val ⁻¹' D
      rw [he]
      exact hx
    · intro y hy
      change F y ∈ S
      rw [val (j x) y hy.1]
      exact (show (⟨y, hy.1⟩ : U (j x)) ∈ _ from he ▸
        (show (⟨y, hy.1⟩ : U (j x)) ∈ Subtype.val ⁻¹' D from hy.2))
  · intro g x
    change F (g • x) = g • F x
    rw [val (j x) (g • x) ((U (j x)).smul_mem g (hj x)), val (j x) x (hj x)]
    exact (f (j x)).map_smul g ⟨x, hj x⟩

end OrbitCover

/-- The numerable finite-dimensional form of finite `S`-type. The partition on
`X/G` has bounded order and finitely many subgroups occur as target labels. -/
def IsNumerableSType (k : Type) [CommRing k] (S : Set (BorelClass G k)) (X : Type)
    [TopologicalSpace X] [MulAction G X] : Prop :=
  ∃ (ι : Type) (f : PartitionOfUnity ι (orbitRel.Quotient G X)) (d : ℕ)
      (H : ι → Subgroup G) (U : ι → SubMulAction G X),
    (∀ x, (Cech.posFinset f x).card ≤ d) ∧ (range H).Finite ∧
      (∀ i, H i ∈ borelFamily k S) ∧
      (∀ i (x : X), 0 < f i (Quotient.mk (orbitRel G X) x) → x ∈ U i) ∧
      ∀ i, Nonempty (EquivariantMap G (U i) (DiscreteOrbit (H i)))

open OrbitCover Cech

/-- Ostrand refinement of a bounded-order numerable orbit cover. -/
theorem IsNumerableSType.finite {S : Set (BorelClass G k)} (h : IsNumerableSType k S X) :
    IsFiniteSType k S X := by
  classical
  obtain ⟨ι, f, d, H, U, hdim, hfin, hH, hU, hf⟩ := h
  let : Fintype ↥(range H) := hfin.fintype
  let J := Fin (d + 1) × ↥(range H)
  let I := {T : Finset ι // T.Nonempty ∧ T.card ≤ d}
  let pick (T : I) := T.property.1.choose
  let label (T : I) : J := (⟨T.val.card, Nat.lt_succ_of_le T.property.2⟩,
    ⟨H (pick T), mem_range_self _⟩)
  let V (T : I) : SubMulAction G X := pull (ostrandSet f T.val)
  have hle (T : I) : V T ≤ U (pick T) := fun x hx =>
    hU _ x (hx _ T.property.1.choose_spec).1
  have hpatch (j : J) :
      ∃ W : SubMulAction G X, IsOpen (W : Set X) ∧
        Nonempty (EquivariantMap G W (DiscreteOrbit j.2.val)) ∧
        ∀ T : {T : I // label T = j}, V T.val ≤ W := by
    refine OrbitCover.merge (fun T : {T : I // label T = j} => V T.val)
      (fun _ => isOpen_pull (isOpen_ostrandSet _ _)) ?_ ?_
    · intro T R hn
      have hc : T.val.val.card = R.val.val.card := congrArg
        (fun i : J => i.1.val) (T.property.trans R.property.symm)
      exact (disjoint_ostrandSet f (fun he => hn (Subtype.ext (Subtype.ext he))) hc).preimage _
    · intro T
      have he : H (pick T.val) = j.2.val := congrArg (fun i : J => i.2.val) T.property
      rw [← he]
      exact ⟨(hf _).some.comp (subMulActionInclOfLE (hle T.val))⟩
  choose W ho hg hsub using hpatch
  let e := (Fintype.equivFin J).symm
  refine ⟨_, fun i => W (e i), fun i => (e i).2.val, fun _ => ho _, ?_, ?_, fun _ => hg _⟩
  · intro x
    let q := Quotient.mk (orbitRel G X) x
    let T : I := ⟨posFinset f q, posFinset_nonempty f q, hdim q⟩
    refine ⟨e.symm (label T), ?_⟩
    change x ∈ W (e (e.symm (label T)))
    rw [Equiv.apply_symm_apply]
    exact hsub _ ⟨T, rfl⟩ (show x ∈ V T from mem_ostrandSet_posFinset f q)
  · intro i
    obtain ⟨a, ha⟩ := (e i).2.property
    change (e i).2.val ∈ borelFamily k S
    rw [← ha]
    exact hH a

end TopComb
