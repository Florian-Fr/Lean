module

public import TopComb.HomotopyLemmas.ContractibleSubcomplex
public import TopComb.LatticeComplements.BasedQuotient
public import TopComb.Nerve.TwoCones
public import TopComb.PosetFibers.WedgeSuspension

/-!
# Complexes covered by overlapping pieces, relative to a contractible subcomplex

Let `N` be a simplicial complex, `A` a contractible subcomplex, and `B i`, `i ∈ I`, subcomplexes
such that every face of `N` lies in `A` or in some `B i`. The pieces `B i` may intersect outside
of `A`. All complexes and the index set may be infinite.

* `TopComb.LatticeComplements.Piece A B`: the pointed space `|B| / |A ∩ B|`.
* `TopComb.LatticeComplements.GluedWedge A B`: the quotient of the wedge of the spaces
  `|B i| / |A ∩ B i|` in which the points of different summands that come from the same point of
  `|N|` are identified.
* `TopComb.LatticeComplements.nonempty_homotopyEquiv_gluedWedge`: `|N|` is homotopy equivalent to
  this quotient space.
* `TopComb.LatticeComplements.nonempty_homotopyEquiv_piece`: if `B` is contractible, then
  `|B| / |A ∩ B|` is homotopy equivalent to the suspension of `A ∩ B`.
* `TopComb.LatticeComplements.eq_of_isGlued`: if `B i ∩ B j ⊆ A` for `i ≠ j`, then nothing is
  identified in the wedge.

For `B i ∩ B j ⊆ A` this is a form of `TopComb.Carriers.nonempty_homotopyEquiv_wedge_suspension`.

## References

* A. Björner, *Topological methods*, Handbook of Combinatorics, Elsevier, 1995, Lemmas 10.2 and
  10.4.
-/

@[expose] public section

open Set Topology AbstractSimplicialComplex PreAbstractSimplicialComplex TauCeti.SetLike
open TopComb.Nerve
open scoped ContinuousMap

namespace TopComb.LatticeComplements

variable {V I : Type*}

/-- The points of `|B|` that lie in `|A|`. -/
abbrev sharedPart (A B : PreAbstractSimplicialComplex V) : Set (Poly B) := {x | x.1 ∈ poly ⊤ A}

/-- The pointed quotient space `|B| / |A ∩ B|`. -/
abbrev Piece (A B : PreAbstractSimplicialComplex V) : Type _ := BasedQuotient (sharedPart A B)

/-- The wedge of the spaces `|B i| / |A ∩ B i|`. -/
abbrev PieceWedge (A : PreAbstractSimplicialComplex V) (B : I → PreAbstractSimplicialComplex V) :
    Type _ := Wedge (fun i => Piece A (B i)) fun i => BasedQuotient.pt (sharedPart A (B i))

/-- The relation on the wedge of the spaces `|B i| / |A ∩ B i|` that identifies the class of a point
of `|B i|` with the class of the same point in `|B j|`. -/
def IsGlued (A : PreAbstractSimplicialComplex V) (B : I → PreAbstractSimplicialComplex V)
    (v w : PieceWedge A B) : Prop :=
  ∃ (i j : I) (x : Poly (B i)) (y : Poly (B j)),
    (x : (⊤ : AbstractSimplicialComplex V).Realization) = y ∧
      v = Wedge.incl _ i (BasedQuotient.mk _ x) ∧ w = Wedge.incl _ j (BasedQuotient.mk _ y)

/-- **The quotient of the wedge of the spaces `|B i| / |A ∩ B i|`** in which the points of
different summands that are represented by the same point are identified. -/
def GluedWedge (A : PreAbstractSimplicialComplex V) (B : I → PreAbstractSimplicialComplex V) :
    Type _ := Quot (IsGlued A B)

instance (A : PreAbstractSimplicialComplex V) (B : I → PreAbstractSimplicialComplex V) :
    TopologicalSpace (GluedWedge A B) := inferInstanceAs (TopologicalSpace (Quot _))

/-- **Disjoint pieces.** If the pieces `B i` intersect only in `A`, then the relation identifies no
two different points of the wedge. -/
theorem eq_of_isGlued {A : PreAbstractSimplicialComplex V} {B : I → PreAbstractSimplicialComplex V}
    (h : ∀ i j, i ≠ j → B i ⊓ B j ≤ A) {v w : PieceWedge A B} (hvw : IsGlued A B v w) :
    v = w := by
  obtain ⟨i, j, x, y, hxy, rfl, rfl⟩ := hvw
  by_cases hij : i = j
  · subst hij
    rw [Subtype.ext hxy]
  · have hx : x.1 ∈ poly ⊤ A := h i j hij ⟨x.2, by rw [hxy]; exact y.2⟩
    have hy : y.1 ∈ poly ⊤ A := hxy ▸ hx
    rw [(BasedQuotient.mk_eq_pt (A := sharedPart A (B i))).2 hx,
      (BasedQuotient.mk_eq_pt (A := sharedPart A (B j))).2 hy, Wedge.incl_eq_pt.2 rfl,
      Wedge.incl_eq_pt.2 rfl]

/-- If the pieces `B i` intersect only in `A`, then the quotient space is the wedge. -/
def gluedWedgeHomeomorph {A : PreAbstractSimplicialComplex V}
    {B : I → PreAbstractSimplicialComplex V} (h : ∀ i j, i ≠ j → B i ⊓ B j ≤ A) :
    GluedWedge A B ≃ₜ PieceWedge A B where
  toFun := Quot.lift id fun _ _ hvw => eq_of_isGlued h hvw
  invFun := Quot.mk _
  left_inv := by rintro ⟨v⟩; rfl
  right_inv _ := rfl
  continuous_toFun := continuous_quot_lift _ continuous_id
  continuous_invFun := continuous_quot_mk

section Quotient

variable {N A : PreAbstractSimplicialComplex V}

/-- The inclusion of a closed simplex into the polyhedron. -/
private noncomputable def simplexIncl (N : PreAbstractSimplicialComplex V) {σ : Finset V}
    (hσ : σ ∈ N) (t : StandardSimplex σ) : Poly N :=
  ⟨faceInclusion ⊤ ⟨σ, PreAbstractSimplicialComplex.le_top N hσ⟩ t,
    support_faceInclusion_mem (PreAbstractSimplicialComplex.le_top N) hσ t⟩

private theorem continuous_simplexIncl {σ : Finset V} (hσ : σ ∈ N) :
    Continuous (simplexIncl N hσ) :=
  continuous_induced_rng.2 (continuous_faceInclusion ⊤
    ⟨σ, PreAbstractSimplicialComplex.le_top N hσ⟩)

private theorem isClosed_of_simplexIncl {s : Set (Poly N)}
    (h : ∀ (σ : Finset V) (hσ : σ ∈ N), IsClosed (simplexIncl N hσ ⁻¹' s)) : IsClosed s := by
  rw [(isClosed_poly_top N).isClosedEmbedding_subtypeVal.isClosed_iff_image_isClosed]
  refine isClosed_of_faceInclusion (PreAbstractSimplicialComplex.le_top N) ?_ fun σ hσ => ?_
  · rintro x ⟨y, -, rfl⟩
    exact y.2
  · convert h σ hσ using 1
    ext t
    constructor
    · rintro ⟨y, hy, hyt⟩
      have : y = simplexIncl N hσ t := Subtype.ext hyt
      rwa [this] at hy
    · exact fun ht => ⟨_, ht, rfl⟩

private theorem mk_eq_pt_iff {A B : PreAbstractSimplicialComplex V} {x : Poly B} :
    BasedQuotient.mk (sharedPart A B) x = BasedQuotient.pt (sharedPart A B) ↔ x.1 ∈ poly ⊤ A :=
  BasedQuotient.mk_eq_pt

/-- A continuous bijection onto `|N| / |A|` is a homeomorphism if the closed simplices of `N` that
do not lie in `A` lift. -/
private theorem isHomeomorph_of_lift {T : Type*} [TopologicalSpace T] {f : T → Piece A N}
    (hf : Continuous f) (hf' : Function.Bijective f)
    (h : ∀ σ (hσ : σ ∈ N), σ ∈ A ∨ ∃ g : StandardSimplex σ → T, Continuous g ∧
      ∀ t, f (g t) = BasedQuotient.mk _ (simplexIncl N hσ t)) : IsHomeomorph f := by
  refine isHomeomorph_iff_continuous_isClosedMap_bijective.2 ⟨hf, fun s hs => ?_, hf'⟩
  refine BasedQuotient.isClosed_iff.2 (isClosed_of_simplexIncl fun σ hσ => ?_)
  rcases h σ hσ with hσA | ⟨g, hg, hfg⟩
  · -- the simplex is mapped to the base point
    have hpt : ∀ t, BasedQuotient.mk (sharedPart A N) (simplexIncl N hσ t) =
        BasedQuotient.pt _ := fun t => BasedQuotient.mk_eq_pt.2
      (support_faceInclusion_mem (PreAbstractSimplicialComplex.le_top A) hσA t)
    have hset : simplexIncl N hσ ⁻¹' (BasedQuotient.mk (sharedPart A N) ⁻¹' (f '' s)) =
        {_t | BasedQuotient.pt (sharedPart A N) ∈ f '' s} := by
      ext t
      rw [mem_preimage, mem_preimage, hpt t]
      rfl
    rw [hset]
    exact isClosed_const
  · have hset : simplexIncl N hσ ⁻¹' (BasedQuotient.mk (sharedPart A N) ⁻¹' (f '' s)) =
        g ⁻¹' s := by
      ext t
      rw [mem_preimage, mem_preimage, ← hfg t, hf'.1.mem_set_image]
      rfl
    rw [hset]
    exact hs.preimage hg

/-- Collapsing a contractible subcomplex is a homotopy equivalence. -/
private theorem nonempty_homotopyEquiv_basedQuotient (hAN : A ≤ N) [ContractibleSpace (Poly A)] :
    Nonempty (Poly N ≃ₕ Piece A N) := by
  obtain ⟨a⟩ : Nonempty (Poly A) := inferInstance
  have hc : ContractibleSpace ↥{p : Poly N | (p : Realization ⊤).1.support ∈ A} := by
    let e : Poly A ≃ₜ sharedPart A N :=
      { toFun := fun x => ⟨⟨x.1, hAN x.2⟩, x.2⟩
        invFun := fun x => ⟨x.1.1, x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    exact e.symm.contractibleSpace
  exact ⟨(hasHomotopyExtensionProperty_support_mem A N).collapseHomotopyEquiv
    (q := ⟨BasedQuotient.mk (sharedPart A N), BasedQuotient.continuous_mk⟩)
    (BasedQuotient.isQuotientMap_mk ⟨⟨a.1, hAN a.2⟩, a.2⟩) fun _ _ => BasedQuotient.mk_eq_mk⟩

/-- The map of the quotients that is induced by the inclusion of a subcomplex. -/
private def pieceMap (A : PreAbstractSimplicialComplex V) {B N : PreAbstractSimplicialComplex V}
    (h : B ≤ N) : Piece A B → Piece A N :=
  BasedQuotient.lift (BasedQuotient.pt _) (fun x => BasedQuotient.mk _ ⟨x.1, h x.2⟩)
    fun _ hx => BasedQuotient.mk_eq_pt.2 hx

private theorem continuous_pieceMap {B : PreAbstractSimplicialComplex V} (h : B ≤ N) :
    Continuous (pieceMap A h) :=
  BasedQuotient.continuous_lift _ (BasedQuotient.continuous_mk.comp (by fun_prop))

private theorem pieceMap_injective {B : PreAbstractSimplicialComplex V} (h : B ≤ N) :
    Function.Injective (pieceMap A h) := by
  intro x y hxy
  induction x using BasedQuotient.ind with
  | hpt =>
    induction y using BasedQuotient.ind with
    | hpt => rfl
    | hmk y => exact ((mk_eq_pt_iff (x := y)).2
        ((mk_eq_pt_iff (x := ⟨y.1, h y.2⟩)).1 hxy.symm)).symm
  | hmk x =>
    induction y using BasedQuotient.ind with
    | hpt => exact (mk_eq_pt_iff (x := x)).2 ((mk_eq_pt_iff (x := ⟨x.1, h x.2⟩)).1 hxy)
    | hmk y => exact BasedQuotient.mk_eq_mk.2 ((BasedQuotient.mk_eq_mk.1 hxy).imp
        (fun h => Subtype.ext (congrArg (fun z => z.1) h)) id)

variable {B : I → PreAbstractSimplicialComplex V}

/-- The map from the quotient of the wedge to `|N| / |A|`. -/
private def gluedMap (hB : ∀ i, B i ≤ N) : GluedWedge A B → Piece A N :=
  Quot.lift (BasedQuotient.lift (BasedQuotient.pt _) (fun p => pieceMap A (hB p.1) p.2)
    (by
      rintro ⟨i, x⟩ hx
      exact congrArg (pieceMap A (hB i)) (hx : x = BasedQuotient.pt _))) (by
      rintro _ _ ⟨i, j, x, y, hxy, rfl, rfl⟩
      exact congrArg (BasedQuotient.mk _) (Subtype.ext hxy))

private theorem gluedMap_incl (hB : ∀ i, B i ≤ N) (i : I) (x : Piece A (B i)) :
    gluedMap hB (Quot.mk _ (Wedge.incl _ i x)) = pieceMap A (hB i) x := rfl

/-- **Collapsing a contractible subcomplex of a complex that is covered by overlapping pieces.**
Let `A` be a contractible subcomplex of a simplicial complex `N`, and let `B i` be subcomplexes such
that every face of `N` lies in `A` or in some `B i`. Then `|N|` is homotopy equivalent to the
quotient of the wedge of the pointed spaces `|B i| / |A ∩ B i|` in which the points of different
summands that come from the same point of `|N|` are identified. The complexes and the index set may
be infinite. -/
theorem nonempty_homotopyEquiv_gluedWedge (hAN : A ≤ N) (hB : ∀ i, B i ≤ N)
    (hcover : ∀ σ ∈ N, σ ∈ A ∨ ∃ i, σ ∈ B i) [ContractibleSpace (Poly A)] :
    Nonempty (Poly N ≃ₕ GluedWedge A B) := by
  obtain ⟨e⟩ := nonempty_homotopyEquiv_basedQuotient hAN
  have hcont : Continuous (gluedMap (A := A) hB) := by
    refine continuous_quot_lift _ ((Wedge.continuous_iff
      (z := fun i => BasedQuotient.pt (sharedPart A (B i)))).2 fun i => ?_)
    exact continuous_pieceMap (hB i)
  -- the classes of the points of the wedge
  have hcases : ∀ z : GluedWedge A B, z = Quot.mk _ (Wedge.pt _) ∨
      ∃ i, ∃ x : Poly (B i), z = Quot.mk _ (Wedge.incl _ i (BasedQuotient.mk _ x)) := by
    rintro ⟨w⟩
    induction w using Wedge.ind with
    | hpt => exact Or.inl rfl
    | hincl i x =>
      induction x using BasedQuotient.ind with
      | hpt => exact Or.inl (congrArg (Quot.mk _) (Wedge.incl_eq_pt.2 rfl))
      | hmk x => exact Or.inr ⟨i, x, rfl⟩
  have hbase : ∀ (i : I) (x : Poly (B i)), x.1 ∈ poly ⊤ A →
      (Quot.mk _ (Wedge.incl _ i (BasedQuotient.mk _ x)) : GluedWedge A B) =
        Quot.mk _ (Wedge.pt _) := fun i x hx =>
    congrArg (Quot.mk _) (Wedge.incl_eq_pt.2 (mk_eq_pt_iff.2 hx))
  have hbij : Function.Bijective (gluedMap (A := A) hB) := by
    constructor
    · intro z z' h
      rcases hcases z with rfl | ⟨i, x, rfl⟩ <;> rcases hcases z' with rfl | ⟨j, y, rfl⟩
      · rfl
      · exact (hbase j y (mk_eq_pt_iff.1 h.symm :)).symm
      · exact hbase i x (mk_eq_pt_iff.1 h :)
      · rcases BasedQuotient.mk_eq_mk.1 h with h | h
        · exact Quot.sound ⟨i, j, x, y, congrArg (fun z => z.1) h, rfl, rfl⟩
        · rw [hbase i x h.1, hbase j y h.2]
    · intro z
      induction z using BasedQuotient.ind with
      | hpt => exact ⟨Quot.mk _ (Wedge.pt _), rfl⟩
      | hmk x =>
        rcases hcover _ x.2 with hx | ⟨i, hx⟩
        · exact ⟨Quot.mk _ (Wedge.pt _), (mk_eq_pt_iff.2 hx).symm⟩
        · exact ⟨Quot.mk _ (Wedge.incl _ i (BasedQuotient.mk _ ⟨x.1, hx⟩)), rfl⟩
  have hh := isHomeomorph_of_lift hcont hbij fun σ hσ => (hcover σ hσ).imp id fun ⟨i, hi⟩ =>
    ⟨fun t => Quot.mk _ (Wedge.incl _ i (BasedQuotient.mk _ (simplexIncl (B i) hi t))),
      continuous_quot_mk.comp ((Wedge.continuous_incl i).comp
        (BasedQuotient.continuous_mk.comp (continuous_simplexIncl hi))), fun _ => rfl⟩
  exact ⟨e.trans hh.homeomorph.symm.toHomotopyEquiv⟩

end Quotient

/-! ### The homotopy type of a piece -/

section Suspension

variable [DecidableEq V]

/-- **The quotient of a contractible complex by a subcomplex** is homotopy equivalent to the
suspension of the subcomplex. Here `|B| / |A ∩ B|` is the pointed quotient space, so for
`A ∩ B = ∅` both spaces have the homotopy type of two points. -/
theorem nonempty_homotopyEquiv_piece (A B : PreAbstractSimplicialComplex V)
    [ContractibleSpace (Poly B)] : Nonempty (Piece A B ≃ₕ Poly (suspension (A ⊓ B))) := by
  classical
  let c : V ↪ V ⊕ Bool := Function.Embedding.inl
  let B' : PreAbstractSimplicialComplex (V ⊕ Bool) := B.map c
  let C : PreAbstractSimplicialComplex (V ⊕ Bool) := (A ⊓ B).join (simplex {false})
  have hleft : ∀ s : Finset V, (s.image c).toLeft = s := fun s => by ext; simp [c]
  have hright : ∀ s : Finset V, (s.image c).toRight = ∅ := fun s => by ext; simp [c]
  have hmem : ∀ s ∈ B, (s.image c ∈ C ↔ s ∈ A) := fun s hs => by
    rw [PreAbstractSimplicialComplex.mem_join_iff, hleft, hright]
    have hne := (B.isRelLowerSet_faces hs).1
    constructor
    · rintro ⟨-, h | h, -⟩
      · exact (hne.ne_empty h).elim
      · exact h.1
    · exact fun h => ⟨hne.image _, Or.inr ⟨h, hs⟩, Or.inl rfl⟩
  have : ContractibleSpace (Poly B') := (relabelHomeomorph B c).symm.contractibleSpace
  have : ContractibleSpace (Poly C) := contractibleSpace_join_simplex _ _
  -- `|B ∪ cone| / |cone| = |B| / |A ∩ B|`
  obtain ⟨e₁⟩ := nonempty_homotopyEquiv_gluedWedge (N := B' ⊔ C) (A := C)
    (B := fun _ : PUnit.{1} => B') le_sup_right (fun _ => le_sup_left)
    fun σ hσ => (mem_sup_iff.1 hσ).symm.imp id fun h => ⟨PUnit.unit, h⟩
  let e₂ : GluedWedge C (fun _ : PUnit.{1} => B') ≃ₜ PieceWedge C (fun _ : PUnit.{1} => B') :=
    gluedWedgeHomeomorph fun i j hij => (hij (Subsingleton.elim i j)).elim
  let e₃ : PieceWedge C (fun _ : PUnit.{1} => B') ≃ₜ Piece C B' :=
    { toFun := BasedQuotient.lift (BasedQuotient.pt (sharedPart C B'))
        (fun p : Σ _ : PUnit.{1}, Piece C B' => p.2) fun _ h => h
      invFun := Wedge.incl (fun _ : PUnit.{1} => BasedQuotient.pt (sharedPart C B')) PUnit.unit
      left_inv := fun w => by
        induction w using Wedge.ind with
        | hpt => exact Wedge.incl_eq_pt.2 rfl
        | hincl i x => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (Wedge.continuous_iff
        (z := fun _ : PUnit.{1} => BasedQuotient.pt (sharedPart C B'))).2 fun _ => continuous_id
      continuous_invFun := Wedge.continuous_incl _ }
  let e₄ : Piece A B ≃ₜ Piece C B' := BasedQuotient.congr (relabelHomeomorph B c) fun x => by
    have h : ((relabelHomeomorph B c x).1.1.support) = x.1.1.support.image c := by
      have h' : (relabelHomeomorph B c x).1.1 = Finsupp.mapDomain c x.1.1 :=
        B.relabelingHomeomorph_val c _ _ x
      rw [h', Finsupp.mapDomain_support_of_injective c.injective]
    change (relabelHomeomorph B c x).1.1.support ∈ C ↔ x.1.1.support ∈ A
    rw [h]
    exact hmem _ x.2
  obtain ⟨e₅⟩ := nonempty_homotopyEquiv_suspension_inf (P := B' ⊔ C) (K₁ := B') (K₂ := C) rfl
  have hinf : B' ⊓ C = (A ⊓ B).map c := by
    refine SetLike.ext fun s => ?_
    rw [mem_map_iff]
    constructor
    · rintro ⟨hs, hC⟩
      obtain ⟨t, ht, rfl⟩ := mem_map_iff.1 hs
      exact ⟨t, ⟨(hmem t ht).1 hC, ht⟩, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨mem_map_iff.2 ⟨t, ht.2, rfl⟩, (hmem t ht.2).2 ht.1⟩
  have hs : (suspension (A ⊓ B)).map (c.sumMap (Function.Embedding.refl Bool)) =
      suspension (B' ⊓ C) := by rw [map_suspension, hinf]
  have e₆ := (relabelHomeomorph (suspension (A ⊓ B))
    (c.sumMap (Function.Embedding.refl Bool))).trans (congrHomeomorph hs)
  exact ⟨((e₄.trans (e₃.symm.trans e₂.symm)).toHomotopyEquiv.trans e₁.symm).trans
    (e₅.trans e₆.symm.toHomotopyEquiv)⟩

end Suspension

end TopComb.LatticeComplements
