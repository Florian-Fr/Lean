module

public import TopComb.Carriers.ConeReplacement
public import TopComb.PosetFibers.WedgeSuspension

/-!
# Wedges of suspensions from infinitely many pieces

Let a simplicial complex `N` be the union of a contractible subcomplex `A₀` and contractible
subcomplexes `A i`, `i ∈ I`, such that `A i ∩ A j ⊆ A₀` for `i ≠ j`. The index set may be infinite.

* `TopComb.Carriers.nonempty_homotopyEquiv_wedge_suspension`: `N` is homotopy equivalent to the
  wedge of the suspensions of the complexes `A₀ ∩ A i`. The suspension of a complex without faces
  consists of two points.
* `TopComb.Carriers.nonempty_homotopyEquiv_wedge_suspension_link`: let `F` be a set of vertices
  such that no face has two vertices in `F`. If the faces without vertices in `F` form a
  contractible complex, then `N` is homotopy equivalent to the wedge of the suspensions of the links
  of the vertices in `F`.
* `TopComb.Carriers.nonempty_homotopyEquiv_wedge_of_isAntichain`: the case of the order complex of a
  poset and an antichain.

For a finite set `F` the last two statements are
`TopComb.nonempty_homotopyEquiv_onePointWedge_suspension` and
`TopComb.nonempty_homotopyEquiv_onePointWedge_of_isAntichain`; they are proved there by gluing in
one vertex of `F` at a time.

## Outline of the proof

By `TopComb.Carriers.nonempty_homotopyEquiv_gluePoset` the complex `N` corresponds to the poset `Q`
of the faces of `A₀` and the indices. Let `R` be the poset `Q` with a further element that lies
above all faces of `A₀`. Since `A₀` is contractible, the inclusion `Q → R` is a homotopy
equivalence. The wedge is the union of the disjoint complexes `A₀ ∩ A i`, of a cone over each of
them, and of one cone over all of them. It corresponds to a poset `R'`, and the map `R' → R` that
forgets to which of the disjoint complexes a face belongs is a homotopy equivalence, since its upper
fibers are contractible.

## References

* A. Björner, J. W. Walker, *A homotopy complementation formula for partially ordered sets*,
  European J. Combin. 4 (1983), 11–19.
* A. Björner, *Topological methods*, Handbook of Combinatorics, Elsevier, 1995, Lemma 10.4.
-/

@[expose] public section

open Set AbstractSimplicialComplex PreAbstractSimplicialComplex TauCeti.SetLike TopComb.Nerve
open TauCeti.AbstractSimplicialComplex
open scoped ContinuousMap

universe u

namespace TopComb.Carriers

open GluePoset

section Wedge

variable {V I : Type*} {A₀ : PreAbstractSimplicialComplex V}
  {A : I → PreAbstractSimplicialComplex V}

/-- The family `A` with a further member, the complex of all finite sets. -/
private def withTop (A : I → PreAbstractSimplicialComplex V) :
    Option I → PreAbstractSimplicialComplex V
  | none => ⊤
  | some i => A i

/-- If `A₀` is contractible, a further index above all faces of `A₀` does not change the homotopy
type. -/
private theorem nonempty_homotopyEquiv_withTop (hc : ContractibleSpace (Poly A₀)) :
    Nonempty ((orderComplex (GluePoset A₀ A)).Realization ≃ₕ
      (orderComplex (GluePoset A₀ (withTop A))).Realization) := by
  classical
  let p : GluePoset A₀ A →o GluePoset A₀ (withTop A) :=
    { toFun := fun x => match x with
        | face σ => face σ
        | apex i => apex (some i)
      monotone' := by
        rintro (σ | i) (τ | j) h
        · exact h
        · exact h
        · exact h.elim
        · exact congrArg some h }
  obtain ⟨e, -⟩ := exists_homotopyEquiv_orderComplexMap_of_contractible_Iic p fun y => by
    rcases y with τ | _ | i
    · exact contractibleSpace_realization_orderComplex_of_forall_le ⟨face τ, le_rfl⟩ fun x => by
        obtain ⟨σ | i, h⟩ := x
        · exact h
        · exact h.elim
    · let e : {x : GluePoset A₀ A // p x ≤ apex none} ≃o Face A₀ :=
        { toFun := fun x => match x with
            | ⟨face σ, _⟩ => σ
            | ⟨apex i, h⟩ => (Option.some_ne_none i h).elim
          invFun := fun σ => ⟨face σ, (A₀.isRelLowerSet_faces σ.2).1⟩
          left_inv := by
            rintro ⟨σ | i, h⟩
            · rfl
            · exact (Option.some_ne_none i h).elim
          right_inv := fun _ => rfl
          map_rel_iff' := by
            rintro ⟨σ | i, h⟩ ⟨τ | j, h'⟩
            · exact Iff.rfl
            · exact (Option.some_ne_none j h').elim
            · exact (Option.some_ne_none i h).elim
            · exact (Option.some_ne_none i h).elim }
      exact ((orderComplexHomeomorphOfOrderIso e).trans
        (orderComplexFaceHomeomorph _)).contractibleSpace
    · exact contractibleSpace_realization_orderComplex_of_forall_le ⟨apex i, le_rfl⟩ fun x => by
        obtain ⟨σ | j, h⟩ := x
        · exact h
        · exact Option.some_injective _ h
  exact ⟨e⟩

variable [DecidableEq V] [DecidableEq I]

variable (A₀ A) in
/-- The disjoint union of the complexes `A₀ ∩ A i`. -/
private def disjointPieces : PreAbstractSimplicialComplex (I × V) where
  faces := {s | ∃ i, s ∈ (A₀ ⊓ A i).map (Function.Embedding.sectR i V)}
  isRelLowerSet_faces := by
    rintro s ⟨i, hs⟩
    have := ((A₀ ⊓ A i).map (Function.Embedding.sectR i V)).isRelLowerSet_faces hs
    exact ⟨this.1, fun t hts ht => ⟨i, this.2 hts ht⟩⟩

variable (A₀ A) in
/-- The pieces of the disjoint union, and the complex of all finite sets. -/
private def pieces : Option I → PreAbstractSimplicialComplex (I × V) :=
  withTop fun i => (A₀ ⊓ A i).map (Function.Embedding.sectR i V)

private theorem image_snd {i : I} (t : Finset V) :
    (t.image (Function.Embedding.sectR i V)).image Prod.snd = t := by
  rw [Finset.image_image]
  exact Finset.image_id

/-- The poset of the wedge maps to the poset of `N` by a homotopy equivalence. -/
private theorem nonempty_homotopyEquiv_pieces :
    Nonempty ((orderComplex (GluePoset (disjointPieces A₀ A) (pieces A₀ A))).Realization ≃ₕ
      (orderComplex (GluePoset A₀ (withTop A))).Realization) := by
  have hsnd : ∀ s ∈ disjointPieces A₀ A, s.image Prod.snd ∈ A₀ := by
    rintro s ⟨i, hs⟩
    obtain ⟨t, ht, rfl⟩ := mem_map_iff.1 hs
    rw [image_snd]
    exact ht.1
  let q : GluePoset (disjointPieces A₀ A) (pieces A₀ A) →o GluePoset A₀ (withTop A) :=
    { toFun := fun x => match x with
        | face s => face ⟨s.1.image Prod.snd, hsnd s.1 s.2⟩
        | apex o => apex o
      monotone' := by
        rintro (s | o) (t | o') h
        · exact Finset.image_subset_image (h : s.1 ⊆ t.1)
        · rcases o' with _ | i
          · exact (A₀.isRelLowerSet_faces (hsnd s.1 s.2)).1
          · obtain ⟨t, ht, hts⟩ := mem_map_iff.1
              (h : s.1 ∈ (A₀ ⊓ A i).map (Function.Embedding.sectR i V))
            change s.1.image Prod.snd ∈ A i
            rw [← hts, image_snd]
            exact ht.2
        · exact h.elim
        · exact h }
  classical
  obtain ⟨e, -⟩ := exists_homotopyEquiv_orderComplexMap_of_contractible_Ici q fun y => by
    rcases y with σ | o
    · -- `(i, τ) ≥ (i, σ) ≤ none`, `i ≥ (i, σ) ≤ none`
      have hfil : ∀ s : Face (disjointPieces A₀ A), σ.1 ⊆ s.1.image Prod.snd →
          s.1.filter (fun x => x.2 ∈ σ.1) ∈ disjointPieces A₀ A := fun s hs => by
        refine ((disjointPieces A₀ A).isRelLowerSet_faces s.2).2 (Finset.filter_subset _ _) ?_
        obtain ⟨v, hv⟩ := (A₀.isRelLowerSet_faces σ.2).1
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (hs hv)
        exact ⟨x, Finset.mem_filter.2 ⟨hx, hv⟩⟩
      have hσi : ∀ i, σ.1 ∈ A i →
          σ.1.image (Function.Embedding.sectR i V) ∈ (A₀ ⊓ A i).map
            (Function.Embedding.sectR i V) := fun i hi => mem_map_iff.2 ⟨σ.1, ⟨σ.2, hi⟩, rfl⟩
      have himg : ∀ s : Finset (I × V), σ.1 ⊆ s.image Prod.snd →
          σ.1 ⊆ (s.filter fun x => x.2 ∈ σ.1).image Prod.snd := fun s hs v hv => by
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (hs hv)
        exact Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hx, hv⟩)
      let r : {x : GluePoset (disjointPieces A₀ A) (pieces A₀ A) // face σ ≤ q x} →o
          {x : GluePoset (disjointPieces A₀ A) (pieces A₀ A) // face σ ≤ q x} :=
        { toFun := fun x => match x with
            | ⟨face s, h⟩ => ⟨face ⟨_, hfil s h⟩, himg s.1 h⟩
            | ⟨apex none, h⟩ => ⟨apex none, h⟩
            | ⟨apex (some i), h⟩ => ⟨face ⟨_, i, hσi i h⟩, (image_snd σ.1).ge⟩
          monotone' := by
            rintro ⟨s | _ | i, hs⟩ ⟨t | _ | j, ht⟩ h
            · exact Finset.filter_subset_filter _ (h : s.1 ⊆ t.1)
            · exact ((disjointPieces A₀ A).isRelLowerSet_faces (hfil s hs)).1
            · obtain ⟨t, ht, hts⟩ := mem_map_iff.1
                (h : s.1 ∈ (A₀ ⊓ A j).map (Function.Embedding.sectR j V))
              intro x hx
              obtain ⟨hx, hxσ⟩ := Finset.mem_filter.1 hx
              rw [← hts] at hx
              obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hx
              exact Finset.mem_image_of_mem _ hxσ
            · exact h.elim
            · exact le_rfl
            · exact (Option.some_ne_none j (h : none = some j).symm).elim
            · exact h.elim
            · exact (Option.some_ne_none i h).elim
            · obtain rfl : i = j := Option.some_injective _ h
              exact le_rfl }
      refine contractibleSpace_realization_orderComplex_of_zigzag' OrderHom.id r
        ⟨apex none, (A₀.isRelLowerSet_faces σ.2).1⟩ le_rfl ?_ ?_
      · rintro ⟨s | _ | i, hs⟩
        · exact Finset.filter_subset _ _
        · exact le_rfl
        · exact hσi i hs
      · rintro ⟨s | _ | i, hs⟩
        · exact ((disjointPieces A₀ A).isRelLowerSet_faces (hfil s hs)).1
        · exact le_rfl
        · exact ((disjointPieces A₀ A).isRelLowerSet_faces ⟨i, hσi i hs⟩).1
    · refine contractibleSpace_realization_orderComplex_of_forall_le ⟨apex o, le_rfl⟩ ?_
      rintro ⟨s | o', h⟩
      · exact h.elim
      · exact Eq.symm h
  exact ⟨e⟩

/-- The apex of the lower cone over the `i`-th piece, and the common apex of the upper cones. -/
private def coneApex (i : I) : Bool → Option I
  | false => some i
  | true => none

/-- The vertices of the wedge. The common apex `none` is the base point. -/
private def wedgeVertex : (I × V) ⊕ Option I ↪ PUnit.{u + 1} ⊕ I × (V ⊕ Bool) where
  toFun
    | Sum.inl (i, v) => Sum.inr (i, Sum.inl v)
    | Sum.inr (some i) => Sum.inr (i, Sum.inr false)
    | Sum.inr none => Sum.inl PUnit.unit
  inj' := by
    rintro (⟨i, v⟩ | _ | i) (⟨j, w⟩ | _ | j) h <;> simp_all

private theorem disjSum_nonempty_iff {α β : Type*} {a : Finset α} {b : Finset β} :
    (a.disjSum b).Nonempty ↔ a.Nonempty ∨ b.Nonempty := by
  rw [Finset.nonempty_iff_ne_empty, Ne, Finset.disjSum_eq_empty, not_and_or,
    Finset.nonempty_iff_ne_empty, Finset.nonempty_iff_ne_empty]

private theorem image_wedgeVertex (i : I) (t : Finset V) (b : Finset Bool) :
    ((t.image (Function.Embedding.sectR i V)).disjSum (b.image (coneApex i))).image
      wedgeVertex.{u} =
    (t.disjSum b).image (attachVertex (fun _ => PUnit.unit) (fun _ => Sum.inr true) i) := by
  have h : (t.image (Function.Embedding.sectR i V)).disjSum (b.image (coneApex i)) =
      (t.disjSum b).image (Sum.map (Function.Embedding.sectR i V) (coneApex i)) := by
    ext (x | x) <;> simp
  rw [h, Finset.image_image]
  refine Finset.image_congr fun x _ => ?_
  rcases x with v | _ | _
  · exact (attachVertex_of_ne (y := fun _ : I => PUnit.unit.{u + 1}) (j := i)
      (Sum.inl_ne_inr : (Sum.inl v : V ⊕ Bool) ≠ Sum.inr true)).symm
  · exact (attachVertex_of_ne (y := fun _ : I => PUnit.unit.{u + 1}) (j := i)
      (by simp : (Sum.inr false : V ⊕ Bool) ≠ Sum.inr true)).symm
  · exact (attachVertex_self (y := fun _ : I => PUnit.unit.{u + 1})
      (k := fun _ : I => (Sum.inr true : V ⊕ Bool)) i).symm

/-- The wedge of the suspensions is the complex with a cone over each of the disjoint pieces and a
cone over all of them. -/
private theorem map_raiseCones_pieces :
    (raiseCones (disjointPieces A₀ A) (pieces A₀ A)).map wedgeVertex.{u} =
      onePointWedge.{u} (fun i => suspension (A₀ ⊓ A i)) fun _ => Sum.inr true := by
  have hbase : ({Sum.inl PUnit.unit} : Finset (PUnit.{u + 1} ⊕ I × (V ⊕ Bool))) ∈
      onePointWedge.{u} (fun i => suspension (A₀ ⊓ A i)) fun _ => Sum.inr true :=
    singleton_mem_onePointWedge _ _
  -- the faces of the wedge
  have hW : ∀ (i : I) (t : Finset V) (b : Finset Bool), (t.disjSum b).Nonempty →
      (t = ∅ ∨ t ∈ A₀ ⊓ A i) → (b = ∅ ∨ b ∈ sphereZero) →
      ((t.image (Function.Embedding.sectR i V)).disjSum (b.image (coneApex i))).image
        wedgeVertex.{u} ∈ onePointWedge.{u} (fun i => suspension (A₀ ⊓ A i))
          fun _ => Sum.inr true := fun i t b hne ht hb => by
    rw [image_wedgeVertex]
    refine Or.inr ⟨i, mem_map_iff.2 ⟨_, ?_, rfl⟩⟩
    refine PreAbstractSimplicialComplex.mem_join_iff.2 ⟨hne, ?_, ?_⟩
    · rwa [Finset.toLeft_disjSum]
    · rwa [Finset.toRight_disjSum]
  refine SetLike.ext fun s => ?_
  rw [mem_map_iff]
  constructor
  · rintro ⟨w, hw, rfl⟩
    rcases hw with hw | ⟨o, hw⟩
    · obtain ⟨_, ⟨i, hr⟩, rfl⟩ := mem_map_iff.1 hw
      obtain ⟨t, ht, rfl⟩ := mem_map_iff.1 hr
      have := hW i t ∅
        (disjSum_nonempty_iff.2 (Or.inl ((A₀ ⊓ A i).isRelLowerSet_faces ht).1)) (Or.inr ht)
        (Or.inl rfl)
      convert this using 2
      ext (x | x) <;> simp
    · obtain ⟨hne, hl, hr⟩ := PreAbstractSimplicialComplex.mem_join_iff.1 hw
      have hr' : w.toRight = ∅ ∨ w.toRight = {o} := hr.imp id fun h =>
        (Finset.Nonempty.subset_singleton_iff (mem_simplex.1 h).1).1 (mem_simplex.1 h).2
      have hwd : w = w.toLeft.disjSum w.toRight := Finset.toLeft_disjSum_toRight.symm
      rcases o with _ | i
      · rcases hl with hl | ⟨⟨i, hl⟩, -⟩
        · rcases hr' with hr' | hr'
          · rw [hwd, hl, hr'] at hne
            simp at hne
          · rw [hwd, hl, hr']
            have h : (∅ : Finset (I × V)).disjSum ({none} : Finset (Option I)) =
                {Sum.inr none} := by
              ext (x | x) <;> simp
            rw [h, Finset.image_singleton]
            exact hbase
        · obtain ⟨t, ht, htl⟩ := mem_map_iff.1 hl
          have htne := ((A₀ ⊓ A i).isRelLowerSet_faces ht).1
          rw [hwd, ← htl]
          rcases hr' with hr' | hr'
          · rw [hr']
            exact hW i t ∅ (disjSum_nonempty_iff.2 (Or.inl htne)) (Or.inr ht) (Or.inl rfl)
          · rw [hr']
            exact hW i t {true} (disjSum_nonempty_iff.2 (Or.inl htne)) (Or.inr ht)
              (Or.inr (mem_sphereZero.2 (Or.inr rfl)))
      · have hl' : ∃ t : Finset V, (t = ∅ ∨ t ∈ A₀ ⊓ A i) ∧
            t.image (Function.Embedding.sectR i V) = w.toLeft := by
          rcases hl with hl | ⟨-, hl⟩
          · exact ⟨∅, Or.inl rfl, by rw [hl, Finset.image_empty]⟩
          · obtain ⟨t, ht, htl⟩ := mem_map_iff.1 (hl : w.toLeft ∈
              (A₀ ⊓ A i).map (Function.Embedding.sectR i V))
            exact ⟨t, Or.inr ht, htl⟩
        obtain ⟨t, ht, htl⟩ := hl'
        rw [hwd, ← htl] at hne ⊢
        rcases hr' with hr' | hr'
        · rw [hr'] at hne ⊢
          refine hW i t ∅ ?_ ht (Or.inl rfl)
          exact disjSum_nonempty_iff.2 ((disjSum_nonempty_iff.1 hne).imp
            Finset.image_nonempty.1 fun h => (Finset.not_nonempty_empty h).elim)
        · rw [hr']
          exact hW i t {false}
            (disjSum_nonempty_iff.2 (Or.inr (Finset.singleton_nonempty _))) ht
            (Or.inr (mem_sphereZero.2 (Or.inl rfl)))
  · rintro (hs | ⟨i, hs⟩)
    · obtain ⟨t, ht, rfl⟩ := mem_map_iff.1 hs
      rw [mem_point] at ht
      subst ht
      refine ⟨{Sum.inr none}, Or.inr ⟨none, ?_⟩, rfl⟩
      exact (isCone_join_simplex_singleton _ _).apex_mem
    · obtain ⟨w, hw, rfl⟩ := mem_map_iff.1 hs
      obtain ⟨hne, hl, hr⟩ := PreAbstractSimplicialComplex.mem_join_iff.1 hw
      have hwd : w = w.toLeft.disjSum w.toRight := Finset.toLeft_disjSum_toRight.symm
      refine ⟨(w.toLeft.image (Function.Embedding.sectR i V)).disjSum
        (w.toRight.image (coneApex i)), ?_, by
          rw [image_wedgeVertex, ← hwd]⟩
      have hne' : ((w.toLeft.image (Function.Embedding.sectR i V)).disjSum
          (w.toRight.image (coneApex i))).Nonempty := by
        rw [hwd] at hne
        exact disjSum_nonempty_iff.2 ((disjSum_nonempty_iff.1 hne).imp (·.image _) (·.image _))
      have hD : w.toLeft.image (Function.Embedding.sectR i V) = ∅ ∨
          w.toLeft.image (Function.Embedding.sectR i V) ∈
            (A₀ ⊓ A i).map (Function.Embedding.sectR i V) :=
        hl.imp (fun h => by rw [h, Finset.image_empty]) fun h => mem_map_iff.2 ⟨_, h, rfl⟩
      have hj : ∀ o, (w.toRight.image (coneApex i) = ∅ ∨ w.toRight.image (coneApex i) = {o}) →
          ((w.toLeft.image (Function.Embedding.sectR i V)) ∈
            (A₀ ⊓ A i).map (Function.Embedding.sectR i V) →
          (w.toLeft.image (Function.Embedding.sectR i V)) ∈ pieces A₀ A o) →
          (w.toLeft.image (Function.Embedding.sectR i V)).disjSum (w.toRight.image (coneApex i)) ∈
            raiseCones (disjointPieces A₀ A) (pieces A₀ A) := fun o ho hoD =>
        Or.inr ⟨o, PreAbstractSimplicialComplex.mem_join_iff.2 ⟨hne', by
          rw [Finset.toLeft_disjSum]
          exact hD.imp id fun h => ⟨⟨i, h⟩, hoD h⟩, by
          rw [Finset.toRight_disjSum]
          refine ho.imp id fun h => ?_
          rw [h]
          exact mem_simplex.2 ⟨Finset.singleton_nonempty _, subset_rfl⟩⟩⟩
      rcases hr with hr | hr
      · refine hj (some i) (Or.inl (by rw [hr, Finset.image_empty])) fun h => h
      · rcases mem_sphereZero.1 hr with hr | hr
        · exact hj (some i) (Or.inr (by rw [hr, Finset.image_singleton]; rfl)) fun h => h
        · exact hj none (Or.inr (by rw [hr, Finset.image_singleton]; rfl)) fun h =>
            (((A₀ ⊓ A i).map (Function.Embedding.sectR i V)).isRelLowerSet_faces h).1

/-- **Wedges of suspensions** (A. Björner, *Topological methods*, Handbook of Combinatorics, 1995,
Lemma 10.4 (ii), for finitely many pieces). Let a simplicial complex `N` be the union of a
contractible subcomplex `A₀` and contractible subcomplexes `A i` such that `A i ∩ A j ⊆ A₀` for
`i ≠ j`. Then `N` is homotopy equivalent to the wedge of the suspensions of the complexes
`A₀ ∩ A i`. The index set and the complexes may be infinite. -/
theorem nonempty_homotopyEquiv_wedge_suspension {N : PreAbstractSimplicialComplex V}
    (hA₀ : A₀ ≤ N) (hA : ∀ i, A i ≤ N) (hcover : ∀ σ ∈ N, σ ∈ A₀ ∨ ∃ i, σ ∈ A i)
    (hinter : ∀ i j, i ≠ j → ∀ σ, σ ∈ A i → σ ∈ A j → σ ∈ A₀)
    (hcontr₀ : ContractibleSpace (Poly A₀)) (hcontr : ∀ i, ContractibleSpace (Poly (A i))) :
    Nonempty (Poly N ≃ₕ Poly (onePointWedge.{u} (fun i => suspension (A₀ ⊓ A i))
      fun _ => Sum.inr true)) := by
  obtain ⟨e₁⟩ := nonempty_homotopyEquiv_gluePoset hA₀ hA hcover hinter hcontr
  obtain ⟨e₂⟩ := nonempty_homotopyEquiv_withTop (A := A) hcontr₀
  obtain ⟨e₃⟩ := nonempty_homotopyEquiv_pieces (A₀ := A₀) (A := A)
  obtain ⟨e₄⟩ := nonempty_homotopyEquiv_raiseCones_gluePoset (disjointPieces A₀ A) (pieces A₀ A)
  have e₅ := (relabelHomeomorph (raiseCones (disjointPieces A₀ A) (pieces A₀ A))
    wedgeVertex.{u}).trans (congrHomeomorph map_raiseCones_pieces)
  exact ⟨(e₁.trans e₂).trans ((e₄.trans e₃).symm.trans e₅.toHomotopyEquiv)⟩

end Wedge

/-! ### Deletion of vertices -/

section Link

variable {V : Type*} [DecidableEq V] {N : PreAbstractSimplicialComplex V} {F : Set V}

/-- The faces `s` such that `insert v s` is a face. -/
private def starOf (N : PreAbstractSimplicialComplex V) (v : V) :
    PreAbstractSimplicialComplex V where
  faces := {s | s.Nonempty ∧ insert v s ∈ N}
  isRelLowerSet_faces := fun _ hs => ⟨hs.1, fun _ hts ht =>
    ⟨ht, (N.isRelLowerSet_faces hs.2).2 (Finset.insert_subset_insert v hts)
      (Finset.insert_nonempty _ _)⟩⟩

/-- **Contractible deletions and wedges of suspensions** (A. Björner, J. W. Walker, *A homotopy
complementation formula for partially ordered sets*, European J. Combin. 4 (1983)). Let `F` be a set
of vertices of a simplicial complex `N` such that every face has at most one vertex in `F`, and
suppose that the faces without vertices in `F` form a contractible complex. Let `Lk v` be the link
of `v ∈ F` in `N`. Then `N` is homotopy equivalent to the wedge of the suspensions of the complexes
`Lk v`. The set `F` and the complex may be infinite; for finite `F` this is
`TopComb.nonempty_homotopyEquiv_onePointWedge_suspension`. -/
theorem nonempty_homotopyEquiv_wedge_suspension_link [DecidableEq F]
    (hcontr : ContractibleSpace (Poly (fullSub N Fᶜ)))
    (hF : ∀ s ∈ N, ∀ a ∈ s, ∀ b ∈ s, a ∈ F → b ∈ F → a = b) (hv : ∀ v ∈ F, {v} ∈ N)
    {Lk : F → PreAbstractSimplicialComplex V}
    (hLk : ∀ (v : F) s, s ∈ Lk v ↔ s.Nonempty ∧ v.1 ∉ s ∧ insert v.1 s ∈ N) :
    Nonempty (Poly N ≃ₕ Poly (onePointWedge.{u} (fun v => suspension (Lk v))
      fun _ => Sum.inr true)) := by
  have hLk' : ∀ v : F, fullSub N Fᶜ ⊓ starOf N v.1 = Lk v := fun v => SetLike.ext fun s => by
    rw [hLk]
    constructor
    · exact fun h => ⟨h.2.1, fun hvs => h.1.2 hvs v.2, h.2.2⟩
    · rintro ⟨hne, hvs, hs⟩
      refine ⟨⟨(N.isRelLowerSet_faces hs).2 (Finset.subset_insert _ _) hne, fun x hx hxF => ?_⟩,
        hne, hs⟩
      exact hvs (hF _ hs x (Finset.mem_insert_of_mem hx) v.1 (Finset.mem_insert_self _ _) hxF v.2
        ▸ hx)
  have key := nonempty_homotopyEquiv_wedge_suspension.{u} (N := N) (A₀ := fullSub N Fᶜ)
    (A := fun v : F => starOf N v.1) (fullSub_le _ _)
    (fun v s hs => (N.isRelLowerSet_faces hs.2).2 (Finset.subset_insert _ _) hs.1)
    (fun s hs => by
      by_cases h : ∃ v ∈ s, v ∈ F
      · obtain ⟨v, hvs, hvF⟩ := h
        exact Or.inr ⟨⟨v, hvF⟩, ⟨v, hvs⟩, by rwa [Finset.insert_eq_of_mem hvs]⟩
      · exact Or.inl ⟨hs, fun x hx hxF => h ⟨x, hx, hxF⟩⟩)
    (fun v w hvw s hsv hsw => by
      refine ⟨(N.isRelLowerSet_faces hsv.2).2 (Finset.subset_insert _ _) hsv.1,
        fun x hx hxF => hvw (Subtype.ext ?_)⟩
      exact (hF _ hsv.2 x (Finset.mem_insert_of_mem hx) v.1 (Finset.mem_insert_self _ _) hxF
        v.2).symm.trans (hF _ hsw.2 x (Finset.mem_insert_of_mem hx) w.1
          (Finset.mem_insert_self _ _) hxF w.2))
    hcontr fun v => contractibleSpace_poly_top_of_isCone (v := v.1)
      ⟨⟨Finset.singleton_nonempty _, by
        rw [Finset.insert_eq_of_mem (Finset.mem_singleton_self _)]
        exact hv v.1 v.2⟩, fun s hs => ⟨Finset.insert_nonempty _ _, by
          rw [Finset.insert_idem]
          exact hs.2⟩⟩
  have h : (fun v : F => suspension (fullSub N Fᶜ ⊓ starOf N v.1)) = fun v => suspension (Lk v) :=
    funext fun v => congrArg suspension (hLk' v)
  exact h ▸ key

end Link

/-! ### Antichains in posets -/

section Antichain

variable {X : Type*} [PartialOrder X] [DecidableEq X]

/-- The order complex of a subset. -/
local notation "Δ[" S "]" => fullSub (AbstractSimplicialComplex.toPreAbstractSimplicialComplex
  (orderComplex _)) S

/-- The map to two disjoint copies that sends the elements of `A` to the first copy and the others
to the second one. -/
private def toCopies (A : Set X) [DecidablePred (· ∈ A)] : X ↪ X ⊕ X where
  toFun x := if x ∈ A then Sum.inl x else Sum.inr x
  inj' x y h := by
    dsimp only at h
    split_ifs at h
    · exact Sum.inl_injective h
    · exact Sum.inr_injective h

private theorem map_toCopies {A B : Set X} [DecidablePred (· ∈ A)]
    (h : ∀ a ∈ A, ∀ b ∈ B, a < b) : (Δ[A ∪ B]).map (toCopies A) = (Δ[A]).join Δ[B] := by
  have hA : ∀ x ∈ A, toCopies A x = Sum.inl x := fun x hx => ite_eq_left hx
  have hB : ∀ x ∉ A, toCopies A x = Sum.inr x := fun x hx => ite_eq_right hx
  refine SetLike.ext fun s => ?_
  rw [mem_map_iff, PreAbstractSimplicialComplex.mem_join_iff]
  constructor
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨hne, hch, hAB⟩ := mem_fullSub_orderComplex.1 ht
    have hl : ∀ x ∈ (t.image (toCopies A)).toLeft, x ∈ t ∧ x ∈ A := fun x hx => by
      obtain ⟨y, hy, hyx⟩ := Finset.mem_image.1 (Finset.mem_toLeft.1 hx)
      by_cases hyA : y ∈ A
      · rw [hA y hyA] at hyx
        exact Sum.inl_injective hyx ▸ ⟨hy, hyA⟩
      · rw [hB y hyA] at hyx
        exact (Sum.inr_ne_inl hyx).elim
    have hr : ∀ x ∈ (t.image (toCopies A)).toRight, x ∈ t ∧ x ∈ B := fun x hx => by
      obtain ⟨y, hy, hyx⟩ := Finset.mem_image.1 (Finset.mem_toRight.1 hx)
      by_cases hyA : y ∈ A
      · rw [hA y hyA] at hyx
        exact (Sum.inl_ne_inr hyx).elim
      · rw [hB y hyA] at hyx
        exact Sum.inr_injective hyx ▸ ⟨hy, (hAB y hy).resolve_left hyA⟩
    refine ⟨hne.image _, (Finset.eq_empty_or_nonempty _).imp id fun h' => ?_,
      (Finset.eq_empty_or_nonempty _).imp id fun h' => ?_⟩
    · exact mem_fullSub_orderComplex.2 ⟨h', fun x hx y hy => hch x (hl x hx).1 y (hl y hy).1,
        fun x hx => (hl x hx).2⟩
    · exact mem_fullSub_orderComplex.2 ⟨h', fun x hx y hy => hch x (hr x hx).1 y (hr y hy).1,
        fun x hx => (hr x hx).2⟩
  · rintro ⟨hne, hl, hr⟩
    have hl' : ∀ x ∈ s.toLeft, x ∈ A := fun x hx => hl.elim
      (fun h => (Finset.notMem_empty x (h ▸ hx)).elim)
      fun h => (mem_fullSub_orderComplex.1 h).2.2 x hx
    have hr' : ∀ x ∈ s.toRight, x ∈ B := fun x hx => hr.elim
      (fun h => (Finset.notMem_empty x (h ▸ hx)).elim)
      fun h => (mem_fullSub_orderComplex.1 h).2.2 x hx
    have himg : (s.toLeft ∪ s.toRight).image (toCopies A) = s := by
      have hs : s = s.toLeft.image Sum.inl ∪ s.toRight.image Sum.inr := by ext (x | x) <;> simp
      rw [Finset.image_union]
      conv_rhs => rw [hs]
      congr 1
      · exact Finset.image_congr fun x hx => hA x (hl' x hx)
      · exact Finset.image_congr fun x hx =>
          hB x fun hxA => lt_irrefl x (h x hxA x (hr' x hx))
    refine ⟨s.toLeft ∪ s.toRight, mem_fullSub_orderComplex.2 ⟨?_, fun x hx y hy => ?_,
      fun x hx => (Finset.mem_union.1 hx).imp (hl' x) (hr' x)⟩, himg⟩
    · rw [← himg] at hne
      exact Finset.image_nonempty.1 hne
    · have hchl : ∀ x ∈ s.toLeft, ∀ y ∈ s.toLeft, x ≤ y ∨ y ≤ x := hl.elim
        (fun h x hx => (Finset.notMem_empty x (h ▸ hx)).elim)
        fun h => (mem_fullSub_orderComplex.1 h).2.1
      have hchr : ∀ x ∈ s.toRight, ∀ y ∈ s.toRight, x ≤ y ∨ y ≤ x := hr.elim
        (fun h x hx => (Finset.notMem_empty x (h ▸ hx)).elim)
        fun h => (mem_fullSub_orderComplex.1 h).2.1
      rcases Finset.mem_union.1 hx with hx | hx <;> rcases Finset.mem_union.1 hy with hy | hy
      · exact hchl x hx y hy
      · exact Or.inl (h x (hl' x hx) y (hr' y hy)).le
      · exact Or.inr (h y (hl' y hy) x (hr' x hx)).le
      · exact hchr x hx y hy

/-- **The general homotopy complementation formula** (A. Björner, J. W. Walker, *A homotopy
complementation formula for partially ordered sets*, European J. Combin. 4 (1983)). Let `S` be a
subset of a poset and `F ⊆ S` an antichain such that the order complex of `S \ F` is contractible.
Then the order complex of `S` is homotopy equivalent to the wedge, over the elements `y` of `F`, of
the suspensions of the joins `Δ(S_{< y}) * Δ(S_{> y})`. The antichain and the poset may be infinite;
for finite `F` this is `TopComb.nonempty_homotopyEquiv_onePointWedge_of_isAntichain`. -/
theorem nonempty_homotopyEquiv_wedge_of_isAntichain {S F : Set X} (hFS : F ⊆ S)
    (hF : IsAntichain (· ≤ ·) F) (hcontr : ContractibleSpace (Poly Δ[S \ F])) :
    Nonempty (Poly Δ[S] ≃ₕ Poly (onePointWedge.{u}
      (fun y : F => suspension ((Δ[S ∩ Iio y.1]).join Δ[S ∩ Ioi y.1])) fun _ => Sum.inr true)) := by
  classical
  have hc : ContractibleSpace (Poly (fullSub Δ[S] Fᶜ)) := by
    have h : fullSub Δ[S] Fᶜ = Δ[S \ F] := SetLike.ext fun s => by
      rw [mem_fullSub, mem_fullSub, mem_fullSub, and_assoc, ← subset_inter_iff]
      rfl
    rwa [h]
  obtain ⟨e⟩ := nonempty_homotopyEquiv_wedge_suspension_link.{u} (N := Δ[S]) (F := F) hc
    (Lk := fun y => Δ[S ∩ Iio y.1 ∪ S ∩ Ioi y.1])
    (fun s hs a ha b hb haF hbF => by
      by_contra hne
      exact ((mem_fullSub_orderComplex.1 hs).2.1 a ha b hb).elim (hF haF hbF hne)
        (hF hbF haF (Ne.symm hne)))
    (fun y hy => singleton_mem_fullSub_orderComplex.2 (hFS hy))
    fun y s => by
      rw [mem_fullSub_orderComplex, mem_fullSub_orderComplex]
      constructor
      · rintro ⟨hne, hch, hS⟩
        have hy : ∀ a ∈ s, a ∈ S ∧ (a < y.1 ∨ y.1 < a) := fun a ha =>
          (hS a ha).elim (fun h => ⟨h.1, Or.inl h.2⟩) fun h => ⟨h.1, Or.inr h.2⟩
        refine ⟨hne, fun h => (hy _ h).2.elim (lt_irrefl _) (lt_irrefl _),
          Finset.insert_nonempty _ _, ?_, ?_⟩
        · refine (Finset.forall_mem_insert _ _ _).2 ⟨(Finset.forall_mem_insert _ _ _).2
            ⟨Or.inl le_rfl, fun b hb => (hy b hb).2.symm.imp le_of_lt le_of_lt⟩, fun a ha =>
              (Finset.forall_mem_insert _ _ _).2 ⟨(hy a ha).2.imp le_of_lt le_of_lt, hch a ha⟩⟩
        · exact (Finset.forall_mem_insert _ _ _).2 ⟨hFS y.2, fun a ha => (hy a ha).1⟩
      · rintro ⟨hne, hys, -, hch, hS⟩
        refine ⟨hne, fun a ha b hb => hch a (Finset.mem_insert_of_mem ha) b
          (Finset.mem_insert_of_mem hb), fun a ha => ?_⟩
        have haS := hS a (Finset.mem_insert_of_mem ha)
        have hay : a ≠ y.1 := fun h => hys (h ▸ ha)
        exact (hch a (Finset.mem_insert_of_mem ha) y.1 (Finset.mem_insert_self _ _)).imp
          (fun h => ⟨haS, lt_of_le_of_ne h hay⟩) fun h => ⟨haS, lt_of_le_of_ne h hay.symm⟩
  obtain ⟨e'⟩ := nonempty_homeomorph_onePointWedge_map.{u}
    (fun y : F => suspension Δ[S ∩ Iio y.1 ∪ S ∩ Ioi y.1]) (fun _ => Sum.inr true)
    (fun _ => (Sum.inr true : (X ⊕ X) ⊕ Bool))
    (fun y => (toCopies (S ∩ Iio y.1)).sumMap (Function.Embedding.refl Bool)) fun _ => rfl
  have h : (fun y : F => (suspension Δ[S ∩ Iio y.1 ∪ S ∩ Ioi y.1]).map
      ((toCopies (S ∩ Iio y.1)).sumMap (Function.Embedding.refl Bool))) =
      fun y : F => suspension ((Δ[S ∩ Iio y.1]).join Δ[S ∩ Ioi y.1]) := by
    funext y
    rw [map_suspension, map_toCopies fun a (ha : a ∈ S ∩ Iio y.1) b (hb : b ∈ S ∩ Ioi y.1) =>
      lt_trans ha.2 hb.2]
  rw [h] at e'
  exact ⟨e.trans e'.toHomotopyEquiv⟩

end Antichain

end TopComb.Carriers
