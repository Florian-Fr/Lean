module

public import TopComb.CW.CollapseWedge
public import TopComb.Shelling.Matching

@[expose] public section

/-!
# The homotopy type of a shellable complex

Let `C` be a regular CW complex whose poset of cells is isomorphic to a poset `P` of simplices with
labelled vertices, such that simplices with `d + 1` vertices belong to cells of dimension `d`. For
instance, `C` may be the realization of an abstract or of a generalized simplicial complex. Let `F`
be a shelling of `P`, not necessarily pure, that is indexed by a finite set, and let `Σ` be the set
of the spanning simplices.

* `FaceLabeling.IsShelling.nonspanningSubcomplex`: the subcomplex `C̃` of `C` that remains if the
  interiors of the spanning simplices are removed.
* `FaceLabeling.IsShelling.collapsesTo_vertex`: `C̃` collapses to a vertex. Therefore it is
  contractible (`FaceLabeling.IsShelling.contractibleSpace_nonspanningSubcomplex`).
* `FaceLabeling.IsShelling.nonempty_homotopyEquiv_sphereWedge`: `C` is homotopy equivalent to the
  wedge of the spheres `S^{dim σ}`, for `σ ∈ Σ`.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: Theorem 12.3, pp. 212–213.
-/

universe u v w

open Set Metric Topology Topology.RelCWComplex
open scoped ContinuousMap

namespace TopComb.FaceLabeling.IsShelling

open PosetMatching CellPoset

variable {P : Type u} {V : Type v} [PartialOrder P] {L : FaceLabeling P V} {I : Type w}
  [LinearOrder I] {F : I → P} (hF : L.IsShelling F) {X : Type u} [TopologicalSpace X] [T2Space X]
  {C : Set X} [CWComplex C]

/-- The subcomplex that remains if the interiors of the spanning simplices are removed. -/
def nonspanningSubcomplex (e : P ≃o CellPoset C) : Subcomplex C :=
  subcomplex {x | e.symm x ∉ L.spanning F} fun _ _ h hx =>
    hF.isLowerSet_compl_spanning (e.symm.monotone h) hx

theorem mem_cells_nonspanningSubcomplex {e : P ≃o CellPoset C} {x : CellPoset C} :
    x ∈ cells (hF.nonspanningSubcomplex e) ↔ e.symm x ∉ L.spanning F := Iff.rfl

/-- The points of the subcomplex are the points outside the open cells of the spanning simplices. -/
theorem coe_nonspanningSubcomplex (e : P ≃o CellPoset C) :
    (hF.nonspanningSubcomplex e : Set X) = C \ ⋃ σ ∈ L.spanning F, (e σ).openCell := by
  ext p
  rw [mem_subcomplex_iff, mem_sdiff, mem_iff (C := C) (D := ∅)]
  simp only [mem_iUnion, not_exists]
  constructor
  · rintro (h | ⟨x, hx, hp⟩)
    · exact h.elim
    · refine ⟨Or.inr ⟨x, hp⟩, fun σ hσ hp' => hx ?_⟩
      have : x = e σ := by
        by_contra h
        exact disjoint_left.mp (disjoint_openCell h) hp hp'
      rwa [this, e.symm_apply_apply]
  · rintro ⟨h | ⟨x, hp⟩, h'⟩
    · exact h.elim
    · exact Or.inr ⟨x, fun hx => h' _ hx (by rwa [e.apply_symm_apply]), hp⟩

variable [_root_.Finite I]

/-- **The complex without the interiors of the spanning simplices collapses to a vertex**, namely to
any given vertex `c` of the first simplex of the shelling. -/
theorem collapsesTo_vertex [CW.IsRegularCW C] (e : P ≃o CellPoset C) {j₀ : I} (h₀ : ∀ i, j₀ ≤ i)
    {c : P} (hc : c ≤ F j₀) (hc' : (L.vert c).card = 1) :
    ∃ E : Subcomplex C, cells E = {e c} ∧ CollapsesTo (hF.nonspanningSubcomplex e) E := by
  have hmin : ∀ σ ≤ c, σ = c := fun σ hσ => eq_of_le_of_vert_subset hσ
    (Finset.eq_of_subset_of_card_le (L.vert_mono hσ)
      (hc'.trans_le (Finset.card_pos.mpr (L.vert_nonempty σ)))).superset
  have hlow : IsLowerSet ({e c} : Set (CellPoset C)) := by
    rintro _ y h rfl
    have := hmin (e.symm y) (e.symm_apply_le.mpr h)
    rw [mem_singleton_iff, ← this, e.apply_symm_apply]
  have : _root_.Finite P := hF.finite
  have : _root_.Finite (CellPoset C) := .of_equiv _ e.toEquiv
  obtain ⟨M, hM, hcrit⟩ := hF.exists_isAcyclic h₀ hc hc'
  have hcrit' : ∀ x, x ∈ (M.comap e.symm.toOrderEmbedding).critical ↔
      e.symm x = c ∨ e.symm x ∈ L.spanning F := fun x => by
    rw [mem_critical_comap_orderIso, hcrit, mem_insert_iff]
  have hnot : ∀ {a}, a ∈ (M.comap e.symm.toOrderEmbedding).lower →
      ¬ (e.symm a = c ∨ e.symm a ∈ L.spanning F) ∧
      ¬ (e.symm ((M.comap e.symm.toOrderEmbedding).up a) = c ∨
        e.symm ((M.comap e.symm.toOrderEmbedding).up a) ∈ L.spanning F) := fun {a} ha =>
    ⟨fun h => ((hcrit' _).mpr h).1 ha, fun h => ((hcrit' _).mpr h).2 (up_mem_upper ha)⟩
  have hcs := hF.notMem_spanning_of_le h₀ hc
  refine ⟨subcomplex _ hlow, cells_subcomplex _ hlow,
    (hM.comap e.symm.toOrderEmbedding).collapsesTo_of_isInvariant ?_ ?_ ?_ ?_ (toFinite _)
      fun a ha _ => isRegularPair_of_isRegularCW (covBy_up _ ha)⟩
  · refine cells_subset_cells.mp ?_
    rw [cells_subcomplex, singleton_subset_iff, mem_cells_nonspanningSubcomplex,
      e.symm_apply_apply]
    exact hcs
  · intro a ha
    exact iff_of_true (fun h => (hnot ha).2 (Or.inr h)) fun h => (hnot ha).1 (Or.inr h)
  · intro a ha
    rw [cells_subcomplex]
    exact iff_of_false (fun h => (hnot ha).2 (Or.inl (e.symm_apply_eq.mpr h)))
      fun h => (hnot ha).1 (Or.inl (e.symm_apply_eq.mpr h))
  · rintro x ⟨hx, hx'⟩
    rw [cells_subcomplex]
    exact e.symm_apply_eq.mp (((hcrit' x).mp hx').resolve_right hx)

/-- **The complex without the interiors of the spanning simplices is contractible.** -/
theorem contractibleSpace_nonspanningSubcomplex [CW.IsRegularCW C] [Nonempty I]
    (e : P ≃o CellPoset C) (he : ∀ σ, (e σ).dim + 1 = (L.vert σ).card) :
    ContractibleSpace (hF.nonspanningSubcomplex e) := by
  obtain ⟨j₀, h₀⟩ := Finite.exists_min (id : I → I)
  obtain ⟨v, hv⟩ := L.vert_nonempty (F j₀)
  have hv' := Finset.singleton_subset_iff.mpr hv
  have hne := Finset.singleton_nonempty v
  obtain ⟨E, hE, h⟩ := hF.collapsesTo_vertex e h₀ (faceOn_le hne hv')
    (by rw [vert_faceOn, Finset.card_singleton])
  obtain ⟨φ⟩ := h.deformsOnto.nonempty_homotopyEquiv
  have hEs : (E : Set X) = (e (L.faceOn (F j₀) {v} hne hv')).openCell := by
    ext p
    rw [mem_subcomplex_iff, hE]
    simp
  have hdim : (e (L.faceOn (F j₀) {v} hne hv')).dim = 0 := by
    have := he (L.faceOn (F j₀) {v} hne hv')
    rw [vert_faceOn, Finset.card_singleton] at this
    omega
  generalize e (L.faceOn (F j₀) {v} hne hv') = x at hEs hdim
  obtain ⟨n, x⟩ := x
  obtain rfl : n = 0 := hdim
  have hEs' : (E : Set X) = {RelCWComplex.map 0 x ![]} := hEs.trans openCell_zero_eq_singleton
  have : Subsingleton (E : Set X) := subsingleton_coe _ |>.mpr (hEs' ▸ subsingleton_singleton)
  have : Nonempty (E : Set X) := nonempty_coe_sort.mpr (hEs' ▸ singleton_nonempty _)
  have : Unique (E : Set X) := (nonempty_unique _).some
  exact φ.contractibleSpace

include hF in
/-- **The homotopy type of a shellable complex.** A nonempty complex with a shelling, not
necessarily pure, is homotopy equivalent to a wedge of spheres, with one sphere of dimension `dim σ`
for each spanning simplex `σ`. -/
theorem nonempty_homotopyEquiv_sphereWedge [CW.IsRegularCW C] [Nonempty I]
    (e : P ≃o CellPoset C) (he : ∀ σ, (e σ).dim + 1 = (L.vert σ).card) :
    Nonempty (C ≃ₕ TopCat.sphereWedge.{u} fun σ : L.spanning F => (L.vert σ.1).card - 1) := by
  have := hF.contractibleSpace_nonspanningSubcomplex e he
  have hd : (fun σ : L.spanning F => (L.vert σ.1).card - 1) = fun σ => (e σ.1).dim :=
    funext fun σ => by rw [← he, Nat.add_sub_cancel]
  rw [hd]
  refine nonempty_homotopyEquiv_sphereWedge_of_contractible (fun σ : L.spanning F => (e σ.1).dim)
    (fun σ => (e σ.1).cell) (hF.nonspanningSubcomplex e) ?_ ?_ ?_
  · intro σ τ h
    exact Subtype.ext (e.injective (sigmaEquiv.injective h))
  · intro n j
    change ¬ (⟨n, j⟩ : CellPoset C) ∈ cells (hF.nonspanningSubcomplex e) ↔ _
    rw [mem_cells_nonspanningSubcomplex, not_not]
    constructor
    · intro h
      exact ⟨⟨_, h⟩, congrArg sigmaEquiv (e.apply_symm_apply ⟨n, j⟩)⟩
    · rintro ⟨σ, h⟩
      have : e σ.1 = ⟨n, j⟩ := sigmaEquiv.injective h
      rw [← this, e.symm_apply_apply]
      exact σ.2
  · intro σ p hp
    have hC : p ∈ C := closedCell_subset_complex _ _ (cellFrontier_subset_closedCell _ _ hp)
    obtain h | ⟨y, hy⟩ := (mem_iff (C := C) (D := ∅)).mp hC
    · exact h.elim
    · have hlt : y < e σ.1 := lt_of_frontier ⟨p, hy, hp⟩
      refine mem_subcomplex_iff.mpr (Or.inr ⟨y, fun h => ?_, hy⟩)
      obtain ⟨j, -, hj⟩ := h
      have : e.symm y < σ.1 := e.symm_apply_lt.mpr hlt
      exact this.not_isMax (hF.isMax_iff.mpr ⟨j, hj⟩)

end TopComb.FaceLabeling.IsShelling
