module

public import TopComb.Carriers.Fibers
public import TopComb.Carriers.Lattices

/-!
# Complementing chains

Let `L` be a bounded lattice such that the poset of all elements different from `⊥` and `⊤` is not
contractible. By the homotopy complementation theorem every element of `L` has a complement. More
is true: every chain `x₀ ≤ x₁ ≤ ⋯` of finitely many elements has a complementing chain
`y₀ ≥ y₁ ≥ ⋯`, that is, `y i` is a complement of `x i` for every `i`. The lattice may be infinite.

* `TopComb.LatticeComplements.exists_antitone_isCompl`: the statement for chains.
* `TopComb.LatticeComplements.exists_antitone_isCompl_mem`: the elements `y i` can be chosen in any
  set `J` that is closed under joins and contains an element of `{w | ⊥ < w ≤ z}` for every `z ≠ ⊥`.
* `TopComb.LatticeComplements.exists_antitone_isCompl_atoms`: if every element different from `⊥`
  lies above an atom, then the elements `y i` can be chosen as joins of finitely many atoms.

## Outline of the proof

For `a, y ∈ L` let `D a y` be the set of all `w ∈ J` with `w ≤ y` and `w ⊔ a ≠ ⊤`. By induction on
the number of elements one proves: if `a ≤ x₁ ≤ ⋯ ≤ x_k`, `y ⊔ a = ⊤`, and there is no complementing
chain `y ≥ y₁ ≥ ⋯ ≥ y_k` in `J`, then `D a y` is contractible. The elements of `D a y` that are no
complements of `x₁` form a contractible set, and for a complement `w` of `x₁` the elements below `w`
in this set form the set `D x₁ w`, to which the induction hypothesis applies. By the fiber lemma
`D a y` is contractible. For `a = ⊥` and `y = ⊤` this is the theorem.

## References

* A. Björner, *Topological methods*, Handbook of Combinatorics, Elsevier, 1995, the remark after
  Theorem 10.15, where the statement is attributed to L. Lovász and A. Schrijver.
-/

public section

open Set AbstractSimplicialComplex PreAbstractSimplicialComplex TopComb.Nerve TopComb.Carriers
open TauCeti.AbstractSimplicialComplex

namespace TopComb.LatticeComplements

/-- The order complex of a subset. -/
local notation "Δ[" S "]" => fullSub (AbstractSimplicialComplex.toPreAbstractSimplicialComplex
  (orderComplex _)) S

/-! ### Subsets of a poset and contractibility -/

section Fibers

variable {P : Type*} [PartialOrder P] {S T : Set P}

/-- A nonempty directed subset of a poset is contractible. -/
theorem contractibleSpace_of_directedOn (hne : S.Nonempty) (hS : DirectedOn (· ≤ ·) S) :
    ContractibleSpace (Poly Δ[S]) := by
  rw [contractibleSpace_poly_fullSub_iff]
  have := hne.to_subtype
  have : IsDirectedOrder S := ⟨fun a b => by
    obtain ⟨c, hc, hac, hbc⟩ := hS a.1 a.2 b.1 b.2
    exact ⟨⟨c, hc⟩, hac, hbc⟩⟩
  exact contractibleSpace_orderComplex_of_isDirected

/-- Let `S ⊆ T` be subsets of a poset such that for every `y ∈ T` the elements of `S` below `y` form
a contractible poset. Then `S` is contractible if and only if `T` is contractible. -/
theorem contractibleSpace_iff_of_Iic (hST : S ⊆ T)
    (h : ∀ y ∈ T, ContractibleSpace (Poly Δ[S ∩ Iic y])) :
    ContractibleSpace (Poly Δ[S]) ↔ ContractibleSpace (Poly Δ[T]) := by
  classical
  obtain ⟨e, -⟩ := exists_homotopyEquiv_orderComplexMap_of_contractible_Iic
    (⟨inclusion hST, fun _ _ hxy => hxy⟩ : S →o T) fun y => by
      let e : {x : S // (⟨inclusion hST, fun _ _ hxy => hxy⟩ : S →o T) x ≤ y} ≃o
          (S ∩ Iic y.1 : Set P) :=
        { toFun := fun x => ⟨x.1.1, x.1.2, x.2⟩
          invFun := fun x => ⟨⟨x.1, x.2.1⟩, x.2.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_rel_iff' := Iff.rfl }
      have := contractibleSpace_poly_fullSub_iff.1 (h y.1 y.2)
      exact (orderComplexHomeomorphOfOrderIso e).contractibleSpace
  rw [contractibleSpace_poly_fullSub_iff, contractibleSpace_poly_fullSub_iff]
  exact ⟨fun _ => e.symm.contractibleSpace, fun _ => e.contractibleSpace⟩

/-- Let `S ⊆ T` be subsets of a poset such that for every `y ∈ T` the elements of `S` above `y` form
a contractible poset. Then `S` is contractible if and only if `T` is contractible. -/
theorem contractibleSpace_iff_of_Ici (hST : S ⊆ T)
    (h : ∀ y ∈ T, ContractibleSpace (Poly Δ[S ∩ Ici y])) :
    ContractibleSpace (Poly Δ[S]) ↔ ContractibleSpace (Poly Δ[T]) := by
  classical
  obtain ⟨e, -⟩ := exists_homotopyEquiv_orderComplexMap_of_contractible_Ici
    (⟨inclusion hST, fun _ _ hxy => hxy⟩ : S →o T) fun y => by
      let e : {x : S // y ≤ (⟨inclusion hST, fun _ _ hxy => hxy⟩ : S →o T) x} ≃o
          (S ∩ Ici y.1 : Set P) :=
        { toFun := fun x => ⟨x.1.1, x.1.2, x.2⟩
          invFun := fun x => ⟨⟨x.1, x.2.1⟩, x.2.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_rel_iff' := Iff.rfl }
      have := contractibleSpace_poly_fullSub_iff.1 (h y.1 y.2)
      exact (orderComplexHomeomorphOfOrderIso e).contractibleSpace
  rw [contractibleSpace_poly_fullSub_iff, contractibleSpace_poly_fullSub_iff]
  exact ⟨fun _ => e.symm.contractibleSpace, fun _ => e.contractibleSpace⟩

/-- Let `S ⊆ T` be subsets of a poset such that `S` is nonempty and directed, and for every `y ∈ T`
the elements of `S` below `y` form a nonempty directed set. Then `T` is contractible. -/
theorem contractibleSpace_of_directedOn_Iic (hST : S ⊆ T) (hne : S.Nonempty)
    (hS : DirectedOn (· ≤ ·) S) (h : ∀ y ∈ T, (S ∩ Iic y).Nonempty)
    (h' : ∀ y ∈ T, DirectedOn (· ≤ ·) (S ∩ Iic y)) : ContractibleSpace (Poly Δ[T]) :=
  (contractibleSpace_iff_of_Iic hST fun y hy => contractibleSpace_of_directedOn (h y hy)
    (h' y hy)).1 (contractibleSpace_of_directedOn hne hS)

end Fibers

/-! ### The induction -/

section Lattice

variable {L : Type*} [Lattice L] [BoundedOrder L] {J : Set L}

/-- The elements `w` of `J` below `y` with `w ⊔ a ≠ ⊤`. -/
private def lowerPart (J : Set L) (a y : L) : Set L := {w | w ∈ J ∧ w ≤ y ∧ w ⊔ a ≠ ⊤}

/-- There is a complementing chain below `y` for the list, with elements in `J`. -/
private def HasComplements (J : Set L) : L → List L → Prop
  | _, [] => True
  | y, x :: l => ∃ w ∈ J, w ≤ y ∧ IsCompl x w ∧ HasComplements J w l

omit [BoundedOrder L] in
private theorem directedOn_of_sup {S : Set L} (h : ∀ x ∈ S, ∀ y ∈ S, x ⊔ y ∈ S) :
    DirectedOn (· ≤ ·) S :=
  fun x hx y hy => ⟨x ⊔ y, h x hx y hy, le_sup_left, le_sup_right⟩

/-- If `x` meets `y`, then the elements of `lowerPart J a y` that are no complements of `x` form a
contractible poset. -/
private theorem contractibleSpace_noncomplements (hsup : ∀ x ∈ J, ∀ y ∈ J, x ⊔ y ∈ J)
    (hbot : ⊥ ∉ J) (hJ : ∀ z ≠ ⊥, ∃ j ∈ J, j ≤ z) {a x y : L} (hax : a ≤ x) (hx : x ≠ ⊤)
    (hc : y ⊓ x ≠ ⊥) :
    ContractibleSpace (Poly Δ[{w ∈ lowerPart J a y | w ⊓ x ≠ ⊥ ∨ w ⊔ x ≠ ⊤}]) := by
  have hne : ∀ {w}, w ∈ J → w ≠ ⊥ := fun hw h => hbot (h ▸ hw)
  -- `G`: the elements of `J` below `y ⊓ x`
  let G : Set L := {w | w ∈ J ∧ w ≤ y ⊓ x}
  have hG : ∀ u ∈ G, ∀ v ∈ G, u ⊔ v ∈ G := fun u hu v hv =>
    ⟨hsup u hu.1 v hv.1, sup_le hu.2 hv.2⟩
  have hGne : ∀ v, v ≤ y → v ⊓ x ≠ ⊥ → ∃ g ∈ G, g ≤ v := fun v hv hvx => by
    obtain ⟨j, hj, hjv⟩ := hJ _ hvx
    exact ⟨j, ⟨hj, hjv.trans (inf_le_inf_right x hv)⟩, hjv.trans inf_le_left⟩
  have hGx : ∀ g ∈ G, g ⊓ x ≠ ⊥ := fun g hg => by
    rw [inf_eq_left.2 (hg.2.trans inf_le_right)]
    exact hne hg.1
  let Q : Set L := {w ∈ lowerPart J a y | w ⊓ x ≠ ⊥}
  have hQ : ContractibleSpace (Poly Δ[Q]) := by
    refine contractibleSpace_of_directedOn_Iic (S := G) (fun g hg => ⟨⟨hg.1,
      hg.2.trans inf_le_left, fun h => hx (top_unique (h.ge.trans (sup_le
        (hg.2.trans inf_le_right) hax)))⟩, hGx g hg⟩) ?_ (directedOn_of_sup hG) ?_ ?_
    · obtain ⟨g, hg, -⟩ := hGne y le_rfl hc
      exact ⟨g, hg⟩
    · intro v hv
      obtain ⟨g, hg, hgv⟩ := hGne v hv.1.2.1 hv.2
      exact ⟨g, hg, hgv⟩
    · exact fun v _ => directedOn_of_sup fun s hs t ht => ⟨hG s hs.1 t ht.1, sup_le hs.2 ht.2⟩
  have hQT : Q ⊆ {w ∈ lowerPart J a y | w ⊓ x ≠ ⊥ ∨ w ⊔ x ≠ ⊤} := fun w hw =>
    ⟨hw.1, Or.inl hw.2⟩
  refine (contractibleSpace_iff_of_Ici hQT fun v hv => ?_).1 hQ
  by_cases hvx : v ⊓ x = ⊥
  · -- the elements `v ⊔ g`
    have hvt : v ⊔ x ≠ ⊤ := hv.2.resolve_left fun h => h hvx
    refine contractibleSpace_of_directedOn_Iic (S := (v ⊔ ·) '' G) ?_ ?_ ?_ ?_ ?_
    · rintro _ ⟨g, hg, rfl⟩
      refine ⟨⟨⟨hsup v hv.1.1 g hg.1, sup_le hv.1.2.1 (hg.2.trans inf_le_left), fun h =>
        hvt (top_unique (h.ge.trans ?_))⟩, fun h => ?_⟩, (le_sup_left : v ≤ v ⊔ g)⟩
      · exact sup_le (sup_le_sup_left (hg.2.trans inf_le_right) v) (hax.trans le_sup_right)
      · exact hGx g hg (bot_unique ((inf_le_inf_right x le_sup_right).trans h.le))
    · obtain ⟨g, hg, -⟩ := hGne y le_rfl hc
      exact ⟨_, g, hg, rfl⟩
    · refine directedOn_of_sup ?_
      rintro _ ⟨g, hg, rfl⟩ _ ⟨g', hg', rfl⟩
      exact ⟨g ⊔ g', hG g hg g' hg', sup_sup_distrib_left v g g'⟩
    · intro u hu
      obtain ⟨g, hg, hgu⟩ := hGne u hu.1.1.2.1 hu.1.2
      exact ⟨v ⊔ g, ⟨g, hg, rfl⟩, sup_le hu.2 hgu⟩
    · intro u _
      refine directedOn_of_sup ?_
      rintro _ ⟨⟨g, hg, rfl⟩, h⟩ _ ⟨⟨g', hg', rfl⟩, h'⟩
      exact ⟨⟨g ⊔ g', hG g hg g' hg', sup_sup_distrib_left v g g'⟩, sup_le h h'⟩
  · exact contractibleSpace_poly_fullSub_of_comparable (c := v) ⟨⟨hv.1, hvx⟩, le_rfl⟩
      fun t ht => Or.inr ht.2

private theorem contractibleSpace_lowerPart (hsup : ∀ x ∈ J, ∀ y ∈ J, x ⊔ y ∈ J)
    (hbot : ⊥ ∉ J) (hJ : ∀ z ≠ ⊥, ∃ j ∈ J, j ≤ z) (l : List L) :
    ∀ a y : L, (y ∈ J ∨ y = ⊤) → y ⊔ a = ⊤ → List.IsChain (· ≤ ·) (a :: l) →
      (∀ x ∈ l, x ≠ ⊥ ∧ x ≠ ⊤) → ¬ HasComplements J y l →
      ContractibleSpace (Poly Δ[lowerPart J a y]) := by
  induction l with
  | nil => exact fun _ _ _ _ _ _ h => (h trivial).elim
  | cons x l ih =>
    intro a y hy hya hchain hl hno
    obtain ⟨hax, hchain⟩ := List.isChain_cons_cons.1 hchain
    have hx := hl x List.mem_cons_self
    have hl' : ∀ z ∈ l, z ≠ ⊥ ∧ z ≠ ⊤ := fun z hz => hl z (List.mem_cons_of_mem _ hz)
    -- for a complement `w` of `x` below `y`
    have key : ∀ w ∈ J, w ≤ y → IsCompl x w → ContractibleSpace (Poly Δ[lowerPart J x w]) :=
      fun w hw hwy hc => ih x w (Or.inl hw) hc.symm.sup_eq_top hchain hl' fun h =>
        hno ⟨w, hw, hwy, hc, h⟩
    refine (contractibleSpace_iff_of_Iic
      (S := {w ∈ lowerPart J a y | w ⊓ x ≠ ⊥ ∨ w ⊔ x ≠ ⊤}) (fun w hw => hw.1) fun v hv => ?_).1 ?_
    · by_cases hvQ : v ⊓ x ≠ ⊥ ∨ v ⊔ x ≠ ⊤
      · exact contractibleSpace_poly_fullSub_of_comparable (c := v) ⟨⟨hv, hvQ⟩, le_rfl⟩
          fun t ht => Or.inl ht.2
      · push Not at hvQ
        have h := key v hv.1 hv.2.1 (IsCompl.of_eq (by rw [inf_comm, hvQ.1])
          (by rw [sup_comm, hvQ.2]))
        have hset : {w ∈ lowerPart J a y | w ⊓ x ≠ ⊥ ∨ w ⊔ x ≠ ⊤} ∩ Iic v = lowerPart J x v := by
          ext w
          constructor
          · rintro ⟨⟨hw, hwQ⟩, hwv⟩
            refine ⟨hw.1, hwv, hwQ.resolve_left fun h => h ?_⟩
            exact bot_unique ((inf_le_inf_right x hwv).trans hvQ.1.le)
          · rintro ⟨hw, hwv, hwx⟩
            exact ⟨⟨⟨hw, hwv.trans hv.2.1, fun h => hwx (top_unique (h.ge.trans
              (sup_le_sup_left hax w)))⟩, Or.inr hwx⟩, hwv⟩
        rwa [hset]
    · by_cases hc : y ⊓ x = ⊥
      · have hyJ : y ∈ J := hy.resolve_right fun h => hx.1 (by rwa [h, top_inf_eq] at hc)
        have hyx : y ⊔ x = ⊤ := top_unique (hya.ge.trans (sup_le_sup_left hax y))
        have h := key y hyJ le_rfl (IsCompl.of_eq (by rw [inf_comm, hc]) (by rw [sup_comm, hyx]))
        have hset : {w ∈ lowerPart J a y | w ⊓ x ≠ ⊥ ∨ w ⊔ x ≠ ⊤} = lowerPart J x y := by
          ext w
          constructor
          · rintro ⟨hw, hwQ⟩
            refine ⟨hw.1, hw.2.1, hwQ.resolve_left fun h => h ?_⟩
            exact bot_unique ((inf_le_inf_right x hw.2.1).trans hc.le)
          · rintro ⟨hw, hwy, hwx⟩
            exact ⟨⟨hw, hwy, fun h => hwx (top_unique (h.ge.trans (sup_le_sup_left hax w)))⟩,
              Or.inr hwx⟩
        rwa [hset]
      · exact contractibleSpace_noncomplements hsup hbot hJ hax hx.2 hc

private theorem HasComplements.exists_antitone : ∀ {n : ℕ} (x : Fin n → L) (y : L),
    HasComplements J y (List.ofFn x) → ∃ w : Fin n → L, Antitone w ∧ (∀ i, w i ≤ y) ∧
      ∀ i, IsCompl (x i) (w i) ∧ w i ∈ J
  | 0, _, _, _ => ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | n + 1, x, y, h => by
    rw [List.ofFn_succ] at h
    obtain ⟨w, hw, hwy, hc, h⟩ := h
    obtain ⟨v, hv, hvw, h⟩ := HasComplements.exists_antitone _ w h
    refine ⟨Fin.cons w v, ?_, Fin.cases hwy fun i => (hvw i).trans hwy, Fin.cases ⟨hc, hw⟩ h⟩
    intro i j hij
    induction j using Fin.cases with
    | zero => rw [Fin.le_zero_iff.1 hij]
    | succ j =>
      induction i using Fin.cases with
      | zero => exact hvw j
      | succ i => exact hv (Fin.succ_le_succ_iff.1 hij)

/-- **Complementing chains in a set of elements.** Let `L` be a bounded lattice, possibly infinite,
such that the order complex of the poset of all elements different from `⊥` and `⊤` is not
contractible. Let `J` be a set of elements that is closed under joins of two elements, and suppose
that for every `z ≠ ⊥` there is an element `w ∈ J` with `⊥ < w ≤ z`. Then for every chain
`x 0 ≤ x 1 ≤ ⋯` of finitely many elements different from `⊥` and `⊤` there are elements
`y 0 ≥ y 1 ≥ ⋯` of `J` such that `y i` is a complement of `x i` for every `i`. -/
theorem exists_antitone_isCompl_mem
    (h : ¬ ContractibleSpace (Poly Δ[{y : L | y ≠ ⊥ ∧ y ≠ ⊤}]))
    (hsup : ∀ x ∈ J, ∀ y ∈ J, x ⊔ y ∈ J) (hJ : ∀ z ≠ ⊥, ∃ w ∈ J, w ≠ ⊥ ∧ w ≤ z)
    {n : ℕ} {x : Fin n → L} (hx : Monotone x) (hx' : ∀ i, x i ≠ ⊥ ∧ x i ≠ ⊤) :
    ∃ y : Fin n → L, Antitone y ∧ ∀ i, IsCompl (x i) (y i) ∧ y i ∈ J := by
  let J' : Set L := {w | w ∈ J ∧ w ≠ ⊥}
  have hsup' : ∀ x ∈ J', ∀ y ∈ J', x ⊔ y ∈ J' := fun x hx y hy =>
    ⟨hsup x hx.1 y hy.1, fun h => hx.2 (bot_unique (h ▸ le_sup_left))⟩
  have hJ' : ∀ z ≠ ⊥, ∃ w ∈ J', w ≤ z := fun z hz => by
    obtain ⟨w, hw, hw0, hwz⟩ := hJ z hz
    exact ⟨w, ⟨hw, hw0⟩, hwz⟩
  suffices hc : HasComplements J' ⊤ (List.ofFn x) by
    obtain ⟨y, hy, -, hy'⟩ := hc.exists_antitone
    exact ⟨y, hy, fun i => ⟨(hy' i).1, (hy' i).2.1⟩⟩
  by_contra hno
  have hsub : lowerPart J' ⊥ ⊤ ⊆ {y : L | y ≠ ⊥ ∧ y ≠ ⊤} := fun w hw =>
    ⟨hw.1.2, by simpa using hw.2.2⟩
  refine h ((contractibleSpace_iff_of_Iic hsub fun y hy => ?_).1 (contractibleSpace_lowerPart hsup'
    (fun h => h.2 rfl) hJ' (List.ofFn x) ⊥ ⊤ (Or.inr rfl) (sup_bot_eq _) ?_ ?_ hno))
  · refine contractibleSpace_of_directedOn ?_ (directedOn_of_sup fun s hs t ht => ?_)
    · obtain ⟨w, hw, hwy⟩ := hJ' y hy.1
      exact ⟨w, ⟨hw, le_top, fun h => hy.2 (top_unique ((sup_bot_eq w ▸ h).ge.trans hwy))⟩, hwy⟩
    · have hst : s ⊔ t ≤ y := sup_le hs.2 ht.2
      exact ⟨⟨hsup' s hs.1.1 t ht.1.1, le_top, fun h =>
        hy.2 (top_unique ((sup_bot_eq (s ⊔ t) ▸ h).ge.trans hst))⟩, hst⟩
  · refine List.isChain_cons.2 ⟨fun _ _ => bot_le, ?_⟩
    exact (List.pairwise_ofFn.2 fun i j hij => hx hij.le).isChain
  · intro z hz
    obtain ⟨i, rfl⟩ := (List.mem_ofFn' x z).1 hz
    exact hx' i

/-- **Complementing chains** (L. Lovász and A. Schrijver, unpublished; A. Björner, *Topological
methods*, Handbook of Combinatorics, 1995, p. 1853). Let `L` be a bounded lattice, possibly
infinite, such that the order complex of the poset of all elements different from `⊥` and `⊤` is not
contractible. Then for every chain `x 0 ≤ x 1 ≤ ⋯` of finitely many elements different from `⊥` and
`⊤` there are elements `y 0 ≥ y 1 ≥ ⋯` such that `y i` is a complement of `x i` for every `i`. -/
theorem exists_antitone_isCompl (h : ¬ ContractibleSpace (Poly Δ[{y : L | y ≠ ⊥ ∧ y ≠ ⊤}]))
    {n : ℕ} {x : Fin n → L} (hx : Monotone x) (hx' : ∀ i, x i ≠ ⊥ ∧ x i ≠ ⊤) :
    ∃ y : Fin n → L, Antitone y ∧ ∀ i, IsCompl (x i) (y i) := by
  obtain ⟨y, hy, hy'⟩ := exists_antitone_isCompl_mem (J := univ) h (fun _ _ _ _ => mem_univ _)
    (fun z hz => ⟨z, mem_univ z, hz, le_rfl⟩) hx hx'
  exact ⟨y, hy, fun i => (hy' i).1⟩

/-- **Complementing chains of joins of atoms** (L. Lovász and A. Schrijver, unpublished;
A. Björner, *Topological methods*, Handbook of Combinatorics, 1995, p. 1853). In the situation of
`TopComb.LatticeComplements.exists_antitone_isCompl`, suppose that every element different from `⊥`
lies above an atom. Then every `y i` can be chosen as the join of finitely many atoms. -/
theorem exists_antitone_isCompl_atoms [IsAtomic L]
    (h : ¬ ContractibleSpace (Poly Δ[{y : L | y ≠ ⊥ ∧ y ≠ ⊤}]))
    {n : ℕ} {x : Fin n → L} (hx : Monotone x) (hx' : ∀ i, x i ≠ ⊥ ∧ x i ≠ ⊤) :
    ∃ y : Fin n → L, Antitone y ∧ ∀ i, IsCompl (x i) (y i) ∧
      ∃ s : Finset L, (∀ a ∈ s, IsAtom a) ∧ y i = s.sup id := by
  classical
  refine exists_antitone_isCompl_mem
    (J := {y | ∃ s : Finset L, (∀ a ∈ s, IsAtom a) ∧ y = s.sup id}) h ?_ ?_ hx hx'
  · rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
    exact ⟨s ∪ t, fun a ha => (Finset.mem_union.1 ha).elim (hs a) (ht a), Finset.sup_union.symm⟩
  · intro z hz
    obtain ⟨a, ha, haz⟩ := (eq_bot_or_exists_atom_le z).resolve_left hz
    exact ⟨a, ⟨{a}, by simpa using ha, by simp⟩, ha.1, haz⟩

end Lattice

end TopComb.LatticeComplements
