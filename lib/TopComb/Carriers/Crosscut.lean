module

public import TopComb.Carriers.NerveTheorem
public import TopComb.Evasive.Crosscut

/-!
# The crosscut theorem

A *crosscut* of a poset `P` is an antichain `C` such that every nonempty finite chain of `P` has an
element of `C` that is comparable with all elements of the chain, and such that every nonempty
finite subset of `C` with an upper bound or a lower bound in `P` has a join or a meet in `P`
(`TopComb.Carriers.IsCrosscut`).

* `TopComb.Carriers.nonempty_homotopyEquiv_boundedSubsets`: **the crosscut theorem.** The order
  complex of `P` is homotopy equivalent to the complex `TopComb.Carriers.boundedSubsets C` of all
  nonempty finite subsets of `C` with an upper or a lower bound.
* `TopComb.Carriers.isCrosscut_atoms`: in a bounded lattice in which every element different from
  `⊥` lies above an atom, the atoms different from `⊤` are a crosscut of the poset of all elements
  different from `⊥` and `⊤`.
* `TopComb.Carriers.exists_homotopyEquiv_faces_crosscutComplex`: for such a lattice the join map
  from the face poset of the atom crosscut complex `TopComb.crosscutComplex L` to the poset of
  all elements different from `⊥` and `⊤` is a homotopy equivalence.
* `TopComb.Carriers.exists_homotopyEquiv_inclusion_of_atoms_subset`: for such a lattice let `J` be a
  set of elements that contains all atoms and all joins of two of its elements. Then the inclusion
  of the elements of `J` different from `⊥` and `⊤` is a homotopy equivalence. The set of all
  joins of sets of atoms is an example (`TopComb.Carriers.exists_homotopyEquiv_joins_of_atoms`).

The posets may be infinite. For finite lattices, collapses and NE-reductions between the atom
crosscut complex, the lattice, and the poset of all joins of atoms are in
`TopComb.Evasive.Crosscut`.

## References

* G.-C. Rota, *On the foundations of combinatorial theory I. Theory of Möbius functions*, Z.
  Wahrscheinlichkeitstheorie 2 (1964).
* J. Folkman, *The homology groups of a lattice*, J. Math. Mech. 15 (1966).
* A. Björner, *Topological methods*, Handbook of Combinatorics, Elsevier, 1995, Theorem 10.8 and
  Corollary 10.14.
-/

@[expose] public section

open Set AbstractSimplicialComplex PreAbstractSimplicialComplex TauCeti.SetLike TopComb.Nerve
open TauCeti.AbstractSimplicialComplex
open scoped ContinuousMap

namespace TopComb.Carriers

/-! ### Crosscuts -/

section Crosscut

variable {P : Type*} [PartialOrder P]

/-- A **crosscut** of a poset `P`: an antichain `C` such that every nonempty finite chain has an
element of `C` that is comparable with all its elements, and such that every nonempty finite subset
of `C` that has an upper bound or a lower bound in `P` has a join or a meet in `P`. -/
structure IsCrosscut (C : Set P) : Prop where
  /-- No two different elements of `C` are comparable. -/
  isAntichain : IsAntichain (· ≤ ·) C
  /-- Some element of `C` is comparable with all elements of a given finite chain. -/
  exists_comparable : ∀ σ ∈ orderComplex P, ∃ c ∈ C, ∀ x ∈ σ, x ≤ c ∨ c ≤ x
  /-- Bounded nonempty finite subsets of `C` have a join or a meet. -/
  exists_isLUB_or_isGLB : ∀ A : Finset P, A.Nonempty → (A : Set P) ⊆ C →
    BddAbove (A : Set P) ∨ BddBelow (A : Set P) → (∃ x, IsLUB (A : Set P) x) ∨
      ∃ x, IsGLB (A : Set P) x

/-- The **crosscut complex** of a set `C` of elements of a poset `P`: the faces are the nonempty
finite subsets of `C` that have an upper bound or a lower bound in `P`. -/
def boundedSubsets (C : Set P) : PreAbstractSimplicialComplex C where
  faces := {J | J.Nonempty ∧ ∃ x : P, (∀ c ∈ J, c.1 ≤ x) ∨ ∀ c ∈ J, x ≤ c.1}
  isRelLowerSet_faces := fun _ ⟨hne, x, hx⟩ => ⟨hne, fun _ hIJ hI =>
    ⟨hI, x, hx.imp (fun h c hc => h c (hIJ hc)) fun h c hc => h c (hIJ hc)⟩⟩

theorem mem_boundedSubsets {C : Set P} {J : Finset C} :
    J ∈ boundedSubsets C ↔ J.Nonempty ∧ ∃ x : P, (∀ c ∈ J, c.1 ≤ x) ∨ ∀ c ∈ J, x ≤ c.1 := Iff.rfl

/-- An element that is comparable with all elements of a subset of an antichain is an upper bound or
a lower bound. -/
theorem forall_le_or_forall_ge_of_isAntichain {C : Set P} (hC : IsAntichain (· ≤ ·) C)
    {J : Finset C} {x : P} (h : ∀ c ∈ J, x ≤ c.1 ∨ c.1 ≤ x) :
    (∀ c ∈ J, c.1 ≤ x) ∨ ∀ c ∈ J, x ≤ c.1 := by
  by_cases h₀ : ∃ c₀ ∈ J, c₀.1 ≤ x
  · obtain ⟨c₀, hc₀, hx⟩ := h₀
    refine Or.inl fun c hc => (h c hc).elim (fun hxc => ?_) id
    have := hC.eq c₀.2 c.2 (hx.trans hxc)
    exact this ▸ hx
  · exact Or.inr fun c hc => (h c hc).resolve_right fun h => h₀ ⟨c, hc, h⟩

/-- **The crosscut theorem** (G.-C. Rota, *On the foundations of combinatorial theory I*, 1964;
J. Folkman, *The homology groups of a lattice*, J. Math. Mech. 15 (1966); A. Björner, *Topological
methods*, Handbook of Combinatorics, 1995, Theorem 10.8). Let `C` be a crosscut of a poset `P`. Then
the order complex of `P` is homotopy equivalent to the crosscut complex, whose faces are the
nonempty finite subsets of `C` with an upper bound or a lower bound in `P`. The poset and the
crosscut may be infinite. -/
theorem nonempty_homotopyEquiv_boundedSubsets {C : Set P} (hC : IsCrosscut C) :
    Nonempty ((orderComplex P).Realization ≃ₕ Poly (boundedSubsets C)) := by
  classical
  -- the chains whose elements are comparable with `c`
  let A : C → PreAbstractSimplicialComplex P := fun c =>
    fullSub (orderComplex P).toPreAbstractSimplicialComplex {x | x ≤ c.1 ∨ c.1 ≤ x}
  have hA : ∀ J : Finset C, J.Nonempty → commonFaces A J =
      fullSub (orderComplex P).toPreAbstractSimplicialComplex
        {x | ∀ c ∈ J, x ≤ c.1 ∨ c.1 ≤ x} := fun J ⟨c₀, hc₀⟩ => SetLike.ext fun σ => by
    rw [mem_commonFaces, mem_fullSub]
    exact ⟨fun h => ⟨(h.2 c₀ hc₀).1, fun x hx c hc => (h.2 c hc).2 hx⟩,
      fun h => ⟨((orderComplex P).isRelLowerSet_faces h.1).1, fun c hc =>
        ⟨h.1, fun x hx => h.2 hx c hc⟩⟩⟩
  have hN : subcomplexNerve A = boundedSubsets C := SetLike.ext fun J => by
    refine and_congr_right fun hJ => ⟨fun ⟨σ, hσ⟩ => ?_, fun ⟨x, hx⟩ => ⟨{x}, fun c hc =>
      ⟨(orderComplex P).singleton_mem x, fun y hy => ?_⟩⟩⟩
    · obtain ⟨c, hc⟩ := hJ
      obtain ⟨x, hx⟩ := ((orderComplex P).isRelLowerSet_faces (hσ c hc).1).1
      exact ⟨x, forall_le_or_forall_ge_of_isAntichain hC.isAntichain fun d hd => (hσ d hd).2 hx⟩
    · rw [Finset.mem_coe, Finset.mem_singleton] at hy
      subst hy
      exact hx.elim (fun h => Or.inr (h c hc)) fun h => Or.inl (h c hc)
  obtain ⟨e⟩ := nonempty_homotopyEquiv_subcomplexNerve
    (K := (orderComplex P).toPreAbstractSimplicialComplex) A (fun _ => fullSub_le _ _)
    (fun σ hσ => by
      obtain ⟨c, hc, h⟩ := hC.exists_comparable σ hσ
      exact ⟨⟨c, hc⟩, hσ, fun x hx => h x hx⟩) fun J hJ => by
    have hbd := hN ▸ hJ
    rw [hA J hJ.1]
    have hset : (J.image Subtype.val : Set P) = Subtype.val '' (J : Set C) := Finset.coe_image
    obtain ⟨z, hz⟩ | ⟨z, hz⟩ := hC.exists_isLUB_or_isGLB (J.image Subtype.val) (hJ.1.image _)
      (by rw [hset]; rintro _ ⟨c, -, rfl⟩; exact c.2) (by
        rw [hset]
        obtain ⟨-, x, hx⟩ := hbd
        exact hx.imp (fun h => ⟨x, by rintro _ ⟨c, hc, rfl⟩; exact h c hc⟩)
          fun h => ⟨x, by rintro _ ⟨c, hc, rfl⟩; exact h c hc⟩) <;>
    rw [hset] at hz <;>
    have hzm : ∀ c ∈ J, _ := fun c hc => hz.1 (mem_image_of_mem Subtype.val hc)
    · refine contractibleSpace_poly_fullSub_of_comparable (c := z) (fun c hc => Or.inr (hzm c hc))
        fun t ht => ?_
      rcases forall_le_or_forall_ge_of_isAntichain hC.isAntichain ht with h | h
      · exact Or.inr (hz.2 (by rintro _ ⟨c, hc, rfl⟩; exact h c hc))
      · obtain ⟨c, hc⟩ := hJ.1
        exact Or.inl ((h c hc).trans (hzm c hc))
    · refine contractibleSpace_poly_fullSub_of_comparable (c := z) (fun c hc => Or.inl (hzm c hc))
        fun t ht => ?_
      rcases forall_le_or_forall_ge_of_isAntichain hC.isAntichain ht with h | h
      · obtain ⟨c, hc⟩ := hJ.1
        exact Or.inr ((hzm c hc).trans (h c hc))
      · exact Or.inl (hz.2 (by rintro _ ⟨c, hc, rfl⟩; exact h c hc))
  rw [hN] at e
  exact ⟨(realizationHomeomorph _).toHomotopyEquiv.trans e⟩

end Crosscut

/-! ### Atoms -/

section Atoms

variable (L : Type*) [Lattice L] [BoundedOrder L] [IsAtomic L]

/-- The atoms are a crosscut of the proper part of a lattice in which every element different from
`⊥` lies above an atom. -/
theorem isCrosscut_atoms : IsCrosscut {x : {x : L | x ≠ ⊥ ∧ x ≠ ⊤} | IsAtom x.1} where
  isAntichain := fun a ha b hb hab h =>
    hab (Subtype.ext ((hb.le_iff.1 h).resolve_left ha.1))
  exists_comparable := fun σ hσ => by
    obtain ⟨m, -, hmin⟩ := exists_least_of_chains ⟨σ, hσ⟩
    obtain ⟨a, ha, ham⟩ := (eq_bot_or_exists_atom_le m.1).resolve_left m.2.1
    exact ⟨⟨a, ha.1, fun h => m.2.2 (top_unique (h ▸ ham))⟩, ha,
      fun x hx => Or.inr (ham.trans (hmin x hx))⟩
  exists_isLUB_or_isGLB := by
    classical
    rintro A hA hAt (⟨u, hu⟩ | ⟨l, hl⟩)
    · obtain ⟨a, ha⟩ := hA
      have hle : ∀ b ∈ A, b.1 ≤ A.sup Subtype.val := fun b hb =>
        Finset.le_sup (f := Subtype.val) hb
      refine Or.inl ⟨⟨A.sup Subtype.val,
        fun h => a.2.1 (bot_unique ((hle a ha).trans h.le)), fun h =>
          u.2.2 (top_unique (h.ge.trans (Finset.sup_le fun b hb => hu hb)))⟩,
        fun b hb => hle b hb, fun v hv => Finset.sup_le fun b hb => hv hb⟩
    · refine Or.inr ⟨l, hl, fun v hv => ?_⟩
      obtain ⟨a, ha⟩ := hA
      have : l = a := Subtype.ext (((hAt ha).le_iff.1 (hl ha)).resolve_left l.2.1)
      exact this ▸ hv ha

variable {L}

private theorem contractible_of_sup {A : Type*} [PartialOrder A] (hne : Nonempty A)
    (h : ∀ a b : A, ∃ c, a ≤ c ∧ b ≤ c) : ContractibleSpace (orderComplex A).Realization :=
  have : IsDirectedOrder A := ⟨h⟩
  contractibleSpace_orderComplex_of_isDirected

/-- The map that sends a face of the atom crosscut complex to its join. -/
def joinOfFace : Face (crosscutComplex L) →o {x : L | x ≠ ⊥ ∧ x ≠ ⊤} where
  toFun σ := ⟨σ.1.sup Subtype.val, sup_ne_bot_of_nonempty σ.2.1, σ.2.2⟩
  monotone' _ _ h := Finset.sup_mono (f := Subtype.val) h

omit [IsAtomic L] in
@[simp] theorem coe_joinOfFace (σ : Face (crosscutComplex L)) :
    (joinOfFace σ : L) = σ.1.sup Subtype.val := rfl

/-- **The crosscut theorem for atoms** (G.-C. Rota, *On the foundations of combinatorial theory I*,
1964). Let `L` be a bounded lattice in which every element different from `⊥` lies above an atom,
for example a lattice of finite length. The map that sends a face of the atom crosscut complex to
its join induces a homotopy equivalence from the barycentric subdivision of the complex to the order
complex of the poset of all elements different from `⊥` and `⊤`. The lattice may be infinite. -/
theorem exists_homotopyEquiv_faces_crosscutComplex [DecidableEq L] :
    ∃ e : (orderComplex (Face (crosscutComplex L))).Realization ≃ₕ
        (orderComplex {x : L | x ≠ ⊥ ∧ x ≠ ⊤}).Realization,
      e.toFun = (orderComplexMap (joinOfFace (L := L))).realizationMap := by
  classical
  refine exists_homotopyEquiv_orderComplexMap_of_contractible_Iic _ fun y =>
    contractible_of_sup ?_ ?_
  · obtain ⟨a, ha, hay⟩ := (eq_bot_or_exists_atom_le y.1).resolve_left y.2.1
    have h : ({⟨a, ha⟩} : Finset {a : L // IsAtom a}).sup Subtype.val ≤ y.1 :=
      Finset.sup_singleton.trans_le hay
    let σ : Face (crosscutComplex L) := ⟨{⟨a, ha⟩}, Finset.singleton_nonempty _, fun h' =>
      y.2.2 (top_unique (h'.ge.trans h))⟩
    exact ⟨⟨σ, h⟩⟩
  · rintro ⟨⟨σ, hσ⟩, h⟩ ⟨⟨τ, hτ⟩, h'⟩
    have hle : (σ ∪ τ).sup Subtype.val ≤ y.1 := by
      rw [Finset.sup_union]
      exact sup_le h h'
    exact ⟨⟨⟨σ ∪ τ, hσ.1.mono Finset.subset_union_left, fun h =>
      y.2.2 (top_unique (h.ge.trans hle))⟩, hle⟩,
      (Finset.subset_union_left : σ ⊆ σ ∪ τ), (Finset.subset_union_right : τ ⊆ σ ∪ τ)⟩

/-- Let `L` be a bounded lattice in which every element different from `⊥` lies above an atom, and
let `J` be a set of elements that contains all atoms and the join of any two of its elements. Then
the inclusion of the elements of `J` different from `⊥` and `⊤` into all elements different from `⊥`
and `⊤` induces a homotopy equivalence of order complexes. The lattice may be infinite. -/
theorem exists_homotopyEquiv_inclusion_of_atoms_subset [DecidableEq L] (J : Set L)
    (hJ : ∀ a, IsAtom a → a ∈ J) (hsup : ∀ x ∈ J, ∀ y ∈ J, x ⊔ y ∈ J) :
    ∃ e : (orderComplex {x : {x : L | x ≠ ⊥ ∧ x ≠ ⊤} // x.1 ∈ J}).Realization ≃ₕ
        (orderComplex {x : L | x ≠ ⊥ ∧ x ≠ ⊤}).Realization,
      e.toFun = (orderComplexMap (OrderHom.Subtype.val
        fun x : {x : L | x ≠ ⊥ ∧ x ≠ ⊤} => x.1 ∈ J)).realizationMap := by
  refine exists_homotopyEquiv_orderComplexMap_of_contractible_Iic _ fun y =>
    contractible_of_sup ?_ ?_
  · obtain ⟨a, ha, hay⟩ := (eq_bot_or_exists_atom_le y.1).resolve_left y.2.1
    exact ⟨⟨⟨⟨a, ha.1, fun h => y.2.2 (top_unique (h ▸ hay))⟩, hJ a ha⟩, hay⟩⟩
  · rintro ⟨⟨s, hs⟩, h⟩ ⟨⟨t, ht⟩, h'⟩
    have hle : s.1 ⊔ t.1 ≤ y.1 := sup_le h h'
    exact ⟨⟨⟨⟨s.1 ⊔ t.1, fun h => s.2.1 (bot_unique (le_sup_left.trans h.le)), fun h =>
      y.2.2 (top_unique (h.ge.trans hle))⟩, hsup _ hs _ ht⟩, hle⟩, (le_sup_left : s.1 ≤ s.1 ⊔ t.1),
      (le_sup_right : t.1 ≤ s.1 ⊔ t.1)⟩

/-- **The poset of all joins of atoms** (A. Björner, *Topological methods*, Handbook of
Combinatorics, 1995, Corollary 10.14, for lattices of finite length). Let `L` be a bounded lattice
in which every element different from `⊥` lies above an atom, and let `J` be the set of all elements
that are the join of some set of atoms. Then the inclusion of the elements of `J` different from `⊥`
and `⊤` into all elements different from `⊥` and `⊤` induces a homotopy equivalence of order
complexes. No condition on the length of `L` is needed. -/
theorem exists_homotopyEquiv_joins_of_atoms [DecidableEq L] :
    ∃ e : (orderComplex {x : {x : L | x ≠ ⊥ ∧ x ≠ ⊤} //
          ∃ B : Set L, (∀ b ∈ B, IsAtom b) ∧ IsLUB B x.1}).Realization ≃ₕ
        (orderComplex {x : L | x ≠ ⊥ ∧ x ≠ ⊤}).Realization,
      e.toFun = (orderComplexMap (OrderHom.Subtype.val fun x : {x : L | x ≠ ⊥ ∧ x ≠ ⊤} =>
        ∃ B : Set L, (∀ b ∈ B, IsAtom b) ∧ IsLUB B x.1)).realizationMap :=
  exists_homotopyEquiv_inclusion_of_atoms_subset
    {x | ∃ B : Set L, (∀ b ∈ B, IsAtom b) ∧ IsLUB B x}
    (fun a ha => ⟨{a}, fun _ hb => mem_singleton_iff.1 hb ▸ ha, isLUB_singleton⟩)
    fun _ ⟨B, hB, hx⟩ _ ⟨B', hB', hy⟩ => ⟨B ∪ B', fun _ hb => hb.elim (hB _) (hB' _), hx.union hy⟩

end Atoms

end TopComb.Carriers
