module

public import PaperLib.AlgebraicTopology.SimplicialComplex.ShellableHomotopy
public import TauCeti.AlgebraicTopology.SimplicialComplex.OrderComplex
public import TopComb.Shelling.Nonpure
public import TopComb.Trisp.GeneralizedComplex

@[expose] public section

/-!
# Nonpure shellings of simplicial complexes

The poset of the faces of an abstract simplicial complex `K` and the poset of the cells of a
generalized simplicial complex are posets of simplices with labelled vertices
(`TopComb.faceLabeling K` and `TopComb.GeneralizedComplex.faceLabeling K`), so the notions and
results of `TopComb.Shelling.Nonpure` apply to them.

For abstract simplicial complexes shellings are described by families of finite sets:

* `TopComb.IsNonpureShellingOrder F`: the finite sets `F j` are nonempty, none is contained in
  another one, and for `i < j` there are `k < j` and `x ∈ F j \ F i` with `F j \ {x} ⊆ F k`.
* `TopComb.IsNonpureShellable K`: `K` is the complex of all nonempty subsets of the sets of such a
  family `F₁, …, F_t`. This is equivalent to shellability of the face poset
  (`TopComb.isNonpureShellable_iff_isShellable`). Any finite linear order may be used as the index
  set (`TopComb.IsNonpureShellingOrder.isNonpureShellable`).

**Comparison with the pure notion.** The library has
`PreAbstractSimplicialComplex.IsShellingOrder d` for lists of sets with `d + 1` elements. It is
`IsNonpureShellingOrder` together with this condition on the cardinalities
(`TopComb.isShellingOrder_iff_isNonpureShellingOrder`), and a complex is shellable of dimension `d`
if and only if it is shellable in the sense of this module and pure of dimension `d`
(`TopComb.isShellable_iff_isNonpureShellable`). The restriction sets and the spanning simplices are
the same (`TopComb.restriction_faceLabeling`, `TopComb.isSpanning_faceLabeling_iff`).

**Order complexes.** The facets of the order complex of a finite nonempty poset `P` are the maximal
chains, so a shelling is a linear order on the set of the maximal chains; the criterion is
`TopComb.isNonpureShellable_orderComplex_iff`, and
`TopComb.isNonpureShellable_orderComplex_of_chains` for an arbitrary linearly ordered set of
indices.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: Section 12.1.1, pp. 211–212.
-/

universe u v w

open PreAbstractSimplicialComplex TauCeti.SetLike

namespace TopComb

/-! ### The labelled posets of faces -/

/-- The faces of an abstract simplicial complex, with their sets of vertices. -/
def faceLabeling {ι : Type u} (K : PreAbstractSimplicialComplex ι) : FaceLabeling (Face K) ι where
  vert σ := σ.1
  vert_nonempty σ := (K.isRelLowerSet_faces σ.2).1
  vert_mono h := h
  existsUnique_face τ s hs h :=
    ⟨⟨s, (K.isRelLowerSet_faces τ.2).2 h hs⟩, ⟨h, rfl⟩, fun _ h' => Subtype.ext h'.2⟩

/-- The cells of a generalized simplicial complex, with their sets of vertices. -/
def GeneralizedComplex.faceLabeling {V : Type u} (K : GeneralizedComplex V) :
    FaceLabeling K.Cell V where
  vert := K.vert
  vert_nonempty := K.vert_nonempty
  vert_mono := K.vert_mono
  existsUnique_face := K.existsUnique_face

section

variable {ι : Type u} {K : PreAbstractSimplicialComplex ι} {I : Type w} [LinearOrder I]

@[simp]
theorem vert_faceLabeling (σ : Face K) : (faceLabeling K).vert σ = σ.1 := rfl

/-- The opposite face in an abstract simplicial complex. -/
theorem oppositeLE_faceLabeling_iff {τ ρ : Face K} {x : ι} :
    (faceLabeling K).OppositeLE τ x ρ ↔ (τ.1 : Set ι) \ {x} ⊆ ρ.1 := by
  constructor
  · intro h y hy
    exact h.mem_vert hy.1 hy.2
  · intro h σ hσ hx y hy
    exact h ⟨hσ hy, fun e => hx (Set.mem_singleton_iff.mp e ▸ hy)⟩

/-! ### Shellings as families of finite sets -/

/-- **Shellings of abstract simplicial complexes**, not necessarily pure: a family of nonempty
finite sets, none of which is contained in another one, such that for `i < j` there are `k < j` and
an element `x` of `F j`, not in `F i`, with `F j \ {x} ⊆ F k`. Equivalently
`F i ∩ F j ⊆ F k ∩ F j = F j \ {x}`. -/
def IsNonpureShellingOrder (F : I → Finset ι) : Prop :=
  (∀ j, (F j).Nonempty) ∧ (∀ ⦃i j⦄, F i ⊆ F j → i = j) ∧
    ∀ ⦃i j⦄, i < j → ∃ k < j, ∃ x ∈ F j, x ∉ F i ∧ (F j : Set ι) \ {x} ⊆ F k

/-- The condition on pairs in the form `|F j \ F k| = 1` and `F i ∩ F j ⊆ F k ∩ F j`. -/
theorem isNonpureShellingOrder_iff_inter [DecidableEq ι] {F : I → Finset ι} :
    IsNonpureShellingOrder F ↔ (∀ j, (F j).Nonempty) ∧ (∀ ⦃i j⦄, F i ⊆ F j → i = j) ∧
      ∀ ⦃i j⦄, i < j → ∃ k < j, (F j \ F k).card = 1 ∧ F i ∩ F j ⊆ F k ∩ F j := by
  refine and_congr_right fun _ => and_congr_right fun h => forall₃_congr fun i j hij =>
    exists_congr fun k => and_congr_right fun hk => ?_
  constructor
  · rintro ⟨x, hx, hxi, hsub⟩
    have hsub' : ∀ y ∈ F j, y ≠ x → y ∈ F k := fun y hy hyx => hsub ⟨hy, hyx⟩
    refine ⟨Finset.card_eq_one.mpr ⟨x, ?_⟩, fun y hy => ?_⟩
    · refine Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_sdiff.mpr ⟨hx, fun hxk => ?_⟩, ?_⟩
      · refine hk.ne' (h fun y hy => ?_)
        by_cases hyx : y = x
        · exact hyx ▸ hxk
        · exact hsub' y hy hyx
      · intro y hy
        by_contra hyx
        exact (Finset.mem_sdiff.mp hy).2 (hsub' y (Finset.mem_sdiff.mp hy).1 hyx)
    · obtain ⟨hyi, hyj⟩ := Finset.mem_inter.mp hy
      exact Finset.mem_inter.mpr ⟨hsub' y hyj fun e => hxi (e ▸ hyi), hyj⟩
  · rintro ⟨hc, hsub⟩
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hc
    have hx' := Finset.mem_sdiff.mp (hx ▸ Finset.mem_singleton_self x : x ∈ F j \ F k)
    refine ⟨x, hx'.1, fun hxi => hx'.2 ?_, fun y hy => ?_⟩
    · exact (Finset.mem_inter.mp (hsub (Finset.mem_inter.mpr ⟨hxi, hx'.1⟩))).1
    · by_contra hyk
      exact hy.2 (Finset.mem_singleton.mp (hx ▸ Finset.mem_sdiff.mpr ⟨hy.1, hyk⟩))

/-- A finite abstract simplicial complex is **shellable** (in the nonpure sense) if it consists of
the nonempty subsets of the sets of a shelling `F₁, …, F_t`. The complex without nonempty faces is
shellable, with `t = 0`. -/
def IsNonpureShellable (K : PreAbstractSimplicialComplex ι) : Prop :=
  ∃ (t : ℕ) (F : Fin t → Finset ι), IsNonpureShellingOrder F ∧ K = ofFacets F

/-- For families of faces of an abstract simplicial complex, shellings in the sense of face posets
and in the sense of finite sets are the same. -/
theorem isShelling_faceLabeling_iff {F : I → Face K} : (faceLabeling K).IsShelling F ↔
    IsNonpureShellingOrder (fun j => (F j).1) ∧ ∀ σ ∈ K, ∃ j, σ ⊆ (F j).1 := by
  classical
  constructor
  · intro hF
    obtain ⟨h₁, h₂, h₃, h₄⟩ := FaceLabeling.isShelling_iff_exists_opposite.mp hF
    refine ⟨⟨fun j => (faceLabeling K).vert_nonempty _, h₁, fun i j hij => ?_⟩,
      fun σ hσ => h₂ ⟨σ, hσ⟩⟩
    rcases ((F i).1 ∩ (F j).1).eq_empty_or_nonempty with he | hne
    · obtain ⟨k, hk, x, hx, h⟩ := h₃ hij
      refine ⟨k, hk, x, hx, fun hxi => ?_, oppositeLE_faceLabeling_iff.mp h⟩
      exact Finset.notMem_empty x (he ▸ Finset.mem_inter.mpr ⟨hxi, hx⟩)
    · obtain ⟨k, hk, x, hx, hxσ, h⟩ := h₄ hij
        ⟨_, (K.isRelLowerSet_faces (F j).2).2 Finset.inter_subset_right hne⟩
        Finset.inter_subset_right Finset.inter_subset_left
      exact ⟨k, hk, x, hx, fun hxi => hxσ (Finset.mem_inter.mpr ⟨hxi, hx⟩),
        oppositeLE_faceLabeling_iff.mp h⟩
  · rintro ⟨⟨-, h₁, h₂⟩, h₃⟩
    exact .of_exists_opposite h₁ (fun σ => h₃ σ.1 σ.2) fun i j hij =>
      let ⟨k, hk, x, hx, hxi, h⟩ := h₂ hij
      ⟨k, hk, x, hx, hxi, oppositeLE_faceLabeling_iff.mpr h⟩

/-- A family of finite sets that generates the complex `K` is a shelling if and only if the
corresponding family of faces of `K` is one. -/
theorem isNonpureShellingOrder_iff_isShelling {F : I → Finset ι}
    (hK : ∀ σ, σ ∈ K ↔ σ.Nonempty ∧ ∃ j, σ ⊆ F j) (hF : ∀ j, (F j).Nonempty) :
    IsNonpureShellingOrder F ↔
      (faceLabeling K).IsShelling fun j => ⟨F j, (hK _).mpr ⟨hF j, j, Finset.Subset.rfl⟩⟩ :=
  (and_iff_left (a := IsNonpureShellingOrder F) fun σ hσ => ((hK σ).mp hσ).2).symm.trans
    (isShelling_faceLabeling_iff
      (F := fun j => ⟨F j, (hK _).mpr ⟨hF j, j, Finset.Subset.rfl⟩⟩)).symm

/-- **Shellable complexes.** A simplicial complex is shellable if and only if its poset of faces has
a shelling. -/
theorem isNonpureShellable_iff_isShellable :
    IsNonpureShellable K ↔ (faceLabeling K).IsShellable := by
  constructor
  · rintro ⟨t, F, hF, rfl⟩
    exact ⟨t, _, (isNonpureShellingOrder_iff_isShelling (fun _ => mem_ofFacets_iff) hF.1).mp hF⟩
  · rintro ⟨t, F, hF⟩
    obtain ⟨h, h'⟩ := isShelling_faceLabeling_iff.mp hF
    refine ⟨t, _, h, SetLike.ext fun σ => ⟨fun hσ =>
      mem_ofFacets_iff.mpr ⟨(K.isRelLowerSet_faces hσ).1, h' σ hσ⟩, fun hσ => ?_⟩⟩
    obtain ⟨hne, j, hj⟩ := mem_ofFacets_iff.mp hσ
    exact (K.isRelLowerSet_faces (F j).2).2 hj hne

/-- The index set of a shelling may be an arbitrary finite linear order. -/
theorem IsNonpureShellingOrder.isNonpureShellable [Finite I] {F : I → Finset ι}
    (hF : IsNonpureShellingOrder F) (hK : ∀ σ, σ ∈ K ↔ σ.Nonempty ∧ ∃ j, σ ⊆ F j) :
    IsNonpureShellable K :=
  isNonpureShellable_iff_isShellable.mpr
    ((isNonpureShellingOrder_iff_isShelling hK hF.1).mp hF).isShellable

/-- A shellable complex is finite. -/
theorem IsNonpureShellable.finite_faces (hK : IsNonpureShellable K) : K.faces.Finite := by
  obtain ⟨t, F, -, rfl⟩ := hK
  exact finite_faces_ofFacets F

/-- An abstract simplicial complex is shellable if and only if it is shellable as a generalized
simplicial complex. -/
theorem isShellable_ofComplex_iff {L : AbstractSimplicialComplex ι} :
    (GeneralizedComplex.ofComplex L).faceLabeling.IsShellable ↔
      IsNonpureShellable L.toPreAbstractSimplicialComplex :=
  isNonpureShellable_iff_isShellable.symm

/-! ### Comparison with the pure notion -/

/-- **Pure shellings.** The shelling orders of dimension `d` of the library are the shellings of
this module in which all sets have `d + 1` elements. -/
theorem isShellingOrder_iff_isNonpureShellingOrder {d m : ℕ} {F : Fin m → Finset ι} :
    IsShellingOrder d F ↔ IsNonpureShellingOrder F ∧ ∀ j, (F j).card = d + 1 := by
  rw [PaperLib.PreAbstractSimplicialComplex.isShellingOrder_iff_sdiff_singleton]
  constructor
  · rintro ⟨hc, h⟩
    refine ⟨⟨fun j => Finset.card_pos.mp (by rw [hc]; omega), fun i j hij => ?_,
      fun i j hij => ?_⟩, hc⟩
    · refine IsShellingOrder.injective
        (PaperLib.PreAbstractSimplicialComplex.isShellingOrder_iff_sdiff_singleton.mpr ⟨hc, h⟩)
        (Finset.eq_of_subset_of_card_le hij (by rw [hc, hc]))
    · obtain ⟨k, hk, x, hx, e⟩ := h i j hij
      exact ⟨k, hk, x, hx.1, hx.2, e ▸ Set.inter_subset_left⟩
  · rintro ⟨⟨-, h₁, h⟩, hc⟩
    refine ⟨hc, fun i j hij => ?_⟩
    obtain ⟨k, hk, x, hx, hxi, e⟩ := h hij
    refine ⟨k, hk, x, ⟨hx, hxi⟩, Set.Subset.antisymm (fun y hy => ⟨hy.2, ?_⟩)
      fun y hy => ⟨e hy, hy.1⟩⟩
    rintro rfl
    refine hk.ne' (h₁ fun z hz => ?_)
    by_cases hzy : z = y
    · exact hzy ▸ hy.1
    · exact e ⟨hz, hzy⟩

/-- **Pure shellable complexes.** A complex is shellable of dimension `d` in the sense of the
library if and only if it is shellable in the sense of this module and pure of dimension `d`. -/
theorem isShellable_iff_isNonpureShellable {d : ℕ} :
    K.IsShellable d ↔ IsNonpureShellable K ∧ K.IsPure d := by
  constructor
  · intro h
    refine ⟨?_, h.isPure⟩
    obtain ⟨m, F, hF, rfl⟩ := isShellable_iff.mp h
    exact ⟨m, F, (isShellingOrder_iff_isNonpureShellingOrder.mp hF).1, rfl⟩
  · rintro ⟨⟨t, F, hF, rfl⟩, hp⟩
    refine isShellable_iff.mpr
      ⟨t, F, isShellingOrder_iff_isNonpureShellingOrder.mpr ⟨hF, fun j => ?_⟩, rfl⟩
    obtain ⟨τ, hτ, hj, hc⟩ := isPure_iff.mp hp (F j)
      (mem_ofFacets_iff.mpr ⟨hF.1 j, j, Finset.Subset.rfl⟩)
    obtain ⟨-, k, hk⟩ := mem_ofFacets_iff.mp hτ
    obtain rfl := hF.2.1 (hj.trans hk)
    rw [Finset.Subset.antisymm hj hk, hc]

/-- The restriction sets of `TopComb.Shelling.Nonpure` are those of the library. -/
theorem restriction_faceLabeling {m : ℕ} (F : Fin m → Face K) (j : Fin m) :
    (faceLabeling K).restriction F j = restrictionSet (fun j => (F j).1) j := by
  ext x
  rw [FaceLabeling.mem_restriction, mem_restrictionSet_iff]
  exact and_congr_right fun _ => exists_congr fun _ => and_congr_right fun _ =>
    oppositeLE_faceLabeling_iff

/-- The spanning simplices of `TopComb.Shelling.Nonpure` are the spanning facets of the library. -/
theorem isSpanning_faceLabeling_iff {m : ℕ} (F : Fin m → Face K) (j : Fin m) :
    (faceLabeling K).IsSpanning F j ↔
      PaperLib.PreAbstractSimplicialComplex.IsSpanningFacet (fun j => (F j).1) j := by
  rw [FaceLabeling.IsSpanning, restriction_faceLabeling]
  exact PaperLib.PreAbstractSimplicialComplex.isSpanningFacet_iff.symm

end

/-! ### Order complexes -/

section OrderComplex

open TauCeti.AbstractSimplicialComplex

variable {P : Type u} [PartialOrder P] {I : Type w} [LinearOrder I]

/-- A maximal chain of a nonempty poset is not empty. -/
theorem nonempty_of_isMaxChain [Nonempty P] {c : Finset P}
    (hc : IsMaxChain (· ≤ ·) (c : Set P)) : c.Nonempty := by
  by_contra h
  obtain ⟨x⟩ := ‹Nonempty P›
  have e : (c : Set P) = {x} := hc.2 Set.subsingleton_singleton.isChain (by
    rw [Finset.not_nonempty_iff_eq_empty.mp h]
    simp)
  exact h ⟨x, by simpa using e.superset rfl⟩

/-- The nonempty chains of a finite poset are the nonempty subsets of the maximal chains. -/
theorem mem_orderComplex_iff_exists_isMaxChain [Finite P] {σ : Finset P} :
    σ ∈ (orderComplex P).toPreAbstractSimplicialComplex ↔
      σ.Nonempty ∧ ∃ c : Finset P, IsMaxChain (· ≤ ·) (c : Set P) ∧ σ ⊆ c := by
  refine mem_orderComplex_iff.trans (and_congr_right fun _ => ⟨fun h => ?_, ?_⟩)
  · obtain ⟨M, hM, hσ⟩ := h.exists_maxChain
    exact ⟨M.toFinite.toFinset, by simpa using hM, fun x hx => by simpa using hσ hx⟩
  · rintro ⟨c, hc, h⟩
    exact hc.isChain.mono (Finset.coe_subset.mpr h)

/-- **Shellings of order complexes.** Let the maximal chains of a finite nonempty poset be indexed,
each of them once, by a finite linear order `I`. If for `i < j` there are `k < j` and
`x ∈ C j \ C i` with `C j \ {x} ⊆ C k`, the order complex is shellable. The maximal chains may have
different lengths. -/
theorem isNonpureShellable_orderComplex_of_chains [Finite P] [Finite I] (C : I → Finset P)
    (hinj : Function.Injective C)
    (hC : ∀ c : Finset P, IsMaxChain (· ≤ ·) (c : Set P) ↔ ∃ j, C j = c)
    (h : ∀ ⦃i j⦄, i < j → ∃ k < j, ∃ x ∈ C j, x ∉ C i ∧ (C j : Set P) \ {x} ⊆ C k) :
    IsNonpureShellable (orderComplex P).toPreAbstractSimplicialComplex := by
  rcases isEmpty_or_nonempty P with hP | hP
  · refine ⟨0, Fin.elim0, ⟨Fin.rec0, Fin.rec0, Fin.rec0⟩, ?_⟩
    refine SetLike.ext fun σ => ⟨fun hσ => ?_, fun hσ =>
      let ⟨_, j, _⟩ := mem_ofFacets_iff.mp hσ
      j.elim0⟩
    exact (hP.false (mem_orderComplex_iff.mp hσ).1.choose).elim
  refine IsNonpureShellingOrder.isNonpureShellable (F := C) ⟨fun j => ?_, fun i j hij => ?_, h⟩
    fun σ => ?_
  · exact nonempty_of_isMaxChain ((hC _).mpr ⟨j, rfl⟩)
  · refine hinj (Finset.coe_injective ?_)
    exact ((hC _).mpr ⟨i, rfl⟩).2 ((hC _).mpr ⟨j, rfl⟩).isChain (Finset.coe_subset.mpr hij)
  · rw [mem_orderComplex_iff_exists_isMaxChain]
    refine and_congr_right fun _ => ⟨?_, ?_⟩
    · rintro ⟨c, hc, h⟩
      obtain ⟨j, rfl⟩ := (hC c).mp hc
      exact ⟨j, h⟩
    · rintro ⟨j, h⟩
      exact ⟨C j, (hC _).mpr ⟨j, rfl⟩, h⟩

/-- The order complex of a finite nonempty poset is shellable if and only if the maximal chains can
be listed `C₁, …, C_t` such that for `i < j` there are `k < j` and `x ∈ C j \ C i` with
`C j \ {x} ⊆ C k`. -/
theorem isNonpureShellable_orderComplex_iff [Finite P] [Nonempty P] :
    IsNonpureShellable (orderComplex P).toPreAbstractSimplicialComplex ↔
      ∃ (t : ℕ) (C : Fin t → Finset P), Function.Injective C ∧
        (∀ c : Finset P, IsMaxChain (· ≤ ·) (c : Set P) ↔ ∃ j, C j = c) ∧
        ∀ ⦃i j⦄, i < j → ∃ k < j, ∃ x ∈ C j, x ∉ C i ∧ (C j : Set P) \ {x} ⊆ C k := by
  constructor
  · rintro ⟨t, F, hF, hK⟩
    have hmem : ∀ σ : Finset P, σ.Nonempty ∧ (∃ j, σ ⊆ F j) ↔
        σ.Nonempty ∧ ∃ c : Finset P, IsMaxChain (· ≤ ·) (c : Set P) ∧ σ ⊆ c := fun σ => by
      rw [← mem_orderComplex_iff_exists_isMaxChain, hK, mem_ofFacets_iff]
    have hne : ∀ c : Finset P, IsMaxChain (· ≤ ·) (c : Set P) → c.Nonempty := fun c hc =>
      nonempty_of_isMaxChain hc
    refine ⟨t, F, fun i j h => hF.2.1 h.subset, fun c => ⟨fun hc => ?_, ?_⟩, hF.2.2⟩
    · obtain ⟨-, j, hj⟩ := (hmem c).mpr ⟨hne c hc, c, hc, Finset.Subset.rfl⟩
      obtain ⟨-, c', hc', h⟩ := (hmem _).mp ⟨hF.1 j, j, Finset.Subset.rfl⟩
      have e : (c : Set P) = c' := hc.2 hc'.isChain (Finset.coe_subset.mpr (hj.trans h))
      exact ⟨j, Finset.Subset.antisymm (h.trans (Finset.coe_injective e).superset) hj⟩
    · rintro ⟨j, rfl⟩
      obtain ⟨-, c, hc, h⟩ := (hmem _).mp ⟨hF.1 j, j, Finset.Subset.rfl⟩
      obtain ⟨-, k, hk⟩ := (hmem c).mpr ⟨hne c hc, c, hc, Finset.Subset.rfl⟩
      obtain rfl := hF.2.1 (h.trans hk)
      rwa [Finset.Subset.antisymm h hk]
  · rintro ⟨t, C, h₁, h₂, h₃⟩
    exact isNonpureShellable_orderComplex_of_chains C h₁ h₂ h₃

variable {Q : Type v} [PartialOrder Q]

/-- The image of a chain under an isomorphism of posets, as a face of the order complex. -/
def orderComplexMap (e : P ≃o Q) (σ : Face (orderComplex P).toPreAbstractSimplicialComplex) :
    Face (orderComplex Q).toPreAbstractSimplicialComplex :=
  ⟨σ.1.map e.toEquiv.toEmbedding, mem_orderComplex_iff.mpr
    ⟨(mem_orderComplex_iff.mp σ.2).1.map, by
      rw [Finset.coe_map]
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
      exact ((mem_orderComplex_iff.mp σ.2).2.total hx hy).imp (fun h => e.monotone h)
        fun h => e.monotone h⟩⟩

theorem orderComplexMap_symm (e : P ≃o Q)
    (σ : Face (orderComplex P).toPreAbstractSimplicialComplex) :
    orderComplexMap e.symm (orderComplexMap e σ) = σ := by
  refine Subtype.ext (Finset.ext fun x => ?_)
  simp [orderComplexMap]

/-- Shellability of the order complex is preserved by isomorphisms of posets. -/
theorem isNonpureShellable_orderComplex_congr (e : P ≃o Q) :
    IsNonpureShellable (orderComplex P).toPreAbstractSimplicialComplex ↔
      IsNonpureShellable (orderComplex Q).toPreAbstractSimplicialComplex := by
  let e' : Face (orderComplex P).toPreAbstractSimplicialComplex ≃o
      Face (orderComplex Q).toPreAbstractSimplicialComplex :=
    { toFun := orderComplexMap e
      invFun := orderComplexMap e.symm
      left_inv := orderComplexMap_symm e
      right_inv := orderComplexMap_symm e.symm
      map_rel_iff' := Finset.map_subset_map }
  rw [isNonpureShellable_iff_isShellable, isNonpureShellable_iff_isShellable]
  exact FaceLabeling.isShellable_iff_of_orderIso e' fun σ => Finset.card_map _

end OrderComplex

end TopComb
