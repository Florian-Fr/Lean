module

public import TopComb.Nerve.Gluing
public import TauCeti.AlgebraicTopology.SimplicialComplex.OrderComplex

/-!
# Full subcomplexes, order complexes of subposets, and the non-Hausdorff mapping cylinder

This file provides the combinatorial setting of Barmak's proof of the fiber lemma
(J. A. Barmak, *On Quillen's Theorem A for posets*, arXiv:1005.0538, §§2–3).

* `TopComb.Nerve.fullSub P s`: the full subcomplex of a precomplex `P` on a set `s` of vertices,
  on the original vertex type. The order complex of a subset `S` of a poset `X` is the full
  subcomplex `fullSub (orderComplex X) S`.
* `TopComb.Nerve.deletion_fullSub`, `TopComb.Nerve.link_fullSub_orderComplex`: deleting a point
  `x` of `S` gives the order complex of `S ∖ {x}`, and the link of `x` is the order complex of the
  points of `S` comparable with and different from `x` (the join of `Û_x` and `F̂_x`).
* `TopComb.Nerve.inclusionHomotopyEquiv_fullSub_diff`: if that link is contractible, the
  inclusion of the order complex of `S ∖ {x}` into that of `S` is a homotopy equivalence
  (Lemma 3.1 of arXiv:1005.0538).
* `TopComb.Nerve.contractibleSpace_fullSub_union`: if every point of `S₁` lies below every point
  of the finite set `S₂` and the order complex of `S₁` is contractible, so is that of `S₁ ∪ S₂`.
* `TopComb.Nerve.MappingCylinder f`: the non-Hausdorff mapping cylinder `B(f)` of a monotone map
  `f : P →o Q`, the poset on `P ⊕ Q` that keeps the orders of `P` and `Q` and puts `x ≤ y` for
  `x ∈ P`, `y ∈ Q` when `f x ≤ y`.
* `TopComb.Nerve.orderComplexHomeomorph`: the order complex of a poset `X` embedded in `Y` is
  homeomorphic to the order complex of its image, a full subcomplex of the order complex of `Y`.
-/

@[expose] public section

noncomputable section

open AbstractSimplicialComplex PreAbstractSimplicialComplex TauCeti.AbstractSimplicialComplex
open scoped ContinuousMap

namespace TopComb.Nerve

section FullSub

variable {ι : Type*}

/-- The full subcomplex of a precomplex `P` on a set `s` of vertices: the faces of `P` contained
in `s`. The vertex type is unchanged. For order complexes see `TopComb.chainComplex`. -/
def fullSub (P : PreAbstractSimplicialComplex ι) (s : Set ι) : PreAbstractSimplicialComplex ι where
  faces := {σ | σ ∈ P ∧ (σ : Set ι) ⊆ s}
  isRelLowerSet_faces := by
    rintro σ ⟨hσ, hσs⟩
    refine ⟨(P.isRelLowerSet_faces hσ).1, fun τ hτσ hτ => ⟨?_, ?_⟩⟩
    · exact (P.isRelLowerSet_faces hσ).2 hτσ hτ
    · exact (Finset.coe_subset.2 hτσ).trans hσs

theorem mem_fullSub {P : PreAbstractSimplicialComplex ι} {s : Set ι} {σ : Finset ι} :
    σ ∈ fullSub P s ↔ σ ∈ P ∧ (σ : Set ι) ⊆ s :=
  Iff.rfl

theorem fullSub_le (P : PreAbstractSimplicialComplex ι) (s : Set ι) : fullSub P s ≤ P :=
  fun _ hσ => hσ.1

theorem fullSub_mono (P : PreAbstractSimplicialComplex ι) {s t : Set ι} (h : s ⊆ t) :
    fullSub P s ≤ fullSub P t :=
  fun _ hσ => ⟨hσ.1, hσ.2.trans h⟩

@[simp]
theorem fullSub_univ (P : PreAbstractSimplicialComplex ι) : fullSub P Set.univ = P :=
  SetLike.ext fun _ => by simp [mem_fullSub]

theorem fullSub_empty (P : PreAbstractSimplicialComplex ι) : fullSub P ∅ = ⊥ := by
  refine eq_bot_iff.2 fun σ hσ => ?_
  obtain ⟨v, hv⟩ := (P.isRelLowerSet_faces hσ.1).1
  exact hσ.2 hv

/-- Deleting a vertex from a full subcomplex is the full subcomplex on the remaining vertices. -/
theorem deletion_fullSub [DecidableEq ι] (P : PreAbstractSimplicialComplex ι) (s : Set ι)
    (x : ι) : deletion (fullSub P s) {x} = fullSub P (s \ {x}) := by
  refine SetLike.ext fun σ => ?_
  simp only [mem_deletion, mem_fullSub, Finset.singleton_subset_iff, Set.subset_sdiff,
    Set.disjoint_singleton_right, Finset.mem_coe]
  tauto

end FullSub

/-! ### Order complexes of subposets -/

section OrderComplex

variable {X : Type*}

/-- Membership in the order complex of a subset `S`: a nonempty chain inside `S`. -/
theorem mem_fullSub_orderComplex [Preorder X] {S : Set X} {σ : Finset X} :
    σ ∈ fullSub (orderComplex X).toPreAbstractSimplicialComplex S ↔
      σ.Nonempty ∧ (∀ p ∈ σ, ∀ q ∈ σ, p ≤ q ∨ q ≤ p) ∧ ∀ p ∈ σ, p ∈ S := by
  rw [mem_fullSub, AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
    mem_orderComplex_iff', and_assoc]
  rfl

variable [PartialOrder X] [DecidableEq X]

/-- The link of a point `x` in the order complex of `S` is the order complex of the points of `S`
below or above `x` (Barmak, arXiv:1005.0538, proof of Lemma 3.1: `lk(x) = K(Û_x) * K(F̂_x)`). -/
theorem link_fullSub_orderComplex {S : Set X} {x : X} (hx : x ∈ S) :
    link (fullSub (orderComplex X).toPreAbstractSimplicialComplex S) {x} =
      fullSub (orderComplex X).toPreAbstractSimplicialComplex {y | y ∈ S ∧ (y < x ∨ x < y)} := by
  refine SetLike.ext fun ρ => ?_
  rw [mem_link_nonempty, mem_fullSub_orderComplex, mem_fullSub_orderComplex]
  constructor
  · rintro ⟨hne, hdis, -, hch, hS⟩
    have hxρ : x ∉ ρ := fun h => Finset.disjoint_singleton_right.1 hdis h
    refine ⟨hne, fun p hp q hq => hch p (Finset.mem_union_left _ hp) q
      (Finset.mem_union_left _ hq), fun p hp => ⟨hS p (Finset.mem_union_left _ hp), ?_⟩⟩
    have hpx : p ≠ x := fun h => hxρ (h ▸ hp)
    rcases hch p (Finset.mem_union_left _ hp) x (Finset.mem_union_right _
      (Finset.mem_singleton_self x)) with h | h
    · exact Or.inl (lt_of_le_of_ne h hpx)
    · exact Or.inr (lt_of_le_of_ne h hpx.symm)
  · rintro ⟨hne, hch, hS⟩
    refine ⟨hne, Finset.disjoint_singleton_right.2 fun hxρ => ?_, hne.mono
      Finset.subset_union_left, fun p hp q hq => ?_, fun p hp => ?_⟩
    · rcases (hS x hxρ).2 with h | h <;> exact lt_irrefl x h
    · rw [Finset.mem_union, Finset.mem_singleton] at hp hq
      rcases hp with hp | rfl <;> rcases hq with hq | rfl
      · exact hch p hp q hq
      · exact (hS p hp).2.imp le_of_lt le_of_lt
      · exact (hS q hq).2.symm.imp le_of_lt le_of_lt
      · exact Or.inl le_rfl
    · rw [Finset.mem_union, Finset.mem_singleton] at hp
      rcases hp with hp | rfl
      · exact (hS p hp).1
      · exact hx

/-- The order complex of `S` is a cone with apex `c ∈ S` if `c` is comparable with every point of
`S`. -/
theorem isCone_fullSub_orderComplex {S : Set X} {c : X} (hc : c ∈ S)
    (h : ∀ t ∈ S, t ≤ c ∨ c ≤ t) :
    IsCone (fullSub (orderComplex X).toPreAbstractSimplicialComplex S) c where
  apex_mem := by
    rw [mem_fullSub_orderComplex]
    refine ⟨Finset.singleton_nonempty c, fun p hp q hq => ?_, fun p hp => ?_⟩
    · rw [Finset.mem_singleton] at hp hq
      subst hp hq
      exact Or.inl le_rfl
    · rw [Finset.mem_singleton] at hp
      exact hp ▸ hc
  insert_mem σ hσ := by
    rw [mem_fullSub_orderComplex] at hσ ⊢
    obtain ⟨-, hch, hS⟩ := hσ
    refine ⟨Finset.insert_nonempty _ _, fun p hp q hq => ?_, fun p hp => ?_⟩
    · rw [Finset.mem_insert] at hp hq
      rcases hp with rfl | hp <;> rcases hq with rfl | hq
      · exact Or.inl le_rfl
      · exact (h q (hS q hq)).symm
      · exact h p (hS p hp)
      · exact hch p hp q hq
    · rw [Finset.mem_insert] at hp
      rcases hp with rfl | hp
      · exact hc
      · exact hS p hp

/-- `|P| ↪ |Q|` is a homotopy equivalence: there is a homotopy equivalence between the polyhedra
of `P` and `Q` whose forward map is the inclusion. -/
def InclusionHomotopyEquiv {ι : Type*} (P Q : PreAbstractSimplicialComplex ι) : Prop :=
  ∃ e : Poly P ≃ₕ Poly Q, IsInclusion e.toFun

theorem InclusionHomotopyEquiv.refl {ι : Type*} (P : PreAbstractSimplicialComplex ι) :
    InclusionHomotopyEquiv P P :=
  ⟨ContinuousMap.HomotopyEquiv.refl _, fun _ => rfl⟩

theorem InclusionHomotopyEquiv.trans {ι : Type*} {P Q R : PreAbstractSimplicialComplex ι}
    (h₁ : InclusionHomotopyEquiv P Q) (h₂ : InclusionHomotopyEquiv Q R) :
    InclusionHomotopyEquiv P R := by
  obtain ⟨e₁, he₁⟩ := h₁
  obtain ⟨e₂, he₂⟩ := h₂
  exact ⟨e₁.trans e₂, fun x => (he₂ _).trans (he₁ x)⟩

theorem InclusionHomotopyEquiv.of_eq {ι : Type*} {P Q : PreAbstractSimplicialComplex ι}
    (h : P = Q) : InclusionHomotopyEquiv P Q :=
  h ▸ InclusionHomotopyEquiv.refl P

/-- **Removing a point with contractible link** from the order complex of `S` (Lemma 3.1 of
arXiv:1005.0538): if the order complex of the points of `S` comparable with `x` (other than `x`)
is contractible, the inclusion of the order complex of `S ∖ {x}` into that of `S` is a homotopy
equivalence. -/
theorem inclusionHomotopyEquiv_fullSub_diff {S : Set X} {x : X} (hx : x ∈ S)
    [ContractibleSpace (Poly (fullSub (orderComplex X).toPreAbstractSimplicialComplex
      {y | y ∈ S ∧ (y < x ∨ x < y)}))] :
    InclusionHomotopyEquiv (fullSub (orderComplex X).toPreAbstractSimplicialComplex (S \ {x}))
      (fullSub (orderComplex X).toPreAbstractSimplicialComplex S) := by
  set P := fullSub (orderComplex X).toPreAbstractSimplicialComplex S
  have hv : ({x} : Finset X) ∈ P := by
    rw [mem_fullSub_orderComplex]
    refine ⟨Finset.singleton_nonempty x, fun p hp q hq => ?_, fun p hp => ?_⟩
    · rw [Finset.mem_singleton] at hp hq
      subst hp hq
      exact Or.inl le_rfl
    · rw [Finset.mem_singleton] at hp
      exact hp ▸ hx
  have : ContractibleSpace (Poly (link P {x})) :=
    (congrHomeomorph (link_fullSub_orderComplex hx)).contractibleSpace
  obtain ⟨e, he⟩ := exists_homotopyEquiv_deletion_of_contractible_link P hv
  exact ⟨(congrHomeomorph (deletion_fullSub _ S x).symm).toHomotopyEquiv.trans e,
    fun y => he _⟩

/-- **A join with a contractible order complex.** If every point of `S₁` lies below every point
of the finite set `S₂`, and the order complex of `S₁` is contractible, then so is the order complex
of `S₁ ∪ S₂` (which is the join of the two order complexes). The proof removes the points of `S₂`
from the top down. -/
theorem contractibleSpace_fullSub_union {S₁ : Set X} (S₂ : Finset X)
    (h : ∀ a ∈ S₁, ∀ b ∈ S₂, a < b)
    [hc : ContractibleSpace (Poly (fullSub (orderComplex X).toPreAbstractSimplicialComplex S₁))] :
    ContractibleSpace
      (Poly (fullSub (orderComplex X).toPreAbstractSimplicialComplex (S₁ ∪ ↑S₂))) := by
  induction S₂ using Finset.strongInduction with
  | H S₂ ih =>
  classical
  rcases S₂.eq_empty_or_nonempty with rfl | hne
  · exact (congrHomeomorph (by rw [Finset.coe_empty, Set.union_empty])).contractibleSpace
  obtain ⟨b, hb⟩ := Finset.exists_maximal hne
  have hbS₂ : b ∈ S₂ := hb.prop
  have hbS₁ : b ∉ S₁ := fun hb₁ => lt_irrefl b (h b hb₁ b hbS₂)
  -- The link of `b`: everything of `S₁` and the points of `S₂` below `b`.
  have hlink : {y | y ∈ S₁ ∪ ↑S₂ ∧ (y < b ∨ b < y)} = S₁ ∪ ↑(S₂.filter (· < b)) := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_union, Finset.mem_coe, Finset.mem_filter]
    constructor
    · rintro ⟨hy | hy, hlt | hlt⟩
      · exact Or.inl hy
      · exact Or.inl hy
      · exact Or.inr ⟨hy, hlt⟩
      · exact (lt_irrefl b (lt_of_lt_of_le hlt (hb.2 hy hlt.le))).elim
    · rintro (hy | ⟨hy, hlt⟩)
      · exact ⟨Or.inl hy, Or.inl (h y hy b hbS₂)⟩
      · exact ⟨Or.inr hy, Or.inl hlt⟩
  have hdel : (S₁ ∪ ↑S₂) \ {b} = S₁ ∪ ↑(S₂.erase b) := by
    ext y
    simp only [Set.mem_sdiff, Set.mem_union, Finset.mem_coe, Set.mem_singleton_iff,
      Finset.mem_erase]
    constructor
    · rintro ⟨hy | hy, hyb⟩
      · exact Or.inl hy
      · exact Or.inr ⟨hyb, hy⟩
    · rintro (hy | ⟨hyb, hy⟩)
      · exact ⟨Or.inl hy, fun hyb => hbS₁ (hyb ▸ hy)⟩
      · exact ⟨Or.inr hy, hyb⟩
  have h₁ : S₂.filter (· < b) ⊂ S₂ :=
    Finset.ssubset_iff_subset_ne.2 ⟨Finset.filter_subset _ _, fun heq => by
      have : b ∈ S₂.filter (· < b) := by rw [heq]; exact hbS₂
      exact lt_irrefl b (Finset.mem_filter.1 this).2⟩
  have h₂ : S₂.erase b ⊂ S₂ := Finset.erase_ssubset hbS₂
  have : ContractibleSpace (Poly (fullSub (orderComplex X).toPreAbstractSimplicialComplex
      {y | y ∈ S₁ ∪ ↑S₂ ∧ (y < b ∨ b < y)})) := by
    rw [hlink]
    exact ih _ h₁ fun a ha c hc' => h a ha c (Finset.mem_of_mem_filter c hc')
  have : ContractibleSpace (Poly (fullSub (orderComplex X).toPreAbstractSimplicialComplex
      ((S₁ ∪ ↑S₂) \ {b}))) := by
    rw [hdel]
    exact ih _ h₂ fun a ha c hc' => h a ha c (Finset.mem_of_mem_erase hc')
  obtain ⟨e, -⟩ := inclusionHomotopyEquiv_fullSub_diff (S := S₁ ∪ ↑S₂)
    (Or.inr (Finset.mem_coe.2 hbS₂))
  exact e.symm.contractibleSpace

end OrderComplex

/-! ### Relabeling order complexes along order embeddings -/

section Relabel

variable {X Y : Type*} [Preorder X] [Preorder Y] [DecidableEq Y]

/-- The image of the order complex of `X` under an order embedding `e : X ↪o Y` is the order
complex of the range of `e`. -/
theorem map_orderComplex_eq_fullSub (e : X ↪o Y) :
    (orderComplex X).toPreAbstractSimplicialComplex.map e =
      fullSub (orderComplex Y).toPreAbstractSimplicialComplex (Set.range e) := by
  classical
  refine SetLike.ext fun τ => ?_
  rw [mem_map_iff, mem_fullSub_orderComplex]
  constructor
  · rintro ⟨σ, hσ, rfl⟩
    rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
      mem_orderComplex_iff'] at hσ
    refine ⟨hσ.1.image _, fun p hp q hq => ?_, fun p hp => ?_⟩
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hp
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hq
      exact (hσ.2 a ha b hb).imp (fun h => e.monotone h) (fun h => e.monotone h)
    · obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hp
      exact ⟨a, rfl⟩
  · rintro ⟨hne, hch, hS⟩
    have hinj : Set.InjOn e (e ⁻¹' ↑τ) := e.injective.injOn
    refine ⟨τ.preimage e hinj, ?_, ?_⟩
    · rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex, mem_orderComplex_iff']
      refine ⟨?_, fun a ha b hb => ?_⟩
      · obtain ⟨p, hp⟩ := hne
        obtain ⟨a, rfl⟩ := hS p hp
        exact ⟨a, Finset.mem_preimage.2 hp⟩
      · rw [Finset.mem_preimage] at ha hb
        exact (hch _ ha _ hb).imp e.le_iff_le.1 e.le_iff_le.1
    · rw [Finset.image_preimage]
      exact Finset.filter_true_of_mem fun p hp => hS p hp

/-- The order complex of `X` is homeomorphic to the order complex of the image of an order
embedding `e : X ↪o Y`, a full subcomplex of the order complex of `Y`. -/
def orderComplexHomeomorph (e : X ↪o Y) :
    Realization (orderComplex X) ≃ₜ
      Poly (fullSub (orderComplex Y).toPreAbstractSimplicialComplex (Set.range e)) :=
  (realizationHomeomorph _).trans ((relabelHomeomorph _ e.toEmbedding).trans
    (congrHomeomorph (map_orderComplex_eq_fullSub e)))

/-- The barycentric coordinates of a point of `Poly (K.toPreAbstractSimplicialComplex)` coming
from the realization of `K` are those of the point. -/
theorem realizationHomeomorph_val {ι : Type*} (K : AbstractSimplicialComplex ι)
    (x : Realization K) :
    ((realizationHomeomorph K x : Poly K.toPreAbstractSimplicialComplex) :
      Realization (⊤ : AbstractSimplicialComplex ι)).1 = x.1 := by
  apply DFunLike.coe_injective
  simp only [realizationHomeomorph, polyHomeomorph, Homeomorph.trans_apply]
  exact PreAbstractSimplicialComplex.topRealizationHomeomorph_symm_val _ _ _

/-- `orderComplexHomeomorph` pushes the barycentric coordinates forward along `e`. -/
theorem orderComplexHomeomorph_val (e : X ↪o Y) (x : Realization (orderComplex X)) :
    ((orderComplexHomeomorph e x : Poly _) : Realization (⊤ : AbstractSimplicialComplex Y)).1 =
      Finsupp.mapDomain e x.1 := by
  change (relabelHomeomorph _ e.toEmbedding (realizationHomeomorph _ x)).1.1 = _
  refine (PreAbstractSimplicialComplex.relabelingHomeomorph_val _ _ _ _ _).trans ?_
  rw [realizationHomeomorph_val]
  rfl

end Relabel

/-! ### The non-Hausdorff mapping cylinder -/

section MappingCylinder

variable {P Q : Type*}

/-- The **non-Hausdorff mapping cylinder** `B(f)` of a monotone map `f : P →o Q`
(arXiv:1005.0538, proof of Theorem 1.1): the disjoint union `P ⊕ Q`, with the orders of `P` and
`Q`, and `x ≤ y` for `x ∈ P`, `y ∈ Q` when `f x ≤ y`. -/
def MappingCylinder [Preorder P] [Preorder Q] (_f : P →o Q) : Type _ := P ⊕ Q

namespace MappingCylinder

variable [PartialOrder P] [PartialOrder Q] {f : P →o Q}

/-- The order relation of the mapping cylinder. -/
protected def Le (f : P →o Q) : P ⊕ Q → P ⊕ Q → Prop
  | Sum.inl x, Sum.inl x' => x ≤ x'
  | Sum.inl x, Sum.inr y => f x ≤ y
  | Sum.inr _, Sum.inl _ => False
  | Sum.inr y, Sum.inr y' => y ≤ y'

theorem le_refl' (a : P ⊕ Q) : MappingCylinder.Le f a a := by
  rcases a with x | y
  exacts [le_refl x, le_refl y]

theorem le_trans' {a b c : P ⊕ Q} (h₁ : MappingCylinder.Le f a b)
    (h₂ : MappingCylinder.Le f b c) : MappingCylinder.Le f a c := by
  rcases a with x | y <;> rcases b with x' | y' <;> rcases c with x'' | y'' <;>
    simp only [MappingCylinder.Le] at h₁ h₂ ⊢
  · exact h₁.trans h₂
  · exact (f.monotone h₁).trans h₂
  · exact h₁.trans h₂
  · exact h₁.trans h₂

theorem le_antisymm' {a b : P ⊕ Q} (h₁ : MappingCylinder.Le f a b)
    (h₂ : MappingCylinder.Le f b a) : a = b := by
  rcases a with x | y <;> rcases b with x' | y' <;> simp only [MappingCylinder.Le] at h₁ h₂
  · exact congrArg Sum.inl (le_antisymm h₁ h₂)
  · exact congrArg Sum.inr (le_antisymm h₁ h₂)

instance : PartialOrder (MappingCylinder f) where
  le := MappingCylinder.Le f
  le_refl := le_refl'
  le_trans _ _ _ := le_trans'
  le_antisymm _ _ := le_antisymm'

instance [DecidableEq P] [DecidableEq Q] : DecidableEq (MappingCylinder f) :=
  inferInstanceAs (DecidableEq (P ⊕ Q))

instance [Finite P] [Finite Q] : Finite (MappingCylinder f) :=
  inferInstanceAs (Finite (P ⊕ Q))

/-- The inclusion of `P` into the mapping cylinder. -/
def inl (f : P →o Q) : P ↪o MappingCylinder f :=
  OrderEmbedding.ofMapLEIff (fun x => (Sum.inl x : P ⊕ Q)) fun _ _ => Iff.rfl

/-- The inclusion of `Q` into the mapping cylinder. -/
def inr (f : P →o Q) : Q ↪o MappingCylinder f :=
  OrderEmbedding.ofMapLEIff (fun y => (Sum.inr y : P ⊕ Q)) fun _ _ => Iff.rfl

theorem inl_le_inr {x : P} {y : Q} : inl f x ≤ inr f y ↔ f x ≤ y :=
  Iff.rfl

theorem not_inr_le_inl {x : P} {y : Q} : ¬ inr f y ≤ inl f x :=
  fun h => h

theorem inl_ne_inr {x : P} {y : Q} : inl f x ≠ inr f y :=
  Sum.inl_ne_inr

/-- Every point of the mapping cylinder comes from `P` or from `Q`. -/
theorem eq_inl_or_eq_inr (a : MappingCylinder f) : (∃ x, a = inl f x) ∨ ∃ y, a = inr f y := by
  rcases a with x | y
  · exact Or.inl ⟨x, rfl⟩
  · exact Or.inr ⟨y, rfl⟩

/-- `i ≤ j ∘ f` (arXiv:1005.0538, proof of Theorem 1.1). -/
theorem inl_le_inr_comp : (inl f : P →o MappingCylinder f) ≤ (inr f : Q →o _).comp f :=
  fun x => show f x ≤ f x from le_rfl

end MappingCylinder

end MappingCylinder

end TopComb.Nerve
