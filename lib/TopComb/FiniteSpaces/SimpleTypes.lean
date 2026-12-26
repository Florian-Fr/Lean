module

public import TopComb.FiniteSpaces.WeakPoints
public import TopComb.Nerve.SimpleFiber
public import TopComb.Simplicial.IteratedStellar

/-!
# Simple homotopy types of finite spaces

Two finite `T₀` spaces are *simply equivalent* if one is obtained from the other by a finite
sequence of removals and additions of weak points, up to homeomorphism. Finite `T₀` spaces are given
by finite posets, and homeomorphisms between them are isomorphisms of posets.

For a poset `X` let `K(X)` be the order complex, and for a simplicial complex `K` let `𝒳(K)` be the
poset of faces, `SetLike.Face K`.

* `TopComb.FiniteSpaces.SimplyEquivalent P Q`: the posets `P` and `Q` are simply equivalent.
* `TopComb.FiniteSpaces.simplyEquivalent_of_isDismantlable_fiber`: a *distinguished* map
  `f : P → Q`, one for which all `{x | f x ≤ y}` are contractible, makes `P` and `Q` simply
  equivalent. The proof uses the mapping cylinder, which collapses to both ends.
* `TopComb.FiniteSpaces.simplyEquivalent_face_orderComplex`: `X` and `𝒳(K(X))` are simply
  equivalent.
* `TopComb.FiniteSpaces.simplyEquivalent_iff_sameSimpleHomotopyType`: **`X` and `Y` are simply
  equivalent if and only if `K(X)` and `K(Y)` have the same simple homotopy type.**
* `TopComb.FiniteSpaces.sameSimpleHomotopyType_iff_simplyEquivalent_face`: **`K` and `L` have the
  same simple homotopy type if and only if `𝒳(K)` and `𝒳(L)` are simply equivalent.**
* `TopComb.FiniteSpaces.simplyEquivalent_of_homotopyEquiv`: homotopy equivalent finite `T₀` spaces
  are simply equivalent.

## References

* J. A. Barmak and E. G. Minian, *Simple homotopy types and finite spaces*, arXiv:math/0611158,
  Sections 3 and 4.
-/

@[expose] public section

open Set TauCeti.PreAbstractSimplicialComplex TauCeti.AbstractSimplicialComplex
  AbstractSimplicialComplex PreAbstractSimplicialComplex TopComb.Nerve TauCeti.SetLike
open scoped ContinuousMap

namespace TopComb.FiniteSpaces

universe u v

/-- Two posets are *simply equivalent* if they are joined by a finite sequence of isomorphisms and
of removals and additions of weak points (arXiv:math/0611158, Definition 3.4). A poset that is
simply equivalent to a finite poset is finite, see `SimplyEquivalent.finite_iff`. -/
inductive SimplyEquivalent : (P Q : Type u) → [PartialOrder P] → [PartialOrder Q] → Prop
  /-- Isomorphic posets are simply equivalent. -/
  | of_orderIso {P Q : Type u} [PartialOrder P] [PartialOrder Q] (e : P ≃o Q) :
      SimplyEquivalent P Q
  /-- The removal of a weak point. -/
  | of_isWeakPoint {P : Type u} [PartialOrder P] {x : P} (h : IsWeakPoint univ x) :
      SimplyEquivalent P {y : P // y ≠ x}
  /-- The relation is symmetric. -/
  | symm {P Q : Type u} [PartialOrder P] [PartialOrder Q] (h : SimplyEquivalent P Q) :
      SimplyEquivalent Q P
  /-- The relation is transitive. -/
  | trans {P Q R : Type u} [PartialOrder P] [PartialOrder Q] [PartialOrder R]
      (h : SimplyEquivalent P Q) (h' : SimplyEquivalent Q R) : SimplyEquivalent P R

section Basic

variable {P Q R : Type u} [PartialOrder P] [PartialOrder Q] [PartialOrder R]

theorem SimplyEquivalent.refl (P : Type u) [PartialOrder P] : SimplyEquivalent P P :=
  .of_orderIso (OrderIso.refl P)

/-- Posets that are simply equivalent to finite posets are finite. -/
theorem SimplyEquivalent.finite_iff (h : SimplyEquivalent P Q) : Finite P ↔ Finite Q := by
  induction h with
  | of_orderIso e => exact e.toEquiv.finite_iff
  | @of_isWeakPoint P _ x _ =>
    refine ⟨fun _ => inferInstance, fun h => ?_⟩
    have h' : ({y : P | y ≠ x}).Finite := h
    refine Set.finite_univ_iff.1 ((h'.insert x).subset fun y _ => ?_)
    by_cases hy : y = x
    · exact Or.inl hy
    · exact Or.inr hy
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'

/-- Two embeddings with the same range give isomorphic posets. -/
theorem nonempty_orderIso_of_range_eq {X : Type v} [PartialOrder X] (i : P ↪o X) (j : Q ↪o X)
    (h : range i = range j) : Nonempty (P ≃o Q) :=
  ⟨(i.orderIso.trans (Set.orderIsoOfEq _ _ h)).trans j.orderIso.symm⟩

/-- The removal of a weak point, for posets that are embedded in a poset `X`. -/
theorem simplyEquivalent_of_isWeakPoint_range {X : Type v} [PartialOrder X] (i : P ↪o X)
    (j : Q ↪o X) {x : X} (hx : IsWeakPoint (range i) x) (h : range j = range i \ {x}) :
    SimplyEquivalent P Q := by
  obtain ⟨p, rfl⟩ := hx.mem
  rw [← image_univ, isWeakPoint_image] at hx
  obtain ⟨e⟩ := nonempty_orderIso_of_range_eq ((OrderEmbedding.subtype (· ≠ p)).trans i) j <| by
    rw [h]
    ext y
    constructor
    · rintro ⟨q, rfl⟩
      exact ⟨⟨q, rfl⟩, fun e => q.2 (i.injective e)⟩
    · rintro ⟨⟨q, rfl⟩, hq⟩
      exact ⟨⟨q, fun e => hq (congrArg i e)⟩, rfl⟩
  exact (SimplyEquivalent.of_isWeakPoint hx).trans (.of_orderIso e)

/-- A collapse of subsets of a poset `X` gives simply equivalent posets. -/
theorem WeakCollapsesTo.simplyEquivalent {X : Type v} [PartialOrder X] {S T : Set X}
    (h : WeakCollapsesTo S T) (i : P ↪o X) (j : Q ↪o X) (hi : range i = S) (hj : range j = T) :
    SimplyEquivalent P Q := by
  subst hi
  induction h generalizing Q with
  | refl =>
    obtain ⟨e⟩ := nonempty_orderIso_of_range_eq i j hj.symm
    exact .of_orderIso e
  | @tail A B h hstep ih =>
    obtain ⟨x, hx, rfl⟩ := hstep
    let k : {p : P // i p ∈ A} ↪o X := (OrderEmbedding.subtype _).trans i
    have hk : range k = A := by
      ext y
      constructor
      · rintro ⟨p, rfl⟩
        exact p.2
      · intro hy
        obtain ⟨p, rfl⟩ := WeakCollapsesTo.subset h hy
        exact ⟨⟨p, hy⟩, rfl⟩
    exact (ih k hk).trans (simplyEquivalent_of_isWeakPoint_range k j (hk.symm ▸ hx) (hk.symm ▸ hj))

/-- **Homotopy equivalent finite `T₀` spaces are simply equivalent** (arXiv:math/0611158,
Section 3). -/
theorem simplyEquivalent_of_homotopyEquiv [TopologicalSpace P] [Topology.IsLowerSet P]
    [TopologicalSpace Q] [Topology.IsLowerSet Q] [Finite P] [Finite Q] (e : P ≃ₕ Q) :
    SimplyEquivalent P Q := by
  obtain ⟨A, hA⟩ := exists_isCore (toFinite (univ : Set P))
  obtain ⟨B, hB⟩ := exists_isCore (toFinite (univ : Set Q))
  obtain ⟨f⟩ := (nonempty_homotopyEquiv_iff_orderIso_core hA hB).1 ⟨e⟩
  have h : ∀ {R : Type u} [PartialOrder R] [Finite R] {C : Set R}, IsCore univ C →
      SimplyEquivalent R C := fun {R} _ _ C hC =>
    (hC.strongCollapsesTo.weakCollapsesTo (toFinite _)).simplyEquivalent
      (OrderIso.refl R).toOrderEmbedding (OrderEmbedding.subtype (· ∈ C)) (by simp) (by simp)
  exact ((h hA).trans (.of_orderIso f)).trans (h hB).symm

end Basic

/-! ### Distinguished maps -/

section Distinguished

open MappingCylinder

variable {P : Type u} {Q : Type v} [PartialOrder P] [PartialOrder Q]

/-- The points of the source can be removed from the mapping cylinder, from the top to the bottom;
each of them is an up beat point when it is removed. -/
theorem strongCollapsesTo_range_inr_union (f : P →o Q) (A : Finset P) :
    StrongCollapsesTo (range (inr f) ∪ inl f '' ↑A) (range (inr f)) := by
  classical
  induction A using Finset.strongInduction with
  | H A ih =>
    rcases A.eq_empty_or_nonempty with rfl | hne
    · simpa using StrongCollapsesTo.refl _
    obtain ⟨x, hx, hmax⟩ := A.exists_maximal hne
    have hbeat : IsBeatPoint (range (inr f) ∪ inl f '' ↑A) (inl f x) := by
      refine Or.inr ⟨Or.inr ⟨x, hx, rfl⟩, inr f (f x), ⟨Or.inl ⟨_, rfl⟩, inl_lt_inr.2 le_rfl⟩, ?_⟩
      rintro _ ⟨⟨y, rfl⟩ | ⟨x', hx', rfl⟩, h⟩
      · exact (inr f).le_iff_le.2 (inl_lt_inr.1 h)
      · have hlt := (inl f).lt_iff_lt.1 h
        exact (hlt.not_ge (hmax hx' hlt.le)).elim
    refine (StrongCollapsesTo.single hbeat).trans ?_
    convert ih _ (Finset.erase_ssubset hx) using 1
    ext t
    rcases eq_inl_or_eq_inr t with ⟨x', rfl⟩ | ⟨y, rfl⟩
    · simp [inl_ne_inr.symm, and_comm]
    · simp [inl_ne_inr.symm]

/-- If all fibers `{x | f x ≤ y}` are contractible, the points of the target can be removed from the
mapping cylinder, from the bottom to the top; each of them is a weak point when it is removed. -/
theorem weakCollapsesTo_range_inl_union {f : P →o Q} (hf : ∀ y, IsDismantlable {x | f x ≤ y})
    (A : Finset Q) : WeakCollapsesTo (range (inl f) ∪ inr f '' ↑A) (range (inl f)) := by
  classical
  induction A using Finset.strongInduction with
  | H A ih =>
    rcases A.eq_empty_or_nonempty with rfl | hne
    · simpa using WeakCollapsesTo.refl _
    obtain ⟨y, hy, hmin⟩ := A.exists_minimal hne
    have hweak : IsWeakPoint (range (inl f) ∪ inr f '' ↑A) (inr f y) := by
      refine Or.inl ⟨Or.inr ⟨y, hy, rfl⟩, ?_⟩
      have hset : {t | t ∈ range (inl f) ∪ inr f '' ↑A ∧ t < inr f y} =
          inl f '' {x | f x ≤ y} := by
        ext t
        constructor
        · rintro ⟨⟨x, rfl⟩ | ⟨y', hy', rfl⟩, h⟩
          · exact ⟨x, inl_lt_inr.1 h, rfl⟩
          · have hlt := (inr f).lt_iff_lt.1 h
            exact (hlt.not_ge (hmin hy' hlt.le)).elim
        · rintro ⟨x, hx, rfl⟩
          exact ⟨Or.inl ⟨x, rfl⟩, inl_lt_inr.2 hx⟩
      rw [hset, isDismantlable_image]
      exact hf y
    refine (WeakCollapsesTo.single hweak).trans ?_
    rw [range_inl_union_image_inr_diff]
    exact ih _ (Finset.erase_ssubset hy)

/-- **Distinguished maps are simple equivalences**: if `f : P → Q` is an order-preserving map of
finite posets such that all `{x | f x ≤ y}` are contractible, then `P` and `Q` are simply equivalent
(compare arXiv:math/0611158, Section 4). -/
theorem simplyEquivalent_of_isDismantlable_fiber {P Q : Type u} [PartialOrder P] [PartialOrder Q]
    [Finite P] [Finite Q] (f : P →o Q) (hf : ∀ y, IsDismantlable {x | f x ≤ y}) :
    SimplyEquivalent P Q := by
  have := Fintype.ofFinite P
  have := Fintype.ofFinite Q
  have h1 := weakCollapsesTo_range_inl_union hf Finset.univ
  have h2 := (strongCollapsesTo_range_inr_union f Finset.univ).weakCollapsesTo (toFinite _)
  have e1 : range (inl f) ∪ inr f '' ↑(Finset.univ : Finset Q) = univ := by
    ext t
    rcases eq_inl_or_eq_inr t with ⟨x, rfl⟩ | ⟨y, rfl⟩ <;> simp
  have e2 : range (inr f) ∪ inl f '' ↑(Finset.univ : Finset P) = univ := by
    ext t
    rcases eq_inl_or_eq_inr t with ⟨x, rfl⟩ | ⟨y, rfl⟩ <;> simp
  rw [e1] at h1
  rw [e2] at h2
  exact ((h1.simplyEquivalent (OrderIso.refl _).toOrderEmbedding (inl f) (by simp) rfl).symm).trans
    (h2.simplyEquivalent (OrderIso.refl _).toOrderEmbedding (inr f) (by simp) rfl)

end Distinguished

/-! ### The barycentric subdivision of a finite space -/

section Subdivision

variable {X : Type u} [PartialOrder X]

/-- A face of the order complex has a largest element. -/
theorem exists_isGreatest_face (σ : Face (orderComplex X).toPreAbstractSimplicialComplex) :
    ∃ x, IsGreatest (σ.1 : Set X) x := by
  obtain ⟨hne, hch⟩ := mem_orderComplex_iff.1 σ.2
  exact hch.exists_isGreatest σ.1.finite_toSet hne

variable (X) in
/-- The map `𝒳(K(X)) → X` that sends a chain to its largest element. -/
noncomputable def chainMaxHom : Face (orderComplex X).toPreAbstractSimplicialComplex →o X where
  toFun σ := (exists_isGreatest_face σ).choose
  monotone' σ τ h := (exists_isGreatest_face τ).choose_spec.2
    (h (exists_isGreatest_face σ).choose_spec.1)

theorem isGreatest_chainMaxHom (σ : Face (orderComplex X).toPreAbstractSimplicialComplex) :
    IsGreatest (σ.1 : Set X) (chainMaxHom X σ) := (exists_isGreatest_face σ).choose_spec

/-- The set of the chains whose largest element is at most `y` is contractible. -/
theorem isDismantlable_chainMaxHom_le [Finite X] (y : X) :
    IsDismantlable {σ | chainMaxHom X σ ≤ y} := by
  classical
  have hins : ∀ σ, chainMaxHom X σ ≤ y →
      insert y σ.1 ∈ (orderComplex X).toPreAbstractSimplicialComplex := fun σ hσ => by
    refine mem_orderComplex_iff.2 ⟨Finset.insert_nonempty _ _, ?_⟩
    rw [Finset.coe_insert]
    exact (mem_orderComplex_iff.1 σ.2).2.insert fun z hz _ =>
      Or.inr (((isGreatest_chainMaxHom σ).2 hz).trans hσ)
  have hy : ({y} : Finset X) ∈ (orderComplex X).toPreAbstractSimplicialComplex :=
    mem_orderComplex_iff.2 ⟨Finset.singleton_nonempty y, by simp⟩
  let ψ : Face (orderComplex X).toPreAbstractSimplicialComplex →
      Face (orderComplex X).toPreAbstractSimplicialComplex :=
    fun σ => if hσ : chainMaxHom X σ ≤ y then ⟨insert y σ.1, hins σ hσ⟩ else σ
  have hψ : ∀ σ, chainMaxHom X σ ≤ y → (ψ σ).1 = insert y σ.1 := fun σ hσ => by
    simp only [ψ, hσ, dite_true]
  refine isDismantlable_of_increasing (toFinite _) (ψ := ψ) (c := ⟨{y}, hy⟩)
    (fun σ hσ τ hτ h => ?_) (fun σ hσ => ?_) (fun σ hσ => ?_) ?_ fun σ hσ => ?_
  · change (ψ σ).1 ⊆ (ψ τ).1
    rw [hψ σ hσ, hψ τ hτ]
    exact Finset.insert_subset_insert y h
  · have h := (isGreatest_chainMaxHom (ψ σ)).1
    rw [Finset.mem_coe, hψ σ hσ, Finset.mem_insert] at h
    exact h.elim le_of_eq fun h => ((isGreatest_chainMaxHom σ).2 h).trans hσ
  · change σ.1 ⊆ (ψ σ).1
    rw [hψ σ hσ]
    exact Finset.subset_insert y σ.1
  · exact (Finset.mem_singleton.1 (isGreatest_chainMaxHom ⟨{y}, hy⟩).1).le
  · change {y} ⊆ (ψ σ).1
    rw [hψ σ hσ]
    exact Finset.singleton_subset_iff.2 (Finset.mem_insert_self y σ.1)

/-- **A finite `T₀` space `X` and its barycentric subdivision `𝒳(K(X))` are simply equivalent**
(arXiv:math/0611158, Proposition 3.7). -/
theorem simplyEquivalent_face_orderComplex (X : Type u) [PartialOrder X] [Finite X] :
    SimplyEquivalent (Face (orderComplex X).toPreAbstractSimplicialComplex) X :=
  simplyEquivalent_of_isDismantlable_fiber (chainMaxHom X) isDismantlable_chainMaxHom_le

end Subdivision

/-! ### Comparison with simplicial complexes -/

section Comparison

/-- **Simply equivalent finite spaces have order complexes of the same simple homotopy type.** -/
theorem SimplyEquivalent.sameSimpleHomotopyType {P Q : Type u} [PartialOrder P] [PartialOrder Q]
    [Finite P] (h : SimplyEquivalent P Q) :
    SameSimpleHomotopyType (orderComplex P).toPreAbstractSimplicialComplex
      (orderComplex Q).toPreAbstractSimplicialComplex := by
  have key : Finite P → SameSimpleHomotopyType (orderComplex P).toPreAbstractSimplicialComplex
      (orderComplex Q).toPreAbstractSimplicialComplex := by
    induction h with
    | of_orderIso e => exact fun _ => sameSimpleHomotopyType_orderComplex_of_orderIso e
    | @of_isWeakPoint P _ x hx =>
      intro _
      have h1 := hx.neReducesTo (toFinite _)
      have h2 := WeakCollapsesTo.collapsesTo (.single hx) (toFinite _)
      rw [fullSub_univ] at h2
      have hset : (univ \ {x} : Set P) = {y | y ≠ x} := by
        ext y
        simp
      rw [hset] at h2
      exact (SameSimpleHomotopyType.of_collapsesTo finite_faces_orderComplex h2).trans
        (sameSimpleHomotopyType_orderComplex_fullSub (toFinite _)).symm
    | symm h ih => exact fun hQ => (ih (h.finite_iff.2 hQ)).symm
    | trans h _ ih ih' => exact fun hP => (ih hP).trans (ih' (h.finite_iff.1 hP))
  exact key ‹_›

/-- A copy of `𝒳(K)` in the finite subsets of another vertex set. -/
theorem exists_faceEmbedding {α : Type u} {β : Type v} [DecidableEq β]
    (K : PreAbstractSimplicialComplex α) {f : α → β}
    (hf : InjOn f {x | ({x} : Finset α) ∈ K}) :
    ∃ i : Face K ↪o Finset β, range i = (K.map f).faces := by
  have hvert : ∀ σ : Face K, ∀ x ∈ σ.1, ({x} : Finset α) ∈ K := fun σ x hx =>
    (K.isRelLowerSet_faces σ.2).2 (Finset.singleton_subset_iff.2 hx) (Finset.singleton_nonempty x)
  refine ⟨OrderEmbedding.ofMapLEIff (fun σ => σ.1.image f) fun σ τ => ?_, ?_⟩
  · refine ⟨fun h x hx => ?_, fun h => Finset.image_subset_image h⟩
    obtain ⟨y, hy, hxy⟩ := Finset.mem_image.1 (h (Finset.mem_image_of_mem f hx))
    exact hf (hvert τ y hy) (hvert σ x hx) hxy ▸ hy
  · ext ρ
    rw [faces_map]
    constructor
    · rintro ⟨σ, rfl⟩
      exact ⟨σ.1, σ.2, rfl⟩
    · rintro ⟨σ, hσ, rfl⟩
      exact ⟨⟨σ, hσ⟩, rfl⟩

/-- Formal deformations give simply equivalent spaces of faces. -/
theorem simplyEquivalent_of_formalDeformation {α : Type v} {K L : PreAbstractSimplicialComplex α}
    (h : FormalDeformation K L) {P Q : Type (max u v)} [PartialOrder P] [PartialOrder Q]
    (i : P ↪o Finset α) (j : Q ↪o Finset α) (hi : range i = K.faces) (hj : range j = L.faces) :
    SimplyEquivalent P Q := by
  induction h generalizing Q with
  | refl =>
    obtain ⟨e⟩ := nonempty_orderIso_of_range_eq i j (hi.trans hj.symm)
    exact .of_orderIso e
  | @tail M L _ hstep ih =>
    let k : ULift.{u} M.faces ↪o Finset α :=
      OrderEmbedding.ofMapLEIff (fun σ => σ.down.1) fun _ _ => Iff.rfl
    have hk : range k = M.faces := by
      ext σ
      exact ⟨fun ⟨τ, hτ⟩ => hτ ▸ τ.down.2, fun hσ => ⟨⟨⟨σ, hσ⟩⟩, rfl⟩⟩
    refine (ih k hk).trans ?_
    rcases hstep with h | h
    · exact (weakCollapsesTo_faces_of_elementaryCollapsesTo h).simplyEquivalent k j hk hj
    · exact ((weakCollapsesTo_faces_of_elementaryCollapsesTo h).simplyEquivalent j k hj hk).symm

variable {α β : Type u} {K : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β}

/-- **Complexes of the same simple homotopy type have simply equivalent spaces of faces.** -/
theorem simplyEquivalent_face_of_sameSimpleHomotopyType (h : SameSimpleHomotopyType K L) :
    SimplyEquivalent (Face K) (Face L) := by
  obtain ⟨-, -, f, g, hf, hg, h⟩ := h
  obtain ⟨i, hi⟩ := exists_faceEmbedding K hf
  obtain ⟨j, hj⟩ := exists_faceEmbedding L hg
  exact simplyEquivalent_of_formalDeformation h i j hi hj

/-- **The first main theorem of Barmak and Minian for finite spaces** (arXiv:math/0611158,
Theorem 3.9 (a)). Finite `T₀` spaces `X` and `Y` are simply equivalent if and only if their order
complexes have the same simple homotopy type. -/
theorem simplyEquivalent_iff_sameSimpleHomotopyType {X Y : Type u} [PartialOrder X] [PartialOrder Y]
    [Finite X] [Finite Y] : SimplyEquivalent X Y ↔
      SameSimpleHomotopyType (orderComplex X).toPreAbstractSimplicialComplex
        (orderComplex Y).toPreAbstractSimplicialComplex :=
  ⟨SimplyEquivalent.sameSimpleHomotopyType, fun h =>
    ((simplyEquivalent_face_orderComplex X).symm.trans
      (simplyEquivalent_face_of_sameSimpleHomotopyType h)).trans
        (simplyEquivalent_face_orderComplex Y)⟩

/-- **The first main theorem of Barmak and Minian for complexes** (arXiv:math/0611158,
Theorem 3.9 (b)). Finite simplicial complexes `K` and `L` have the same simple homotopy type if and
only if the finite spaces `𝒳(K)` and `𝒳(L)` of their faces are simply equivalent. -/
theorem sameSimpleHomotopyType_iff_simplyEquivalent_face (hK : K.faces.Finite)
    (hL : L.faces.Finite) :
    SameSimpleHomotopyType K L ↔ SimplyEquivalent (Face K) (Face L) := by
  classical
  refine ⟨simplyEquivalent_face_of_sameSimpleHomotopyType, fun h => ?_⟩
  have := finite_face hK
  exact ((sameSimpleHomotopyType_barycentricSubdivision hK).trans h.sameSimpleHomotopyType).trans
    (sameSimpleHomotopyType_barycentricSubdivision hL).symm

/-- Simply equivalent finite spaces have homotopy equivalent order complexes. -/
theorem SimplyEquivalent.nonempty_homotopyEquiv {P Q : Type u} [PartialOrder P] [PartialOrder Q]
    [Finite P] (h : SimplyEquivalent P Q) :
    Nonempty (Poly (orderComplex P).toPreAbstractSimplicialComplex ≃ₕ
      Poly (orderComplex Q).toPreAbstractSimplicialComplex) :=
  h.sameSimpleHomotopyType.nonempty_homotopyEquiv

/-- **A collapse of finite spaces induces a collapse of the barycentric subdivisions**
(arXiv:math/0611158, Corollary 3.12). -/
theorem WeakCollapsesTo.faces_fullSub {X : Type*} [PartialOrder X] {S T : Set X}
    (h : WeakCollapsesTo S T) (hS : S.Finite) :
    WeakCollapsesTo (fullSub (orderComplex X).toPreAbstractSimplicialComplex S).faces
      (fullSub (orderComplex X).toPreAbstractSimplicialComplex T).faces :=
  weakCollapsesTo_faces_of_collapsesTo (h.collapsesTo hS)

end Comparison

end TopComb.FiniteSpaces
