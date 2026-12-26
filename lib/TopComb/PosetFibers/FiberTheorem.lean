module

public import TopComb.PosetFibers.JoinHomotopy

/-!
# The poset fiber theorem of Björner, Wachs and Welker

Let `f : P → Q` be a monotone map of finite posets. For `q ∈ Q` let `f⁻¹(Q_{≤ q})` be the set of all
`p` with `f p ≤ q`, and let `f⁻¹(Q_{< q})` be the set of all `p` with `f p < q`. If for every `q`
the inclusion of the order complex of `f⁻¹(Q_{< q})` into that of `f⁻¹(Q_{≤ q})` is null-homotopic,
then `Δ(P)` is homotopy equivalent to `Δ(Q)` with the complexes `Δ(f⁻¹(Q_{≤ q})) * Δ(Q_{> q})`
attached at the vertices `q` of `Δ(Q)`.

* `TopComb.fiberJoin f q`: the complex `Δ(f⁻¹(Q_{≤ q})) * Δ(Q_{> q})`.
* `TopComb.nonempty_homotopyEquiv_attachComplex_fiberJoin`: the theorem.

The proof passes through the non-Hausdorff mapping cylinder `P ∪ Q` of `f` and replaces, for the
elements `q` of `Q` from the top down, the fiber of `q` by the element `q`. In one such step the
elements in `f⁻¹(q)` are contained in the subcomplex `Δ(f⁻¹(Q_{≤ q}) ∪ Q_{> q})`, which is
exchanged for the cone with apex `q` over `Δ(f⁻¹(Q_{< q}) ∪ Q_{> q})`.

## References

* A. Björner, M. L. Wachs, V. Welker, *Poset fiber theorems*, Trans. Amer. Math. Soc. 357 (2005),
  1877–1899.
* M. L. Wachs, *Poset topology: tools and applications*, arXiv:math/0602226, the section "General
  poset fiber theorems".
-/

@[expose] public section

noncomputable section

open AbstractSimplicialComplex PreAbstractSimplicialComplex TauCeti
  TauCeti.AbstractSimplicialComplex TopComb.Nerve
open scoped ContinuousMap

universe u

namespace TopComb

/-- The order complex of a subset. -/
local notation "Δ[" S "]" => fullSub (AbstractSimplicialComplex.toPreAbstractSimplicialComplex
  (orderComplex _)) S

/-- The image of the order complex of a subset under an order embedding. -/
theorem map_fullSub_orderComplex_image {X Y : Type*} [Preorder X] [Preorder Y] [DecidableEq Y]
    (e : X ↪o Y) (S : Set X) : (Δ[S]).map e = Δ[e '' S] := by
  classical
  refine SetLike.ext fun τ => ?_
  rw [mem_map_iff, mem_fullSub_orderComplex]
  constructor
  · rintro ⟨σ, hσ, rfl⟩
    obtain ⟨hne, hch, hS⟩ := mem_fullSub_orderComplex.1 hσ
    refine ⟨hne.image _, fun p hp q hq => ?_, fun p hp => ?_⟩
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hp
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hq
      exact (hch a ha b hb).imp (fun h => e.monotone h) fun h => e.monotone h
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hp
      exact ⟨a, hS a ha, rfl⟩
  · rintro ⟨hne, hch, hS⟩
    have hτ : (τ.preimage e e.injective.injOn).image e = τ := by
      rw [Finset.image_preimage]
      exact Finset.filter_true_of_mem fun p hp => (hS p hp).imp fun _ h => h.2
    refine ⟨τ.preimage e e.injective.injOn, mem_fullSub_orderComplex.2 ⟨?_, ?_, ?_⟩, hτ⟩
    · rw [← hτ] at hne
      exact Finset.image_nonempty.1 hne
    · intro a ha b hb
      rw [Finset.mem_preimage] at ha hb
      exact (hch _ ha _ hb).imp e.le_iff_le.1 e.le_iff_le.1
    · intro a ha
      obtain ⟨b, hb, h⟩ := hS _ (Finset.mem_preimage.1 ha)
      exact e.injective h ▸ hb

theorem singleton_mem_fullSub_orderComplex {X : Type*} [Preorder X] {S : Set X} {x : X} :
    ({x} : Finset X) ∈ Δ[S] ↔ x ∈ S := by
  rw [mem_fullSub_orderComplex]
  simp

theorem fullSub_inf_fullSub {ι : Type*} (P : PreAbstractSimplicialComplex ι) (S T : Set ι) :
    fullSub P S ⊓ fullSub P T = fullSub P (S ∩ T) := by
  refine SetLike.ext fun s => ?_
  rw [mem_inf, mem_fullSub, mem_fullSub, mem_fullSub, Set.subset_inter_iff]
  tauto

/-- The order complex of a union of two sets such that every chain is contained in one of them. -/
theorem fullSub_orderComplex_sup {X : Type*} [Preorder X] {S T : Set X}
    (h : ∀ x ∈ S, x ∉ T → ∀ y ∈ T, y ∉ S → ¬ x ≤ y ∧ ¬ y ≤ x) :
    Δ[S] ⊔ Δ[T] = Δ[S ∪ T] := by
  refine le_antisymm (sup_le (fullSub_mono _ Set.subset_union_left)
    (fullSub_mono _ Set.subset_union_right)) fun σ hσ => ?_
  obtain ⟨hne, hch, hST⟩ := mem_fullSub_orderComplex.1 hσ
  by_cases hS : ∀ p ∈ σ, p ∈ S
  · exact Or.inl (mem_fullSub_orderComplex.2 ⟨hne, hch, hS⟩)
  · refine Or.inr (mem_fullSub_orderComplex.2 ⟨hne, hch, fun x hx => ?_⟩)
    by_contra hxT
    simp only [not_forall] at hS
    obtain ⟨y, hy, hyS⟩ := hS
    have := h x ((hST x hx).resolve_right hxT) hxT y ((hST y hy).resolve_left hyS) hyS
    exact (hch x hx y hy).elim this.1 this.2

section Fiber

variable {P Q : Type u} [PartialOrder P] [PartialOrder Q]

/-- The join `Δ(f⁻¹(Q_{≤ q})) * Δ(Q_{> q})`, a complex on the disjoint union of `P` and `Q`. -/
def fiberJoin (f : P → Q) (q : Q) : PreAbstractSimplicialComplex (P ⊕ Q) :=
  (Δ[{p | f p ≤ q}]).join Δ[Set.Ioi q]

omit [PartialOrder P] in
theorem fiber_lt_subset (f : P → Q) (q : Q) : {p | f p < q} ⊆ {p | f p ≤ q} :=
  fun _ hp => le_of_lt hp

/-- The inclusion of `Δ(f⁻¹(Q_{< q}))` into `Δ(f⁻¹(Q_{≤ q}))`. -/
def strictFiberInclusion (f : P → Q) (q : Q) : C(Poly Δ[{p | f p < q}], Poly Δ[{p | f p ≤ q}]) :=
  polyInclusion (fullSub_mono _ (fiber_lt_subset f q))

/-- The vertex of `Δ(f⁻¹(Q_{≤ q}))` of an element `p` with `f p ≤ q`. -/
def fiberVertex {f : P → Q} {p : P} {q : Q} (hp : f p ≤ q) : Poly Δ[{p | f p ≤ q}] :=
  polyVertex (singleton_mem_fullSub_orderComplex.2 (show p ∈ {p | f p ≤ q} from hp))

open Nerve.MappingCylinder

/-- The subset of the mapping cylinder of `f` that consists of the elements of `P` with image
outside of `U` and of the elements of `U`. -/
def cylinderStage (f : P →o Q) (U : Set Q) : Set (Nerve.MappingCylinder f) :=
  inl f '' {p | f p ∉ U} ∪ inr f '' U

theorem inl_mem_cylinderStage {f : P →o Q} {U : Set Q} {p : P} :
    inl f p ∈ cylinderStage f U ↔ f p ∉ U := by
  constructor
  · rintro (⟨x, hx, h⟩ | ⟨y, -, h⟩)
    · exact (inl f).injective h ▸ hx
    · exact (inl_ne_inr h.symm).elim
  · exact fun h => Or.inl ⟨p, h, rfl⟩

theorem inr_mem_cylinderStage {f : P →o Q} {U : Set Q} {q : Q} :
    inr f q ∈ cylinderStage f U ↔ q ∈ U := by
  constructor
  · rintro (⟨x, -, h⟩ | ⟨y, hy, h⟩)
    · exact (inl_ne_inr h).elim
    · exact (inr f).injective h ▸ hy
  · exact fun h => Or.inr ⟨q, h, rfl⟩

variable [DecidableEq P] [DecidableEq Q]

/-- In the mapping cylinder, the join is the order complex of `f⁻¹(Q_{≤ q}) ∪ Q_{> q}`. -/
theorem map_fiberJoin (f : P →o Q) (q : Q) :
    (fiberJoin f q).map (Sum.elim (inl f) (inr f)) =
      Δ[inl f '' {p | f p ≤ q} ∪ inr f '' Set.Ioi q] := by
  classical
  refine SetLike.ext fun τ => ?_
  rw [mem_map_iff, mem_fullSub_orderComplex]
  constructor
  · rintro ⟨σ, hσ, rfl⟩
    obtain ⟨hne, hl, hr⟩ := mem_join_iff.1 hσ
    have hl' : ∀ a, Sum.inl a ∈ σ → f a ≤ q ∧ ∀ a', Sum.inl a' ∈ σ → a ≤ a' ∨ a' ≤ a := by
      intro a ha
      have ha' := Finset.mem_toLeft.2 ha
      rcases hl with hl | hl
      · simp [hl] at ha'
      · obtain ⟨-, h₁, h₂⟩ := mem_fullSub_orderComplex.1 hl
        exact ⟨h₂ a ha', fun b hb => h₁ a ha' b (Finset.mem_toLeft.2 hb)⟩
    have hr' : ∀ a, Sum.inr a ∈ σ → q < a ∧ ∀ a', Sum.inr a' ∈ σ → a ≤ a' ∨ a' ≤ a := by
      intro a ha
      have ha' := Finset.mem_toRight.2 ha
      rcases hr with hr | hr
      · simp [hr] at ha'
      · obtain ⟨-, h₁, h₂⟩ := mem_fullSub_orderComplex.1 hr
        exact ⟨h₂ a ha', fun b hb => h₁ a ha' b (Finset.mem_toRight.2 hb)⟩
    refine ⟨hne.image _, fun x hx y hy => ?_, fun x hx => ?_⟩
    · obtain ⟨x, hx', rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨y, hy', rfl⟩ := Finset.mem_image.1 hy
      rcases x with x | x <;> rcases y with y | y
      · exact ((hl' x hx').2 y hy').imp (fun h => (inl f).monotone h) fun h => (inl f).monotone h
      · exact Or.inl (inl_le_inr.2 ((hl' x hx').1.trans (hr' y hy').1.le))
      · exact Or.inr (inl_le_inr.2 ((hl' y hy').1.trans (hr' x hx').1.le))
      · exact ((hr' x hx').2 y hy').imp (fun h => (inr f).monotone h) fun h => (inr f).monotone h
    · obtain ⟨x, hx', rfl⟩ := Finset.mem_image.1 hx
      rcases x with x | x
      · exact Or.inl ⟨x, (hl' x hx').1, rfl⟩
      · exact Or.inr ⟨x, (hr' x hx').1, rfl⟩
  · rintro ⟨hne, hch, hS⟩
    have hinj : Function.Injective (Sum.elim (inl f) (inr f) : P ⊕ Q → Nerve.MappingCylinder f) :=
      (inl f).injective.sumElim (inr f).injective fun _ _ => inl_ne_inr
    have hτ : (τ.preimage (Sum.elim (inl f) (inr f)) hinj.injOn).image
        (Sum.elim (inl f) (inr f)) = τ := by
      rw [Finset.image_preimage]
      refine Finset.filter_true_of_mem fun p _ => ?_
      rcases eq_inl_or_eq_inr p with ⟨x, rfl⟩ | ⟨x, rfl⟩
      exacts [⟨Sum.inl x, rfl⟩, ⟨Sum.inr x, rfl⟩]
    refine ⟨τ.preimage _ hinj.injOn, mem_join_iff.2 ⟨?_, ?_, ?_⟩, hτ⟩
    · rw [← hτ] at hne
      exact Finset.image_nonempty.1 hne
    · refine (Finset.eq_empty_or_nonempty _).imp id fun hne' =>
        mem_fullSub_orderComplex.2 ⟨hne', fun a ha b hb => ?_, fun a ha => ?_⟩
      · rw [Finset.mem_toLeft, Finset.mem_preimage] at ha hb
        exact (hch _ ha _ hb).imp (inl f).le_iff_le.1 (inl f).le_iff_le.1
      · rw [Finset.mem_toLeft, Finset.mem_preimage] at ha
        rcases hS _ ha with ⟨b, hb, h⟩ | ⟨b, hb, h⟩
        · exact (inl f).injective h ▸ hb
        · exact (inl_ne_inr h.symm).elim
    · refine (Finset.eq_empty_or_nonempty _).imp id fun hne' =>
        mem_fullSub_orderComplex.2 ⟨hne', fun a ha b hb => ?_, fun a ha => ?_⟩
      · rw [Finset.mem_toRight, Finset.mem_preimage] at ha hb
        exact (hch _ ha _ hb).imp (inr f).le_iff_le.1 (inr f).le_iff_le.1
      · rw [Finset.mem_toRight, Finset.mem_preimage] at ha
        rcases hS _ ha with ⟨b, hb, h⟩ | ⟨b, hb, h⟩
        · exact (inl_ne_inr h).elim
        · exact (inr f).injective h ▸ hb

omit [DecidableEq P] [DecidableEq Q] in
/-- One step in the mapping cylinder. Let `U` be a set of elements of `Q` that contains `Q_{> q}`
and no element of `Q_{≤ q}`, and let `Y` be the set of the elements of the stage at `U` that are
not in the fiber of `q`. The order complex of the stage at `U` is the union of `Δ(Y)` and
`Δ(f⁻¹(Q_{≤ q}) ∪ Q_{> q})`, and that of the stage at `U ∪ {q}` is the union of `Δ(Y)` and
the cone `Δ(f⁻¹(Q_{< q}) ∪ Q_{≥ q})`. The intersections are `Δ(f⁻¹(Q_{< q}) ∪ Q_{> q})`. -/
theorem cylinderStage_step (f : P →o Q) {q : Q} {U : Set Q} (hqU : q ∉ U)
    (hU : ∀ u, q < u → u ∈ U) (hU' : ∀ u ∈ U, ¬ u ≤ q) :
    let SK := inl f '' {p | f p ≤ q} ∪ inr f '' Set.Ioi q
    let SY : Set (Nerve.MappingCylinder f) := inl f '' {p | f p ∉ insert q U} ∪ inr f '' U
    let SL := inl f '' {p | f p < q} ∪ inr f '' Set.Ioi q
    SY ∩ SK = SL ∧ SY ∩ insert (inr f q) SL = SL ∧ Δ[SY] ⊔ Δ[SK] = Δ[cylinderStage f U] ∧
      Δ[SY] ⊔ Δ[insert (inr f q) SL] = Δ[cylinderStage f (insert q U)] := by
  intro SK SY SL
  have hSK : SK = inl f '' {p | f p ≤ q} ∪ inr f '' Set.Ioi q := rfl
  have hSY : SY = inl f '' {p | f p ∉ insert q U} ∪ inr f '' U := rfl
  have hSL : SL = inl f '' {p | f p < q} ∪ inr f '' Set.Ioi q := rfl
  set SC := insert (inr f q) SL with hSC
  have memK : (∀ p, inl f p ∈ SK ↔ f p ≤ q) ∧ ∀ u, inr f u ∈ SK ↔ q < u := by
    constructor <;> intro x <;> simp [hSK, inl_ne_inr, inl_ne_inr.symm]
  have memL : (∀ p, inl f p ∈ SL ↔ f p < q) ∧ ∀ u, inr f u ∈ SL ↔ q < u := by
    constructor <;> intro x <;> simp [hSL, inl_ne_inr, inl_ne_inr.symm]
  have memC : (∀ p, inl f p ∈ SC ↔ f p < q) ∧ ∀ u, inr f u ∈ SC ↔ q ≤ u := by
    constructor <;> intro x
    · rw [hSC, Set.mem_insert_iff, memL.1, or_iff_right inl_ne_inr]
    · rw [hSC, Set.mem_insert_iff, memL.2, (inr f).injective.eq_iff, le_iff_eq_or_lt, eq_comm]
  have memY : (∀ p, inl f p ∈ SY ↔ f p ≠ q ∧ f p ∉ U) ∧ ∀ u, inr f u ∈ SY ↔ u ∈ U := by
    constructor <;> intro x <;> simp [hSY, inl_ne_inr, inl_ne_inr.symm]
  have hext {S T : Set (Nerve.MappingCylinder f)} (h₁ : ∀ p, inl f p ∈ S ↔ inl f p ∈ T)
      (h₂ : ∀ u, inr f u ∈ S ↔ inr f u ∈ T) : S = T := by
    ext x
    rcases eq_inl_or_eq_inr x with ⟨p, rfl⟩ | ⟨u, rfl⟩
    exacts [h₁ p, h₂ u]
  have hlt {p : P} (h₁ : f p ≤ q) (h₂ : f p ≠ q) : f p < q := lt_of_le_of_ne h₁ h₂
  have hUlt {p : P} (h₁ : f p < q) : f p ∉ U := fun h => hU' _ h h₁.le
  have hYK : SY ∩ SK = SL := hext
    (fun p => by
      rw [Set.mem_inter_iff, memY.1, memK.1, memL.1]
      exact ⟨fun h => hlt h.2 h.1.1, fun h => ⟨⟨h.ne, hUlt h⟩, h.le⟩⟩)
    (fun u => by
      rw [Set.mem_inter_iff, memY.2, memK.2, memL.2]
      exact ⟨fun h => h.2, fun h => ⟨hU u h, h⟩⟩)
  have hYC : SY ∩ SC = SL := hext
    (fun p => by
      rw [Set.mem_inter_iff, memY.1, memC.1, memL.1]
      exact ⟨fun h => h.2, fun h => ⟨⟨h.ne, hUlt h⟩, h⟩⟩)
    (fun u => by
      rw [Set.mem_inter_iff, memY.2, memC.2, memL.2]
      exact ⟨fun h => lt_of_le_of_ne h.2 fun he => hqU (he ▸ h.1), fun h => ⟨hU u h, h.le⟩⟩)
  have hUK : Δ[SY] ⊔ Δ[SK] = Δ[cylinderStage f U] := by
    rw [fullSub_orderComplex_sup]
    · refine congrArg _ (hext (fun p => ?_) fun u => ?_)
      · rw [Set.mem_union, memY.1, memK.1, inl_mem_cylinderStage]
        refine ⟨?_, fun h => ?_⟩
        · rintro (h | h)
          exacts [h.2, fun h' => hU' _ h' h]
        · by_cases hp : f p = q
          exacts [Or.inr hp.le, Or.inl ⟨hp, h⟩]
      · rw [Set.mem_union, memY.2, memK.2, inr_mem_cylinderStage]
        exact ⟨fun h => h.elim id (hU u), Or.inl⟩
    · intro x hxY hxK y hyK hyY
      obtain ⟨p, rfl⟩ | ⟨u, rfl⟩ := eq_inl_or_eq_inr y
      · rw [memK.1] at hyK
        have hpq : f p = q := by
          by_contra hne
          exact hyY ((memY.1 p).2 ⟨hne, hUlt (hlt hyK hne)⟩)
        obtain ⟨p', rfl⟩ | ⟨u', rfl⟩ := eq_inl_or_eq_inr x
        · rw [memK.1] at hxK
          rw [memY.1] at hxY
          refine ⟨fun hle => hxK ((f.monotone ((inl f).le_iff_le.1 hle)).trans hpq.le),
            fun hle => hxY.2 (hU _ ?_)⟩
          exact lt_of_le_of_ne (hpq.ge.trans (f.monotone ((inl f).le_iff_le.1 hle))) hxY.1.symm
        · rw [memK.2] at hxK
          rw [memY.2] at hxY
          refine ⟨not_inr_le_inl, fun hle => hxK ?_⟩
          exact lt_of_le_of_ne (hpq.ge.trans (inl_le_inr.1 hle)) fun he => hqU (he ▸ hxY)
      · exact (hyY ((memY.2 u).2 (hU u ((memK.2 u).1 hyK)))).elim
  have hUC : Δ[SY] ⊔ Δ[SC] = Δ[cylinderStage f (insert q U)] := by
    rw [fullSub_orderComplex_sup]
    · refine congrArg _ (hext (fun p => ?_) fun u => ?_)
      · rw [Set.mem_union, memY.1, memC.1, inl_mem_cylinderStage, Set.mem_insert_iff, not_or]
        exact ⟨fun h => h.elim id fun h => ⟨h.ne, hUlt h⟩, Or.inl⟩
      · rw [Set.mem_union, memY.2, memC.2, inr_mem_cylinderStage, Set.mem_insert_iff]
        refine ⟨fun h => h.elim Or.inr fun h => ?_, fun h => ?_⟩
        · exact h.eq_or_lt.imp Eq.symm (hU u)
        · exact h.symm.imp id fun h => h.ge
    · intro x hxY hxC y hyC hyY
      obtain ⟨p, rfl⟩ | ⟨u, rfl⟩ := eq_inl_or_eq_inr y
      · rw [memC.1] at hyC
        exact (hyY ((memY.1 p).2 ⟨hyC.ne, hUlt hyC⟩)).elim
      · rw [memC.2] at hyC
        have huq : u = q := by
          by_contra hne
          exact hyY ((memY.2 u).2 (hU u (lt_of_le_of_ne hyC (Ne.symm hne))))
        subst huq
        obtain ⟨p', rfl⟩ | ⟨u', rfl⟩ := eq_inl_or_eq_inr x
        · rw [memC.1] at hxC
          rw [memY.1] at hxY
          exact ⟨fun hle => hxC (hlt (inl_le_inr.1 hle) hxY.1), not_inr_le_inl⟩
        · rw [memC.2] at hxC
          rw [memY.2] at hxY
          exact ⟨fun hle => hU' u' hxY ((inr f).le_iff_le.1 hle),
            fun hle => hxC ((inr f).le_iff_le.1 hle)⟩
  exact ⟨hYK, hYC, hUK, hUC⟩

/-- One step of the proof of the fiber theorem: the elements of the fiber of `q` are replaced by
`q`. -/
private theorem nonempty_homotopyEquiv_stage [Finite P] [Finite Q] (f : P →o Q)
    (k : Q → P) (hk : ∀ q, f (k q) ≤ q) {q : Q}
    (h : (strictFiberInclusion f q).Homotopic (ContinuousMap.const _ (fiberVertex (hk q))))
    {U : Set Q} (hqU : q ∉ U) (hU : ∀ u, q < u → u ∈ U)
    (hU' : ∀ u ∈ U, ¬ u ≤ q)
    {F : Q → PreAbstractSimplicialComplex (Nerve.MappingCylinder f)} (hFq : F q = ⊥)
    (hF : ∀ u, F u ≠ ⊥ → u ∈ U) :
    Nonempty (Poly (attachComplex Δ[cylinderStage f U] F (inr f) fun q => inl f (k q)) ≃ₕ
      Poly (attachComplex Δ[cylinderStage f (insert q U)]
        (Function.update F q Δ[inl f '' {p | f p ≤ q} ∪ inr f '' Set.Ioi q])
          (inr f) fun q => inl f (k q))) := by
  classical
  set SK := inl f '' {p | f p ≤ q} ∪ inr f '' Set.Ioi q with hSK
  set SY : Set (Nerve.MappingCylinder f) := inl f '' {p | f p ∉ insert q U} ∪ inr f '' U with hSY
  set SL := inl f '' {p | f p < q} ∪ inr f '' Set.Ioi q with hSL
  set SC := insert (inr f q) SL with hSC
  have memK : (∀ p, inl f p ∈ SK ↔ f p ≤ q) ∧ ∀ u, inr f u ∈ SK ↔ q < u := by
    constructor <;> intro x <;> simp [hSK, inl_ne_inr, inl_ne_inr.symm]
  have memL : (∀ p, inl f p ∈ SL ↔ f p < q) ∧ ∀ u, inr f u ∈ SL ↔ q < u := by
    constructor <;> intro x <;> simp [hSL, inl_ne_inr, inl_ne_inr.symm]
  have memC : (∀ p, inl f p ∈ SC ↔ f p < q) ∧ ∀ u, inr f u ∈ SC ↔ q ≤ u := by
    constructor <;> intro x
    · rw [hSC, Set.mem_insert_iff, memL.1, or_iff_right inl_ne_inr]
    · rw [hSC, Set.mem_insert_iff, memL.2, (inr f).injective.eq_iff, le_iff_eq_or_lt, eq_comm]
  have memY : (∀ p, inl f p ∈ SY ↔ f p ≠ q ∧ f p ∉ U) ∧ ∀ u, inr f u ∈ SY ↔ u ∈ U := by
    constructor <;> intro x <;> simp [hSY, inl_ne_inr, inl_ne_inr.symm]
  have hext {S T : Set (Nerve.MappingCylinder f)} (h₁ : ∀ p, inl f p ∈ S ↔ inl f p ∈ T)
      (h₂ : ∀ u, inr f u ∈ S ↔ inr f u ∈ T) : S = T := by
    ext x
    rcases eq_inl_or_eq_inr x with ⟨p, rfl⟩ | ⟨u, rfl⟩
    exacts [h₁ p, h₂ u]
  have hlt {p : P} (h₁ : f p ≤ q) (h₂ : f p ≠ q) : f p < q := lt_of_le_of_ne h₁ h₂
  have hUlt {p : P} (h₁ : f p < q) : f p ∉ U := fun h => hU' _ h h₁.le
  obtain ⟨hYK, hYC, hUK, hUC⟩ := cylinderStage_step f hqU hU hU'
  have hcone : IsCone Δ[SC] (inr f q) := isCone_fullSub_orderComplex ((memC.2 q).2 le_rfl) (by
    intro t ht
    obtain ⟨p, rfl⟩ | ⟨u, rfl⟩ := eq_inl_or_eq_inr t
    · exact Or.inl (inl_le_inr.2 ((memC.1 p).1 ht).le)
    · exact Or.inr ((inr f).monotone ((memC.2 u).1 ht)))
  have : ContractibleSpace (Poly Δ[SC]) := contractibleSpace_poly_top_of_isCone hcone
  have hkK : inl f (k q) ∈ SK := (memK.1 _).2 (hk q)
  have hinf₁ : Δ[SY] ⊓ Δ[SK] = Δ[SL] := by rw [fullSub_inf_fullSub, hYK]
  have hinf₂ : Δ[SY] ⊓ Δ[SC] = Δ[SL] := by rw [fullSub_inf_fullSub, hYC]
  -- the inclusion of the intersection is null-homotopic
  have hlt' : (Δ[{p | f p < q}]).map (inl f) = Δ[inl f '' {p | f p < q}] :=
    map_fullSub_orderComplex_image _ _
  have hle' : (Δ[{p | f p ≤ q}]).map (inl f) = Δ[inl f '' {p | f p ≤ q}] :=
    map_fullSub_orderComplex_image _ _
  have hsub : (Δ[{p | f p < q}]).map (inl f) ≤ (Δ[{p | f p ≤ q}]).map (inl f) := by
    rw [hlt', hle']
    exact fullSub_mono _ (Set.image_mono fun p hp => le_of_lt hp)
  have hk' : ({inl f (k q)} : Finset (Nerve.MappingCylinder f)) ∈
      (Δ[{p | f p ≤ q}]).map (inl f) := by
    rw [hle']
    exact singleton_mem_fullSub_orderComplex.2 ⟨_, hk q, rfl⟩
  have hnull := homotopic_const_map (inl f).toEmbedding (fullSub_mono _
    (fiber_lt_subset f q)) hsub (singleton_mem_fullSub_orderComplex.2 (hk q)) hk' h
  have hjoin := homotopic_const_of_join (P := Δ[SL]) (Q := Δ[SK]) (hinf₁ ▸ inf_le_right) hsub
    (Set.range (inl f)) hk' (singleton_mem_fullSub_orderComplex.2 hkK) hnull
    (by
      intro σ hσ hne
      obtain ⟨-, hch, hS⟩ := mem_fullSub_orderComplex.1 hσ
      rw [hlt', mem_fullSub_orderComplex]
      refine ⟨hne, fun a ha b hb => hch a (Finset.mem_filter.1 ha).1 b (Finset.mem_filter.1 hb).1,
        fun a ha => ?_⟩
      obtain ⟨haσ, p, rfl⟩ := Finset.mem_filter.1 ha
      exact ⟨p, (memL.1 p).1 (hS _ haσ), rfl⟩)
    (by
      intro σ hσ τ hτ
      obtain ⟨-, hch, hS⟩ := mem_fullSub_orderComplex.1 hσ
      rw [hle', mem_fullSub_orderComplex] at hτ
      obtain ⟨hne, hch', hS'⟩ := hτ
      have hσ' : ∀ b ∈ σ.filter (· ∉ Set.range (inl f)), ∃ u, q < u ∧ inr f u = b := by
        intro b hb
        obtain ⟨hbσ, hb'⟩ := Finset.mem_filter.1 hb
        obtain ⟨p, rfl⟩ | ⟨u, rfl⟩ := eq_inl_or_eq_inr b
        · exact (hb' ⟨p, rfl⟩).elim
        · exact ⟨u, (memL.2 u).1 (hS _ hbσ), rfl⟩
      have hτσ : ∀ a ∈ τ, ∀ b ∈ σ.filter (· ∉ Set.range (inl f)), a ≤ b := by
        intro a ha b hb
        obtain ⟨p, hp, rfl⟩ := hS' a ha
        obtain ⟨u, hu, rfl⟩ := hσ' b hb
        exact inl_le_inr.2 (hp.trans hu.le)
      refine mem_fullSub_orderComplex.2 ⟨hne.mono Finset.subset_union_left, fun a ha b hb => ?_,
        fun a ha => ?_⟩
      · rcases Finset.mem_union.1 ha with ha | ha <;> rcases Finset.mem_union.1 hb with hb | hb
        · exact hch' a ha b hb
        · exact Or.inl (hτσ a ha b hb)
        · exact Or.inr (hτσ b hb a ha)
        · exact hch a (Finset.mem_filter.1 ha).1 b (Finset.mem_filter.1 hb).1
      · rcases Finset.mem_union.1 ha with ha | ha
        · obtain ⟨p, hp, rfl⟩ := hS' a ha
          exact (memK.1 p).2 hp
        · obtain ⟨u, hu, rfl⟩ := hσ' a ha
          exact (memK.2 u).2 hu)
  have key := nonempty_homotopyEquiv_attachComplex_swap (F := F) (y := inr f)
    (k := fun q => inl f (k q)) hinf₁ hinf₂ (j := q) hFq
    (fun u hu => singleton_mem_fullSub_orderComplex.2 ((memY.2 u).2 (hF u hu)))
    (singleton_mem_fullSub_orderComplex.2 ((memC.2 q).2 le_rfl))
    (fun h => hqU ((memY.2 q).1 (singleton_mem_fullSub_orderComplex.1 h)))
    (singleton_mem_fullSub_orderComplex.2 hkK) hjoin
  rwa [hUK, hUC] at key

/-- **The poset fiber theorem** (A. Björner, M. L. Wachs, V. Welker, *Poset fiber theorems*). Let
`f : P → Q` be a monotone map of finite posets, and suppose that for every `q` the inclusion of
`Δ(f⁻¹(Q_{< q}))` into `Δ(f⁻¹(Q_{≤ q}))` is homotopic to the constant map at an element `k q` of
`f⁻¹(Q_{≤ q})`. Then `Δ(P)` is homotopy equivalent to the complex obtained from `Δ(Q)` by attaching,
for every `q`, the complex `Δ(f⁻¹(Q_{≤ q})) * Δ(Q_{> q})`, where the vertex `k q` is identified with
the vertex `q` of `Δ(Q)`. -/
theorem nonempty_homotopyEquiv_attachComplex_fiberJoin [Finite P] [Finite Q] (f : P →o Q)
    (k : Q → P) (hk : ∀ q, f (k q) ≤ q)
    (h : ∀ q, (strictFiberInclusion f q).Homotopic (ContinuousMap.const _ (fiberVertex (hk q)))) :
    Nonempty (Realization (orderComplex P) ≃ₕ
      Poly (attachComplex (orderComplex Q).toPreAbstractSimplicialComplex (fiberJoin f) id
        fun q => Sum.inl (k q))) := by
  classical
  have := Fintype.ofFinite Q
  let K : Q → PreAbstractSimplicialComplex (Nerve.MappingCylinder f) := fun q =>
    Δ[inl f '' {p | f p ≤ q} ∪ inr f '' Set.Ioi q]
  -- the stage at an upper set `U` of `Q`
  have stage : ∀ U : Finset Q, (∀ u ∈ U, ∀ v, u ≤ v → v ∈ U) →
      Nonempty (Realization (orderComplex P) ≃ₕ
        Poly (attachComplex Δ[cylinderStage f ↑U] (fun q => if q ∈ U then K q else ⊥) (inr f)
          fun q => inl f (k q))) := by
    intro U
    induction U using Finset.strongInduction with
    | H U ih =>
    intro hU
    rcases U.eq_empty_or_nonempty with rfl | hne
    · have h₁ : cylinderStage f (↑(∅ : Finset Q)) = Set.range (inl f) := by
        simp [cylinderStage]
      have h₂ : (fun q => if q ∈ (∅ : Finset Q) then K q else ⊥) = fun _ => ⊥ := by simp
      rw [h₁, h₂, attachComplex_bot]
      exact ⟨((orderComplexHomeomorph (inl f)).trans
        (relabelHomeomorph _ Function.Embedding.inl)).toHomotopyEquiv⟩
    obtain ⟨q, hq⟩ := Finset.exists_minimal hne
    have hqU : q ∈ U := hq.prop
    have hup : ∀ u ∈ U.erase q, ∀ v, u ≤ v → v ∈ U.erase q := by
      intro u hu v huv
      obtain ⟨huq, huU⟩ := Finset.mem_erase.1 hu
      refine Finset.mem_erase.2 ⟨?_, hU u huU v huv⟩
      rintro rfl
      exact huq (le_antisymm huv (hq.le_of_le huU huv))
    obtain ⟨e₁⟩ := ih _ (Finset.erase_ssubset hqU) hup
    obtain ⟨e₂⟩ := nonempty_homotopyEquiv_stage f k hk (h q) (U := ↑(U.erase q))
      (F := fun u => if u ∈ U.erase q then K u else ⊥) (by simp)
      (fun u hu => Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hu.ne', hU q hqU u hu.le⟩))
      (fun u hu huq => by
        obtain ⟨hne, huU⟩ := Finset.mem_erase.1 (Finset.mem_coe.1 hu)
        exact hne (le_antisymm huq (hq.le_of_le huU huq)))
      (by simp) (fun u hu => by
        by_contra h
        exact hu (ite_eq_right fun h' => h (Finset.mem_coe.2 h')))
    have h₁ : insert q (↑(U.erase q) : Set Q) = ↑U := by
      rw [← Finset.coe_insert, Finset.insert_erase hqU]
    have h₂ : Function.update (fun u => if u ∈ U.erase q then K u else ⊥) q (K q) =
        fun u => if u ∈ U then K u else ⊥ := by
      funext u
      by_cases huq : u = q
      · subst huq
        rw [Function.update_self, ite_eq_left hqU]
      · rw [Function.update_of_ne huq]
        simp [huq]
    rw [h₁, h₂] at e₂
    exact ⟨e₁.trans e₂⟩
  obtain ⟨e⟩ := stage Finset.univ (by simp)
  have h₁ : cylinderStage f (↑(Finset.univ : Finset Q)) = Set.range (inr f) := by
    simp [cylinderStage]
  have h₂ : (fun q => if q ∈ (Finset.univ : Finset Q) then K q else ⊥) = K := by simp
  rw [h₁, h₂, ← map_orderComplex_eq_fullSub] at e
  let b : P ⊕ Q ↪ Nerve.MappingCylinder f := ⟨Sum.elim (inl f) (inr f),
    (inl f).injective.sumElim (inr f).injective fun _ _ => inl_ne_inr⟩
  have h₃ : (attachComplex (orderComplex Q).toPreAbstractSimplicialComplex (fiberJoin f) id
      fun q => Sum.inl (k q)).map (Sum.map (inr f) (Prod.map id b)) =
        attachComplex ((orderComplex Q).toPreAbstractSimplicialComplex.map (inr f)) K (inr f)
          fun q => inl f (k q) := by
    rw [map_attachComplex]
    have hK : (fun q => (fiberJoin f q).map b) = K := funext fun q => map_fiberJoin f q
    rw [hK]
    rfl
  let c : Q ⊕ Q × (P ⊕ Q) ↪ MappingCylinder f ⊕ Q × Nerve.MappingCylinder f :=
    ⟨Sum.map (inr f) (Prod.map id b),
      (inr f).injective.sumMap (Function.injective_id.prodMap b.injective)⟩
  exact ⟨e.trans ((relabelHomeomorph _ c).trans (congrHomeomorph h₃)).symm.toHomotopyEquiv⟩

end Fiber

end TopComb
