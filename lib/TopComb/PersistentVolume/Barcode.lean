module

public import TopComb.PersistentVolume.Volume
public import TopComb.PersistenceModules.Uniqueness

/-!
# Barcode of a simplexwise filtration

The homology quotients at successive stages carry maps induced by inclusion. A persistence
cycle basis supplies an interval decomposition for these maps. This identifies the intervals
used for persistent volumes with a barcode of the homology persistence module.
-/

@[expose] public section

noncomputable section

open CategoryTheory Module Submodule TauCeti TopComb.PersistenceModules

namespace TopComb.PersistentVolume

section

variable {F M : Type*} [Field F] [AddCommGroup M] [Module F M]
  {Z Z' B B' : Submodule F M}

/-- The map between two subquotients induced by inclusion. -/
def inclusionMap (hz : Z ≤ Z') (hb : B ≤ B') : Subquotient Z B →ₗ[F] Subquotient Z' B' :=
  (B.comap Z.subtype).mapQ (B'.comap Z'.subtype) (Submodule.inclusion hz) fun _ hx ↦ hb hx

theorem inclusionMap_project (hz : Z ≤ Z') (hb : B ≤ B') (x : Z) :
    inclusionMap hz hb (project Z B x) = project Z' B' ⟨x.val, hz x.property⟩ := rfl

theorem project_surjective (Z B : Submodule F M) : Function.Surjective (project Z B) :=
  Submodule.mkQ_surjective _

end

namespace Filtration

universe u v

variable {V : Type u} {P : Type*} [LinearOrder V] [LinearOrder P]
  {K : AbstractSimplicialComplex V} (X : Filtration K P) (F : Type v) [Field F] (q : ℕ)

theorem cycles_mono : Monotone (X.cycles F q) :=
  fun _ _ h ↦ inf_le_inf_left _ (Finsupp.supported_mono fun _ hx ↦ le_trans hx h)

theorem boundaries_mono : Monotone (X.boundaries F q) :=
  fun _ _ h ↦ segmentImage_mono fun _ hx ↦ le_trans hx h

/-- The persistence module of ordinary simplicial homology over `F`. -/
def diagram : P ⥤ ModuleCat.{max u v} F where
  obj t := ModuleCat.of F (X.Homology F q t)
  map f := ModuleCat.ofHom (inclusionMap (X.cycles_mono F q (leOfHom f))
    (X.boundaries_mono F q (leOfHom f)))
  map_id t := by
    ext x
    rfl
  map_comp {s t r} f g := by
    ext x
    rfl

variable {X F q} {x : X.Birth F q → OrderedSimplicialChain K F q}

/-- The basis condition (7) and the death condition (6) of arXiv:1712.05103 provide an
interval decomposition whose basis vectors are precisely the classes of the specified cycles. -/
theorem IsPersistenceBasis.exists_decomposition [Finite V] (hx : IsPersistenceBasis x) :
    ∃ D : IntervalDecomposition (X.diagram F q) (X.bar F (q := q)), ∀ t (j : X.Active F q t),
      D.basis t j = project (X.cycles F q t) (X.boundaries F q t)
        ⟨x j.val, (hx.rep j.val).mem_cycles j.property.1⟩ := by
  choose e he using hx.basis
  refine ⟨⟨e, ?_, ?_⟩, he⟩
  · intro s t h a hs ht
    change inclusionMap (X.cycles_mono F q h) (X.boundaries_mono F q h) (e s ⟨a, hs⟩) =
      e t ⟨a, ht⟩
    rw [he, he]
    rfl
  · intro s t h a hs ht
    change inclusionMap (X.cycles_mono F q h) (X.boundaries_mono F q h) (e s ⟨a, hs⟩) = 0
    rw [he]
    have hle := le_trans hs.1 h
    change project (X.cycles F q t) (X.boundaries F q t)
      ⟨x a, (hx.rep a).mem_cycles hle⟩ = 0
    rw [project_eq_zero, (hx.rep a).mem_boundaries_iff t]
    by_contra hn
    exact ht ⟨hle, fun d hd ↦ not_le.1 fun hdt ↦ hn ⟨d, hdt, hd⟩⟩

/-- The interval decomposition used in Section 2.1 of arXiv:1712.05103. The bars are the
intervals of paired simplices and the infinite intervals of unpaired positive simplices. -/
theorem nonempty_intervalDecomposition [Finite V] (X : Filtration K P)
    (F : Type v) [Field F] (q : ℕ) :
    Nonempty (IntervalDecomposition (X.diagram F q) (X.bar F (q := q))) := by
  obtain ⟨_, hx⟩ := X.exists_persistenceBasis F q
  obtain ⟨D, _⟩ := hx.exists_decomposition
  exact ⟨D⟩

open Set

theorem mem_bar_birth (b : X.Birth F q) : X.time b.val ∈ X.bar F b :=
  ⟨le_rfl, fun _ h ↦ h.lt⟩

variable [Finite V] {A : Type*} {I : A → Set P} {s t : P}

/-- A nonempty finite bar in any interval decomposition is exactly the interval of a pair
of simplices. This identifies the finite pairs of Section 2.1 of arXiv:1712.05103. -/
theorem finite_bar_iff (D : IntervalDecomposition (X.diagram F q) I) (hst : s < t) :
    (∃ a, I a = Ico s t) ↔ ∃ (b : X.Birth F q) (d : K.RealizationCell (q + 1)),
      X.Paired F b.val d ∧ X.time b.val = s ∧ X.time d = t := by
  obtain ⟨E⟩ := X.nonempty_intervalDecomposition F q
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨e, he⟩ := D.exists_equiv E
    let a' : {a // (I a).Nonempty} := ⟨a, ha.symm ▸ nonempty_Ico.2 hst⟩
    let b := (e a').val
    have hb : X.bar F b = Ico s t := (he a').trans ha
    have hs : s ∈ X.bar F b := hb.symm ▸ left_mem_Ico.2 hst
    have hbirth : X.time b.val = s :=
      le_antisymm hs.1 (show X.time b.val ∈ Ico s t from hb ▸ mem_bar_birth b).1
    have ht : t ∉ X.bar F b := by rw [hb]; simp
    have hd : ∃ d, X.Paired F b.val d ∧ X.time d ≤ t := by
      by_contra hn
      exact ht ⟨hs.1.trans hst.le, fun d hp ↦ not_le.1 fun hdt ↦ hn ⟨d, hp, hdt⟩⟩
    obtain ⟨d, hp, hd⟩ := hd
    refine ⟨b, d, hp, hbirth, le_antisymm hd (not_lt.1 fun hlt ↦ ?_)⟩
    have hsd : s < X.time d := hs.2 d hp
    have hm : X.time d ∈ X.bar F b := hb.symm ▸ (show X.time d ∈ Ico s t from ⟨hsd.le, hlt⟩)
    exact lt_irrefl _ (hm.2 d hp)
  · rintro ⟨b, d, hp, rfl, rfl⟩
    obtain ⟨e, he⟩ := E.exists_equiv D
    let b' : {b : X.Birth F q // (X.bar F b).Nonempty} := ⟨b, _, mem_bar_birth b⟩
    exact ⟨_, (he b').trans (X.bar_eq_Ico F hp)⟩

/-- Theorem 4 of arXiv:1712.05103 for a finite bar specified by its two endpoints in
an arbitrary decomposition of the homology persistence module. -/
theorem exists_volume_of_finite_bar (D : IntervalDecomposition (X.diagram F q) I)
    (hst : s < t) {a : A} (ha : I a = Ico s t) :
    ∃ (b : X.Birth F q) (d : K.RealizationCell (q + 1)),
      X.time b.val = s ∧ X.time d = t ∧ X.Paired F b.val d ∧
      ∃ z : OrderedSimplicialChain K F (q + 1), X.IsVolume b.val d z := by
  obtain ⟨b, d, hp, hb, hd⟩ := (finite_bar_iff D hst).1 ⟨a, ha⟩
  exact ⟨b, d, hb, hd, hp, hp.exists_volume⟩

end Filtration

end TopComb.PersistentVolume
