module

public import TopComb.VolumeTree.Optimal

/-!
# Persistence trees

Descendant sets in a forest with strictly increasing labels are laminar. The
covering relation on the supports of optimal volumes is the parent relation
restricted to the nonroots.
-/

@[expose] public section

noncomputable section

open Finsupp TauCeti TauCeti.OrderedSimplicialChain TopComb.PersistentVolume

namespace TopComb.VolumeTree

variable {V P : Type*} [LinearOrder V] [LinearOrder P] {K : AbstractSimplicialComplex V}
  {X : Filtration K P} {q : ℕ}

theorem Forest.Valid.compare {B N : Type*} [LinearOrder N] {S : Forest B N} (h : S.Valid)
    {x y w : N} (p : S.Below x y) (p' : S.Below x w) : S.Below y w ∨ S.Below w y := by
  induction p using Relation.ReflTransGen.head_induction_on with
  | refl => exact .inl p'
  | head he hpath ih =>
    rcases p'.cases_head with rfl | ⟨z, hz, hp⟩
    · exact .inr (.head he hpath)
    obtain ⟨_, he'⟩ := he
    obtain ⟨_, hz'⟩ := hz
    obtain rfl := (h.unique he' hz').2
    exact ih hp

variable [Fintype V]
  {b c : K.RealizationCell q} {d e : K.RealizationCell (q + 1)}
  {z w : OrderedSimplicialChain K (ZMod 2) (q + 1)}

namespace Dual

variable (D : Dual X q)

theorem membership (hp : X.Paired (ZMod 2) b d) (hz : X.IsOptimalVolume b d z)
    (a : K.RealizationCell (q + 1)) :
    a ∈ z.support ↔ D.tree.Below (inside X a) (inside X d) := by
  obtain ⟨_, he⟩ := D.paired_iff.mp hp
  exact D.support_descendants he hz _

theorem inclusion (hp : X.Paired (ZMod 2) b d) (hz : X.IsOptimalVolume b d z)
    (hq : X.Paired (ZMod 2) c e) (hw : X.IsOptimalVolume c e w) :
    z.support ⊂ w.support ↔
      D.tree.Below (inside X d) (inside X e) ∧ inside X d < inside X e := by
  have aux : z.support ⊆ w.support ↔ D.tree.Below (inside X d) (inside X e) :=
    ⟨fun h => (D.membership hq hw d).mp (h ((D.membership hp hz d).mpr .refl)),
     fun p a ha => (D.membership hq hw a).mpr (((D.membership hp hz a).mp ha).trans p)⟩
  constructor
  · rintro ⟨hs, hn⟩
    have h := aux.mp hs
    refine ⟨h, (D.valid.mono h).lt_of_ne fun he => hn ?_⟩
    intro a ha
    rw [D.membership hp hz, he]
    exact (D.membership hq hw _).mp ha
  · rintro ⟨h, hl⟩
    exact ⟨aux.mpr h, fun hs => hl.not_ge (D.valid.mono
      ((D.membership hp hz e).mp (hs ((D.membership hq hw e).mpr .refl))))⟩

/-- Theorem 8. Distinct pairs have disjoint or strictly nested optimal volumes. -/
theorem laminar (ht : Thin K q) (hp : X.Paired (ZMod 2) b d) (hz : X.IsOptimalVolume b d z)
    (hq : X.Paired (ZMod 2) c e) (hw : X.IsOptimalVolume c e w) (hne : (b, d) ≠ (c, e)) :
    Disjoint z.support w.support ∨ z.support ⊂ w.support ∨ w.support ⊂ z.support := by
  obtain ⟨E⟩ := ht.exists_dual X
  have hn : inside X d ≠ inside X e := by
    intro h
    obtain rfl := inside_injective h
    obtain ⟨_, ha⟩ := E.paired_iff.mp hp
    obtain ⟨_, hb⟩ := E.paired_iff.mp hq
    exact hne (Prod.ext (E.valid.unique ha hb).1 rfl)
  by_cases h : Disjoint z.support w.support
  · exact .inl h
  obtain ⟨a, ha, ha'⟩ := Finset.not_disjoint_iff.mp h
  rcases E.valid.compare ((E.membership hp hz a).mp ha) ((E.membership hq hw a).mp ha') with p | p
  · exact .inr (.inl ((E.inclusion hp hz hq hw).mpr ⟨p, (E.valid.mono p).lt_of_ne hn⟩))
  · exact .inr (.inr ((E.inclusion hq hw hp hz).mpr ⟨p, (E.valid.mono p).lt_of_ne hn.symm⟩))

/-- Immediate strict inclusion among the optimal supports for the finite bars. -/
def Child (X : Filtration K P) (z w : OrderedSimplicialChain K (ZMod 2) (q + 1)) : Prop :=
  z.support ⊂ w.support ∧
  ∀ (r : K.RealizationCell q) (f : K.RealizationCell (q + 1))
    (u : OrderedSimplicialChain K (ZMod 2) (q + 1)), X.Paired (ZMod 2) r f →
    X.IsOptimalVolume r f u → z.support ⊂ u.support → ¬ u.support ⊂ w.support

/-- Theorem 9(iii). -/
theorem child_iff (hp : X.Paired (ZMod 2) b d) (hz : X.IsOptimalVolume b d z)
    (hq : X.Paired (ZMod 2) c e) (hw : X.IsOptimalVolume c e w) :
    Child X z w ↔ (b, inside X d, inside X e) ∈ D.tree.edges ∧
      ∃ y, (c, inside X e, y) ∈ D.tree.edges := by
  have h := D.valid
  constructor
  · rintro ⟨hzw, hi⟩
    obtain ⟨path, hlt⟩ := (D.inclusion hp hz hq hw).mp hzw
    obtain ⟨y, he⟩ := D.paired_iff.mp hp
    refine ⟨?_, D.paired_iff.mp hq⟩
    rcases path.cases_head with heq | ⟨t, ⟨j, hj⟩, pt⟩
    · exact (hlt.ne heq).elim
    obtain ⟨rfl, rfl⟩ := h.unique he hj
    rcases pt.cases_head with heq | ⟨x, ⟨s, hs⟩, px⟩
    · exact heq ▸ he
    have hy := (h.strict ⟨s, hs⟩).trans_le (h.mono px)
    rcases node_cases y with rfl | ⟨f, rfl⟩
    · exact (hy.asymm (inside_lt_outside X e)).elim
    have hm := D.paired_iff.mpr ⟨_, hs⟩
    have ho := D.optimal hm
    exact (hi s f _ hm ho ((D.inclusion hp hz hm ho).mpr
      ⟨.single ⟨_, he⟩, h.strict ⟨_, he⟩⟩) ((D.inclusion hm ho hq hw).mpr ⟨pt, hy⟩)).elim
  · rintro ⟨he, -⟩
    refine ⟨(D.inclusion hp hz hq hw).mpr ⟨.single ⟨_, he⟩, h.strict ⟨_, he⟩⟩, ?_⟩
    intro s f u hm ho h₁ h₂
    obtain ⟨p, hl⟩ := (D.inclusion hp hz hm ho).mp h₁
    have hl' := ((D.inclusion hm ho hq hw).mp h₂).2
    rcases p.cases_head with h' | ⟨x, ⟨j, hj⟩, hx⟩
    · exact hl.ne h'
    exact hl'.not_ge (((h.unique he hj).2).le.trans (h.mono hx))

end Dual
end TopComb.VolumeTree
