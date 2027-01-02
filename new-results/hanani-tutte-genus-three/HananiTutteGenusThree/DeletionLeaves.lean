import HananiTutteGenusThree.DeletionSchedule

namespace HananiTutteGenusThree.RotationMinor
open Equiv Equiv.Perm
variable {D : Type} [Finite D] [DecidableEq D]
set_option linter.unusedSectionVars false

theorem delete_fixed_away (P : RotationState D) (e : D×D) {x : D}
    (hx:Away x e) (h:P.σ x=x) : (P.delete e.1 e.2).σ x=x :=
  isolate_keeps_fixed _ _ _ hx.2 (isolate_keeps_fixed _ _ _ hx.1 h)

theorem delete_fixed_endpoints (P : RotationState D) (e : D×D) (hne:e.1≠e.2) :
    (P.delete e.1 e.2).σ e.1=e.1 ∧ (P.delete e.1 e.2).σ e.2=e.2 :=
  isolatePair_fixed _ _ _ hne

theorem deleteMany_preserves_fixed (P : RotationState D) (L : List (D×D)) {x : D}
    (hx:Protected L x) (h:P.σ x=x) : (deleteMany P L).σ x=x := by
  induction L generalizing P with
  | nil => exact h
  | cons e L ih =>
    exact ih _ (fun f hf => hx f (List.mem_cons_of_mem _ hf)) (delete_fixed_away P e (hx e List.mem_cons_self) h)

theorem deleted_fixed (P : RotationState D) (L : List (D×D))
    (hd:L.Pairwise DisjointPairs) (hne:∀ e∈L,e.1≠e.2)
    (x : D) (hx:¬Protected L x) : (deleteMany P L).σ x=x := by
  classical
  induction L generalizing P with
  | nil => exact False.elim (hx (by simp [Protected]))
  | cons e L ih =>
    obtain ⟨haway,hdisj⟩ := List.pairwise_cons.1 hd
    by_cases hxe:Away x e
    · have hxt : ¬Protected L x := by
        intro h
        apply hx
        intro f hf
        rcases List.mem_cons.1 hf with rfl|hf
        · exact hxe
        · exact h f hf
      exact ih _ hdisj (fun f hf => hne f (List.mem_cons_of_mem _ hf)) hxt
    · have hxe' : x=e.1 ∨ x=e.2 := by unfold Away at hxe; tauto
      have hfix := delete_fixed_endpoints P e (hne e List.mem_cons_self)
      have hprot : Protected L x := by
        intro f hf
        obtain ⟨h1,h2⟩ := haway f hf
        rcases hxe' with h|h
        · exact ⟨(h ▸ h1.1.symm),(h ▸ h2.1.symm)⟩
        · exact ⟨(h ▸ h1.2.symm),(h ▸ h2.2.symm)⟩
      apply deleteMany_preserves_fixed _ _ hprot
      rcases hxe' with h|h
      · simpa [h] using hfix.1
      · simpa [h] using hfix.2

/-- A retained dart whose original rotation cycle contains no other retained
dart becomes fixed after symbolic edge deletion. -/
theorem deleteMany_leaf_of_unique (P : RotationState D) (L : List (D×D))
    (hd:L.Pairwise DisjointPairs) (hne:∀ e∈L,e.1≠e.2)
    (a : D) (ha:Protected L a)
    (huniq:∀ x, Protected L x → P.σ.SameCycle a x → x=a) :
    (deleteMany P L).σ a=a := by
  let Q := deleteMany P L
  let x := Q.σ a
  have hx : Protected L x := by
    by_contra hn
    have hf := deleted_fixed P L hd hne x hn
    change Q.σ x=x at hf
    have he : a=x := Q.σ.injective (show Q.σ a=Q.σ x by rw [hf])
    exact hn (he ▸ ha)
  have hsame : Q.σ.SameCycle a x := sameCycle_apply_right.2 (SameCycle.refl _ _)
  exact huniq x hx ((deleteMany_sameCycle P L ha hx).1 hsame)

#print axioms deleteMany_leaf_of_unique
end HananiTutteGenusThree.RotationMinor
