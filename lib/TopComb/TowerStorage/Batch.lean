module

public import TopComb.TowerStorage.Edge

/-!
# Indexed execution of Collapse

Each edge reserves at most one slot per event record, initializes a
linear table and reuses it for the full predecessor batch. A read of
an unrecorded vertex gives the vertex itself.
-/

@[expose] public section

noncomputable section

open CategoryTheory Module TopComb.PersistenceModules TopComb.PosetTowers
open TopComb.TowerBases TopComb.ForestResolution TopComb.TowerWork
open TopComb.TowerScatter TopComb.TowerEvents
open scoped Classical

universe u v w

namespace TopComb.TowerStorage

variable {P : Type u} [PartialOrder P] {k : Type} [Field k] {X Y Z : Diagram P k}

namespace Dictionary

variable {α : Type v} {V : P → Type u} [∀ x, LinearOrder (V x)] [∀ x, Finite (V x)]
    [Finite P] (T : Tower V) (lab : ∀ x, V x ↪ α) (x y : P)

theorem replace_congr (f g : α → α) (L : List α) (h : ∀ a ∈ L, f a = g a) :
    Events.replace f L = Events.replace g L := by
  induction L with
  | nil => rfl
  | cons v L ih =>
    rw [Events.replace,Events.replace,h v List.mem_cons_self,
      ih (fun a ha => h _ (List.mem_cons_of_mem _ ha))]

/-- Substitution on the whole list at the source of an edge. -/
def execute :=
  let D := encode T lab
  let R := table x y T lab (Vector.replicate _ 0)
  (D.atNode x).toList.map fun σ =>
    Events.replace (fun a => (R.get (index T lab a)).getD a) σ.toList

theorem execute_eq (e : x ⋖ y) :
    execute T lab x y =
      (Events.batch (encode T lab) x y ((encode T lab).atNode x)).1 := by
  apply List.map_congr_left
  intro σ hσ
  apply replace_congr
  intro a ha
  have he : σ ∈ faces T lab x := by
    rw [← reconstruct]
    exact Finset.mem_toList.mp hσ
  obtain ⟨τ,_,rfl⟩ := he
  obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp (Finset.mem_toList.mp ha)
  exact (lookup x y T lab _ e v).trans (Events.lookup_vertex T lab e v).symm

/-- Additional word accesses beyond the abstract record scan.
Charge the initial hint writes, the full tagged writes and every probe. -/
def extra :=
  let D := encode T lab
  let R := table x y T lab (Vector.replicate _ 0)
  D.size + 1 + 4 * R.data.size +
    ∑ σ ∈ D.atNode x, ∑ a ∈ σ, R.probes (index T lab a)

theorem capacity :
    (table x y T lab (Vector.replicate _ 0)).data.size ≤ (encode T lab).C.card := by
  rw [table,build,Store.fill_size]
  exact (writes_le _ _ _ _).trans_eq (Finset.length_toList _)

theorem extra_le :
    let D := encode T lab
    extra T lab x y ≤ (6 + 5 * width D) * max 1 D.size := by
  intro D
  let R := table x y T lab (Vector.replicate _ 0)
  have h (σ : Finset α) (hσ : σ ∈ D.atNode x) :
      (∑ a ∈ σ, R.probes (index T lab a)) ≤ 5 * width D := by
    refine (Finset.sum_le_sum fun a _ => R.probes_le (index T lab a)).trans ?_
    rw [Finset.sum_const,smul_eq_mul,mul_comm]
    exact Nat.mul_le_mul_left _ (Events.active_width T lab x hσ)
  have hR : R.data.size ≤ D.size := (capacity T lab x y).trans (Nat.le_add_left _ _)
  have hs := Finset.sum_le_sum h
  rw [Finset.sum_const,smul_eq_mul] at hs
  have hb : (D.atNode x).card ≤ max 1 D.size := (Events.active_card T lab x).trans
    (le_max_right _ _)
  have hn := le_max_right 1 D.size
  change D.size + 1 + 4 * R.data.size +
    (∑ σ ∈ D.atNode x, ∑ a ∈ σ, R.probes (index T lab a)) ≤ _
  nlinarith only [hn,le_max_left 1 D.size,hR,hs,Nat.mul_le_mul_right (5 * width D) hb]

end Dictionary

end TopComb.TowerStorage
