module

public import TopComb.VolumeTree.Scan
public import TopComb.PersistentVolume.Volume
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Set.Card

/-!
# Top cells and exterior node of the dual graph

In codimension one the mod-two boundary evaluates to the sum at the two ends of
each dual edge. The exterior always has coefficient zero.
-/

@[expose] public section

noncomputable section

open Finsupp TauCeti TauCeti.OrderedSimplicialChain TopComb.PersistentVolume

namespace TopComb.VolumeTree

variable {V P : Type*} [LinearOrder P] {K : AbstractSimplicialComplex V}
  {X : Filtration K P} {q : ℕ}

/-- Top cells at their filtration times, and a final node at infinity. -/
structure Node (X : Filtration K P) (q : ℕ) where
  /-- The top cell, or none at the exterior. -/
  cell : Option (K.RealizationCell (q + 1))

/-- A node represented by a simplex. -/
def inside (X : Filtration K P) (d : K.RealizationCell (q + 1)) : Node X q := ⟨some d⟩

/-- The exterior of the triangulation. -/
def outside (X : Filtration K P) (q : ℕ) : Node X q := ⟨none⟩

/-- Filtration time extended by infinity at the exterior. -/
def time (n : Node X q) : WithTop P := n.cell.map X.time

theorem time_injective : Function.Injective (time (X := X) (q := q)) := by
  rintro ⟨a⟩ ⟨b⟩ he
  exact congrArg Node.mk (Option.map_injective (X.time_injective _) he)

instance : LinearOrder (Node X q) := LinearOrder.lift' time time_injective

theorem inside_injective : Function.Injective (inside (q := q) X) := by
  intro a b h
  exact Option.some.inj (congrArg Node.cell h)

theorem inside_le {a b : K.RealizationCell (q + 1)} :
    inside X a ≤ inside X b ↔ X.time a ≤ X.time b :=
  WithTop.coe_le_coe

theorem inside_lt {a b : K.RealizationCell (q + 1)} :
    inside X a < inside X b ↔ X.time a < X.time b :=
  WithTop.coe_lt_coe

theorem inside_lt_outside (X : Filtration K P) (d : K.RealizationCell (q + 1)) :
    inside X d < outside X q := WithTop.coe_lt_top _

theorem node_cases (n : Node X q) : n = outside X q ∨ ∃ d, n = inside X d := by
  rcases n with ⟨_ | d⟩
  · exact .inl rfl
  · exact .inr ⟨_, rfl⟩

/-- Evaluate the chain at a node. -/
def read (z : OrderedSimplicialChain K (ZMod 2) (q + 1)) (v : Node X q) : ZMod 2 :=
  v.cell.elim 0 z

@[simp] theorem read_inside (z : OrderedSimplicialChain K (ZMod 2) (q + 1))
    (d : K.RealizationCell (q + 1)) : read z (inside X d) = z d := rfl

@[simp] theorem read_outside (z : OrderedSimplicialChain K (ZMod 2) (q + 1)) :
    read z (outside X q) = 0 := rfl

/-- Combinatorial hypothesis implied by a geometric triangulation of full dimension. -/
def Thin (K : AbstractSimplicialComplex V) (q : ℕ) : Prop :=
  ∀ b : K.RealizationCell q,
    {d : K.RealizationCell (q + 1) | b.val.val ⊆ d.val.val}.encard ≤ 2

theorem two_values : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide

variable [LinearOrder V] [Fintype V]

theorem boundary_row (b : K.RealizationCell q)
    (z : OrderedSimplicialChain K (ZMod 2) (q + 1)) :
    boundary (ZMod 2) q z b =
      ∑ d ∈ {d : K.RealizationCell (q + 1) | b.val.val ⊆ d.val.val}.toFinite.toFinset, z d := by
  classical
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [map_add, Finsupp.add_apply, hx, hy]
    simp only [Finsupp.add_apply, Finset.sum_add_distrib]
  | single d a =>
    have h := boundaryCell_apply_ne_zero_iff (ZMod 2) d b
    rcases two_values a with rfl | rfl
    · simp
    rw [boundary_single_one]
    simp only [Finsupp.single_apply]
    simp only [Finset.sum_ite_eq, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    by_cases hd : b.val.val ⊆ d.val.val
    · have he := (two_values _).resolve_left (h.mpr hd)
      simp [hd, he]
    · simp [hd, not_ne_iff.mp (mt h.mp hd)]


/-- Dual endpoints, with the mod-two boundary formula. -/
structure Dual (X : Filtration K P) (q : ℕ) extends Ends (K.RealizationCell q) (Node X q) where
  row : ∀ b z, boundary (ZMod 2) q z b = read z (left b) + read z (right b)

theorem Thin.exists_dual (h : Thin K q) (X : Filtration K P) : Nonempty (Dual X q) := by
  classical
  have he (b : K.RealizationCell q) : ∃ x y : Node X q, ∀ z,
      boundary (ZMod 2) q z b = read z x + read z y := by
    let S := {d : K.RealizationCell (q + 1) | b.val.val ⊆ d.val.val}
    let A := S.toFinite.toFinset
    have hc : A.card ≤ 2 := by
      have hi : (A : Set (K.RealizationCell (q + 1))).encard ≤ 2 := by
        rw [Set.Finite.coe_toFinset]
        exact h b
      rw [Set.encard_coe_eq_coe_finsetCard] at hi
      exact_mod_cast hi
    have hr (z : OrderedSimplicialChain K (ZMod 2) (q + 1)) :
        boundary (ZMod 2) q z b = ∑ d ∈ A, z d := boundary_row b z
    rcases (show A.card = 0 ∨ A.card = 1 ∨ A.card = 2 by omega) with h₀ | h₁ | h₂
    · exact ⟨outside X q, outside X q, fun z => by simp [hr, Finset.card_eq_zero.mp h₀]⟩
    · obtain ⟨d, hd⟩ := Finset.card_eq_one.mp h₁
      exact ⟨inside X d, outside X q, fun z => by simp [hr, hd]⟩
    · obtain ⟨d, e, hn, ha⟩ := Finset.card_eq_two.mp h₂
      exact ⟨inside X d, inside X e, fun z => by simp [hr, ha, hn]⟩
  choose l r hlr using he
  exact ⟨⟨⟨l, r⟩, hlr⟩⟩

end TopComb.VolumeTree
