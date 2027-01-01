module

public import TopComb.SquareBraids.Cells

/-!
# Vacancy duality for cubical configurations on a graph

Each free edge remains free. Unused vertices become vertex ingredients,
and a face obtained by moving to one endpoint corresponds to the face
obtained by moving to the opposite endpoint.
-/

@[expose] public section

noncomputable section

open scoped Classical

universe u

namespace TopComb.SquareBraids

open Finset

variable {V : Type u} {G : Board V} {r t : ℕ}

/-- A board consisting of vertices and edges. -/
def GraphOnly (G : Board V) := ∀ e, G.allowed e → e.card = 2

namespace Cell

variable [Fintype V] (c : Cell G r)

theorem vacant_count (hg : GraphOnly G) (hrt : r + t = Fintype.card V) :
    c.vacant.card + c.moving.card = t := by
  have he : ∑ e ∈ c.moving, e.card = c.moving.card * 2 := by
    rw [sum_congr (s₂ := c.moving) (g := fun _ => 2) rfl
      (fun e he => hg e (c.valid e he)),sum_const,nsmul_eq_mul,Nat.cast_id]
  have h := c.support.card_add_card_compl
  change c.support.card + c.vacant.card = _ at h
  rw [c.card_support,he] at h
  have := c.count
  omega

theorem vacant_free : Disjoint c.vacant (c.moving.biUnion id) := by
  refine disjoint_left.mpr fun x hx he => ?_
  exact mem_compl.mp hx (mem_union_right _ he)

variable (hg : GraphOnly G) (hrt : r + t = Fintype.card V)

/-- Exchange vertex ingredients and vacancies. -/
def flip (hg : GraphOnly G) (hrt : r + t = Fintype.card V) : Cell G t where
  moving := c.moving
  fixed := c.vacant
  valid := c.valid
  apart := c.apart
  free := c.vacant_free
  count := c.vacant_count hg hrt

@[simp] theorem flip_moving : (c.flip hg hrt).moving = c.moving := rfl

@[simp] theorem flip_fixed : (c.flip hg hrt).fixed = c.vacant := rfl

@[simp] theorem flip_vacant : (c.flip hg hrt).vacant = c.fixed := by
  ext x
  simp only [vacant,support,flip_fixed,flip_moving,mem_compl,mem_union]
  have h : x ∈ c.fixed → x ∉ c.moving.biUnion id := fun hx =>
    disjoint_left.mp c.free hx
  tauto

theorem flip_flip (htr : t + r = Fintype.card V) : (c.flip hg hrt).flip hg htr = c := by
  ext1 <;> simp

/-- A lower-dimensional face is obtained by retaining some free edges
and resolving each other edge to one occupied and one vacant endpoint. -/
def Face (d : Cell G r) :=
  c.moving ⊆ d.moving ∧ d.fixed ⊆ c.fixed ∧ d.vacant ⊆ c.vacant ∧
  ∀ e ∈ d.moving, e ∉ c.moving →
    (∃ x ∈ e, x ∈ c.fixed) ∧ (∃ y ∈ e, y ∈ c.vacant)

instance : PartialOrder (Cell G r) where
  le := Face
  le_refl _ := ⟨subset_rfl,subset_rfl,subset_rfl,fun _ he hn => (hn he).elim⟩
  le_antisymm a b h g := Cell.ext (Subset.antisymm h.1 g.1) (Subset.antisymm g.2.1 h.2.1)
  le_trans a b d h g := by
    refine ⟨h.1.trans g.1,g.2.1.trans h.2.1,g.2.2.1.trans h.2.2.1,?_⟩
    intro e he hn
    by_cases hb : e ∈ b.moving
    · exact h.2.2.2 e hb hn
    obtain ⟨⟨x,hx,hx'⟩,⟨y,hy,hy'⟩⟩ := g.2.2.2 e he hb
    exact ⟨⟨x,hx,h.2.1 hx'⟩,⟨y,hy,h.2.2.1 hy'⟩⟩

theorem flip_le (d : Cell G r) : c.flip hg hrt ≤ d.flip hg hrt ↔ c ≤ d := by
  change Face _ _ ↔ Face _ _
  simp only [Face,flip_moving,flip_fixed,flip_vacant,and_comm,and_left_comm]

end Cell

variable [Fintype V]

/-- Proposition 3.3, including the complementary levels zero and `|V|`. -/
def duality (hg : GraphOnly G) (h : r + t = Fintype.card V) : Cell G r ≃o Cell G t where
  toFun c := c.flip hg h
  invFun d := d.flip hg ((Nat.add_comm _ _).trans h)
  left_inv c := c.flip_flip hg h _
  right_inv d := d.flip_flip hg _ h
  map_rel_iff' := Cell.flip_le _ hg h _

end TopComb.SquareBraids
