module

public import TopComb.NSWSpheres.Grid

/-!
# The modified join as horizontal simplices and coned ridges

In the terminology of §2.2 of arXiv:2305.03186 an inactive diagonal cube gives
its horizontal simplex. The simplices with apex `k` come from active cubes with
one endpoint deleted, exactly when the adjacent cube is inactive in band `k`.
-/

@[expose] public section

open Finset

namespace TopComb.NSWSpheres

/-- Slab apices and path vertices. The apex for closing the boundary has label `-1`. -/
abbrev V (d : ℕ) := ℤ ⊕ Fin d × ℤ

variable {d : ℕ} {x y : Cell d} {i j : Fin d} {n k l : ℤ} {a b : Bool} {c : Cell d → Prop}

/-- Vertex on an axis. -/
abbrev pt (i : Fin d) (z : ℤ) : V d := .inr (i, z)

/-- Apex with the given label. -/
abbrev ap (k : ℤ) : V d := .inl k

/-- Low or high vertex on an edge. -/
def endpt (x : Cell d) (i : Fin d) (b : Bool) : V d := pt i (x i + if b then 1 else 0)

/-- The `2d` vertices in a cell of the join. -/
def cube (x : Cell d) := univ.image fun p : Fin d × Bool => endpt x p.1 p.2

@[simp] theorem mem_cube {z : ℤ} : pt i z ∈ cube x ↔ z = x i ∨ z = x i + 1 := by
  simp only [cube, mem_image, mem_univ, true_and, Prod.exists]
  constructor
  · rintro ⟨j, b, hb⟩
    cases b <;> simp [endpt, pt] at hb <;> obtain ⟨rfl, rfl⟩ := hb <;> simp
  · rintro (rfl|rfl)
    · exact ⟨i, false, by simp [endpt]⟩
    · exact ⟨i, true, by simp [endpt]⟩

@[simp] theorem not_ap_cube : ap k ∉ cube x := by simp [ap, cube, endpt, pt]

@[simp] theorem endpt_mem : endpt x i b ∈ cube x := by cases b <;> simp [endpt]

theorem endpt_inj : endpt x i a = endpt x j b ↔ i = j ∧ a = b := by
  cases a <;> cases b <;> simp [endpt, pt] <;> grind

theorem cube_card (x : Cell d) : (cube x).card = 2 * d := by
  have hi : Function.Injective (fun p : Fin d × Bool => endpt x p.1 p.2) :=
    fun _ _ h => Prod.ext (endpt_inj.mp h).1 (endpt_inj.mp h).2
  rw [cube, card_image_of_injective _ hi]
  simp [mul_comm]

/-- The ridge opposite an endpoint. -/
def ridge (x : Cell d) (i : Fin d) (b : Bool) := (cube x).erase (endpt x i b)

theorem mem_ridge {z : ℤ} :
    pt j z ∈ ridge x i b ↔ (z = x j ∨ z = x j + 1) ∧
      (j = i → z ≠ x i + if b then 1 else 0) := by
  simp only [ridge, mem_erase, mem_cube]
  simp [endpt, pt, and_comm]

theorem ridge_shift (x : Cell d) (i : Fin d) (b : Bool) :
    ridge (shift x i b) i (!b) = ridge x i b := by
  ext v
  rcases v with k | ⟨j, z⟩
  · simp [ridge, cube, endpt, pt]
  change pt j z ∈ _ ↔ pt j z ∈ _
  rw [mem_ridge, mem_ridge]
  by_cases e : j = i
  · subst j; cases b <;> simp <;> omega
  simp [e, shift_ne _ _ e]

theorem ridge_sub (x : Cell d) (i : Fin d) (b : Bool) : ridge x i b ⊆ cube x :=
  erase_subset _ _

theorem ridge_sub_shift (x : Cell d) (i : Fin d) (b : Bool) :
    ridge x i b ⊆ cube (shift x i b) := by rw [← ridge_shift]; exact ridge_sub _ _ _

theorem endpt_ne_shift (x : Cell d) (b : Bool) (a : Bool) (h : j ≠ i) :
    endpt (shift x i b) j a = endpt x j a := by simp [endpt, shift_ne _ _ h]

theorem ridge_cross (h : i ≠ j) :
    (ridge x i a).erase (endpt x j b) ⊆ ridge (shift x j b) i a := by
  intro v hv
  obtain ⟨hn, hv⟩ := mem_erase.mp hv
  obtain ⟨hi, hv⟩ := mem_erase.mp hv
  exact mem_erase.mpr ⟨by rwa [endpt_ne_shift _ _ _ h],
    ridge_sub_shift _ _ _ (mem_erase.mpr ⟨hn, hv⟩)⟩

/-- A horizontal simplex, or a ridge coned to a slab apex. -/
structure Tile (d : ℕ) where
  /-- Cell index. -/
  x : Cell d
  /-- Deleted endpoint with its replacement apex. -/
  tag : Option (Fin d × Bool × ℤ)

/-- A horizontal tile with all path edges intact. -/
def plain (x : Cell d) : Tile d := ⟨x, none⟩

/-- A tile with one endpoint replaced by an apex. -/
def side (x : Cell d) (i : Fin d) (b : Bool) (k : ℤ) : Tile d := ⟨x, some (i, b, k)⟩

namespace Tile

variable {F G : Tile d}

/-- Facet of a tile. -/
def face (F : Tile d) : Finset (V d) := match F.tag with
  | none => cube F.x
  | some (i, b, k) => insert (ap k) (ridge F.x i b)

@[simp] theorem plain_face : (plain x).face = cube x := rfl
@[simp] theorem side_face : (side x i b k).face = insert (ap k) (ridge x i b) := rfl
@[simp] theorem plain_x : (plain x).x = x := rfl
@[simp] theorem side_x : (side x i b k).x = x := rfl

theorem card (F : Tile d) : F.face.card = 2 * d := by
  rcases F with ⟨x, _ | ⟨i, b, k⟩⟩
  · exact cube_card _
  change (insert (ap k) (ridge x i b)).card = _
  rw [card_insert_of_notMem (by simp [ridge]), ridge, card_erase_of_mem endpt_mem, cube_card]
  have := i.isLt
  omega

/-- The tiling rule for the modified ball. -/
def Valid (n : ℤ) (c : Cell d → Prop) (F : Tile d) := match F.tag with
  | none => Flat n c F.x
  | some (i, b, k) => Active n c k F.x ∧ ¬ Active n c k (shift F.x i b)

@[simp] theorem plain_valid : (plain x).Valid n c ↔ Flat n c x := Iff.rfl

@[simp] theorem side_valid : (side x i b k).Valid n c ↔
    Active n c k x ∧ ¬ Active n c k (shift x i b) := Iff.rfl

theorem Valid.box (h : F.Valid n c) : Box n F.x := by
  rcases F with ⟨x, _ | ⟨i, b, k⟩⟩
  · exact (plain_valid.mp h).box
  · exact (side_valid.mp h).1.box

theorem pt_mem {z : ℤ} (h : pt i z ∈ F.face) : z = F.x i ∨ z = F.x i + 1 := by
  rcases F with ⟨x, _ | ⟨j, b, k⟩⟩
  · exact mem_cube.mp h
  · exact mem_cube.mp ((mem_erase.mp ((mem_insert.mp h).resolve_left (by simp [pt, ap]))).2)

theorem Valid.ap_mem (h : F.Valid n c) (ha : ap k ∈ F.face) : Active n c k F.x := by
  rcases F with ⟨x, _ | ⟨j, b, l⟩⟩
  · exact (not_ap_cube ha).elim
  · have he := (mem_insert.mp ha).resolve_right (by simp [ridge])
    obtain rfl : k = l := Sum.inl.inj he
    exact (side_valid.mp h).1

end Tile
end TopComb.NSWSpheres
