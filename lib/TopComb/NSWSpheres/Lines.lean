module

public import TopComb.NSWSpheres.Horizontal

/-!
# Incidences along coordinate lines

For any fixed apex its region meets each coordinate line in an interval.
The two ends of this interval give the two facets at a ridge omitting
one entire path.
-/

@[expose] public section

open Finset

namespace TopComb.NSWSpheres
open Tile

variable {d : ℕ} {x y z : Cell d} {i j r : Fin d} {n k l : ℤ} {a b t : Bool}
    {c : Cell d → Prop} {F G R : Finset (V d)}

/-- Grid line parallel to axis `i`. -/
def Along (i : Fin d) (x y : Cell d) := ∀ j, j ≠ i → y j = x j

theorem Along.trans (h : Along i x y) (g : Along i y z) : Along i x z :=
  fun _ hj => (g _ hj).trans (h _ hj)

theorem Along.refl (x : Cell d) (i : Fin d) : Along i x x := fun _ _ => rfl

theorem Along.move (x : Cell d) (i : Fin d) (b : Bool) : Along i x (shift x i b) :=
  fun _ hj => shift_ne _ _ hj

theorem Along.total_eq (h : Along i x y) : total y = total x - x i + y i := by
  have he : ∑ j ∈ univ.erase i, y j = ∑ j ∈ univ.erase i, x j :=
    sum_congr rfl fun u hu => h u (mem_erase.mp hu).1
  unfold total
  rw [← sum_erase_add _ y (mem_univ i), he, ← sum_erase_add _ x (mem_univ i)]
  omega

theorem Along.eq (h : Along i x y) (he : y i = x i) : y = x :=
  funext fun j => by by_cases e : j = i; exact e.symm ▸ he; exact h j e

/-- A wall where the specified apex's region ceases. -/
def Wall (n : ℤ) (c : Cell d → Prop) (k : ℤ) (x : Cell d) (i : Fin d) (b : Bool) :=
  Region n c k x ∧ ¬ Region n c k (shift x i b)

theorem Wall.bound (h : Wall n c k x i b) (hy : Region n c k y) (he : Along i x y) :
    if b then x i ≤ y i else y i ≤ x i := by
  have hx := h.1.box
  have hh := hy.box
  have hx' := hx i
  have hy' := hh i
  have ht := he.total_eq
  have htot := total_shift x i b
  have hne : shift x i b ≠ y := fun e => h.2 (e.symm ▸ hy)
  by_contra hno
  have hb : Box n (shift x i b) := by
    cases b <;> simp at hno
    · exact hx.up (by omega)
    exact hx.down (by omega)
  have hdiff : shift x i b i ≠ y i := fun eq =>
    hne (Along.eq (x := y) (i := i)
      (fun _ hj => (shift_ne _ _ hj).trans (he _ hj).symm) eq)
  rw [shift_self] at hdiff
  apply h.2
  by_cases hk : k = -1
  · simp only [Region, ite_eq_left hk]
    apply hb.block
    have := hx.le
    have := hh.le
    cases b <;> simp at hno hdiff htot <;> omega
  have ha := h.1
  simp only [Region, ite_eq_right hk] at ha hy ⊢
  have := ha.lo
  have := ha.hi
  have := hy.lo
  have := hy.hi
  apply active_inside ha.band hb <;> cases b <;> simp at hno hdiff htot <;> omega

theorem Wall.unique (h : Wall n c k x i b) (g : Wall n c k y i b) (he : Along i x y) :
    y = x := by
  have hl := h.bound g.1 he
  have hr := g.bound h.1 (fun j hj => (he j hj).symm)
  apply he.eq
  cases b <;> simp at hl hr <;> omega

theorem line_end (h : Region n c k x) (i : Fin d) (b : Bool) :
    ∃ y, Along i x y ∧ Wall n c k y i b := by
  classical
  let P := {y : Cell d | Along i x y ∧ Region n c k y}
  have hp : P.Finite := (box_finite d n).subset (fun _ hy => hy.2.box)
  let u (y : Cell d) := if b then -(y i) else y i
  obtain ⟨y, hy, hm⟩ := hp.toFinset.exists_max_image u
    ⟨x, hp.mem_toFinset.mpr ⟨Along.refl _ _, h⟩⟩
  obtain ⟨hxy, hh⟩ := hp.mem_toFinset.mp hy
  refine ⟨y, hxy, hh, fun h' => ?_⟩
  have he := hm _ (hp.mem_toFinset.mpr ⟨hxy.trans (Along.move _ _ _), h'⟩)
  cases b <;> simp [u] at he

theorem incident_ap (hr : ap k ∈ R) (h : Incident n c R F) :
    ∃ y j a, Wall n c k y j a ∧ F = (side y j a k).face := by
  obtain ⟨hp, hs⟩ := h
  cases hp with
  | flat _ => exact (not_ap_cube (hs hr)).elim
  | @wall y j a l h₁ h₂ =>
    obtain rfl : k = l := Sum.inl.inj ((mem_insert.mp (hs hr)).resolve_right ap_not_ridge)
    exact ⟨y, j, a, ⟨h₁, h₂⟩, rfl⟩

theorem pair_in_side (h : endpt x i false ∈ (side y j b k).face)
    (h' : endpt x i true ∈ (side y j b k).face) : y i = x i ∧ i ≠ j := by
  have he := cube_position ((ridge_sub _ _ _) ((mem_insert.mp h).resolve_left
    (by simp [endpt, pt, ap]))) ((ridge_sub _ _ _) ((mem_insert.mp h').resolve_left
    (by simp [endpt, pt, ap])))
  refine ⟨he, ?_⟩
  rintro rfl
  cases b
  · apply no_endpoint (x := y) (i := i) (b := false) (k := k)
    change y i = x i at he
    unfold endpt
    rw [he]
    exact h
  · apply no_endpoint (x := y) (i := i) (b := true) (k := k)
    change y i = x i at he
    unfold endpt
    rw [he]
    exact h'

/-- A ridge missing all vertices of one path. -/
def emptyAxis (x : Cell d) (i : Fin d) (b : Bool) (k : ℤ) :=
  (side x i b k).face.erase (endpt x i (!b))

theorem along_sub (h : Along i x y) :
    emptyAxis x i b k ⊆ (side y i a k).face := by
  rw [emptyAxis, erase_endpt, side_face]
  apply insert_subset_insert
  intro v hv
  obtain ⟨ha, hv⟩ := mem_erase.mp hv
  obtain ⟨hb, hv⟩ := mem_erase.mp hv
  rcases v with v | ⟨j, z⟩
  · exact (not_ap_cube hv).elim
  have hv' := mem_cube.mp hv
  have hij : j ≠ i := by
    rintro rfl
    cases b <;> simp [endpt, pt] at ha hb <;> omega
  exact mem_ridge.mpr ⟨by rwa [h j hij], by simp [hij]⟩

theorem line_incident (h : Region n c k x) (i : Fin d) (b : Bool) :
    Double n c (emptyAxis x i b k) := by
  obtain ⟨y, hy, wy⟩ := line_end h i true
  obtain ⟨z, hz, wz⟩ := line_end h i false
  refine ⟨(side y i true k).face, (side z i false k).face, ?_, fun F => ⟨?_, ?_⟩⟩
  · intro eq
    have hle : y i ≤ z i := wy.bound wz.1 (fun j hj => (hz j hj).trans (hy j hj).symm)
    have hv : pt i (y i) ∈ (side y i true k).face := by
      apply mem_insert_of_mem; rw [mem_ridge]; simp
    rw [eq] at hv
    have := mem_ridge.mp ((mem_insert.mp hv).resolve_left (by simp [pt, ap]))
    simp at this
    omega
  · intro hi
    obtain ⟨p, r, a, wp, rfl⟩ := incident_ap (k := k)
      (by rw [emptyAxis, erase_endpt]; exact mem_insert_self _ _) hi
    have hp (j) (hj : j ≠ i) : p j = x j ∧ j ≠ r := by
      apply pair_in_side (k := k) (b := a) <;> apply hi.2 <;>
        simp [emptyAxis, ridge, endpt_inj, hj]
    have he : r = i := Classical.byContradiction fun e => (hp r e).2 rfl
    subst r
    cases a
    · right
      rw [wz.unique wp (fun j hj => (hp j hj).1.trans (hz j hj).symm)]
    left
    rw [wy.unique wp (fun j hj => (hp j hj).1.trans (hy j hj).symm)]
  rintro (rfl|rfl)
  · exact ⟨.wall wy.1 wy.2, along_sub hy⟩
  exact ⟨.wall wz.1 wz.2, along_sub hz⟩

end TopComb.NSWSpheres
