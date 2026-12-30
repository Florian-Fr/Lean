module

public import TopComb.NSWSpheres.Closing

/-!
# Boundary sheets

Each apex corresponds to a region in the grid. A facet with that apex
is present exactly where membership in the region changes across a
ridge. The apex with label `-1` corresponds to the entire base ball.
-/

@[expose] public section

open Finset

namespace TopComb.NSWSpheres
open Tile

variable {d : ℕ} {x y z : Cell d} {i j r : Fin d} {n k l : ℤ} {a b t : Bool}
    {c : Cell d → Prop} {F G R : Finset (V d)}

/-- The cells contributing to an apex. -/
def Region (n : ℤ) (c : Cell d → Prop) (k : ℤ) (x : Cell d) :=
  if k = -1 then Inside n x else Active n c k x

theorem Region.inside (h : Region n c k x) : Inside n x := by
  unfold Region at h
  split at h
  · exact h
  exact ⟨_, h.toBlock⟩

theorem Region.box (h : Region n c k x) : Box n x := h.inside.box

/-- A generating facet, classified by whether it contains an apex. -/
inductive Panel (n : ℤ) (c : Cell d → Prop) : Finset (V d) → Prop
  | flat {x : Cell d} (h : Flat n c x) : Panel n c (cube x)
  | wall {x : Cell d} {i : Fin d} {b : Bool} {k : ℤ}
      (h : Region n c k x) (hne : ¬ Region n c k (shift x i b)) :
      Panel n c (insert (ap k) (ridge x i b))

theorem rim_of_exit (hx : Inside n x) (ho : ¬ Inside n (shift x i b)) :
    ∃ H : Tile d, Cap n H ∧ H.face = insert (ap (-1)) (ridge x i b) := by
  by_cases he : End n x i b
  · exact ⟨_, (show Rim n x i b from .inl ⟨hx, he⟩).cap, rfl⟩
  have h := hx.box i
  cases b
  · have hy : Rim n (shift x i false) i true := by
      simp only [End, Bool.false_eq_true, ↓reduceIte] at he
      exact .inr ⟨hx.box.up (by omega), ho, rfl⟩
    exact ⟨_, hy.cap, by rw [side_face, show true = (!false) from rfl, ridge_shift]⟩
  simp [End] at he
  exact (ho (hx.down (by omega))).elim

theorem panel_iff (hn : 0 < n) :
    Panel n c F ↔ ∃ t, closed n c t ∧ t.face = F := by
  constructor
  · intro h
    cases h with
    | flat h => exact ⟨_, .inl (plain_valid.mpr h), rfl⟩
    | @wall x i b k h ho =>
      by_cases he : k = -1
      · subst k
        simp only [Region, ↓reduceIte] at h ho
        obtain ⟨T, ht, he⟩ := rim_of_exit h ho
        exact ⟨T, .inr ht, he⟩
      simp only [Region, ite_eq_right he] at h ho
      exact ⟨_, .inl (side_valid.mpr ⟨h, ho⟩), rfl⟩
  rintro ⟨T, hv | hv, rfl⟩
  · rcases T with ⟨x, _ | ⟨i, b, k⟩⟩
    · exact .flat (plain_valid.mp hv)
    obtain ⟨hx, hy⟩ := side_valid.mp hv
    have hk : k ≠ -1 := by have := hx.band.1; omega
    exact Panel.wall (k := k) (x := x) (i := i) (b := b)
      (by rwa [Region, ite_eq_right hk]) (by rwa [Region, ite_eq_right hk])
  obtain ⟨x, i, b, rfl, hw⟩ := hv
  rw [side_face]
  rcases hw with ⟨hx, ho⟩ | ⟨hx, he, rfl⟩
  · exact Panel.wall (by simpa [Region] using hx) (by
      simp only [Region, ↓reduceIte]; exact fun h => ho.outside h.box)
  have hp := hn.trans_eq (excluded_max hx he i).symm
  rw [← ridge_shift]
  apply Panel.wall
  · simp only [Region, ↓reduceIte]
    apply (hx.down hp).block
    rw [total_shift, ite_eq_left rfl]; have := hx.le; omega
  rw [shift_back]
  simpa [Region] using he

theorem Panel.card (h : Panel n c F) : F.card = 2*d := by
  cases h with
  | flat _ => exact cube_card _
  | @wall x i b k _ _ => exact Tile.card (side x i b k)

theorem cube_position (h : endpt x i false ∈ cube y) (h' : endpt x i true ∈ cube y) :
    y i = x i := by
  simp [endpt] at h h'; omega

theorem shared_position (h : endpt x i (!b) ∈ cube y) :
    y i = x i ∨ y i = shift x i b i := by
  cases b <;> simp [endpt] at h ⊢ <;> omega

theorem contains_ridge (h : ridge x i b ⊆ cube y) : y = x ∨ y = shift x i b := by
  have he (j) (hj : j ≠ i) : y j = x j := by
    apply cube_position <;> apply h <;> simp [ridge, endpt_inj, hj]
  have hi : endpt x i (!b) ∈ cube y := h (by simp [ridge, endpt_inj])
  rcases shared_position hi with hi|hi
  · exact .inl (funext fun j => if e : j = i then e.symm ▸ hi else he j e)
  right
  funext j
  by_cases e : j = i
  · subst j; exact hi
  exact (he j e).trans (shift_ne _ _ e).symm

theorem ridge_size (x : Cell d) (i : Fin d) (b : Bool) :
    (ridge x i b).card = 2*d - 1 := by
  rw [ridge, card_erase_of_mem endpt_mem, cube_card]

theorem cube_eq (h : cube x = cube y) : y = x := by
  ext i
  apply cube_position <;> rw [← h] <;> exact endpt_mem

theorem ap_not_ridge : ap k ∉ ridge x i b := fun h => not_ap_cube (ridge_sub _ _ _ h)

theorem panel_cube : Panel n c (cube x) ↔ Flat n c x := by
  constructor
  · intro h
    generalize he : cube x = t at h
    cases h with
    | flat h => rwa [cube_eq he] at h
    | @wall _ _ _ k _ _ =>
      exact (not_ap_cube (x := x) (k := k) (by rw [he]; exact mem_insert_self _ _)).elim
  exact .flat

theorem panel_wall :
    Panel n c (insert (ap k) (ridge x i b)) ↔
    (Region n c k x ∧ ¬ Region n c k (shift x i b)) ∨
    (Region n c k (shift x i b) ∧ ¬ Region n c k x) := by
  constructor
  · intro h
    generalize he : insert (ap k) (ridge x i b) = t at h
    cases h with
    | flat h =>
      exact (not_ap_cube (k := k) (by rw [← he]; exact mem_insert_self _ _)).elim
    | @wall y j a l ha hb =>
      have hkl : k = l := Sum.inl.inj ((mem_insert.mp
        (show ap k ∈ insert (ap l) (ridge y j a) by rw [← he]; exact mem_insert_self _ _)
        ).resolve_right ap_not_ridge)
      subst l
      have hR : ridge x i b = ridge y j a := by
        simpa only [erase_insert ap_not_ridge] using congrArg (fun t => t.erase (ap k)) he
      have hs := contains_ridge (hR ▸ ridge_sub y j a : ridge x i b ⊆ cube y)
      have ht := contains_ridge (hR ▸ ridge_sub_shift y j a :
        ridge x i b ⊆ cube (shift y j a))
      rcases hs with rfl|rfl <;> rcases ht with h|h <;> rw [h] at hb <;> tauto
  rintro (h|h)
  · exact .wall h.1 h.2
  rw [← ridge_shift]
  exact .wall h.1 (by rw [shift_back]; exact h.2)

end TopComb.NSWSpheres
