module

public import TopComb.NSWSpheres.Sweep

/-!
# Coverage on the far side of an edge layer

An exiting wall has a preceding entrance on its line. The two walls
contain the same ridge after deleting the singleton of that path.
For the other coordinates a common argument applies to all walls that
follow the edge layer containing their supporting cube.
-/

@[expose] public section

open Finset

namespace TopComb.NSWSpheres.Tile

variable {d : ℕ} {x y : Cell d} {i j : Fin d} {n k l : ℤ} {a b : Bool}
    {c : Cell d → Prop} {F G : Tile d}

/-- A wall placed after the edge of its supporting cell. -/
def After (x : Cell d) (i : Fin d) (b : Bool) := b = false ∨ x i = 0

theorem After.code (h : After x i b) : 4 * x i < place (x i) b := by
  rcases h with rfl | he
  · simp [place]
  cases b <;> simp [place, he]

theorem no_endpoint : endpt x i b ∉ (side x i b k).face := by
  simp [endpt, pt, ap, ridge]

theorem entrance (h : Active n c k x) (i : Fin d) :
    ∃ y, y i ≤ x i ∧ (∀ j, j ≠ i → y j = x j) ∧ (side y i true k).Valid n c := by
  generalize he : (x i).toNat = t
  induction t using Nat.strong_induction_on generalizing x with
  | ind t ih =>
    by_cases hh : Active n c k (shift x i true)
    · have hlt : (shift x i true i).toNat < t := by
        have := (hh.box i).1
        simp at this ⊢
        omega
      obtain ⟨y, hy, hj, hv⟩ := ih _ hlt hh rfl
      refine ⟨y, hy.trans ?_, fun j hji => (hj j hji).trans (shift_ne _ _ hji), hv⟩
      simp
    exact ⟨x, le_rfl, fun _ _ => rfl, h, hh⟩

theorem exit_end (hx : Active n c k x) (hl : Locked n c G (side x i false k)) :
    endpt x i true ∈ G.face := by
  obtain ⟨y, hy, hj, hv⟩ := entrance hx i
  refine hl _ (by simp [ridge, endpt_inj]) _ hv ?_ ?_
  · apply earlier (side_ready.mpr le_rfl) (side_ready.mpr le_rfl) (fun j h => hj j h.ne)
    simp only [code_here, place, Bool.false_eq_true, ↓reduceIte]
    split_ifs <;> omega
  rw [erase_endpt, side_face]
  apply insert_subset_insert
  intro v h
  obtain ⟨hv, hh⟩ := mem_erase.mp h
  obtain ⟨hu, hr⟩ := mem_erase.mp hh
  rcases v with p | ⟨j, z⟩
  · exact (not_ap_cube hr).elim
  change pt j z ∈ _
  have hp := mem_cube.mp hr
  have he : j ≠ i := by
    rintro rfl
    simp [endpt, pt] at hv hu
    omega
  rw [mem_ridge, hj j he]
  exact ⟨hp, fun h => (he h).elim⟩

theorem meet_after (hf : Active n c k x) (hg : G.Valid n c)
    (hm : Meet n G (side x i b k) i) (hl : Locked n c G (side x i b k)) (ha : After x i b) :
    G.x i = x i ∧ ∀ y u l, G = side y i u l → u = b := by
  have hc := hm.le
  rw [code_here] at hc
  have hb := hm.early.code_bounds
  cases b
  · have hv := exit_end hf hl
    have hh := pt_mem hv
    simp only [place, Bool.false_eq_true, ↓reduceIte] at hc
    simp only [↓reduceIte] at hh
    have he : G.x i = x i := by omega
    refine ⟨he, ?_⟩
    rintro y (_|_) l rfl
    · rfl
    have hy : endpt x i true = endpt y i true := by rw [side_x] at he; simp [endpt, he]
    rw [hy] at hv
    exact (no_endpoint hv).elim
  · have he : x i = 0 := ha.resolve_left (by decide)
    have hi := hg.box i
    simp [place, he] at hc
    refine ⟨by omega, ?_⟩
    rintro y (_|_) l rfl
    · rw [code_here] at hc
      rw [side_x] at hi
      simp [place] at hc
      omega
    rfl

/-- A cell extending the part of `G` past axis `i`, with prescribed initial coordinates. -/
def Extends (G : Tile d) (i : Fin d) (x y : Cell d) :=
  (∀ j ≤ i, y j = x j) ∧ ∀ j, i < j → ∀ z, pt j z ∈ G.face → pt j z ∈ cube y

theorem after_step (hf : Active n c k x) (hg : G.Valid n c)
    (hm : Meet n G (side x i b k) i) (hl : Locked n c G (side x i b k))
    (ha : After x i b) (hne : G ≠ side x i b k)
    (test : ∀ y, Extends G i x y → Active n c k y ∧
      (y = x ∨ cost n x i b k < cost n y i b k)) : False := by
  obtain ⟨he, hu⟩ := meet_after hf hg hm hl ha
  have hpre (j) (hj : j ≤ i) : G.x j = x j := hj.eq_or_lt.elim
    (fun hj => hj.symm ▸ he) (fun hj => hm.prefixEq _ hj)
  obtain ⟨hact, hor⟩ := test G.x ⟨hpre, fun _ _ _ hv => mem_cube.mpr (pt_mem hv)⟩
  have hgo := hm.early
  have hlo := hm.first
  clear hm
  rcases G with ⟨y, _ | ⟨j, a, l⟩⟩
  · exact hact.not_flat (plain_valid.mp hg)
  change (side y j a l).Valid n c at hg
  obtain rfl := (side_valid.mp hg).1.toBlock.unique hact.toBlock
  rcases (side_ready.mp hgo).eq_or_lt with h | h
  · subst j
    obtain rfl := hu _ _ _ rfl
    rcases hor with e | e
    · exact hne (by rw [show y = x from e]; rfl)
    exact hlo.not_gt (side_earlier (fun u h => (hpre u h).symm) e)
  apply (side_valid.mp hg).2 (test (shift y j a) ?_).1
  constructor
  · intro u hu
    rw [shift_ne _ _ (ne_of_lt (hu.trans_lt h))]
    exact hpre u hu
  intro u _ z hv
  exact ridge_sub_shift y j a ((mem_insert.mp hv).resolve_left (by simp [pt, ap]))

end TopComb.NSWSpheres.Tile
