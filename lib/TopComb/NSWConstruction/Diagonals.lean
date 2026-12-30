module

public import TopComb.NSWSpheres.Tiles

/-!
# The two triangulations of each diagonal cell

In §2.2 of Yang, arXiv:2305.03186, a diagonal cell has vertex set
`σ ∪ {oₖ}`. Its triangulations are given by deleting one vertex from
`Gσ ∪ {oₖ}` or from `Fσ`. The same rule describes the connecting simplices
at an interior cell, where only the cone on the exterior ridges is needed.
-/

@[expose] public section

noncomputable section

open Finset TopComb.NSWSpheres
open scoped Classical

namespace TopComb.NSWConstruction

variable {d : ℕ} {x : Cell d} {i : Fin d} {b : Bool} {n k : ℤ} {c : Cell d → Prop}

/-- The deleted endpoints opposite the exterior ridges, as in Lemmas 2.3–2.4.
At the lower diagonal all high endpoints belong, at the upper all low ones. -/
def exterior (n k : ℤ) (x : Cell d) (i : Fin d) (b : Bool) :=
  if b then total x = start d k ∨ x i = 0 else total x = stop d k ∨ x i = n

theorem exterior_iff (h : Block n k x) :
    exterior n k x i b ↔ ¬ Block n k (shift x i b) := by
  have hi := h.box i
  have hl := h.lo
  have hu := h.hi
  constructor
  · intro he hb
    have hp := hb.box i
    have h₁ := hb.lo
    have h₂ := hb.hi
    cases b <;> simp [exterior, total_shift] at he hp h₁ h₂ <;> omega
  · intro hnb
    by_contra he
    apply hnb
    cases b <;> simp [exterior] at he
    · exact ⟨h.box.up (by omega), h.band, by rw [total_shift]; simp; omega,
        by rw [total_shift]; simp; omega⟩
    · exact ⟨h.box.down (by omega), h.band, by rw [total_shift]; simp; omega,
        by rw [total_shift]; simp; omega⟩

/-- The missing face `Fσ` of the diagonal patch. -/
def missing (n k : ℤ) (x : Cell d) :=
  (cube x).filter fun v => ∃ i b, v = endpt x i b ∧ exterior n k x i b

theorem endpt_missing : endpt x i b ∈ missing n k x ↔ exterior n k x i b := by
  simp only [missing, mem_filter, endpt_mem, true_and, endpt_inj]
  constructor
  · rintro ⟨j,a,⟨rfl,rfl⟩,he⟩
    exact he
  · exact fun he => ⟨_,_,⟨rfl,rfl⟩,he⟩

/-- The choice of the second triangulation. Away from both diagonals, the
condition enforces the cone on the connecting path. -/
def second (k : ℤ) (x : Cell d) (c : Cell d → Prop) :=
  c x ∨ start d k < total x ∧ total x < stop d k

theorem second_iff (h : Block n k x) : second k x c ↔ Active n c k x :=
  ⟨fun hs => ⟨h, hs⟩, fun hs => hs.onBand⟩

theorem on_diagonal (h : total x = start d k ∨ total x = stop d k) :
    second k x c ↔ c x := by
  unfold second
  exact or_iff_left (by omega)

/-- An inactive cell has no inactive neighbor within the same block. -/
theorem across (h : Block n k x) (hs : ¬ second k x c)
    (hy : Block n k (shift x i b)) : Active n c k (shift x i b) := by
  have hl := h.lo
  have hu := h.hi
  have hl' := hy.lo
  have hu' := hy.hi
  have hd := i.isLt
  have hs' : ¬ (start d k < total x ∧ total x < stop d k) := fun hp => hs (.inr hp)
  have hw : stop d k = start d k + d + 1 := rfl
  rw [total_shift] at hl' hu'
  apply active_inside hy.band hy.box <;> rw [total_shift] <;>
    cases b <;> simp at hl' hu' ⊢ <;> omega

/-- The set on whose boundary the join defining the triangulation is taken. -/
def omitted (n k : ℤ) (x : Cell d) (c : Cell d → Prop) :=
  if second k x c then missing n k x else insert (ap k) (cube x \ missing n k x)

theorem delete_ap : ap k ∈ omitted n k x c ↔ ¬ second k x c := by
  unfold omitted
  split <;> simp_all [missing]

theorem delete_endpoint (h : Block n k x) :
    endpt x i b ∈ omitted n k x c ↔
      (second k x c ↔ ¬ Block n k (shift x i b)) := by
  have ha : endpt x i b ≠ ap k := by simp [endpt, pt, ap]
  unfold omitted
  split <;> simp_all [endpt_missing, exterior_iff h]

end TopComb.NSWConstruction
