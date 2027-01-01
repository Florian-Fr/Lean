module

public import TopComb.LadderGroup.Levels
public import TopComb.LadderGroup.Reduction

/-!
# The group of the indexed presentation

The words include all instances of (7) and (10) for the two-row
board. Restricting to the first allowed edge and extending over
the whole interval give mutually inverse group homomorphisms.
-/

@[expose] public section

noncomputable section

open scoped Classical

namespace TopComb.LadderGroup

open SquareBraids

variable {p n i a b c : ℕ} {A : Type*} [Group A]

/-- The data of a critical edge in (12). -/
structure Mark (p n : ℕ) where
  /-- Index of the deleted edge. -/
  i : ℕ
  /-- Number of vertices before the first endpoint. -/
  a : ℕ
  /-- Number of vertices between the endpoints. -/
  b : ℕ
  /-- Number of vertices after the second endpoint. -/
  c : ℕ
  legal : Level p n i a b c

/-- The free letters of the indexed group. -/
def stamped (p n : ℕ) : Labels (FreeGroup (Mark p n)) :=
  fun i a b c => if h : Level p n i a b c then FreeGroup.of ⟨i,a,b,c,h⟩ else 1

theorem stamped_mark (z : Mark p n) :
    stamped p n z.i z.a z.b z.c = FreeGroup.of z := dite_eq_left z.legal

/-- Both forms of (10) and the square relation (7). -/
def indexedWords (p n : ℕ) : Set (FreeGroup (Mark p n)) :=
  {w | (∃ i a b c, Level p n i a b c ∧ Level p n (i+1) a b c ∧
      w = stamped p n i a b c * (stamped p n (i+1) a b c)⁻¹) ∨
    (∃ a c, Level p n (p-1) a 0 c ∧ w = stamped p n (p-1) a 0 c) ∨
    (∃ i j r s t u v, Pairing p n i j r s t u v ∧
      w = stamped p n i r (s+t+u+1) v * stamped p n j (r+s) t (u+v+1) *
        (stamped p n i r (s+t+u+1) v)⁻¹ * (stamped p n j (r+s+1) t (u+v))⁻¹)}

/-- The height-two group with deleted edges distinguished. -/
abbrev IndexedGroup (p n : ℕ) := PresentedGroup (indexedWords p n)

/-- The indexed generators εᵢ(a,b,c). -/
def indexedEps (p n : ℕ) : Labels (IndexedGroup p n) :=
  fun i a b c => PresentedGroup.mk (indexedWords p n) (stamped p n i a b c)

theorem indexedEps_mark (z : Mark p n) :
    indexedEps p n z.i z.a z.b z.c = PresentedGroup.of z := by
  rw [indexedEps,stamped_mark]
  rfl

theorem indexed_iff (F : FreeGroup (Mark p n) →* A) :
    (∀ w ∈ indexedWords p n, F w = 1) ↔ Indexed p n (fun i a b c => F (stamped p n i a b c)) := by
  constructor
  · intro h
    constructor
    · intro i a b c hi hj
      have e := h _ (Or.inl ⟨i,a,b,c,hi,hj,rfl⟩)
      simpa only [map_mul,map_inv,mul_inv_eq_one] using e
    · exact fun a c hi => h _ (Or.inr (Or.inl ⟨a,c,hi,rfl⟩))
    intro i j r s t u v hp
    have e := h _ (Or.inr (Or.inr ⟨i,j,r,s,t,u,v,hp,rfl⟩))
    simpa only [map_mul,map_inv,mul_inv_eq_one] using e
  rintro h _ (⟨i,a,b,c,hi,hj,rfl⟩ | ⟨a,c,hi,rfl⟩ | ⟨i,j,r,s,t,u,v,hp,rfl⟩)
  · simpa only [map_mul,map_inv,mul_inv_eq_one] using h.adjacent _ _ _ _ hi hj
  · exact h.terminal _ _ hi
  simpa only [map_mul,map_inv,mul_inv_eq_one] using h.boundary _ _ _ _ _ _ _ hp

theorem indexed_laws (p n : ℕ) : Indexed p n (indexedEps p n) :=
  (indexed_iff (PresentedGroup.mk _)).mp (fun _ h => PresentedGroup.one_of_mem h)

/-- The homomorphism obtained by evaluating a family satisfying (7) and (10). -/
def evalIndexed (hn : 2 ≤ n) {e : Labels A} (he : Indexed p n e) : IndexedGroup p n →* A :=
  PresentedGroup.toGroup (f := fun z : Mark p n => e z.i z.a z.b z.c) (by
    apply (indexed_iff _).mpr
    apply indexed_congr hn he
    intro i a b c hi
    rw [stamped,dite_eq_left hi,FreeGroup.lift_apply_of])

theorem evalIndexed_apply (hn : 2 ≤ n) {e : Labels A} (he : Indexed p n e)
    (hi : Level p n i a b c) :
    evalIndexed hn he (indexedEps p n i a b c) = e i a b c := by
  rw [indexedEps,stamped,dite_eq_left hi]
  exact PresentedGroup.toGroup.of _

/-- Erase the deleted edge subscripts. -/
def erase (p : ℕ) (hn : 2 ≤ n) : IndexedGroup p n →* Ladder p n :=
  evalIndexed hn (spread_indexed (eps_unified p n))

/-- Put each unified letter at its lowest possible edge. -/
def place (p : ℕ) (hn : 2 ≤ n) : Ladder p n →* IndexedGroup p n :=
  evaluate ((indexed_laws p n).unified hn)

theorem erase_apply (hn : 2 ≤ n) (hi : Level p n i a b c) :
    erase p hn (indexedEps p n i a b c) = if b = 0 then 1 else eps p n a b :=
  evalIndexed_apply _ _ hi

theorem place_apply (hn : 2 ≤ n) (hi : Level p n i a b c) (hb : 1 ≤ b) :
    place p hn (eps p n a b) = indexedEps p n i a b c := by
  have ha := allowed_iff.mpr ⟨hb,hi.low⟩
  rw [place,evaluate_apply _ ha,(indexed_laws p n).low_eq hi]

theorem place_erase (p : ℕ) (hn : 2 ≤ n) :
    (place p hn).comp (erase p hn) = MonoidHom.id _ := by
  apply PresentedGroup.ext
  rintro ⟨i,a,b,c,hi⟩
  rw [MonoidHom.comp_apply,MonoidHom.id_apply,← indexedEps_mark,erase_apply hn hi]
  by_cases hb : b = 0
  · subst b
    rw [ite_eq_left rfl,map_one,(indexed_laws p n).zero hi]
  rw [ite_eq_right hb,place_apply hn hi (by omega)]

theorem erase_place (p : ℕ) (hn : 2 ≤ n) :
    (erase p hn).comp (place p hn) = MonoidHom.id _ := by
  apply PresentedGroup.ext
  intro z
  obtain ⟨c,h⟩ := z.property
  obtain ⟨hb,hi⟩ := allowed_iff.mp h
  rw [MonoidHom.comp_apply,MonoidHom.id_apply,← eps_val,place_apply hn hi hb,
    erase_apply hn hi,ite_eq_right (by omega)]

/-- Identification of the indexed presentation (12)–(13) with (14)–(16). -/
def unification (p : ℕ) (hn : 2 ≤ n) : IndexedGroup p n ≃* Ladder p n :=
  (erase p hn).toMulEquiv (place p hn) (place_erase p hn) (erase_place p hn)

/-- Algebraic part of Theorem 1.5 from the indexed height-two presentation. -/
def indexedArtin (hn : 2 ≤ n) (hw : n ≤ p ∨ n+5 ≤ 2*p) :
    IndexedGroup p n ≃* RightAngled (n-1) :=
  (unification p hn).trans (toArtin hn hw)

end TopComb.LadderGroup
