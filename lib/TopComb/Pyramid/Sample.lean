module

public import TopComb.Pyramid.Endpoints
public import TopComb.Pyramid.Relative

/-!
# Sampling the two halves of extended persistence

Traverse the lower sets in ascending order followed by the relative
pairs in descending order of their cut. Both types of stage use the
same interval formula on the resulting finite chain.
-/

@[expose] public section

noncomputable section

open Module
open scoped Classical

universe u

namespace TopComb.Pyramid

namespace Bar

variable (x : Bar) {n i p : ℕ}

theorem pairs (h : x.Interior n) (hi : i ≤ n) :
    x.relative n i p ↔ x.present n p (2*n+1-i) := by
  have := x.valid
  unfold Interior at h
  have ha : x.first % 2 = 0 ∨ x.first % 2 = 1 := by omega
  have hb : x.last % 2 = 0 ∨ x.last % 2 = 1 := by omega
  rcases ha with ha|ha <;> rcases hb with hb|hb <;> cases p <;>
    simp [relative,quotient,lost,atBand,present,start,stop,low,high,shifted,ha,hb] <;> omega

end Bar

/-- The two parts of a finite extended persistence filtration. -/
inductive Sample (n : ℕ)
  | lower (i : ℕ) (h : i ≤ n)
  | pair (i : ℕ) (h : i ≤ n)

namespace Sample

variable {n : ℕ}

/-- Ordinal position, with the top included in each half. -/
def pos : Sample n → ℕ
  | lower i _ => i
  | pair i _ => 2*n+1-i

theorem pos_inj : Function.Injective (pos (n := n)) := by
  intro x y h
  cases x <;> cases y <;> simp only [pos] at h <;> congr 1 <;> omega

instance : LinearOrder (Sample n) := LinearOrder.lift' pos pos_inj

theorem le_iff (x y : Sample n) : x ≤ y ↔ x.pos ≤ y.pos := Iff.rfl

theorem bound (x : Sample n) : x.pos ≤ 2*n+1 := by
  cases x <;> simp only [pos] <;> omega

instance : Finite (Sample n) :=
  Finite.of_injective (fun x : Sample n => (⟨x.pos,by have := bound x; omega⟩ : Fin (2*n+2)))
    (fun _ _ h => pos_inj (congrArg Fin.val h))

theorem exists_pos {t : ℕ} (h : t ≤ 2*n+1) : ∃ x : Sample n, x.pos = t := by
  by_cases ht : t ≤ n
  · exact ⟨.lower t ht,rfl⟩
  exact ⟨.pair (2*n+1-t) (by omega),by simp only [pos]; omega⟩

/-- Ordinary time or the reflected time used by `Height.extended`. -/
def time (s : ℕ → ℝ) : Sample n → ℝ
  | lower i _ => s i
  | pair i _ => 2 * s n - s i

/-- The sampling map to the real filtration. -/
def times {s : ℕ → ℝ} (hs : Monotone s) : Sample n →o ℝ where
  toFun := time s
  monotone' := by
    rintro (⟨i,hi⟩|⟨i,hi⟩) (⟨j,hj⟩|⟨j,hj⟩) h <;>
      simp only [le_iff,pos] at h <;> simp only [time]
    · exact hs h
    · linarith [hs hi,hs hj]
    · omega
    exact sub_le_sub_left (hs (by omega)) _

end Sample

end TopComb.Pyramid
