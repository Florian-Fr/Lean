module

public import TopComb.LadderGroup.Saturation

/-!
# The two-vacancy specialization of the indexed presentation

Renaming the letters along the saturation bijection identifies
the sets of defining words before taking their normal closures.
This gives the algebraic calculation starting directly at (7) and (10).
-/

@[expose] public section

noncomputable section

open scoped Classical

namespace TopComb.LadderGroup

open Letter

variable {k : ℕ}

theorem rename_letter (l : Letter k) :
    FreeGroup.freeGroupCongr (packing k) (FreeGroup.of l) =
    stamped (k+3) (2*k+4) (pack l).i (pack l).a (pack l).b (pack l).c := by
  rw [stamped_mark]
  exact FreeGroup.map.of

theorem rename_word {i j r s t u v : ℕ} (x : Fin (k+2)) (y : Fin (k+1))
    (hx : i = x.val+1) (hy : j = y.val+2) (hp : Pairing (k+3) (2*k+4) i j r s t u v) :
    FreeGroup.freeGroupCongr (packing k) (squareWord (outer x) y) =
      stamped (k+3) (2*k+4) i r (s+t+u+1) v * stamped (k+3) (2*k+4) j (r+s) t (u+v+1) *
        (stamped (k+3) (2*k+4) i r (s+t+u+1) v)⁻¹ *
        (stamped (k+3) (2*k+4) j (r+s+1) t (u+v))⁻¹ := by
  have h := pair_saturated.mp hp
  have e₁ : FreeGroup.freeGroupCongr (packing k) (FreeGroup.of (outer x)) =
      stamped (k+3) (2*k+4) i r (s+t+u+1) v := by
    rw [rename_letter,outer_mark]
    dsimp only
    congr 1 <;> omega
  have e₂ : FreeGroup.freeGroupCongr (packing k) (FreeGroup.of (a y)) =
      stamped (k+3) (2*k+4) j (r+s) t (u+v+1) := by
    rw [rename_letter,pack]
    dsimp only
    congr 1 <;> omega
  have e₃ : FreeGroup.freeGroupCongr (packing k) (FreeGroup.of (c y)) =
      stamped (k+3) (2*k+4) j (r+s+1) t (u+v) := by
    rw [rename_letter,pack]
    dsimp only
    congr 1 <;> omega
  simp only [squareWord,map_mul,map_inv,e₁,e₂,e₃]

theorem rename_squares (k : ℕ) :
    FreeGroup.freeGroupCongr (packing k) '' squares k = indexedWords (k+3) (2*k+4) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨w,hw,rfl⟩
    obtain ⟨x,y,hxy,rfl⟩ := squares_iff.mp hw
    have hp : Pairing (k+3) (2*k+4) (x.val+1) (y.val+2)
        x.val (y.val-x.val) (2*(k+1-y.val)) (y.val-x.val) x.val :=
      pair_saturated.mpr (by omega)
    exact Or.inr (Or.inr ⟨_,_,_,_,_,_,_,hp,rename_word x y rfl rfl hp⟩)
  rintro _ (⟨i,a,b,c,hi,hj,rfl⟩ | ⟨a,c,hi,rfl⟩ | ⟨i,j,r,s,t,u,v,hp,rfl⟩)
  · exact (no_adjacent hi hj).elim
  · exact (no_terminal hi).elim
  have h := pair_saturated.mp hp
  let x : Fin (k+2) := ⟨i-1,by omega⟩
  let y : Fin (k+1) := ⟨j-2,by omega⟩
  have hx : i = x.val+1 := by dsimp [x]; omega
  have hy : j = y.val+2 := by dsimp [y]; omega
  exact ⟨_,squares_iff.mpr ⟨x,y,by omega,rfl⟩,rename_word x y hx hy hp⟩

/-- Equation (11) from (12) and (13), as an equivalence of presented groups. -/
def toSquares (k : ℕ) : IndexedGroup (k+3) (2*k+4) ≃* Morse k := by
  unfold IndexedGroup
  rw [← rename_squares]
  exact (PresentedGroup.equivPresentedGroup (squares k) (packing k)).symm

/-- Theorem 1.3 for the indexed Morse presentation, including p = 3. -/
def indexedBipartite (p : ℕ) (hp : 3 ≤ p) :
    IndexedGroup p (2*p-2) ≃* Bipartite (p-3) := by
  generalize h : p-3 = k
  rw [show p = k+3 by omega,show 2*(k+3)-2 = 2*k+4 by omega]
  exact (toSquares k).trans (fromSquares k)

end TopComb.LadderGroup
