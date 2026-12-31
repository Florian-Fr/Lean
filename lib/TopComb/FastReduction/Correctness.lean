module

public import TopComb.FastReduction.Sequential

/-!
# Preservation of the ordered reduction

The first tiled batch supplies the residuals for the second recursive
call. The second tiled batch computes the composite linear action of
the two panels. The comparisons allow zero columns and repeated labels.
-/

@[expose] public section

noncomputable section

open CategoryTheory Module TopComb.TowerAlgorithm
open scoped Classical

universe u

namespace TopComb.FastReduction

variable {k : Type} [Field k] {V W : Type u} [AddCommGroup W] [Module k W]
    {ι : Type u} [Finite ι] (B : Basis ι k W)

variable [AddCommGroup V] [Module k V] (f : V →ₗ[k] W)
open TopComb.TowerAlgorithm.Elimination

theorem combine (p : Panel ι W) (l m : List V) (e a : Output ι V W) {b q : ℕ}
    (he : Agrees B f p m e) (ha : Agrees B f (run B p f m).pivots l a)
    (widthE : e.panel.length ≤ b) (widthA : a.panel.length ≤ b) (hr : Nat.card ι ≤ 2*q*b) :
    Agrees B f p (l ++ m) (join B b q e a) := by
  unfold Agrees join
  dsimp only
  rw [batch_eq _ _ _ widthA widthE hr,act_join,LinearMap.comp_assoc,he.1,ha.1,
    (concat B f p l m).1,(concat B f p l m).2,he.2,ha.2]
  exact ⟨rfl,rfl⟩

/-- Correctness at every depth, for every sequence of inherited pivots. -/
theorem solve_agrees (d q : ℕ) (p : Panel ι W) (l : List V)
    (hl : l.length ≤ 2^d) (hr : Nat.card ι ≤ q*2^d) :
    Agrees B f p l (solve B d q (feed B f p l)) := by
  induction d generalizing q p l with
  | zero => exact leaf B f p q l hl
  | succ d ih =>
    let b := 2^d
    have h₁ : (l.drop b).length ≤ b := by
      rw [List.length_drop]
      rw [pow_succ,mul_two] at hl
      unfold b
      omega
    have h₂ : (l.take b).length ≤ b := List.length_take_le _ _
    have h₃ : Nat.card ι ≤ 2*q*b := hr.trans_eq (by unfold b; ring)
    let e := solve B d (2*q) (feed B f p (l.drop b))
    have he : Agrees B f p (l.drop b) e := ih _ _ _ h₁ h₃
    have hd : (feed B f p l).drop b = feed B f p (l.drop b) := List.map_drop.symm
    have ht : (feed B f p l).take b = feed B f p (l.take b) := List.map_take.symm
    rw [solve]
    rw [hd,ht, feed_batch B f p _ _ e he (width B _ _ _) h₂ h₃]
    have ha := ih _ (run B p f (l.drop b)).pivots _ h₂ h₃
    have h := combine B f p _ _ _ _ he ha (width B _ _ _) (width B _ _ _) h₃
    rwa [List.take_append_drop] at h

/-- In a single reduction with no inherited columns, the selected labels
give the greedy basis of the vectors modulo the kernel of the input map. -/
theorem selected (d q : ℕ) (l : List V) (hl : l.length ≤ 2^d) (hr : Nat.card ι ≤ q*2^d) :
    (solve B d q (feed B f [] l)).kept = TowerBases.greedy (LinearMap.ker f) l := by
  rw [(solve_agrees B f d q [] l hl hr).2,(invariant B [] f l).2,action,LinearMap.id_comp]

end TopComb.FastReduction
