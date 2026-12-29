module

public import TopComb.MaxPlus.Prices
public import TopComb.TropicalConvexity.Hull
import Mathlib.Algebra.Order.Monoid.Prod

/-!
# Row maxima in max-plus matrices, arXiv:0804.1361

Give minus infinity a negative first component in a lexicographically ordered
group. Once the largest column weight is zero, all terms with negative first
component project to minus infinity.
-/

@[expose] public section
noncomputable section
namespace TopComb.MaxPlus

open Finset Equiv
open scoped Classical
variable {I J : Type} [Fintype I] [Fintype J]

private abbrev G := ℤ ×ₗ ℝ
private def lift (x : WithBot ℝ) : G := x.elim (toLex (-1,0)) fun t => toLex (0,t)

@[simp] private theorem lift_bot : lift ⊥ = toLex (-1,0) := rfl
@[simp] private theorem lift_coe (a : ℝ) : lift ↑a = toLex (0,a) := rfl

private def val (x : G) : WithBot ℝ :=
  if (ofLex x).1 < 0 then ⊥ else ↑(ofLex x).2

private theorem val_nonpos {x : G} (hx : x ≤ 0) : val x ≤ 0 := by
  by_cases h : (ofLex x).1 < 0
  · simp [val,h]
  have h' : (ofLex x).2 ≤ 0 := (Prod.Lex.le_iff'.mp hx).2
    (le_antisymm (Prod.Lex.le_iff'.mp hx).1 (le_of_not_gt h))
  simpa [val,h] using h'

private theorem lower (x : G) (a : WithBot ℝ) (hx : x ≤ 0) :
    val (x + lift a) = val x + a := by
  have hx' : (ofLex x).1 ≤ 0 := (Prod.Lex.le_iff'.mp hx).1
  cases a with
  | bot =>
    have h : (ofLex x).1 + -1 < 0 := by omega
    simp [val, h]
  | coe a =>
    by_cases h : (ofLex x).1 < 0 <;> simp [val, h]

private theorem lower_le {x y : G} {a b : WithBot ℝ} (hx : x ≤ 0) (hy : y ≤ 0)
    (h : x + lift a ≤ y + lift b) : val x + a ≤ val y + b := by
  rw [← lower x a hx, ← lower y b hy]
  obtain ⟨h₁,h₂⟩ := Prod.Lex.le_iff'.mp h
  have hh : (ofLex (y + lift b)).1 ≤ 0 := by
    have hy' : (ofLex y).1 ≤ 0 := (Prod.Lex.le_iff'.mp hy).1
    cases b <;> simp <;> omega
  unfold val
  split
  · exact bot_le
  rename_i h'
  rw [ite_eq_right (by omega)]
  exact WithBot.coe_le_coe.mpr (h₂ (by omega))

/-- When there is one extra column, every omission leaves a matching of all
row maxima for the same normalized weights. -/
theorem scale (a : I → J → WithBot ℝ) (hj : Fintype.card J = Fintype.card I + 1) :
    ∃ (e : Option I ≃ J) (c : Option I → WithBot ℝ), (∀ j, c j ≤ 0) ∧ c none = 0 ∧
      (∀ i j, c j + a i (e j) ≤ c (some i) + a i (e (some i))) ∧
      ∀ k, ∃ p : Perm (Option I), p none = k ∧
        ∀ i, c (p (some i)) + a i (e (p (some i))) = c (some i) + a i (e (some i)) := by
  obtain ⟨e,L,hl,he,hm,hp⟩ := flexible_assignment (fun i j => lift (a i j)) hj
  refine ⟨e, val ∘ L, ?_, by simp [he,val], fun i j => lower_le (hl _) (hl _) (hm i j), ?_⟩
  · exact fun j => val_nonpos (hl j)
  · intro k
    obtain ⟨p,hk,hp⟩ := hp k
    refine ⟨p,hk, fun i => le_antisymm ?_ ?_⟩
    · exact lower_le (hl _) (hl _) (hp i).le
    · exact lower_le (hl _) (hl _) (hp i).ge

/-- The square case of Lemma 1 of arXiv:0804.1361. Row `i` attains its
maximum in column `σ i`, which has weight `c i`. -/
theorem square [Nonempty I] (a : I → I → WithBot ℝ) :
    ∃ (σ : Perm I) (c : I → WithBot ℝ), univ.sup c = 0 ∧
      ∀ i j, c j + a i (σ j) ≤ c i + a i (σ i) := by
  let b (i : I) (j : Option I) := lift (j.elim ⊥ (a i))
  obtain ⟨e,L,_,_,hm,hp⟩ := flexible_assignment b (by simp)
  obtain ⟨p,hk,hp⟩ := hp (e.symm none)
  let σ := (p.trans e).removeNone
  have he (i) : e (p (some i)) = some (σ i) := by
    symm
    apply removeNone_some
    have hx : (p.trans e) none = none := by simp [hk]
    cases h : (p.trans e) (some i) with
    | none => exact (Option.some_ne_none _ ((p.trans e).injective (h.trans hx.symm))).elim
    | some x => exact ⟨x,rfl⟩
  let l (i) := L (p (some i))
  obtain ⟨k,hk',hmax⟩ := exists_max_image univ l univ_nonempty
  have hl (i) := sub_nonpos.mpr (hmax i (mem_univ _))
  refine ⟨σ, fun i => val (l i - l k), le_antisymm ?_ ?_, ?_⟩
  · exact Finset.sup_le fun i _ => val_nonpos (hl i)
  · exact le_trans (by simp [val] : 0 ≤ val (l k - l k))
      (Finset.le_sup (f := fun i => val (l i - l k)) hk')
  · intro i j
    apply lower_le (hl j) (hl i)
    rw [sub_add_eq_add_sub, sub_add_eq_add_sub]
    apply sub_le_sub _ le_rfl
    have h := (hm i (p (some j))).trans_eq (hp i).symm
    rwa [he,he] at h

end TopComb.MaxPlus
