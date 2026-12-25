module

public import TopComb.Cohomology.DoubleCover.Norm
public import TopComb.Cohomology.ModTwo.SteenrodSquares

@[expose] public section

/-!
# The norm of a pulled-back class and the Steenrod squares

For a principal double cover `p : E → B` with characteristic class `w₁` and a class `c ∈ Hʲ(B; 𝔽₂)`

`N(p^* c) = ∑ᵢ w₁ʲ⁻ⁱ ⌣ Sqⁱ c`  (`cls_norm_pull`),

and `N(1) = 1` (`norm_one`). For the antipodal covers this is Steenrod's definition of the squares
by the diagonal `X × ℝP^∞ → (X × X × S^∞)/±`.

Source: N. E. Steenrod and D. B. A. Epstein, *Cohomology operations* (1962), Chapter VII; for the
norm L. Evens, *A generalization of the transfer map in the cohomology of groups* (1963).
-/

noncomputable section

namespace TopComb.Height.DoubleCover

open CategoryTheory Topology TauCeti MonoidalCategory
open Steenrod (Cochains cobd pullC ndiag cupWith LabelledInvolution)
open TopComb.Postnikov (pull)
open scoped Simplicial

variable {E B : Type} [TopologicalSpace E] [TopologicalSpace B] [MulAction ℤˣ E]
variable {p : C(E, B)} (hp : IsQuotientCoveringMap p ℤˣ)

/-- **The product with `w₁`** of the class of a family `c` of the base: it is represented by a
family whose pullback is the product of the pullback of `c` with the coboundary of the labels. -/
theorem w₁_cup_famClass (n : ℕ) {c c' : Cochains (Sing B)} (h : cobd c = 0) (h' : cobd c' = 0)
    (e : pullC (singMap p) c' = (involution hp (chosenLabel hp)).edge (pullC (singMap p) c)) :
    cup (show 1 + n = n + 1 by omega) (w₁ hp) (famClass n c h) = famClass (n + 1) c' h' := by
  refine ((TopCat.of B).singularCup_homologyπ F (λ_ R).inv (λ_ R).hom 1 n (n + 1) (by omega)
    (cocycle hp (chosenLabel hp)) (famCycle n c h)).trans ?_
  refine congrArg ((Cx (Sing B)).homologyπ (n + 1))
    (HomologicalComplex.moduleCat_iCycles_injective _ _ ?_)
  apply cochain_ext
  intro s
  obtain ⟨t, rfl⟩ := simplex_surj hp (n + 1) s
  refine (valC_cocycle_cup hp (chosenLabel hp) (famCycle n c h) t).trans ?_
  rw [iCycles_famCycle, valC_famCochain]
  refine Eq.trans ?_ (congrFun (congrFun e (n + 1)) t).symm
  rw [LabelledInvolution.edge_succ, cycleValue, iCycles_famCycle, valC_famCochain, sub_eq_add_neg,
    CharTwo.neg_eq, add_comm]
  have h0 : vertexAt (Steenrod.firstVertex t) 0 = vertexAt t 0 := vertexAt_face t (Steenrod.vtx _) 0
  have h1 : vertexAt (Steenrod.firstVertex ((Sing E).δ 0 t)) 0 = vertexAt t 1 :=
    (vertexAt_face _ (Steenrod.vtx _) 0).trans (vertexAt_face t (SimplexCategory.δ 0) 0)
  change _ = ((chosenLabel hp).value (vertexAt (Steenrod.firstVertex t) 0) +
    (chosenLabel hp).value (vertexAt (Steenrod.firstVertex ((Sing E).δ 0 t)) 0)) * _
  rw [h0, h1]
  rfl

/-- The cochain `∑ᵢ (δℓ)ⁱ ∪ bᵢ` on the base, for a sequence `b` of families of the base. -/
def descentFam (b : ℕ → Cochains (Sing B)) : Cochains (Sing B) :=
  descendFam hp ((involution hp (chosenLabel hp)).descent fun i => pullC (singMap p) (b i))

/-- The pullback of a family of the base is invariant. -/
theorem swap_pullC (c : Cochains (Sing B)) :
    (involution hp (chosenLabel hp)).swap (pullC (singMap p) c) = pullC (singMap p) c :=
  funext fun n => funext fun s => congrArg (c n) (project_deck hp (-1) n s)

theorem pullC_descentFam (b : ℕ → Cochains (Sing B)) : pullC (singMap p) (descentFam hp b) =
    (involution hp (chosenLabel hp)).descent fun i => pullC (singMap p) (b i) :=
  pullC_descendFam hp (LabelledInvolution.swap_descent _ _)

theorem cobd_descentFam {b : ℕ → Cochains (Sing B)} (hb : ∀ i, cobd (b i) = 0) :
    cobd (descentFam hp b) = 0 := by
  let I := involution hp (chosenLabel hp)
  refine cobd_descendFam_eq_zero hp (I.swap_descent _) ?_
  have h : I.total (fun i => pullC (singMap p) (b i)) = 0 := by
    funext i
    cases i with
    | zero =>
      change cobd (pullC (singMap p) (b 0)) = 0
      rw [Steenrod.cobd_pullC, hb]
      rfl
    | succ i =>
      change cobd (pullC (singMap p) (b (i + 1))) + I.sym (pullC (singMap p) (b i)) = 0
      rw [Steenrod.cobd_pullC, hb, I.sym_eq_zero (swap_pullC hp _)]
      rfl
  rw [← I.descent_total, h, LabelledInvolution.descent, I.sumSeq_zero, map_zero, map_zero]

/-- The class of `∑ᵢ (δℓ)ⁱ ∪ bᵢ` is `∑ᵢ w₁ⁱ ⌣ [bᵢ]`. -/
theorem cls_famClass_descentFam (n : ℕ) (b : ℕ → Cochains (Sing B)) (hb : ∀ i, cobd (b i) = 0) :
    (cls n (famClass n (descentFam hp b) (cobd_descentFam hp hb)) : HRing B) =
      ∑ i ∈ Finset.range (n + 1), cls 1 (w₁ hp) ^ i *
        cls (n - i) (famClass (n - i) (b i) (hb i)) := by
  let I := involution hp (chosenLabel hp)
  have hrec (b : ℕ → Cochains (Sing B)) : pullC (singMap p) (descentFam hp b) =
      pullC (singMap p) (b 0) + I.edge (pullC (singMap p) (descentFam hp fun i => b (i + 1))) := by
    rw [pullC_descentFam, pullC_descentFam]
    exact I.descent_eq_of_invariant _ (swap_pullC hp _)
  induction n generalizing b with
  | zero =>
    rw [Finset.sum_range_one, pow_zero, one_mul]
    refine congrArg _ (famClass_congr 0 ?_ _ _)
    funext s
    obtain ⟨t, rfl⟩ := simplex_surj hp 0 s
    exact (congrFun (congrFun (hrec b) 0) t).trans (add_zero _)
  | succ n ih =>
    let c := descentFam hp fun i => b (i + 1)
    have hc : cobd c = 0 := cobd_descentFam hp fun i => hb (i + 1)
    let d := descendFam hp (I.edge (pullC (singMap p) c))
    have hinv : I.swap (I.edge (pullC (singMap p) c)) = I.edge (pullC (singMap p) c) := by
      rw [I.swap_edge, swap_pullC]
    have hd : cobd d = 0 := cobd_descendFam_eq_zero hp hinv (by
      rw [I.cobd_edge, Steenrod.cobd_pullC, hc]
      exact map_zero _)
    have hd' : pullC (singMap p) d = I.edge (pullC (singMap p) c) := pullC_descendFam hp hinv
    have hs : descentFam hp b = b 0 + d := pullC_injective hp (by
      rw [hrec, Steenrod.pullC_add, hd'])
    have h1 : famClass (n + 1) (descentFam hp b) (cobd_descentFam hp hb) =
        famClass (n + 1) (b 0) (hb 0) +
          cup (show 1 + n = n + 1 by omega) (w₁ hp) (famClass n c hc) := by
      rw [w₁_cup_famClass hp n hc hd hd', ← famClass_add (n + 1) (hb 0) hd (by
        rw [map_add, hb 0, hd, add_zero])]
      exact famClass_congr _ (congrFun hs _) _ _
    rw [h1, map_add, ← cls_mul, ih (fun i => b (i + 1)) fun i => hb (i + 1),
      Finset.sum_range_succ' _ (n + 1), pow_zero, one_mul, add_comm, Finset.mul_sum]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => ?_) rfl
    rw [pow_succ', mul_assoc, cls_famClass_congr (show n - i = n + 1 - (i + 1) by omega)]

/-- **The norm of a class that comes from the base**: `N(p^* c) = ∑ᵢ w₁ʲ⁻ⁱ ⌣ Sqⁱ c` for
`c ∈ Hʲ(B; 𝔽₂)`, an equation in the ring `H^*(B; 𝔽₂)`. -/
theorem cls_norm_pull (j : ℕ) (c : H B j) :
    (cls (2 * j) (norm hp j (pull p R j c)) : HRing B) =
      ∑ i ∈ Finset.range (j + 1), cls 1 (w₁ hp) ^ (j - i) * cls (j + i) (sq i c) := by
  let l := chosenLabel hp
  obtain ⟨y, hy, h, rfl⟩ := exists_famClass_eq c
  let b (i : ℕ) : Cochains (Sing B) := cupWith ndiag i y y
  have hb (i : ℕ) : cobd (b i) = 0 := cobd_square i h
  have hz : cobd (pullC (singMap p) y) = 0 := by
    rw [Steenrod.cobd_pullC, h]
    rfl
  have hz' : ∀ m ≠ j, pullC (singMap p) y m = 0 := fun m hm => funext fun s =>
    congrFun (hy m hm) _
  have e : normFam hp l (pullC (singMap p) y) = descentFam hp b := by
    refine congrArg (fun a => descendFam hp ((involution hp l).descent a)) (funext fun i => ?_)
    change cupWith ndiag i _ ((involution hp l).swap _) = _
    rw [swap_pullC, Steenrod.cupWith_pull]
  have h1 : famClass (2 * j) (normFam hp l (pullC (singMap p) y)) (cobd_normFam hp l hz) =
      famClass (2 * j) (descentFam hp b) (cobd_descentFam hp hb) :=
    famClass_congr _ (congrFun e _) _ _
  rw [pull_famClass p j h hz, norm_famClass hp l hz' hz, h1, cls_famClass_descentFam hp _ b hb,
    ← Finset.sum_range_reflect _ (j + 1), show 2 * j + 1 = (j + 1) + j by omega,
    Finset.sum_range_add]
  have h2 : ∑ i ∈ Finset.range j, (cls 1 (w₁ hp) : HRing B) ^ (j + 1 + i) *
      cls (2 * j - (j + 1 + i)) (famClass (2 * j - (j + 1 + i)) (b (j + 1 + i)) (hb _)) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [famClass_zero _ (congrFun (Steenrod.cupWith_ndiag_eq_zero hy hy
      (Or.inl (show j < j + 1 + i by omega))) _), map_zero, mul_zero]
  rw [h2, add_zero]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [cls_famClass_square hi' (show 2 * j - i + i = 2 * j by omega) hy h,
    show j + 1 - 1 - i = j - i by omega, Nat.sub_sub_self hi']

/-- **The norm of the unit class is the unit class.** -/
@[simp] theorem norm_one : norm hp 0 (one E) = one B := by
  apply cls_injective (2 * 0)
  have h := cls_norm_pull hp 0 (one B)
  rw [pull_one, Finset.sum_range_one, pow_zero, one_mul, sq_zero_eq] at h
  exact h

end TopComb.Height.DoubleCover
