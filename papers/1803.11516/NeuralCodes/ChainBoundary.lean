module

public import NeuralCodes.ChainLists

/-!
# Alternating boundaries of signed face lists

Each distinct vertex contributes one deletion. Its sign uses the number of
distinct smaller vertices in the whole face. The order of the supplied list
and repetitions of a vertex therefore have no effect on the boundary.
-/

@[expose] public section

namespace NeuralCodes.Cells

open TopComb.SetChain

/-- Delete every occurrence of a vertex and update the coefficient by its position. -/
def deleted (p : List ℕ × Bool) (v : ℕ) : List ℕ × Bool :=
  (p.1.filter fun u => decide (u ≠ v),
    if (p.1.filter fun u => decide (u < v)).toFinset.card % 2 = 0 then p.2 else !p.2)

/-- The augmented boundary of a signed list of faces. -/
def boundary (l : Terms) : Terms :=
  l.flatMap fun p => p.1.dedup.map (deleted p)

open Primrec

private theorem filter_vertices {X : Type} [Primcodable X] {f : X → List ℕ} {p : X × ℕ → Prop}
    [DecidablePred p] (hf : Primrec f) (hp : PrimrecPred p) :
    Primrec (fun x => (f x).filter fun u => decide (p (x, u))) := by
  simp only [← List.filterMap_eq_filter]
  refine Primrec.listFilterMap hf ?_
  simp only [Primrec₂, Option.guard, decide_eq_true_eq]
  exact Primrec.ite hp (Primrec.option_some.comp .snd) (.const none)

private theorem deleted_prim : Primrec₂ deleted := by
  let X := (List ℕ × Bool) × ℕ
  have hlist : Primrec (fun q : X => q.1.1) := fst.comp fst
  have hbit : Primrec (fun q : X => q.1.2) := snd.comp fst
  have hlt : Primrec (fun q : X => q.1.1.filter fun u => decide (u < q.2)) :=
    filter_vertices hlist (nat_lt.comp snd (snd.comp fst))
  have hne : Primrec (fun q : X => q.1.1.filter fun u => decide (u ≠ q.2)) :=
    filter_vertices hlist (Primrec.eq.comp snd (snd.comp fst)).not
  have hp := nat_mod.comp (face_card_prim.comp hlt) (const 2)
  exact hne.pair (Primrec.ite (Primrec.eq.comp hp (const 0)) hbit (Primrec.not.comp hbit))

theorem boundary_prim : Primrec boundary :=
  list_flatMap .id ((list_map (primrec_dedup.comp fst) deleted_prim).comp snd).to₂

private theorem erase_set (p : List ℕ × Bool) (v : ℕ) :
    (deleted p v).1.toFinset = p.1.toFinset.erase v := by
  ext i
  simp [deleted, and_comm]

private theorem sign_deleted (p : List ℕ × Bool) (v : ℕ) :
    sign (deleted p v).2 = sign p.2 * sgn ℤ p.1.toFinset v := by
  have he : (p.1.filter fun u => decide (u < v)).toFinset = p.1.toFinset.filter (· < v) := by
    ext i
    simp
  simp only [deleted, he, sgn, pos, neg_one_pow_eq_ite, Nat.even_iff]
  split_ifs <;> cases h : p.2 <;> simp [sign]

private theorem one_face (p : List ℕ × Bool) :
    value (p.1.dedup.map (deleted p)) =
      bd ℤ (Finsupp.single p.1.toFinset (sign p.2)) := by
  rw [value, List.map_map, ← List.sum_toFinset _ (List.nodup_dedup _), List.toFinset_dedup,
    bd_single, bdFace, Finset.smul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [Function.comp_apply, erase_set, sign_deleted, Finsupp.smul_single,
    Int.zsmul_eq_mul, mul_one]

/-- The primitive recursive boundary computes the integral simplicial boundary. -/
theorem value_boundary (l : Terms) : value (boundary l) = bd ℤ (value l) := by
  induction l with
  | nil => simp [boundary, value_nil]
  | cons p l ih =>
    change value (p.1.dedup.map (deleted p) ++ boundary l) = _
    rw [value_append, one_face, ih, value_cons, map_add]

end NeuralCodes.Cells
