module

public import NeuralCodes.GridWord

/-!
# Agreement of the grid output with the binary formula encoding

Numbering the sites in row order gives the same literal indices in the block writer
and in the finite formula. The two traversals of the cells also give the same clause order.
-/

@[expose] public section

namespace NeuralCodes.Cook

variable {T : Type} [Fintype T] {s : ℕ}

theorem cellVar_val {B : Type} [Fintype B] (i j : Fin s) (b : B) :
    (cellVar i j b).val = address s i.val j.val b := by
  simp [cellVar, address, finProdFinEquiv, Nat.mul_comm, Nat.add_comm]

private theorem range_eq (s : ℕ) : List.range s = (List.finRange s).map Fin.val := by
  apply List.ext_getElem <;> simp

private theorem blocks_triples {m : ℕ} (L : List (Clause (Fin m))) :
    SAT.blocks (SAT.triples L) = L.flatMap (clauseBits Fin.val) := by
  simp only [SAT.blocks, SAT.triples, SAT.literalIndex, List.flatMap_assoc, List.flatMap_cons,
    List.flatMap_nil, List.append_nil]
  apply List.flatMap_congr
  intro C _
  simp only [clauseBits, block, List.append_assoc]

private theorem clauseBits_ren {m : ℕ} {V : Type} (f : V → Fin m) (C : Clause V) :
    clauseBits Fin.val (ren f C) = clauseBits (fun x => (f x).val) C := rfl

private theorem site_eq (R : System T) (w : List Bool) (i j : Fin s) :
    (localList R w i j).flatMap (clauseBits Fin.val) = siteBits R w s i.val j.val := by
  simp only [localList, List.flatMap_map, clauseBits_ren, cellVar_val, siteBits]

private theorem across_eq (R : System T) (i j k : Fin s) :
    (across R i j k).flatMap (clauseBits Fin.val) =
      if j.val + 1 = k.val then pairBits R.horiz s i.val j.val i.val k.val else [] := by
  unfold across
  split
  · simp only [List.flatMap_map, clauseBits_ren, apply_ite Fin.val, cellVar_val, pairBits]
  · simp

private theorem down_eq (R : System T) (i j k : Fin s) :
    (downList R i j k).flatMap (clauseBits Fin.val) =
      if i.val + 1 = k.val then pairBits R.vert s i.val j.val k.val j.val else [] := by
  unfold downList
  split
  · simp only [List.flatMap_map, clauseBits_ren, apply_ite Fin.val, cellVar_val, pairBits]
  · simp

/-- The block writer outputs exactly the encoding of the finite tableau formula. -/
theorem gridBits_eq (R : System T) (w : List Bool) (s : ℕ) :
    gridBits R w s = SAT.encode (gridInstance R w s) := by
  rw [SAT.encode, SAT.Instance.entries, gridInstance]
  simp only [List.ofFn_get]
  change gridBits R w s =
    block (s * s * Fintype.card (Tag T)) ++ SAT.blocks (SAT.triples (gridList R w s))
  rw [blocks_triples]
  simp only [gridList, gridBits, range_eq, List.flatMap_map, List.flatMap_assoc,
    List.flatMap_append, site_eq, across_eq, down_eq]

end NeuralCodes.Cook
