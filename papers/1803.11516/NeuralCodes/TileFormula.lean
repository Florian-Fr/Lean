module

public import NeuralCodes.TileSyntax

/-!
# Correctness of the binary 3-SAT encoding of a tiling

The variables for each grid cell occupy a consecutive block. Renaming a template
to such blocks and enumerating adjacent pairs of cells gives a formula in which the
site and adjacency constraints have the same truth values as on the grid.
-/

@[expose] public section

namespace NeuralCodes.Cook

private theorem list_sat {m : ℕ} (L : List (Clause (Fin m))) :
    SAT.Satisfiable L.get ↔ ∃ y : Fin m → Bool, ∀ C ∈ L, Holds y C := by
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨y, fun C hc => ?_⟩
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hc
    exact hy j
  · rintro ⟨y, hy⟩
    exact ⟨y, fun j => hy _ (L.get_mem j)⟩

private theorem guard_all {V : Type} (p : Prop) [Decidable p] (L : List V) (Q : V → Prop) :
    (∀ x ∈ (if p then L else []), Q x) ↔ (p → ∀ x ∈ L, Q x) := by
  by_cases hp : p <;> simp [hp]

private theorem adjacent {h : ℕ} {i j : Fin (h + 1)} (e : i.val + 1 = j.val) :
    ∃ k : Fin h, i = k.castSucc ∧ j = k.succ :=
  ⟨⟨i.val, by omega⟩, rfl, Fin.ext e.symm⟩

private theorem holds_ren {V W : Type} (y : W → Bool) (f : V → W) (C : Clause V) :
    Holds y (ren f C) ↔ Holds (fun v => y (f v)) C := Iff.rfl

private theorem cells {B : Type} [Fintype B] {s : ℕ} (x : Fin s → Fin s → B → Bool) :
    ∃ y : Fin (s * s * Fintype.card B) → Bool, ∀ i j b, y (cellVar i j b) = x i j b := by
  refine ⟨fun k =>
    let z := finProdFinEquiv.symm k
    let c := finProdFinEquiv.symm z.1
    x c.1 c.2 ((Fintype.equivFin B).symm z.2), ?_⟩
  intro i j b
  simp [cellVar]

variable {T : Type} [Fintype T]

private theorem templates (R : System T) (w : List Bool) (h : ℕ)
    (x : Fin (h + 1) → Fin (h + 1) → Tag T → Bool)
    (y : Fin ((h + 1) * (h + 1) * Fintype.card (Tag T)) → Bool)
    (hy : ∀ i j b, y (cellVar i j b) = x i j b) :
    (∀ C ∈ gridList R w (h + 1), Holds y C) ↔
    (∀ i j, ∀ C ∈ siteCNF R (decide (i.val = 0)) (decide (i.val = h)) (decide (j.val = 0))
      (decide (j.val = h)) w[j.val]?, Holds (x i j) C) ∧
    (∀ i (j : Fin h), ∀ C ∈ pairCNF R.horiz,
      Holds (fun p => if p.1 then x i j.succ p.2 else x i j.castSucc p.2) C) ∧
    (∀ (i : Fin h) j, ∀ C ∈ pairCNF R.vert,
      Holds (fun p => if p.1 then x i.succ j p.2 else x i.castSucc j p.2) C) := by
  simp only [gridList, List.forall_mem_flatMap, List.mem_finRange, forall_true_left,
    List.forall_mem_append, localList, across, downList, guard_all, List.forall_mem_map,
    holds_ren, apply_ite y, hy, Nat.succ.injEq]
  constructor
  · exact fun a => ⟨fun i j => (a i j).1, fun i j => ((a i j.castSucc).2 j.succ).1 rfl,
      fun i j => ((a i.castSucc j).2 i.succ).2 rfl⟩
  · rintro ⟨hs, hh, hv⟩ i j
    refine ⟨hs i j, fun k => ⟨?_, ?_⟩⟩
    · intro e
      obtain ⟨l, rfl, rfl⟩ := adjacent e
      exact hh i l
    · intro e
      obtain ⟨l, rfl, rfl⟩ := adjacent e
      exact hv l j

/-- The encoded 3-SAT instance is satisfiable exactly when the input admits a tiling. -/
theorem grid_iff (R : System T) (w : List Bool) (h : ℕ) :
    SAT.threeSAT (SAT.encode (gridInstance R w (h + 1))) ↔ Tiles R w h := by
  rw [SAT.threeSAT_encode, tiles_iff_cnf]
  change SAT.Satisfiable (gridList R w (h + 1)).get ↔ _
  rw [list_sat]
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨fun i j b => y (cellVar i j b), (templates R w h _ y (fun _ _ _ => rfl)).mp hy⟩
  · rintro ⟨x, hx⟩
    obtain ⟨y, hy⟩ := cells x
    exact ⟨y, (templates R w h x y hy).mpr hx⟩

end NeuralCodes.Cook
