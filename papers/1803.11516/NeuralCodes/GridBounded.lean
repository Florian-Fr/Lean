module

public import NeuralCodes.GridPrimrec

/-!
# Searching the vertex labels at a given grid size

The grid size alone bounds the search for a contraction of a fixed complex.
Enumerate all labellings on the box times the time interval. An arbitrary successful
table can be restricted to these keys, replacing out-of-range labels off the complex
by zero.
-/

@[expose] public section

namespace NeuralCodes.Grid

abbrev Index := List ℕ × ℕ

def keys (n m : ℕ) : List Index :=
  (tuples n m).flatMap fun q => (List.range (m + 1)).map fun t => (q, t)

def tables (n : ℕ) (ks : List Index) : List Table :=
  ks.foldr (fun k acc => acc.flatMap fun T => (List.range n).map fun i => (k, i) :: T) [[]]

open Primrec in
private theorem primrec_keys : Primrec₂ keys :=
  list_flatMap (primrec_tuples.comp fst snd)
    (list_map (list_range.comp (Primrec.succ.comp (snd.comp fst)))
      ((snd.comp fst).pair snd))

open Primrec in
private theorem primrec_tables : Primrec₂ tables := by
  have step : Primrec₂ fun (p : ℕ × List Index) (a : Index × List Table) =>
      a.2.flatMap fun T => (List.range p.1).map fun i => (a.1, i) :: T :=
    list_flatMap (snd.comp snd)
      (list_map (list_range.comp (fst.comp (fst.comp fst)))
        (list_cons.comp ((fst.comp (snd.comp (fst.comp fst))).pair snd) (snd.comp fst)))
  exact list_foldr snd (const [[]]) step

private theorem map_mem_tables (n : ℕ) (ks : List Index) (f : Index → ℕ)
    (hf : ∀ k, f k < n) :
    ks.map (fun k => (k, f k)) ∈ tables n ks := by
  induction ks with
  | nil => exact List.mem_cons_self
  | cons k ks ih =>
    rw [tables, List.foldr_cons]
    exact List.mem_flatMap.mpr ⟨_, ih, List.mem_map.mpr ⟨f k, List.mem_range.mpr (hf k), rfl⟩⟩

private theorem lookup_map (ks : List Index) (f : Index → ℕ) (k : Index) (hk : k ∈ ks) :
    (ks.map (fun j => (j, f j))).lookup k = some (f k) := by
  induction ks with
  | nil => contradiction
  | cons i ks ih =>
    rw [List.map_cons, List.lookup_cons]
    by_cases he : k = i
    · simp [he]
    rw [beq_eq_false_iff_ne.mpr he]
    exact ih ((List.mem_cons.mp hk).resolve_left he)

private theorem restrict_table {L : Rows} {n m v : ℕ} {T : Table} (h : Check L n m v T) :
    ∃ T' ∈ tables n (keys n m), Check L n m v T' := by
  let f (k : Index) := if label T k.1 k.2 < n then label T k.1 k.2 else 0
  have hf (k : Index) : f k < n := by
    unfold f
    split
    · assumption
    · exact Nat.zero_lt_of_lt h.2.1
  let T' := (keys n m).map fun k => (k, f k)
  have he (q : List ℕ) (hq : q ∈ tuples n m) (hn : IsNode L m q) (t : ℕ) (ht : t ≤ m) :
      label T' q t = label T q t := by
    have hk : (q, t) ∈ keys n m :=
      List.mem_flatMap.mpr ⟨_, hq, List.mem_map.mpr
        ⟨t, List.mem_range.mpr (Nat.lt_succ_of_le ht), rfl⟩⟩
    have hl : label T q t < n := ((h.2.2.2 q hq hn).2.2 t ht).1
    unfold label T'
    rw [lookup_map _ _ _ hk, Option.getD_some]
    exact ite_eq_left hl
  refine ⟨T', map_mem_tables n _ f hf, h.1, h.2.1, h.2.2.1, ?_⟩
  intro q hq hn
  obtain ⟨hstart, hend, hnear⟩ := h.2.2.2 q hq hn
  rw [he q hq hn 0 (Nat.zero_le _), he q hq hn m le_rfl]
  refine ⟨hstart, hend, fun t ht => ?_⟩
  obtain ⟨hl, σ, hσ, hs⟩ := hnear t ht
  rw [he q hq hn t ht]
  refine ⟨hl, σ, hσ, fun r hr hrn u hu hq' ht' => ?_⟩
  rw [he r hr hrn u hu]
  exact hs r hr hrn u hu hq' ht'

/-- Search for a contraction at one prescribed grid size. -/
def hasWitness (L : Rows) (n m : ℕ) : Bool :=
  (List.range n).any fun v => (tables n (keys n m)).any fun T => checkBool L n m v T

/-- At a prescribed grid size, it suffices to search the finite set of assignments
on the entire box. -/
theorem hasWitness_iff (L : Rows) (n m : ℕ) :
    hasWitness L n m = true ↔ ∃ v table, Check L n m v table := by
  simp only [hasWitness, List.any_eq_true, List.mem_range, checkBool_eq_true_iff]
  constructor
  · rintro ⟨v, -, T, -, h⟩
    exact ⟨v, T, h⟩
  · rintro ⟨v, T, h⟩
    exact ⟨v, h.2.1, restrict_table h⟩

open Primrec in
/-- The enumeration at a prescribed grid size is primitive recursive. -/
theorem primrec_hasWitnessBool : Primrec fun x : Rows × ℕ × ℕ => hasWitness x.1 x.2.1 x.2.2 := by
  have ht : Primrec fun x : Rows × ℕ × ℕ => tables x.2.1 (keys x.2.1 x.2.2) :=
    primrec_tables.comp (fst.comp snd) (primrec_keys.comp (fst.comp snd) (snd.comp snd))
  apply list_any (list_range.comp (fst.comp snd))
  apply list_any (ht.comp fst)
  exact primrec_checkBool.comp ((fst.comp (fst.comp fst)).pair
    ((fst.comp (snd.comp (fst.comp fst))).pair
      ((snd.comp (snd.comp (fst.comp fst))).pair ((snd.comp fst).pair snd))))

/-- The grid size is the only parameter of the contraction witness that requires
unbounded search once the vertex set is fixed. -/
theorem primrec_hasWitness : PrimrecPred (fun x : Rows × ℕ × ℕ =>
    ∃ v table, Check x.1 x.2.1 x.2.2 v table) :=
  (Primrec.eq.comp primrec_hasWitnessBool (Primrec.const true)).of_eq
    fun x => hasWitness_iff x.1 x.2.1 x.2.2

end NeuralCodes.Grid
