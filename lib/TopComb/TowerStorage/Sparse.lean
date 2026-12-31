module

public import Mathlib.Data.Fintype.EquivFin

/-!
# Sparse direct addressing with arbitrary initial words

A write appends a tagged value to a dense array and records the slot
in the address table. A read validates the slot by its tag. No initial
contents of the address table have to be chosen or cleared. The dense
array starts empty with capacity equal to the number of writes.
-/

@[expose] public section

universe u v w

namespace TopComb.TowerStorage

/-- Direct-address storage. The hints can contain arbitrary words. -/
structure Store (n : ℕ) (α : Type u) where
  /-- The proposed slot for each possible key. -/
  hint : Vector ℕ n
  /-- The written records, tagged by their keys. -/
  data : Array (Fin n × α)

namespace Store

variable {n : ℕ} {α : Type u}

/-- Reserve slots for `m` writes. -/
def start (h : Vector ℕ n) (m : ℕ) : Store n α :=
  ⟨h, Array.emptyWithCapacity m⟩

/-- Bounds-check the hint, then check the key in the indicated slot. -/
def get (D : Store n α) (x : Fin n) : Option α :=
  match D.data[D.hint[x.val]]? with
  | none => none
  | some (y,v) => if x = y then some v else none

/-- A hint read, a bounds test and optionally a tag read, comparison and value read. -/
def probes (D : Store n α) (x : Fin n) : ℕ :=
  match D.data[D.hint[x.val]]? with
  | none => 2
  | some (y,_) => if x = y then 5 else 4

theorem probes_le (D : Store n α) (x : Fin n) : D.probes x ≤ 5 := by
  unfold probes
  split <;> first | decide | split <;> decide

/-- One hint write, two fields of a record and the dense cursor. -/
def put (D : Store n α) (x : Fin n) (v : α) : Store n α :=
  ⟨D.hint.set x.val D.data.size,D.data.push (x,v)⟩

theorem start_get (h : Vector ℕ n) (m : ℕ) (x : Fin n) :
    (start (α := α) h m).get x = none := by
  simp [get,start]

theorem put_get (D : Store n α) (x y : Fin n) (v : α) :
    (D.put x v).get y = if y = x then some v else D.get y := by
  by_cases h : y = x
  · subst y
    simp [put,get]
  have he : x.val ≠ y.val := fun he => h (Fin.ext he.symm)
  simp only [get,put,Vector.getElem_set,ite_eq_right he,Array.getElem?_push,ite_eq_right h]
  by_cases hh : D.hint[y.val] = D.data.size
  · simp [hh,h]
  simp [hh]

/-- Write a reversed list of records. -/
def fill (h : Vector ℕ n) (m : ℕ) : List (Fin n × α) → Store n α
  | [] => start h m
  | (x,v) :: t => (fill h m t).put x v

theorem fill_size (h : Vector ℕ n) (m : ℕ) (L : List (Fin n × α)) :
    (fill h m L).data.size = L.length := by
  induction L with
  | nil => simp [fill,start]
  | cons e L ih =>
    rcases e with ⟨x,v⟩
    simp [fill,put,ih]

/-- The cursor is below capacity at every write. -/
theorem slot_free (h : Vector ℕ n) (m : ℕ) (L : List (Fin n × α))
    (hm : L.length < m) : (fill h m L).data.size < m := by
  rwa [fill_size]

theorem fill_get (h : Vector ℕ n) (m : ℕ) (L : List (Fin n × α)) (x : Fin n) :
    (fill h m L).get x = L.lookup x := by
  induction L with
  | nil => rw [fill,start_get]; rfl
  | cons e L ih =>
    rcases e with ⟨y,v⟩
    rw [fill,put_get,ih]
    by_cases he : x = y
    · simp [List.lookup,he]
    have hn : (x == y) = false := by simpa using he
    simp [List.lookup,he,hn]

end Store

end TopComb.TowerStorage
