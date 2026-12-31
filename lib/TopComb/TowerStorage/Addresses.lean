module

public import TopComb.TowerStorage.Pack
public import TopComb.TowerStorage.Sparse

/-!
# Addressing a list of simplex records

Sorting and packing a simplex of width b costs at most b² + 4b
operations. The index has at most b digits. Validation of the address
table permits arbitrary initial contents even when very few addresses
occur in the batch.
-/

@[expose] public section

universe u v w

namespace TopComb.TowerStorage

namespace Key

variable {m b : ℕ}

/-- Address of an unordered simplex of bounded width. -/
def address (σ : Finset (Fin m)) (hb : σ.card ≤ b) : Fin ((m+1)^b) :=
  ⟨pack (σ.sort (· ≤ ·)),(pack_bound _).trans_le
    (Nat.pow_le_pow_right (Nat.succ_pos _) (by simpa using hb))⟩

theorem address_eq {σ τ : Finset (Fin m)} (hσ : σ.card ≤ b) (hτ : τ.card ≤ b) :
    address σ hσ = address τ hτ ↔ σ = τ := by
  constructor
  · intro he
    have hh := pack_inj (show pack (σ.sort (· ≤ ·)) = pack (τ.sort (· ≤ ·))
      from congrArg Fin.val he)
    simpa using congrArg List.toFinset hh
  rintro rfl
  rfl

/-- Compute a key directly from the list of IDs, with one digit read,
one multiplication and two additions per packed vertex. -/
def encodeList (L : List (Fin m)) : ℕ × ℕ :=
  let t := order L
  (pack t.1,t.2 + 4 * L.length)

theorem encodeList_spec (L : List (Fin m)) (h : L.Nodup) (hb : L.length ≤ b) :
    (encodeList L).1 = (address L.toFinset ((List.toFinset_card_le L).trans hb)).val ∧
    (encodeList L).2 ≤ b^2 + 4*b := by
  refine ⟨?_,Nat.add_le_add ((order_spec _).2.trans (Nat.pow_le_pow_left hb 2))
    (Nat.mul_le_mul_left _ hb)⟩
  simp only [encodeList,address,order_eq L h]

end Key

namespace Store

variable {n : ℕ} {α : Type u} {β : Type v} (addr : α ↪ Fin n)

/-- Load all records, preserving the first value on a repeated key. -/
def load (h : Vector ℕ n) (L : List (α × β)) : Store n β :=
  fill h L.length (L.map fun r => (addr r.1,r.2))

theorem load_size (h : Vector ℕ n) (L : List (α × β)) :
    (load addr h L).data.size = L.length := by
  rw [load,fill_size,List.length_map]

/-- The stored table agrees with list lookup, including repeated keys. -/
theorem load_get [BEq α] [LawfulBEq α]
    (h : Vector ℕ n) (L : List (α × β)) (x : α) :
    (load addr h L).get (addr x) = L.lookup x := by
  rw [load,fill_get]
  induction L with
  | nil => rfl
  | cons r L ih =>
    rcases r with ⟨y,w⟩
    by_cases he : x = y
    · subst y; simp [List.lookup]
    have hn : (x == y) = false := by simpa
    have ha : (addr x == addr y) = false := by simpa
    simp [List.lookup,hn,ha,ih]

theorem load_formula (h : Vector ℕ n) (f : α → β) (L : List α)
    {x : α} (hx : x ∈ L) :
    (load addr h (L.map fun i => (i,f i))).get (addr x) = some (f x) := by
  classical
  rw [load_get]
  induction L with
  | nil => simp at hx
  | cons i L ih =>
    by_cases he : x = i
    · subst i; simp
    have hn : (x == i) = false := by simpa
    simp [List.lookup,hn,ih ((List.mem_cons.mp hx).resolve_left he)]

end Store

end TopComb.TowerStorage
