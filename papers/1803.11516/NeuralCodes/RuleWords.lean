module

public import NeuralCodes.RulePresentation
public import NeuralCodes.RulePropagation
public import Mathlib.Computability.Primrec.List

/-!
# Signed words for the marker relation

At position `2 ^ n` the state letter is conjugated by that many copies of the
translation letter. The commutator of this conjugate with the marker represents
the identity precisely when the state is marked.
-/

@[expose] public section

namespace NeuralCodes.Counter

/-- A signed word represents the identity in a group given by relators `S`.
The sign `true` means a generator and `false` its inverse. -/
def TrivialWord {A : Type} (S : Set (FreeGroup A)) (w : List (A × Bool)) : Prop :=
  PresentedGroup.mk S (FreeGroup.mk w) = 1

private theorem replicate_prim {A : Type} [Primcodable A] (a : A) :
    Primrec (fun n => List.replicate n a) := by
  have h : Primrec₂ (fun (_ : ℕ) (w : List A) => a :: w) :=
    (Primrec.list_cons.comp (.const a) .snd).to₂
  apply (Primrec.nat_rec₁ [] h).of_eq
  intro n
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, ← ih]

/-- Inverting a signed word reverses it and switches every sign. -/
theorem inverse_prim {A : Type} [Primcodable A] :
    Primrec (@FreeGroup.invRev A) :=
  Primrec.list_reverse.comp (Primrec.list_map .id
    (((Primrec.fst.pair (Primrec.not.comp Primrec.snd)).comp Primrec.snd).to₂))

variable {Q E : Type}

def shifts (Q E : Type) (n : ℕ) : List (Gen Q E × Bool) :=
  (List.replicate (2 ^ n) [(.a, true)]).flatten

def stateWord (E : Type) (i : Q) (n : ℕ) : List (Gen Q E × Bool) :=
  FreeGroup.invRev (shifts Q E n) ++ [(.q i, true)] ++ shifts Q E n

/-- The commutator of a translated state letter with the marker. -/
def markerWord (E : Type) (i : Q) (n : ℕ) : List (Gen Q E × Bool) :=
  (stateWord E i n ++ [(.z, true)]) ++ FreeGroup.invRev ([(.z, true)] ++ stateWord E i n)

theorem markerWord_prim [Primcodable (Gen Q E)] (i : Q) :
    Primrec (markerWord E i) := by
  have hpow : Primrec₂ (fun a b : ℕ => a ^ b) :=
    Primrec₂.unpaired.mp (Primrec.nat_iff.mpr Nat.Primrec.pow)
  have hs : Primrec (shifts Q E) :=
    Primrec.list_flatten.comp ((replicate_prim [(Gen.a, true)]).comp (hpow.comp (.const 2) .id))
  have ht : Primrec (stateWord E i) :=
    Primrec.list_append.comp
      (Primrec.list_append.comp (inverse_prim.comp hs) (.const [(Gen.q i, true)])) hs
  exact Primrec.list_append.comp (Primrec.list_append.comp ht (.const [(Gen.z, true)]))
    (inverse_prim.comp (Primrec.list_append.comp (.const [(Gen.z, true)]) ht))

private theorem shifts_eq (Q E : Type) (n : ℕ) :
    FreeGroup.mk (shifts Q E n) =
      (FreeGroup.of (Gen.a : Gen Q E)) ^ ((2 : ℤ) ^ n) := by
  have h : ((2 : ℤ) ^ n) = ((2 ^ n : ℕ) : ℤ) := by rw [Int.natCast_pow]; rfl
  rw [h, zpow_natCast, shifts, ← FreeGroup.pow_mk, FreeGroup.mk_eq_of]

/-- The marker relation in the presented group is a word problem instance. -/
theorem markerWord_iff (R : E → Rule Q) (H : Set Q) (i : Q) (n : ℕ) :
    TrivialWord (rels R H) (markerWord E i n) ↔ Marked (standard R H) i ((2 : ℤ) ^ n) := by
  simp only [TrivialWord, markerWord, stateWord, ← FreeGroup.mul_mk, ← FreeGroup.inv_mk,
    FreeGroup.mk_eq_of, shifts_eq, map_mul, map_inv, map_zpow, mul_inv_eq_one]
  rfl

/-- The family of marker queries gives a primitive recursive family of signed words. -/
theorem words [Primcodable (Gen Q E)] (R : E → Rule Q) (H : Set Q) (i : Q) :
    ∃ f : ℕ → List (Gen Q E × Bool), Primrec f ∧
      ∀ n : ℕ, TrivialWord (rels R H) (f n) ↔ Marked (standard R H) i ((2 : ℤ) ^ n) :=
  ⟨markerWord E i, markerWord_prim i, markerWord_iff R H i⟩

end NeuralCodes.Counter
