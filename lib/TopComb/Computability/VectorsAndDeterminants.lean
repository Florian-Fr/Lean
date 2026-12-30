module

public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import TopComb.Computability.BinaryIntegers
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import all TopComb.TropicalConvexity.ColorfulProgramNPComplete

/-!
# Polynomial-time linear algebra in a fixed dimension

* `TopComb.Computability.encVec`: the encoding of vectors of a fixed length `n` by the list of the
  entries.
* `TopComb.Computability.tuples`: the list of all vectors of length `n` with entries in a list. For
  fixed `n` it is computable in polynomial time.
* `TopComb.Computability.computableInPolyTime_dotProduct`, `computableInPolyTime_det`,
  `computableInPolyTime_adjugate_mulVec`: products, determinants and adjugate matrices of a fixed
  size, with integer entries in binary.
* `TopComb.Computability.optimum`: an element of a list that is optimal for a relation.
-/

@[expose] public section

open Turing.MultiTapeTM TopComb.TropicalConvexity Matrix

namespace TopComb.Computability

variable {α β γ : Type} {enc : α ↪ List Bool} {encB : β ↪ List Bool} {n : ℕ}

/-! ### Vectors of a fixed length -/

/-- The encoding of vectors of length `n` by the list of the entries. -/
def encVec (n : ℕ) (encB : β ↪ List Bool) : (Fin n → β) ↪ List Bool :=
  ⟨fun v => encList encB (List.ofFn v), fun _ _ h =>
    List.ofFn_injective ((encList encB).injective h)⟩

/-- The entries of a computed vector. -/
theorem computableInPolyTime_vec_apply [Inhabited β] {f : α → Fin n → β}
    (hf : ComputableInPolyTime f enc (encVec n encB)) (i : Fin n) :
    ComputableInPolyTime (fun a => f a i) enc encB := by
  have h : ComputableInPolyTime (fun a => List.ofFn (f a)) enc (encList encB) :=
    hf.of_enc_eq fun _ => rfl
  have h1 : (fun a => f a i) = fun a => (List.ofFn (f a)).getD i default := by
    funext a
    simp [List.getD_eq_getElem?_getD]
  rw [h1]
  exact ComputableInPolyTime.listGetDWithInput h (.const _) _

/-- A vector is computable in polynomial time if its entries are. -/
theorem computableInPolyTime_vec {f : α → Fin n → β}
    (hf : ∀ i, ComputableInPolyTime (fun a => f a i) enc encB) :
    ComputableInPolyTime f enc (encVec n encB) := by
  refine (ComputableInPolyTime.mapConst (List.finRange n) (f := f) fun i _ => hf i).of_enc_eq
    fun a => ?_
  change encList encB (List.ofFn (f a)) = _
  rw [List.ofFn_eq_map]

/-- Adding an entry in front of a vector. -/
theorem computableInPolyTime_vec_cons {f : α → β} {g : α → Fin n → β}
    (hf : ComputableInPolyTime f enc encB) (hg : ComputableInPolyTime g enc (encVec n encB)) :
    ComputableInPolyTime (fun a => (Fin.cons (f a) (g a) : Fin (n + 1) → β)) enc
      (encVec (n + 1) encB) := by
  have h : ComputableInPolyTime (fun a => List.ofFn (g a)) enc (encList encB) :=
    hg.of_enc_eq fun _ => rfl
  refine ((ComputableInPolyTime.cons encB).comp (hf.prod h)).of_enc_eq fun a => ?_
  change encList encB (List.ofFn _) = _
  simp [List.ofFn_succ]

/-! ### Tuples -/

/-- The list of all vectors of length `n` with entries in the list `l`. -/
def tuples : (n : ℕ) → (l : List β) → List (Fin n → β)
  | 0, _ => [Fin.elim0]
  | n + 1, l => l.flatMap fun b => (tuples n l).map fun t => Fin.cons b t

theorem mem_tuples {l : List β} {t : Fin n → β} : t ∈ tuples n l ↔ ∀ i, t i ∈ l := by
  induction n with
  | zero => simp [tuples, Subsingleton.elim t Fin.elim0]
  | succ n ih =>
    simp only [tuples, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨b, hb, s, hs, rfl⟩ i
      refine Fin.cases ?_ (fun i => ?_) i
      · simpa using hb
      · simpa using ih.1 hs i
    · exact fun h => ⟨t 0, h 0, Fin.tail t, ih.2 fun i => h i.succ, Fin.cons_self_tail t⟩

/-- For a fixed length `n`, the list of all vectors with entries in a list is computable in
polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_tuples (n : ℕ) {f : α → List β}
    (hf : ComputableInPolyTime f enc (encList encB)) :
    ComputableInPolyTime (fun a => tuples n (f a)) enc (encList (encVec n encB)) := by
  induction n with
  | zero => exact .const _
  | succ n ih =>
    refine ComputableInPolyTime.flatMapWithInput hf (ComputableInPolyTime.mapWithInput
      (list := fun p : α × β => tuples n (f p.1)) (ih.comp (.fst _ _)) ?_)
    exact computableInPolyTime_vec_cons ((ComputableInPolyTime.snd _ _).comp (.fst _ _))
      (.snd _ _)

/-! ### Linear algebra -/

/-- The scalar product of integer vectors of a fixed length. -/
@[fun_prop]
theorem computableInPolyTime_dotProduct {f g : α → Fin n → ℤ}
    (hf : ComputableInPolyTime f enc (encVec n encInt))
    (hg : ComputableInPolyTime g enc (encVec n encInt)) :
    ComputableInPolyTime (fun a => f a ⬝ᵥ g a) enc encInt :=
  computableInPolyTime_finset_sum _ fun i _ =>
    computableInPolyTime_int_mul (computableInPolyTime_vec_apply hf i)
      (computableInPolyTime_vec_apply hg i)

/-- Determinants of integer matrices of a fixed size. -/
theorem computableInPolyTime_det {M : α → Matrix (Fin n) (Fin n) ℤ}
    (hM : ∀ i j, ComputableInPolyTime (fun a => M a i j) enc encInt) :
    ComputableInPolyTime (fun a => (M a).det) enc encInt := by
  simp only [det_apply']
  exact computableInPolyTime_finset_sum _ fun σ _ => computableInPolyTime_int_mul (.const _)
    (computableInPolyTime_finset_prod _ fun i _ => hM _ _)

/-- The product of the adjugate matrix of an integer matrix of a fixed size and a vector. -/
theorem computableInPolyTime_adjugate_mulVec {M : α → Fin n → Fin n → ℤ} {c : α → Fin n → ℤ}
    (hM : ComputableInPolyTime M enc (encVec n (encVec n encInt)))
    (hc : ComputableInPolyTime c enc (encVec n encInt)) :
    ComputableInPolyTime (fun a => (Matrix.of (M a)).adjugate *ᵥ c a) enc (encVec n encInt) := by
  refine computableInPolyTime_vec fun i => ?_
  change ComputableInPolyTime (fun a => ∑ j, (Matrix.of (M a)).adjugate i j * c a j) enc encInt
  refine computableInPolyTime_finset_sum _ fun j _ =>
    computableInPolyTime_int_mul ?_ (computableInPolyTime_vec_apply hc j)
  simp only [adjugate_apply]
  refine computableInPolyTime_det fun k l => ?_
  have h1 (a : α) : (Matrix.of (M a)).updateRow j (Pi.single i 1) k l =
      if k = j then (Pi.single i 1 : Fin n → ℤ) l else M a k l := updateRow_apply
  simp only [h1]
  by_cases h : k = j
  · simp only [h, ite_true]
    exact .const _
  · simp only [h, ite_false]
    exact computableInPolyTime_vec_apply (computableInPolyTime_vec_apply hM k) l

/-! ### Optimal elements of a list -/

/-- The first element `b` of the list `l` such that `r b' b` for all elements `b'` of `l`, and `b₀`
if there is none. -/
def optimum (r : β → β → Bool) (b₀ : β) (l : List β) : β :=
  (l.find? fun b => l.all fun b' => r b' b).getD b₀

/-- If `r` compares the values of a function `v` in a linear order and `l` is not empty, then
`optimum r b₀ l` is an element of `l` with the largest value. -/
theorem optimum_spec {ι : Type*} [LinearOrder ι] {r : β → β → Bool} {v : β → ι}
    {l : List β} (hr : ∀ b ∈ l, ∀ b' ∈ l, r b' b = true ↔ v b' ≤ v b) (b₀ : β) (hl : l ≠ []) :
    optimum r b₀ l ∈ l ∧ ∀ b ∈ l, v b ≤ v (optimum r b₀ l) := by
  classical
  obtain ⟨b, hb, hmax⟩ := l.toFinset.exists_max_image v (by simpa using hl)
  simp only [List.mem_toFinset] at hb hmax
  unfold optimum
  cases h : l.find? fun b => l.all fun b' => r b' b with
  | none =>
    have h1 := List.find?_eq_none.1 h b hb
    exact absurd (List.all_eq_true.2 fun b' hb' => (hr b hb b' hb').2 (hmax b' hb')) h1
  | some b₁ =>
    have h1 := List.mem_of_find?_eq_some h
    have h2 := List.find?_some h
    rw [List.all_eq_true] at h2
    exact ⟨h1, fun b' hb' => (hr b₁ h1 b' hb').1 (h2 b' hb')⟩

/-- The search for an optimal element of a list is polynomial-time. -/
theorem computableInPolyTime_optimum {f : α → List β} {r : α → β → β → Bool} (b₀ : β)
    (hf : ComputableInPolyTime f enc (encList encB))
    (hr : ComputableInPolyTime (fun p : (α × β) × β => r p.1.1 p.2 p.1.2)
      (encPair (encPair enc encB) encB) encBool) :
    ComputableInPolyTime (fun a => optimum (r a) b₀ (f a)) enc encB :=
  ComputableInPolyTime.optionGetDWithInput
    (ComputableInPolyTime.findWithInput (test := fun a b => (f a).all fun b' => r a b' b) hf
      (ComputableInPolyTime.allWithInput (test := fun (p : α × β) b' => r p.1 b' p.2)
        (hf.comp (.fst _ _)) hr)) (.const _)

end TopComb.Computability
