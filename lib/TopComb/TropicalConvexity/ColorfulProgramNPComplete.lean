module

public import CslibFrontier.Computability.Complexity.Classes.NP.Witness
public import CslibFrontier.Computability.Complexity.Problems.SAT
public import CslibFrontier.Computability.Complexity.Reduction
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Foundations.Data.List.SelectDistinct
public import TopComb.TropicalConvexity.ColorfulProgramInstance
import CslibFrontier.Computability.Complexity.CookLevin.Completeness
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives

/-!
# Tropical colorful linear programming is NP-complete

* `tropicalColorfulProgramming_npComplete`: the decision problem `TropicalColorfulProgramming` for
  matrices with entries in `ℤ ∪ {-∞}`, whose integers are encoded in binary, is NP-complete.
* `zeroTropicalColorfulProgramming_npComplete`: the problem remains NP-complete for matrices with
  entries in `{-∞, 0}` and color classes with exactly two elements.

The reduction `toTropicalColorfulInstance` starts from the satisfiability problem for formulas
in conjunctive normal form. The color classes are the pairs of literals of the variables, and the
rows are the clauses. The proof in the paper starts from three-dimensional matching.

## References

* G. Loho, R. Sanyal, *Tropical Carathéodory with Matroids*, arXiv:1912.11262, Theorem 3.3.
-/

@[expose] public section

open Set Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM

namespace TopComb.TropicalConvexity

/-! ### The encoding -/

/-- The binary encoding of integers by the sign and the absolute value. -/
def encInt : ℤ ↪ List Bool :=
  ⟨fun z => encPair encBool encNat (decide (z < 0), z.natAbs), fun a b h => by
    have h1 := (encPair encBool encNat).injective h
    simp only [Prod.mk.injEq, decide_eq_decide] at h1
    omega⟩

/-- The encoding of the instances, with integers in binary. -/
enc_structure encTropicalColorfulInstance : TropicalColorfulInstance where
  rows : (encList (encList (encOption encInt))),
  colors : (encList encNat)

attribute [fun_prop] encTropicalColorfulInstance_rows_polyTime
  encTropicalColorfulInstance_colors_polyTime encTropicalColorfulInstance_mk_polyTime

section PolyTime

variable {α : Type} {enc : α ↪ List Bool}

private theorem computableInPolyTime_sign_natAbs {f : α → ℤ}
    (hf : ComputableInPolyTime f enc encInt) :
    ComputableInPolyTime (fun a => (decide (f a < 0), (f a).natAbs)) enc
      (encPair encBool encNat) :=
  hf.of_enc_eq fun _ => rfl

@[fun_prop]
private theorem computableInPolyTime_sign {f : α → ℤ} (hf : ComputableInPolyTime f enc encInt) :
    ComputableInPolyTime (fun a => decide (f a < 0)) enc encBool :=
  (ComputableInPolyTime.fst encBool encNat).comp (computableInPolyTime_sign_natAbs hf)

@[fun_prop]
private theorem computableInPolyTime_natAbs {f : α → ℤ} (hf : ComputableInPolyTime f enc encInt) :
    ComputableInPolyTime (fun a => (f a).natAbs) enc encNat :=
  (ComputableInPolyTime.snd encBool encNat).comp (computableInPolyTime_sign_natAbs hf)

/-- The comparison of integers in binary is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_decide_int_le {f g : α → ℤ} (hf : ComputableInPolyTime f enc encInt)
    (hg : ComputableInPolyTime g enc encInt) :
    ComputableInPolyTime (fun a => decide (f a ≤ g a)) enc encBool := by
  have h : (fun a => decide (f a ≤ g a)) = fun a =>
      (decide (f a < 0) && (!decide (g a < 0) || decide ((g a).natAbs ≤ (f a).natAbs))) ||
        (!decide (f a < 0) && (!decide (g a < 0) && decide ((f a).natAbs ≤ (g a).natAbs))) := by
    funext a
    rw [Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
      decide_eq_false_iff_not]
    omega
  rw [h]
  fun_prop

/-- The comparison of entries is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_entryLE {f g : α → Option ℤ}
    (hf : ComputableInPolyTime f enc (encOption encInt))
    (hg : ComputableInPolyTime g enc (encOption encInt)) :
    ComputableInPolyTime (fun a => entryLE (f a) (g a)) enc encBool := by
  fun_prop [entryLE]

end PolyTime

/-! ### Membership in NP -/

/-- The test whether a list of columns is a selection as in `IsColorfulSelection`. -/
def checkColorfulSelection (p : TropicalColorfulInstance × List ℕ) : Bool :=
  ((List.range p.1.colors.length).all fun j => p.2.any fun k =>
    decide (p.1.color k = p.1.color j)) &&
  ((p.2.all fun j => p.2.all fun k => !decide (p.1.color j = p.1.color k) || decide (j = k)) &&
  p.1.rows.all fun r => p.2.any fun j => (TropicalColorfulInstance.entry r j).isSome &&
    p.1.rows.all fun r' =>
      entryLE (TropicalColorfulInstance.entry r' j) (TropicalColorfulInstance.entry r j))

theorem checkColorfulSelection_iff {I : TropicalColorfulInstance} {l : List ℕ} :
    checkColorfulSelection (I, l) = true ↔ IsColorfulSelection I l.toFinset := by
  have h : ∀ p q : Prop, [Decidable p] → [Decidable q] →
      ((!decide p || decide q) = true ↔ (p → q)) := by
    intro p q _ _
    by_cases p <;> simp [*]
  simp only [checkColorfulSelection, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, h,
    decide_eq_true_eq]
  exact ⟨fun ⟨h1, h2, h3⟩ => ⟨by simpa using h1, by simpa using h2, by simpa using h3⟩,
    fun ⟨h1, h2, h3⟩ => ⟨by simpa using h1, by simpa using h2, by simpa using h3⟩⟩

theorem computableInPolyTime_checkColorfulSelection :
    ComputableInPolyTime checkColorfulSelection
      (encWithEntries encTropicalColorfulInstance encUnary) encBool := by
  fun_prop [checkColorfulSelection, TropicalColorfulInstance.entry, TropicalColorfulInstance.color]

/-- Tropical colorful linear programming is in NP: the certificate is the support of a solution. -/
theorem tropicalColorfulProgramming_mem_NP :
    TropicalColorfulProgramming ∈ NP encTropicalColorfulInstance := by
  have h : TropicalColorfulProgramming = {I | ∃ S : Finset ℕ,
      (∀ j ∈ S, j ∈ List.range I.colors.length) ∧ IsColorfulSelection I S} :=
    Set.ext fun _ => mem_tropicalColorfulProgramming_iff
  rw [h]
  exact mem_NP_of_subsetWitness (encγ := encUnary) (by fun_prop)
    computableInPolyTime_checkColorfulSelection fun _ _ _ _ => checkColorfulSelection_iff

/-! ### The reduction -/

/-- The variables of a formula, without repetitions. -/
def distinctVars (φ : CNF ℕ) : List ℕ :=
  selectDistinct φ.vars (List.replicate φ.vars.length true)

/-- The literals of the variables of a formula, without repetitions. -/
def allLiterals (φ : CNF ℕ) : List (ℕ × Bool) :=
  (distinctVars φ).flatMap fun v => [(v, true), (v, false)]

/-- **The reduction from the satisfiability problem.** The columns are the literals, the two
literals of a variable have the same color, and the rows are the clauses: the entry of a literal is
`0` if the literal is in the clause and `-∞` otherwise. -/
def toTropicalColorfulInstance (φ : CNF ℕ) : TropicalColorfulInstance where
  rows := φ.map fun c => (allLiterals φ).map fun l => if l ∈ c then some 0 else none
  colors := (allLiterals φ).map Prod.fst

theorem computableInPolyTime_toTropicalColorfulInstance :
    ComputableInPolyTime toTropicalColorfulInstance encCNF encTropicalColorfulInstance := by
  have h1 : ComputableInPolyTime distinctVars encCNF (encList encNat) := by
    have := SAT.computableInPolyTime_vars
    have := ComputableInPolyTime.bitsReplicate true
    have h : ComputableInPolyTime (fun φ : CNF ℕ => List.replicate φ.vars.length true) encCNF
      encBits := this.comp (by fun_prop)
    unfold distinctVars
    fun_prop
  have h2 : ComputableInPolyTime allLiterals encCNF (encList (encPair encNat encBool)) := by
    fun_prop [allLiterals]
  have h3 : ComputableInPolyTime (fun p : (CNF ℕ × Clause ℕ) × ℕ × Bool =>
      if p.2 ∈ p.1.2 then some (0 : ℤ) else none)
      (encPair (encPair encCNF (encList (encPair encNat encBool))) (encPair encNat encBool))
      (encOption encInt) := by
    fun_prop
  have h4 : ComputableInPolyTime (fun φ : CNF ℕ =>
      φ.map fun c => (allLiterals φ).map fun l => if l ∈ c then some (0 : ℤ) else none) encCNF
      (encList (encList (encOption encInt))) := by
    fun_prop [encCNF]
  fun_prop [toTropicalColorfulInstance]

theorem mem_allLiterals {φ : CNF ℕ} {l : ℕ × Bool} : l ∈ allLiterals φ ↔ l.1 ∈ φ.vars := by
  obtain ⟨v, b⟩ := l
  cases b <;> simp [allLiterals, distinctVars, mem_selectDistinct_replicate]

theorem nodup_allLiterals (φ : CNF ℕ) : (allLiterals φ).Nodup := by
  refine List.nodup_flatMap.2 ⟨fun v _ => by simp, ?_⟩
  refine (nodup_selectDistinct φ.vars _).imp fun {v w} hvw => ?_
  simp [Function.onFun, hvw.symm]

/-- The instance of a formula is solvable if and only if the formula is satisfiable. -/
theorem toTropicalColorfulInstance_mem_iff {φ : CNF ℕ} :
    toTropicalColorfulInstance φ ∈ TropicalColorfulProgramming ↔ φ ∈ SAT := by
  have hlen : (toTropicalColorfulInstance φ).colors.length = (allLiterals φ).length := by
    simp [toTropicalColorfulInstance]
  have hcolor : ∀ (j) (hj : j < (allLiterals φ).length),
      (toTropicalColorfulInstance φ).color j = ((allLiterals φ)[j]).1 := fun j hj => by
    simp [TropicalColorfulInstance.color, toTropicalColorfulInstance, List.getD_eq_getElem?_getD,
      hj]
  have hentry : ∀ (c : Clause ℕ) (j) (hj : j < (allLiterals φ).length),
      TropicalColorfulInstance.entry
        ((allLiterals φ).map fun l => if l ∈ c then some (0 : ℤ) else none) j =
          if (allLiterals φ)[j] ∈ c then some 0 else none := fun c j hj => by
    simp [TropicalColorfulInstance.entry, List.getD_eq_getElem?_getD, hj]
  have hrows : ∀ r, r ∈ (toTropicalColorfulInstance φ).rows ↔ ∃ c ∈ φ,
      ((allLiterals φ).map fun l => if l ∈ c then some (0 : ℤ) else none) = r := fun r => by
    simp [toTropicalColorfulInstance]
  rw [mem_tropicalColorfulProgramming_iff]
  simp only [List.mem_range, hlen]
  constructor
  · rintro ⟨S, hS, -, h2, h3⟩
    -- the assignment that makes the selected literals true
    let σ : ℕ → Bool := fun v => decide (∃ j ∈ S, (allLiterals φ)[j]? = some (v, true))
    refine ⟨σ, (CNF.eval_eq_true_iff σ φ).2 fun c hc => (Clause.eval_eq_true_iff σ c).2 ?_⟩
    obtain ⟨j, hj, hj', -⟩ := h3 _ ((hrows _).2 ⟨c, hc, rfl⟩)
    have hjl := hS j hj
    rw [hentry c j hjl] at hj'
    have hjc : (allLiterals φ)[j] ∈ c := by
      by_contra h
      simp [h] at hj'
    refine ⟨_, hjc, ?_⟩
    rcases hl : (allLiterals φ)[j] with ⟨v, b⟩
    cases b
    · refine decide_eq_false ?_
      rintro ⟨k, hk, hkv⟩
      obtain ⟨hkl, hkv⟩ := List.getElem?_eq_some_iff.1 hkv
      have hjk : j = k := h2 j hj k hk (by rw [hcolor j hjl, hcolor k hkl, hl, hkv])
      subst hjk
      simp [hl] at hkv
    · exact decide_eq_true ⟨j, hj, by rw [List.getElem?_eq_getElem hjl, hl]⟩
  · classical
    rintro ⟨σ, hσ⟩
    have hidx : ∀ v ∈ φ.vars, ∃ j, ∃ hj : j < (allLiterals φ).length,
        (allLiterals φ)[j] = (v, σ v) := fun v hv => List.getElem_of_mem (mem_allLiterals.2 hv)
    -- the literals that are true
    let S := (Finset.range (allLiterals φ).length).filter fun j =>
      ∃ v, (allLiterals φ)[j]? = some (v, σ v)
    have hmem : ∀ {j} (hj : j < (allLiterals φ).length) {v}, (allLiterals φ)[j] = (v, σ v) →
        j ∈ S := fun hj v h =>
      Finset.mem_filter.2 ⟨Finset.mem_range.2 hj, v, by rw [List.getElem?_eq_getElem hj, h]⟩
    have hS : ∀ j ∈ S, ∃ hj : j < (allLiterals φ).length, ∃ v, (allLiterals φ)[j] = (v, σ v) :=
      fun j hj => by
        obtain ⟨hj, v, hv⟩ := Finset.mem_filter.1 hj
        obtain ⟨hj, hv⟩ := List.getElem?_eq_some_iff.1 hv
        exact ⟨hj, v, hv⟩
    refine ⟨S, fun j hj => (hS j hj).1, fun j hj => ?_, fun j hj k hk hjk => ?_, fun r hr => ?_⟩
    · have hj' : j < (allLiterals φ).length := hlen ▸ List.mem_range.1 hj
      obtain ⟨k, hk, hkv⟩ := hidx _ (mem_allLiterals.1 (List.getElem_mem hj'))
      exact ⟨k, hmem hk hkv, by rw [hcolor k hk, hcolor j hj', hkv]⟩
    · obtain ⟨hjl, v, hv⟩ := hS j hj
      obtain ⟨hkl, w, hw⟩ := hS k hk
      rw [hcolor j hjl, hcolor k hkl, hv, hw] at hjk
      obtain rfl : v = w := hjk
      exact ((nodup_allLiterals φ).getElem_inj_iff).1 (hv.trans hw.symm)
    · obtain ⟨c, hc, rfl⟩ := (hrows r).1 hr
      obtain ⟨⟨v, b⟩, hl, hlσ⟩ :=
        (Clause.eval_eq_true_iff σ c).1 ((CNF.eval_eq_true_iff σ φ).1 hσ c hc)
      obtain ⟨j, hj, hjv⟩ := hidx v (CNF.mem_vars.2 ⟨c, hc, b, hl⟩)
      have hjc : (allLiterals φ)[j] ∈ c := by
        rw [hjv, show σ v = b from hlσ]
        exact hl
      refine ⟨j, hmem hj hjv, by simp [hentry c j hj, hjc], fun r' hr' => ?_⟩
      obtain ⟨c', -, rfl⟩ := (hrows r').1 hr'
      rw [hentry c j hj, hentry c' j hj, ite_eq_left hjc]
      split_ifs <;> simp [entryLE]

/-- Tropical colorful linear programming is NP-hard. -/
theorem tropicalColorfulProgramming_npHard :
    NPHard encTropicalColorfulInstance TropicalColorfulProgramming :=
  CookLevin.SAT_npHard.trans ⟨toTropicalColorfulInstance,
    computableInPolyTime_toTropicalColorfulInstance,
    fun _ => toTropicalColorfulInstance_mem_iff.symm⟩

/-- **Tropical colorful linear programming is NP-complete** (Theorem 3.3 of arXiv:1912.11262). The
input is a matrix `A` with entries in `ℤ ∪ {-∞}`, whose integers are encoded in binary, and a
partition of the columns into color classes. The question is whether there is a vector `x` with
entries in `ℝ ∪ {-∞}` with `A ⊙ x = 0` whose support has exactly one element in each class. -/
theorem tropicalColorfulProgramming_npComplete :
    NPComplete encTropicalColorfulInstance TropicalColorfulProgramming :=
  ⟨tropicalColorfulProgramming_mem_NP, tropicalColorfulProgramming_npHard⟩

/-! ### Entries `0` and `-∞` -/

/-- The test whether all entries of the matrix are `0` or `-∞` and all color classes have two
elements. -/
def TropicalColorfulInstance.isZeroPaired (I : TropicalColorfulInstance) : Bool :=
  (I.rows.all fun r => r.all fun a => a.elim true fun z => decide (z = 0)) &&
    I.colors.all fun c => decide (I.colors.count c = 2)

theorem TropicalColorfulInstance.isZeroPaired_iff {I : TropicalColorfulInstance} :
    I.isZeroPaired = true ↔ (∀ r ∈ I.rows, ∀ a ∈ r, a = none ∨ a = some 0) ∧
      ∀ c ∈ I.colors, I.colors.count c = 2 := by
  simp only [isZeroPaired, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  refine and_congr_left' (forall₂_congr fun r _ => forall₂_congr fun a _ => ?_)
  cases a <;> simp

theorem computableInPolyTime_isZeroPaired :
    ComputableInPolyTime TropicalColorfulInstance.isZeroPaired encTropicalColorfulInstance
      encBool := by
  fun_prop [TropicalColorfulInstance.isZeroPaired]

/-- The solvable instances of tropical colorful linear programming such that all entries of the
matrix are `0` or `-∞` and all color classes have exactly two elements. -/
def ZeroTropicalColorfulProgramming : Set TropicalColorfulInstance :=
  {I | ((∀ r ∈ I.rows, ∀ a ∈ r, a = none ∨ a = some 0) ∧ ∀ c ∈ I.colors, I.colors.count c = 2) ∧
    I ∈ TropicalColorfulProgramming}

theorem isZeroPaired_toTropicalColorfulInstance (φ : CNF ℕ) :
    (∀ r ∈ (toTropicalColorfulInstance φ).rows, ∀ a ∈ r, a = none ∨ a = some 0) ∧
      ∀ c ∈ (toTropicalColorfulInstance φ).colors,
        (toTropicalColorfulInstance φ).colors.count c = 2 := by
  constructor
  · intro r hr a ha
    simp only [toTropicalColorfulInstance, List.mem_map] at hr
    obtain ⟨c, -, rfl⟩ := hr
    obtain ⟨l, -, rfl⟩ := List.mem_map.1 ha
    split_ifs <;> simp
  · intro v hv
    have h1 : (toTropicalColorfulInstance φ).colors =
        (distinctVars φ).flatMap fun v => [v, v] := by
      simp [toTropicalColorfulInstance, allLiterals, List.map_flatMap]
    have h2 : ∀ l : List ℕ, (l.flatMap fun v => [v, v]).count v = 2 * l.count v := fun l => by
      induction l with
      | nil => simp
      | cons w l ih =>
        rw [List.flatMap_cons, List.count_append, ih, List.count_cons]
        by_cases h : w = v <;> simp [h, mul_add, add_comm]
    rw [h1] at hv ⊢
    have h3 : (distinctVars φ).Nodup := nodup_selectDistinct φ.vars _
    rw [h2, List.count_eq_one_of_mem h3 (by simpa using hv)]

/-- **Tropical colorful linear programming with entries `0` and `-∞` is NP-complete**, also if all
color classes have exactly two elements. The matrices in the proof of Theorem 3.3 of
arXiv:1912.11262, which come from three-dimensional matching, have such entries as well. -/
theorem zeroTropicalColorfulProgramming_npComplete :
    NPComplete encTropicalColorfulInstance ZeroTropicalColorfulProgramming := by
  constructor
  · obtain ⟨p, V, hV, h⟩ := mem_NP.1 tropicalColorfulProgramming_mem_NP
    have h1 := h.guard (c := TropicalColorfulInstance.isZeroPaired)
    simp only [TropicalColorfulInstance.isZeroPaired_iff] at h1
    have := computableInPolyTime_isZeroPaired
    exact mem_NP.2 ⟨p, _, by fun_prop, h1⟩
  · exact CookLevin.SAT_npHard.trans ⟨toTropicalColorfulInstance,
      computableInPolyTime_toTropicalColorfulInstance, fun φ =>
        ⟨fun h => ⟨isZeroPaired_toTropicalColorfulInstance φ,
          toTropicalColorfulInstance_mem_iff.2 h⟩,
          fun h => toTropicalColorfulInstance_mem_iff.1 h.2⟩⟩

end TopComb.TropicalConvexity
