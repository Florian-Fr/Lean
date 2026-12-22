module

public import TopComb.Simplicial.Homology.SetChains
public import NeuralCodes.ValidLists

/-!
# Lists of signed faces as integral chains

A list may name the same face in several orders, with repeated vertices and with
either sign. Comparing the positive and negative multiplicities of each face detects
equality of chains and checks support after cancellation.
-/

@[expose] public section

namespace NeuralCodes.Cells

open Primrec

/-- Each term gives a vertex list and a sign. -/
abbrev Terms := List (List ℕ × Bool)

/-- The positive sign is encoded by `true`. -/
def sign (b : Bool) : ℤ := if b then 1 else -1

/-- Interpret a signed list as an integral chain on finite sets. -/
noncomputable def value (l : Terms) : Finset ℕ →₀ ℤ :=
  (l.map fun p => Finsupp.single p.1.toFinset (sign p.2)).sum

theorem value_nil : value [] = 0 := rfl

theorem value_cons (p : List ℕ × Bool) (l : Terms) :
    value (p :: l) = Finsupp.single p.1.toFinset (sign p.2) + value l := by
  simp [value]

theorem value_append (l r : Terms) : value (l ++ r) = value l + value r := by
  simp [value]

theorem value_surjective : Function.Surjective value := by
  intro c
  induction c using Finsupp.induction_linear with
  | zero => exact ⟨[], value_nil⟩
  | add _ _ h g =>
    obtain ⟨l, rfl⟩ := h
    obtain ⟨r, rfl⟩ := g
    exact ⟨_, value_append l r⟩
  | single s a =>
    induction a using Int.induction_on with
    | zero => exact ⟨[], by simp [value_nil]⟩
    | succ i ih =>
      obtain ⟨l, hl⟩ := ih
      exact ⟨(s.toList, true) :: l, by simp [value_cons, hl, sign, Finsupp.single_add, add_comm]⟩
    | pred i ih =>
      obtain ⟨l, hl⟩ := ih
      refine ⟨(s.toList, false) :: l, ?_⟩
      simp [value_cons, hl, sign, sub_eq_add_neg, Finsupp.single_add, add_comm]

theorem face_card_prim : Primrec (fun s : List ℕ => s.toFinset.card) := by
  refine (list_length.comp primrec_dedup).of_eq fun s => ?_
  rw [Finset.card, List.toFinset_val, Multiset.coe_card]

private def mult (b : Bool) (l : Terms) (s : List ℕ) : ℕ :=
  (l.filter fun t => decide (t.1.toFinset = s.toFinset ∧ t.2 = b)).length

private theorem mult_prim (b : Bool) : Primrec₂ (mult b) := by
  have h : PrimrecRel (fun (t : List ℕ × Bool) (s : List ℕ) =>
      t.1.toFinset = s.toFinset ∧ t.2 = b) :=
    (primrec_same.comp (fst.comp fst) snd).and (Primrec.eq.comp (snd.comp fst) (const b))
  exact list_length.comp₂ h.listFilter

private theorem coeff (l : Terms) (s : List ℕ) :
    value l s.toFinset = (mult true l s : ℤ) - mult false l s := by
  induction l with
  | nil => simp [value_nil, mult]
  | cons p l ih =>
    rw [value_cons, Finsupp.add_apply, Finsupp.single_apply, ih]
    by_cases h : p.1.toFinset = s.toFinset
    · cases hb : p.2 <;> simp [mult, sign, h, hb] <;> omega
    · simp [mult, h]

private theorem represented {l : Terms} {s : Finset ℕ} (h : value l s ≠ 0) :
    ∃ p ∈ l, p.1.toFinset = s := by
  induction l with
  | nil => simp [value_nil] at h
  | cons p l ih =>
    by_cases e : p.1.toFinset = s
    · exact ⟨p, List.mem_cons_self, e⟩
    rw [value_cons, Finsupp.add_apply, Finsupp.single_apply, ite_eq_right e, zero_add] at h
    obtain ⟨q, hq, eq⟩ := ih h
    exact ⟨q, List.mem_cons_of_mem _ hq, eq⟩

private theorem same_coeff_prim : PrimrecRel (fun (t : List ℕ × Bool) (p : Terms × Terms) =>
    value p.1 t.1.toFinset = value p.2 t.1.toFinset) := by
  have h (b : Bool) : Primrec (fun x : (List ℕ × Bool) × Terms × Terms =>
      mult b x.2.1 x.1.1 + mult (!b) x.2.2 x.1.1) :=
    nat_add.comp ((mult_prim b).comp (fst.comp snd) (fst.comp fst))
      ((mult_prim (!b)).comp (snd.comp snd) (fst.comp fst))
  refine (Primrec.eq.comp (h true) (h false)).primrecRel.of_eq fun t p => ?_
  simp only [coeff, Bool.not_true, Bool.not_false]
  omega

/-- Equality is tested only at the faces named by either list. -/
theorem value_eq_prim : PrimrecRel (fun l r : Terms => value l = value r) := by
  refine (same_coeff_prim.forall_mem_list.comp (list_append.comp fst snd) .id).primrecRel.of_eq
    fun l r => ?_
  constructor
  · intro h
    ext s
    by_contra e
    have hr : ∃ p ∈ l ++ r, p.1.toFinset = s := by
      by_cases hl : value l s = 0
      · obtain ⟨p, hp, ep⟩ := represented (show value r s ≠ 0 from fun hr => e (hl.trans hr.symm))
        exact ⟨p, List.mem_append_right _ hp, ep⟩
      · obtain ⟨p, hp, ep⟩ := represented hl
        exact ⟨p, List.mem_append_left _ hp, ep⟩
    obtain ⟨p, hp, rfl⟩ := hr
    exact e (h p hp)
  · intro h t _
    exact congrArg (fun c : Finset ℕ →₀ ℤ => c t.1.toFinset) h

/-- A signed list has the required support if every surviving term is an allowed face. -/
theorem support_prim : PrimrecPred (fun p : (Rows × ℕ) × Terms =>
    TopComb.SetChain.supp ℤ (↑(wordSet p.1.1) : Set (Finset ℕ)) p.1.2 (value p.2)) := by
  have hm : PrimrecRel fun (s : List ℕ) (F : Rows) => s.toFinset ∈ wordSet F :=
    primrec_same.exists_mem_list.swap.of_eq fun _ _ => by simp [wordSet]
  have ht : PrimrecRel (fun (t : List ℕ × Bool) (p : (Rows × ℕ) × Terms) =>
      value p.2 t.1.toFinset = value [] t.1.toFinset ∨
      t.1.toFinset ∈ wordSet p.1.1 ∧ t.1.toFinset.card = p.1.2) :=
    (same_coeff_prim.comp fst ((snd.comp snd).pair (const []))).or
      ((hm.comp (fst.comp fst) (fst.comp (fst.comp snd))).and
        (Primrec.eq.comp (face_card_prim.comp (fst.comp fst)) (snd.comp (fst.comp snd))))
  refine (ht.forall_mem_list.comp snd .id).of_eq fun p => ?_
  rw [TopComb.SetChain.supp_iff]
  simp only [value_nil, Finsupp.zero_apply, id_eq, Finset.mem_coe]
  constructor
  · intro h s hs
    obtain ⟨t, ht, rfl⟩ := represented hs
    exact (h t ht).resolve_left hs
  · intro h t _
    exact or_iff_not_imp_left.mpr (h _)

end NeuralCodes.Cells
