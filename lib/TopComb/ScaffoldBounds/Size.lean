module

public import TopComb.ScaffoldBounds.Grid

/-!
# Size of initial scaffolds in the lattice of tuples

Theorem 3.10 and Corollary 3.11 of arXiv:2601.00209. A direction of strict decrease
determines the component of a strict source. The target and a direction, or no
direction for an identity, thus determine every arrow.
-/

@[expose] public section

open CategoryTheory Finset

namespace TopComb.InitialScaffold.Grid

variable {d : ℕ} {Q : Set (Point d)} {P : Subposet Q}

theorem obj_bound (h : IsScaffold P) (S : Finset (Point d))
    (hs : ∀ q : Q, ¬ IsConnected (Set.Iio q) → q.val ∈ S) :
    Finite P.Obj ∧ Nat.card P.Obj ≤ #S := by
  let f (x : P.Obj) : S := ⟨x.val.val, hs x.val ((h.objects _).mp x.mem)⟩
  have hf : Function.Injective f := fun _ _ e =>
    Subposet.Obj.ext (Subtype.ext (congrArg (fun x : S => x.val) e))
  refine ⟨Finite.of_injective _ hf, ?_⟩
  simpa only [Nat.card_eq_fintype_card (α := S), Fintype.card_coe] using
    Nat.card_le_card_of_injective _ hf

theorem finite_obj (hQ : Q.OrdConnected) (h : IsScaffold P) : Finite P.Obj :=
  (obj_bound h (joins (minima Q)) (fun _ => mem_joins hQ)).1

/-- Corollary 3.11 of arXiv:2601.00209. Order-convexity suffices, with no
connectedness hypothesis. -/
theorem finite_scaffold (hQ : Q.OrdConnected) :
    ∃ P : Subposet Q, IsScaffold P ∧ Finite P.Obj := by
  obtain ⟨P, hP⟩ := exists_scaffold Q
  exact ⟨P, hP, finite_obj hQ hP⟩

theorem arrow_bound (hQ : Q.OrdConnected) (h : IsScaffold P) :
    Finite (Arrow P.Obj) ∧ Nat.card (Arrow P.Obj) ≤ Nat.card P.Obj * (d + 1) := by
  have hcode (x : Arrow P.Obj) : ∃ t : Option (Fin d), match t with
      | none => x.left.val = x.right.val
      | some i => x.left.val.val i < x.right.val.val i := by
    rcases (P.le x.hom.le).eq_or_lt with e | hl
    · exact ⟨none, e⟩
    obtain ⟨i, hi⟩ := exists_deficit (q := x.right.val) ⟨x.left.val, hl⟩
    exact ⟨some i, hi⟩
  choose tag htag using hcode
  let f (x : Arrow P.Obj) := (x.right, tag x)
  have hf : Function.Injective f := by
    intro x y e
    obtain ⟨hr, ht⟩ := Prod.mk.inj e
    have he : x.right.val = y.right.val := congrArg Subposet.Obj.val hr
    have hx := htag x
    have hy := htag y
    have hl : P.hom x.left.val x.right.val := x.hom.le
    rw [he] at hx hl
    rw [ht] at hx
    refine Arrow.ext (Subposet.Obj.ext ?_) hr (Subsingleton.elim _ _)
    cases hty : tag y with
    | none =>
      rw [hty] at hx hy
      exact Eq.trans hx (Eq.symm hy)
    | some i =>
      rw [hty] at hx hy
      have lx : x.left.val < y.right.val := Pi.lt_def.mpr ⟨P.le hl, i, hx⟩
      have ly : y.left.val < y.right.val := Pi.lt_def.mpr ⟨P.le y.hom.le, i, hy⟩
      apply h.eq_of_label_eq hl y.hom.le
      rw [label_lt lx, label_lt ly, component_shared hQ (x := ⟨_, lx⟩) (y := ⟨_, ly⟩) hx hy]
  have := finite_obj hQ h
  refine ⟨Finite.of_injective _ hf, (Nat.card_le_card_of_injective _ hf).trans_eq ?_⟩
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Option (Fin d)), Fintype.card_option,
    Fintype.card_fin]

theorem obj_le_arrows (hQ : Q.OrdConnected) (h : IsScaffold P) :
    Nat.card P.Obj ≤ Nat.card (Arrow P.Obj) := by
  have := (arrow_bound hQ h).1
  exact Nat.card_le_card_of_injective (fun x : P.Obj => Arrow.mk (𝟙 x))
    (fun _ _ e => congrArg Arrow.left e)

/-- Theorem 3.10 of arXiv:2601.00209, the linear lower bound in every dimension. -/
theorem minima_le_arrows (hQ : Q.OrdConnected) (h : IsScaffold P) :
    #(minima Q) ≤ Nat.card (Arrow P.Obj) := by
  have := finite_obj hQ h
  let g (x : minima Q) : Q := ⟨x.val, (mem_minima.mp x.property).1⟩
  let f (x : minima Q) : P.Obj :=
    ⟨g x, (h.objects _).mpr (disconnected_of_isMin ((mem_minima_iff _).mp x.property))⟩
  have hf : Function.Injective f := fun _ _ e =>
    Subtype.ext (congrArg (fun y : P.Obj => y.val.val) e)
  refine le_trans ?_ (obj_le_arrows hQ h)
  simpa only [Nat.card_eq_fintype_card (α := minima Q), Fintype.card_coe] using
    Nat.card_le_card_of_injective _ hf

/-- Theorem 3.10 of arXiv:2601.00209, the linear upper bound in dimensions at most three. -/
theorem arrows_le_linear (hQ : Q.OrdConnected) (h : IsScaffold P) (hd : d ≤ 3) :
    Nat.card (Arrow P.Obj) ≤ (#(minima Q) + #(minima Q) * d) * (d + 1) :=
  (arrow_bound hQ h).2.trans (Nat.mul_le_mul_right _
    ((obj_bound h (axial (minima Q)) (fun _ => mem_axial hQ hd)).2.trans (card_axial _)))

/-- Theorem 3.10 of arXiv:2601.00209, the quadratic upper bound in every dimension. -/
theorem arrows_le_quadratic (hQ : Q.OrdConnected) (h : IsScaffold P) :
    Nat.card (Arrow P.Obj) ≤ #(minima Q) * #(minima Q) * (d + 1) :=
  (arrow_bound hQ h).2.trans (Nat.mul_le_mul_right _
    ((obj_bound h (joins (minima Q)) (fun _ => mem_joins hQ)).2.trans (card_joins _)))

end TopComb.InitialScaffold.Grid
