module

public import NeuralCodes.DigitCount
public import NeuralCodes.GridEncode
public import NeuralCodes.OutputBridge

/-!
# Polynomial time generation of a tableau formula

Two nested loops enumerate cells. A third loop visits candidate neighbors, testing
whether the column or row is the required successor. Once the four boundary flags and
the input symbol are known, the local clause list is fixed. The cost of writing variable
indices in unary is included in the time bound.
-/

@[expose] public section

namespace NeuralCodes.Cook

variable {X : Type} {C : Ctx X} {c d : ℕ} {i j k l : X → ℕ}

/-- The program uses an internal output stack with an extra delimiter symbol. -/
def Emits (C : Ctx X) (f : X → List Bool) : Prop :=
  Write C (fun x => (f x).map some)

namespace Emits

variable {f g : X → List Bool}

theorem append (hf : Emits C f) (hg : Emits C g) : Emits C (fun x => f x ++ g x) :=
  (Write.append hf hg).congr (fun _ => List.map_append.symm)

theorem guard {P : X → Prop} [DecidablePred P] (h : Test C P) (hf : Emits C f) :
    Emits C (fun x => if P x then f x else []) :=
  (Write.branch h hf (Write.const [])).congr (fun x => by by_cases hx : P x <;> simp [hx])

theorem flatMap {V : Type} (cs : List V) (F : X → V → List Bool)
    (h : ∀ v, Emits C (fun x => F x v)) :
    Emits C (fun x => cs.flatMap (F x)) :=
  (Write.flatMap (f := fun x v => (F x v).map some) cs h).congr
    (fun _ => by simp only [List.map_flatMap])

theorem range (c d : ℕ) (F : X → ℕ → List Bool)
    (h : ∀ {Y : Type} (D : Ctx Y) (ρ : Y → X), Ext C D ρ →
      ∀ i : Y → ℕ, Index D c d i → Emits D (fun y => F (ρ y) (i y))) :
    Emits C (fun x => (List.range (span c d (C.word x))).flatMap (F x)) :=
  (Write.range (f := fun x v => (F x v).map some) c d h).congr
    (fun _ => by simp only [List.map_flatMap])

theorem choose {V : Type} [Finite V] {v : X → V} (hv : Known C v) (F : X → V → List Bool)
    (h : ∀ t, Emits C (fun x => F x t)) : Emits C (fun x => F x (v x)) :=
  hv.choose (f := fun x t => (F x t).map some) h

theorem clause {V : Type} {f : X → V → ℕ} (a : Clause V)
    (h : ∀ v, Count C (fun x => f x v)) :
    Emits C (fun x => clauseBits (f x) a) := by
  have lit (r : Fin 3) :
      Emits C (fun x => block (2 * f x (a r).1 + (a r).2.toNat)) :=
    by
      simp only [two_mul]
      exact (((h (a r).1).add (h (a r).1)).add (Count.const _)).block
  exact ((lit 0).append (lit 1)).append (lit 2)

end Emits

private theorem Known.pair {A B : Type} {a : X → A} {b : X → B} (ha : Known C a)
    (hb : Known C b) : Known C (fun x => (a x, b x)) := by
  rintro ⟨v, u⟩
  exact ((ha v).conj (hb u)).congr (fun _ => by simp)

variable {T : Type} [Fintype T]

/-- Print the constraints at one cell. -/
theorem Index.emit_site (hi : Index C c (d + 1) i) (hj : Index C c (d + 1) j)
    (R : System T) :
    Emits C (fun x => siteBits R (C.word x) (span c (d + 1) (C.word x)) (i x) (j x)) := by
  have hk := hi.first.known.pair (hi.last.known.pair
    (hj.first.known.pair (hj.last.known.pair hj.bit)))
  refine Emits.choose hk (fun x p =>
    (siteCNF R p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2).flatMap
      (clauseBits (address (span c (d + 1) (C.word x)) (i x) (j x)))) ?_
  intro p
  refine Emits.flatMap _ _ fun a => Emits.clause a ?_
  exact fun v => hi.address_count hj v

/-- Print the constraints on a pair of cells. -/
theorem Index.emit_pair (hi : Index C c d i) (hj : Index C c d j)
    (hk : Index C c d k) (hl : Index C c d l) (r : T → T → Prop) :
    Emits C (fun x => pairBits r (span c d (C.word x)) (i x) (j x) (k x) (l x)) := by
  unfold pairBits
  refine Emits.flatMap _ _ fun a => Emits.clause a ?_
  rintro ⟨b, v⟩
  cases b
  · exact hi.address_count hj v
  · exact hk.address_count hl v

/-- Generate the edge clauses for the two directions out of a cell. -/
private theorem neighbors (hi : Index C c d i) (hj : Index C c d j) (R : System T) :
    Emits C (fun x => (List.range (span c d (C.word x))).flatMap fun k =>
      (if j x + 1 = k then pairBits R.horiz (span c d (C.word x)) (i x) (j x) (i x) k else [])
      ++ (if i x + 1 = k then pairBits R.vert (span c d (C.word x)) (i x) (j x) k (j x)
          else [])) := by
  refine Emits.range c d _ ?_
  intro Y D ρ e k hk
  have hu := hi.lift e
  have hv := hj.lift e
  simp only [← e.word]
  exact (Emits.guard (hv.next hk) (hu.emit_pair hv hu hk R.horiz)).append
    (Emits.guard (hu.next hk) (hu.emit_pair hv hk hv R.vert))

/-- A polynomial time program writes the entire formula, including the variable count. -/
theorem emits_grid (C : Ctx X) (R : System T) (c d : ℕ) :
    Emits C (fun x => gridBits R (C.word x) (span c (d + 1) (C.word x))) := by
  unfold gridBits
  refine Emits.append ?_ (Emits.range c (d + 1) _ ?_)
  · exact ((Count.square C c (d + 1)).mul_const _).block
  intro Y D ρ e i hi
  simp only [← e.word]
  refine Emits.range c (d + 1) _ ?_
  intro Z E σ g j hj
  simp only [← g.word]
  exact ((hi.lift g).emit_site hj R).append (neighbors (hi.lift g) hj R)

/-- A finite-stack machine producing the binary encoding of the tableau formula. -/
theorem grid_polyTime (R : System T) (c d : ℕ) :
    ∃ M : Turing.TM2ComputableInPolyTime id id
      (fun w => SAT.encode (gridInstance R w (span c (d + 1) w))),
      ∀ k, Finite (M.tm.Γ k) := by
  apply Write.bits
  exact Write.congr (emits_grid root R c d) (fun w =>
    congrArg (List.map some) (gridBits_eq R w (span c (d + 1) w)))

end NeuralCodes.Cook
