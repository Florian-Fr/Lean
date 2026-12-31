module

public import TopComb.ProductCircuits.Blocks

/-!
# The two stages of a seven-product circuit

A first circuit computes the seven products, each exactly once.
A second circuit reads them to form the four output quadrants.
-/

@[expose] public section

noncomputable section

open Matrix TopComb.StrassenProduct
open scoped Classical


namespace TopComb.ProductCircuits

variable {k X : Type} [Field k] {R S T U : Set (X → k)} {a b n : ℕ}

/-- Output of the first stage and input to the second. -/
def shared (P Q R S T U V : X → Tile k n) :=
  wires P ∪ (wires Q ∪ (wires R ∪ (wires S ∪ (wires T ∪ (wires U ∪ wires V)))))

/-- Read the stored seven products and compute the output quadrants. -/
theorem assemble (P Q R L T U V : X → Tile k n) :
    Circuit (shared P Q R L T U V)
      (wires (fun x => fromBlocks ((P+L-T+V) x) ((R+T) x) ((Q+L) x) ((P-Q+R+U) x)))
      (8*n^2) := by
  let Z := shared P Q R L T U V
  have p : Circuit Z (wires P) 0 := .read fun _ h => .inl h
  have q : Circuit Z (wires Q) 0 := .read fun _ h => .inr (.inl h)
  have r : Circuit Z (wires R) 0 := .read fun _ h => .inr (.inr (.inl h))
  have l : Circuit Z (wires L) 0 := .read fun _ h => .inr (.inr (.inr (.inl h)))
  have t : Circuit Z (wires T) 0 := .read fun _ h => .inr (.inr (.inr (.inr (.inl h))))
  have u : Circuit Z (wires U) 0 := .read fun _ h => .inr (.inr (.inr (.inr (.inr (.inl h)))))
  have v : Circuit Z (wires V) 0 := .read fun _ h => .inr (.inr (.inr (.inr (.inr (.inr h)))))
  have hc := Circuit.four (((p.plus l).minus t).plus v) (r.plus t) (q.plus l)
    (((p.minus q).plus r).plus u)
  convert hc using 1
  ring

variable {t : ℕ} {A B C D E F G H : X → Tile k n}

/-- Ten entrywise additions or subtractions and seven recursive products. -/
theorem prepare (ih : Computes k X n t)
    (a : Circuit S (wires A) 0) (b : Circuit S (wires B) 0)
    (c : Circuit S (wires C) 0) (d : Circuit S (wires D) 0)
    (e : Circuit S (wires E) 0) (f : Circuit S (wires F) 0)
    (g : Circuit S (wires G) 0) (h : Circuit S (wires H) 0) :
    Circuit S (shared ((A+D)*(E+H)) ((C+D)*E) (A*(F-H)) (D*(G-E)) ((A+B)*H)
      ((C-A)*(E+F)) ((B-D)*(G+H))) (7*t + 10*n^2) := by
  have p := ih.multiply (a.plus d) (e.plus h)
  have q := ih.multiply (c.plus d) e
  have r := ih.multiply a (f.minus h)
  have l := ih.multiply d (g.minus e)
  have z := ih.multiply (a.plus b) h
  have u := ih.multiply (c.minus a) (e.plus f)
  have v := ih.multiply (b.minus d) (g.plus h)
  have hc := p.pair (q.pair (r.pair (l.pair (z.pair (u.pair v)))))
  unfold shared
  convert hc using 1
  ring

end TopComb.ProductCircuits
