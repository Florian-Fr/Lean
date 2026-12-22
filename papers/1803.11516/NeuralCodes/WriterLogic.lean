module

public import NeuralCodes.Writer

/-!
# Concatenation and branching for polynomial time output programs

A finite controller uses its return bit to choose between two continuations. For
concatenation both continuations are the same output program. For branching a suffix
test supplies the return bit and preserves the output.
-/

@[expose] public section

namespace NeuralCodes.Stack.Prints

variable {A I K S T U : Type}

private def jump (q : Program A K T) (r : Program A K U) :
    S ⊕ Bool → (S ⊕ T ⊕ U) ⊕ Bool
  | .inl s => .inl (.inl s)
  | .inr true => .inl (.inr (.inl q.start))
  | .inr false => .inl (.inr (.inr r.start))

private def chain (p : Program A K S) (q : Program A K T) (r : Program A K U) :
    Program A K (S ⊕ T ⊕ U) where
  start := .inl p.start
  step
    | .inl s, v =>
      let d := p.step s v
      (jump q r d.1, d.2)
    | .inr (.inl t), v =>
      let d := q.step t v
      (d.1.map (Sum.inr ∘ Sum.inl) id, d.2)
    | .inr (.inr u), v =>
      let d := r.step u v
      (d.1.map (Sum.inr ∘ Sum.inr) id, d.2)

private theorem run_yes (p : Program A K S) {q : Program A K T} (r : Program A K U)
    {t x n b y} (h : q.Run t x n b y) : (chain p q r).Run (.inr (.inl t)) x n b y := by
  have he (a z) : (chain p q r).tick (.inr (.inl a)) z =
      ((q.tick a z).1.map (Sum.inr ∘ Sum.inl) id, (q.tick a z).2) := rfl
  induction h with
  | last ht => exact .last (by rw [he, ht]; rfl)
  | more ht _ ih => exact .more (by rw [he, ht]; rfl) ih

private theorem run_no (p : Program A K S) (q : Program A K T) {r : Program A K U}
    {u x n b y} (h : r.Run u x n b y) : (chain p q r).Run (.inr (.inr u)) x n b y := by
  have he (a z) : (chain p q r).tick (.inr (.inr a)) z =
      ((r.tick a z).1.map (Sum.inr ∘ Sum.inr) id, (r.tick a z).2) := rfl
  induction h with
  | last ht => exact .last (by rw [he, ht]; rfl)
  | more ht _ ih => exact .more (by rw [he, ht]; rfl) ih

private theorem run_chain {p : Program A K S} {q : Program A K T} {r : Program A K U}
    {s x n b y m c z} (h : p.Run s x n b y)
    (g : if b then q.Run q.start y m c z else r.Run r.start y m c z) :
    (chain p q r).Run (.inl s) x (m + n) c z := by
  have he (a w) : (chain p q r).tick (.inl a) w =
      (jump q r (p.tick a w).1, (p.tick a w).2) := rfl
  induction h with
  | @last s x b y ht =>
    cases b
    · exact .more (by rw [he, ht]; rfl) (run_no p q g)
    · exact .more (by rw [he, ht]; rfl) (run_yes p r g)
  | more ht _ ih => exact .more (by rw [he, ht]; rfl) (ih g)

private def spare (p : Program A K S) : Program A (Option K) S where
  start := p.start
  step s v :=
    let d := p.step s (fun k => v (some k))
    (d.1, fun k => k.elim .stay d.2)

private def keep (z : List A) (x : K → List A) : Option K → List A
  | none => z
  | some k => x k

private theorem run_spare {p : Program A K S} {s x n b y} (h : p.Run s x n b y) (z) :
    (spare p).Run s (keep z x) n b (keep z y) := by
  have he (a w) : (spare p).tick a (keep z w) =
      ((p.tick a w).1, keep z (p.tick a w).2) := by
    refine Prod.ext rfl ?_
    funext i
    cases i <;> rfl
  induction h with
  | last ht => exact .last (by rw [he, ht])
  | more ht _ ih => exact .more (by rw [he, ht]) ih

variable {R R' : I → Prop} {f g : (I → List A) → List A} {P : (I → List A) → Prop}

/-- Empty-stack requirements can be strengthened. -/
theorem mono (hf : Prints R f) (h : ∀ i, R i → R' i) : Prints R' f := by
  obtain ⟨S, hS, p, t, hp⟩ := hf
  exact ⟨S, hS, p, t, fun x u m hu => hp x u m fun i hi => hu i (h i hi)⟩

/-- Replace the output function by a pointwise equal one. -/
theorem congr (hf : Prints R f) (h : ∀ x, f x = g x) : Prints R g :=
  (funext h : f = g) ▸ hf

/-- Return without emitting any symbols. -/
theorem nil : Prints R (fun _ : I → List A => []) := by
  refine ⟨Unit, inferInstance, ⟨(), fun _ _ => (.inr true, fun _ => .stay)⟩,
    1, fun _ _ _ _ _ _ => ⟨1, true, by simp, .last rfl⟩⟩

/-- Emit one fixed symbol. -/
theorem emit (a : A) : Prints R (fun _ : I → List A => [a]) := by
  refine ⟨Unit, inferInstance, ⟨(), fun _ _ =>
    (.inr true, fun k => k.elim (.push a) (fun _ => .stay))⟩,
    1, fun _ _ _ _ _ _ => ⟨1, true, by simp, .last ?_⟩⟩
  refine Prod.ext rfl ?_
  funext i
  cases i <;> rfl

/-- Run two programs consecutively on the same output stack. -/
theorem append (hf : Prints R f) (hg : Prints R g) : Prints R (fun x => f x ++ g x) := by
  obtain ⟨S, hS, p, t, hp⟩ := hf
  obtain ⟨T, hT, q, r, hq⟩ := hg
  refine ⟨S ⊕ T ⊕ T, inferInstance, chain p q q, t + r, fun x u m hu hx z => ?_⟩
  obtain ⟨n, b, hn, hs⟩ := hp x u m hu hx z
  obtain ⟨l, c, hl, ht⟩ := hq x u m hu hx ((f x).reverse ++ z)
  rw [List.reverse_append, List.append_assoc]
  exact ⟨l + n, c, by rw [Polynomial.eval_add]; omega, run_chain hs (by simp [ht])⟩

/-- Emit a fixed list. -/
theorem const (w : List A) : Prints R (fun _ : I → List A => w) := by
  induction w with
  | nil => exact nil
  | cons a w ih => exact (emit a).append ih

/-- A suffix test may select one of two output programs. -/
theorem branch [DecidablePred P] (hp : Tests R P) (hf : Prints R f) (hg : Prints R g) :
    Prints R (fun x => if P x then f x else g x) := by
  obtain ⟨S, hS, p, t, h⟩ := hp
  obtain ⟨T, hT, q, r, hq⟩ := hf
  obtain ⟨U, hU, w, d, hw⟩ := hg
  refine ⟨S ⊕ T ⊕ U, inferInstance, chain (spare p) q w,
    t + r + d, fun x u m hu hx z => ?_⟩
  obtain ⟨n, b, hn, hb, hs⟩ := h x u m hu hx
  have hr : (spare p).Run (spare p).start (outBuf x u z) n b (outBuf x u z) :=
    by
      have e : outBuf x u z = keep z (buf x u) := by funext i; cases i <;> rfl
      rw [e]
      exact run_spare hs z
  rw [Polynomial.eval_add, Polynomial.eval_add]
  by_cases ht : P x
  · obtain ⟨l, c, hl, hc⟩ := hq x u m hu hx z
    simp only [ite_eq_left ht]
    exact ⟨l + n, c, by omega, run_chain hr (by rw [ite_eq_left (hb.mpr ht)]; exact hc)⟩
  · obtain ⟨l, c, hl, hc⟩ := hw x u m hu hx z
    simp only [ite_eq_right ht]
    exact ⟨l + n, c, by omega, run_chain hr (by rw [ite_eq_right (mt hb.mp ht)]; exact hc)⟩

end NeuralCodes.Stack.Prints
