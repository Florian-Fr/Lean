module

public import NeuralCodes.StackTest

/-!
# Changing the cursors of a test

Any injective relabelling of the cursors gives a test on a larger workspace.
All stacks outside the image are preserved, including their temporary data.
-/

@[expose] public section

namespace NeuralCodes.Stack

open Function

variable {A I J K H S : Type}

private noncomputable def move (f : K → H) (P : Program A K S) : Program A H S where
  start := P.start
  step s tops :=
    let t := P.step s (tops ∘ f)
    (t.1, extend f t.2 fun _ => .stay)

private theorem move_tick {f : K → H} (hf : Injective f) (P : Program A K S)
    (s : S) (x : K → List A) (z : H → List A) :
    (move f P).tick s (extend f x z) =
      ((P.tick s x).1, extend f (P.tick s x).2 z) := by
  have he : (fun i => (extend f x z i).head?) ∘ f = fun i => (x i).head? := by
    funext i
    simp [hf.extend_apply]
  simp only [move, Program.tick, he]
  refine Prod.ext rfl ?_
  funext j
  by_cases h : ∃ i, f i = j
  · obtain ⟨i, rfl⟩ := h
    simp only [hf.extend_apply]
  · simp only [extend_apply' _ _ _ h, Op.act]

private theorem move_run {f : K → H} (hf : Injective f) {P : Program A K S}
    {s x n b y} (z : H → List A) (h : P.Run s x n b y) :
    (move f P).Run s (extend f x z) n b (extend f y z) := by
  induction h with
  | last h => exact .last (by rw [move_tick hf, h])
  | more h _ ih => exact .more (by rw [move_tick hf, h]) ih

/-- Relabel cursors while reserving every prefix stack required by the test. -/
theorem Tests.reindex_of_le {P : (I → List A) → Prop} {R : I → Prop} {R' : J → Prop}
    (h : Tests R P) {f : I → J} (hf : Injective f) (hr : ∀ i, R i → R' (f i)) :
    Tests R' (fun x => P (x ∘ f)) := by
  let g : Keys I → Keys J := fun k => (f k.1, k.2)
  have hg : Injective g := by
    rintro ⟨i, a⟩ ⟨j, b⟩ h
    simp only [g, Prod.mk.injEq] at h
    exact Prod.ext (hf h.1) h.2
  obtain ⟨S, hS, M, p, hM⟩ := h
  refine ⟨S, hS, move g M, p, fun x u m hu hx => ?_⟩
  obtain ⟨n, b, hn, hb, hr⟩ := hM (x ∘ f) (u ∘ f) m
    (fun i h => hu _ (hr i h)) (fun i => hx (f i))
  have eq : extend g (buf (x ∘ f) (u ∘ f)) (buf x u) = buf x u := by
    funext k
    by_cases hh : ∃ j, g j = k
    · obtain ⟨j, rfl⟩ := hh
      rw [hg.extend_apply]
      rfl
    exact extend_apply' _ _ _ hh
  refine ⟨n, b, hn, hb, ?_⟩
  have lifted := move_run hg (buf x u) hr
  rw [eq] at lifted
  exact lifted

/-- Injectively assign the cursors of a test to selected tracks. -/
theorem Tests.reindex {P : (I → List A) → Prop} (h : Tests (fun _ => False) P)
    {f : I → J} (hf : Injective f) :
    Tests (fun _ => False) (fun x => P (x ∘ f)) :=
  h.reindex_of_le hf (fun _ => id)

end NeuralCodes.Stack
