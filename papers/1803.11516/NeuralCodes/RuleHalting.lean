module

public import NeuralCodes.CounterRules
public import NeuralCodes.CounterSimulation
public import NeuralCodes.PatternAction

/-!
# Halting as equality in the group

The finite affine rules cover every integer configuration. The states which
eventually reach a halt form an invariant. Every invariant contains those states:
it contains every position of a halting label by translation, then propagates
backwards through any finite computation.
-/

@[expose] public section

namespace NeuralCodes.Counter

open Function

variable {Q : Type} (prog : Q → Instr Q)

private theorem one_step (p : Q × ℤ) :
    Finishes prog p.1 p.2 ↔ Finishes prog (tick prog p).1 (tick prog p).2 := by
  simp only [Finishes, Prod.mk.eta]
  constructor
  · rintro ⟨_ | n, hn⟩
    · change prog p.1 = .halt at hn
      exact ⟨0, by simp [tick, hn]⟩
    exact ⟨n, by rwa [iterate_succ_apply] at hn⟩
  rintro ⟨n, hn⟩
  exact ⟨n + 1, by rwa [iterate_succ_apply]⟩

private theorem minimal (P : Q → ℤ → Prop)
    (hz : ∀ i, prog i = .halt → P i 0)
    (hn : ∀ p : Q × ℤ, P p.1 p.2 ↔ P (tick prog p).1 (tick prog p).2)
    (i : Q) (x : ℤ) (h : Finishes prog i x) : P i x := by
  have stop (q : Q) (hq : prog q = .halt) (y : ℤ) : P q y := by
    have step (t : ℤ) : P q t ↔ P q (t + 1) := by simpa [tick, hq] using hn (q, t)
    induction y using Int.induction_on with
    | zero => exact hz q hq
    | succ n ih => exact (step _).mp ih
    | pred n ih => exact (step _).mpr (by simpa using ih)
  obtain ⟨n, h⟩ := h
  induction n generalizing i x with
  | zero => exact stop i h x
  | succ n ih =>
    rw [iterate_succ_apply] at h
    exact (hn (i, x)).mpr (ih _ _ h)

/-- A finite presentation implementing one counter machine for every input. -/
theorem machine_group [Fintype Q] :
    ∃ (E : Type) (_ : Fintype E) (R : E → Rule Q) (H : Set Q),
      ∀ q (n : ℕ), Marked (standard R H) q ((2 : ℤ) ^ n) ↔ Stops prog q (input n) := by
  obtain ⟨E, hE, R, hr, hc⟩ := finite_rules prog
  let H := {q | prog q = .halt}
  refine ⟨E, hE, R, H, fun q n => ?_⟩
  rw [← finishes_iff, marked_iff]
  constructor
  · intro h
    refine h (Finishes prog) ⟨fun i hi => ⟨0, hi⟩, fun e x => ?_⟩
    have hs := one_step prog ((R e).src, (R e).m * x + (R e).r)
    rw [hr] at hs
    exact hs
  intro h P hp
  apply minimal prog P hp.1 _ _ _ h
  rintro ⟨i, y⟩
  obtain ⟨e, x, rfl, rfl⟩ := hc i y
  rw [hr]
  exact hp.2 e x

end NeuralCodes.Counter
