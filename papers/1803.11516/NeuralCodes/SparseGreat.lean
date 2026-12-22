module

public import NeuralCodes.LinkCompleteness
public import NeuralCodes.SparseCheck
public import NeuralCodes.TableShape
public import NeuralCodes.TableHardness

/-!
# Complexity of local greatness at fixed sparsity

The syntax check rejects malformed inputs and rows with more than `k` set bits.
For valid tables the certificate contains one collapse sequence per missing face.
The lower bound already holds when all codewords have size at most five.
-/

@[expose] public section

namespace NeuralCodes

open OrderCert LinkCert

/-- Recognition on codeword tables with a fixed bound on codeword size. -/
def sparseGreat (k : ℕ) : Tape → Prop → Prop :=
  tableAnswer (fun _ C => C.LocallyGreat) (fun _ C => C.IsSparse k)

/-- A single certificate with at most `4 ^ k` symbols per input symbol suffices.
The implication from acceptance holds even for longer certificates. -/
theorem sparseGreat_verifier (k : ℕ) :
    ∃ (f : Word → Bool) (M : Turing.TM2ComputableInPolyTime id id (fun w => [answer (f w)])),
      (∀ j, Finite (M.tm.Γ j)) ∧
      (∀ w c, f (pack w c) = true → sparseGreat k w True) ∧
      ∀ w, sparseGreat k w True →
        ∃ c : ProofTape, c.length ≤ 4 ^ k * w.length ∧ f (pack w c) = true := by
  obtain ⟨f, M, hm, hf⟩ := sparse_machine k
  refine ⟨f, M, hm, ?_, ?_⟩
  · intro w c h
    obtain ⟨hs, ha⟩ := (hf _).mp h
    obtain ⟨m, C, he, hk⟩ := (sparseShape_iff k w c).mp hs
    exact ⟨m, C, he, hk, iff_true_intro (LinkCert.sound he hk ha)⟩
  rintro w ⟨m, C, he, hk, hg⟩
  obtain ⟨c, hl, ha⟩ := LinkCert.complete he hk (hg.mpr trivial)
  exact ⟨c, hl, (hf _).mpr ⟨(sparseShape_iff k w c).mpr ⟨m, C, he, hk⟩, ha⟩⟩

/-- NP membership on arbitrary input words for every fixed sparsity. -/
theorem sparseGreat_inNP (k : ℕ) : InNP (fun w => sparseGreat k w True) := by
  obtain ⟨f, M, hm, hs, hc⟩ := sparseGreat_verifier k
  refine ⟨Polynomial.C (4 ^ k) * Polynomial.X, f, M, hm, fun w _ ha => ha.trans ?_⟩
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  exact ⟨hc w, by rintro ⟨c, -, h⟩; exact hs w c h⟩

theorem sparseGreat_hard {k : ℕ} (h : 5 ≤ k) : Cook.TableHard (sparseGreat k) := by
  intro L hL
  obtain ⟨f, M, hm, hf⟩ := Cook.greatnessFive_hard L hL
  refine ⟨f, M, hm, fun w => ?_⟩
  obtain ⟨n, C, he, hb, ha⟩ := hf w
  exact ⟨n, C, he, fun σ hs => (hb σ hs).trans h, ha⟩

/-- At every fixed sparsity bound of at least five, recognition of local greatness
is NP-complete. The reductions output valid tables on both yes and no instances. -/
theorem sparseGreat_complete {k : ℕ} (h : 5 ≤ k) :
    InNP (fun w => sparseGreat k w True) ∧ Cook.TableHard (sparseGreat k) :=
  ⟨sparseGreat_inNP k, sparseGreat_hard h⟩

end NeuralCodes
