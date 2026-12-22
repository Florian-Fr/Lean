module

public import NeuralCodes.Rule

/-!
# Propagation of the marker relation

Powers of the shift relation carry the initial pair of a rule to every translated
pair. The rule letter commutes with the marker, so commutation with the marker is
equivalent at the two configurations of each pair.
-/

@[expose] public section

namespace NeuralCodes.Counter

variable {Q E G : Type} {R : E → Rule Q} {H : Set Q} [Group G]

/-- The state letter at position `x` commutes with the marker. -/
def Marked (M : Model R H G) (i : Q) (x : ℤ) : Prop :=
  lamp M.a (M.q i) x * M.z = M.z * lamp M.a (M.q i) x

private theorem lamp_at (a b : G) (m : ℕ) (x r : ℤ) :
    lamp a b (m * x + r) = ((a ^ m) ^ x)⁻¹ * lamp a b r * (a ^ m) ^ x := by
  rw [add_comm]
  simp only [lamp, zpow_add, zpow_mul, zpow_natCast, mul_inv_rev, mul_assoc]

/-- The two defining shift relations identify all positions of the rule. -/
theorem Model.translate (M : Model R H G) (e : E) (x : ℤ) :
    SemiconjBy (M.t e) (lamp M.a (M.q (R e).src) ((R e).m * x + (R e).r))
      (lamp M.a (M.q (R e).dst) ((R e).n * x + (R e).s)) := by
  have hs : SemiconjBy (M.t e) (M.a ^ (R e).m) (M.a ^ (R e).n) := M.shift e
  have ht := hs.zpow_right x
  rw [lamp_at, lamp_at]
  exact (ht.inv_right.mul_right (M.state e)).mul_right ht

private theorem transfer {t a b z : G} (h : SemiconjBy t a b) (hz : SemiconjBy t z z) :
    a * z = z * a ↔ b * z = z * b := by
  rw [← mul_left_cancel_iff (a := t), (h.mul_right hz).eq, (hz.mul_right h).eq,
    mul_right_cancel_iff]

/-- The marker relation holds at the stopping states and is invariant under every rule. -/
theorem Model.invariant (M : Model R H G) : Invariant R H (Marked M) := by
  constructor
  · intro i hi
    simpa [Marked, lamp] using M.stop i hi
  intro e x
  exact transfer (M.translate e x) (M.mark e)

end NeuralCodes.Counter
