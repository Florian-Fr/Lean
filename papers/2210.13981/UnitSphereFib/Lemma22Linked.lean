module

public import UnitSphereFib.NearbyInterlaced
public import UnitSphereFib.Punctured
public import UnitSphereFib.Lemma21
public import UnitSphereFib.Adams

@[expose] public section

/-!
# Lemma 2.2, the case `d = 2n + 1`: the fibers are pairwise linked

Let `E ⊆ ℝ^{2n+1}` be open and connected, fibered by unit `n`-spheres, and let `C` be the fiber
through `p ∈ E`. For `n = 0` there is no such fibration (`not_isFibration_zero`); let `n ≥ 1`.
Some fiber is interlaced with `C` (`exists_isInterlaced`, a Borsuk–Ulam argument on a cylinder
over `C`), interlacing with `C` is locally constant on the connected set `E ∖ C`
(`isInterlaced_of_isInterlaced`), so every other fiber is interlaced with `C`, and interlaced
disjoint unit spheres in `ℝ^{2n+1}` are linked (`lemma_2_1`).
-/

namespace UnitSphereFib

variable {n : ℕ}

/-- **Lemma 2.2 of arXiv:2210.13981, the case `d = 2n + 1`.** The fibers of a unit `n`-sphere
fibration of an open connected set `E ⊆ ℝ^{2n+1}` are pairwise linked. -/
theorem lemma_2_2_linked {E : Set (Euc (2 * n + 1))}
    {F : Euc (2 * n + 1) → UnitSphere (2 * n + 1) n} (hE : IsOpen E) (hc : IsConnected E)
    (hF : IsFibration E n F) : ∀ p ∈ E, ∀ q ∈ E, F p ≠ F q → Linked (F p) (F q) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact (not_isFibration_zero hc hF).elim
  intro p hp q hq hpq
  obtain ⟨q₀, hq₀, hne, hI⟩ := exists_isInterlaced hE hF hp
  have hI' : IsInterlaced (F p) (F q) :=
    isInterlaced_of_isInterlaced hn hE hc hF hp hq₀ hne hI hq (Ne.symm hpq)
  have hqp : q ∉ (F p).carrier := fun h => hpq (hF.eq_of_mem p hp q h).symm
  exact (lemma_2_1 (by omega) le_rfl (hF.disjoint_carrier hp hq hqp)).2 hI'

end UnitSphereFib
