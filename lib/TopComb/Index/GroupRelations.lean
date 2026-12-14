module

public import TopComb.Index.Conn
public import TopComb.Covering.FiniteDold
public import TopComb.Volovikov.Ozaydin
public import TopComb.Volovikov.CharacterFamily
public import PaperLib.Topology.BorsukUlam.EquivariantHomotopy

@[expose] public section

/-!
# Connectivity obstructions for finite groups

The relations between connectivity and equivariant maps for finite groups, with connectivity in the
integer form `ConnGE` of `Index/Conn.lean` and maps as PaperLib's `EquivariantMap G X Y`:

* **Dold**: an equivariant map from a `(d - 1)`-connected free `G`-space to a finite free
  `G`-CW complex of dimension `m` forces `d ≤ m` (`le_of_equivariantMap_freeCells`,
  `isEmpty_equivariantMap_of_connGE`, from `ConnectedCover.finite_cell_dold`).
* **Volovikov**: for `r` a prime power, a `((r - 1) D - 1)`-connected `𝔖_r`-space has no
  `𝔖_r`-map to `W_r^{⊕D} ∖ {0}` (`not_connGE_of_map_Wne`, from `not_isNConnected_of_map_Wne`);
  the form for families of characters of `(ℤ/p)^k` (`Volovikov.exists_common_zero_of_connGE`).
* **Shellability**: the realization of a shellable `(k + 1)`-dimensional complex is `k`-connected
  (`connGE_of_isShellable`, from `isNConnected_of_isShellable`).
-/

noncomputable section
namespace TopComb

open ConnectedCover EquivariantMorse

/-! ### Dold's theorem -/

section Dold

variable {G : Type} [Group G] [Fintype G] [Nontrivial G] {E Y : Type} [TopologicalSpace E]
  [MulAction G E] [ContinuousConstSMul G E] [IsCancelSMul G E] [TopologicalSpace Y]
  [MulAction G Y]

/-- **Dold's theorem.** For a nontrivial finite group `G`, an equivariant map from a free
`(d - 1)`-connected `G`-space `E` to a finite free `G`-CW complex `Y` of dimension `m`
(`FreeCells G Y m`) forces `d ≤ m` (`ConnectedCover.finite_cell_dold`). -/
theorem le_of_equivariantMap_freeCells {d m : ℕ} (hE : ConnGE E ((d : ℤ) - 1))
    (hY : FreeCells G Y m) (f : EquivariantMap G E Y) : d ≤ m := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact Nat.zero_le m
  · exact finite_cell_dold G E d (hE.connectedBelow hd) m Y hY f.toContinuousMap
      fun g x => f.map_smul' g x

/-- **Dold's theorem**, map form: there is no equivariant map from a free `k`-connected `G`-space to
a finite free `G`-CW complex of dimension at most `k`. -/
theorem isEmpty_equivariantMap_of_connGE {k : ℤ} {m : ℕ} (hE : ConnGE E k)
    (hY : FreeCells G Y m) (hk : (m : ℤ) ≤ k) : IsEmpty (EquivariantMap G E Y) :=
  ⟨fun f => by
    have := le_of_equivariantMap_freeCells (d := m + 1) (hE.mono (by omega)) hY f
    omega⟩

end Dold

/-! ### Volovikov's theorem -/

/-- **Volovikov's theorem** in integer form. For `r` a prime power and a `𝔖_r`-space `X` with
`conn X ≥ (r - 1) D - 1`, there is no continuous `𝔖_r`-map `X → W_r^{⊕D} ∖ {0}`
(`not_isNConnected_of_map_Wne` with `Volovikov.not_equivariant_of_isNConnected`; for `D = 0` the
target is empty). A. Yu. Volovikov, *On a topological generalization of the Tverberg theorem*, Math.
Notes 59 (1996). -/
theorem not_connGE_of_map_Wne {r D : ℕ} (hr : IsPrimePow r) {X : Type} [TopologicalSpace X]
    [MulAction (Equiv.Perm (Fin r)) X] [ContinuousConstSMul (Equiv.Perm (Fin r)) X]
    {g : X → Fin r → Fin D → ℝ} (hg : Continuous g) (hgW : ∀ x, g x ∈ Wne r D)
    (hge : ∀ (π : Equiv.Perm (Fin r)) (x : X), g (π • x) = tupAct π (g x)) :
    ¬ ConnGE X (((r : ℤ) - 1) * D - 1) := by
  intro hc
  have hr1 : 1 < r := hr.one_lt
  rcases Nat.eq_zero_or_pos D with rfl | hD
  · obtain ⟨x⟩ := hc.nonempty (by simp)
    exact (show g x ∈ W r 0 ∧ g x ≠ 0 from hgW x).2 (funext fun _ => funext fun j => j.elim0)
  · obtain ⟨n, hn⟩ : ∃ n, n = (r - 1) * D := ⟨_, rfl⟩
    have hn1 : 1 ≤ n := hn ▸ Nat.mul_pos (by omega) hD
    have hcast : ((r : ℤ) - 1) * D - 1 = ((n - 1 : ℕ) : ℤ) := by
      rw [Nat.cast_sub hn1, hn, Nat.cast_mul, Nat.cast_sub hr1.le]
      push_cast
      ring
    rw [hcast, connGE_natCast_iff, hn] at hc
    exact not_isNConnected_of_map_Wne hr (Volovikov.not_equivariant_of_isNConnected r D) hg hgW hge
      hc

/-- **Volovikov's theorem for a family of characters**, in integer form: for `G` commutative of
exponent `p` prime and `conn X ≥ |ι| n - 1` (`n = periodicityDegree p`), continuous functions
`φ_j : X → ℂ` transforming by nontrivial characters `χ_j` have a common zero
(`Volovikov.exists_common_zero`; for `ι` empty any point of the nonempty space `X` is one). -/
theorem Volovikov.exists_common_zero_of_connGE {p : ℕ} [Fact p.Prime] {G : Type} [Group G]
    (hcomm : ∀ g h : G, g * h = h * g) (hexp : ∀ g : G, g ^ p = 1)
    {ι : Type} [Fintype ι] (χ : ι → (G →* Multiplicative (ZMod p))) (hχ : ∀ j, χ j ≠ 1)
    {X : Type} [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]
    (hconn : ConnGE X (((Fintype.card ι * Volovikov.periodicityDegree p : ℕ) : ℤ) - 1))
    (φ : ι → X → ℂ) (hφ : ∀ j, Continuous (φ j))
    (heq : ∀ j (g : G) x, φ j (g • x) = Volovikov.ζ p ^ (Multiplicative.toAdd (χ j g)).val * φ j x)
    (hreal : p = 2 → ∀ j x, (φ j x).im = 0) :
    ∃ x, ∀ j, φ j x = 0 := by
  have hpd : 0 < Volovikov.periodicityDegree p := by
    unfold Volovikov.periodicityDegree
    split_ifs <;> norm_num
  obtain ⟨n, hn⟩ : ∃ n, n = Fintype.card ι * Volovikov.periodicityDegree p := ⟨_, rfl⟩
  rw [← hn] at hconn
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.mp
      ((Nat.mul_eq_zero.mp (hn ▸ h0)).resolve_right hpd.ne')
    obtain ⟨x⟩ := hconn.nonempty (by omega)
    exact ⟨x, fun j => isEmptyElim j⟩
  · rw [show (n : ℤ) - 1 = ((n - 1 : ℕ) : ℤ) by omega, connGE_natCast_iff, hn] at hconn
    exact Volovikov.exists_common_zero hcomm hexp χ hχ hconn φ hφ heq hreal

/-! ### Shellable complexes -/

/-- **Kozlov**: the realization of a shellable `(k + 1)`-dimensional complex is `k`-connected
(`isNConnected_of_isShellable`). -/
theorem connGE_of_isShellable {ι : Type} [Nonempty ι] (K : AbstractSimplicialComplex ι) {k : ℕ}
    (h : K.IsShellable (k + 1)) : ConnGE K.Realization k :=
  connGE_natCast_iff.mpr (isNConnected_of_isShellable K h)

end TopComb
