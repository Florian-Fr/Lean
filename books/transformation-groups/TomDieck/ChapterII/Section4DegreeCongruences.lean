module

public import TopComb.EquivariantHomotopy.HomotopyRepDegree.SuspensionCongruences

/-!
# Chapter II, Section 4: Theorem (4.19)

T. tom Dieck, *Transformation Groups*, pp. 130–132, for a finite group `G`. The hypotheses (i)–(vii)
on the suspension `X = ΣA` of a pointed `G`-complex `A` and a pointed `G`-space `Y` are
`TopComb.CongruenceAssumptions`. For finite `G`, the set `φ(G)` consists of the conjugacy classes of
all subgroups, so (ii), (iii), (iv) and (vii) concern all subgroups `H` of `G`. The products over
the conjugacy classes `(H)` in `φ(G, X)` are products over a set `R` of representatives, as in
(4.16)–(4.18), and `(H) ≤ (K)` means that `H` is conjugate to a subgroup of `K`.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction

namespace TomDieck

open TopComb

variable {G : Type} [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G] {A : Type}
  [MulAction G A] [TopologicalSpace A] [T2Space A] [ContinuousSMul G A] {a₀ : A}
  {ha : ∀ g : G, g • a₀ = a₀} {K : RelGCWComplex.{0, 0} G (univ : Set A) {a₀}} {Y : Type}
  [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y] {y₀ : Y} {n : Subgroup G → ℕ}
  {R : Set (Subgroup G)} [Fintype R]

/-- **The congruence (4.20, H)** (p. 131): `∑_{(K) ≥ (H)} a(H, K) z(K) ≡ 0 mod |WH|`, for integers
`a(H, K)` which vanish unless `(H) ≤ (K)`. -/
def display_II_4_20 (a : R → R → ℤ) (z : R → ℤ) (H : R) : Prop :=
  ∑ L, a H L * z L ≡ 0 [ZMOD Nat.card (NormalizerQuotient H.1)]

variable (P : CongruenceAssumptions ha K y₀ n)
  (oX : ∀ H : Subgroup G, CohomologyOrientation (fixedPoints H (GSuspension ha)) (n H))
  (oY : ∀ H : Subgroup G, CohomologyOrientation (fixedPoints H Y) (n H))
  (hR : HopfRepresentatives (GSuspension ha) Y n R)

/-- **Theorem (4.19)(i)** (p. 131) for finite `G`. There are integers `a(H, K)` for `(H) ≤ (K)` in
`φ(G, X)`, with `a(H, H) = 1`, such that a function `z` in `C(G, X)` is contained in the image of
`φ : [X, Y]⁰_G → C(G, X)` if and only if the congruences (4.20, H) hold for all `(H)` in
`φ(G, X)`. -/
theorem theorem_II_4_19_i :
    letI := (P.suspensionHopf oX oY hR).addCommGroup
    ∃ a : R → R → ℤ, (∀ H, a H H = 1) ∧
      (∀ H L, a H L ≠ 0 → ∃ g : G, mapConjSubgroup g H.1 ≤ L.1) ∧
      ∀ z, z ∈ (P.suspensionHopf oX oY hR).degreeHom.range ↔ ∀ H, display_II_4_20 a z H := by
  obtain ⟨e, he⟩ := P.exists_triangularSystem oX oY hR
  rw [SuspensionHopf.range_degreeHom]
  exact he.exists_congruences

/-- **Theorem (4.19)(ii)** (p. 131) for finite `G`. The image of `φ` has a `ℤ`-basis `e(H)`, `(H)`
in `φ(G, X)`, with `e(H)(K) ≡ 0 mod |WH|` for all `(K)`, with `e(H)(K) = 0` unless `(K) ≤ (H)`, and
with `e(H)(H) = |WH|`. -/
theorem theorem_II_4_19_ii :
    letI := (P.suspensionHopf oX oY hR).addCommGroup
    ∃ e : Module.Basis R ℤ (P.suspensionHopf oX oY hR).degreeHom.range,
      (∀ H L, (Nat.card (NormalizerQuotient H.1) : ℤ) ∣ (e H : R → ℤ) L) ∧
      (∀ H L, (¬ ∃ g : G, mapConjSubgroup g L.1 ≤ H.1) → (e H : R → ℤ) L = 0) ∧
      ∀ H, (e H : R → ℤ) H = Nat.card (NormalizerQuotient H.1) := by
  obtain ⟨e, he⟩ := P.exists_triangularSystem oX oY hR
  rw [SuspensionHopf.range_degreeHom]
  obtain ⟨b, hb⟩ := he.exists_basis
  have hb' (H L : R) : (b H : R → ℤ) L = e H L := congrFun (hb H) L
  refine ⟨b, fun H L ↦ ?_, fun H L h ↦ ?_, fun H ↦ ?_⟩
  · exact (hb' H L).symm ▸ he.dvd H L
  · exact (hb' H L).trans (not_not.mp fun hne ↦ h (he.upper H L hne))
  · exact (hb' H H).trans (he.diag H)

/-- **Remark on (4.19)** (p. 132) for finite `G`. The exponent of the cokernel of `φ` is the least
common multiple of the numbers `|WH|`, `(H)` in `φ(G, X)`. -/
theorem theorem_II_4_19_exponent :
    letI := (P.suspensionHopf oX oY hR).addCommGroup
    AddMonoid.exponent ((R → ℤ) ⧸ (P.suspensionHopf oX oY hR).degreeHom.range) =
      Finset.univ.lcm fun H : R ↦ Nat.card (NormalizerQuotient H.1) := by
  obtain ⟨e, he⟩ := P.exists_triangularSystem oX oY hR
  rw [SuspensionHopf.range_degreeHom]
  exact he.exponent_quotient

end TomDieck
