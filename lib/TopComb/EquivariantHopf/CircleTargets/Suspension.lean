module

public import TopComb.EquivariantHopf.CircleTargets.Classification
public import TopComb.GCW.HopfTheorem.DegreeImage

/-!
# The condition `n(K) ≠ 1` for maps from a suspension

T. tom Dieck, *Transformation Groups*, pp. 129–130. For the degree homomorphism on `[ΣA, Y]⁰_G` the
space `Y^G` is simply connected and `1 + dim X^{>K} < n(K)` for `X = ΣA` and all `K` in
`φ(G, X, Y)`. The structure `TopComb.SuspensionHopf` also contains `n(K) ≠ 1`. We show that this
follows from the other assumptions: if `n(K) = 1`, then `X^{>K}` is empty. The base point of `X` is
fixed under `G`, hence `K = G`, and `π₁(Y^G) = 0` shows that `G` is not in `φ(G, X, Y)`.

* `TopComb.ne_one_of_simplyConnected`.
* `TopComb.SuspensionHopf.ofSimplyConnected`: the structure without the condition `n(K) ≠ 1`.
-/

@[expose] public section

noncomputable section

open Set Topology

namespace TopComb

variable {G : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G]

omit [DiscreteTopology G] in
/-- Let `X` be a `G`-complex with a fixed point and let `Y^G` be simply connected. If
`1 + dim X^{>K} < n(K)` for a group `K` in `φ(G, X, Y)`, then `n(K) ≠ 1`. -/
theorem ne_one_of_simplyConnected {X Y : Type} [MulAction G X] [MulAction G Y]
    [TopologicalSpace X] [TopologicalSpace Y]
    {n : Subgroup G → ℕ} {H : Subgroup G} (K : RelGCWComplex.{0, 0} G (univ : Set X) ∅) {x₀ : X}
    (hx : ∀ g : G, g • x₀ = x₀) (hY : SimplyConnectedSpace (MulAction.fixedPoints G Y))
    (hH : H ∈ hopfSupport X Y n) (hdim : fixedAbove H X ⊆ K.skeletonLT (n H - 1)) : n H ≠ 1 := by
  intro h1
  rw [h1, Nat.sub_self, K.skeletonLT_zero] at hdim
  have hs : MulAction.stabilizer G x₀ = ⊤ := eq_top_iff.2 fun g _ ↦ hx g
  have hT : H = ⊤ := by
    by_contra hne
    exact hdim ⟨fun g ↦ hx g, fun h ↦ hne (h.symm.trans hs)⟩
  subst hT
  obtain ⟨-, y, hy⟩ := hH
  rw [h1] at hy
  have he : MulAction.fixedPoints (⊤ : Subgroup G) Y = MulAction.fixedPoints G Y := by
    ext y
    exact ⟨fun h g ↦ h ⟨g, trivial⟩, fun h g ↦ h g⟩
  have hsc : SimplyConnectedSpace (MulAction.fixedPoints (⊤ : Subgroup G) Y) := by
    rw [he]
    exact hY
  exact not_subsingleton_iff_nontrivial.2 hy
    (HomotopyGroup.pi1EquivFundamentalGroup.subsingleton)

variable [Finite G] {A : Type} [MulAction G A]
  [TopologicalSpace A] [T2Space A] [ContinuousSMul G A] {a₀ : A} {ha : ∀ g : G, g • a₀ = a₀}
  {Y : Type} [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y] {y₀ : Y}
  {K : RelGCWComplex.{0, 0} G (univ : Set A) {a₀}} {n : Subgroup G → ℕ} {R : Set (Subgroup G)}

/-- **The assumptions for tom Dieck II(4.16)–(4.18)** without the condition `n(K) ≠ 1`: the spaces
`X = ΣA` and `Y` satisfy II(4.10), `n(K)` depends only on the conjugacy class of `K`,
`1 + dim X^{>K} < n(K)` for all `K` in `φ(G, X, Y)`, and `Y^G` is simply connected. -/
def SuspensionHopf.ofSimplyConnected (A : HopfAssumptions (GSuspension.complex ha K) Y n)
    (O : HopfOrientation G (GSuspension ha) Y n) (hn : ∀ g H, n (mapConjSubgroup g H) = n H)
    (hdim : ∀ H ∈ hopfSupport (GSuspension ha) Y n, 0 < n H ∧
      fixedAbove H (GSuspension ha) ⊆ (GSuspension.complex ha K).skeletonLT (n H - 1))
    (hy : y₀ ∈ MulAction.fixedPoints G Y)
    (hY : SimplyConnectedSpace (MulAction.fixedPoints G Y))
    (hR : HopfRepresentatives (GSuspension ha) Y n R) : SuspensionHopf ha y₀ K n R where
  assumptions := A
  orientation := O
  dim_conj := hn
  dim_above := hdim
  dim_ne_one H hH := ne_one_of_simplyConnected (GSuspension.complex ha K)
    (GSuspension.smul_pt ha) hY hH (hdim H hH).2
  base_fixed := hy
  simplyConnected := hY
  representatives := hR

end TopComb
