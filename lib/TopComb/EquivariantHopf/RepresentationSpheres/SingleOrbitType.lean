module

public import TopComb.EquivariantHomotopy.HomotopyRepDegree.PrimeDegrees
public import TopComb.EquivariantHomotopy.HomotopyRepDegree.RepresentationHopf
public import TopComb.EquivariantHopf.CircleTargets.Classification

/-!
# Homotopy representations with one isotropy group

Let `G` be a finite group and let `X` and `Y` be homotopy representations with the same dimension
function such that all points of `X` have the isotropy group `K`. For example, let `X` and `Y` be
unit spheres of sums of irreducible representations with kernel `K` of a commutative group. If there
is a `G`-map `f : X → Y` with `d(f^K) ≡ ± 1` modulo `|WK|`, then `X` and `Y` are `G`-homotopy
equivalent. This is a consequence of the equivariant Hopf theorem, T. tom Dieck, *Transformation
Groups*, II(4.11), in all dimensions `n(K) ≥ 1`.

* `TopComb.HomotopyRep.exists_degreeFunction_eq_of_stabilizer`: the realization of degrees;
* `TopComb.HomotopyRep.isGHomotopic_of_stabilizer`: maps with the same degree are `G`-homotopic;
* `TopComb.HomotopyRep.gHomotopyEquivalent_of_stabilizer`: the homotopy equivalence.
-/

@[expose] public section

open Set MulAction

namespace TopComb.HomotopyRep

variable {G : Type} [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G] {X Y : Type}
  [TopologicalSpace X] [MulAction G X] [TopologicalSpace Y] [MulAction G Y] {d : Subgroup G → ℕ}
  {K : Subgroup G}

omit [Finite G] [TopologicalSpace G] [DiscreteTopology G] [TopologicalSpace X]
  [TopologicalSpace Y] in
private theorem fixedAbove_eq_empty (hs : ∀ x : X, stabilizer G x = K) (H : Subgroup G)
    (hH : H ∈ isotropyTypes G X) : fixedAbove H X = ∅ := by
  obtain ⟨x, rfl⟩ := hH
  exact eq_empty_of_forall_notMem fun y hy ↦ hy.2 ((hs y).trans (hs x).symm)

/-- **Theorem II(4.11)(ii)** for homotopy representations with one isotropy group `K` and
`n(K) ≥ 1`: every integer congruent to `d(f^K)` modulo `|WK|` is the degree of a `G`-map. -/
theorem exists_degreeFunction_eq_of_stabilizer (hX : Geometric X d) (hY : Geometric Y d)
    (oX : RepOrientation X d) (oY : RepOrientation Y d) (hs : ∀ x : X, stabilizer G x = K)
    (hd : 2 ≤ d K) (f : GMap G X Y) {k : ℤ}
    (hk : k ≡ degreeFunction oX oY f K [ZMOD Nat.card (NormalizerQuotient K)]) :
    ∃ h : GMap G X Y, degreeFunction oX oY h K = k := by
  have := hX.continuous
  have := hY.continuous
  have := hX.toGeneralized.t2Space
  obtain ⟨C, -⟩ := hX.bounded
  obtain ⟨O, hO⟩ := exists_hopfOrientation hX hY oX oY
  obtain ⟨x⟩ := hX.nonempty_fixedPoints (H := K) (by omega)
  have hK : K ∈ isotropyTypes G X := ⟨x, hs x⟩
  have hp : 0 < d K - 1 := by omega
  have hm := mem_hopfSupport hY hK hp
  obtain ⟨h, h1, -⟩ := (hopfAssumptions hX hY C).exists_degree_eq_of_pos O hm hp
    (by rw [fixedAbove_eq_empty hs K hK]; exact empty_subset _) f (d := k)
    (by rw [hO]; exact hk)
  exact ⟨h, by rw [← hO K hm hp, h1]⟩

/-- **Theorem II(4.11)(iv)** for homotopy representations with one isotropy group `K` and
`n(K) ≥ 1`: two `G`-maps with the same degree at `K` are `G`-homotopic. -/
theorem isGHomotopic_of_stabilizer (hX : Geometric X d) (hY : Geometric Y d)
    (oX : RepOrientation X d) (oY : RepOrientation Y d) (hs : ∀ x : X, stabilizer G x = K)
    (hd : 2 ≤ d K) {f₀ f₁ : GMap G X Y}
    (hf : degreeFunction oX oY f₀ K = degreeFunction oX oY f₁ K) : IsGHomotopic G f₀.1 f₁.1 := by
  have := hX.continuous
  have := hY.continuous
  have := hX.toGeneralized.t2Space
  obtain ⟨C, -⟩ := hX.bounded
  obtain ⟨O, hO⟩ := exists_hopfOrientation hX hY oX oY
  have hK {H : Subgroup G} (hH : H ∈ hopfSupport X Y fun H ↦ d H - 1) : H = K := by
    obtain ⟨x, rfl⟩ := hH.1
    exact hs x
  refine ((hopfAssumptions hX hY C).isGHomotopic_iff_of_pos O (fun H hH ↦ ⟨?_, ?_⟩) f₀ f₁).2
    fun H hH ↦ ?_
  · rw [hK hH]
    omega
  · rw [fixedAbove_eq_empty hs H hH.1]
    exact empty_subset _
  · rw [hO, hO, hK hH, hf]

/-- Let `X` and `Y` be homotopy representations with the same dimension function, such that all
isotropy groups are equal to `K` and `n(K) ≥ 1`. If there is a `G`-map `f : X → Y` with
`d(f^K) ≡ ± 1` modulo `|WK|`, then `X` and `Y` are `G`-homotopy equivalent. -/
theorem gHomotopyEquivalent_of_stabilizer (hX : Geometric X d) (hY : Geometric Y d)
    (oX : RepOrientation X d) (oY : RepOrientation Y d) (hs : ∀ x : X, stabilizer G x = K)
    (hs' : ∀ y : Y, stabilizer G y = K) (hd : 2 ≤ d K) (f : GMap G X Y) (δ : ℤˣ)
    (hf : degreeFunction oX oY f K ≡ δ [ZMOD Nat.card (NormalizerQuotient K)]) :
    GHomotopyEquivalent G X Y := by
  have hδ : (δ : ℤ) * δ = 1 := by rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
  obtain ⟨u, hu⟩ := exists_degreeFunction_eq_of_stabilizer hX hY oX oY hs hd f hf.symm
  obtain ⟨g, hg⟩ := exists_inverse_modEq hX hY oX oY
    (Nat.card_pos (α := NormalizerQuotient K)).ne' u
    ((isCoprime_degreeFunction_iff hX hY oX oY u _).2 (by
      rintro _ ⟨x, rfl⟩
      rw [hs, hu]
      exact isCoprime_of_isUnit δ.isUnit))
  obtain ⟨v, hv⟩ := exists_degreeFunction_eq_of_stabilizer hY hX oY oX hs' hd g (k := δ) (by
    have h1 := (hg K).mul_left (δ : ℤ)
    rw [hu, ← mul_assoc, hδ, one_mul, mul_one] at h1
    exact h1.symm)
  refine ⟨u, v, ?_, ?_⟩
  · exact isGHomotopic_of_stabilizer hX hX oX oX hs hd (f₀ := v.comp u) (f₁ := GMap.id)
      (by rw [degreeFunction_comp oX oY oX, hv, hu, hδ, degreeFunction_id])
  · exact isGHomotopic_of_stabilizer hY hY oY oY hs' hd (f₀ := u.comp v) (f₁ := GMap.id)
      (by rw [degreeFunction_comp oY oX oY, hv, hu, hδ, degreeFunction_id])

end TopComb.HomotopyRep
