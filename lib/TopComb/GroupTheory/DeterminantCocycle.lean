module

public import Mathlib.Algebra.Field.ZMod
public import TauCeti.RepresentationTheory.Homological.ContCohomology.LowDegree

@[expose] public section

/-!
# The determinant cocycle of the elementary abelian group of rank two

The determinant of two vectors in the prime field is a cocycle for the
trivial action. In odd characteristic its class is nonzero because every
coboundary is symmetric. On every proper subgroup the determinant vanishes.
-/

noncomputable section

open TauCeti.ContCohomology

namespace TopComb

section Cocycle

variable {p : ℕ} {G M : Type*} [Group G] [TopologicalSpace G] [DiscreteTopology G]
  [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M] [DistribMulAction G M]

/-- The determinant, read in coordinates supplied by a multiplicative equivalence. -/
def determinantOfGroupCoordinates
    (e : G ≃* Multiplicative (ZMod p × ZMod p)) (x y : G) : ZMod p :=
  (e x).toAdd.1 * (e y).toAdd.2 - (e x).toAdd.2 * (e y).toAdd.1

/-- A determinant determines a continuous two-cocycle with trivial coefficients. -/
def determinantTwoCocycle (e : G ≃* Multiplicative (ZMod p × ZMod p))
    (a : M ≃+ ZMod p) (htriv : ∀ (g : G) (z : M), g • z = z) : Z2 G M := by
  let f : G × G → M := fun xy => a.symm (determinantOfGroupCoordinates e xy.1 xy.2)
  refine ⟨f, mem_Z2_iff.mpr ⟨continuous_of_discreteTopology, d2_apply_eq_zero_iff.mp ?_⟩⟩
  funext ⟨x, y, z⟩
  apply a.injective
  have hmul (u v : G) : (e (u * v)).toAdd = (e u).toAdd + (e v).toAdd :=
    congrArg Multiplicative.toAdd (e.map_mul u v)
  simp only [d2_apply, f, determinantOfGroupCoordinates, htriv, map_sub, map_add,
    AddEquiv.apply_symm_apply, hmul, Prod.fst_add, Prod.snd_add,
    Pi.zero_apply, map_zero]
  ring

@[simp]
theorem determinantTwoCocycle_apply (e : G ≃* Multiplicative (ZMod p × ZMod p))
    (a : M ≃+ ZMod p) (htriv : ∀ (g : G) (z : M), g • z = z) (x y : G) :
    (determinantTwoCocycle e a htriv : G × G → M) (x, y) =
      a.symm (determinantOfGroupCoordinates e x y) := rfl

/-- The determinant cocycle represents a nonzero class when two is nonzero in the
coefficient ring. The two standard generators give opposite values of the cocycle. -/
theorem determinantTwoCocycle_class_ne_zero [ContinuousMul G]
    [ContinuousSMul G M] (e : G ≃* Multiplicative (ZMod p × ZMod p))
    (a : M ≃+ ZMod p) (htriv : ∀ (g : G) (z : M), g • z = z) (hp : (2 : ZMod p) ≠ 0) :
    (determinantTwoCocycle e a htriv : H2 G M) ≠ 0 := by
  intro hz
  have hb : (determinantTwoCocycle e a htriv : G × G → M) ∈ B2 G M :=
    (H2pi_eq_zero_iff (f := determinantTwoCocycle e a htriv)).mp hz
  obtain ⟨c, -, hc⟩ := mem_B2_iff'.mp hb
  let x := e.symm (Multiplicative.ofAdd (1, 0))
  let y := e.symm (Multiplicative.ofAdd (0, 1))
  have hxy : x * y = y * x := e.injective (by rw [map_mul, map_mul, mul_comm])
  have hsame : (determinantTwoCocycle e a htriv : G × G → M) (x, y) =
      (determinantTwoCocycle e a htriv : G × G → M) (y, x) := by
    rw [← hc x y, ← hc y x, htriv, htriv, hxy]
    abel
  have heq := congrArg a hsame
  simp [determinantOfGroupCoordinates, x, y] at heq
  exact hp (by linear_combination heq)

end Cocycle

/-- The determinant of two elements of a proper subgroup of the rank-two
elementary abelian group is zero. A pair with nonzero determinant generates
the group by solving for the two exponents over the prime field. -/
theorem determinantOfGroupCoordinates_eq_zero_of_mem_proper_subgroup
    {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    (e : G ≃* Multiplicative (ZMod p × ZMod p)) {P : Subgroup G} (hP : P ≠ ⊤)
    {x y : G} (hx : x ∈ P) (hy : y ∈ P) : determinantOfGroupCoordinates e x y = 0 := by
  by_contra hd
  apply hP
  apply top_unique
  intro z _
  let a := (e x).toAdd
  let b := (e y).toAdd
  let c := (e z).toAdd
  let d := determinantOfGroupCoordinates e x y
  let s := (c.1 * b.2 - c.2 * b.1) / d
  let t := (a.1 * c.2 - a.2 * c.1) / d
  have hcoords : (s * a.1 + t * b.1, s * a.2 + t * b.2) = c := by
    have hd' : d ≠ 0 := hd
    apply Prod.ext
    · change s * a.1 + t * b.1 = c.1
      dsimp only [s, t]
      field_simp [hd']
      change _ = c.1 * (a.1 * b.2 - a.2 * b.1)
      ring
    · change s * a.2 + t * b.2 = c.2
      dsimp only [s, t]
      field_simp [hd']
      change _ = c.2 * (a.1 * b.2 - a.2 * b.1)
      ring
  obtain ⟨i, hi⟩ := ZMod.intCast_surjective s
  obtain ⟨j, hj⟩ := ZMod.intCast_surjective t
  have hword : x ^ i * y ^ j = z := by
    apply e.injective
    apply Multiplicative.toAdd.injective
    rw [map_mul, map_zpow, map_zpow]
    change ((e x) ^ i).toAdd + ((e y) ^ j).toAdd = c
    change i • a + j • b = c
    rw [← hcoords]
    exact Prod.ext (by simp [zsmul_eq_mul, hi, hj]) (by simp [zsmul_eq_mul, hi, hj])
  exact hword ▸ P.mul_mem (P.zpow_mem hx i) (P.zpow_mem hy j)

end TopComb
