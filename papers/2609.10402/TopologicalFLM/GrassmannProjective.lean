module

public import TopologicalFLM.GrassmannDuality
public import TopologicalFLM.HomotopyProjective
public import TopologicalFLM.RealProjectivePowers
public import TauCeti.Topology.Grassmannian.Projectivization

@[expose] public section
noncomputable section
namespace TopologicalFLM.Geometry

open TauCeti Postnikov ContinuousMap
open scoped LinearAlgebra.Projectivization

/-- Lines and hyperplanes over the reals or complexes, identified with projective space. -/
def grassmannProjectivization (𝕜 : Type*) [RCLike 𝕜] {k n : ℕ} (hk : k ≤ n)
    (hl : k = 1 ∨ n-k = 1) : finiteGrassmannian 𝕜 k n ≃ₜ ℙ 𝕜 (Fin n → 𝕜) := by
  let e := (finiteGrassmannian.projectivizationHomeomorph 𝕜 n).symm
  by_cases h : k = 1
  · subst k; exact e
  · exact (grassmannDuality 𝕜 (l := 1) (by omega)).trans e

theorem transfer_power {X Y R : Type} [TopologicalSpace X] [TopologicalSpace Y] [CommRing R]
    {p d : ℕ} (e : X ≃ₜ Y) (h : HasPower Y R p d) : HasPower X R p d := by
  intro l hl
  obtain ⟨x,hx⟩ := h l hl
  refine ⟨pull e.toHomotopyEquiv.toFun _ _ x,?_⟩
  rw [←power_map]
  exact pull_ne _ hx

/-- Top power of the degree-one generator in the model of projective space by lines. -/
theorem real_line_powers (n : ℕ) (hn : 0 < n) : HasPower (ℙ ℝ (Fin n → ℝ)) (ZMod 2) 1 (n-1) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact transfer_power (RealProjectiveSpace.homeomorphProjectivization m).symm (real_projective_powers m)

/-- The mod-two input at real rank one or corank one in the Grassmannian vertex theorem. -/
theorem real_grassmannian_line_powers (k n : ℕ) (hk : k ≤ n) (hl : k = 1 ∨ n-k = 1) :
    HasPower (finiteGrassmannian ℝ k n) (ZMod 2) 1 (k*(n-k)) := by
  have hd : k*(n-k) = n-1 := by
    rcases hl with rfl | h
    · simp
    · rw [h, mul_one]; omega
  rw [hd]
  exact transfer_power (grassmannProjectivization ℝ hk hl) (real_line_powers n (by omega))

/-- The explicit projective-space vertex bound for real lines and hyperplanes. -/
theorem real_grassmannian_projective_vertices {V : Type} [Finite V] (K : AbstractSimplicialComplex V)
    (k m : ℕ) (hk : k ≤ m+1) (hl : k = 1 ∨ m+1-k = 1)
    (e : HomotopyEquiv K.Realization (finiteGrassmannian ℝ k (m+1))) :
    Real.exp (Real.sqrt (m : ℝ) / 2) / 2 ≤ (Nat.card V : ℝ) := by
  let f := (grassmannProjectivization ℝ hk hl).trans (RealProjectiveSpace.homeomorphProjectivization m).symm
  exact projective_homotopy_triangulation m K (e.trans f.toHomotopyEquiv)

end TopologicalFLM.Geometry
