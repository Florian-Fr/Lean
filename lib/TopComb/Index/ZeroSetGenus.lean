module

public import TopComb.Index.Genus
public import Mathlib.Topology.TietzeExtension
public import Mathlib.Analysis.Complex.Tietze

@[expose] public section

/-!
# Genus of the zero set of an odd map

For an odd map `Sⁿ → E` with `E` a finite-dimensional real normed space,
the genus of its zero set is greater than `n - dim E`. The proof extends
and antisymmetrizes the odd map furnished by a genus cover.
-/

noncomputable section
open Set Metric Topology Module

namespace TopComb

open Examples

/-- The invariant zero set of an odd map of a sphere. -/
def sphereOddZeros {n : ℕ} {E : Type*} [AddCommGroup E]
    (f : Sphere n → E) (hf : ∀ x, f (-x) = -f x) : SubMulAction ℤˣ (Sphere n) where
  carrier := {x | f x = 0}
  smul_mem' g x hx := by
    rcases Int.units_eq_one_or g with h | h
    · simpa [h] using hx
    · rw [h, TauCeti.Sphere.neg_one_smul]
      change f (-x) = 0
      rw [hf, show f x = 0 from hx, neg_zero]

/-- The genus bound for odd zeros in terms of the sphere dimension and target dimension. -/
theorem not_genusLE_sphereOddZeros {n L : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : Sphere n → E} (hfc : Continuous f) (hfo : ∀ x, f (-x) = -f x)
    (hn : finrank ℝ E + L ≤ n) :
    ¬ GroupGenus.GenusLE ℤˣ (sphereOddZeros f hfo) L := by
  classical
  intro hgen
  let Z := sphereOddZeros f hfo
  have hZ : IsClosed (Z : Set (Sphere n)) := isClosed_eq hfc continuous_const
  have hZval (x : Z) : f x.1 = 0 := x.2
  have : NormalSpace Z := hZ.isClosedEmbedding_subtypeVal.normalSpace
  have : ContinuousConstSMul ℤˣ Z :=
    ⟨fun g => ((continuous_const_smul g).comp continuous_subtype_val).subtype_mk _⟩
  cases L with
  | zero =>
    obtain ⟨x, hx⟩ := BorsukUlam.exists_zero_of_odd_finrank (by omega) hfc hfo
    exact (GroupGenus.genusLE_zero_iff.mp hgen).false ⟨x, hx⟩
  | succ L =>
    obtain ⟨u, hu, hodd⟩ := (GroupGenus.genusLE_z2_iff.mp hgen).indexLE
    obtain ⟨v, hv⟩ := ContinuousMap.exists_restrict_eq hZ u
    let ψ : Sphere n → EuclideanSpace ℝ (Fin (L + 1)) := fun x => v x - v (-x)
    have hψc : Continuous ψ :=
      v.continuous.sub (v.continuous.comp (antipode n).continuous)
    have hψo (x : Sphere n) : ψ (-x) = -ψ x := by
      simp only [ψ, neg_neg, neg_sub]
    have hψ (x : Z) : ψ x.1 = 2 • u x := by
      have h₁ : v x.1 = u x := DFunLike.congr_fun hv x
      have h₂ : v ((-1 : ℤˣ) • x).1 = u ((-1 : ℤˣ) • x) :=
        DFunLike.congr_fun hv ((-1 : ℤˣ) • x)
      have h₃ : ((-1 : ℤˣ) • x).1 = -x.1 := TauCeti.Sphere.neg_one_smul x.1
      rw [h₃, hodd x] at h₂
      simp [ψ, h₁, h₂, two_smul, sub_neg_eq_add]
    have hdim : finrank ℝ (E × EuclideanSpace ℝ (Fin (L + 1))) ≤ n := by
      simpa [Module.finrank_prod] using hn
    obtain ⟨x, hx⟩ := BorsukUlam.exists_zero_of_odd_finrank hdim (hfc.prodMk hψc)
      (fun x => Prod.ext (hfo x) (hψo x))
    have hfx : f x = 0 := congrArg Prod.fst hx
    let z : Z := ⟨x, hfx⟩
    have hz : ψ x = 0 := congrArg Prod.snd hx
    have hzero : 2 • u z = 0 := (hψ z).symm.trans hz
    have hne : u z ≠ 0 := norm_ne_zero_iff.mp (by rw [hu z]; exact one_ne_zero)
    have hzeroR : (2 : ℝ) • u z = 0 := by simpa only [two_smul] using hzero
    exact hne ((smul_eq_zero.mp hzeroR).resolve_left (by norm_num))

end TopComb
