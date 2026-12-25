module

public import TopComb.ConfigurationProducts.SwapSquare

/-!
# The structural map of the little cubes operad on orbit spaces

Let `C_d(n)/𝔖_n` be the space `UnorderedCubes (Fin d) n` of the unordered configurations of `n`
little cubes. The structural map `(C_d(2^m) × C_d(2^m)) × C_d(2) → C_d(2^{m+1})` of the little cubes
operad induces a map
`(C_d(2^m)/𝔖 × C_d(2^m)/𝔖) ×_{ℤ/2} C_d(2) → C_d(2^{m+1})/𝔖` (`structureMap`), where `ℤ/2` acts by
the exchange of the two factors and of the two cubes.

See Section 4.2 and Definition 7.8 of P. V. M. Blagojević, F. R. Cohen, M. C. Crabb, W. Lück and
G. M. Ziegler, *Equivariant cohomology of configuration spaces mod 2* (2021), arXiv:2004.12350.
-/

@[expose] public section

noncomputable section

open Topology
open TopComb.WreathTower

namespace TopComb.ConfigurationProducts

/-- The space `C_d(n)/𝔖_n` of the unordered configurations of `n` little cubes, for
`ι = {1, …, d}`. -/
abbrev UnorderedCubes (ι : Type) (n : ℕ) : Type :=
  MulAction.orbitRel.Quotient (Equiv.Perm (Fin n)) (CubeConfiguration ι n)

variable {ι : Type} {n m : ℕ}

variable (ι n) in
/-- The projection `C_d(n) → C_d(n)/𝔖_n`. -/
def cubesProj : C(CubeConfiguration ι n, UnorderedCubes ι n) :=
  MulAction.orbitProj (Equiv.Perm (Fin n)) (CubeConfiguration ι n)

variable (ι n) in
theorem isOpenQuotientMap_cubesProj : IsOpenQuotientMap (cubesProj ι n) :=
  MulAction.isOpenQuotientMap_quotientMk

/-- Two configurations have the same image if and only if they consist of the same cubes. -/
theorem cubesProj_eq_iff {c c' : CubeConfiguration ι n} : cubesProj ι n c = cubesProj ι n c' ↔
    ∃ σ : Equiv.Perm (Fin n), ∀ i, c.cube i = c'.cube (σ i) := by
  refine MulAction.orbitProj_eq_iff.trans ⟨?_, ?_⟩
  · rintro ⟨σ, rfl⟩
    refine ⟨σ.symm, fun i ↦ ?_⟩
    obtain ⟨j, rfl⟩ := σ.surjective i
    rw [CubeConfiguration.cube_smul_apply, Equiv.symm_apply_apply]
  · rintro ⟨σ, h⟩
    refine ⟨σ.symm, CubeConfiguration.ext fun i ↦ ?_⟩
    obtain ⟨j, rfl⟩ := σ.symm.surjective i
    rw [CubeConfiguration.cube_smul_apply, h, Equiv.apply_symm_apply]

/-- The structural map is compatible with permutations of the letters of the two factors. -/
theorem cubesProj_composePair_congr {b₁ b₂ b₁' b₂' : CubeConfiguration ι (2 ^ m)}
    (h₁ : cubesProj ι _ b₁ = cubesProj ι _ b₁') (h₂ : cubesProj ι _ b₂ = cubesProj ι _ b₂')
    (a : CubeConfiguration ι 2) :
    cubesProj ι _ (composePair b₁ b₂ a) = cubesProj ι _ (composePair b₁' b₂' a) := by
  obtain ⟨σ, hσ⟩ := cubesProj_eq_iff.1 h₁
  obtain ⟨τ, hτ⟩ := cubesProj_eq_iff.1 h₂
  refine cubesProj_eq_iff.2 ⟨(blocks m).permCongr (Equiv.sumCongr σ τ), fun i ↦ ?_⟩
  obtain ⟨j | j, rfl⟩ := (blocks m).surjective i
  · rw [Equiv.permCongr_apply, Equiv.symm_apply_apply, Equiv.sumCongr_apply, Sum.map_inl,
      cube_composePair_inl, cube_composePair_inl, hσ]
  · rw [Equiv.permCongr_apply, Equiv.symm_apply_apply, Equiv.sumCongr_apply, Sum.map_inr,
      cube_composePair_inr, cube_composePair_inr, hτ]

/-- The structural map is compatible with the exchange of the two factors and the two cubes. -/
theorem cubesProj_composePair_swap (b₁ b₂ : CubeConfiguration ι (2 ^ m))
    (a : CubeConfiguration ι 2) :
    cubesProj ι _ (composePair b₂ b₁ ((-1 : ℤˣ) • a)) = cubesProj ι _ (composePair b₁ b₂ a) := by
  refine cubesProj_eq_iff.2 ⟨(blocks m).permCongr (Equiv.sumComm _ _), fun i ↦ ?_⟩
  obtain ⟨j | j, rfl⟩ := (blocks m).surjective i
  · rw [Equiv.permCongr_apply, Equiv.symm_apply_apply, Equiv.sumComm_apply, Sum.swap_inl,
      cube_composePair_inl, cube_composePair_inr, neg_one_smul_cubes]
    rfl
  · rw [Equiv.permCongr_apply, Equiv.symm_apply_apply, Equiv.sumComm_apply, Sum.swap_inr,
      cube_composePair_inr, cube_composePair_inl, neg_one_smul_cubes]
    rfl

variable (ι m) in
/-- The projection `(C_d(2^m) × C_d(2^m)) × C_d(2) → (C_d(2^m)/𝔖 × C_d(2^m)/𝔖) ×_{ℤ/2} C_d(2)`. -/
def pairCubesProj : C(CubeConfiguration ι (2 ^ m) × CubeConfiguration ι (2 ^ m) ×
    CubeConfiguration ι 2, SwapSquare (UnorderedCubes ι (2 ^ m)) (CubeConfiguration ι 2)) :=
  SwapSquare.mk.comp ((cubesProj ι _).prodMap ((cubesProj ι _).prodMap (.id _)))

instance : ContinuousConstSMul ℤˣ (CubeConfiguration ι 2) :=
  ⟨fun g ↦ continuous_const_smul (signToPerm g)⟩

variable (ι m) in
theorem isOpenQuotientMap_pairCubesProj : IsOpenQuotientMap (pairCubesProj ι m) :=
  SwapSquare.isOpenQuotientMap_mk.comp ((isOpenQuotientMap_cubesProj ι _).prodMap
    ((isOpenQuotientMap_cubesProj ι _).prodMap .id))

variable (ι m) in
/-- The structural map `μ : (C_d(2^m) × C_d(2^m)) × C_d(2) → C_d(2^{m+1})`, followed by the
projection. -/
def composePairProj : C(CubeConfiguration ι (2 ^ m) × CubeConfiguration ι (2 ^ m) ×
    CubeConfiguration ι 2, UnorderedCubes ι (2 ^ (m + 1))) :=
  (cubesProj ι _).comp ⟨fun p ↦ composePair p.1 p.2.1 p.2.2,
    continuous_fst.composePair (continuous_fst.comp continuous_snd)
      (continuous_snd.comp continuous_snd)⟩

theorem factorsThrough_composePairProj :
    Function.FactorsThrough (composePairProj ι m) (pairCubesProj ι m) := by
  rintro ⟨b₁, b₂, a⟩ ⟨b₁', b₂', a'⟩ h
  rcases SwapSquare.mk_eq_mk_iff.1 h with h | h
  · obtain ⟨h₁, h₂, rfl⟩ : cubesProj ι _ b₁ = cubesProj ι _ b₁' ∧
        cubesProj ι _ b₂ = cubesProj ι _ b₂' ∧ a = a' :=
      ⟨congrArg (·.1) h, congrArg (·.2.1) h, congrArg (·.2.2) h⟩
    exact cubesProj_composePair_congr h₁ h₂ a
  · obtain ⟨h₁, h₂, rfl⟩ : cubesProj ι _ b₁ = cubesProj ι _ b₂' ∧
        cubesProj ι _ b₂ = cubesProj ι _ b₁' ∧ a = (-1 : ℤˣ) • a' :=
      ⟨congrArg (·.1) h, congrArg (·.2.1) h, congrArg (·.2.2) h⟩
    exact (cubesProj_composePair_congr h₁ h₂ _).trans (cubesProj_composePair_swap b₁' b₂' a')

variable (ι m) in
/-- **The map `μ_{d,2^{m+1}} : (C_d(2^m)/𝔖 × C_d(2^m)/𝔖) ×_{ℤ/2} C_d(2) → C_d(2^{m+1})/𝔖`** induced
by the structural map of the little cubes operad, for `ι = {1, …, d}`. -/
def structureMap : C(SwapSquare (UnorderedCubes ι (2 ^ m)) (CubeConfiguration ι 2),
    UnorderedCubes ι (2 ^ (m + 1))) :=
  (isOpenQuotientMap_pairCubesProj ι m).isQuotientMap.lift _ factorsThrough_composePairProj

theorem structureMap_mk (b₁ b₂ : CubeConfiguration ι (2 ^ m)) (a : CubeConfiguration ι 2) :
    structureMap ι m (SwapSquare.mk (cubesProj ι _ b₁, cubesProj ι _ b₂, a)) =
      cubesProj ι _ (composePair b₁ b₂ a) :=
  DFunLike.congr_fun ((isOpenQuotientMap_pairCubesProj ι m).isQuotientMap.lift_comp _
    factorsThrough_composePairProj) (b₁, b₂, a)

/-- The induced map in terms of the structural map of the operad and the action of the bijections of
the letters. -/
theorem structureMap_mk_eq_comp (b₁ b₂ : CubeConfiguration ι (2 ^ m))
    (a : CubeConfiguration ι 2) :
    structureMap ι m (SwapSquare.mk (cubesProj ι _ b₁, cubesProj ι _ b₂, a)) =
      cubesProj ι _ ((littleCubes.{0} ι).relabel (finCongr (two_blocks m).symm)
        ((littleCubes.{0} ι).comp (fun _ : Fin 2 ↦ 2 ^ m) ![b₁, b₂] a)) :=
  structureMap_mk b₁ b₂ a

end TopComb.ConfigurationProducts
