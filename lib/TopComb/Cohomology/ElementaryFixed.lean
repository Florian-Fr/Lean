module

public import TopComb.Cohomology.ElementaryCharacters
public import TopComb.Cohomology.BorelFinitistic

/-!
# Localization and fixed points of an elementary abelian group

The orbit family of the character products for `H` gives localization at the
`H`-fixed points. For the full group a single product that vanishes on the
space detects the absence of fixed points. These are the singular cohomology
versions of tom Dieck, *Transformation Groups*, III.(3.13), (3.14) and (4.36).
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti AlgebraicTopology MulAction

namespace TopComb.ElementaryLocalization

variable {G X : Type} [CommGroup G] [MulAction G X] {p : ℕ} [Fact p.Prime]

/-- The invariant subspace of points fixed by a subgroup of an abelian group. -/
def fixed (H : Subgroup G) (X : Type) [MulAction G X] : SubMulAction G X where
  carrier := fixedPoints H X
  smul_mem' g x hx h := by
    change (h : G) • g • x = g • x
    rw [← mul_smul, mul_comm, mul_smul, show (h : G) • x = x from hx h]

theorem mem_fixed (H : Subgroup G) (x : X) : x ∈ fixed H X ↔ H ≤ stabilizer G x :=
  ⟨fun h g hg => h ⟨g, hg⟩, fun h g => h g.property⟩

theorem fixed_top : fixed (⊤ : Subgroup G) X = fixedSetSubMulAction G X := by
  ext x
  exact ⟨fun h g => h ⟨g, trivial⟩, fun h g => h g⟩

variable [Finite G] [TopologicalSpace X] [T2Space X] [ContinuousConstSMul G X]

omit [Finite G] in
theorem isClosed_fixed (H : Subgroup G) : IsClosed (fixed H X : Set X) :=
  isClosed_fixedSetSubMulAction H X

variable [ParacompactSpace X]

/-- Localization at the subgroup `H`. No dimension assumption on the complement
of the fixed subspace is needed. -/
theorem localization (hexp : ∀ g : G, g ^ p = 1) (hX : Cech.Finitistic X)
    (M : ModuleCat.{0} (ZMod p)) (H : Subgroup G) (htaut : IsBorelTaut M (fixed H X)) :
    IsBorelLocalIso M (denominators p H) (Volovikov.subMulActionIncl (fixed H X)) :=
  borelLocalization_of_finitistic hX (multiplicative p H) M (isClosed_fixed H) htaut
    fun x hx => (mem_family hexp H _).mpr (fun h => hx ((mem_fixed H x).mpr h))

/-- Localization at all nontrivial linear forms. -/
theorem localization_top (hexp : ∀ g : G, g ^ p = 1) (hX : Cech.Finitistic X)
    (M : ModuleCat.{0} (ZMod p)) (htaut : IsBorelTaut M (fixedSetSubMulAction G X)) :
    IsBorelLocalIso M (denominators p (⊤ : Subgroup G))
      (Volovikov.subMulActionIncl (fixedSetSubMulAction G X)) := by
  rw [← fixed_top] at htaut ⊢
  exact localization hexp hX M ⊤ htaut

/-- Detection by denominators. A subgroup fixes a point exactly when every
product of characters nontrivial on it survives pullback to the Borel space. -/
theorem fixed_iff (hexp : ∀ g : G, g ^ p = 1) (hX : Cech.Finitistic X) (H : Subgroup G) :
    (fixedPoints H X).Nonempty ↔ ∀ s ∈ denominators p H, ¬ s.VanishesOn X := by
  refine ⟨fun h _ hs => not_vanishesOn hexp h hs, fun h => ?_⟩
  by_contra hn
  have ht := OrbitCover.finiteType hX fun x =>
    (mem_family hexp H (stabilizer G x)).mpr fun hle => hn ⟨x, (mem_fixed H x).mpr hle⟩
  obtain ⟨s, hs, hz⟩ := exists_mem_vanishesOn (multiplicative p H) ht
  exact h s hs hz

/-- Fixed point, section of the Borel projection, and injectivity on cohomology.
The equivalences do not require tautness. -/
theorem fixed_section_injective (hexp : ∀ g : G, g ^ p = 1) (hX : Cech.Finitistic X) :
    List.TFAE [(fixedPoints G X).Nonempty,
      ∃ σ : C(classifyingSpace G, borelSpace G X),
        (borelBaseProj G X).comp σ = ContinuousMap.id _,
      ∀ n, Function.Injective (borelBaseCohomologyPullback G X
        (ModuleCat.of (ZMod p) (ZMod p)) (ZMod p) (ModuleCat.of (ZMod p) (ZMod p)) n)] := by
  tfae_have 1 → 2 := fun ⟨_, hx⟩ => ⟨borelFixedSection hx, borelBaseProj_comp_borelFixedSection hx⟩
  tfae_have 2 → 3 := by
    rintro ⟨σ, hσ⟩ n a b hab
    have left (z : _) := Volovikov.singularCohomologyMap_ofHom_comp_apply
      (F := ZMod p) σ (borelBaseProj G X) n z
    have ha := left a
    have hb := left b
    rw [hσ, TopCat.ofHom_id, TopCat.singularCohomologyMap_id, ModuleCat.id_apply] at ha hb
    exact ha.trans ((congrArg _ hab).trans hb.symm)
  tfae_have 3 → 1 := by
    intro inj
    obtain ⟨x, hx⟩ := (fixed_iff hexp hX ⊤).mpr (fun s hs hz => by
      apply (regular hexp hs).ne_zero
      apply inj s.1
      rw [map_zero]
      exact hz)
    exact ⟨x, fun g => hx ⟨g, trivial⟩⟩
  tfae_finish

end TopComb.ElementaryLocalization
