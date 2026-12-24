module

public import KushkuleyBalanov.Chapter3.NormalDirection

/-!
# Chapter 3. Quotient action on the fixed sphere of a normal subgroup

For a chain of three stabilizers with middle subgroup H, the orthogonal
representation on the H-fixed space descends to a semifree sphere action
of the quotient. Its fixed space identifies isometrically with the original
fixed space. Outside the H-fixed sphere the original action is free.
-/

@[expose] public section

noncomputable section

open Metric Module MulAction

namespace KushkuleyBalanov

variable {G E : Type*} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (ρ : G →* E ≃ₗᵢ[ℝ] E) (H : Subgroup G) [hn : H.Normal]

local notation "P" => sphereFixedSpace (ρ.comp H.subtype)
local notation "S" => sphere (0 : E) 1
local notation "B" => sphere (0 : P) 1

/-- The H-fixed space is invariant under the ambient action. -/
theorem mem_subgroupFixed_translate (g : G) (x : E) (hx : x ∈ P) :
    ρ g x ∈ P := by
  intro h
  have hh : ρ (g⁻¹ * h.val * g) x = x := hx ⟨_, hn.conj_mem' _ h.property g⟩
  change (ρ h.val * ρ g) x = ρ g x
  rw [← map_mul, show h.val * g = g * (g⁻¹ * h.val * g) by
    rw [← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul], map_mul]
  exact congrArg (ρ g) hh

theorem map_subgroupFixed (g : G) : (P).map (ρ g).toLinearEquiv.toLinearMap = P := by
  exact le_antisymm
    (by rintro _ ⟨x, hx, rfl⟩; exact mem_subgroupFixed_translate ρ H g x hx)
    (fun x hx => ⟨ρ g⁻¹ x, mem_subgroupFixed_translate ρ H g⁻¹ x hx, by
      change ρ g (ρ g⁻¹ x) = x
      rw [map_inv]; exact (ρ g).apply_symm_apply x⟩)

/-- Orthogonal action of G/H on the H-fixed subspace. -/
def fixedQuotient : G ⧸ H →* ↥P ≃ₗᵢ[ℝ] ↥P :=
  QuotientGroup.lift H (subspaceOrthogonalAction ρ P (map_subgroupFixed ρ H)) fun g hg =>
    MonoidHom.mem_ker.mpr (LinearIsometryEquiv.ext fun x => Subtype.ext (x.property ⟨g, hg⟩))

theorem fixedQuotient_apply (g : G) (x : P) :
    (fixedQuotient ρ H (QuotientGroup.mk g) x).val = ρ g x.val := rfl

/-- Fixed vectors for the quotient are precisely the ambient fixed vectors. -/
theorem mem_fixedQuotient_iff (x : P) :
    x ∈ sphereFixedSpace (fixedQuotient ρ H) ↔ x.val ∈ sphereFixedSpace ρ := by
  constructor
  · exact fun hx g => congrArg Subtype.val (hx (QuotientGroup.mk g))
  · intro hx q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    exact Subtype.ext (hx g)

/-- The isometric identification of the two fixed spaces. -/
def fixedQuotientEquiv :
    sphereFixedSpace (fixedQuotient ρ H) ≃ₗᵢ[ℝ] sphereFixedSpace ρ where
  toFun x := ⟨x.val.val, (mem_fixedQuotient_iff ρ H x.val).mp x.property⟩
  invFun x :=
    ⟨⟨x.val, fun h => x.property h.val⟩, (mem_fixedQuotient_iff ρ H _).mpr x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

theorem fixedQuotient_finrank :
    finrank ℝ (sphereFixedSpace (fixedQuotient ρ H)) = finrank ℝ (sphereFixedSpace ρ) :=
  (fixedQuotientEquiv ρ H).toLinearEquiv.finrank_eq

variable (hs : letI := orthogonalSphereMulAction ρ
               ∀ x : sphere (0 : E) 1,
                 stabilizer G x = ⊤ ∨ stabilizer G x = H ∨ stabilizer G x = ⊥)

include hs in
/-- The middle stratum of a chain in Lemma 3.8 has a semifree quotient action. -/
theorem fixedQuotient_semifree :
    letI := orthogonalSphereMulAction (fixedQuotient ρ H)
    IsSemifreeAction (G ⧸ H) B := by
  let _ := orthogonalSphereMulAction ρ
  let _ := orthogonalSphereMulAction (fixedQuotient ρ H)
  intro x
  let y : S := ⟨x.val.val, x.property⟩
  rcases hs y with ht | ht
  · left
    refine top_unique fun q _ => mem_stabilizer_iff.mpr ?_
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    have hy : g ∈ stabilizer G y := by rw [ht]; exact Subgroup.mem_top g
    have he : ρ g y.val = y.val := congrArg (Subtype.val : S → E) (mem_stabilizer_iff.mp hy)
    exact Subtype.ext (Subtype.ext he)
  · right
    have hle : stabilizer G y ≤ H := by
      rcases ht with ht | ht
      · exact ht.le
      · rw [ht]; exact bot_le
    refine bot_unique fun q hq => Subgroup.mem_bot.mpr ?_
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    apply (QuotientGroup.eq_one_iff g).mpr
    exact hle (mem_stabilizer_iff.mpr
      (Subtype.ext (congrArg (fun z : B => z.val.val) (mem_stabilizer_iff.mp hq))))

omit [H.Normal] in
include hs in
/-- For the final free extension in Lemma 3.8 the H-fixed sphere contains
all nonfree points. -/
theorem free_off_subgroupFixed :
    ∀ x : S, x.val ∉ P → ∀ g : G, ρ g x.val = x.val → g = 1 := by
  let _ := orthogonalSphereMulAction ρ
  intro x hx g hg
  have hle : ¬ H ≤ stabilizer G x := fun h =>
    hx (fun k => congrArg Subtype.val (mem_stabilizer_iff.mp (h k.property)))
  have hb : stabilizer G x = ⊥ :=
    ((hs x).resolve_left (fun ht => hle (ht.symm ▸ le_top))).resolve_left
      (fun he => hle he.ge)
  have hm : g ∈ stabilizer G x := mem_stabilizer_iff.mpr (Subtype.ext hg)
  rwa [hb, Subgroup.mem_bot] at hm

omit [H.Normal] in
include hs in
/-- If the intermediate subgroup occurs, conjugacy of the stabilizers in
one orbit forces that subgroup to be normal. -/
theorem normal_of_three_stabilizers
    (hocc : letI := orthogonalSphereMulAction ρ
            ∃ x : S, stabilizer G x = H) : H.Normal := by
  let _ := orthogonalSphereMulAction ρ
  obtain ⟨x, hx⟩ := hocc
  constructor
  intro a ha g
  have hm : g * a * g⁻¹ ∈ stabilizer G (g • x) := by
    rw [stabilizer_smul_eq_stabilizer_map_conj, hx]
    exact ⟨a, ha, rfl⟩
  rcases hs (g • x) with ht | he | hb
  · have h := stabilizer_smul_eq_stabilizer_map_conj g⁻¹ (g • x)
    rw [inv_smul_smul, hx, ht, Subgroup.map_top_of_surjective _
      (MulAut.conj g⁻¹).surjective] at h
    rw [h]
    exact Subgroup.mem_top _
  · rwa [he] at hm
  · rw [hb] at hm
    exact (show ⊥ ≤ H from bot_le) hm

end KushkuleyBalanov
