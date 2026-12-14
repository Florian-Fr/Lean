module

public import UnitSphereFib.Construction

@[expose] public section

/-!
# Stacking fibrations

§1 of arXiv:2210.13981: a unit `n`-sphere fibration of an open `E ⊆ ℝ^d` gives one of
`E × ℝ ⊆ ℝ^{d+1}`, by stacking copies of the fibration of `E` (`fibration_prod`).

Here `ℝ^{d+1} = ℝ^d × ℝ^1`, the first `d` coordinates of `ℝ^{d+1}` being those of `ℝ^d` and the
last one that of `ℝ^1` (`stackPt a b`, with `stackLo` and `stackHi` the two parts), and
`E × ℝ` is `prodSet E = {x ∈ ℝ^{d+1} | stackLo x ∈ E}`. The sphere through `x = (a, b)` is the
sphere through `a` of the fibration of `E`, translated to height `b`.
-/

noncomputable section

open Set
open scoped RealInnerProductSpace

namespace UnitSphereFib

variable {d n : ℕ}

/-- The point `(a, b) ∈ ℝ^d × ℝ^1` as a point of `ℝ^{d+1}`. -/
def stackPt (a : Euc d) (b : Euc 1) : Euc (d + 1) := pair rfl a b

/-- The first `d` coordinates of `x ∈ ℝ^{d+1}`. -/
def stackLo (x : Euc (d + 1)) : Euc d := fstPart rfl x

/-- The last coordinate of `x ∈ ℝ^{d+1}`, as a point of `ℝ^1`. -/
def stackHi (x : Euc (d + 1)) : Euc 1 := sndPart rfl x

/-- `E × ℝ ⊆ ℝ^{d+1}`: the points whose first `d` coordinates lie in `E`. -/
def prodSet (E : Set (Euc d)) : Set (Euc (d + 1)) := {x | stackLo x ∈ E}

theorem stackPt_mem_prodSet {E : Set (Euc d)} {a : Euc d} {b : Euc 1} :
    stackPt a b ∈ prodSet E ↔ a ∈ E := by
  simp [prodSet, stackPt, stackLo]

theorem stackPt_lo_hi (x : Euc (d + 1)) : stackPt (stackLo x) (stackHi x) = x :=
  pair_fstPart_sndPart rfl x

/-- The linear isometric embedding `a ↦ (a, 0)` of `ℝ^d` into `ℝ^{d+1}`. -/
def stackInl : Euc d →ₗ[ℝ] Euc (d + 1) where
  toFun a := stackPt a 0
  map_add' a a' := by rw [stackPt, stackPt, stackPt, ← pair_add, add_zero]
  map_smul' t a := by rw [stackPt, stackPt, RingHom.id_apply, ← pair_smul, smul_zero]

theorem stackInl_apply (a : Euc d) : stackInl a = stackPt a 0 := rfl

theorem inner_stackPt (a a' : Euc d) (b b' : Euc 1) :
    ⟪stackPt a b, stackPt a' b'⟫ = ⟪a, a'⟫ + ⟪b, b'⟫ :=
  inner_pair_pair _ _ _ _ _

theorem sub_stackInl (x : Euc (d + 1)) (c : Euc d) :
    x - stackInl c = stackPt (stackLo x - c) (stackHi x) := by
  have h := pair_sub (rfl : d + 1 = d + 1) (stackLo x) c (stackHi x) 0
  rw [sub_zero] at h
  rw [stackPt, h, stackInl_apply, stackPt, stackLo, stackHi, pair_fstPart_sndPart]

theorem stackInl_injective : Function.Injective (stackInl (d := d)) :=
  fun _ _ h => (pair_injective rfl h).1

/-- The sphere of `ℝ^{d+1}` obtained from the sphere `S` of `ℝ^d` at height `b`: center
`(c, b)`, subspace `W × {0}`. -/
def UnitSphere.stack (S : UnitSphere d n) (b : Euc 1) : UnitSphere (d + 1) n where
  center := stackPt S.center b
  plane := S.plane.map stackInl
  finrank_plane := by
    rw [← (Submodule.equivMapOfInjective _ stackInl_injective S.plane).finrank_eq]
    exact S.finrank_plane

theorem UnitSphere.mem_stack_carrier {S : UnitSphere d n} {b b' : Euc 1} {a : Euc d} :
    stackPt a b' ∈ (S.stack b).carrier ↔ b' = b ∧ a ∈ S.carrier := by
  simp only [UnitSphere.mem_carrier, UnitSphere.stack, stackPt, ← pair_sub,
    Submodule.mem_map]
  constructor
  · rintro ⟨⟨w, hw, he⟩, hn⟩
    obtain ⟨h1, h2⟩ := pair_injective rfl he
    have hb : b' = b := (sub_eq_zero.1 h2.symm)
    subst hb
    refine ⟨rfl, h1 ▸ hw, ?_⟩
    rw [sub_self] at hn
    have := norm_pair_sq rfl (a - S.center) (0 : Euc 1)
    rw [hn, norm_zero] at this
    nlinarith [norm_nonneg (a - S.center)]
  · rintro ⟨rfl, hw, hn⟩
    rw [sub_self]
    refine ⟨⟨_, hw, rfl⟩, ?_⟩
    have := norm_pair_sq rfl (a - S.center) (0 : Euc 1)
    rw [norm_zero, hn] at this
    nlinarith [norm_nonneg (pair rfl (a - S.center) (0 : Euc 1))]

theorem UnitSphere.starProjection_stack (S : UnitSphere d n) (b : Euc 1) (x : Euc (d + 1)) :
    (S.stack b).plane.starProjection x = stackInl (S.plane.starProjection (stackLo x)) := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (Submodule.mem_map_of_mem (S.plane.starProjection_apply_mem _)) fun w hw => ?_
  obtain ⟨c, hc, rfl⟩ := Submodule.mem_map.1 hw
  rw [sub_stackInl, stackInl_apply, inner_stackPt, inner_zero_right, add_zero]
  exact Submodule.starProjection_inner_eq_zero _ _ hc

theorem continuous_stackLo : Continuous (stackLo (d := d)) := continuous_fstPart rfl

theorem continuous_stackHi : Continuous (stackHi (d := d)) := continuous_sndPart rfl

/-- The stacking claim of §1 of arXiv:2210.13981: a unit `n`-sphere fibration of `E ⊆ ℝ^d` gives a
unit `n`-sphere fibration of `E × ℝ ⊆ ℝ^{d+1}`, whose spheres are those of the fibration of `E`,
translated in the last coordinate. -/
theorem fibration_prod {E : Set (Euc d)} {F : Euc d → UnitSphere d n} (hF : IsFibration E n F) :
    ∃ F' : Euc (d + 1) → UnitSphere (d + 1) n, IsFibration (prodSet E) n F' ∧
      ∀ x, F' x = (F (stackLo x)).stack (stackHi x) := by
  have hmem : ∀ x y : Euc (d + 1),
      y ∈ ((F (stackLo x)).stack (stackHi x)).carrier ↔
        stackHi y = stackHi x ∧ stackLo y ∈ (F (stackLo x)).carrier := fun x y => by
    conv_lhs => rw [← stackPt_lo_hi y]
    exact UnitSphere.mem_stack_carrier
  have hmaps : MapsTo stackLo (prodSet E) E := fun x hx => hx
  refine ⟨fun x => (F (stackLo x)).stack (stackHi x), ⟨?_, ?_, ?_, ?_, ?_⟩, fun _ => rfl⟩
  · intro x hx
    exact (hmem x x).2 ⟨rfl, hF.mem _ hx⟩
  · intro x hx y hy
    exact hF.subset _ hx ((hmem x y).1 hy).2
  · intro x hx y hy
    obtain ⟨h1, h2⟩ := (hmem x y).1 hy
    rw [h1, hF.eq_of_mem _ hx _ h2]
  · have h := (continuous_pair (rfl : d + 1 = d + 1)).comp_continuousOn
      ((hF.continuousOn_center.comp continuous_stackLo.continuousOn hmaps).prodMk
        continuous_stackHi.continuousOn)
    exact h
  · rw [continuousOn_clm_apply]
    intro w
    have h := stackInl.continuous_of_finiteDimensional.comp_continuousOn
      ((continuousOn_clm_apply.1 (hF.continuousOn_proj.comp continuous_stackLo.continuousOn
        hmaps)) (stackLo w))
    refine h.congr fun x _ => ?_
    exact UnitSphere.starProjection_stack _ _ _

end UnitSphereFib
