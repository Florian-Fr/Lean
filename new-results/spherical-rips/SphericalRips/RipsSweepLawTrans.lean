import SphericalRips.RipsSweepLawSeven
import SphericalRips.RipsStackTransHom

/-!
# The rotation sweep on `𝓑 = B⁽⁹⁾₁₀(r₉)` and the class of the stack sphere

Manuscript, Section "The rotation sweep", Proposition `prop:sweep`: a step of an elementary proof
of `prop:sweep` (not the manuscript's, which uses the Borel construction and the Serre spectral
sequence). The sweep is transported from
`B₇ = B₈(r₇)` to the law space `𝓑 = B⁽⁹⁾₁₀(r₉)` of the stack attachment only through the
`K`-equivariant map `B₇ → 𝓑` (padding by two labels, then the level inclusion `compNine` of
Proposition `prop:fourth`; `MarkLadder.bNineRaw`), which is a homotopy equivalence. The chosen
equivalences `𝓑 ≃ Y^{(7)}` are not used for this.

* `SphericalRips.SweepLaw.bNineRaw_actB`: the map `B₇ → 𝓑` commutes with the rotations about the
  pole;
* `SphericalRips.SweepLaw.sweep_nine_ne_zero`: **the sweep `H₂(𝓑) → H₃(𝓑)` is non-zero**;
* `SphericalRips.SweepLaw.sweep_stackSphereClass_ne_zero`: the class `s = [∂P_s] ∈ H₂(𝓑)` of the
  boundary sphere of the stack fibre generates `H₂(𝓑)` (`prop:stacksphere`,
  `StackTrans.stackSphere_generator`), hence `S(s) ≠ 0`;
* `SphericalRips.SweepLaw.lawCStack_rot`: the boundary law map of the stack bundle is
  `SO(3)`-equivariant, `λ[g h, w] = g λ[h, w]`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Topology Set

namespace SphericalRips.SweepLaw

open SphericalRips.ModelHom SphericalRips.Law SphericalRips.Attach SphericalRips.AttHom
open SphericalRips.Marked SphericalRips.MarkLift SphericalRips.MarkLadder SphericalRips.Sweep
open SphericalRips.StackTrans SphericalRips.S2Hom SphericalRips.CircLaw SphericalRips.Conn

/-! ### The action on `𝓑` and the transport from `B₇` -/

/-- **The action of `K` on `𝓑`** by rotation, `(x, k) ↦ k x`. -/
def actBB : C(BB × K, BB) :=
  rotBMap.comp ⟨fun p => (soCast (p.2 : SO3), p.1),
    (continuous_soCast.comp (continuous_subtype_val.comp continuous_snd)).prodMk continuous_fst⟩

theorem actBB_apply (x : BB) (k : K) : actBB (x, k) = rotB (kS k) x := rfl

/-- **The map `B₇ → 𝓑` is `K`-equivariant.** -/
theorem bNineRaw_actB (x : B7) (k : K) : bNineRaw (actB (x, k)) = actBB (bNineRaw x, k) := by
  apply BLaw.eq_of_key_eq
  simp only [bNineRaw, ContinuousMap.comp_apply]
  rw [key_compNine, key_padIter, actB_apply, actBB_apply, key_rotB, key_rotB, key_compNine,
    key_padIter]

/-- **The sweep `H₂(𝓑) → H₃(𝓑)` is non-zero.** -/
theorem sweep_nine_ne_zero : ∃ y : HAbs BB 2, sweep kClass actBB 2 y ≠ 0 := by
  obtain ⟨y, hy⟩ := sweep_seven_ne_zero
  obtain ⟨e, he⟩ := hequiv_bNineRaw
  have hinj := (bijective_hs_of_hequiv e 3).1
  rw [he] at hinj
  refine ⟨(absMap bNineRaw 2).hom y, fun h0 => hy (hinj ?_)⟩
  have h := sweep_naturality kClass actB actBB bNineRaw bNineRaw_actB 2 y
  rw [h0] at h
  exact h.trans (map_zero _).symm

/-! ### The class of the stack sphere -/

/-- The class `s = [∂P_s]`, in `H₂(𝓑)` read as the homology of a space. -/
def sClass : HAbs BB 2 := stackSphereClass

/-- **The sweep of the stack sphere class is non-zero** (`s` generates `H₂(𝓑)`). -/
theorem sweep_stackSphereClass_ne_zero : sweep kClass actBB 2 sClass ≠ 0 := by
  intro h0
  obtain ⟨y, hy⟩ := sweep_nine_ne_zero
  obtain ⟨k, hk⟩ := stackSphere_generator y
  have hk' : y = k • sClass := hk
  apply hy
  rw [hk', map_zsmul, h0, zsmul_zero]

/-! ### Equivariance of the boundary law map of the stack bundle -/

/-- A point `[g, v]` of the boundary sphere bundle `S_s`. -/
def sPt (g : SOg 3) (v : sphereIn μs) : SStar attData_stack.inj :=
  ⟨attMk (attGrp stack) (pRep attData_stack.inj) (pGauge_pRep attData_stack.inj)
    ((g, v.1) : SOg 3 × Disk μs), v.2⟩

theorem key_lawCStack (g : SOg 3) (v : sphereIn μs) :
    (lawCStackIn 10 (unsplitS attData_stack (hN_stack (by norm_num)) (sPt g v))).key =
      (lawKey ((fun i => fx (unsplitTot (hN_stack (N := 10) (by norm_num)) attData_stack
        ((1 : SOg 3), v.1)).2 i),
        fp (unsplitTot (hN_stack (N := 10) (by norm_num)) attData_stack
          ((1 : SOg 3), v.1)).2)).map fun a => (rot 3 g a.1, a.2) := by
  rw [← key_forgetC, lawCStackIn, forgetC_lawCRel]
  exact lawKey_rot g _ _

/-- **The boundary law map of the stack bundle is equivariant**: `λ[g h, v] = g λ[h, v]`. -/
theorem lawCStack_rot (g h : SOg 3) (v : sphereIn μs) :
    lawCStackIn 10 (unsplitS attData_stack (hN_stack (by norm_num)) (sPt (g * h) v)) =
      rotB g (lawCStackIn 10 (unsplitS attData_stack (hN_stack (by norm_num)) (sPt h v))) := by
  apply BLaw.eq_of_key_eq
  rw [key_rotB, key_lawCStack, key_lawCStack, Multiset.map_map]
  refine Multiset.map_congr rfl fun a _ => ?_
  simp only [Function.comp_apply]
  rw [map_mul]
  rfl

end SphericalRips.SweepLaw
