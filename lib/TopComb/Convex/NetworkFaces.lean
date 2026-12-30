module

public import TopComb.Convex.NetworkFacesClosed
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Simple perturbations of network constraints

For a generic direction, a small displacement of the right hand sides
keeps a specified independent strict face and gives a simple system.
The validity of a subface of an old strict face can be checked using only
the inequalities tight on the old face.
-/

@[expose] public section
noncomputable section

open Finset Filter Topology
open scoped Classical

namespace TopComb.Network

variable {V E : Type*} {G : Network V E} {F D : Finset E} {h b : E → ℝ}

section Perturb

variable [Fintype E]

omit [Fintype E] in
private theorem change (p q : V → ℝ) (t : ℝ) (e : E) :
    (h + t • b) e + G.grad (p + t • q) e =
      (h e + G.grad p e) + t * (b e + G.grad q e) := by
  simp only [grad,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

private theorem stays_positive {p : V → ℝ} (hp : ∀ e ∉ D, 0 < h e + G.grad p e)
    (b : E → ℝ) (q : V → ℝ) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ e ∉ D, 0 < (h + t • b) e + G.grad (p + t • q) e := by
  rw [eventually_all]
  intro e
  by_cases he : e ∈ D
  · exact Eventually.of_forall fun _ h' => (h' he).elim
  · have hc : Continuous fun t : ℝ => (h e + G.grad p e) + t * (b e + G.grad q e) := by
      fun_prop
    have ht := hc.continuousAt (x := 0) |>.continuousWithinAt (s := Set.Ioi 0)
    have h₀ : 0 < (h e + G.grad p e) + 0 * (b e + G.grad q e) := by simpa using hp e he
    filter_upwards [ht.eventually (lt_mem_nhds h₀)] with t h'
    intro _
    rwa [change]

/-- Simplicity allows all unspecified tight inequalities to be made strict. -/
theorem simple_strict (hs : G.Simple h) (hv : G.Valid h F) : G.Strict h F := by
  obtain ⟨p,hp,hf⟩ := hv
  let A := univ.filter fun e => h e + G.grad p e = 0
  have ha (e) : e ∈ A ↔ h e + G.grad p e = 0 := mem_filter_univ _
  have hA : G.Valid h A := ⟨p,hp,fun e he => (ha e).mp he⟩
  have ho (e) (he : e ∉ A) : 0 < h e + G.grad p e :=
    lt_of_le_of_ne (hp e) (Ne.symm (mt (ha e).mpr he))
  obtain ⟨q,hq⟩ := hs A hA (fun e => if e ∈ F then 0 else -1)
  obtain ⟨t,ht,hpos⟩ := ((stays_positive ho 0 q).and self_mem_nhdsWithin).exists
  refine ⟨p + t • q,fun e he => ?_,fun e he => ?_⟩
  · by_cases he' : e ∈ A
    · have hu := hq e he'
      rw [ite_eq_right he] at hu
      have h₁ : G.grad q e = 1 := by linarith
      have h₂ : 0 < t := hpos
      have hh : 0 < (h + t • (0 : E → ℝ)) e + G.grad (p + t • q) e := by
        rw [change,h₁,(ha e).mp he']
        simpa using h₂
      simpa using hh
    · simpa using ht e he'
  · have hu := hq e ((ha e).mpr (hf e he))
    rw [ite_eq_left he,zero_add] at hu
    have heq := change (G := G) (h := h) (b := 0) p q t e
    simpa [hu,hf e he] using heq


private def solvable (G : Network V E) (F : Finset E) : Submodule ℝ (E → ℝ) where
  carrier := {x | ∃ p, ∀ e ∈ F, x e + G.grad p e = 0}
  add_mem' := by
    rintro x y ⟨p,hp⟩ ⟨q,hq⟩
    refine ⟨p+q,fun e he => ?_⟩
    simp only [Pi.add_apply,grad]
    have h₁ := hp e he
    have h₂ := hq e he
    unfold grad at *
    linarith
  zero_mem' := ⟨0,by simp [grad]⟩
  smul_mem' := by
    rintro c x ⟨p,hp⟩
    refine ⟨c • p,fun e he => ?_⟩
    have h := hp e he
    simp only [Pi.smul_apply,smul_eq_mul,grad,← mul_sub,← mul_add]
    rw [← grad,h,mul_zero]

private theorem generic (G : Network V E) :
    ∃ b : E → ℝ, ∀ F, b ∈ solvable G F → ∀ x : E → ℝ, x ∈ solvable G F := by
  let A := {F : Finset E // solvable G F ≠ ⊤}
  let U : A → Set (E → ℝ) := fun F => (solvable G F.1 : Set (E → ℝ))ᶜ
  have hop (F : A) : IsOpen (U F) :=
    (solvable G F.1).isClosed_of_finiteDimensional.isOpen_compl
  have hd (F : A) : Dense (U F) := by
    have he : interior (solvable G F.1 : Set (E → ℝ)) = ∅ :=
      Set.not_nonempty_iff_eq_empty.mp fun h => F.2 ((solvable G F.1).eq_top_of_nonempty_interior' h)
    unfold U
    rw [dense_iff_closure_eq,closure_compl,he,Set.compl_empty]
  obtain ⟨b,hb⟩ := (dense_iInter_of_isOpen hop hd).nonempty
  refine ⟨b,fun F h x => ?_⟩
  by_cases he : solvable G F = ⊤
  · rw [he]
    exact Submodule.mem_top
  · exact ((Set.mem_iInter.mp hb ⟨F,he⟩) h).elim


private def Local (G : Network V E) (h : E → ℝ) (D F : Finset E) :=
  ∃ p, (∀ e ∈ D, 0 ≤ h e + G.grad p e) ∧ ∀ e ∈ F, h e + G.grad p e = 0

omit [Fintype E] in
private theorem reduce_local {t : ℝ} (ht : 0 < t)
    (hd : G.Strict h D) (hf : F ⊆ D) (hs : Local G (h + t • b) D F) :
    Local G b D F := by
  obtain ⟨p,_,hp⟩ := hd
  obtain ⟨q,hq,hf'⟩ := hs
  let w := t⁻¹ • (q-p)
  have heq (e) (he : e ∈ D) : (h + t • b) e + G.grad q e = t * (b e + G.grad w e) := by
    have hq' : p + t • w = q := by
      rw [show w = t⁻¹ • (q - p) from rfl,smul_inv_smul₀ ht.ne',add_sub_cancel]
    conv => lhs; rw [← hq']
    rw [change,hp e he,zero_add]
  refine ⟨w,fun e he => ?_,fun e he => ?_⟩
  · have h' := hq e he
    rw [heq e he] at h'
    exact nonneg_of_mul_nonneg_right h' ht
  · have h' := hf' e he
    rw [heq e (hf he)] at h'
    exact (mul_eq_zero.mp h').resolve_left ht.ne'

private theorem lift_local (hd : G.Strict h D) (hf : F ⊆ D) (hs : Local G b D F) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, G.Valid (h + t • b) F := by
  obtain ⟨p,ho,hp⟩ := hd
  obtain ⟨q,hq,hf'⟩ := hs
  filter_upwards [stays_positive ho b q,self_mem_nhdsWithin] with t hup ht
  refine ⟨p + t • q,fun e => ?_,fun e he => ?_⟩
  · by_cases he : e ∈ D
    · rw [change,hp e he,zero_add]
      exact mul_nonneg (le_of_lt ht) (hq e he)
    · exact (hup e he).le
  · rw [change,hp e (hf he),hf' e he,mul_zero,add_zero]

private theorem reaches_local (G : Network V E) (h b : E → ℝ) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ D F, G.Strict h D → F ⊆ D →
      Local G (h + t • b) D F → G.Valid (h + t • b) F := by
  rw [eventually_all]
  intro D
  rw [eventually_all]
  intro F
  by_cases he : G.Strict h D ∧ F ⊆ D ∧ Local G b D F
  · filter_upwards [lift_local he.1 he.2.1 he.2.2] with _ hv _ _ _
    exact hv
  · filter_upwards [self_mem_nhdsWithin] with _ ht hd hf h'
    exact (he ⟨hd,hf,reduce_local ht hd hf h'⟩).elim

variable [Fintype V]

private theorem refines_near (G : Network V E) (h b : E → ℝ) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, G.Refines (h + t • b) h := by
  have hc : Continuous fun t : ℝ => h + t • b := by fun_prop
  have ht : Tendsto (fun t : ℝ => h + t • b) (𝓝[>] 0) (𝓝 h) := by
    simpa using (hc.continuousAt (x := 0)).continuousWithinAt (s := Set.Ioi 0) |>.tendsto
  unfold Refines
  rw [eventually_all]
  intro F
  by_cases he : G.Valid h F
  · exact Eventually.of_forall fun _ _ => he
  · filter_upwards [ht.eventually ((G.isClosed_valid F).isOpen_compl.eventually_mem he)] with t h' hv
    exact (h' hv).elim

/-- A small generic displacement refines the tight sets, preserves the
specified independent face, and lifts feasible local constraints. -/
theorem simple_refinement {B : Finset E} (hs : G.Strict h B)
    (hf : ∀ x : E → ℝ, ∃ p, ∀ e ∈ B, x e + G.grad p e = 0) :
    ∃ h', G.Simple h' ∧ G.Valid h' B ∧ G.Refines h' h ∧
      ∀ D F, G.Strict h D → F ⊆ D →
        (∃ p, (∀ e ∈ D, 0 ≤ h' e + G.grad p e) ∧ ∀ e ∈ F, h' e + G.grad p e = 0) →
        G.Valid h' F := by
  obtain ⟨b,hb⟩ := generic G
  obtain ⟨q,hq⟩ := hf b
  have hl := lift_local hs (Subset.refl B) (b := b) ⟨q,fun e he => (hq e he).ge,hq⟩
  obtain ⟨t,hv,ht,hr,hd⟩ := (hl.and (Eventually.and self_mem_nhdsWithin
    ((refines_near G h b).and (reaches_local G h b)))).exists
  refine ⟨h + t • b,?_,hv,hr,hd⟩
  intro F hv'
  apply hb
  have ht' : 0 < t := ht
  obtain ⟨p,_,hp⟩ := hr _ hv'
  obtain ⟨u,_,hu⟩ := hv'
  have hh : h ∈ solvable G F := ⟨p,hp⟩
  have hu' : h + t • b ∈ solvable G F := ⟨u,hu⟩
  have := (solvable G F).smul_mem t⁻¹ ((solvable G F).sub_mem hu' hh)
  rwa [add_sub_cancel_left,inv_smul_smul₀ ht'.ne'] at this

end Perturb
end TopComb.Network
