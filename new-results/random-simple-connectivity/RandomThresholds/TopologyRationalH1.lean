import RandomThresholds.TopologyRedundantSheet
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! The rational first chain homology vanishes for an actual graph-connected
triangular complex when its genuine based word group has exponent two.
This allows projective-plane closed cores to be ruled out as rational
minimal cycles without a separate cellular-to-singular H2 bridge. -/
set_option linter.unusedSectionVars false
namespace RandomThresholds
namespace TriComplex
variable {V E F : Type*} (X : TriComplex V E F)
variable [Fintype V] [Fintype E] [Fintype F]
variable [DecidableEq V] [DecidableEq E]
open Multiplicative

def wordChain (w : List (Dart E)) : E → ℚ :=
  (w.map (X.dartChain (K:=ℚ))).sum

theorem wordChain_face (f : F) : X.wordChain (X.faceWord f) = X.faceChain (K:=ℚ) f := by
  simp [wordChain,faceWord,faceChain,Fin.sum_univ_three,add_assoc]

theorem wordValue_dual (φ : (E → ℚ) →ₗ[ℚ] ℚ) (w : List (Dart E)) :
    (wordValue (fun e => ofAdd (φ (Pi.single e 1))) w).toAdd = φ (X.wordChain w) := by
  induction w with
  | nil => simp [wordValue,wordChain]
  | cons d w ih =>
    rcases d with ⟨e,b⟩
    cases b <;> simp [wordChain,wordValue_cons,dartValue,dartChain] <;> exact ih

/-- Over Q, a cocycle annihilating all faces is a vertex potential if
every actual loop has exponent two. -/
theorem cocycle_potential (hc : X.GraphConnected) (a : V)
    (hpi : ∀ u : X.WordClass a a, u * u = 1)
    (φ : (E → ℚ) →ₗ[ℚ] ℚ)
    (hφ : ∀ f : F, φ (X.faceChain (K:=ℚ) f) = 0) :
    ∃ p : V → ℚ, ∀ e : E, φ (Pi.single e 1) = p (X.endpoint e true) - p (X.endpoint e false) := by
  classical
  let ψ : E → Multiplicative ℚ := fun e => ofAdd (φ (Pi.single e 1))
  have hf (f : F) : wordValue ψ (X.faceWord f) = 1 := by
    apply ofAdd.injective
    -- the word value's additive coordinate is the actual facial chain
    have H := X.wordValue_dual φ (X.faceWord f)
    rw [X.wordChain_face,hφ] at H
    exact H
  let M := X.evalLoop ψ hf a
  have hM (u : X.WordClass a a) : (M u).toAdd = 0 := by
    have h := congrArg M (hpi u)
    rw [map_mul,map_one] at h
    have H := congrArg Multiplicative.toAdd h
    change (M u).toAdd + (M u).toAdd = 0 at H
    linarith
  let path (v : V) := Classical.choose (hc a v)
  have hw (v : V) : X.Walk a v (path v) := Classical.choose_spec (hc a v)
  let p (v : V) := (wordValue ψ (path v)).toAdd
  refine ⟨p,?_⟩
  intro e
  let u := (hw (X.endpoint e false)).append
    ((Walk.single (X:=X) (e,false)).append (Walk.reverse X (hw (X.endpoint e true))))
  have H := hM (WordClass.mk u)
  change (wordValue ψ (path (X.endpoint e false) ++ ([(e,false)] ++ reverseWord (path (X.endpoint e true))))).toAdd = 0 at H
  simp [wordValue_append,wordValue_cons,dartValue,ψ] at H
  change φ (Pi.single e 1) = p (X.endpoint e true) - p (X.endpoint e false)
  change p (X.endpoint e false) + (φ (Pi.single e 1) + -p (X.endpoint e true)) = 0 at H
  linarith

/-- A cocycle vanishes on every cellular one-cycle. -/
theorem cocycle_vanishes_ker (hc : X.GraphConnected) (a : V)
    (hpi : ∀ u : X.WordClass a a, u * u = 1)
    (φ : (E → ℚ) →ₗ[ℚ] ℚ)
    (hφ : ∀ f : F, φ (X.faceChain (K:=ℚ) f) = 0)
    (x : (E → ℚ)) (hx : X.boundary1 x = 0) : φ x = 0 := by
  classical
  obtain ⟨p,hp⟩ := X.cocycle_potential hc a hpi φ hφ
  let L : (V → ℚ) →ₗ[ℚ] ℚ := {
    toFun := fun y => ∑ v, p v * y v
    map_add' := by intro y z; simp [mul_add,Finset.sum_add_distrib]
    map_smul' := by intro a y; simp [Finset.mul_sum,smul_eq_mul,mul_left_comm] }
  have he (e : E) : L (X.edgeBoundary (K:=ℚ) e) = φ (Pi.single e 1) := by
    rw [hp]
    change ∑ v, p v * X.edgeBoundary e v = _
    simp [edgeBoundary,Pi.single_apply,mul_sub,Finset.sum_sub_distrib,Finset.sum_ite_eq']
  have heq : L.comp (X.boundary1 (K:=ℚ)) = φ := by
    apply LinearMap.ext
    intro y
    have hy : (∑ e : E, y e • Pi.single e 1) = y := by
      funext d
      simp [Pi.single_apply]
    rw [← hy,map_sum,map_sum]
    apply Finset.sum_congr rfl
    intro e _
    rw [map_smul,map_smul]
    rw [LinearMap.comp_apply,X.boundary1_single,he]
  have H := LinearMap.congr_fun heq x
  rw [LinearMap.comp_apply,hx,map_zero] at H
  exact H.symm

/-- Exact equality of rational one-cycle and two-boundary subspaces. -/
theorem rational_H1_zero_of_exponent_two (hc : X.GraphConnected) (a : V)
    (hpi : ∀ u : X.WordClass a a, u * u = 1) :
    (X.boundary1 (K:=ℚ)).ker = (X.boundary2 (K:=ℚ)).range := by
  classical
  apply le_antisymm
  · intro x hx
    by_contra h
    obtain ⟨φ,hφx,hφ⟩ := Submodule.exists_dual_map_eq_bot_of_notMem h inferInstance
    apply hφx
    apply X.cocycle_vanishes_ker hc a hpi φ _ x (LinearMap.mem_ker.mp hx)
    intro f
    have hf : X.faceChain (K:=ℚ) f ∈ (X.boundary2 (K:=ℚ)).range := by
      let : DecidableEq F := Classical.decEq F
      refine ⟨(Pi.single f (1:ℚ) : F → ℚ),?_⟩
      change ∑ g, (Pi.single f (1:ℚ) : F → ℚ) g • X.faceChain g = _
      simp [Pi.single_apply]
    have H := Submodule.mem_map_of_mem hf (f:=φ)
    rw [hφ,Submodule.mem_bot] at H
    exact H
  · intro x hx
    obtain ⟨y,rfl⟩ := hx
    exact LinearMap.mem_ker.mpr (X.boundary1_boundary2 y)

/-- The cellular degree-one rank is at most v-1 (any coefficient field
of characteristic zero), by the actual sum-of-coordinates augmentation. -/
theorem rational_boundary1_rank_upper [Nonempty V] :
    Module.finrank ℚ (X.boundary1 (K:=ℚ)).range + 1 ≤ Fintype.card V := by
  classical
  let S : (V → ℚ) →ₗ[ℚ] ℚ := {
    toFun := fun x => ∑ v, x v
    map_add' := by intro a b; exact Finset.sum_add_distrib
    map_smul' := by intro a x; simp [smul_eq_mul,Finset.mul_sum] }
  have hs : Function.Surjective S := by
    intro x
    exact ⟨Pi.single (Classical.choice ‹Nonempty V›) x,by simp [S,Pi.single_apply]⟩
  have hr : (X.boundary1 (K:=ℚ)).range ≤ S.ker := by
    rintro x ⟨y,rfl⟩
    apply LinearMap.mem_ker.mpr
    change S (∑ e, y e • X.edgeBoundary e) = 0
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro e _
    rw [map_smul]
    have H : S (X.edgeBoundary (K:=ℚ) e) = 0 := by
      change ∑ v, X.edgeBoundary (K:=ℚ) e v = 0
      simp [edgeBoundary,Pi.single_apply,Finset.sum_sub_distrib]
    rw [H,smul_zero]
  have H := LinearMap.finrank_range_add_finrank_ker S
  rw [LinearMap.range_eq_top.mpr hs,finrank_top,Module.finrank_self,Module.finrank_fintype_fun_eq_card] at H
  have hm := Submodule.finrank_mono hr
  omega

/-- Actual exponent-two fundamental group and a rational two-cycle force
Euler characteristic at least two. -/
theorem rational_cycle_exponent_two_chi_ge_two (hc : X.GraphConnected) (a : V)
    (hpi : ∀ u : X.WordClass a a, u * u = 1)
    (hz : (X.boundary2 (K:=ℚ)).ker ≠ ⊥) : 2 ≤ X.chi := by
  classical
  have : Nonempty V := ⟨a⟩
  have hH := X.rational_H1_zero_of_exponent_two hc a hpi
  have h₁ := LinearMap.finrank_range_add_finrank_ker (X.boundary1 (K:=ℚ))
  have h₂ := LinearMap.finrank_range_add_finrank_ker (X.boundary2 (K:=ℚ))
  rw [hH,Module.finrank_fintype_fun_eq_card] at h₁
  rw [Module.finrank_fintype_fun_eq_card] at h₂
  have hR := X.rational_boundary1_rank_upper
  have hK : 0 < Module.finrank ℚ (X.boundary2 (K:=ℚ)).ker := by
    by_contra! h
    exact hz (Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero h))
  simp only [chi]
  omega

end TriComplex
end RandomThresholds
