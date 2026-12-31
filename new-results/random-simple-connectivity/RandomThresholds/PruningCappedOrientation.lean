import RandomThresholds.PruningSimplicialPatch
import RandomThresholds.TopologyEulerBound

/-! Actual rational orientation chains for genuine capped leaf
spheres. Euler and boundary ranks produce a nonzero 2-cycle;
dual connectivity and degree ≤2 force every coefficient nonzero.
Pushing its actual oriented cell chain into the ambient label system
gives the exact cap-as-disk boundary identity. -/
namespace RandomThresholds
open Finset TriComplex
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

namespace TriComplex
variable {V E F : Type} (X : TriComplex V E F)
variable [Fintype V] [Fintype E] [Fintype F]
variable [DecidableEq V] [DecidableEq E] [DecidableEq F]

theorem chiTwo_rational_cycle [Nonempty V] (hc : X.GraphConnected) (hchi : X.chi=2) :
    ∃ z : F → ℚ, z≠0 ∧ X.boundary2 z=0 := by
  classical
  let d₁ := X.boundary1 (K:=ℚ)
  let d₂ := X.boundary2 (K:=ℚ)
  have hr : d₂.range ≤ d₁.ker := by
    rintro y ⟨x,rfl⟩
    exact LinearMap.mem_ker.mpr (X.boundary1_boundary2 x)
  have hm := Submodule.finrank_mono hr
  have h₁ := LinearMap.finrank_range_add_finrank_ker d₁
  have h₂ := LinearMap.finrank_range_add_finrank_ker d₂
  simp at h₁ h₂
  have hv := X.boundary1_rank_lower (K:=ℚ) hc
  unfold chi at hchi
  have hpos : 0<Module.finrank ℚ d₂.ker := by
    dsimp [d₁,d₂] at hm h₁ h₂ ⊢
    omega
  have hne : d₂.ker≠⊥ := by
    intro hz
    rw [hz,finrank_bot] at hpos
    omega
  by_contra hh
  apply hne
  apply bot_unique
  intro z hz
  have hz' : z=0 := by
    by_contra hz0
    exact hh ⟨z,hz0,hz⟩
  simp [hz']

theorem rational_cycle_adjacent_nonzero (hd : ∀ e, X.degree e≤2)
    {z : F→ℚ} (hz : X.boundary2 z=0) {f g : F} (hfg : X.FaceAdj f g) :
    z f=0 ↔ z g=0 := by
  by_cases heq : f=g
  · subst g; rfl
  obtain ⟨e,hf,hg⟩ := hfg
  letI : DecidablePred (fun f : F => X.incident e f) := Classical.decPred _
  have H : ∀ (a b : F), a≠b → X.incident e a → X.incident e b → z a=0 → z b=0 := by
    intro a b hab ha hb hza
    have hset : univ.filter (fun f : F => X.incident e f) = {a,b} := by
      apply (Finset.eq_of_subset_of_card_le (s:={a,b}) ?_ ?_).symm
      · intro t ht
        simp only [mem_insert,mem_singleton] at ht
        rcases ht with rfl|rfl <;> simp [ha,hb]
      · rw [card_pair hab]
        exact hd e
    have hrow := congrFun hz e
    change (∑ f : F,z f • X.faceChain (K:=ℚ) f) e=0 at hrow
    rw [Finset.sum_apply] at hrow
    simp only [Pi.smul_apply,smul_eq_mul] at hrow
    have hsum : ∑ f : F, z f*X.faceChain (K:=ℚ) f e =
        ∑ f∈univ.filter (fun f=>X.incident e f), z f*X.faceChain (K:=ℚ) f e := by
      symm
      apply sum_subset (filter_subset _ _)
      intro f _ h
      have hn : ¬X.incident e f := by simpa using h
      rw [(X.faceChain_apply_eq_zero_iff f e).mpr hn,mul_zero]
    rw [hsum,hset,sum_pair hab,hza,zero_mul,zero_add] at hrow
    exact (mul_eq_zero.mp hrow).resolve_right
      (fun h => ((X.faceChain_apply_eq_zero_iff b e).mp h) hb)
  exact ⟨H f g heq hf hg,H g f (Ne.symm heq) hg hf⟩

theorem rational_cycle_every_nonzero (hd : ∀ e, X.degree e≤2) (hc : X.DualConnected)
    {z : F→ℚ} (hz : X.boundary2 z=0) (hne : z≠0) (f : F) : z f≠0 := by
  have H (g : F) : z f=0 ↔ z g=0 := by
    have h := hc.2 f g
    induction h with
    | rel _ _ h => exact X.rational_cycle_adjacent_nonzero hd hz h
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  intro hf
  apply hne
  funext g
  exact (H g).mp hf

namespace CellMap
variable {W D H : Type} [DecidableEq W] [DecidableEq D] [DecidableEq H]
variable {X} {Y : TriComplex W D H}
variable [Fintype W] [Fintype D] [Fintype H]
variable (g : X.CellMap Y)

/-- Literal push-forward of oriented edge chains, summing possible
coincident original edge labels. -/
def pushEdge : (E→ℚ) →ₗ[ℚ] (D→ℚ) where
  toFun x d := ∑ e : E, if g.edge e=d then x e else 0
  map_add' x y := by
    funext d
    simp only [Pi.add_apply,ite_add_zero,Finset.sum_add_distrib]
  map_smul' k x := by
    funext d
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    rw [mul_sum]
    apply sum_congr rfl
    intro e he
    split <;> simp_all

theorem pushEdge_single (e : E) (x : ℚ) :
    g.pushEdge (Pi.single e x) = Pi.single (g.edge e) x := by
  funext d
  change (∑ t : E, if g.edge t=d then Pi.single e x t else 0)= (Pi.single (g.edge e) x : D→ℚ) d
  rw [sum_eq_single e]
  · by_cases h : g.edge e=d
    · simp [h]
    · simp [h,Ne.symm h]
  · intro t ht hte
    simp [hte]
  · simp

theorem pushEdge_dartChain (d : Dart E) :
    g.pushEdge (X.dartChain (K:=ℚ) d) = Y.dartChain (K:=ℚ) (g.dart d) := by
  unfold dartChain
  cases h : d.2 <;> simp [h,CellMap.dart,g.pushEdge_single]

theorem pushEdge_faceChain (f : F) :
    g.pushEdge (X.faceChain (K:=ℚ) f) = Y.faceChain (K:=ℚ) (g.face f) := by
  unfold faceChain
  rw [map_sum]
  apply sum_congr rfl
  intro i hi
  rw [g.pushEdge_dartChain]
  congr 1
  exact (g.boundary_comm f i).symm

theorem push_orientation_cycle {z : F→ℚ} (hz : X.boundary2 z=0) :
    ∑ f : F,z f • Y.faceChain (K:=ℚ) (g.face f)=0 := by
  have h := congrArg g.pushEdge hz
  change g.pushEdge (∑ f : F,z f • X.faceChain (K:=ℚ) f)=g.pushEdge 0 at h
  rw [map_sum,map_zero] at h
  simpa only [map_smul,pushEdge_faceChain] using h
end CellMap
end TriComplex

namespace Pruning
variable {V E F : Type} (X : TriComplex V E F)
variable [Fintype V] [Fintype E] [Fintype F]
variable [DecidableEq V] [DecidableEq E] [DecidableEq F]
variable (P : CappedPatch X)

/-- Exact cap-minus-disk oriented chain identity on actual original
edge labels. Coefficients are nonzero at all noncap sphere faces. -/
theorem CappedPatch.oriented_boundary :
    letI : DecidableEq P.F' := Classical.decEq _
    ∃ c : P.F'→ℚ,
      (∀ f≠P.cap,c f≠0) ∧
      X.faceChain (K:=ℚ) (P.g.face P.cap) =
        ∑ f∈univ.erase P.cap, c f • X.faceChain (K:=ℚ) (P.g.face f) := by
  classical
  letI : Nonempty P.V' := ⟨P.Z.start (P.Z.boundary P.cap 0)⟩
  obtain ⟨z,hz0,hz⟩ := P.Z.chiTwo_rational_cycle P.graphConnected P.chiTwo
  have hnz := P.Z.rational_cycle_every_nonzero P.degreeTwo P.dualConnected hz hz0
  have hc := P.g.push_orientation_cycle hz
  let c := fun f : P.F' => -(z f/z P.cap)
  refine ⟨c,fun f _ => neg_ne_zero.mpr (div_ne_zero (hnz f) (hnz P.cap)),?_⟩
  have H := Finset.sum_erase_add (s:=univ) (a:=P.cap)
    (fun f => z f • X.faceChain (K:=ℚ) (P.g.face f)) (mem_univ _)
  rw [hc] at H
  have hsum : ∑ f∈univ.erase P.cap, z f • X.faceChain (K:=ℚ) (P.g.face f) =
      -(z P.cap • X.faceChain (K:=ℚ) (P.g.face P.cap)) := eq_neg_of_add_eq_zero_left H
  calc
    _ = (-(z P.cap)⁻¹ : ℚ) • (∑ f∈univ.erase P.cap, z f • X.faceChain (K:=ℚ) (P.g.face f)) := by
      rw [hsum,smul_neg,neg_smul,smul_smul,neg_neg,inv_mul_cancel₀ (hnz P.cap),one_smul]
    _ = _ := by
      rw [smul_sum]
      apply sum_congr rfl
      intro f hf
      rw [smul_smul]
      congr 1
      unfold c
      ring

#print axioms CappedPatch.oriented_boundary
end Pruning
end
end RandomThresholds
