module

public import TopologicalFLM.FreeModels
public import TopologicalFLM.SampleBarrier
public import TopologicalFLM.SampleDimension
public import TopologicalFLM.SampleLaw
public import TopologicalFLM.SamplingFactor

@[expose] public section
noncomputable section
namespace TopologicalFLM.Permutations
open TopComb

open Set Topology Finset TauCeti ConnectedCover EquivariantMorse Sampling
open scoped Manifold ContDiff
variable {G J : Type} [Group G] [Fintype J] [MulAction G J]

def perm (t : G) (p : J → ℝ) : J → ℝ := fun i => p (t⁻¹ • i)
scoped instance probAction : MulAction G (J → ℝ) where
  smul := perm
  one_smul p := by change perm (1:G) p = p; ext; simp [perm]
  mul_smul t s p := by change perm (t*s) p = perm t (perm s p); ext; simp [perm,mul_smul]

theorem sum_perm (t : G) (p : J → ℝ) : ∑ i,perm t p i = ∑ i,p i := Equiv.sum_comp (MulAction.toPerm t⁻¹) p
theorem stable_simplex : Stable G (simplex J) :=
  fun t p hp => ⟨fun _ => hp.1 _,(sum_perm t p).trans hp.2⟩
theorem inward_perm (t : G) (s : ℝ) (p : J → ℝ) : inward s (perm t p) = perm t (inward s p) := rfl

scoped instance linearAction : MulAction G (Z J) where
  smul t x := ⟨perm t x.val,(sum_perm _ _).trans x.2⟩
  one_smul x := Subtype.ext (one_smul G x.val)
  mul_smul t s x := Subtype.ext (mul_smul t s x.val)
def moveLinear (t : G) : Z J →ₗ[ℝ] Z J where
  toFun x := t • x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
scoped instance smoothAction : ContMDiffConstSMul 𝓘(ℝ,Z J) ∞ G (Z J) where
  contMDiff_const_smul t := (moveLinear (J := J) t).toContinuousLinearMap.contDiff.contMDiff

theorem decode_perm (t : G) (x : Z J) : decode (t • x) = perm t (decode x) := rfl
theorem center_perm [Nonempty J] (t : G) (p : J → ℝ) : center (perm t p) = t • center p := by
  apply Subtype.ext
  change (fun j => perm t p j - (∑ k,perm t p k) / Fintype.card J) = _
  rw [sum_perm];rfl
theorem stable_domain : Stable G (Sampling.Data.domain J : Set (Z J)) := fun t _ h i => h (t⁻¹ • i)

theorem avg_perm (t : G) (p : J → ℝ) (n) (b : Kernel J) :
    avg (perm t p) n b = avg p n (fun l => b (l.map (t • ·))) := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih =>
    simp only [avg,ih,List.map_cons]
    rw [←Equiv.sum_comp (MulAction.toPerm t) (fun v => perm t p v * avg p n (fun l => b (v :: l.map (t • ·))))]
    simp [perm]

def KernelInv (G : Type) [Group G] [MulAction G J] (b : Kernel J) := ∀ (t : G) l,b (l.map (t • ·)) = b l
theorem avg_inv {b : Kernel J} (hb : KernelInv G b) (t : G) (p : J → ℝ) (n) :
    avg (perm t p) n b = avg p n b := by rw [avg_perm]; exact avg_congr _ _ (hb t)

theorem G_perm (A : Sampling.Data J) (hb : KernelInv G A.b) (t : G) (p : J → ℝ) (η : ℝ) :
    A.G η (perm t p) = A.G η p := by
  unfold Sampling.Data.G Sampling.potential
  have h₁ := sum_perm t (fun j => p j * Real.log (p j))
  have h₂ := sum_perm t (fun j => Real.log (p j))
  change ∑ j,perm t p j * Real.log (perm t p j) = _ at h₁
  change ∑ j,Real.log (perm t p j) = _ at h₂
  rw [avg_inv hb,h₁,h₂]

theorem stable_zero {b : Kernel J} (hb : KernelInv G b) (n) : Stable G (zeros n b) :=
  fun t p hp => ⟨stable_simplex _ _ hp.1,(avg_inv hb t p n).trans hp.2⟩
theorem stable_region {b : Kernel J} (hb : KernelInv G b) (n ε) : Stable G (region n b ε) :=
  fun t p hp => ⟨stable_simplex _ _ hp.1,(avg_inv hb t p n).trans_lt hp.2⟩
end TopologicalFLM.Permutations
