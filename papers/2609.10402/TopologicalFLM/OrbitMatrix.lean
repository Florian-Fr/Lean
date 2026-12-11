module

public import TopologicalFLM.OrbitPotential
public import TopologicalFLM.SampleBarrier

@[expose] public section
noncomputable section
namespace TopologicalFLM.GroupMatrix
open TopComb

open Set Topology Finset TauCeti ConnectedCover EquivariantMorse Permutations Filter
open scoped Classical Permutations Manifold ContDiff
variable {Γ I J : Type} [Group Γ] [Fintype I] [Fintype J] [MulAction Γ I] [MulAction Γ J]

variable [Fintype Γ] [Nontrivial I] [Nontrivial J] (A : Data I J)
variable {ρ η c e : ℝ}

theorem matrix_band (density : DensityInput) (lift : CoverLiftInput) (hρ : 0 < ρ) (hη : 0 < η)
    (hi : A.Invariant Γ) (hs : A.Separates Γ) (he : c < e) (he' : e < -ρ) :
    Band Γ (Z J) (sub (Sampling.Data.domain J) (A.G ρ η ∘ decode) c)
      (sub (Sampling.Data.domain J) (A.G ρ η ∘ decode) e) (targetDim (Fintype.card I) (Fintype.card J) ρ) := by
  let U := Sampling.Data.domain J
  refine band_on (E := Z J) density lift U stable_domain _ (fun x hx =>
    (((A.smooth_G ρ η).contDiffAt (U.isOpen.mem_nhds hx)).of_le (by simp)).contMDiffAt)
    (fun t x _ => A.perm_G hi t (decode x) ρ η) he ?_ ?_ ?_
  · have hh := compact_decode_preimage (A.compact_sublevel ρ η e hη) (fun _ h => h.1.1)
    convert hh using 1
    ext x
    exact ⟨fun hx => ⟨⟨Sampling.Data.domain_prob ⟨x,hx.1⟩,hx.1⟩,hx.2⟩,fun hx => ⟨hx.1.2,hx.2⟩⟩
  · intro x hx t ht
    by_contra! hn
    have hp := Sampling.Data.domain_prob (⟨x,hx.1⟩ : U)
    exact (hx.2.trans_lt he').not_ge (A.fixed hρ hη.le hp (hs t hn _ hp (congrArg decode ht)))
  intro x hx _
  unfold Inertia
  rw [manifoldMorseIndex_modelSpace,morseIndex_def,hessianQuadraticForm_neg,sigNeg_neg]
  apply positive_index
  intro W hW
  apply le_targetDim Fintype.one_lt_card Fintype.one_lt_card hρ
  refine dimension_negPotential A.B A.bounded _ _ η (temperature_pos Fintype.one_lt_card hρ) hη.le
    (uniform J) (zeroSum J).subtypeL Subtype.val_injective x hx.1 (decode_sum x)
    (fun _ => 0) contDiffAt_const (by simp) W ?_
  simpa only [add_zero,Data.G,Function.comp_def,decode] using hW

variable {X : Type} [TopologicalSpace X] [MulAction Γ X]
theorem matrix_model (density : DensityInput) (lift : CoverLiftInput) (hρ : 0 < ρ)
    (hi : A.Invariant Γ) (hs : A.Separates Γ) (p : C(X,J → ℝ)) (hp : Equivariant Γ p)
    (hmem : ∀ x,p x ∈ A.region ρ) :
    ∃ (W : FreeModel Γ (targetDim (Fintype.card I) (Fintype.card J) ρ)) (j : C(X,W.total)),Equivariant Γ j := by
  obtain ⟨t,η,c,ht,ht',hη,hc,hsmall⟩ := A.uniform_inward hρ
  obtain ⟨e,he,he'⟩ := exists_between hc
  obtain ⟨S,hS,hs₁,_,hmodel⟩ := matrix_band A density lift hρ hη hi hs he he'
  let _ := hS.act
  obtain ⟨W,j,_,hj,_⟩ := hmodel
  let w := fun x => inward t (p x)
  have cw : Continuous w := by unfold w inward;apply continuous_pi;intro i;fun_prop
  have mem (x) : center (w x) ∈ S := by
    have hm := inward_mem (hmem x).1 ht ht'
    apply hs₁;change (∀ i,0 < decode (center (w x)) i) ∧ A.G ρ η (decode (center (w x))) ≤ c
    rw [decode_center hm.1.2];exact ⟨hm.2,(hsmall _ (hmem x)).le⟩
  let v : C(X,S) := ⟨fun x => ⟨center (w x),mem x⟩,(continuous_center.comp cw).subtype_mk _⟩
  have hv : Equivariant Γ v := by
    intro g x;apply Subtype.ext
    change center (inward t (p (g • x))) = g • center (w x)
    rw [hp];exact center_perm g (w x)
  exact ⟨W,j.comp v,fun t x => (congrArg j (hv t x)).trans (hj _ _)⟩

def incidence (F : I → Finset J) : Data I J where
  B i j := if j ∈ F i then 1 else -1
  bounded _ _ := by split <;> norm_num

/-- Free actions with a simplicial carrier. The orbit condition forbids
a face containing both j and t • j for t≠1. This works for all finite groups. -/
theorem incidence_model (density : DensityInput) (lift : CoverLiftInput) (F : I → Finset J)
    (hinv : ∀ (t : Γ) i j,t • j ∈ F (t • i) ↔ j ∈ F i)
    (hdis : ∀ (t : Γ),t ≠ 1 → ∀ i j,j ∈ F i → t • j ∉ F i)
    (p : C(X,J → ℝ)) (hp : Equivariant Γ p) (hs : ∀ x,p x ∈ simplex J)
    (hf : ∀ x,∃ i,∀ j,p x j ≠ 0 → j ∈ F i) :
    ∃ (W : FreeModel Γ ⌊4*Real.log (Fintype.card J)*Real.log (Fintype.card I)⌋₊) (j : C(X,W.total)),Equivariant Γ j := by
  let A := incidence F
  have inv : A.Invariant Γ := by intro t i j;simp [A,incidence,hinv]
  have sep : A.Separates Γ := by
    intro t ht v hv he i
    have h (j) : A.B i (t • j) ≤ -A.B i j := by
      by_cases hj : j ∈ F i
      · simp [A,incidence,hj,hdis t ht i j hj]
      simp [A,incidence,hj]; split <;> norm_num
    have hh : row A.B v i ≤ -row A.B v i := calc
      _ = row A.B (perm t v) i := by rw [he]
      _ = ∑ j,A.B i (t • j)*v j := by
        unfold row
        rw [←Equiv.sum_comp (MulAction.toPerm t) (fun j => A.B i j*perm t v j)]
        simp [perm]
      _ ≤ ∑ j,(-A.B i j)*v j := sum_le_sum (fun j _ => mul_le_mul_of_nonneg_right (h j) (hv.1 j))
      _ = _ := by simp [row]
    linarith
  have mem (x) : p x ∈ A.region 1 := by
    obtain ⟨i,hi⟩ := hf x
    refine ⟨hs x,i,?_⟩
    rw [←(hs x).2]
    exact sum_le_sum fun j _ => by by_cases h : p x j = 0 <;> simp [A,incidence,h,hi]
  have h := matrix_model A density lift zero_lt_one inv sep p hp mem
  rw [show targetDim (Fintype.card I) (Fintype.card J) 1 =
    ⌊4*Real.log (Fintype.card J)*Real.log (Fintype.card I)⌋₊ by simp [targetDim]] at h
  exact h
end TopologicalFLM.GroupMatrix
