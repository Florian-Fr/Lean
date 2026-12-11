module

public import TopologicalFLM.LocalSampling
public import TopologicalFLM.EquivariantSampling

@[expose] public section
noncomputable section
namespace TopologicalFLM.Sampling
open TopComb TopComb.Sampling
open Set Topology Finset TauCeti ConnectedCover EquivariantMorse Sampling
open scoped Manifold ContDiff
variable {Γ J : Type} [Group Γ] [Fintype Γ] [Fintype J] [MulAction Γ J]

open Permutations ContinuousMap Module
open scoped Permutations
namespace Data
variable [Nonempty J] (A : Data J) (density : DensityInput) (lift : CoverLiftInput)


include density lift
variable {δ : ℝ}
theorem local_eq_band {η : ℝ} (hη : 0 < η) (hn : 1 ≤ A.n) (hb : Unit A.b) (hi : KernelInv Γ A.b)
    (hfree : FreeOn Γ (region A.n A.b δ)) (ha : 0 < A.a) (hδ : 0 < δ) (hsize : A.a*Real.log (Fintype.card J) + A.ε/2 ≤ δ)
    {c e : ℝ} (he : c < e) (he' : e < 0) :
    Band Γ (Z J) (sub (domain J) (A.G η ∘ decode) c) (sub (domain J) (A.G η ∘ decode) e)
      ⌊2*(A.n : ℝ)*(A.n-1)*varianceBudget δ/A.a^2⌋₊ := by
  refine band_on (E := Z J) density lift (domain J) stable_domain _ (fun x hx =>
    (((A.smooth_G η).contDiffAt ((domain J).isOpen.mem_nhds hx)).of_le (by simp)).contMDiffAt)
    (fun t x _ => G_perm A hi t (decode x) η) he ?_ ?_ ?_
  · have h := A.compact_domain_sublevel η e hη
    rw [Subtype.isCompact_iff] at h
    convert h using 1
    ext x
    exact ⟨fun hx => ⟨⟨x,hx.1⟩,hx.2,rfl⟩,by rintro ⟨y,hy,rfl⟩;exact ⟨y.2,hy⟩⟩
  · intro x hx t ht
    have hprob := domain_prob (⟨x,hx.1⟩ : domain J)
    exact hfree _ ⟨hprob,A.stays' ha.le hsize hprob hη.le (hx.2.trans_lt he')⟩ t (congrArg decode ht)
  intro x hx _
  unfold Inertia
  rw [manifoldMorseIndex_modelSpace,morseIndex_def,hessianQuadraticForm_neg,sigNeg_neg]
  apply positive_index
  intro W hW
  let R : Z J → ℝ := fun _ => -A.ε/2
  have hr (v) : 0 ≤ hessianQuadraticForm R x v := by simp [R]
  have eq : A.G η ∘ decode = fun y => potential A.n A.b A.a η (decode y) + R y := by
    funext y; unfold G R Function.comp;ring
  rw [eq] at hW
  have hd := Sampling.local_dimension A.n hn A.b hb A.a η ha hη.le R x contDiffAt_const hr hx.1 hδ
    (A.local_stays ha.le hsize (domain_prob ⟨x,hx.1⟩) hη.le (hx.2.trans_lt he')).le W hW
  exact Nat.le_floor ((le_div_iff₀ (sq_pos_of_pos ha)).mpr (by rwa [mul_comm]))

theorem local_eq_factor (hn : 1 ≤ A.n) (hb : Unit A.b) (hi : KernelInv Γ A.b) (hfree : FreeOn Γ (region A.n A.b δ))
    (ha : 0 < A.a) (hε : 0 < A.ε) (hδ : 0 < δ) (hsize : A.a*Real.log (Fintype.card J) + A.ε/2 ≤ δ) :
    SamplingFactors hi A.n hδ ⌊2*(A.n : ℝ)*(A.n-1)*varianceBudget δ/A.a^2⌋₊ := by
  let X := zeros A.n A.b
  let Y := region A.n A.b δ
  have hX : IsCompact X := (compact_simplex J).inter_right (isClosed_eq (smooth A.n A.b).continuous continuous_const)
  obtain ⟨t,η,c,ht,ht',hη,hc,hh,hu⟩ := A.uniform_inward X hX (fun _ h => h.1) (fun _ h => A.sep ha.le hε h.1 h.2)
  obtain ⟨e,he,he'⟩ := exists_between hc
  obtain ⟨S,hs,hS,hS',hm⟩ := A.local_eq_band density lift hη hn hb hi hfree ha hδ hsize he he'
  let _ := hs.act
  let _ := (stable_zero hi A.n).act
  let _ := (stable_region hi A.n δ).act
  let w := fun p : X => inward t p.val
  have hw (p : X) := inward_mem p.2.1 ht ht'
  have hdec (p : X) : decode (center (w p)) = w p := decode_center (hw p).1.2
  have hdom (p : X) : center (w p) ∈ domain J := by
    change ∀ j,0 < decode (center (w p)) j; rw [hdec];exact (hw p).2
  have hsmall (p : X) : center (w p) ∈ S := by
    apply hS; refine ⟨hdom p,?_⟩; change A.G η (decode (center (w p))) ≤ c; rw [hdec]; exact (hu _ p.2).le
  have ci : Continuous (fun z : ℝ × (J → ℝ) => inward z.1 z.2) := by unfold inward; apply continuous_pi;intro j;fun_prop
  have cw : Continuous w := ci.comp (continuous_const.prodMk continuous_subtype_val)
  let u : C(X,S) := ⟨fun p => ⟨center (w p),hsmall p⟩,(continuous_center.comp cw).subtype_mk _⟩
  have hp (x : S) := domain_prob (⟨x.val,(hS' x.2).1⟩ : domain J)
  let v : C(S,Y) := ⟨fun x => ⟨decode x.val,hp x,A.stays' ha.le hsize (hp x) hη.le ((hS' x.2).2.trans_lt he')⟩,
    ((smooth_decode (J := J)).continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hhom : GHomotopic Γ (inclusion A.n A.b hδ) (v.comp u) := by
    let F := fun z : unitInterval × X => inward (z.1.val*t) z.2.val
    have hf (z) : F z ∈ Y := by
      let s := z.1.val*t
      have hs : s ∈ Set.Icc 0 t := ⟨mul_nonneg z.1.property.1 ht.le, by dsimp [s];nlinarith [z.1.property.2]⟩
      have hprob : F z ∈ simplex J := by
        rcases hs.1.eq_or_lt with he|he
        · change inward s z.2.val ∈ simplex J;rw [←he,inward_zero]; exact z.2.2.1
        exact (inward_mem z.2.2.1 he (hs.2.trans_lt ht')).1
      exact ⟨hprob,A.stays' ha.le hsize hprob le_rfl ((hh s hs _ z.2.2).trans hc)⟩
    have cf : Continuous F := ci.comp (((continuous_subtype_val.comp continuous_fst).mul continuous_const).prodMk
      (continuous_subtype_val.comp continuous_snd))
    refine ⟨⟨⟨fun z => ⟨F z,hf z⟩,cf.subtype_mk _⟩,fun p => Subtype.ext ?_,fun p => Subtype.ext ?_⟩,fun _ _ _ => Subtype.ext rfl⟩
    · change inward (0*t) _ = _; rw [zero_mul,inward_zero];rfl
    · change inward (1*t) _ = decode (center (w p));rw [one_mul,hdec]
  exact factor_model (fun t x => Subtype.ext (center_perm t (w x))) (fun _ _ => Subtype.ext rfl) hhom hm
end Data
theorem localized_sampling (density : DensityInput) (lift : CoverLiftInput)
    (hN : 2 ≤ Fintype.card J) {n : ℕ} (hn : 1 ≤ n) {b : Kernel J} (hb : Unit b)
    (hi : KernelInv Γ b) {ε : ℝ} (hε : 0 < ε) (hfree : FreeOn Γ (region n b ε)) :
    SamplingFactors hi n hε ⌊localBound n ε (Fintype.card J)⌋₊ := by
  have : Nonempty J := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨x,d,hx,hd,hsize,he⟩ := tune n _ hn hN ε hε
  let A : Data J := ⟨n,b,x,d⟩
  rw [he]
  exact A.local_eq_factor density lift hn hb hi hfree hx hd hε hsize
end TopologicalFLM.Sampling
