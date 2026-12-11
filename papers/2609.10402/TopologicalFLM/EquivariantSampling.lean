module

public import TopologicalFLM.MorseBand
public import TopologicalFLM.PermutationSimplex
public import TopologicalFLM.SampleBarrier
public import TopologicalFLM.SampleDimension
public import TopologicalFLM.SampleLaw
public import TopologicalFLM.SamplingFactor

@[expose] public section
noncomputable section
namespace TopologicalFLM.Sampling
open TopComb TopComb.Sampling

open Set Topology Finset TauCeti ConnectedCover EquivariantMorse Sampling
open scoped Manifold ContDiff
variable {Γ J : Type} [Group Γ] [Fintype Γ] [Fintype J] [MulAction Γ J]

open Permutations ContinuousMap Module
open scoped Permutations
def Factors {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (Γ : Type) [Group Γ] [MulAction Γ X] [MulAction Γ Y] (i : C(X,Y)) (d : ℕ) :=
  ∃ (W : FreeModel Γ d) (j : C(X,W.total)) (v : C(W.total,Y)), Equivariant Γ j ∧ Equivariant Γ v ∧
    GHomotopic Γ i (v.comp j)

omit [Fintype Γ] in
theorem factor_model {X Y S : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace S]
    [MulAction Γ X] [MulAction Γ Y] [MulAction Γ S] {i : C(X,Y)} {u : C(X,S)} {v : C(S,Y)}
    (hu : Equivariant Γ u) (hv : Equivariant Γ v) (h : GHomotopic Γ i (v.comp u)) {d} (hm : HasModel Γ S d) :
    Factors Γ i d := by
  obtain ⟨Z,j,w,hj,hw,⟨H,hH⟩,_⟩ := hm
  have hh : GHomotopic Γ (ContinuousMap.id S) (w.comp j) := ⟨H.symm,fun t => hH (unitInterval.symm t)⟩
  exact ⟨Z,j.comp u,v.comp w,fun t x => (congrArg j (hu t x)).trans (hj _ _),
    fun t x => (congrArg v (hw t x)).trans (hv _ _),h.trans (hh.comp hu hv)⟩

def SamplingFactors {b : Kernel J} (hi : KernelInv Γ b) (n : ℕ) {ε : ℝ} (hε : 0 < ε) (d : ℕ) :=
  letI := (stable_zero hi n).act
  letI := (stable_region hi n ε).act
  Factors Γ (inclusion n b hε) d

namespace Data
variable [Nonempty J] (A : Data J) (density : DensityInput) (lift : CoverLiftInput)


theorem stays' {δ : ℝ} (ha : 0 ≤ A.a) (hc : A.a * Real.log (Fintype.card J) + A.ε/2 ≤ δ)
    {p : J → ℝ} (hp : p ∈ simplex J) {η} (hη : 0 ≤ η) (h : A.G η p < 0) : avg p A.n A.b < δ := by
  have hl : ∑ j, Real.log (p j) ≤ 0 := sum_nonpos fun j _ => Real.log_nonpos (hp.1 j) (coord_le_one hp j)
  unfold G potential at h
  linarith [mul_nonpos_of_nonneg_of_nonpos hη hl,mul_le_mul_of_nonneg_left (entropy_bounds hp).1 ha]

include density lift
variable {δ : ℝ}
theorem eq_band {η : ℝ} (hη : 0 < η) (hn : 1 ≤ A.n) (hb : Unit A.b) (hi : KernelInv Γ A.b)
    (hfree : FreeOn Γ (region A.n A.b δ)) (ha : 0 < A.a) (hsize : A.a*Real.log (Fintype.card J) + A.ε/2 ≤ δ)
    {c e : ℝ} (he : c < e) (he' : e < 0) :
    Band Γ (Z J) (sub (domain J) (A.G η ∘ decode) c) (sub (domain J) (A.G η ∘ decode) e)
      ⌊(A.n : ℝ)*(A.n-1)/2/A.a^2⌋₊ := by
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
  have hd := Sampling.dimension A.n hn A.b hb A.a η ha hη.le R x contDiffAt_const hr hx.1 W hW
  exact Nat.le_floor ((le_div_iff₀ (sq_pos_of_pos ha)).mpr (by rwa [mul_comm]))

theorem eq_factor (hn : 1 ≤ A.n) (hb : Unit A.b) (hi : KernelInv Γ A.b) (hfree : FreeOn Γ (region A.n A.b δ))
    (ha : 0 < A.a) (hε : 0 < A.ε) (hδ : 0 < δ) (hsize : A.a*Real.log (Fintype.card J) + A.ε/2 ≤ δ) :
    SamplingFactors hi A.n hδ ⌊(A.n : ℝ)*(A.n-1)/2/A.a^2⌋₊ := by
  let X := zeros A.n A.b
  let Y := region A.n A.b δ
  have hX : IsCompact X := (compact_simplex J).inter_right (isClosed_eq (smooth A.n A.b).continuous continuous_const)
  obtain ⟨t,η,c,ht,ht',hη,hc,hh,hu⟩ := A.uniform_inward X hX (fun _ h => h.1) (fun _ h => A.sep ha.le hε h.1 h.2)
  obtain ⟨e,he,he'⟩ := exists_between hc
  obtain ⟨S,hs,hS,hS',hm⟩ := A.eq_band density lift hη hn hb hi hfree ha hsize he he'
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

/-- Full Lemma 22 with arbitrary finite group, also for ordered kernels. -/
theorem equivariant_sampling (density : DensityInput) (lift : CoverLiftInput)
    (hN : 2 ≤ Fintype.card J) {n : ℕ} (hn : 1 ≤ n) {b : Kernel J} (hb : Unit b)
    (hi : KernelInv Γ b) {ε : ℝ} (hε : 0 < ε) (hfree : FreeOn Γ (region n b ε)) :
    SamplingFactors hi n hε (dim n ε (Fintype.card J)) := by
  have : Nonempty J := Fintype.card_pos_iff.mp (by omega)
  let L := Real.log (Fintype.card J)
  have hl : 0 < L := Real.log_pos (by exact_mod_cast hN)
  let a := ε/(2*L)
  let A : Data J := ⟨n,b,a,ε⟩
  have eq : dim n ε (Fintype.card J) = ⌊(A.n : ℝ)*(A.n-1)/2/A.a^2⌋₊ := by
    unfold dim bound
    change ⌊2*(n : ℝ)*(n-1)/ε^2*L^2⌋₊ = ⌊(n : ℝ)*(n-1)/2/(ε/(2*L))^2⌋₊
    congr 1;field_simp
  rw [eq]
  exact A.eq_factor density lift hn hb hi hfree (by change 0 < ε/(2*L);positivity) hε hε (by change ε/(2*L)*L+ε/2 ≤ ε;field_simp;linarith)

/-- The entropy coefficient can approach ε/log N. The floor is locally
constant from the right even when the limit is an integer. -/
theorem sharp_sampling (density : DensityInput) (lift : CoverLiftInput)
    (hN : 2 ≤ Fintype.card J) {n : ℕ} (hn : 1 ≤ n) {b : Kernel J} (hb : Unit b)
    (hi : KernelInv Γ b) {ε : ℝ} (hε : 0 < ε) (hfree : FreeOn Γ (region n b ε)) :
    SamplingFactors hi n hε ⌊bound n ε (Fintype.card J)/4⌋₊ := by
  open Filter in
  have : Nonempty J := Fintype.card_pos_iff.mp (by omega)
  let L := Real.log (Fintype.card J)
  have hl : 0 < L := Real.log_pos (by exact_mod_cast hN)
  let a := ε/L
  let c := (n : ℝ)*(n-1)/2
  let F := fun x : ℝ => c/x^2
  have hc : 0 ≤ c := by
    have h : (1:ℝ) ≤ n := by exact_mod_cast hn
    unfold c;positivity
  have ha : 0 < a := div_pos hε hl
  have he : bound n ε (Fintype.card J)/4 = F a := by unfold F c a bound L;field_simp;ring
  rw [he]
  have hf : ContinuousAt F a := continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero _ ha.ne')
  have hh := hf.eventually_lt continuousAt_const (Nat.lt_floor_add_one (F a))
  obtain ⟨x,hxa,hx,hx'⟩ := ((show ∀ᶠ x in 𝓝[<] a,x < a from self_mem_nhdsWithin).and
    (((lt_mem_nhds ha).and hh).filter_mono nhdsWithin_le_nhds)).exists
  let δ := ε - x*L
  have hδ : 0 < δ := sub_pos.mpr ((lt_div_iff₀ hl).mp hxa)
  let A : Data J := ⟨n,b,x,2*δ⟩
  have ht : F a ≤ F x := by unfold F;gcongr
  have heq : ⌊F a⌋₊ = ⌊F x⌋₊ := le_antisymm (Nat.floor_mono ht)
    (Nat.lt_succ_iff.mp ((Nat.floor_lt (by unfold F;positivity)).mpr (by simpa using hx')))
  rw [heq]
  exact A.eq_factor density lift hn hb hi hfree hx (show 0 < 2*δ by positivity) hε (by change x*L+2*δ/2 ≤ ε;unfold δ;linarith)
end TopologicalFLM.Sampling
